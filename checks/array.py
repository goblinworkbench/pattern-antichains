"""Build the array of Section 7 from the text and test its finite claims.

The label number D, the graph and the group size L are tiny, and the sparse anchor is
only as high as the counting argument needs. Random subsets are repaired so that they
are good. So this tests the logic of the construction, not the probability that a
random subset is good. The search for the bottom pattern does not assume in which
band a mark must land. It checks that instead.
"""
import random
from bisect import bisect_left
from itertools import product


def groups(lines, size):
    """Cut a list of lines into consecutive groups of size to 2 size - 1 lines."""
    k = len(lines) // size
    return [lines[i * size:(i + 1) * size if i + 1 < k else None] for i in range(k)]


def before(s, t):
    return (s[0], -s[1]) < (t[0], -t[1])


def smaller(s, t):
    return (s[1], s[0]) < (t[1], t[0])


def to_pattern(marks):
    order = sorted(marks, key=lambda t: (t[0], -t[1]))
    value = {t: k for k, t in enumerate(sorted(marks, key=lambda t: (t[1], t[0])))}
    return tuple(value[t] for t in order)


def recover(pattern):
    """Rows are the maximal decreasing runs, columns the increasing runs of the inverse."""
    n = len(pattern)
    place = [0] * n
    for i, v in enumerate(pattern):
        place[v] = i
    row, col = [0] * n, [0] * n
    for i in range(1, n):
        row[i] = row[i - 1] + (pattern[i] > pattern[i - 1])
        col[place[i]] = col[place[i - 1]] + (place[i] < place[i - 1])
    return set(zip(row, col))


def staircase(marks, rows, cols):
    """An increasing sequence with one mark in each of the rows, or None."""
    out, col = [], cols[0]
    for r in rows:
        col = next((c for c in cols if c >= col and (r, c) in marks), None)
        if col is None:
            return None
        out.append((r, col))
    return out


class Array:
    def __init__(self, rng, D, h, edges, gates, L):
        self.rng, self.D, self.h, self.edges, self.gates = rng, D, h, edges, gates
        self.hub = rng.randrange(h)
        self.left = [("gate", i) for i in range(gates)] + [("left", i) for i in range(h)]
        subsets = [frozenset(i for i in range(gates) if x >> i & 1) for x in range(2 ** gates)]
        self.classes = [subsets[b % len(subsets)] for b in range(D)]
        rng.shuffle(self.classes)
        self.available = {v: (2 if v[0] == "gate" else rng.choice([D - 1, D])) for v in self.left}
        self.available.update({("right", j): D if j == self.hub else rng.choice([D - 1, D])
                               for j in range(h)})
        longest = {}
        for e in sorted(edges):
            longest[e] = 1 + max((longest[f] for f in longest if f[0] <= e[0] and f[1] <= e[1]),
                                 default=0)
        others = 6 * L + 4 * D + max(longest.values()) * D + 2 * gates
        self.lay_out(L, others + 1)

    def lay_out(self, L, sparse_height):
        D, h = self.D, self.h
        labels = {v: 2 if v[0] == "gate" else D for v in self.left}
        bands = ([("Row", v) for v in self.left] + [("Row'", j) for j in reversed(range(h))]
                 + [("dummy", None)] + [("Col", v) for v in reversed(self.left)]
                 + [("Col'", j) for j in range(h)])
        count = {"Row": lambda v: 2 * labels[v], "Row'": lambda j: 2 * D}
        omega = sum(count.get(kind, lambda _: 1)(who) for kind, who in bands)
        assert omega >= 4 * L
        last = len(bands) + 3
        middle = 2 + [kind for kind, _ in bands].index("dummy")
        height = {1: L, last: L, 2: 8 * L, last - 1: 8 * L, middle: sparse_height}
        self.row_count = self.col_count = 0

        def rows(k):
            self.row_count += k
            return list(range(self.row_count - k, self.row_count))

        def cols(k):
            self.col_count += k
            return list(range(self.col_count - k, self.col_count))

        self.boxes, needed, anchors = [], [], {}
        self.anchor_marks = set()
        self.band_of_row, self.band_of_col = {}, {}
        band_rows, band_cols, row_at, col_at = [], [], {}, {}
        for s in range(1, last + 1):
            u = height.get(s, L)
            rr, cc = rows(u), cols(omega if s in (1, last) else 4 * u)
            anchors[s] = rr, cc
            if s == middle:
                tiles_r = groups(rr, L)
                tiles_c, start = [], 0
                for g in tiles_r:
                    tiles_c.append(cc[start:start + 4 * len(g)])
                    start += 4 * len(g)
                for x, y in product(range(len(tiles_r)), repeat=2):
                    if abs(x - y) <= 1:
                        self.anchor_marks.update(product(tiles_r[x], tiles_c[y]))
                    if abs(x - y) == 1:
                        needed += [[(r, c) for r in tiles_r[x]] for c in tiles_c[y]]
                self.boxes += list(zip(tiles_r, tiles_c))
            else:
                self.anchor_marks.update(product(rr, cc))
                self.boxes.append((rr, cc))
            if not 2 <= s <= last - 2:
                continue
            kind, who = bands[s - 2]
            if kind in ("Row", "Row'"):
                order = range(labels[who]) if kind == "Row" else reversed(range(D))
                new_r = []
                for a in order:
                    row_at[kind, who, a] = rows(2)
                    new_r += row_at[kind, who, a]
                new_c = cols(1)
            elif kind == "dummy":
                new_r, new_c = rows(1), cols(1)
            else:
                new_c = []
                for a in range(labels[who] if kind == "Col" else D):
                    parts = [cols(L)]
                    if kind == "Col'":
                        chunks = [cols(L) for _ in range(self.gates if who == self.hub else 0)]
                        parts += [chunks, cols(1)[0]]
                    parts.append(cols(L))
                    col_at[kind, who, a] = parts
                new_c = list(range(col_at[kind, who, 0][0][0], self.col_count))
                new_r = rows(1)
            band_rows += new_r
            band_cols += new_c
            self.band_of_row.update({r: s for r in new_r})
            self.band_of_col.update({c: s for c in new_c})
        assert len(band_rows) == omega
        self.anchor_rows = [r for s in range(1, last + 1) for r in anchors[s][0]]

        for rr, cc in self.boxes:
            u = len(rr)
            needed += [[(r, c) for c in part] for r in rr for part in (cc[:u], cc[-u:])]
            needed += [[(r, c) for r in part] for c in cc for part in (rr[:u // 2], rr[-(u // 2):])]

        self.fill = set()
        for s in (1, last):
            rr, cc = anchors[s]
            self.fill.update(product(rr, band_cols))
            needed += [[(r, c) for r in rr] for c in band_cols]
            end = omega
            for g in groups(band_rows, L):
                part = cc[end - len(g):end]
                end -= len(g)
                self.fill.update(product(g, part))
                needed += [[(r, c) for c in part] for r in g]
                needed += [[(r, c) for r in g] for c in part]
            assert end == 0

        self.ties, self.core, self.special = {}, {}, {}
        for v in self.left:
            for a in range(self.available[v]):
                (r1, r2), (lo, hi) = row_at["Row", v, a], col_at["Col", v, a]
                self.ties[v, a] = [(r1, c) for c in hi], [(r2, c) for c in lo]
                if v[0] == "gate" and a == 1:
                    self.special[v[1]] = (r1, hi[0])
                    self.ties[v, a] = [(r1, hi[0])], self.ties[v, a][1]
        for j in range(h):
            for b in range(self.available["right", j]):
                (r1, r2), parts = row_at["Row'", j, b], col_at["Col'", j, b]
                self.ties[("right", j), b] = ([(r1, c) for c in parts[0]],
                                              [(r2, c) for c in parts[3]])
        for (i, j), a, b in product(self.edges, range(D), range(D)):
            self.core[("left", i), j, a, b] = [(row_at["Row", ("left", i), a][1],
                                                col_at["Col'", j, b][2])]
        for i, a, b in product(range(self.gates), range(2), range(D)):
            if self.compatible(i, a, b):
                chunk = col_at["Col'", self.hub, b][1][i]
                self.core[("gate", i), self.hub, a, b] = [
                    (row_at["Row", ("gate", i), a][1], c) for c in chunk]
        needed += [g for pair in self.ties.values() for g in pair if len(g) > 1]
        needed += [g for g in self.core.values() if len(g) > 1]
        self.needed = needed
        self.optional = {g[0] for g in self.core.values() if len(g) == 1}
        self.marks = set(self.anchor_marks) | self.fill
        size = len(self.marks)
        assert size == len(self.anchor_marks) + len(self.fill)
        for g in [g for pair in self.ties.values() for g in pair] + list(self.core.values()):
            size += len(g)
            self.marks.update(g)
        assert size == len(self.marks)
        self.all_edges = ([(("gate", i), self.hub) for i in range(self.gates)]
                          + [(("left", i), j) for i, j in self.edges])

    def compatible(self, i, a, b):
        return a == 1 or i not in self.classes[b]

    def rigidity(self):
        """Longest increasing sequence of anchor marks, and of any sequence using another mark."""
        clean, mixed = [], []       # clean[k]: least last value of a sequence of length k + 1
        order = sorted(self.marks, key=lambda t: (t[0], -t[1]))
        for t, value in zip(order, to_pattern(self.marks)):
            i, j = bisect_left(clean, value), bisect_left(mixed, value)
            if t in self.anchor_marks:
                clean[i:i + 1] = [value]
                if j:
                    mixed[j:j + 1] = [value]
            else:
                new = max(i, j)
                if new >= len(mixed):
                    mixed[j:] = [value] * (new + 1 - j)
                else:
                    mixed[j:new + 1] = [value] * (new + 1 - j)
        return len(clean), len(mixed)

    def chain(self, marks):
        return [t for rr, cc in self.boxes for t in staircase(marks, rr, cc)]

    def bottom(self, marks, label):
        """The marks of Section 7.4 for the given labels, chosen at random inside marks."""
        def pick(group):
            return self.rng.choice(sorted(marks.intersection(group)))
        extra = [pick(g) for v in label for g in self.ties[v, label[v]]]
        extra += [pick(self.core[v, j, label[v], label["right", j]]) for v, j in self.all_edges]
        return self.chain(marks), extra

    def solutions(self, marks, word):
        names = [("left", i) for i in range(self.h)] + [("right", j) for j in range(self.h)]
        for choice in product(*(range(self.available[v]) for v in names)):
            label = dict(zip(names, choice))
            if self.classes[label["right", self.hub]] <= word and all(
                    self.core[("left", i), j, label["left", i], label["right", j]][0] in marks
                    for i, j in self.edges):
                label.update({("gate", i): int(i in word) for i in range(self.gates)})
                yield label

    def good_set(self, word, open_chance):
        rng = self.rng
        chance = rng.choice([.35, .5, .7])
        fixed = self.optional | set(self.special.values())
        out = {t for t in sorted(self.marks - fixed) if rng.random() < chance}
        for g in self.needed:
            if out.isdisjoint(g):
                out.add(rng.choice(g))
        for rr, cc in self.boxes:
            if staircase(out, rr, cc) is None:
                out.update(zip(rr, sorted(rng.choices(cc, k=len(rr)))))
        out |= {t for t in sorted(self.optional) if rng.random() < open_chance}
        return out | {self.special[i] for i in word}

    def embeds(self, chain, extra, target):
        """Does the pattern of chain + extra occur in target? By rigidity the k-th mark of
        the chain goes to the k-th anchor row. Nothing else is assumed about the extras."""
        row_marks = {}
        for t in target & self.anchor_marks:
            row_marks.setdefault(t[0], []).append(t)
        rows = self.anchor_rows
        places = {}
        for x in extra:
            k = sum(before(c, x) for c in chain)
            m = sum(smaller(c, x) for c in chain)
            places[x] = [
                t for t in target
                if rows[k - 1] <= t[0] <= rows[k]
                and any(before(c, t) for c in row_marks[rows[k - 1]])
                and any(before(t, c) for c in row_marks[rows[k]])
                and any(smaller(c, t) for c in row_marks[rows[m - 1]])
                and any(smaller(t, c) for c in row_marks[rows[m]])]
            for t in places[x]:     # Step 1 in the proof of the encoding lemma
                assert self.band_of_row.get(t[0]) == self.band_of_row[x[0]]
                assert self.band_of_col.get(t[1]) == self.band_of_col[x[1]]

        def search(places):
            if not places:
                return True
            x = min(places, key=lambda y: len(places[y]))
            for t in places[x]:
                rest = {y: [u for u in options if u != t and before(t, u) == before(x, y)
                            and smaller(t, u) == smaller(x, y)]
                        for y, options in places.items() if y != x}
                if all(rest.values()) and search(rest):
                    return True
            return False
        return search(places)


def reserve_pieces(rng):
    side, end = 14, 4
    cells = list(product(range(side), repeat=2))
    kept = [t for t in cells if min(t[0], side - 1 - t[0], t[1], side - 1 - t[1]) < end]
    lines = [[(x, y) for y in part] for x in range(side)
             for part in (range(end), range(side - end, side))]
    lines += [[(y, x) for x, y in line] for line in lines]
    done = 0
    while done < 200:
        marks = set(kept) | {t for t in cells if rng.random() < .5}
        chosen = {t for t in sorted(marks) if rng.random() < .75}
        if any(chosen.isdisjoint(g) for g in lines):
            continue
        word = to_pattern(chosen)
        assert recover(word) == chosen
        least = len(word)
        for i, v in enumerate(word[:-1], 1):    # a skew cut: the first i values are the largest
            least = min(least, v)
            assert least < len(word) - i
        done += 1
    print(f"Reserve pieces: {done} covered subsets recovered, none splits as a skew sum.")


def run(seed, D, h, edges, gates, trials):
    rng = random.Random(seed)
    A = Array(rng, D, h, edges, gates, L=4)
    clean, mixed = A.rigidity()
    total = len(A.anchor_rows)
    assert clean == total > mixed
    out = [f"D={D}, h={h}, {gates} gate(s): {len(A.marks)} marks. Longest increasing sequence "
           f"{clean}, at most {mixed} with a mark outside the anchors."]
    patterns, reference = set(), None
    names = A.left + [("right", j) for j in range(h)]
    for _ in range(40):
        label = {v: rng.randrange(A.available[v]) for v in names}
        for i in range(gates):
            if not A.compatible(i, label["gate", i], label["right", A.hub]):
                label["gate", i] = 1
        chain, extra = A.bottom(A.marks, label)
        patterns.add(to_pattern(chain + extra))
        reference = chain, extra
    assert len(patterns) == 1 and patterns.pop()[0] == 0
    answers = [0, 0]
    for _ in range(trials):
        word = frozenset(i for i in range(gates) if rng.random() < .5)
        S = A.good_set(word, rng.choice([.15, .3, .45, .6]))
        assert recover(to_pattern(S)) == S
        solvable = next(A.solutions(S, word), None)
        found = A.embeds(*reference, S)
        assert found == (solvable is not None)
        if solvable:                # the marks of Step 4 really are there
            assert to_pattern(sum(A.bottom(S, solvable), [])) == to_pattern(sum(reference, []))
        answers[found] += 1
    out.append(f"  One bottom pattern for 40 choices. {trials} good sets recovered. Bottom pattern "
               f"present exactly when solvable: {answers[1]} yes, {answers[0]} no.")
    pairs = 0
    words = [frozenset(i for i in range(gates) if x >> i & 1) for x in range(2 ** gates)]
    empty = A.classes.index(frozenset())
    for source, target in product(words, repeat=2):
        S, T = A.good_set(source, .5), A.good_set(target, .9)
        fits = True
        for i in source:
            v = ("gate", i)
            six = [rng.choice(sorted(S.intersection(g))) for a in (0, 1)
                   for g in (*A.ties[v, a], A.core[v, A.hub, a, empty])]
            answer = A.embeds(A.chain(S), six, T)
            assert answer == (i in target)
            fits &= answer
        assert fits == (source <= target)
        pairs += 1
    out.append(f"  Words can only grow: all {pairs} pairs of words behave as claimed.")
    print("\n".join(out))


CASES = [
    (1, 3, 2, [(0, 0), (0, 1), (1, 0), (1, 1)], 1, 24),
    (2, 4, 2, [(0, 0), (0, 1), (1, 0), (1, 1)], 2, 24),
    (3, 3, 3, [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)], 1, 24),
]

if __name__ == "__main__":
    reserve_pieces(random.Random(0))
    for case in CASES:
        run(*case)
