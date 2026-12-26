"""Exact tests of the deletion lemma and of the finite upper bounds (Section 3).

For each top permutation we list every pattern with all its occurrences, take the
bottom to be empty or a random pattern, and check
  * the deletion lemma at every length, in exact fractions;
  * the bounds for w, w_2 and w_3, with true widths found by matching (Dilworth).
All tops of length at most 6 are tried, then a fixed random sample of longer ones.
"""
import random
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, log


def ranks(word):
    place = {x: i for i, x in enumerate(sorted(word))}
    return tuple(place[x] for x in word)


def analyse(top):
    """Pattern of each position set (as a bit mask), number of occurrences,
    and for each pattern the set of patterns it contains."""
    n = len(top)
    pattern = [ranks([top[i] for i in range(n) if mask >> i & 1]) for mask in range(1 << n)]
    occurrences = defaultdict(int)
    for p in pattern:
        occurrences[p] += 1
    below = {}
    for p in sorted(occurrences, key=len):
        below[p] = {p}.union(*(below[ranks(p[:i] + p[i + 1:])] for i in range(len(p))))
    return pattern, occurrences, below


def width(members, below):
    """Largest antichain = number of members minus a maximum matching."""
    members = set(members)
    partner = {}

    def augment(p, seen):
        for q in below[p]:
            if q != p and q in members and q not in seen:
                seen.add(q)
                if q not in partner or augment(partner[q], seen):
                    partner[q] = p
                    return True
        return False
    return len(members) - sum(augment(p, set()) for p in members)


def check(top, bottoms, rng, r_max):
    n = len(top)
    pattern, occurrences, below = analyse(top)
    middle = comb(n, n // 2)
    eps = 2 ** (n + 1) / ((n + 1) * middle)
    equal = beaten = 0
    chosen = [()] + rng.sample(sorted(occurrences), min(bottoms, len(occurrences)))
    for bottom in chosen:
        interval = [p for p in occurrences if bottom in below[p]]
        inside = set(interval)
        level = [0] * (n + 1)
        for p in interval:
            level[len(p)] += 1
        weight = [Fraction(1, occurrences[p]) if p in inside else Fraction(0) for p in pattern]
        for s in range(1, n + 1):
            total = Fraction(0)
            for c in combinations(range(n), s):
                mask = sum(1 << i for i in c)
                total += sum(max(weight[mask ^ 1 << i] - weight[mask], 0) for i in c)
            decrease = total / (s * comb(n, s))
            bound = (1 - Fraction(level[s], comb(n, s))) / s
            assert decrease <= bound, (top, bottom, s)
            equal += 0 < bound == decrease
        best = max(level)
        lam = best / middle
        w = width(interval, below)
        assert w / middle <= lam * (1 + log(1 / lam)) + eps + 1e-12
        beaten += w > best
        used = [s for s in range(n + 1) if level[s]]
        for r in range(2, r_max + 1):
            w_r = max(width([p for p in interval if len(p) in lengths], below)
                      for lengths in combinations(used, min(r, len(used))))
            assert w_r / middle <= lam * (1 + (r - 1) * (1 - lam ** (1 / (r - 1)))) + eps + 1e-12
    return len(chosen), equal, beaten


def hughes():
    top, bottom = ranks((2, 5, 7, 4, 6, 1, 3)), ranks((2, 1, 3))
    _, occurrences, below = analyse(top)
    interval = [p for p in occurrences if bottom in below[p]]
    sizes = [sum(len(p) == s for p in interval) for s in range(3, 8)]
    assert sizes == [1, 3, 7, 7, 1] and width(interval, below) == 8
    print("Hughes's interval [213, 2574613]: levels 1, 3, 7, 7, 1 and width 8.")


def main():
    hughes()
    rng = random.Random(5)
    totals = [0, 0, 0, 0]
    for n in range(1, 7):
        for top in permutations(range(n)):
            totals = [x + y for x, y in zip(totals, (1, *check(top, 3, rng, 3)))]
    print("All {} tops of length 1 to 6, {} intervals: no violation. "
          "The deletion lemma is an equality {} times.".format(*totals))
    totals = [0, 0, 0, 0]
    for _ in range(1100):
        top = list(range(rng.choice([7, 8, 9])))
        if rng.random() < .5:
            rng.shuffle(top)
        else:                       # nearly monotone: patterns with many occurrences
            if rng.random() < .5:
                top.reverse()
            for _ in range(rng.randint(0, 3)):
                i, j = rng.sample(range(len(top)), 2)
                top[i], top[j] = top[j], top[i]
        totals = [x + y for x, y in zip(totals, (1, *check(tuple(top), 3, rng, 2)))]
    print("{} tops of length 7 to 9, {} intervals: no violation. Equality {} times; "
          "{} intervals with width above the largest level.".format(*totals))


if __name__ == "__main__":
    main()
