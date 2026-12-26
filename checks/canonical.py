"""Exact tests of the canonical-solution argument (Section 6) on the smallest graph.

The graph has two left vertices 0, 1, two right vertices 2, 3 and all four edges.
  tables()  goes through all 2^16 site tables with two labels per vertex. It compares the
            exact chance that an assignment is canonical with the calculation by lines and
            bridges, and checks the change of density in Section 7.
  pairs()   goes through all pairs of assignments with three labels per vertex. It computes
            the exact chance that no single change improves either of two solutions, and
            compares it with the rough bound (Step 1) and the exact product (Step 6).
No simulation and no rounding. The asymptotic estimates need the written proof.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

EDGES = [(i, j) for i in (0, 1) for j in (2, 3)]
NEIGHBOURS = {0: (2, 3), 1: (2, 3), 2: (0, 1), 3: (0, 1)}


def site(edge, a, b, D):
    return 1 << (D * D * EDGES.index(edge) + D * a + b)


def sites(x, D):
    return sum(site(e, x[e[0]], x[e[1]], D) for e in EDGES)


def relabel(x, v, a):
    return x[:v] + (a,) + x[v + 1:]


def differ(x, y):
    return [v for v in range(4) if x[v] != y[v]]


# ---- all tables with two labels ------------------------------------------------------

def canonical_chance(x, labels, p):
    """Condition on x being a solution and on every lower line not being entirely open."""
    lines = {v: sites(relabel(x, v, 1 - x[v]), 2) & ~sites(x, 2)
             for v in range(4) if labels[v] == 2}
    free = sum(lines.values())
    assert not free & sites(x, 2) and free.bit_count() == 2 * len(lines)
    bits = [1 << k for k in range(16) if free >> k & 1]
    no_single = chance = F(0)
    for states in product((0, 1), repeat=len(bits)):
        is_open = sum(b for b, s in zip(bits, states) if s)
        if any(x[v] and is_open & line == line for v, line in lines.items()):
            continue
        weight = p ** sum(states) * (1 - p) ** (len(bits) - sum(states))
        no_single += weight
        bridges = set()
        for i, j in EDGES:
            if x[i] and j in lines:
                rest = (lines[i] | lines[j]) & ~(site((i, j), 0, x[j], 2)
                                                 | site((i, j), x[i], 1 - x[j], 2))
                if is_open & rest == rest:
                    bridges.add(site((i, j), 0, 1 - x[j], 2))
        assert not any(b & (free | sites(x, 2)) for b in bridges)
        chance += weight * (1 - p) ** len(bridges)
    assert no_single == (1 - p * p) ** sum(x)
    return p ** 4 * chance


def tables(labels):
    words = list(product(*(range(k) for k in labels)))
    need = {x: sites(x, 2) for x in words}
    moves = {x: [y for y in words if y < x and (len(differ(x, y)) == 1
                                                or tuple(differ(x, y)) in EDGES)] for x in words}
    counts = Counter()
    first = second = cross = feasible = 0
    by_open = Counter()
    for table in range(1 << 16):
        solutions = {x for x in words if table & need[x] == need[x]}
        canonical = [x for x in solutions if solutions.isdisjoint(moves[x])]
        assert bool(canonical) == bool(solutions)
        feasible += bool(solutions)
        weight = 2 ** (16 - table.bit_count())          # density 1/3, numerator over 3^16
        first += weight * len(canonical)
        second += weight * len(canonical) ** 2
        cross += len(canonical)
        by_open[len(canonical), table.bit_count()] += 1
        for x in canonical:
            counts[x] += weight
            for y in canonical:                         # no component with one or two vertices
                assert x == y or len(differ(x, y)) >= 3
    for x in words:
        assert F(counts[x], 3 ** 16) == canonical_chance(x, labels, F(1, 3))
    # Change of density from 1/3 to 1/2 by the likelihood ratio, square expanded and direct.
    mean = F(first, 3 ** 16)
    ratio = [F(3 ** 16, 2 ** (32 - k)) for k in range(17)]
    square = sum(F(n * 2 ** (16 - k), 3 ** 16) * (z - mean * ratio[k]) ** 2
                 for (z, k), n in by_open.items())
    assert square == F(second, 3 ** 16) - 2 * mean * F(cross, 2 ** 16) + mean ** 2 * F(9, 8) ** 16
    print(f"Label numbers {labels}: all 65536 tables, {feasible} with a solution. "
          f"Exact chances agree for all {len(words)} assignments.")


# ---- all pairs with three labels -----------------------------------------------------

def chance_none_open(events, p):
    """Exact chance that no event (a set of sites, all of which must be open) occurs."""
    total = {0: F(1)}                                   # union of sites -> signed weight
    for event in events:
        new = Counter(total)
        for union, sign in total.items():
            new[union | event] -= sign
        total = new
    return sum(sign * p ** union.bit_count() for union, sign in total.items())


def pairs(D=3, p=F(1, 2)):
    q = p * p
    words = list(product(range(D), repeat=4))
    checked = shared = 0
    for x in words:
        for y in words:
            if y < x:
                continue
            used = sites(x, D) | sites(y, D)
            same = {v for v in range(4) if x[v] == y[v]}
            lower = {}
            for name, z in (("x", x), ("y", y)):
                for v in range(4):
                    for a in range(z[v]):
                        lower[name, v, a] = sites(relabel(z, v, a), D) & ~sites(z, D)
            # Sites used by the two solutions are open. A line may contain some of them.
            exact = chance_none_open([line & ~used for line in lower.values()], p)
            product_bound = (1 - q) ** len(lower)
            # Step 1: the lines that remain are disjoint and avoid both solutions.
            other = {"x": y, "y": x}
            kept = [line for (name, v, a), line in lower.items() if a != other[name][v]
                    and (name == "x" or same.isdisjoint(NEIGHBOURS[v]))]
            union = 0
            for line in kept:
                assert not line & (union | used)
                union |= line
            assert exact <= (1 - q) ** len(kept)
            # Step 6: lines group by (vertex, label), and only equal ones can meet.
            keep = {key: line for key, line in lower.items() if key[2] != other[key[0]][key[1]]}
            formula = F(1)
            for v, a in {(v, a) for _, v, a in keep}:
                both = ("x", v, a) in keep and ("y", v, a) in keep
                j = len(same.intersection(NEIGHBOURS[v]))
                formula *= 1 - 2 * q + q * q / p ** j if both else 1 - q
                shared += both and j > 0
            assert formula == chance_none_open(list(keep.values()), p)
            assert exact <= formula
            checked += 1
    print(f"Three labels: {checked} pairs of assignments. The remaining lines are disjoint, the "
          f"rough bound holds, and the product formula is exact ({shared} shared lines).")


if __name__ == "__main__":
    tables((2, 2, 2, 2))
    tables((2, 2, 1, 2))
    pairs()
