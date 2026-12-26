"""Draw the five figures of the paper. Needs NumPy and Matplotlib.

    python figures/figures.py

Nothing drawn here is used in a proof.
"""
from itertools import combinations
from math import e, exp, log, sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.lines import Line2D
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Rectangle

HERE = Path(__file__).resolve().parent
INK, GRAY, LINE = "#191919", "#666666", "#d9dcdf"
BLUE, ORANGE = "#257de0", "#f47230"
PALE_BLUE, PALE_ORANGE, FILL = "#d3e5f9", "#fcdccb", "#c9ced4"
DARK = "#33404d"

plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 11, "mathtext.fontset": "dejavusans",
    "pdf.fonttype": 42, "text.color": INK, "axes.labelcolor": INK,
    "axes.edgecolor": GRAY, "xtick.color": GRAY, "ytick.color": GRAY,
    "axes.spines.top": False, "axes.spines.right": False,
})


def save(fig, name):
    fig.savefig(HERE / f"{name}.pdf", bbox_inches="tight", pad_inches=.05,
                metadata={"CreationDate": None, "Creator": None, "Producer": None})
    fig.savefig(HERE / f"{name}.png", dpi=150, bbox_inches="tight", pad_inches=.05,
                metadata={"Software": None})
    plt.close(fig)


def ranks(word):
    order = sorted(word)
    return tuple(order.index(x) + 1 for x in word)


def patterns(word):
    return {ranks(c) for r in range(len(word) + 1) for c in combinations(word, r)}


def hasse():
    bottom, top = (2, 1, 3), (2, 5, 7, 4, 6, 1, 3)
    members = [p for p in patterns(top) if bottom in patterns(p)]
    levels = {s: sorted(p for p in members if len(p) == s) for s in range(3, 8)}
    assert [len(levels[s]) for s in range(3, 8)] == [1, 3, 7, 7, 1]
    six = {(2, 4, 6, 5, 1, 3), (2, 5, 6, 4, 1, 3), (2, 6, 4, 5, 1, 3)}
    dropped = {(2, 4, 5, 1, 3), (2, 5, 4, 1, 3)}
    chosen = six | (set(levels[5]) - dropped)
    assert len(chosen) == 8
    assert all(a not in patterns(b) for a in chosen for b in chosen if a != b)
    # Put the two dropped patterns in the middle, and the three above them.
    levels[5] = [p for p in levels[5] if p not in dropped]
    levels[5][2:2] = sorted(dropped)
    levels[6] = [p for p in levels[6] if p not in six]
    levels[6][2:2] = sorted(six)
    place = {}
    for s, row in levels.items():
        for k, p in enumerate(row):
            place[p] = (1.62 * (k - (len(row) - 1) / 2), s)
    fig, ax = plt.subplots(figsize=(10, 4.5))
    ax.axis("off")
    ax.set_xlim(-7.3, 5.9)
    ax.set_ylim(2.65, 7.35)
    for p, (x, y) in place.items():
        for q in {ranks(p[:i] + p[i + 1:]) for i in range(len(p))}:
            if q in place:
                u, v = place[q]
                hot = p in six
                ax.plot([x, u], [y - .17, v + .17], lw=1.7 if hot else .9,
                        color=ORANGE if hot else LINE, zorder=2 if hot else 1)
    for p, (x, y) in place.items():
        on = p in chosen
        ax.add_patch(FancyBboxPatch((x - .62, y - .15), 1.24, .30, zorder=3,
                                    boxstyle="round,pad=.02,rounding_size=.06",
                                    fc=PALE_BLUE if on else "white",
                                    ec=BLUE if on else GRAY, lw=1.8 if on else .8))
        ax.text(x, y - .005, "".join(map(str, p)), ha="center", va="center", zorder=4,
                fontsize=11, weight="bold" if on else "normal")
    for s in range(3, 8):
        ax.text(-7.2, s, f"length {s}: {len(levels[s])}", va="center", color=GRAY)
    save(fig, "hasse")


def rectangles():
    lam = 1 / e
    fig, axes = plt.subplots(1, 3, figsize=(11, 3.5))
    fig.subplots_adjust(wspace=.24)
    grid = np.r_[np.linspace(0, lam, 50), np.linspace(lam, 1, 400)]
    curve = np.minimum(1, lam / np.maximum(grid, 1e-9))
    for ax, r, title in zip(axes, [2, 4, None],
                            ["Two lengths", "Four lengths", "All lengths"]):
        if r:
            t = lam ** (np.arange(r - 1, -1, -1) / (r - 1))
            left = np.r_[0, t[:-1]]
            ax.bar(left, lam / t, width=t - left, align="edge", color=PALE_BLUE,
                   edgecolor=BLUE, lw=1.2)
            area = lam * (1 + (r - 1) * (1 - lam ** (1 / (r - 1))))
        else:
            ax.fill_between(grid, curve, color=PALE_BLUE)
            area = lam * (1 + log(1 / lam))
        ax.plot(grid, curve, color=ORANGE, lw=2)
        ax.text(.05, .08, f"area {area:.4f}", fontsize=12, weight="bold")
        ax.set(xlim=(0, 1.01), ylim=(0, 1.03), xticks=[0, lam, 1], yticks=[0, lam, 1])
        ax.set_xticklabels(["0", r"$\lambda$", "1"])
        ax.set_yticklabels(["0", r"$\lambda$", "1"])
        ax.set_title(title, loc="left", fontsize=12, weight="bold")
        ax.set_xlabel("running total  $u$")
    axes[2].text(.58, .72, r"$\min(1,\lambda/u)$", fontsize=11)
    axes[0].set_ylabel(r"relative size of a level")
    save(fig, "rectangles")


def profile():
    lam, end = 1 / e, sqrt(2)
    left = np.linspace(-1.9, 0, 200)
    right = np.r_[np.linspace(0, end, 200), np.linspace(end, 2.6, 200)]
    fraction = np.minimum(1, lam * np.exp(right ** 2 / 2))
    fig, axes = plt.subplots(1, 2, figsize=(11, 3.4))
    fig.subplots_adjust(wspace=.2)
    titles = ["Fraction $F_\\lambda(v)$ of position sets that qualify",
              "Size of the level, in units of $B_n$"]
    for ax, title, weight in zip(axes, titles, [lambda v: 1 + 0 * v,
                                                lambda v: np.exp(-v ** 2 / 2)]):
        y = fraction * weight(right)
        ax.fill_between(right, y, color=PALE_BLUE, lw=0)
        ax.plot(right, y, color=BLUE, lw=2.2)
        ax.plot(left, 0 * left, color=BLUE, lw=2.2, clip_on=False)
        ax.plot([0, 0], [0, lam], color=BLUE, lw=1.4, ls=":")
        ax.plot([0], [lam], "o", ms=6, color=BLUE)
        for t in (lam, 1):
            ax.axhline(t, color=LINE, lw=.9, zorder=0)
        ax.axvline(end, color=LINE, lw=.9, zorder=0)
        ax.set(xlim=(-1.9, 2.6), ylim=(0, 1.06), yticks=[0, lam, 1],
               xticks=[-1, 0, end, 2], xlabel="standardised length  $v$")
        ax.set_yticklabels(["0", "1/e", "1"])
        ax.set_xticklabels(["−1", "0", r"$\sqrt{2}$", "2"])
        ax.set_title(title, loc="left", fontsize=12, weight="bold")
    v = np.linspace(-1.9, 2.6, 400)
    axes[1].plot(v, np.exp(-v ** 2 / 2), color=ORANGE, lw=1.8, ls="--")
    axes[1].text(.62, .9, r"all position sets, $e^{-v^2/2}$", fontsize=10.5)
    axes[1].text(.71, .17, "flat", ha="center")
    axes[0].text(1.95, .5, "all", ha="center")
    axes[0].text(-1, .06, "none", ha="center")
    save(fig, "profile")


def square(ax, x, y, color, edge="white"):
    ax.add_patch(Rectangle((x, y), 1, 1, fc=color, ec=edge, lw=.6))


def array():
    fig, (a, b) = plt.subplots(1, 2, figsize=(11.2, 5.6))
    fig.subplots_adjust(wspace=.2, bottom=.1)
    for ax in (a, b):
        ax.set_aspect("equal")
        ax.axis("off")
    # Left panel: 2+2 vertices. Index = place on the diagonal; anchors and bands alternate.
    a.set(xlim=(-3.2, 21.2), ylim=(21.2, -2.6))
    a.set_title("Bands and anchors", loc="left", weight="bold", fontsize=12)
    bands = list(range(2, 19, 2))
    for k in bands:
        a.axhline(k + .5, color="#eceef0", lw=.7, zorder=0)
        a.axvline(k + .5, color="#eceef0", lw=.7, zorder=0)
        for end in (0, 20):
            square(a, k, end, FILL)
            square(a, end, k, FILL)
    for k in range(21):
        if k not in bands:
            square(a, k, k, DARK)
    for i in range(2):
        for j in range(2):
            square(a, 16 + 2 * j, 2 + 2 * i, ORANGE)
        square(a, 14 - 2 * i, 2 + 2 * i, BLUE)
        square(a, 18 - 2 * i, 6 + 2 * i, BLUE)
    for k, t in zip(bands, ["Row$_1$", "Row$_2$", "Row$'_2$", "Row$'_1$", "dummy"]):
        a.text(-.4, k + .5, t, ha="right", va="center", fontsize=10)
    for k, t in zip(bands[4:], ["dummy", "Col$_2$", "Col$_1$", "Col$'_1$", "Col$'_2$"]):
        a.text(k + .5, -.4, t, ha="center", va="bottom", fontsize=9.2,
               rotation=38)
    a.annotate("sparse anchor", xy=(9.4, 9.9), xytext=(5.2, 14.4), ha="center",
               arrowprops=dict(arrowstyle="->", color=INK), fontsize=10.5)
    # Right panel: one edge with two labels at either end.
    b.set(xlim=(-3.0, 10.3), ylim=(9.1, -2.4))
    b.set_title("One edge $ij$ with its ties", loc="left", weight="bold", fontsize=12)
    for x in range(11):
        b.plot([x, x], [0, 8], color=GRAY if x == 4 else LINE, lw=1.4 if x == 4 else .8)
    for y in range(9):
        b.plot([0, 10], [y, y], color=GRAY if y == 4 else LINE, lw=1.4 if y == 4 else .8)
    for y, t in enumerate(["$1^-$", "$1^+$", "$2^-$", "$2^+$",
                           "$2^1$", "$2^2$", "$1^1$", "$1^2$"]):
        b.text(-.2, y + .5, t, ha="right", va="center", fontsize=11)
    names = ["lo$_1$", "hi$_1$", "lo$_2$", "hi$_2$", "lo$'_1$", "co$_1$", "hi$'_1$",
             "lo$'_2$", "co$_2$", "hi$'_2$"]
    for x, t in enumerate(names):
        b.text(x + .5, -.2, t, ha="center", va="bottom", fontsize=9.5)
    for x, y, t in [(2, -1.15, "Col$_i$"), (7, -1.15, "Col$'_j$")]:
        b.text(x, y, t, ha="center", fontsize=12)
    for y, t in [(2, "Row$_i$"), (6, "Row$'_j$")]:
        b.text(-1.25, y, t, ha="right", va="center", fontsize=12)
    for x, y in [(3, 2), (2, 3), (4, 6), (6, 7)]:
        square(b, x, y, PALE_BLUE)
    for x, y in [(5, 1), (5, 3), (8, 3)]:
        square(b, x, y, PALE_ORANGE)
    for x, y, t, c in [(1, 0, "$P_i$", BLUE), (0, 1, "$Q_i$", BLUE), (7, 4, "$P'_j$", BLUE),
                       (9, 5, "$Q'_j$", BLUE), (8, 1, "$z_{ij}$", ORANGE)]:
        square(b, x, y, c)
        b.text(x + .5, y + .52, t, ha="center", va="center", fontsize=11,
               color="white" if c == BLUE else INK)
    b.text(5, 8.55, "rows are read downwards, each from right to left", ha="center",
           color=GRAY, fontsize=10)
    handles = [Line2D([0], [0], marker="s", ls="", ms=9, color=c)
               for c in (DARK, FILL, BLUE, ORANGE)]
    fig.legend(handles, ["anchors", "fill", "ties", "core"], ncol=4, frameon=False,
               loc="lower center", bbox_to_anchor=(.5, .0))
    save(fig, "array")


def gate():
    fig, (a, b) = plt.subplots(1, 2, figsize=(11.2, 3.4),
                               gridspec_kw={"width_ratios": [1, 1.05]})
    fig.subplots_adjust(wspace=.12)
    for ax in (a, b):
        ax.axis("off")
    a.set(xlim=(0, 10), ylim=(-.7, 5))
    a.set_title("Two distinguished positions, four thresholds", loc="left", weight="bold",
                fontsize=12)
    for x, t in [(.1, "word $A$"), (2.4, "hub classes available"), (6.9, "threshold $t_A$")]:
        a.text(x, 4.3, t, color=GRAY)
    table = [("∅", "∅", 1.40), ("{2}", "∅, {2}", .95), ("{1}", "∅, {1}", .70),
             ("{1,2}", "∅, {1}, {2}, {1,2}", .15)]
    for k, (w, c, t) in enumerate(table):
        y = 3.4 - k
        a.plot([0, 10], [y + .5, y + .5], color=LINE, lw=.8)
        a.text(.1, y, w, va="center", weight="bold")
        a.text(2.4, y, c, va="center")
        a.text(6.9, y, f"{t:.2f}", va="center")
        a.add_patch(Rectangle((7.95, y - .12), 1.4 * t, .24, color=ORANGE, lw=0))
    a.text(.1, -.55, "Example values.", color=GRAY, fontsize=10)
    b.set(xlim=(-1.2, 9.6), ylim=(4.9, -1))
    b.set_title("One gate: the distinguished mark makes a second triple", loc="left",
                weight="bold", fontsize=12)
    for y, t in enumerate(["$0^-$", "$0^+$", "$1^-$", "$1^+$"]):
        b.text(-.2, y + .5, t, ha="right", va="center", fontsize=11)
        for x in [0, 1.4, 2.8, 4.2, 6.6]:
            b.add_patch(Rectangle((x, y), 1.4, 1, fc="white", ec=LINE, lw=.9))
    for x, t in [(0, "lo$_0$"), (1.4, "hi$_0$"), (2.8, "lo$_1$"), (4.2, "hi$_1$"),
                 (6.6, "chunk in co$_b$")]:
        b.text(x + .7, -.15, t, ha="center", va="bottom", fontsize=10.5)
    marks = [(1.4, 0, "P(0)", BLUE), (6.6, 1, "z(0)", FILL), (0, 1, "Q(0)", BLUE),
             (6.6, 3, "z(1)", FILL), (2.8, 3, "Q(1)", BLUE)]
    for x, y, t, c in marks:
        b.add_patch(Rectangle((x + .04, y + .05), 1.32, .9, fc=c, lw=0))
        b.text(x + .7, y + .52, t, ha="center", va="center", fontsize=10.5,
               color="white" if c == BLUE else INK)
    b.add_patch(Rectangle((4.2 + .5, 2.28), .4, .44, fc=ORANGE, lw=0))
    b.text(4.55, 2.5, "P(1)", ha="right", va="center", fontsize=9)
    b.annotate("a single mark:\nthe distinguished one", xy=(5.13, 2.5), xytext=(6.75, 2.5),
               va="center", fontsize=9.5, zorder=5,
               arrowprops=dict(arrowstyle="->", color=INK))
    b.text(0, 4.6, "rows are read downwards, each from right to left", color=GRAY,
           fontsize=10)
    save(fig, "gate")


if __name__ == "__main__":
    for draw in (hasse, rectangles, profile, array, gate):
        draw()
