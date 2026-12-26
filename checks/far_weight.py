"""How slowly the main second-moment estimate converges (Section 6.5).

For two independent assignments the numbers k1, k2 of agreeing left and right
vertices are treated here as independent Bin(h, 1/D). The program evaluates

    E[ (1 + z k2/h)^(d k1) ; k1, k2 <= 2h/D ],   z = 1,

which is the bound used for the weight p^(-e(J)) on moderate pairs. The paper needs
its limit to be exp(alpha). It also evaluates the same sum over all k1 + k2 <= h at
small D, where rare pairs dominate, and prints the sizes in the remark on n.
"""
from math import exp, lgamma, log, log1p


def log_binomial(h, prob, top):
    return [lgamma(h + 1) - lgamma(k + 1) - lgamma(h - k + 1)
            + k * log(prob) + (h - k) * log1p(-prob) for k in range(top + 1)]


def weight(h, d, D, cut):
    top = cut if cut is not None else h
    law = log_binomial(h, 1 / D, top)
    total = 0.0
    for k2, base in enumerate(law):
        step = d * log1p(k2 / h)
        last = top if cut is not None else h - k2
        total += sum(exp(base + law[k1] + step * k1) for k1 in range(last + 1))
    return total


def main():
    for target in (1, 3):
        for kappa in (3, 4, 5, 7, 9, 12, 14):
            D, d = 2 ** kappa + 1, 2 * kappa
            h = d * max(1, round(target * D * D / d / d))
            alpha = h * d / D ** 2
            line = (f"alpha {alpha:.3f}  D {D:5d}  moderate pairs {weight(h, d, D, int(2 * h / D)):8.3f}"
                    f"  exp(alpha) {exp(alpha):7.3f}")
            if D <= 33:
                line += f"  without any cut {weight(h, d, D, None):.3g}"
            print(line)
    final = weight(h, d, D, int(2 * h / D)) / exp(alpha)
    assert abs(final - 1) < .01
    for loss, name in ((.485, "as written"), (.365, "with the better split")):
        gain = 2 * (1 - loss) - 1
        kappa = next(k for k in range(10, 2000) if log(2 * k) < gain * k * log(2))
        print(f"d D^(-{gain:.2f}) < 1 from kappa = {kappa}, so n > D^4 is about "
              f"10^{4 * kappa * log(2) / log(10):.0f} ({name})")


if __name__ == "__main__":
    main()
