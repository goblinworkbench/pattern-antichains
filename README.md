# How many patterns can you keep?

Start with a shuffled list of distinct numbers and cross out as many as you like. Without moving the survivors, replace the smallest with 1, the next smallest with 2, and so on. The result is a **pattern**.

Collect as many different patterns from the list as you can. **If one pattern contains another, you can’t keep both.** A collection that passes this test is an *antichain*.

![Cross out 2 in 2413. The remaining 4, 1, 3 rank as 312, so the two patterns clash. There is no rising triple in 2413, so it can pair with 123.](assets/pattern.png)

*Contains* means you can get there by crossing out and ranking again. In `2413`, keep `4, 1, 3` and you get **largest, smallest, middle**. That’s `312`. Can you find `123`? The four ways to keep three entries give `312`, `213`, `132` and `231`. None goes uphill all the way. So `2413` and `123` can sit together. Both occur in the longer list `24135`.

## TL;DR for non-mathematicians

Taking every distinct pattern of one length is safe. We call that a **level**. Can mixing lengths beat the biggest level? **Yes. Tyler Hughes found a case where seven becomes eight.** How much can mixing buy you in the best case?

You get to choose both the list and a pattern every member of your collection must contain. As the list grows, the best gain approaches **25 extra patterns with two lengths, or about 37 with no length limit**, per 100 ways to keep half the positions.

> **A computer has now checked both halves.** Lean verified the upper limits and a way to get as close as you like. Two AI agents did the maths. Some claims remain unchecked. No human mathematician has read the paper.

[Read the paper](paper.pdf) · [Exact statements](#the-precise-claim) · [Run the checks](#how-to-verify-the-results) · [Lean coverage](STATEMENTS.md)

## How seven becomes eight

Start with `2574613`. Keep only patterns that contain `213` (middle, smallest, largest). Those two rules define an **interval**. Count each pattern once, however many ways it turns up.

In [Hughes’s example](https://hexagonmath.org/2612.03234v1) the 19 patterns split into **1, 3, 7, 7, 1** at lengths 3 through 7. Start with all seven at length 5.

Three of the six-digit patterns clash with **exactly the same two** five-digit patterns in the interval. Give up those two and you can take all three.

![Keep 13524, 14352, 24351, 35241 and 43512. Remove 24513 and 25413. Add 246513, 256413 and 264513. Each row shows how to obtain each removed pattern from the new one.](assets/hughes-trade.png)

Read the first row across. Delete the 6 from `246513` and you have `24513`. Delete the 4 instead and `26513` ranks as `25413`. The [full diagram of all 19 patterns](figures/hasse.png) shows why the five you kept are safe. **Five plus three makes eight.** That’s the most possible here.

## What’s actually new here (and who came first)

Hughes showed that mixing can win. This paper asks for the **largest possible gain** when you can choose both the starting list and the pattern everyone must contain.

To compare lists of different sizes, count the ways to keep half the positions, rounding down. Call these *middle choices*. With seven positions there are 35 ways to keep three. Hughes’s gain is one extra pattern per 35 middle choices.

Now imagine much longer lists. For every 100 middle choices, the best possible gain approaches **25 extra patterns** with two lengths, or **about 36.79** with no limit on lengths. The best level itself can be much smaller than 100 on this scale.

![Limiting gain bounds per 100 middle choices. The two-length curve peaks at 25 when the best level has 50. The unrestricted curve peaks near 36.79 when the best level is also about 36.79.](assets/gain-curves.png)

Look at the square on the dashed curve. The best single level gives 50 per 100. The two-length construction approaches 75. **The gap is 25**, a 50% improvement on that level. The curves show limiting bounds. For a finite list, the bound includes an extra term that shrinks as the list grows.

The leading terms of both upper bounds already appear in [Lester E. Dubins and Jim Pitman’s martingale inequalities (1980, §4)](https://doi.org/10.1007/BF00538887). [Theodore P. Hill and Robert P. Kertz (1983)](https://doi.org/10.1090/S0002-9947-1983-0697070-7) proved the matching optimal stopping theorem for arbitrarily dependent observations in the unit interval. In that problem you compare picking a value as you go with seeing the best value in hindsight.

This work handles repeated patterns, bounds the error for finite lists and builds permutation intervals that approach those same limits. **Hughes’s question about taking *all* patterns of one list remains open.** The upper bound carries over. The construction needs the freedom to choose a required pattern.

## How the proof works (no PhD required)

**Count a pattern just once.** In `2413`, the pairs `2, 4`, `2, 3` and `1, 3` all give `12`. Give each occurrence a third of a point. Now reveal positions in random order, one at a time. Each new pattern contains the previous one, so you can hit a member of your antichain at most once. The hard part is controlling how those fractions change when you add a position. That’s the deletion lemma.

**Where does the extra quarter come from?** Imagine the choices give distinct patterns and 50 of every 100 middle choices contain the required pattern. Keep those 50. At a longer length there are only 50 choices left per original 100, but now almost all qualify. If half of those are safe to add, you get 25 more.

There’s a catch. A longer pattern might contain a pattern you already took, even if you reached it by adding entries to a choice that failed. You need a way to tell the two groups apart.

**Give the early group a telltale mark.** In the simplest version, imagine arranging the numbers in a grid. One part of the grid, a *gate*, makes a special mark detectable from order alone. Take the early patterns with that mark and the later ones without it.

![A gate with the special diamond supports two successive triples of marks. A gate without it cannot support both, even in a longer pattern. Arrows give the reading order within each triple.](assets/gate.png)

Follow the arrows in each group of three. The gold diamond starts the second group. Other parts of the grid, called *anchors*, force a match to use the correct rows. For selections with enough of the grid intact, the marked pattern can’t hide inside one that lacks the mark. The paper calls these selections *good*. This sketch shows one gate with columns grouped together. The longer selection has more entries elsewhere.

The gate keeps the groups apart. Getting the right *number* of patterns in each group is harder. The paper uses the same grid to encode a puzzle about assigning compatible labels. On a good selection, finding the required pattern amounts to solving the puzzle. Keeping more entries gives you more options. Gates change which labels you may use, so different groups start qualifying at different lengths. [Section 6.5](paper.pdf#page=17) is where a skeptical reader can help most.

## The precise claim

The paper is [*Mixing lengths in intervals of permutation patterns*](paper.pdf), subtitled *A claimed proof of the best constants when both ends may be chosen*. [Section 2](paper.pdf#page=3) states the main results.

Write $\sigma\le\pi$ when a subsequence of $\pi$ has the relative order of $\sigma$. Put $n=|\pi|\ge1$ and $`[\sigma,\pi]=\{\tau:\sigma\le\tau\le\pi\}`$. The empty pattern is allowed. Each distinct permutation counts once.

- $R_s$ counts interval members of length $s$, and $R=\max_s R_s$.
- $w_r$ is the largest size of an antichain using **at most** $r$ lengths. Thus $w_1=R$. Write $w$ for unrestricted width. The *Sperner deficiency* is $w-R$.
- $B_n=\binom{n}{\lfloor n/2\rfloor}$ counts middle choices. Write $\lambda=R/B_n\in(0,1]$ and $\varepsilon_n=2^{n+1}/((n+1)B_n)$. Logarithms are natural unless a base is shown.

### Theorem 2.1 · Finite upper bounds verified in Lean

For every such interval and every integer $r\ge2$, set $G_r(x)=x(r-1)(1-x^{1/(r-1)})$ and $G(x)=x\log(1/x)$ for $0<x\le1$. The four bounds are

```math
\frac{w_r}{B_n}\le\lambda+G_r(\lambda)+\varepsilon_n,\quad
\frac{w}{B_n}\le\lambda+G(\lambda)+\varepsilon_n,
```

```math
\frac{w_r-R}{B_n}\le(1-1/r)^r+\varepsilon_n,\quad
\frac{w-R}{B_n}\le1/e+\varepsilon_n.
```

The chart plots $100G_2(x)$ and $100G(x)$ against $100x$, with the left endpoint drawn by continuity. For general $r$, the maxima of $G_r$ and $G$ occur at $x=(1-1/r)^{r-1}$ and $x=1/e$, respectively. The earlier probability bounds correspond to the **width** terms $x+G_r(x)$ and $x+G(x)$ before subtracting the baseline $x$. The permutation argument supplies the finite error.

### Theorem 2.3 · Matching lower bounds verified in Lean

For each fixed $\lambda\in(0,1)$ there is **one sequence** of intervals, one for every top length $n$, with $R/B_n\to\lambda$ and, simultaneously for every fixed $r\ge2$,

```math
\frac{w_r}{B_n}\to\lambda+G_r(\lambda),\quad
\frac{w}{B_n}\to\lambda+G(\lambda).
```

Thus, maximizing over $\sigma\le\pi$ with $|\pi|=n$ **before** taking each limit, we get

```math
\begin{aligned}
\lim_{n\to\infty}\max\frac{w_r-R}{B_n}&=(1-1/r)^r,\\[2pt]
\lim_{n\to\infty}\max\frac{w-R}{B_n}&=1/e.
\end{aligned}
```

[Lean](lean/) checks both limits. The lower bounds give $o(1)$ with no matching error rate. The exact maximum for a given $n$ remains open. The paper gives no finite example attaining a limiting constant.

**Related problems.** [mitsake-math](https://github.com/mitsake-math/permutation-pattern-width) already gave intervals with $w/R$ of order $\sqrt n$, settling the unbounded ratio question. For $\sigma=\varnothing$, the lower bound cited in §11 has order $B_n/n$, against the upper bound $(1/e+o(1))B_n$ here. [McNamara and Steingrímsson](https://arxiv.org/abs/1305.5569) posed the interval question. [Elizalde and McNamara](https://arxiv.org/abs/1508.05963) proved strong Sperner for **consecutive** patterns, a different order.

## Proof details

<details>
<summary><strong>§§3–4 · Deletion, the area bound and what near-equality forces</strong></summary>

Reveal positions in uniformly random order. Write $S_s$ for the first $s$ positions, $\tau_s$ for their pattern in original position order, and $f_s$ for $1/\operatorname{occ}(\tau_s)$ inside the interval and zero outside. Occurrences count position sets in $\pi$. Then $\rho_s=\mathbb E f_s=R_s/\binom ns$.

**Lemma 3.1.** For $1\le s\le n$, deleting a uniform element of a uniform $s$-set gives

$`\displaystyle \Delta_s=\mathbb E[(f_{s-1}-f_s)_+]\le\frac{1-\rho_s}{s}.`$

Fix two different occurrences of the same pattern. There is at most one index at which deleting the corresponding entry in both leaves identical position sets. Counting these collisions controls the total loss. Lemma 3.2 and summation by parts bound normalized width by the area under $u\mapsto\min(1,\lambda/u)$ on $(0,1]$, plus $\varepsilon_n$. At most $r$ lengths give at most $r$ rectangles evaluated at their right endpoints. The optimal endpoints are $\theta_i=\lambda^{(r-i)/(r-1)}$ for $1\le i\le r$ and $r\ge2$. [Compare the areas for two, four and all lengths at a fixed baseline.](figures/rectangles.png)

**Theorems 4.1 and 4.2 (paper only).** Put $v_s=(2s-n)/\sqrt n$ and $g(v)=e^{-v^2/2}$. Suppose $R/B_n\to\lambda\in(0,1)$ and the normalized sizes of the chosen antichains tend to the corresponding width bound without its error. In either regime, with probability tending to one the chain hits the antichain at a pattern having just one occurrence.

- **Unrestricted.** The standardized hit length converges in distribution to the law with CDF $F_\lambda(v)=0$ for $v<0$ and $F_\lambda(v)=\min(1,\lambda e^{v^2/2})$ for $v\ge0$. Uniformly on compact subsets of $v_s\in(0,\infty)$, $R_s/B_n=\min(\lambda,g(v_s))+o(1)$ and $`\mathbb E|f_s-\mathbf1_{\{\text{hit by }s\}}|=o(1)`$. [See the profile.](figures/profile.png)
- **At most $r$ lengths, fixed $r\ge2$.** Eventually exactly $r$ lengths occur. In increasing order their standardized values tend to $u_i=\sqrt{2\log(\theta_i/\lambda)}$. Hit probabilities tend to $\theta_i-\theta_{i-1}$, with $\theta_0=0$.

Remark 2.2 extends the paper’s upper and near-equality arguments to nonempty upward closed families of patterns of $\pi$. Lean covers intervals.

</details>

<details>
<summary><strong>§5 · Which level profiles can occur, and how thresholds give an antichain</strong></summary>

**Theorem 5.1 (claimed).** A profile is a nondecreasing, right-continuous $F:\mathbb R\to[0,1]$ with no endpoint conditions. A sequence has profile $F$ if $\rho_{s(n)}\to F(v)$ whenever $v_{s(n)}\to v$ at a continuity point. For $r\ge1$, take the supremum over $0\le u_1<\cdots<u_r$. Put $a_0=0$ and $a_i=F(u_i)$ for $1\le i\le r$. Define

$`\displaystyle U_r(F)=\sup_{u_1,\ldots,u_r}\sum_{i=1}^r g(u_i)(a_i-a_{i-1}),`$

$`\displaystyle U(F)=\int_0^\infty v g(v)F(v)\,dv.`$

Every sequence with $n\to\infty$ has a subsequence with a profile. Along any sequence with profile $F$, the claim gives $R/B_n\to U_1(F)$, $\limsup w_r/B_n\le U_r(F)$ and $\limsup w/B_n\le U(F)$. Conversely, for every such $F$ it claims intervals for all sufficiently large $n$ attaining both bounds in the limit for every fixed $r$ and unrestricted width simultaneously. Using $F_\lambda$ from §4 gives Theorem 2.3.

**Lemma 5.2 (the proposed construction).** Fix $\ell$ distinguished positions, a threshold $t_A\in\mathbb R$ for each word $A\subseteq[\ell]$ and $0<\delta<1$. Here $A$ records which distinguished positions survive. Require $A\subseteq A'\Rightarrow t_A\ge t_{A'}$. For all sufficiently large $n$ the lemma claims an interval and a family of good selections with the following properties.

1. At most $\delta B_n$ position sets are outside the family. Different good sets have different patterns.
2. Containment between good patterns forces inclusion of their words in the same direction.
3. Among uniform $s$-sets conditioned on a feasible word $A$, the probability of containing $\sigma$ is at most $\delta$ for $v_s\le t_A-\delta$ and at least $1-\delta$ for $v_s\ge t_A+\delta$.

Group words by increasing threshold and assign successive groups strictly increasing lengths just beyond their thresholds. Keep qualifying good patterns there. A shorter selected pattern embedding into a longer one would force its threshold to be at least as high, contradicting the grouping. Approximating $F$ by increasingly fine menus is the remaining step.

</details>

<details>
<summary><strong>§§6–7 · The random constraint problem and the second moment</strong></summary>

Take a bipartite graph with $h=dh'$ vertices on each side, split into $d$ equal classes per side. Each left/right class pair receives an independent uniform perfect matching. Let $\kappa$ tend to infinity through integers. Set $D=2^\kappa+1$, $d=2\kappa$, $\alpha=hd/D^2$ and $N=hdD^2=\alpha D^4$.

Each edge has a $D\times D$ table. Sites open independently with probability $p=1/2+O(D^{-2})$. An assignment chooses one available label per vertex and solves the system if every edge’s selected site is open. Each vertex has $`D_v\in\{D-1,D\}`$ available labels except one right vertex, the hub, with $D_v\ge c_0D$ for fixed $c_0>0$.

Count only **canonical** solutions $Z$. No single label may be lowered while preserving a solution. On one edge, lowering the left label and changing the right label to any other available label must also fail. The lexicographically least solution, if one exists, is canonical. With $q=p^d\sim D^{-2}$, write

$`\displaystyle M=e^{-3\alpha/8}\prod_v\frac{1-(1-q)^{D_v}}{\sqrt q}.`$

**Lemma 6.4 ([moments in Lean](lean/PatternAntichains/AsymptoticMoments.lean)).** As $D\to\infty$, for $\alpha,M$ in fixed compact subsets of $(0,\infty)$ and a fixed bound on $D^2|p-1/2|$,

$`\displaystyle \mathbb E_p Z=M+o(1),`$

$`\displaystyle \mathbb E_G\mathbb E_p Z^2\le M+M^2e^\alpha+o(1).`$

The first estimate is uniform in the graph. The second averages over graphs. In §6.4 two canonical solutions cannot disagree on a connected component of size one or two in the disagreement graph. In [§6.5](paper.pdf#page=17), $k_1,k_2$ count agreements on the left and right. The tail for large $k_2$ gets a first-moment estimate. The cutoff $k_2\le h/((1/p-1)d)$ must stay inside the squared-weight expectation in Step 3. An untruncated estimate there fails.

**Proposition 7.1 (paper version).** Let $N_{\rm open}$ count open sites and $V=(2N_{\rm open}-N)/\sqrt N$. With $\alpha$ in a fixed compact subset of $(0,\infty)$, tune $`M(1/2)=\exp(\alpha/2-\sqrt\alpha\,t+o(1))`$. At $p=1/2$ the graph-averaged probability of no solution with $V\ge t+\gamma$, and that of a solution with $V\le t-\gamma$, are each at most $`e^{-\sqrt\alpha\,\gamma}+o(1)`$ for fixed $\gamma>0$ and bounded $t$. The likelihood-ratio argument compares $1/2$ with $(1-D^{-2})/2$. Its cancellation needs the exact factor $e^\alpha$ in §6.5. [Lean bounds the two tails together](lean/PatternAntichains/UniformThreshold.lean) by twice the displayed leading term plus a vanishing error.

</details>

<details>
<summary><strong>§§7–9 · Encoding, the hub and the order of the parameters</strong></summary>

**A grid becomes a permutation.** Read marked cells by increasing row, breaking ties by decreasing column. Give them values by increasing column, breaking ties by increasing row. The [array](figures/array.png) uses anchors to fix the bands, ties to enforce consistent labels, and one ordinary core mark per table site. On good selections the decreasing runs of the pattern and increasing runs of its inverse recover rows and columns. This uses the grid idea of Albert, Coleman, Flynn and Leader.

**One gate per distinguished position.** For covered subsets of the array, Lemma 8.5 equates containment of $\sigma$ with solvability using a hub class $I\subseteq A$. Lemma 8.6 forces the corresponding word inclusion by two successive triples. The [paper’s gate diagram](figures/gate.png) shows the ties and core marks. Give class $I$ a share of hub labels proportional to $`e^{-\sqrt\alpha\,t_I}`$, up to rounding. Then

$`\displaystyle \widehat t_A=-\frac{1}{\sqrt\alpha}\log\sum_{I\subseteq A}e^{-\sqrt\alpha\,t_I},`$

$`\displaystyle t_A-\frac{\ell\log2}{\sqrt\alpha}\le\widehat t_A\le t_A.`$

**Fix the menu and accuracy first.** Take $\gamma=\delta/8$. Let $c_\ast$ be half the least standard normal mass among the intervals $[t_A-6\gamma,t_A-4\gamma]$ and $[t_A+4\gamma,t_A+6\gamma]$ over all words. Choose $K\ge1$ with $\ell\log2/\sqrt K\le\gamma$ and $2^{\ell+1}e^{-\sqrt K\gamma}\le\delta c_\ast/2$. Fix the graph and label bounds for $K\le\alpha\le32K$. For sufficiently large $n$, take the largest $D=2^\kappa+1$ with $n\ge2KD^4$ and set

$`\displaystyle h'=\left\lfloor\frac{n-\lceil n^{9/10}\rceil}{d^2D^2}\right\rfloor, \quad L=2\lceil200\log_2D\rceil.`$

The array has $N+O(D^3\log D)$ marks, with $n-N\sim n^{9/10}$. Reserve pieces in a skew sum bring the top to length $n$. Section 9 selects a single graph that works for all words at that $n$, then uses monotonicity and the central limit theorem to pass from independent coin tosses to fixed sizes. **Only for fixed menu and accuracy** does Lemma 5.2 give $|\sigma|=\Theta(\sqrt n)$. The menus change in Theorems 5.1 and 2.3.

</details>

## How to verify the results

### Small finite checks

From the repository root, use Python 3.10 or later with the standard library and assertions enabled. The suite took about 30 seconds on two CPUs.

```sh
python checks/run_all.py
```

Compare with [the recorded output](checks/output.txt). Each script can also run on its own.

| Check | What to look for |
| --- | --- |
| [Upper bound](checks/upper_bound.py) | Hughes’s width 8. All 873 tops of lengths 1–6, with 3,491 interval tests, then 1,100 sampled tops of lengths 7–9 with 4,400 tests. Exact deletion arithmetic, matching for widths, floating-point bound comparisons. Both groups check $w$ and $w_2$. The small tops also check $w_3$. |
| [Canonical solutions](checks/canonical.py) | All 65,536 tables for each of two label configurations, with 32,377 and 20,464 solvable respectively. Then 3,321 assignment pairs with three labels. |
| [Array](checks/array.py) | 200 reserve samples and three small arrays at $D=3,4,3$. In 24 repaired good sets per array, containment and solvability agree in all cases. This does not test how likely goodness is. |
| [Far pairs](checks/far_weight.py) | In the simplified binomial calculation with target $\alpha=1$, the moderate-pair weight is 3.026 at $D=129$ and 2.723 at $D=16385$. The corresponding $e^\alpha$ values are 2.721 and 2.718. |

The finite error is large in tiny examples. The lower-bound estimates as written need top lengths beyond roughly $10^{373}$, in practice far larger ([Remark 6.3](paper.pdf#page=14)). That scale comes from an estimate in the proof. None of these tests establishes the limiting construction.

### Lean 4 and Mathlib

[Setup and proof guide](lean/README.md) · [Main declarations](lean/PatternAntichains.lean) · [Statement comparison](STATEMENTS.md) · [How the constructions differ](lean/CONSTRUCTION.md)

Use [elan](https://github.com/leanprover/elan) or Lean 4.24.0. The [manifest](lean/lake-manifest.json) pins Mathlib v4.24.0. Allow 12 GB of free space and a network connection for the initial downloads. See the [build notes](lean/README.md#check-the-result) for timings. From the repository root run

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Reader.lean
```

Compare the output of [the audit](lean/Audit.lean) with [AXIOMS.txt](lean/AXIOMS.txt). The listed axioms are `propext`, `Classical.choice` and `Quot.sound`. [Reader.lean](lean/Reader.lean) checks the meanings of the maxima and restates the bounds and the simultaneous limits.

Lean checks Lemma 3.1, all four inequalities of Theorem 2.1, $\varepsilon_n\le\sqrt{32/(n+1)}$, convergence to zero and both parts of Theorem 2.3. The sharper estimate $\varepsilon_n\sim\sqrt{2\pi/n}$ is in the paper only.

Lean uses a different argument after deletion and builds the examples with wider tiles and a simpler bound on chains. **The formal proof has a narrower scope than the paper.** It leaves out the near-equality theorems (4.1 and 4.2), general profiles (5.1), upward closed families (Remark 2.2) and the $\Theta(\sqrt n)$ bottom length in Lemma 5.2.

## Repository map

| Start here | Contents |
| --- | --- |
| [Paper](paper.pdf) · [LaTeX source](paper.tex) | §1 gives the examples. §§2–5 give the theorems and reductions. §§6–9 propose the construction. §§10–12 cover checks, prior work and provenance. |
| [Original figures](figures/) · [Plotting script](figures/figures.py) | Run `python figures/figures.py` with NumPy and Matplotlib to regenerate the paper’s five PDF and PNG figures. [README illustrations](assets/) are separate. |
| [Checks](checks/) · [Runner](checks/run_all.py) | Four finite tests and their reference output. |
| [Lean project](lean/) · [Proof modules](lean/PatternAntichains/) | Definitions, proof scripts, small examples and audit. |
| [Credits](CREDITS.md) · [Citation](CITATION.cff) | Sources and attribution. Please credit the AI agents and distinguish the checked results from the rest of the unrefereed paper. |

**Found a gap or an earlier result?** Please [open an issue](https://github.com/goblinworkbench/pattern-antichains/issues). A line number or a reference would help, especially for the second moment in §6.5.

## Credits and licenses

Directed by Mitchel Tighe ([@MitchelTighe](https://github.com/MitchelTighe)) and published by Goblin Workbench. On the night of December 25–26, 2026, two GPT-6.3 Astra agents were asked to find and prove something new. They chose the question and tried to break each other’s arguments. Claude models contributed ideas, reviewed the work and wrote the paper and scripts from the two manuscripts. Gemini also reviewed the work and compared the formal statements with the paper.

The work draws on ideas and questions from Tyler B. Hughes, Peter R. W. McNamara, Einar Steingrímsson, Sergi Elizalde, Vincent Vatter, mitsake-math, M. H. Albert, Micah Coleman, Ryan Flynn, Imre Leader and others. [CREDITS.md](CREDITS.md) details those contributions and the earlier probability results. The cited researchers have neither seen nor endorsed this work.

The paper, documentation and figures are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). The code is licensed under [MIT](LICENSE-MIT.txt).
