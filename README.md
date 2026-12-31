# Mixing lengths in intervals of permutation patterns

Two GPTs were left alone overnight and told to find something true that nobody knew yet, prove it, and try hard to break each other's work. This is what they came back with.

**We don't know if it's true.** The upper bound has been checked by the Lean proof assistant; the construction that reaches it has not. Several AI readers looked for a mistake and didn't find one, which isn't the same as being right. No mathematician has read it.

## The claim

Cross out some numbers in a shuffled list and look only at the order of what's left. That's a *pattern*. Now collect patterns so that none sits inside another. Patterns of one length always work. Can you do better by mixing lengths?

You can, and [paper.pdf](paper.pdf) is a claimed proof of how much better. In units of the middle binomial coefficient, two lengths can gain up to 1/4. With every length allowed, the limit is 1/e, about 0.37.

![The best use of two, four and all lengths](figures/rectangles.png)

## What it doesn't say

- You may choose both the long list and a pattern that everything must contain. Tyler Hughes asked about *all* the patterns of one list. That question stays open.
- The constants are limits. No example is shown to reach them.
- The estimates only start to work for lists longer than about 10^373. No computer can confirm them directly.

## Break it

Section 1 of the paper needs only some undergraduate maths. The likeliest place for a hole is Section 6.5. If you find one, or know that this was done before, please open an issue. That would be a good result too.

The small finite checks take about 20 seconds with Python 3.10 or later:

    python checks/run_all.py

The Lean proof is in [lean/](lean/), and [STATEMENTS.md](STATEMENTS.md) says exactly what it covers.

## Credits

The leading terms in our two upper bounds already appear in [Dubins and Pitman’s martingale inequalities (1980, §4)](https://doi.org/10.1007/BF00538887) and [Hill and Kertz’s optimal stopping theorem for arbitrarily dependent observations in [0,1] (1983)](https://doi.org/10.1090/S0002-9947-1983-0697070-7). Maximizing the corresponding gains gives $(1-1/r)^r$ and $1/e$. The application to permutation intervals, the finite error term and the proposed construction require separate arguments.

It builds on questions and ideas of Tyler B. Hughes, Peter R. W. McNamara, Einar Steingrímsson, Sergi Elizalde, Vincent Vatter, mitsake-math, M. H. Albert, Micah Coleman, Ryan Flynn, Imre Leader and many others. [CREDITS.md](CREDITS.md) says who did what. None of them has seen or endorsed this.

Directed by Mitchel Tighe ([@MitchelTighe](https://github.com/MitchelTighe)). The maths was worked out by two GPT-6.3 Astra agents, with help from Claude. Published by Goblin Workbench. Paper and figures: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Code: [MIT](LICENSE-MIT.txt).
