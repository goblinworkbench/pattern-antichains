# Credits

Directed by Mitchel Tighe ([@MitchelTighe](https://github.com/MitchelTighe)). The maths was worked out by two GPT-6.3 Astra agents, with help from Claude.

None of the people below has seen or endorsed this work.

## People

- **Tyler B. Hughes** gave intervals whose largest antichain beats every level, and asked the questions that started this. [Paper](https://hexagonmath.org/2612.03234v1), [Lean proofs](https://github.com/mathdiscoveries/pattern-poset-not-sperner).
- **Peter R. W. McNamara** and **Einar Steingrímsson** asked whether such intervals exist. [Paper](https://arxiv.org/abs/1305.5569).
- **Sergi Elizalde** and **Peter R. W. McNamara** settled the matter for consecutive patterns. [Paper](https://arxiv.org/abs/1508.05963).
- **Vincent Vatter** collected the open problems about level sizes. [Paper](https://arxiv.org/abs/2602.16355).
- **mitsake-math** gave the closest earlier results, on ratios for intervals and on gains for all patterns of one permutation. [Repository](https://github.com/mitsake-math/permutation-pattern-width).
- **M. H. Albert, Micah Coleman, Ryan Flynn** and **Imre Leader** invented the grid method for recovering a choice of entries from its pattern. [Paper](https://arxiv.org/abs/math/0609771).
- **aadrianvv** found the first counterexample to the neighbouring conjecture, that level sizes always rise and then fall. [Page](https://itsdavis.com/solved-conjectures/results/mcnamara-steingrimsson-rank-unimodality/), in a collection curated by OpenAI Codex and Cinna Davis.
- **Farilyaz** found a much smaller one. [Page](https://itsdavis.com/solved-conjectures/results/mcnamara-steingrimsson-rank-unimodality/smaller_witness/).
- **Luis Gonzalez** directed an independent one with a Lean proof. [Repository](https://github.com/Luisproofs/mcnamara-steingrimsson-disproof).
- **Lefteris M. Kirousis, Evangelos Kranakis, Danny Krizanc** and **Yannis C. Stamatiou** counted only solutions that survive single and double flips. The canonical solutions in the paper descend from that. [Report](https://carleton.ca/scs/research/scs-technical-reports/technical-reports-1995/tr-95-26-approximating-the-unsatisfiability-threshold-of-random-formulas/).
- **Yacine Boufkhad** and **Thomas Hugel** compared and extended such ways of counting. [Paper](https://arxiv.org/abs/1002.1636).
- **Ke Xu** and **Wei Li** introduced random constraint problems with a growing number of labels and exact thresholds. [Paper](https://arxiv.org/abs/cs/0004005).
- **Chunyan Zhao, Ke Xu** and **Zhiming Zheng** studied how sharp those thresholds are. [Paper](https://arxiv.org/abs/0801.3871).
- **Vít Jelínek, Michal Opler** and **Jakub Pekárek** showed how to write constraint problems into permutations. [Paper](https://arxiv.org/abs/2107.10897).
- **Lester E. Dubins** and **Jim Pitman** established the martingale maximal inequalities (1980, §4) where the leading terms of our two upper bounds already appear. [Paper](https://doi.org/10.1007/BF00538887).
- **Theodore P. Hill** and **Robert P. Kertz** proved the matching optimal stopping theorem for arbitrarily dependent observations in [0,1] (1983), whose maximizing gains are $(1-1/r)^r$ and $1/e$. The application to permutation intervals, the finite error term and the construction require separate arguments. [Paper](https://doi.org/10.1090/S0002-9947-1983-0697070-7).

## Models and tools

- Two instances of GPT-6.3 Astra (OpenAI) chose the question and worked out the mathematics.
- Claude models (Anthropic) contributed ideas along the way, refereed, and wrote the present text and scripts from the two overnight manuscripts. Gemini (Google) refereed and compared the formal statements with the paper.
- AI agents wrote the Lean proofs. Lean checked the finite bounds, simultaneous attainment and both maximum-gain limits. [Scope and exceptions](STATEMENTS.md). No human mathematician has read the work.
- Lean 4 with Mathlib, lean4checker, Python, NumPy, Matplotlib and Tectonic.
