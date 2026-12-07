# Classical Simulations of Communication Channels (`arXiv:2101.10985v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Classical simulations of communication channels*
- **Author(s)**: Péter E. Frenkel
- **Copyright**: Copyright © 2021 Péter E. Frenkel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.10985 (`arXiv:2101.10985v4`); DOI: https://doi.org/10.22331/q-2022-06-29-751; Quantum 6, 751 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers every numbered definition, proposition, lemma, theorem, and
corollary of `arXiv:2101.10985v4` (`main.tex`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms and no external theorem
axiomatizations:

- **Introduction**: stochastic and `0`-`1` stochastic transition matrices, communication channels,
  simulation via shared randomness (`convexHull ℝ`), channel equivalence, classical channels,
  quantum channels, `δ`-noisy classical channels, and signalling dimension (`signDim`).
- **Section 1.1 (`GeneralProbabilistic.lean`, `MinkowskiAsymmetry.lean`)**:
  convex-body state spaces, affine and linear dimension, effects and extremal partitions of unity,
  information storability (`infStor`), Minkowski measure of asymmetry (`asymm`),
  Proposition 1.1 (``), Theorem 1.2 (``),
  Proposition 1.3 (``), and Corollary 1.4 (regular octahedron).
- **Section 1.2 (`NoisyBalls.lean`)**:
  `δ`-noisy channels of convex bodies, `L^{n/(n-1)}` unit balls for even `n`, generalized Lorentz
  bracket, and Theorem 1.5 (``) for `L^{n/(n-1)}` unit balls and ellipsoids.
- **Section 2 (`MixedDiscriminant.lean`, `NoisyQuantum.lean`)**:
  `K`-noisy and `(K_1, ..., K_l)`-noisy classical and quantum channels, complex mixed discriminant
  (`\eqref{*}`), Bapat's inequality (`\eqref{**}`), Lemmas 2.1–2.3 (``, ``,
  ``), the von Neumann trace inequality, and Theorem 2.4 (``).
- **Section 3 & Subsection 3.1 (`NoiselessSimulation.lean`, `PartialReplacer.lean`)**:
  equivalence of noiseless quantum and classical channels, Theorem 3.1 (``),
  Corollary 3.2 (``), the Doolittle–Chitambar signalling-dimension lower bound
  (`\eqref{dcbounds}`), and Proposition 3.3 (``) for partial replacer and partial
  depolarization channels.

Section 4 (`Future research`) poses an open question unifying Holevo's bound with classical
simulations and contains no compiled theorem or proposition to formalize.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2101_10985.Defs`](Papers/arxiv_2101_10985/Defs.lean) | Channels, simulation, `signDim`, `simplex`, noisy channels |
| [`Papers.arxiv_2101_10985.GeneralProbabilistic`](Papers/arxiv_2101_10985/GeneralProbabilistic.lean) | Section 1.1: Prop 1.1 (`rang`) and Thm 1.2 (`signdim`) |
| [`Papers.arxiv_2101_10985.MinkowskiAsymmetry`](Papers/arxiv_2101_10985/MinkowskiAsymmetry.lean) | Section 1.1: Prop 1.3 (`MK`) and Cor 1.4 (octahedron) |
| [`Papers.arxiv_2101_10985.NoisyBalls`](Papers/arxiv_2101_10985/NoisyBalls.lean) | Section 1.2: Thm 1.5 (`ball`, `L^{n/(n-1)}` balls & ellipsoids) |
| [`Papers.arxiv_2101_10985.MixedDiscriminant`](Papers/arxiv_2101_10985/MixedDiscriminant.lean) | Section 2: mixed discriminant, Bapat (`\eqref{**}`), Lemmas 2.1–2.3 |
| [`Papers.arxiv_2101_10985.NoisyQuantum`](Papers/arxiv_2101_10985/NoisyQuantum.lean) | Section 2: von Neumann inequality, majorization, Thm 2.4 (`main`) |
| [`Papers.arxiv_2101_10985.NoiselessSimulation`](Papers/arxiv_2101_10985/NoiselessSimulation.lean) | Section 3: `[FW, Theorem 3]`, Thm 3.1 (`noiseless`), Cor 3.2 (`cor`) |
| [`Papers.arxiv_2101_10985.PartialReplacer`](Papers/arxiv_2101_10985/PartialReplacer.lean) | Subsection 3.1: `\eqref{dcbounds}` and Prop 3.3 (`depol`) |
| [`Papers.arxiv_2101_10985`](Papers/arxiv_2101_10985/) | Top-level re-export module |
