# Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic Guarantees

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hamid Reza Feyzmahdavian** and **Mikael Johansson**,
*Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic Guarantees*,
`arXiv:2109.04522v2` (2021).

## Source & Attribution

- **Title**: *Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic Guarantees*
- **Author(s)**: Hamid Reza Feyzmahdavian, Mikael Johansson
- **Copyright**: Copyright © 2021 Hamid Reza Feyzmahdavian, Mikael Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04522 (`arXiv:2109.04522v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2109_04522` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture hypotheses.

Every formal definition, standing assumption, lemma, theorem, corollary, example, and appendix
proof across Sections 2–4 and Appendices A–F of `arXiv:2109.04522v2` is formalized on shared
Hilbert-space, convex-analysis, variational-analysis, and measure-theoretic probability carriers
(`TauCeti.HasLipschitzGrad`, `StrongConvexOn`, `TauCeti.proximalMap`, `TauCeti.proxGradStep`,
`TauCeti.erealCompositeObj`, `TauCeti.compositeObj`, `Optimization.metricProj`, `PiLp 2`,
`Matrix.weightedBlockMaxNorm`, `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.iIndepFun`,
`ProbabilityTheory.uniformOn`, and `TauCeti.Probability.rademacherMeasure`):

- **Section 2 & Appendix A** (*Lyapunov Analysis for Optimization Algorithms*): synchronous and
  constant-delay gradient descent recurrences on arbitrary real inner product spaces for strongly
  convex and convex `L`-smooth functions (Lemmas A.1–A.2 and Equations (1)–(4)).
- **Section 3 & Appendix B** (*Novel Sequence Results for Asynchronous Iterations*): geometric
  convergence under bounded delays (Lemma 3.1), asymptotic convergence when `k - τ_k → +∞`
  (Lemma 3.2), comparison-function convergence rates (Lemma 3.3), polynomial convergence under
  linearly growing delays `τ_k ≤ α k + β` (Corollary 3.4), and weighted telescoping bounds for
  delayed-sum recurrences (Lemma 3.5).
- **Subsection 4.1 & Appendix C** (*Proximal Incremental Aggregated Gradient Method*): proximal
  three-point and delayed sufficient-descent inequalities (Lemmas C.1–C.2), `O(1 / k)` ergodic and
  last-iterate suboptimality bounds and complexity in the convex smooth case (Lemma 4.3, Theorem
  4.4), deterministic cyclic delay schedules (`τ = n - 1`), and global linear convergence and
  `O(Q (τ + 1) log(1 / ε))` complexity under quadratic functional growth (Assumption 4.6, Lemma
  4.7, Theorem 4.8).
- **Subsection 4.2 & Appendix D** (*Asynchronous SGD*): constructive asynchronous SGD iterates on
  separable real Hilbert spaces with delay-adaptive step sizes, `M`-worker average-delay bound
  `τ_ave ≤ M - 1` (Remark 4.13), delayed-drift variance decomposition and one-step Lyapunov
  recurrences (Lemma D.1, Lemma 4.14), average-delay convergence rates (Theorem 4.15), iteration
  complexity bounds (Theorem 4.16), fixed-horizon step-size rates (Theorem 4.17), and smooth
  non-convex delay-adaptive convergence (Subsection 4.2.1).
- **Subsection 4.3 & Appendix E** (*Asynchronous Coordinate Update Methods*): ARock asynchronous
  Krasnosel'skiĭ–Mann iteration on block Hilbert spaces `PiLp 2 B` under uniform block sampling
  `ProbabilityTheory.uniformOn Set.univ`, expected squared read-error and cross inner-product
  bounds (Lemmas E.1–E.2), one-step Lyapunov recurrence (Lemma 4.19), linear convergence rate and
  iteration complexity (Theorem 4.20), and specialization to composite asynchronous coordinate
  descent with separable extended-real regularizers.
- **Subsection 4.4 & Appendix F** (*A Lyapunov Approach to Analysis of Totally Asynchronous
  Iterations*): weighted block-maximum norm `blockMaxNorm` on finite products of normed spaces (and
  its equivalence with `Matrix.weightedBlockMaxNorm`), asynchronous block iterations under total
  asynchronism (Assumption 4.24, Theorem 4.27), partial asynchronism (Assumption 4.25, Theorem
  4.28), general rate comparison functions (Theorem 4.29), and polynomial convergence under
  linearly growing communication delays.

The bibliographic comparison remarks in Subsections 4.1.1, 4.2.1, and 4.3.1 that quote intermediate
recurrences from external articles (`[Tseng:14]`, `[Gurbuzbalaban:17]`, `[AFJ:16]`, `[Vanli:18]`,
`[Karimireddy:2020]`, `[Peng:16]`) are addressed at the scalar-sequence level by Lemma 3.1 and
Lemma 3.5 in `Sequences.lean`, while Subsection 4.2.1's delay-adaptive non-convex asynchronous SGD
recurrence and rate are proved directly from `TauCeti.HasLipschitzGrad` and
`HasBoundedVarianceOracle`. Each algorithmic section includes an explicit non-degenerate
intended-domain witness verifying joint satisfiability of all hypotheses.

## Module Mapping

| Module | Paper Sections | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2109_04522/ProbTools.lean` | Appendix E.1 | Young, Jensen, polarization, `PiLp 2` block-coordinate, and Bochner expectation/independence lemmas |
| `Papers/arxiv_2109_04522/Motivation.lean` | Section 2, Appendix A | Synchronous and constant-delay gradient descent Lyapunov recurrences (`delayedGradIter`, Lemmas A.1–A.2) |
| `Papers/arxiv_2109_04522/Sequences.lean` | Section 3, Appendix B | Delayed-maximum and delayed-sum scalar sequence convergence (`delayedMax`, `cumProd`, Lemmas 3.1–3.3, Corollary 3.4, Lemma 3.5) |
| `Papers/arxiv_2109_04522/PIAGRecurrence.lean` | Subsection 4.1, Appendix C | Finite-sum composite model, PIAG iterates, cyclic schedules, `HasQuadraticGrowth`, and Lemmas C.1–C.2 |
| `Papers/arxiv_2109_04522/PIAGConvergence.lean` | Subsection 4.1, Appendix C | Convex `O(1 / k)` and quadratic-growth linear convergence and complexity for PIAG (Lemmas 4.3, 4.7; Theorems 4.4, 4.8) |
| `Papers/arxiv_2109_04522/AsyncSGDRecurrence.lean` | Subsection 4.2, Appendix D | Constructive `asyncSGDIter`, measurable past-prefix factorization, delayed-drift bound, Lemma D.1, Lemma 4.14, non-convex recurrence |
| `Papers/arxiv_2109_04522/AsyncSGDConvergence.lean` | Subsection 4.2, Subsection 4.2.1, Appendix D | Remark 4.13 (`τ_ave ≤ M - 1`), Theorems 4.15–4.17, smooth non-convex rate, Rademacher witness |
| `Papers/arxiv_2109_04522/ARockReadError.lean` | Subsection 4.3, Appendix E | Euclidean pseudo-contractions, `arockIter` / `arockRead`, prefix factorization, Assumption 4.18, Lemmas E.1–E.2 |
| `Papers/arxiv_2109_04522/ARockConvergence.lean` | Subsection 4.3, Appendix E | Lemma 4.19, Theorem 4.20, separable proximal decomposition, asynchronous coordinate descent rate |
| `Papers/arxiv_2109_04522/BlockMaxContraction.lean` | Subsection 4.4, Appendix F | `blockMaxNorm`, total/partial asynchronism, Lemma 4.26, Theorems 4.27–4.29, linear-delay polynomial rate |
| `Papers/arxiv_2109_04522.lean` | All | Top-level paper export module |
