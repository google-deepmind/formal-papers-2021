# Formalization of `arXiv:2107.00461`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Paper: Dmitry Gayfulin, *On the derivative of the Minkowski question-mark function*, `arXiv:2107.00461` (DOI: `10.1070/im9039`, *Izvestiya: Mathematics*).

### 1. Missing lower-bound hypothesis on `c_k` in Lemmas 4.3 and 4.4

- **Location**: `main.tex`, Section 4.2, Lemma 4.3 (label `philowest`, equation `genest`, proof step `beforelog`), and Section 4.3, Lemma 4.4 (label `mainlowest`, equation `mainlowineq`).
- **Issue**: In the proof of Lemma 4.3 (label `philowest`), after substituting the block maximum $M_k = c_k \sqrt{t_{k-1} \log t_0}$ into the pre-logarithm inequality (`beforelog`), the logarithm $\log\bigl(c_k \sqrt{t_{k-1}\log t_0}/4\bigr)$ is replaced by $\frac{1}{2}\log t_0 \cdot (1 + o(\varepsilon^4))$ without assuming any lower bound on $c_k$. When $c_k$ decays rapidly as $t_0 \to \infty$ (for example, when $x$ has bounded partial quotients, so $M_k = O(1)$ and $c_k = O(1/\sqrt{t_{k-1}\log t_0})$), the quantity $\log(M_k/4)$ remains bounded while the right-hand side of the lower estimate (`genest`) grows like $\Theta(t_0 \log t_0)$ (for bounded $M_k$, the term $(\kappa_1 - 1)(t_{k-1} - t_k)\sqrt{\log t_0}/(c_k\sqrt{t_{k-1}}\log 2)$ is $\Theta(t_0 \log t_0)$ whereas $\varphi^{(1)}(B_k) + f_k\sqrt{t_{k-1}\log t_0} = O(t_0)$). Consequently, both unguarded estimates (`genest` in Lemma 4.3 and `mainlowineq` in Lemma 4.4) fail as stated under the standing hypotheses of Section 4 ($x \in (0,1)$ irrational, $?'(x) = 0$, digits in $\{1\} \cup [12, \infty)$, and block uniformity `sbkass`).
- **Counterexample**: Formalized in `Papers/arxiv-2107.00461/BlocksErrata.lean`:
  - `Papers.arxiv_2107_00461.counterexample_blocks_unguarded`
  - `Papers.arxiv_2107_00461.counterexample_philowest_unguarded`
  - `Papers.arxiv_2107_00461.counterexample_mainlowest_unguarded`

  For any $\varepsilon > 0$, choosing integers $C \ge 12$ and $n \ge 1$ so that the periodic block $P = (C, 1, \dots, 1)$ of length $n + 1$ satisfies $\varphi^{(1)}(P) \in (\frac{1}{4}\kappa_1(n+1)\varepsilon^5, \frac{3}{4}\kappa_1(n+1)\varepsilon^5)$ and $2\langle P \rangle < (\sqrt{2})^{C+n}$, the purely periodic irrational $x = [0; \overline{C, 1, \dots, 1}]$ (`periodicCF C n`) satisfies $0 < x < 1$, `Irrational x`, `HasDerivAt Real.minkowskiQuestionMark 0 x`, all partial quotients in $\{1\} \cup [12, \infty)$, and block uniformity $|\varphi^{(1)}(B_k)| < \kappa_1 |B_k| \varepsilon^5$ for all $k \in \{1, \dots, N+1\}$ and all sufficiently large $t_0$. Yet for every constant $\mu > 0$ and all sufficiently large $t_0$, both the unguarded inequality of Lemma 4.3 (for every $k \in \{1, \dots, N+1\}$) and the unguarded inequality of Lemma 4.4 (for every $i \in \{1, \dots, N-1\}$, in particular $i = 1$) fail strictly.
- **Adjusted formulation and impact on main theorems**: Both **Theorem 1** and **Theorem 2** hold unconditionally without any modification. In `Papers/arxiv-2107.00461/BlocksStructure.lean`, Section 4 is amended by splitting on the threshold $c_k \ge t_0^{-\varepsilon^5}$:
  1. When $c_k \ge t_0^{-\varepsilon^5}$ holds, $\log(M_k/4) = \frac{1}{2}\log t_0 \cdot (1 + O(\varepsilon^5))$, yielding the guarded forms `lemma_philowest_guarded` and `lemma_mainlowest_guarded`.
  2. When some $k \in \{1, \dots, N\}$ satisfies $c_k < t_0^{-\varepsilon^5}$, the exact lower bound `block_phi1_exact_lower` (using $\log(M_k/4) \ge \log 3 > 0$) yields `blocks_small_coeff_dichotomy`: $\varphi^{(1)}_x(t_0) \ge 10\kappa_4 \sqrt{t_0 \log t_0}$ directly for all sufficiently large $t_0$, which immediately implies the target inequalities of Theorems 1 and 2(i) in `Papers/arxiv-2107.00461/LowerBounds.lean`.

## Source & Attribution

- **Title**: *On the derivative of the Minkowski question-mark function*
- **Author(s)**: Dmitry Gayfulin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.00461 (`arXiv:2107.00461v2`); DOI: https://doi.org/10.1070/im9039; *Izvestiya: Mathematics*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Dmitry Gayfulin's paper *On the derivative of the Minkowski question-mark function* (`arXiv:2107.00461`), proving the optimal local and uniform lower bounds and matching upper bound for the partial-quotient deviation
$$\varphi^{(1)}_x(t) = S_x(t) - \kappa_1 t, \qquad \kappa_1 = \frac{2\log\Phi}{\log 2}, \qquad \kappa_4 = \sqrt{\frac{\kappa_1 - 1}{\log 2}}$$
at irrational points $x \in (0, 1)$ where the Minkowski question-mark derivative vanishes ($?'(x) = 0$).

- **Axioms**: Every declaration in `Papers/arxiv-2107.00461/` and its supporting `PaperLib/Algebra/ContinuedFractions/MinkowskiQuestionMark.lean` leaf is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`.
- **Canonical carriers**: Uses `Real.minkowskiQuestionMark` (`PaperLib.Algebra.ContinuedFractions.MinkowskiQuestionMark`), continued-fraction evaluation and continuants (`PaperLib.Algebra.ContinuedFractions.{Continuant,Evaluation,Comparison}`), `Real.goldenRatio` (`Mathlib.NumberTheory.Real.GoldenRatio`), and `HasDerivAt` (`Mathlib.Analysis.Calculus.Deriv.Basic`).
- **Namespace**: All paper declarations live in `namespace Papers.arxiv_2107_00461`, re-exported by `Papers/arxiv-2107.00461.lean`.
- **Formalization notes**: One technical gap in the unguarded statements of intermediate Lemmas 4.3 and 4.4 is documented in `## Formalization Notes`, accompanied by a formal counterexample (`BlocksErrata.lean`) and a sharp case-split repair (`BlocksStructure.lean`) under which Theorems 1 and 2 hold unconditionally.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2107.00461.lean` | Umbrella | Re-exports all paper modules |
| `Papers/arxiv-2107.00461/Defs.lean` | §1.2 | `kappa1`, `kappa4`, `cfPrefix`, `partialQuotSum`, `phi1List`, `phi1`, `gtOneList`, `countGtOne` |
| `Papers/arxiv-2107.00461/ContinuantBounds.lean` | §3.2 (Lemmas 3.4, 3.6, 3.7) | `continuant_ge_prod_gtOne`, `lemma_sumprodlem`, `lemma_unitvar` |
| `Papers/arxiv-2107.00461/MediantBounds.lean` | §3.1 (Farey/mediant bounds) | `minkowskiQuestionMark_foldr_gaussBranch_sub` |
| `Papers/arxiv-2107.00461/IncrementLemmas.lean` | §3.1 (Lemmas 3.1–3.3) | `lemma_derlemlow`, `lemma_derlemup`, `lemma_derlemsym` |
| `Papers/arxiv-2107.00461/DigitElimination.lean` | §3.2 (Lemmas 3.5, 3.8, 3.9) | `lemma_greaterzero_of_tendsto`, `lemma_no2345_of_tendsto`, `lemma_aquxfoll_of_tendsto` |
| `Papers/arxiv-2107.00461/BlocksStructure.lean` | §4 (Lemmas 4.1–4.4) | `lemma_fklogtkneg`, `lemma_uniformlem`, `lemma_philowest_guarded`, `lemma_mainlowest_guarded`, `blocks_small_coeff_dichotomy` |
| `Papers/arxiv-2107.00461/BlocksErrata.lean` | §4 (Formalization notes witness) | `periodicCF`, `counterexample_blocks_unguarded`, `counterexample_philowest_unguarded`, `counterexample_mainlowest_unguarded` |
| `Papers/arxiv-2107.00461/CombinatorialKeyLemmas.lean` | §5 (Lemmas 5.1–5.7) | `lemma_sumlem`, `lemma_phi1lem`, `lemma_iterlem2`, `lemma_sumlemprime`, `lemma_minmaxphilem`, `lemma_recal`, `lemma_dnconv` |
| `Papers/arxiv-2107.00461/Superblocks.lean` | §7 | `superblock_construction` |
| `Papers/arxiv-2107.00461/LowerBounds.lean` | §3.2, §6 (Thms 1, 2(i)) | `lemma_greaterzero`, `lemma_no2345`, `lemma_aquxfoll`, `theorem_1`, `theorem_2_i`, `theorem_2_i_max` |
| `Papers/arxiv-2107.00461/MainTheorems.lean` | §2 (Thms 1, 2) | `theorem_2_ii`, `theorem_2_ii_max`, `theorem_2`, `joint_hypotheses_nonvacuity_witness` |

## Shared Library Support

- `PaperLib/Algebra/ContinuedFractions/MinkowskiQuestionMark.lean`: canonical definition of `Real.minkowskiQuestionMark` on `[0, 1]` via the Denjoy–Salem formula and Gauss-branch functional equations, strict monotonicity, continuity on `[0, 1]`, and finite/infinite continued-fraction evaluation formulas.
