# Hausdorff Dimension of Sets with Restricted, Slowly Growing Partial Quotients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hiroki Takahasi**, *"Hausdorff dimension of sets with restricted, slowly growing partial quotients"* (`arXiv:2111.02694v1`, *Proc. Amer. Math. Soc.* 2023, DOI `10.1090/proc/15579`).

## Overview & Scope

For a subset $B \subseteq \mathbb{N}$ and a function $f \colon \mathbb{N} \to [\min(B \cap \mathbb{N}_+), \infty)$ satisfying $\lim_{n \to \infty} f(n) = \infty$, define
$$
  G(B, f) = \left\{ x \in (0, 1) \setminus \mathbb{Q} : a_n(x) \in B,\; a_n(x) \le f(n) \text{ for all } n \ge 1,\; \lim_{n \to \infty} a_n(x) = \infty \right\},
$$
where $a_n(x)$ denotes the $n$-th partial quotient of the regular continued fraction expansion of $x$. Let $\tau(B) = \inf\bigl\{s \ge 0 : \sum_{k \in B} k^{-s} < \infty\bigr\}$ be the exponent of convergence of $B$.

This formalization covers **all** sections, definitions, lemmas, the Main Theorem, and the Wang–Wu corollary of `arXiv:2111.02694v1` inside `namespace Papers.arxiv_2111_02694` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1 (`dimH_slowlyGrowingPartialQuotientSet`, Main Theorem)**:
  $\dim_{\mathrm{H}} G(B, f) = \tau(B) / 2$ regardless of how slowly $f(n) \to \infty$.
- **Corollary (`dimH_divergentPartialQuotientSet`, Wang–Wu / Hirst's First Conjecture)**:
  $\dim_{\mathrm{H}} E(B) = \tau(B) / 2$, where $E(B) = \{x \in (0, 1) \setminus \mathbb{Q} : a_n(x) \in B \text{ for all } n \ge 1,\; \lim_{n \to \infty} a_n(x) = \infty\}$.
- **Lemma 2 (`exists_ergodic_block_bernoulli_measures`)**:
  construction of strictly increasing block boundaries $\{b_m\}_{m \ge 0}$ in $B \cap \mathbb{N}_+$ and ergodic Gauss-invariant Bernoulli probability measures $\mu_m$ supported on $\{k \in B : b_m \le k < b_{m+1}\}$ satisfying $\liminf_{m \to \infty} h(\mu_m) / \chi(\mu_m) \ge \tau(B) / 2 - \varepsilon$.
- **Moran Fractal & Mass Distribution (`moranLimitSet_subset_slowlyGrowingPartialQuotientSet`, `moranFrostmanMeasure_ball_le_four_mul`, `moranFrostmanMeasure_le_lowerPointwiseDim`)**:
  construction of typical-cylinder alphabets $A_m^{\ell_m}$, inductively chosen block multiplicities $t_m$, a compact Moran set $\Lambda \subseteq G(B, f)$, and a weak* limit Frostman probability measure $\nu$ on $\Lambda$ with lower pointwise dimension $\underline{d}_\nu(x) \ge \tau(B) / 2 - \varepsilon$.

## Source-to-Module Mapping

| Source Section (`arXiv:2111.02694v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (*Introduction*, $G(B, f)$) & Section 4 (Eq. (4.1), Hirst upper bound) | `Papers/arxiv_2111_02694/Basic.lean` | `slowlyGrowingPartialQuotientSet`, `mem_slowlyGrowingPartialQuotientSet_iff`, `dimH_slowlyGrowingPartialQuotientSet_le`, `dimH_slowlyGrowingPartialQuotientSet_eq_zero_of_exponent_eq_zero` |
| Section 2 (*Notations*) | `PaperLib/Algebra/ContinuedFractions/Cylinders.lean` & `PaperLib/Dynamics/GaussMap/Distortion.lean` | `gaussMap`, `cfDigit`, `cylinder`, `openCylinder`, `closedCylinder`, `diam_cylinder_le_one_div_sq`, `inv_le_diam_cylinder_of_abs_deriv_le` |
| Section 3 (*Measures supported on restricted $1$-cylinders*, Lemma 2, Eqs. (3.1)–(3.3)) | `Papers/arxiv_2111_02694/Measures.lean` | `blockBoundarySeq`, `measureBlockFinset`, `blockBernoulliMeasure`, `entropy_blockBernoulliMeasure_ge`, `lyapunov_blockBernoulliMeasure_le`, `exists_ergodic_block_bernoulli_measures` |
| Section 4 (*Proof of Theorem 1*, Eqs. (4.2)–(4.6)) | `Papers/arxiv_2111_02694/MoranFractal.lean` | `moranWordLen`, `moranWordSet`, `moranMult`, `moranCodeFinset`, `moranLimitSet`, `moranLimitSet_subset_slowlyGrowingPartialQuotientSet` |
| Section 4 (*Proof of Theorem 1*, Eqs. (4.7)–(4.11)) | `Papers/arxiv_2111_02694/FrostmanBound.lean` | `moranFrostmanMeasure`, `moranFrostmanMeasure_cylinder_le`, `moranRadius`, `moranFrostmanMeasure_ball_le_four_mul`, `moranFrostmanMeasure_le_lowerPointwiseDim`, `dimH_slowlyGrowingPartialQuotientSet_ge` |
| Section 1 (Theorem 1 & Wang–Wu Corollary) | `Papers/arxiv_2111_02694/MainTheorem.lean` | `dimH_slowlyGrowingPartialQuotientSet`, `dimH_slowlyGrowingPartialQuotientSet_of_subset_Ici`, `dimH_divergentPartialQuotientSet`, `dimH_slowlyGrowingPartialQuotientSet_Ici_one`, `dimH_slowlyGrowingPartialQuotientSet_pow`, `dimH_slowlyGrowingPartialQuotientSet_sq` |
| Umbrella export | `Papers/arxiv_2111_02694.lean` | Re-exports `Basic`, `Measures`, `MoranFractal`, `FrostmanBound`, `MainTheorem` |

## Reusable Infrastructure

General continued-fraction distortion, Hirst's upper bound $\dim_{\mathrm{H}} E(B) \le \tau(B) / 2$, Gauss-map Kolmogorov–Sinai entropy and Lyapunov exponent formulas, and the ergodic typical-cylinder approximation theorem (Shannon–McMillan–Breiman + Birkhoff ergodic theorem for cylinder sets) are formalized in `PaperLib/Dynamics/GaussMap/{Distortion,HirstDimension,Lyapunov,Bernoulli}.lean` and `PaperLib/MeasureTheory/Geometric/MeasureDimension.lean`.

## Source & Attribution

- **Title**: *Hausdorff dimension of sets with restricted, slowly growing partial quotients*
- **Author**: Hiroki Takahasi
- **Source**: `arXiv:2111.02694v1` (<https://arxiv.org/abs/2111.02694v1>), published in *Proceedings of the American Mathematical Society* (2023), DOI: <https://doi.org/10.1090/proc/15579>
- **Copyright**: Copyright © 2023 Hiroki Takahasi (retained under the Creative Commons license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5 of `CC BY 4.0`).
- **Adaptation & Non-Endorsement Notice**: The Lean 4 files in `Papers/arxiv_2111_02694/` and `Papers/arxiv_2111_02694.lean`, together with `README.md`, constitute an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by the original author or publisher is implied.
