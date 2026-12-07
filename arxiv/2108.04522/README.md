# Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of I. Kömbe, S. Bakım, and R. Tellioğlu Balekoğlu, *Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities* (`arXiv:2108.04522v1`, 2021).

All declarations in this formalization live inside `namespace Papers.arxiv_2108_04522` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Every theorem, lemma, and corollary across Sections 2, 3, and 4 of `arXiv:2108.04522v1` (Theorems 2.1–2.5, Corollary 2.1, Theorems 3.1–3.3, Corollaries 3.1–3.3, Lemma 4.1, Theorems 4.1–4.2, and Corollaries 4.1–4.5) is formalized, including a formal counterexample and sharp repairs for the omitted back-substitution factor in Corollary 4.1 (Equation `(4.10)`) (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities*
- **Author(s)**: I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu
- **Copyright**: Copyright © 2021 I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04522 (`arXiv:2108.04522v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

In Equation `(1.15)`, the sharp Cabré–Ros-Oton monomial-weight Sobolev inequality on smooth compactly supported test functions (`𝓓(Ω, ℝ)`) is formalized on the Cabré–Ros-Oton domain `monomialDomain A = {x | ∀ i, 0 < A i → 0 < x i}` (*J. Differential Equations* 255 (2013), Theorem 1.3), matching Section 4's upper half-space applications (`A = (0, ..., 0, p - 1)`) while subsuming the first-orthant restriction `{x | ∀ i, 0 < x i}` from `main.tex` line 156 (`A_i ≥ 0`).

## Module Map

| File | Role |
| :--- | :--- |
| [`Preliminaries.lean`](Papers/arxiv_2108_04522/Preliminaries.lean) | Open domains `ℝ_*^n`, `ℝ_+^n`, `B_R ∩ ℝ_*^n`, `B_R ∩ ℝ_+^n`, coordinate weights, Lindqvist convexity `(3.4)`, integration by parts, distributional divergence pairings, and Maz'ya's inequality `(1.3)` |
| [`MonomialSobolev.lean`](Papers/arxiv_2108_04522/MonomialSobolev.lean) | Monomial cones `monomialDomain A`, weights `x^A`, effective dimension `D = n + ∑ A_i`, sharp Cabré–Ros-Oton constants `S_p(D)`, polar integration, and extremal radial bubbles |
| [`MonomialTransport.lean`](Papers/arxiv_2108_04522/MonomialTransport.lean) | Mass-transport proof of the sharp Cabré–Ros-Oton monomial-weight Sobolev inequality `(1.15)` on test functions |
| [`WeightedHardy.lean`](Papers/arxiv_2108_04522/WeightedHardy.lean) | Section 2 weighted Hardy, Hardy–Sobolev, Poincaré, and interpolation inequalities on the first orthant |
| [`GradientRemainders.lean`](Papers/arxiv_2108_04522/GradientRemainders.lean) | Intermediate gradient-remainder inequalities `(3.10)` and `(4.7)` |
| [`WeightedDeltaRemainder.lean`](Papers/arxiv_2108_04522/WeightedDeltaRemainder.lean) | General weighted distributional-divergence remainder bound for nonnegative `δ ∈ C²(Ω)` |
| [`DifferentialRemainders.lean`](Papers/arxiv_2108_04522/DifferentialRemainders.lean) | Section 3 Theorem 3.3, Corollaries 3.1–3.3, Section 4 Theorem 4.2, Corollaries 4.3–4.5, and domain nonemptiness |
| [`OrthantRemainders.lean`](Papers/arxiv_2108_04522/OrthantRemainders.lean) | Section 3 Theorem 3.1 (`(3.2)`–`(3.3)`), Theorem 3.2 (`(3.11)`), and joint non-vacuity witnesses (`orthant_remainders_nonvacuity_witness`, `differential_remainders_nonvacuity_witness`) |
| [`MazyaRemainders.lean`](Papers/arxiv_2108_04522/MazyaRemainders.lean) | Section 4 Lemma 4.1 (`(4.1)`), Theorem 4.1 (`(4.2)`–`(4.3)`), Corollary 4.1 (`(4.10)`, repaired inequalities and counterexample), and Corollary 4.2 (`(4.11)`) |

## Statement Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, Eq. `(1.3)` (Maz'ya's inequality) | `mazya_inequality`, `mazya_inequality_testFunction` |
| Section 1, Eq. `(1.15)` (Cabré–Ros-Oton Sobolev inequality) | `monomialSobolevConst`, `monomialBubble_extremal_eq`, `cabre_ros_oton_sobolev`, `cabre_ros_oton_sobolev_subdomain` |
| Section 2, Theorem 2.1 / Eq. `(2.1)` | `weighted_hardy_orthant_le` |
| Section 2, Corollary 2.1 / Eq. `(2.6)` | `weighted_hardy_sobolev_orthant_le` |
| Section 2, Theorem 2.2 / Eq. `(2.7)` | `weighted_hardy_coordProd_orthant_le` |
| Section 2, Theorem 2.3 / Eqs. `(2.11)`–`(2.12)` | `weighted_hardy_norm_coordProd_orthant_le`, `weighted_poincare_orthantBall_le` |
| Section 2, Theorem 2.4 / Eq. `(2.13)` | `weighted_hardy_inv_coordProd_orthant_le` |
| Section 2, Theorem 2.5 / Eq. `(2.14)` | `orthant_hardy_sum_pow_interp_le` |
| Section 3, Eq. `(3.4)` (Lindqvist convexity) | `lindqvist_norm_add_rpow_ge` |
| Section 3, Eq. `(3.10)` (intermediate remainder) | `orthant_hardy_gradient_remainder_le` |
| Section 3, Theorem 3.1 / Eqs. `(3.2)`–`(3.3)` | `orthant_hardy_sobolev_mazya_le`, `orthant_hardy_sobolev_mazya_ball_le` |
| Section 3, Theorem 3.2 / Eq. `(3.11)` | `orthant_hardy_poincare_remainder_ball_le` |
| Section 3, Theorem 3.3 / Eq. `(3.13)` | `orthant_hardy_remainder_of_nonneg_neg_div` |
| Section 3.1, Corollary 3.1 / Eq. `(3.17)` | `orthant_hardy_poincare_ball_le` |
| Section 3.1, Corollary 3.2 / Eq. `(3.18)` | `orthant_hardy_leray_ball_le` |
| Section 3.1, Corollary 3.3 / Eq. `(3.19)` | `orthant_hardy_radial_remainder_le` |
| Section 4, Lemma 4.1 / Eq. `(4.1)` | `mazya_sobolev_interp_le`, `mazya_sobolev_interp_upperHalfSpace_le` |
| Section 4, Eq. `(4.7)` (intermediate remainder) | `mazya_gradient_remainder_le` |
| Section 4, Theorem 4.1 / Eqs. `(4.2)`–`(4.3)` | `mazya_type_upperHalfSpace_le`, `mazya_sobolev_remainder_ball_le` |
| Section 4, Corollary 4.1 / Eq. `(4.10)` | `mazya_sobolev_interp_remainder_ball_le`, `mazya_sobolev_interp_remainder_ball_two_rpow_le`, `exists_counterexample_mazya_interp_remainder_ball_literal` |
| Section 4, Corollary 4.2 / Eq. `(4.11)` | `mazya_type_sobolev_interp_le` |
| Section 4, Theorem 4.2 / Eq. `(4.12)` | `mazya_remainder_of_nonneg_neg_div` |
| Section 4.1, Corollary 4.3 / Eq. `(4.17)` | `mazya_poincare_ball_le` |
| Section 4.1, Corollary 4.4 / Eq. `(4.18)` | `mazya_leray_ball_le` |
| Section 4.1, Corollary 4.5 / Eq. `(4.19)` | `mazya_radial_remainder_le` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2108.04522v1`), one literal-text statement discrepancy was identified, refuted by an explicit counterexample under standard Lean axioms, and repaired, and three implicit local regularity/domain hypotheses were made explicit:

### 1. Omitted Back-Substitution Factor in Section 4, Corollary 4.1 (Eq. `(4.10)`, `main.tex:613–622`)

- **Source location**: Section 4, Corollary 4.1 (Equation `(4.10)`, `main.tex:613–622` in `arXiv:2108.04522v1`).
- **Printed statement**: For `2 ≤ p < n + p - 1`, `0 ≤ s ≤ p`, and `φ ∈ C_0^∞(B_R ∩ ℝ_+^n)`, Equation `(4.10)` prints
  $$\int_{B_R \cap \mathbb{R}_+^n} x_n^{p-1} |\nabla \phi|^p \, dx \ge \frac{1}{p^p} \int_{B_R \cap \mathbb{R}_+^n} x_n^{p-1} \frac{|\phi|^p}{(x_{n-1}^2 + x_n^2)^{p/2}} \, dx + \frac{C^p}{(2^p - 1) R} \left( \int_{B_R \cap \mathbb{R}_+^n} \frac{x_n^{(p-1)(p-s)/p}}{(x_{n-1}^2 + x_n^2)^{s/(2p)}} |\phi|^{p^*(s)} \, dx \right)^{p / p^*(s)},$$
  where `D = n + p - 1`, `p^*(s) = p (D - s) / (D - p)`, and `C = S_p(D)^{D(p-s)/(p(D-s))} / (2p)^{s/p^*(s)}`.
- **Mathematical note**: As indicated at `main.tex:612`, Equation `(4.10)` is obtained by applying the Maz'ya–Sobolev interpolation inequality `(4.1)` to `ψ(x) = (x_{n-1}^2 + x_n^2)^{1/(2p)} φ(x)` inside Equation `(4.8)`. Because `|ψ|^{p^*(s)} = (x_{n-1}^2 + x_n^2)^{p^*(s)/(2p)} |φ|^{p^*(s)}`, back-substituting `ψ` in terms of `φ` multiplies the integrand by `(x_{n-1}^2 + x_n^2)^{p^*(s)/(2p)}`, changing the exponent of `(x_{n-1}^2 + x_n^2)` from `-s/(2p)` to `(p^*(s) - s)/(2p) ≥ 0` (and yielding the sharper constant `C^p / ((2^{p-1} - 1) R)` from `(4.8)`, hence a fortiori `C^p / ((2^p - 1) R)`). In the printed Equation `(4.10)`, the back-substitution factor `(x_{n-1}^2 + x_n^2)^{p^*(s)/(2p)}` is omitted, leaving `(x_{n-1}^2 + x_n^2)^{s/(2p)}` in the denominator.
- **Disproof & witness**: Without the back-substitution factor, the two sides of Equation `(4.10)` have incompatible scaling under `x ↦ R x`. Specifically, at `n = 3`, `p = 2`, `s = 0` (`D = 4`, `p^*(0) = 4`), for a smooth nonnegative bump `φ_0 ∈ C_0^∞(B_1 ∩ ℝ_+^3)` and its rescaling `φ_R(x) = φ_0(R⁻¹ x) ∈ C_0^∞(B_R ∩ ℝ_+^3)`, the left-hand integral scales as `R^2` whereas the literal second right-hand term scales as `R`, strictly exceeding the left-hand side for sufficiently small `R > 0`. This literal refutation is proved under standard Lean axioms in `Papers.arxiv_2108_04522.exists_counterexample_mazya_interp_remainder_ball_literal` (`Papers/arxiv_2108_04522/MazyaRemainders.lean`).
- **Repaired formalization**: Both the sharp `(2^{p-1} - 1) R` inequality (`Papers.arxiv_2108_04522.mazya_sobolev_interp_remainder_ball_le`) and the `(2^p - 1) R` inequality (`Papers.arxiv_2108_04522.mazya_sobolev_interp_remainder_ball_two_rpow_le`) with the back-substituted weight `x_n^{(p-1)(p-s)/p} (x_{n-1}^2 + x_n^2)^{(p^*(s) - s)/(2p)}` are proved in `Papers/arxiv_2108_04522/MazyaRemainders.lean`. All downstream results in Section 4 (Corollary 4.2 / Eq. `(4.11)`, Theorem 4.2, and Corollaries 4.3–4.5) are unaffected and proved in full.

### 2. Subcriticality Hypothesis in Section 3, Theorem 3.1 (Eqs. `(3.2)`–`(3.3)`)

- **Source location**: Section 3, Theorem 3.1 (`main.tex:338`).
- **Mathematical note**: `main.tex` states `p > 2` and `D = 2n` without explicitly stating the subcriticality condition `p < D = 2n`, which is required for `D - p > 0` in the Sobolev exponent `Dp / (D - p)` and for applying the Cabré–Ros-Oton monomial Sobolev inequality `(1.15)`. In Lean, `Papers.arxiv_2108_04522.orthant_hardy_sobolev_mazya_le` and `Papers.arxiv_2108_04522.orthant_hardy_sobolev_mazya_ball_le` (`Papers/arxiv_2108_04522/OrthantRemainders.lean`) include the hypothesis `p < 2n` (along with `0 < R` for the ball domain in Equation `(3.3)`).

### 3. Bochner Integrability Guard for Nonnegative `δ` in Theorems 3.3 and 4.2

- **Source location**: Section 3, Theorem 3.3 (Eq. `(3.13)`, `main.tex:448–458`) and Section 4, Theorem 4.2 (Eq. `(4.12)`, `main.tex:645–651`).
- **Mathematical note**: Both theorems assume `δ ∈ C^2(Ω)` is nonnegative (`∀ x ∈ Ω, 0 ≤ δ x`) while dividing by `δ^{p-2}` and `δ^p` (and introducing `φ := δ^{-1/p} ψ` at `main.tex:467,659`). Because Lean's Bochner integral totalizes non-integrable functions to `0`, `Papers.arxiv_2108_04522.weighted_delta_remainder_le` (`Papers/arxiv_2108_04522/WeightedDeltaRemainder.lean`), `Papers.arxiv_2108_04522.orthant_hardy_remainder_of_nonneg_neg_div`, and `Papers.arxiv_2108_04522.mazya_remainder_of_nonneg_neg_div` (`Papers/arxiv_2108_04522/DifferentialRemainders.lean`) pair `∀ x ∈ Ω, 0 ≤ δ x` with an explicit `IntegrableOn` hypothesis on the remainder integrand over `Ω` (automatically satisfied on all six downstream corollaries `3.1`–`3.3` and `4.3`–`4.5`, and avoiding vacuous non-integrable fallback).
