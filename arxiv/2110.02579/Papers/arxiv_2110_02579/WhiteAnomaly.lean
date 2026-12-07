module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Marchioni, Andriy Enttsel, Mauro
   Mangia, Riccardo Rovatti, Gianluca Setti, "Anomaly Detection based on Compressed Data: an
   Information Theoretic Characterization", arXiv:2110.02579 (v3),
   https://arxiv.org/abs/2110.02579. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02579.AsymptoticConcentration
public import Papers.arxiv_2110_02579.Distinguishability

import Mathlib.Topology.Order.IntermediateValue

/-!
# White Anomalies, Expectation Identities, Theorem 1, and Erratum 1

This module formalizes Section IV.A (``) and the Appendix proof of
Theorem 1 (``) of Marchioni, Enttsel, Mangia, Rovatti, and Setti
(`arXiv:2110.02579v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **White-anomaly distinguishability metrics**: diagonal ratio coordinates $u_{\theta, j}$,
   $\zeta_I$ (`\eqref{eq:Gzeta}`), $\kappa_I$ (`\eqref{eq:Gkappa}`), identification with
   `zetaAgnostic _ 1 _` and `kappaAware _ 1 _`, and the globally continuous nonnegative-part sum
   formula for $\zeta_I$.
2. **Expectation and Jensen bounds**: exact linearity identity $\zeta_I = \mathbb{E}[\zeta]$ and
   supporting-hyperplane convexity inequality $\kappa_I \le \mathbb{E}[\kappa]$ under the random
   anomaly law `randomAnomalyLaw n`.
3. **Vanishing of $\zeta_I$ (Theorem 1, ``)**: for any strictly positive
   eigenvalue spectrum $\lambda^{\mathrm{ok}}_0, \dots, \lambda^{\mathrm{ok}}_{n-1} > 0$ summing
   to $n$ and critical index $\bar{k} = \arg\max_k \{\lambda^{\mathrm{ok}}_k \ge 1\}$, we prove
   the zero-distortion formulas, piecewise derivative, strict monotonicity above $\bar{k}$, and
   existence of $\theta \in (0, \lambda^{\mathrm{ok}}_{\bar{k}})$ with $\zeta_I(\theta) = 0$.
4. **Source erratum 1 (`erratum1_counterexample`)**: when $\lambda^{\mathrm{ok}}_{n-1} = 0$ is
   permitted, Theorem 1 fails; for $n = 2$ and $\lambda^{\mathrm{ok}} = (2, 0)$, $\zeta_I(\theta)
   < 0$ holds for every $\theta \in (0, 2)$.

## Main declarations

* `Papers.arxiv_2110_02579.uWhite`, `Papers.arxiv_2110_02579.zetaWhite`,
  `Papers.arxiv_2110_02579.kappaWhite`.
* `Papers.arxiv_2110_02579.zetaWhite_eq_zetaAgnostic_one`,
  `Papers.arxiv_2110_02579.kappaWhite_eq_kappaAware_one`.
* `Papers.arxiv_2110_02579.zetaWhite_eq_expected_zetaAgnostic`,
  `Papers.arxiv_2110_02579.kappaWhite_le_expected_kappaAware`.
* `Papers.arxiv_2110_02579.criticalIndex`,
  `Papers.arxiv_2110_02579.hasDerivAt_zetaWhite`,
  `Papers.arxiv_2110_02579.zetaWhite_strictMonoOn_above_critical`,
  `Papers.arxiv_2110_02579.theorem1_zetaWhite_vanishes`,
  `Papers.arxiv_2110_02579.theorem1_zetaAgnostic_white_vanishes`,
  `Papers.arxiv_2110_02579.erratum1_counterexample`,
  `Papers.arxiv_2110_02579.benchmark_white_critical_root`.

## Source correspondence

* `` (`\eqref{eq:Gzeta}`, `\eqref{eq:Gkappa}`): `uWhite`,
  `zetaWhite`, `kappaWhite`, `zetaWhite_eq_zetaAgnostic_one`, `kappaWhite_eq_kappaAware_one`,
  `zetaWhite_eq_expected_zetaAgnostic`, `kappaWhite_le_expected_kappaAware`.
* `` (Appendix proof of Theorem 1): `criticalIndex`, `zetaWhite_eq_max_sum`,
  `continuous_zetaWhite`, `zetaWhite_zero_eq_inv_sum`, `zetaWhite_zero_eq_sum_sq`,
  `zetaWhite_zero_nonneg`, `zetaWhite_zero_pos`, `zetaWhite_eq_zero_of_forall_le`,
  `zetaWhite_lamOk_zero`, `hasDerivAt_zetaWhite`, `zetaWhite_strictMonoOn_above_critical`,
  `zetaWhite_neg_of_one_le`, `theorem1_zetaWhite_vanishes`,
  `theorem1_zetaAgnostic_white_vanishes`.

## Formalization Notes

* `erratum1_counterexample`: Theorem 1 (``) omits the assumption
  $\lambda^{\mathrm{ok}}_j > 0$ (which the Appendix proof introduces tacitly). Without strict
  positivity, $\lambda^{\mathrm{ok}} = (2, 0)$ yields $\zeta_I(\theta) < 0$ for all
  $\theta \in (0, 2)$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.Elementwise MatrixOrder

namespace Papers.arxiv_2110_02579

private lemma log_two_pos_w : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma rwfTau_lt_of_lt {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ} {j : Fin n}
    (h : θ < lamOk j) : rwfTau lamOk θ j = θ / lamOk j := by
  rw [rwfTau_apply]; split_ifs with hle
  · exact absurd hle (not_le.mpr h)
  · rfl

private lemma rwfSurvive_pos_of_lt_w {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) {j : Fin n} (hj : θ < lamOk j) : 0 < rwfSurvive lamOk θ j := by
  rw [rwfSurvive_apply, rwfTau_lt_of_lt hj, sub_pos, div_lt_one (hθ.trans_lt hj)]
  exact hj

private lemma sum_activeEmb {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) (f : Fin n → ℝ) :
    ∑ i : Fin (activeDim lamOk θ), f (activeEmb lamOk θ i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ θ < lamOk j), f j := by
  let s := Finset.univ.filter fun j : Fin n ↦ θ < lamOk j
  rw [← Finset.sum_attach s f]
  refine Fintype.sum_equiv (s.orderIsoOfFin rfl).toEquiv _ _ fun i ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, activeEmb_def]
  rfl

private lemma covOkHat_eq_diag_sub {n : ℕ} (lamOk : Fin n → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    covOkHat lamOk θ =
      Matrix.diagonal (fun i : Fin (activeDim lamOk θ) ↦ lamOk (activeEmb lamOk θ i) - θ) := by
  rw [covOkHat_def, activeSubmatrix_def, rwfSurviveMat_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij
    have hlt := lt_lamOk_activeEmb lamOk θ i
    have hne : lamOk (activeEmb lamOk θ i) ≠ 0 := (hθ.trans_lt hlt).ne'
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, rwfSurvive_apply,
      rwfTau_lt_of_lt hlt]
    field_simp [hne]
  · simp [hij, (activeEmb lamOk θ).injective.ne hij]

private lemma covOkHat_inv_eq_diag {n : ℕ} (lamOk : Fin n → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (covOkHat lamOk θ)⁻¹ =
      Matrix.diagonal (fun i : Fin (activeDim lamOk θ) ↦
        (lamOk (activeEmb lamOk θ i) - θ)⁻¹) := by
  rw [covOkHat_eq_diag_sub lamOk hθ]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij
    have hne : lamOk (activeEmb lamOk θ i) - θ ≠ 0 :=
      (sub_pos.mpr (lt_lamOk_activeEmb lamOk θ i)).ne'
    simp [mul_inv_cancel₀ hne]
  · simp [hij]

private lemma covRatioMat_diag_apply {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (i : Fin (activeDim lamOk θ)) :
    covRatioMat lamOk covKo θ i i =
      (lamOk (activeEmb lamOk θ i))⁻¹ * covKo (activeEmb lamOk θ i) (activeEmb lamOk θ i) *
        rwfSurvive lamOk θ (activeEmb lamOk θ i) +
        rwfTau lamOk θ (activeEmb lamOk θ i) := by
  have hlt := lt_lamOk_activeEmb lamOk θ i
  have hlam_ne : lamOk (activeEmb lamOk θ i) ≠ 0 := (hθ.trans_lt hlt).ne'
  have hsub_ne : lamOk (activeEmb lamOk θ i) - θ ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [covRatioMat_def, covOkHat_inv_eq_diag lamOk hθ, Matrix.diagonal_mul, covKoHat_def,
    activeSubmatrix_apply, anomalousOutCov_def, Matrix.add_apply, rwfSurviveMat_def,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    smul_eq_mul, rwfSurvive_apply, rwfTau_lt_of_lt hlt]
  field_simp [hlam_ne, hsub_ne]

/-! ### 1. White-Anomaly Distinguishability Metrics -/

section WhiteMetrics

/-- Diagonal ratio coordinate $u_{\theta, j} = \frac{1}{\lambda_j^{\mathrm{ok}}}
\left(1 - \frac{\theta}{\lambda_j^{\mathrm{ok}}}\right) + \frac{\theta}{\lambda_j^{\mathrm{ok}}}$
for a white anomaly $\Sigma^{\mathrm{ko}} = I_n$. -/
noncomputable def uWhite {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) (j : Fin n) : ℝ :=
  (lamOk j)⁻¹ * (1 - θ / lamOk j) + θ / lamOk j

/-- Definitional unfolding of `uWhite`. -/
theorem uWhite_def {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) (j : Fin n) :
    uWhite lamOk θ j = (lamOk j)⁻¹ * (1 - θ / lamOk j) + θ / lamOk j := rfl

/-- On an active coordinate with $0 \le \theta < \lambda_j^{\mathrm{ok}}$,
$u_{\theta, j} > 0$. -/
theorem uWhite_pos {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) {j : Fin n}
    (hj : θ < lamOk j) : 0 < uWhite lamOk θ j := by
  have hlam : 0 < lamOk j := hθ.trans_lt hj
  have h1 : 0 < 1 - θ / lamOk j := sub_pos.mpr ((div_lt_one hlam).mpr hj)
  have h2 : 0 ≤ θ / lamOk j := div_nonneg hθ hlam.le
  rw [uWhite_def]; positivity

/-- Factorization identity $u_{\theta, j} - 1 =
\frac{(\lambda_j^{\mathrm{ok}} - \theta)(1 - \lambda_j^{\mathrm{ok}})}
{(\lambda_j^{\mathrm{ok}})^2}$. -/
theorem uWhite_sub_one {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ} {j : Fin n}
    (hj : lamOk j ≠ 0) :
    uWhite lamOk θ j - 1 = (lamOk j - θ) * (1 - lamOk j) / lamOk j ^ 2 := by
  rw [uWhite_def]; field_simp; ring

/-- Anomaly-agnostic distinguishability $\zeta_I$ for the white anomaly $\Sigma^{\mathrm{ko}} =
I_n$. -/
noncomputable def zetaWhite {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∑ i : Fin (activeDim lamOk θ), (uWhite lamOk θ (activeEmb lamOk θ i) - 1)

/-- Definitional unfolding of `zetaWhite`. -/
theorem zetaWhite_def {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    zetaWhite lamOk θ =
      (1 / (2 * Real.log 2)) *
        ∑ i : Fin (activeDim lamOk θ), (uWhite lamOk θ (activeEmb lamOk θ i) - 1) := rfl

/-- Anomaly-aware distinguishability $\kappa_I$ for the white anomaly $\Sigma^{\mathrm{ko}} =
I_n$. -/
noncomputable def kappaWhite {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∑ i : Fin (activeDim lamOk θ),
      (uWhite lamOk θ (activeEmb lamOk θ i) +
        (uWhite lamOk θ (activeEmb lamOk θ i))⁻¹ - 2)

/-- Definitional unfolding of `kappaWhite`. -/
theorem kappaWhite_def {n : ℕ} (lamOk : Fin n → ℝ) (θ : ℝ) :
    kappaWhite lamOk θ =
      (1 / (2 * Real.log 2)) *
        ∑ i : Fin (activeDim lamOk θ),
          (uWhite lamOk θ (activeEmb lamOk θ i) +
            (uWhite lamOk θ (activeEmb lamOk θ i))⁻¹ - 2) := rfl

private lemma covRatioMat_one_eq_diagonal {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) :
    covRatioMat lamOk 1 θ =
      Matrix.diagonal (fun i : Fin (activeDim lamOk θ) ↦
        uWhite lamOk θ (activeEmb lamOk θ i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [covRatioMat_diag_apply lamOk 1 hθ i, Matrix.one_apply_eq, mul_one,
      Matrix.diagonal_apply_eq, uWhite_def, rwfSurvive_apply,
      rwfTau_lt_of_lt (lt_lamOk_activeEmb lamOk θ i)]
  · have he : activeEmb lamOk θ i ≠ activeEmb lamOk θ j :=
      (activeEmb lamOk θ).injective.ne hij
    rw [covRatioMat_def, covOkHat_inv_eq_diag lamOk hθ, Matrix.diagonal_mul, covKoHat_def,
      activeSubmatrix_apply, anomalousOutCov_def, Matrix.mul_one, Matrix.add_apply,
      rwfSurviveMat_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ he,
      Matrix.smul_apply, Matrix.diagonal_apply_ne _ he, smul_zero, add_zero, mul_zero,
      Matrix.diagonal_apply_ne _ hij]

/-- Identification $\zeta_I(\theta) = \zeta(\Sigma^{\mathrm{ok}}, I_n, \theta)$ for $0 < \theta$. -/
theorem zetaWhite_eq_zetaAgnostic_one {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) :
    zetaWhite lamOk θ = zetaAgnostic lamOk 1 θ := by
  rw [zetaAgnostic_eq_trace hθ Matrix.PosSemidef.one, covRatioMat_one_eq_diagonal hθ.le,
    Matrix.trace_sub, Matrix.trace_diagonal, Matrix.trace_one, Fintype.card_fin, zetaWhite_def,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Identification $\kappa_I(\theta) = \kappa(\Sigma^{\mathrm{ok}}, I_n, \theta)$ for
$0 < \theta$. -/
theorem kappaWhite_eq_kappaAware_one {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) :
    kappaWhite lamOk θ = kappaAware lamOk 1 θ := by
  have hdiag := covRatioMat_one_eq_diagonal (lamOk := lamOk) hθ.le
  have hu_pos : ∀ i : Fin (activeDim lamOk θ), uWhite lamOk θ (activeEmb lamOk θ i) ≠ 0 :=
    fun i ↦ (uWhite_pos hθ.le (lt_lamOk_activeEmb lamOk θ i)).ne'
  have hinv : (covRatioMat lamOk 1 θ)⁻¹ =
      Matrix.diagonal (fun i : Fin (activeDim lamOk θ) ↦
        (uWhite lamOk θ (activeEmb lamOk θ i))⁻¹) := by
    rw [hdiag]; refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hu_pos i)]
    · simp [hij]
  have h2 : ((2 : ℕ) • (1 : Matrix (Fin (activeDim lamOk θ))
      (Fin (activeDim lamOk θ)) ℝ)).trace = 2 * (activeDim lamOk θ : ℝ) := by
    rw [show (2 : ℕ) • (1 : Matrix (Fin (activeDim lamOk θ))
        (Fin (activeDim lamOk θ)) ℝ) = (2 : ℝ) • 1 from by ext i j; simp,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [kappaAware_eq_trace hθ Matrix.PosSemidef.one, Matrix.trace_sub, Matrix.trace_add, hinv,
    hdiag, Matrix.trace_diagonal, Matrix.trace_diagonal, h2, kappaWhite_def]
  congr 1
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Global nonnegative-part representation of $\zeta_I(\theta)$ without case splits at
eigenvalue thresholds. -/
theorem zetaWhite_eq_max_sum {n : ℕ} {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 < lamOk j) (θ : ℝ) :
    zetaWhite lamOk θ =
      (1 / (2 * Real.log 2)) *
        ∑ j : Fin n, max 0 (lamOk j - θ) * (1 - lamOk j) / lamOk j ^ 2 := by
  rw [zetaWhite_def, sum_activeEmb lamOk θ (fun j ↦ uWhite lamOk θ j - 1)]; congr 1
  let s := Finset.univ.filter fun j : Fin n ↦ θ < lamOk j
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ θ < lamOk j)
    (fun j ↦ max 0 (lamOk j - θ) * (1 - lamOk j) / lamOk j ^ 2)).symm
  have hnot : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(θ < lamOk j)),
      max 0 (lamOk j - θ) * (1 - lamOk j) / lamOk j ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hle : lamOk j ≤ θ := not_lt.mp (Finset.mem_filter.mp hj).2
    rw [max_eq_left (sub_nonpos.mpr hle), zero_mul, zero_div]
  have hact : ∑ j ∈ s, max 0 (lamOk j - θ) * (1 - lamOk j) / lamOk j ^ 2 =
      ∑ j ∈ s, (uWhite lamOk θ j - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : θ < lamOk j := (Finset.mem_filter.mp hj).2
    rw [max_eq_right (sub_pos.mpr hlt).le, uWhite_sub_one (hlam j).ne']
  rw [hsplit, hnot, add_zero, hact]

/-- Global continuity of $\theta \mapsto \zeta_I(\theta)$ on $\mathbb{R}$ when all normal
eigenvalues are strictly positive. -/
theorem continuous_zetaWhite {n : ℕ} {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 < lamOk j) :
    Continuous (zetaWhite lamOk) := by
  have heq : zetaWhite lamOk = fun θ ↦ (1 / (2 * Real.log 2)) *
      ∑ j : Fin n, max 0 (lamOk j - θ) * (1 - lamOk j) / lamOk j ^ 2 :=
    funext (zetaWhite_eq_max_sum hlam)
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
  exact ((continuous_const.max (continuous_const.sub continuous_id)).mul
    continuous_const).div_const _

end WhiteMetrics

/-! ### 2. Average Distinguishability and Jensen's Inequality -/

section AverageAndJensen

private def matCLEW (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) where
  toFun A := A
  invFun f := Matrix.of f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private lemma integral_matrix_entry_w {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {F : α → Matrix (Fin n) (Fin n) ℝ} (hF : ∀ j k, Integrable (fun a ↦ F a j k) μ)
    (j k : Fin n) : (∫ a, F a ∂μ) j k = ∫ a, F a j k ∂μ := by
  have h1 := ContinuousLinearEquiv.integral_comp_comm (matCLEW n) F (μ := μ)
  have hint : ∀ r, Integrable (fun a ↦ (matCLEW n (F a)) r) μ := fun r ↦
    integrable_pi_iff.mpr fun c ↦ hF r c
  have hjk := congrFun (congrFun h1.symm j) k
  change (∫ a, F a ∂μ) j k = (∫ x, matCLEW n (F x) ∂μ) j k at hjk
  rw [hjk, eval_integral hint j]
  exact eval_integral (fun c ↦ hF j c) k

private lemma integral_randomAnomalyCov_entry {n : ℕ} (hn : 0 < n) (j k : Fin n) :
    ∫ p, randomAnomalyCov p.1 p.2 j k ∂randomAnomalyLaw n =
      (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
  rw [← integral_matrix_entry_w (fun r c ↦ integrable_randomAnomalyCov_entry n r c) j k,
    expected_randomAnomalyCov hn]

private lemma zetaAgnostic_ae_eq_sum {n : ℕ} (hn : 0 < n) (lamOk : Fin n → ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    (fun p ↦ zetaAgnostic lamOk (randomAnomalyCov p.1 p.2) θ) =ᵐ[randomAnomalyLaw n]
      fun p ↦ (1 / (2 * Real.log 2)) * ∑ i : Fin (activeDim lamOk θ),
        ((lamOk (activeEmb lamOk θ i))⁻¹ *
            randomAnomalyCov p.1 p.2 (activeEmb lamOk θ i) (activeEmb lamOk θ i) *
            rwfSurvive lamOk θ (activeEmb lamOk θ i) +
          rwfTau lamOk θ (activeEmb lamOk θ i) - 1) := by
  filter_upwards [randomAnomalyCov_posSemidef_ae hn] with p hp
  rw [zetaAgnostic_eq_trace hθ hp, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, covRatioMat_diag_apply lamOk _ hθ.le i]

/-- Under `randomAnomalyLaw n`, `zetaAgnostic` is integrable for `0 < n` and `0 < θ`. -/
theorem integrable_zetaAgnostic_randomAnomalyLaw {n : ℕ} (hn : 0 < n)
    (lamOk : Fin n → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun p ↦ zetaAgnostic lamOk (randomAnomalyCov p.1 p.2) θ)
      (randomAnomalyLaw n) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let e := activeEmb lamOk θ
  refine (Integrable.const_mul (integrable_finsetSum _ fun i _ ↦ ?_) _).congr
    (zetaAgnostic_ae_eq_sum hn lamOk hθ).symm
  exact ((((integrable_randomAnomalyCov_entry n (e i) (e i)).const_mul _).mul_const _).add
    (integrable_const _)).sub (integrable_const _)

/-- Exact linearity expectation identity $\zeta_I(\theta) = \mathbb{E}[\zeta(\Sigma^{\mathrm{ko}})]$
over `randomAnomalyLaw n`. -/
theorem zetaWhite_eq_expected_zetaAgnostic {n : ℕ} (hn : 0 < n)
    (lamOk : Fin n → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    zetaWhite lamOk θ =
      ∫ p, zetaAgnostic lamOk (randomAnomalyCov p.1 p.2) θ ∂randomAnomalyLaw n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let e := activeEmb lamOk θ
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin (activeDim lamOk θ))),
      Integrable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (lamOk (e i))⁻¹ * randomAnomalyCov p.1 p.2 (e i) (e i) * rwfSurvive lamOk θ (e i) +
          rwfTau lamOk θ (e i) - 1) (randomAnomalyLaw n) := fun i _ ↦
    ((((integrable_randomAnomalyCov_entry n (e i) (e i)).const_mul _).mul_const _).add
      (integrable_const _)).sub (integrable_const _)
  have hval_term : ∀ i : Fin (activeDim lamOk θ),
      ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
        ((lamOk (e i))⁻¹ * randomAnomalyCov p.1 p.2 (e i) (e i) * rwfSurvive lamOk θ (e i) +
          rwfTau lamOk θ (e i) - 1) ∂randomAnomalyLaw n = uWhite lamOk θ (e i) - 1 := fun i ↦ by
    have hsp : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (lamOk (e i))⁻¹ * randomAnomalyCov p.1 p.2 (e i) (e i) * rwfSurvive lamOk θ (e i) +
          rwfTau lamOk θ (e i) - 1) =
        fun p ↦ ((lamOk (e i))⁻¹ * rwfSurvive lamOk θ (e i)) *
          randomAnomalyCov p.1 p.2 (e i) (e i) + (rwfTau lamOk θ (e i) - 1) := by
      ext p; ring
    rw [hsp, integral_add ((integrable_randomAnomalyCov_entry n (e i) (e i)).const_mul _)
        (integrable_const _),
      integral_const_mul, integral_randomAnomalyCov_entry hn (e i) (e i), Matrix.one_apply_eq,
      mul_one, integral_const, probReal_univ, one_smul, uWhite_def, rwfSurvive_apply,
      rwfTau_lt_of_lt (lt_lamOk_activeEmb lamOk θ i)]
    ring
  rw [integral_congr_ae (zetaAgnostic_ae_eq_sum hn lamOk hθ), integral_const_mul,
    integral_finsetSum _ hint_term]
  simp_rw [hval_term]
  exact (zetaWhite_def lamOk θ).symm

private lemma measurable_matrix_entry {k : ℕ} (r c : Fin k) :
    Measurable (fun A : Matrix (Fin k) (Fin k) ℝ ↦ A r c) :=
  (measurable_pi_apply c).comp (measurable_pi_apply r)

private lemma measurable_matrix_det {k : ℕ} :
    Measurable (fun A : Matrix (Fin k) (Fin k) ℝ ↦ A.det) := by
  have h : (fun A : Matrix (Fin k) (Fin k) ℝ ↦ A.det) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, A (σ i) i := by
    ext A; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact Finset.measurable_sum _ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ measurable_matrix_entry (σ i) i)

private lemma measurable_matrix_inv {k : ℕ} :
    Measurable (fun A : Matrix (Fin k) (Fin k) ℝ ↦ A⁻¹) := by
  have hinv_eq : (fun A : Matrix (Fin k) (Fin k) ℝ ↦ A⁻¹) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hinv_eq]
  refine (measurable_inv.comp measurable_matrix_det).smul
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  have hadj : (fun A : Matrix (Fin k) (Fin k) ℝ ↦ A.adjugate i j) =
      fun A ↦ (A.updateRow j (Pi.single i (1 : ℝ))).det :=
    funext fun A ↦ Matrix.adjugate_apply A i j
  rw [hadj]
  refine measurable_matrix_det.comp
    (measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_)
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self]
  · simp only [Matrix.updateRow_ne hr]; exact measurable_matrix_entry r c

private lemma covKoHat_diag_apply {n : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (i : Fin (activeDim lamOk θ)) :
    covKoHat lamOk covKo θ i i =
      rwfSurvive lamOk θ (activeEmb lamOk θ i) ^ 2 *
        covKo (activeEmb lamOk θ i) (activeEmb lamOk θ i) +
        θ * rwfSurvive lamOk θ (activeEmb lamOk θ i) := by
  simp only [covKoHat_def, activeSubmatrix_apply, anomalousOutCov_def, Matrix.add_apply,
    rwfSurviveMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.diagonal_apply_eq, smul_eq_mul]
  ring

private lemma kappaAware_eq_sum_diag {n : ℕ} (lamOk : Fin n → ℝ)
    {covKo : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ) (hcovKo : covKo.PosSemidef) :
    kappaAware lamOk covKo θ =
      (1 / (2 * Real.log 2)) * ∑ i : Fin (activeDim lamOk θ),
        ((lamOk (activeEmb lamOk θ i) - θ)⁻¹ * covKoHat lamOk covKo θ i i +
          (lamOk (activeEmb lamOk θ i) - θ) * (covKoHat lamOk covKo θ)⁻¹ i i - 2) := by
  let k := activeDim lamOk θ
  have hA : (covKoHat lamOk covKo θ).PosDef := covKoHat_posDef hθ hcovKo
  have hB : (covOkHat lamOk θ).PosDef := covOkHat_posDef hθ.le
  have hinv_ratio : (covRatioMat lamOk covKo θ)⁻¹ =
      (covKoHat lamOk covKo θ)⁻¹ * covOkHat lamOk θ := by
    rw [covRatioMat_def]; refine Matrix.inv_eq_right_inv ?_
    have h1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    have h2 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
    calc
      ((covOkHat lamOk θ)⁻¹ * covKoHat lamOk covKo θ) *
          ((covKoHat lamOk covKo θ)⁻¹ * covOkHat lamOk θ)
        = (covOkHat lamOk θ)⁻¹ *
            ((covKoHat lamOk covKo θ * (covKoHat lamOk covKo θ)⁻¹) * covOkHat lamOk θ) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.one_mul, h2]
  have h2 : ((2 : ℕ) • (1 : Matrix (Fin k) (Fin k) ℝ)).trace = ∑ _ : Fin k, (2 : ℝ) := by
    rw [show (2 : ℕ) • (1 : Matrix (Fin k) (Fin k) ℝ) = (2 : ℝ) • 1 from by ext i j; simp,
      Matrix.trace_smul, Matrix.trace_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, smul_eq_mul, mul_comm]
  rw [kappaAware_eq_trace hθ hcovKo, Matrix.trace_sub, Matrix.trace_add, hinv_ratio,
    covRatioMat_def, covOkHat_inv_eq_diag lamOk hθ.le, covOkHat_eq_diag_sub lamOk hθ.le, h2,
    Matrix.trace, Matrix.trace, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_comm ((covKoHat lamOk covKo θ)⁻¹ i i)]

private lemma inv_diag_le_of_posDef_add {k : ℕ} {A D M₁ : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hM₁ : M₁.PosSemidef) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i)
    (hD : D = Matrix.diagonal d) (hsum : A = D + M₁) (i : Fin k) :
    A⁻¹ i i ≤ (d i)⁻¹ := by
  have hx0 : 0 ≤ A⁻¹ i i := hA.inv.posSemidef.diag_nonneg
  let eᵢ : Fin k → ℝ := Pi.single i 1
  let v : Fin k → ℝ := A⁻¹ *ᵥ eᵢ
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hquad : v ⬝ᵥ (A *ᵥ v) = A⁻¹ i i := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    simp [eᵢ, dotProduct, Pi.single_apply]
  have hM_nn : 0 ≤ v ⬝ᵥ (M₁ *ᵥ v) := by simpa using hM₁.dotProduct_mulVec_nonneg v
  have hquad_ge : v ⬝ᵥ (D *ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
    rw [hsum, Matrix.add_mulVec, dotProduct_add]; linarith
  have hv_i : v i = A⁻¹ i i := by simp [v, eᵢ]
  have hD_quad : d i * (A⁻¹ i i) ^ 2 ≤ v ⬝ᵥ (D *ᵥ v) := by
    rw [hD, dotProduct]; simp only [Matrix.mulVec_diagonal]
    have hnonneg : ∀ j, 0 ≤ v j * (d j * v j) := fun j ↦ by
      have : v j * (d j * v j) = d j * v j ^ 2 := by ring
      rw [this]; exact mul_nonneg (hd j).le (sq_nonneg _)
    calc
      d i * (A⁻¹ i i) ^ 2 = v i * (d i * v i) := by rw [hv_i]; ring
      _ ≤ ∑ j : Fin k, v j * (d j * v j) := Finset.single_le_sum (fun j _ ↦ hnonneg j)
          (Finset.mem_univ i)
  have hle : d i * (A⁻¹ i i) ^ 2 ≤ A⁻¹ i i := hD_quad.trans (hquad_ge.trans_eq hquad)
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · rw [← h0]; exact inv_nonneg.mpr (hd i).le
  · have hmul_le : d i * A⁻¹ i i ≤ 1 := by nlinarith
    rw [inv_eq_one_div (d i), le_div_iff₀' (hd i)]; exact hmul_le

/-- Under `randomAnomalyLaw n`, `kappaAware` is integrable for `0 < n` and `0 < θ`. -/
theorem integrable_kappaAware_randomAnomalyLaw {n : ℕ} (hn : 0 < n)
    (lamOk : Fin n → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun p ↦ kappaAware lamOk (randomAnomalyCov p.1 p.2) θ)
      (randomAnomalyLaw n) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let k := activeDim lamOk θ
  let e := activeEmb lamOk θ
  let b : Fin k → ℝ := fun i ↦ lamOk (e i) - θ
  let s : Fin k → ℝ := fun i ↦ rwfSurvive lamOk θ (e i)
  let d : Fin k → ℝ := fun i ↦ θ * s i
  have hb : ∀ i, 0 < b i := fun i ↦ sub_pos.mpr (lt_lamOk_activeEmb lamOk θ i)
  have hd : ∀ i, 0 < d i := fun i ↦
    mul_pos hθ (rwfSurvive_pos_of_lt_w hθ.le (lt_lamOk_activeEmb lamOk θ i))
  have hmeas : Measurable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (1 / (2 * Real.log 2)) * (covRatioMat lamOk (randomAnomalyCov p.1 p.2) θ +
        (covRatioMat lamOk (randomAnomalyCov p.1 p.2) θ)⁻¹ - 2 • 1).trace) := by
    have hcont_cov : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        EuclideanSpace ℝ (Fin n) ↦ randomAnomalyCov p.1 p.2) := by
      refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
      simp_rw [randomAnomalyCov_apply]
      exact continuous_finsetSum _ fun l _ ↦
        (((continuous_subtype_val.matrix_elem r l).comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_snd)).mul
          ((continuous_subtype_val.matrix_elem c l).comp continuous_fst)
    have hcont_ratio : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        EuclideanSpace ℝ (Fin n) ↦ covRatioMat lamOk (randomAnomalyCov p.1 p.2) θ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [covRatioMat_def, Matrix.mul_apply, covKoHat_def, activeSubmatrix_apply,
        anomalousOutCov_def, Matrix.add_apply]
      refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul ?_
      have hcent : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
          EuclideanSpace ℝ (Fin n) ↦ (rwfSurviveMat lamOk θ * randomAnomalyCov p.1 p.2 *
            rwfSurviveMat lamOk θ) (activeEmb lamOk θ m) (activeEmb lamOk θ j)) := by
        simp only [Matrix.mul_apply]
        refine continuous_finsetSum _ fun r _ ↦
          (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
            (((continuous_apply r).comp (continuous_apply c)).comp
              hcont_cov)).mul continuous_const
      exact hcent.add continuous_const
    have hmeas_ratio := hcont_ratio.measurable
    have hmeas_tr : Measurable (fun A : Matrix (Fin k) (Fin k) ℝ ↦ A.trace) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_matrix_entry i i
    exact measurable_const.mul (hmeas_tr.comp ((hmeas_ratio.add
      (measurable_matrix_inv.comp hmeas_ratio)).sub measurable_const))
  have hae_eq : (fun p ↦ kappaAware lamOk (randomAnomalyCov p.1 p.2) θ) =ᵐ[randomAnomalyLaw n]
      fun p ↦ (1 / (2 * Real.log 2)) * (covRatioMat lamOk (randomAnomalyCov p.1 p.2) θ +
        (covRatioMat lamOk (randomAnomalyCov p.1 p.2) θ)⁻¹ - 2 • 1).trace := by
    filter_upwards [randomAnomalyCov_posSemidef_ae hn] with p hp
    exact kappaAware_eq_trace hθ hp
  have hdom_int : Integrable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (1 / (2 * Real.log 2)) * ∑ i : Fin k,
        ((b i)⁻¹ * (s i ^ 2 * randomAnomalyCov p.1 p.2 (e i) (e i) + d i) + b i * (d i)⁻¹))
      (randomAnomalyLaw n) := by
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
    exact ((((integrable_randomAnomalyCov_entry n (e i) (e i)).const_mul _).add
      (integrable_const _)).const_mul _).add (integrable_const _)
  refine hdom_int.mono' (hmeas.aestronglyMeasurable.congr hae_eq.symm) ?_
  filter_upwards [randomAnomalyCov_posSemidef_ae hn] with p hp
  rw [Real.norm_of_nonneg (kappaAware_nonneg _ _ _), kappaAware_eq_sum_diag lamOk hθ hp]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (div_nonneg zero_le_one (mul_nonneg zero_le_two log_two_pos_w.le))
  let M₁ := activeSubmatrix (rwfSurviveMat lamOk θ * randomAnomalyCov p.1 p.2 *
    rwfSurviveMat lamOk θ) lamOk θ
  have hM₁ : M₁.PosSemidef := by
    have hherm : (rwfSurviveMat lamOk θ).IsHermitian := by
      rw [rwfSurviveMat_def]; exact Matrix.isHermitian_diagonal_of_self_adjoint _ rfl
    have h1 : (rwfSurviveMat lamOk θ * randomAnomalyCov p.1 p.2 *
        rwfSurviveMat lamOk θ).PosSemidef := by
      simpa only [hherm.eq] using hp.mul_mul_conjTranspose_same (rwfSurviveMat lamOk θ)
    exact h1.submatrix (activeEmb lamOk θ)
  have hsum : covKoHat lamOk (randomAnomalyCov p.1 p.2) θ = Matrix.diagonal d + M₁ := by
    ext r c; by_cases hrc : r = c
    · subst hrc
      simp only [M₁, covKoHat_def, activeSubmatrix_apply, anomalousOutCov_def, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, rwfSurviveMat_apply, ↓reduceIte,
        Matrix.diagonal_apply_eq, d, s, e]
      ring
    · simp only [M₁, covKoHat_def, activeSubmatrix_apply, anomalousOutCov_def, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, rwfSurviveMat_apply,
        (activeEmb lamOk θ).injective.ne hrc, ↓reduceIte, mul_zero,
        Matrix.diagonal_apply_ne _ hrc, add_zero, zero_add]
  have hinv_le := inv_diag_le_of_posDef_add (covKoHat_posDef hθ hp) hM₁ hd rfl hsum i
  rw [covKoHat_diag_apply]
  change (b i)⁻¹ * (s i ^ 2 * randomAnomalyCov p.1 p.2 (e i) (e i) + d i) +
      b i * (covKoHat lamOk (randomAnomalyCov p.1 p.2) θ)⁻¹ i i - 2 ≤
    (b i)⁻¹ * (s i ^ 2 * randomAnomalyCov p.1 p.2 (e i) (e i) + d i) + b i * (d i)⁻¹
  linarith [mul_le_mul_of_nonneg_left hinv_le (hb i).le]

private lemma two_mul_inv_sub_le_inv_diag {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (i : Fin k) (t : ℝ) :
    2 * t⁻¹ - (t⁻¹) ^ 2 * A i i ≤ A⁻¹ i i := by
  let eᵢ : Fin k → ℝ := Pi.single i 1
  let u : Fin k → ℝ := A⁻¹ *ᵥ eᵢ
  let w : Fin k → ℝ := u - t⁻¹ • eᵢ
  have hw_nn : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg w
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAsym : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hAu : A *ᵥ u = eᵢ := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hAw : A *ᵥ w = eᵢ - t⁻¹ • (A *ᵥ eᵢ) := by
    dsimp only [w]; rw [Matrix.mulVec_sub, hAu, Matrix.mulVec_smul]
  have hu_e : u ⬝ᵥ eᵢ = A⁻¹ i i := by simp [u, eᵢ, dotProduct, Pi.single_apply]
  have he_e : (t⁻¹ • eᵢ) ⬝ᵥ eᵢ = t⁻¹ := by simp [eᵢ, dotProduct, Pi.single_apply]
  have he_Ae : (t⁻¹ • eᵢ) ⬝ᵥ (t⁻¹ • (A *ᵥ eᵢ)) = (t⁻¹) ^ 2 * A i i := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hAe : eᵢ ⬝ᵥ (A *ᵥ eᵢ) = A i i := by simp [eᵢ, dotProduct, Pi.single_apply]
    rw [hAe]; ring
  have hu_Ae : u ⬝ᵥ (t⁻¹ • (A *ᵥ eᵢ)) = t⁻¹ := by
    rw [dotProduct_smul, smul_eq_mul]
    have h1 : u ⬝ᵥ (A *ᵥ eᵢ) = 1 := by
      have hcol : ∀ r, (A *ᵥ eᵢ) r = A i r := fun r ↦
        (by simp [eᵢ] : (A *ᵥ eᵢ) r = A r i).trans (congrFun (congrFun hAsym i) r)
      calc
        u ⬝ᵥ (A *ᵥ eᵢ) = ∑ r : Fin k, u r * (A *ᵥ eᵢ) r := rfl
        _ = ∑ r : Fin k, A i r * u r := Finset.sum_congr rfl fun r _ ↦ by rw [hcol r, mul_comm]
        _ = (A *ᵥ u) i := rfl
        _ = 1 := by rw [hAu]; simp [eᵢ]
    rw [h1, mul_one]
  have hexp : w ⬝ᵥ (A *ᵥ w) = A⁻¹ i i - 2 * t⁻¹ + (t⁻¹) ^ 2 * A i i := by
    dsimp only [w]
    rw [hAw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hu_e, hu_Ae, he_e, he_Ae]
    ring
  linarith

/-- Convexity Jensen bound $\kappa_I(\theta) \le \mathbb{E}[\kappa(\Sigma^{\mathrm{ko}})]$ over
`randomAnomalyLaw n`. -/
theorem kappaWhite_le_expected_kappaAware {n : ℕ} (hn : 0 < n)
    (lamOk : Fin n → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    kappaWhite lamOk θ ≤
      ∫ p, kappaAware lamOk (randomAnomalyCov p.1 p.2) θ ∂randomAnomalyLaw n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let k := activeDim lamOk θ
  let e := activeEmb lamOk θ
  let b : Fin k → ℝ := fun i ↦ lamOk (e i) - θ
  have hb : ∀ i, 0 < b i := fun i ↦ sub_pos.mpr (lt_lamOk_activeEmb lamOk θ i)
  let s : Fin k → ℝ := fun i ↦ rwfSurvive lamOk θ (e i)
  let a₀ : Fin k → ℝ := fun i ↦ s i ^ 2 + θ * s i
  have ha₀_pos : ∀ i, 0 < a₀ i := fun i ↦ by
    have hs : 0 < s i := rwfSurvive_pos_of_lt_w hθ.le (lt_lamOk_activeEmb lamOk θ i)
    dsimp only [a₀]; positivity
  have hu_eq : ∀ i, a₀ i / b i = uWhite lamOk θ (e i) := fun i ↦ by
    have hlt := lt_lamOk_activeEmb lamOk θ i
    have hlam_ne : lamOk (activeEmb lamOk θ i) ≠ 0 := (lt_trans hθ hlt).ne'
    have hsub_ne : lamOk (activeEmb lamOk θ i) - θ ≠ 0 := (sub_pos.mpr hlt).ne'
    dsimp only [a₀, b, s, e]
    rw [uWhite_def, rwfSurvive_apply, rwfTau_lt_of_lt hlt]
    field_simp [hlam_ne, hsub_ne]
  let diagA : (Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n)) → Fin k → ℝ :=
    fun p i ↦ s i ^ 2 * randomAnomalyCov p.1 p.2 (e i) (e i) + θ * s i
  let L : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    (1 / (2 * Real.log 2)) * ∑ i : Fin k,
      ((b i)⁻¹ * diagA p i + b i * (2 * (a₀ i)⁻¹ - ((a₀ i)⁻¹) ^ 2 * diagA p i) - 2)
  have hdiagA_int : ∀ i : Fin k, Integrable (fun p ↦ diagA p i) (randomAnomalyLaw n) := fun i ↦
    ((integrable_randomAnomalyCov_entry n (e i) (e i)).const_mul (s i ^ 2)).add
      (integrable_const _)
  have hL_term_int : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun p ↦ (b i)⁻¹ * diagA p i +
        b i * (2 * (a₀ i)⁻¹ - ((a₀ i)⁻¹) ^ 2 * diagA p i) - 2) (randomAnomalyLaw n) := fun i _ ↦
    (((hdiagA_int i).const_mul (b i)⁻¹).add
      (((integrable_const _).sub ((hdiagA_int i).const_mul _)).const_mul (b i))).sub
      (integrable_const _)
  have hL_int : Integrable L (randomAnomalyLaw n) :=
    (integrable_finsetSum _ hL_term_int).const_mul _
  have hle_ae : L ≤ᵐ[randomAnomalyLaw n]
      fun p ↦ kappaAware lamOk (randomAnomalyCov p.1 p.2) θ := by
    filter_upwards [randomAnomalyCov_posSemidef_ae hn] with p hp
    rw [kappaAware_eq_sum_diag lamOk hθ hp]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (div_nonneg zero_le_one (mul_nonneg zero_le_two log_two_pos_w.le))
    have hsupp := two_mul_inv_sub_le_inv_diag (covKoHat_posDef hθ hp) i (a₀ i)
    rw [covKoHat_diag_apply] at hsupp ⊢
    change (b i)⁻¹ * diagA p i + b i * (2 * (a₀ i)⁻¹ - (a₀ i)⁻¹ ^ 2 * diagA p i) - 2 ≤
      (b i)⁻¹ * diagA p i + b i * (covKoHat lamOk (randomAnomalyCov p.1 p.2) θ)⁻¹ i i - 2
    change 2 * (a₀ i)⁻¹ - (a₀ i)⁻¹ ^ 2 * diagA p i ≤
      (covKoHat lamOk (randomAnomalyCov p.1 p.2) θ)⁻¹ i i at hsupp
    linarith [mul_le_mul_of_nonneg_left hsupp (hb i).le]
  have hL_val : ∫ p, L p ∂randomAnomalyLaw n = kappaWhite lamOk θ := by
    dsimp only [L]
    rw [integral_const_mul, integral_finsetSum _ hL_term_int, kappaWhite_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_d : ∫ p, diagA p i ∂randomAnomalyLaw n = a₀ i := by
      dsimp only [diagA, a₀]
      rw [integral_add ((integrable_randomAnomalyCov_entry n (e i) (e i)).const_mul _)
          (integrable_const _),
        integral_const_mul, integral_randomAnomalyCov_entry hn (e i) (e i), Matrix.one_apply_eq,
        mul_one, integral_const, probReal_univ, one_smul]
    have hrew : (fun p ↦ (b i)⁻¹ * diagA p i +
          b i * (2 * (a₀ i)⁻¹ - ((a₀ i)⁻¹) ^ 2 * diagA p i) - 2) =
        fun p ↦ ((b i)⁻¹ - b i * ((a₀ i)⁻¹) ^ 2) * diagA p i +
          (2 * b i * (a₀ i)⁻¹ - 2) := by ext p; ring
    rw [hrew, integral_add ((hdiagA_int i).const_mul _) (integrable_const _), integral_const_mul,
      hint_d, integral_const, probReal_univ, one_smul, ← hu_eq i]
    have ha_ne : a₀ i ≠ 0 := (ha₀_pos i).ne'
    have hb_ne : b i ≠ 0 := (hb i).ne'
    field_simp [ha_ne, hb_ne]
    ring
  rw [← hL_val]
  exact integral_mono_ae hL_int (integrable_kappaAware_randomAnomalyLaw hn lamOk hθ) hle_ae

end AverageAndJensen

/-! ### 3. Critical Eigenvalue Index, Theorem 1, and Erratum 1 -/

section Theorem1AndErratum1

/-- Critical eigenvalue index $\bar{k} = \max \{k : \lambda_k^{\mathrm{ok}} \ge 1\}$ when such an
index exists, defaulting to $0$ otherwise. -/
noncomputable def criticalIndex {n : ℕ} [NeZero n] (lamOk : Fin n → ℝ) : Fin n :=
  if h : (Finset.univ.filter fun k : Fin n ↦ 1 ≤ lamOk k).Nonempty then
    (Finset.univ.filter fun k : Fin n ↦ 1 ≤ lamOk k).max' h
  else 0

/-- Definitional unfolding of `criticalIndex`. -/
theorem criticalIndex_def {n : ℕ} [NeZero n] (lamOk : Fin n → ℝ) :
    criticalIndex lamOk =
      if h : (Finset.univ.filter fun k : Fin n ↦ 1 ≤ lamOk k).Nonempty then
        (Finset.univ.filter fun k : Fin n ↦ 1 ≤ lamOk k).max' h
      else 0 := rfl

/-- For a nonempty spectrum summing to $n$, at least one coordinate satisfies
$1 \le \lambda_k^{\mathrm{ok}}$. -/
theorem filter_one_le_nonempty {n : ℕ} [NeZero n] {lamOk : Fin n → ℝ}
    (hsum : ∑ j, lamOk j = (n : ℝ)) :
    (Finset.univ.filter fun k : Fin n ↦ 1 ≤ lamOk k).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
  have hlt : ∀ k ∈ (Finset.univ : Finset (Fin n)), lamOk k < 1 := fun k hk ↦
    not_le.mp (h hk)
  have hsum_lt : ∑ k : Fin n, lamOk k < ∑ _ : Fin n, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum]
    at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- When $\sum_j \lambda_j^{\mathrm{ok}} = n$, `criticalIndex lamOk` is the greatest index $k$
satisfying $1 \le \lambda_k^{\mathrm{ok}}$. -/
theorem criticalIndex_isGreatest {n : ℕ} [NeZero n] {lamOk : Fin n → ℝ}
    (hsum : ∑ j, lamOk j = (n : ℝ)) :
    IsGreatest {k : Fin n | 1 ≤ lamOk k} (criticalIndex lamOk) := by
  have hne := filter_one_le_nonempty hsum
  have hci : criticalIndex lamOk =
      (Finset.univ.filter fun k : Fin n ↦ 1 ≤ lamOk k).max' hne := by
    rw [criticalIndex_def]; split_ifs; rfl
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, hci]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  · rw [hci]
    exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- At zero distortion ($\theta = 0$), $\zeta_I(0) = \frac{1}{2 \ln 2} \sum_j
((\lambda_j^{\mathrm{ok}})^{-1} - 1)$ for strictly positive $\lambda^{\mathrm{ok}}$. -/
theorem zetaWhite_zero_eq_inv_sum {n : ℕ} {lamOk : Fin n → ℝ}
    (hpos : ∀ j, 0 < lamOk j) :
    zetaWhite lamOk 0 =
      (1 / (2 * Real.log 2)) * ∑ j : Fin n, ((lamOk j)⁻¹ - 1) := by
  rw [zetaWhite_eq_max_sum hpos 0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_zero, max_eq_right (hpos j).le]
  have hne : lamOk j ≠ 0 := (hpos j).ne'
  field_simp [hne]

/-- Sum-of-squares identity $\zeta_I(0) = \frac{1}{2 \ln 2} \sum_j
\frac{(1 - \lambda_j^{\mathrm{ok}})^2}{\lambda_j^{\mathrm{ok}}}$ when
$\lambda_j^{\mathrm{ok}} > 0$ and $\sum_j \lambda_j^{\mathrm{ok}} = n$. -/
theorem zetaWhite_zero_eq_sum_sq {n : ℕ} {lamOk : Fin n → ℝ}
    (hpos : ∀ j, 0 < lamOk j) (hsum : ∑ j, lamOk j = (n : ℝ)) :
    zetaWhite lamOk 0 =
      (1 / (2 * Real.log 2)) * ∑ j : Fin n, (1 - lamOk j) ^ 2 / lamOk j := by
  rw [zetaWhite_zero_eq_inv_sum hpos]
  congr 1
  have hzero : ∑ j : Fin n, (lamOk j - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_self]
  calc
    ∑ j : Fin n, ((lamOk j)⁻¹ - 1)
      = ∑ j : Fin n, ((lamOk j)⁻¹ - 1) + ∑ j : Fin n, (lamOk j - 1) := by
          rw [hzero, add_zero]
    _ = ∑ j : Fin n, (((lamOk j)⁻¹ - 1) + (lamOk j - 1)) :=
          Finset.sum_add_distrib.symm
    _ = ∑ j : Fin n, (1 - lamOk j) ^ 2 / lamOk j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hne : lamOk j ≠ 0 := (hpos j).ne'
          field_simp [hne]
          ring

/-- At zero distortion, $\zeta_I(0) \ge 0$ whenever $\lambda_j^{\mathrm{ok}} > 0$ and
$\sum_j \lambda_j^{\mathrm{ok}} = n$. -/
theorem zetaWhite_zero_nonneg {n : ℕ} {lamOk : Fin n → ℝ}
    (hpos : ∀ j, 0 < lamOk j) (hsum : ∑ j, lamOk j = (n : ℝ)) :
    0 ≤ zetaWhite lamOk 0 := by
  rw [zetaWhite_zero_eq_sum_sq hpos hsum]
  have hc : 0 ≤ 1 / (2 * Real.log 2) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two log_two_pos_w.le)
  exact mul_nonneg hc (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hpos j).le)

/-- At zero distortion, $\zeta_I(0) > 0$ whenever $\lambda_j^{\mathrm{ok}} > 0$,
$\sum_j \lambda_j^{\mathrm{ok}} = n$, and $\lambda^{\mathrm{ok}}$ is not identically $1$. -/
theorem zetaWhite_zero_pos {n : ℕ} {lamOk : Fin n → ℝ}
    (hpos : ∀ j, 0 < lamOk j) (hsum : ∑ j, lamOk j = (n : ℝ))
    (hne : ∃ j, lamOk j ≠ 1) :
    0 < zetaWhite lamOk 0 := by
  obtain ⟨j₀, hj₀⟩ := hne
  rw [zetaWhite_zero_eq_sum_sq hpos hsum]
  have hc : 0 < 1 / (2 * Real.log 2) := div_pos one_pos (mul_pos two_pos log_two_pos_w)
  refine mul_pos hc ?_
  calc
    0 = ∑ _ : Fin n, (0 : ℝ) := Finset.sum_const_zero.symm
    _ < ∑ j : Fin n, (1 - lamOk j) ^ 2 / lamOk j :=
      Finset.sum_lt_sum (fun j _ ↦ div_nonneg (sq_nonneg _) (hpos j).le)
        ⟨j₀, Finset.mem_univ j₀,
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀.symm)) (hpos j₀)⟩

/-- When $\theta$ is at least every normal eigenvalue, no coordinate is active and
$\zeta_I(\theta) = 0$. -/
theorem zetaWhite_eq_zero_of_forall_le {n : ℕ} {lamOk : Fin n → ℝ} {θ : ℝ}
    (hle : ∀ j, lamOk j ≤ θ) :
    zetaWhite lamOk θ = 0 := by
  rw [zetaWhite_def, sum_activeEmb lamOk θ (fun j ↦ uWhite lamOk θ j - 1)]
  have hemp : (Finset.univ.filter fun j : Fin n ↦ θ < lamOk j) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_lt.mpr (hle j)
  rw [hemp, Finset.sum_empty, mul_zero]

/-- For an antitone normal spectrum, $\zeta_I(\lambda_0^{\mathrm{ok}}) = 0$. -/
theorem zetaWhite_lamOk_zero {n : ℕ} [NeZero n] {lamOk : Fin n → ℝ}
    (hant : Antitone lamOk) :
    zetaWhite lamOk (lamOk 0) = 0 :=
  zetaWhite_eq_zero_of_forall_le fun j ↦ hant (Fin.zero_le j)

/-- Away from eigenvalue thresholds ($\theta \ne \lambda_j^{\mathrm{ok}}$), $\zeta_I$ is
differentiable at $\theta$ with derivative
$\frac{1}{2 \ln 2} \sum_{i < n_\theta} \frac{1}{\lambda_{e(i)}^{\mathrm{ok}}}
\left(1 - \frac{1}{\lambda_{e(i)}^{\mathrm{ok}}}\right)$. -/
theorem hasDerivAt_zetaWhite {n : ℕ} {lamOk : Fin n → ℝ} (hpos : ∀ j, 0 < lamOk j)
    {θ : ℝ} (hne : ∀ j, θ ≠ lamOk j) :
    HasDerivAt (zetaWhite lamOk)
      ((1 / (2 * Real.log 2)) * ∑ i : Fin (activeDim lamOk θ),
        (lamOk (activeEmb lamOk θ i))⁻¹ * (1 - (lamOk (activeEmb lamOk θ i))⁻¹)) θ := by
  have heq : zetaWhite lamOk = fun x ↦ (1 / (2 * Real.log 2)) *
      ∑ j : Fin n, max 0 (lamOk j - x) * (1 - lamOk j) / lamOk j ^ 2 :=
    funext (zetaWhite_eq_max_sum hpos)
  have hfn : (fun x : ℝ ↦ ∑ j : Fin n, max 0 (lamOk j - x) * (1 - lamOk j) / lamOk j ^ 2) =
      ∑ j ∈ Finset.univ, fun x : ℝ ↦ max 0 (lamOk j - x) * (1 - lamOk j) / lamOk j ^ 2 := by
    ext x; simp
  rw [heq, sum_activeEmb lamOk θ (fun j ↦ (lamOk j)⁻¹ * (1 - (lamOk j)⁻¹)), Finset.sum_filter]
  refine HasDerivAt.const_mul _ ?_
  rw [hfn]
  refine HasDerivAt.sum fun j _ ↦ ?_
  rcases lt_or_gt_of_ne (hne j) with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hlin : HasDerivAt (fun x : ℝ ↦ (lamOk j - x) * (1 - lamOk j) / lamOk j ^ 2)
        ((lamOk j)⁻¹ * (1 - (lamOk j)⁻¹)) θ := by
      have hd : HasDerivAt (fun x : ℝ ↦ (lamOk j - x) * (1 - lamOk j) / lamOk j ^ 2)
          (((0 - 1) * (1 - lamOk j)) / lamOk j ^ 2) θ :=
        (((hasDerivAt_const θ (lamOk j)).sub (hasDerivAt_id θ)).mul_const
          (1 - lamOk j)).div_const (lamOk j ^ 2)
      convert hd using 1
      have hj_ne : lamOk j ≠ 0 := (hpos j).ne'
      field_simp [hj_ne]; ring
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    rw [max_eq_right (sub_pos.mpr hx).le]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
    refine (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    have hx_lt : lamOk j < x := hx
    rw [max_eq_left (sub_nonpos.mpr hx_lt.le), zero_mul, zero_div]

/-- Above the critical eigenvalue $\lambda_{\bar{k}}^{\mathrm{ok}}$, $\zeta_I$ is strictly
increasing on $[\lambda_{\bar{k}}^{\mathrm{ok}}, \lambda_0^{\mathrm{ok}}]$. -/
theorem zetaWhite_strictMonoOn_above_critical {n : ℕ} [NeZero n] {lamOk : Fin n → ℝ}
    (hpos : ∀ j, 0 < lamOk j) (hsum : ∑ j, lamOk j = (n : ℝ)) :
    StrictMonoOn (zetaWhite lamOk) (Set.Icc (lamOk (criticalIndex lamOk)) (lamOk 0)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ h12
  have h1_le : 1 ≤ θ₁ := (criticalIndex_isGreatest hsum).1.trans hθ₁.1
  have h2_le : θ₂ ≤ lamOk 0 := hθ₂.2
  rw [zetaWhite_eq_max_sum hpos θ₁, zetaWhite_eq_max_sum hpos θ₂]
  have hc : 0 < 1 / (2 * Real.log 2) := div_pos one_pos (mul_pos two_pos log_two_pos_w)
  refine mul_lt_mul_of_pos_left ?_ hc
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
  · rcases le_or_gt (lamOk j) 1 with hj | hj
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), zero_mul, zero_div]
    · have hneg : (1 - lamOk j) / lamOk j ^ 2 < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr hj) (sq_pos_of_pos (hpos j))
      have hmax : max 0 (lamOk j - θ₂) ≤ max 0 (lamOk j - θ₁) :=
        max_le_max_left 0 (by linarith)
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonpos_right hmax hneg.le
  · have hj0 : 1 < lamOk 0 := by linarith
    have hneg0 : (1 - lamOk 0) / lamOk 0 ^ 2 < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hj0) (sq_pos_of_pos (hpos 0))
    rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_neg_right (by linarith) hneg0

/-- Whenever $\lambda_j^{\mathrm{ok}} > 0$, $1 \le \theta$, and at least one coordinate satisfies
$\theta < \lambda_j^{\mathrm{ok}}$, we have $\zeta_I(\theta) < 0$. -/
theorem zetaWhite_neg_of_one_le {n : ℕ} {lamOk : Fin n → ℝ} (hpos : ∀ j, 0 < lamOk j)
    {θ : ℝ} (hθ : 1 ≤ θ) (hlt : ∃ j, θ < lamOk j) :
    zetaWhite lamOk θ < 0 := by
  obtain ⟨j₀, hj₀⟩ := hlt
  rw [zetaWhite_eq_max_sum hpos θ]
  have hc : 0 < 1 / (2 * Real.log 2) := div_pos one_pos (mul_pos two_pos log_two_pos_w)
  refine mul_neg_of_pos_of_neg hc ?_
  calc
    ∑ j : Fin n, max 0 (lamOk j - θ) * (1 - lamOk j) / lamOk j ^ 2
      < ∑ _ : Fin n, (0 : ℝ) := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
        · rcases le_or_gt (lamOk j) θ with hj | hj
          · rw [max_eq_left (sub_nonpos.mpr hj), zero_mul, zero_div]
          · have hj1 : 1 < lamOk j := hθ.trans_lt hj
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (sub_nonpos.mpr hj1.le))
              (sq_nonneg _)
        · have hj1 : 1 < lamOk j₀ := hθ.trans_lt hj₀
          rw [max_eq_right (sub_pos.mpr hj₀).le]
          exact div_neg_of_neg_of_pos
            (mul_neg_of_pos_of_neg (sub_pos.mpr hj₀) (sub_neg.mpr hj1))
            (sq_pos_of_pos (hpos j₀))
    _ = 0 := Finset.sum_const_zero

/-- For any strictly positive normal spectrum $\lambda^{\mathrm{ok}}$ summing to $n$, there
exists a distortion threshold $0 < \theta < \lambda_{\bar{k}}^{\mathrm{ok}}$ at which
$\zeta_I(\theta) = 0$. -/
theorem theorem1_zetaWhite_vanishes {n : ℕ} [NeZero n] {lamOk : Fin n → ℝ}
    (hpos : ∀ j, 0 < lamOk j) (hsum : ∑ j, lamOk j = (n : ℝ)) :
    ∃ θ, 0 < θ ∧ θ < lamOk (criticalIndex lamOk) ∧ zetaWhite lamOk θ = 0 := by
  have hcrit : 1 ≤ lamOk (criticalIndex lamOk) := (criticalIndex_isGreatest hsum).1
  by_cases hall : ∀ j, lamOk j = 1
  · refine ⟨1 / 2, by norm_num, by linarith, ?_⟩
    rw [zetaWhite_eq_max_sum hpos (1 / 2)]
    have hz : ∑ j : Fin n, max 0 (lamOk j - 1 / 2) * (1 - lamOk j) / lamOk j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hall j]; norm_num
    rw [hz, mul_zero]
  · push Not at hall
    have hex_gt : ∃ j, 1 < lamOk j := by
      by_contra hle
      push Not at hle
      obtain ⟨j₀, hj₀⟩ := hall
      have hlt₀ : lamOk j₀ < 1 := lt_of_le_of_ne (hle j₀) hj₀
      have hsum_lt : ∑ j : Fin n, lamOk j < ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨j₀, Finset.mem_univ j₀, hlt₀⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum]
        at hsum_lt
      exact lt_irrefl _ hsum_lt
    have h0 : 0 < zetaWhite lamOk 0 := zetaWhite_zero_pos hpos hsum hall
    have h1 : zetaWhite lamOk 1 < 0 := zetaWhite_neg_of_one_le hpos le_rfl hex_gt
    have hmem : (0 : ℝ) ∈ Set.Icc (zetaWhite lamOk 1) (zetaWhite lamOk 0) :=
      ⟨h1.le, h0.le⟩
    obtain ⟨θ, hθ_icc, hθ_eq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      (continuous_zetaWhite hpos).continuousOn hmem
    have hne0 : θ ≠ 0 := fun h ↦ by subst h; linarith
    have hne1 : θ ≠ 1 := fun h ↦ by subst h; linarith
    exact ⟨θ, lt_of_le_of_ne hθ_icc.1 hne0.symm,
      (lt_of_le_of_ne hθ_icc.2 hne1).trans_le hcrit, hθ_eq⟩

/-- Companion formulation of white-anomaly agnostic root existence directly in terms of
`zetaAgnostic lamOk 1 θ`. -/
theorem theorem1_zetaAgnostic_white_vanishes {n : ℕ} [NeZero n] {lamOk : Fin n → ℝ}
    (hpos : ∀ j, 0 < lamOk j) (hsum : ∑ j, lamOk j = (n : ℝ)) :
    ∃ θ, 0 < θ ∧ θ < lamOk (criticalIndex lamOk) ∧
      zetaWhite lamOk θ = 0 ∧ zetaAgnostic lamOk 1 θ = 0 := by
  obtain ⟨θ, hθ0, hθk, hz⟩ := theorem1_zetaWhite_vanishes hpos hsum
  exact ⟨θ, hθ0, hθk, hz, (zetaWhite_eq_zetaAgnostic_one hθ0).symm.trans hz⟩

/-- Counterexample for a degenerate normal eigenvalue: for $\lambda^{\mathrm{ok}} = (2, 0)$, the
spectrum is antitone, nonnegative, positive semidefinite, and has trace $2$ with
$\lambda_{\bar{k}}^{\mathrm{ok}} = 2$, yet $\zeta_I(\theta) < 0$ and
$\zeta(\Sigma^{\mathrm{ok}}, I_2, \theta) < 0$ for every $\theta \in (0, 2)$. -/
theorem erratum1_counterexample :
    Antitone (![2, 0] : Fin 2 → ℝ) ∧
      (∀ j, 0 ≤ (![2, 0] : Fin 2 → ℝ) j) ∧
      (Matrix.diagonal (![2, 0] : Fin 2 → ℝ)).PosSemidef ∧
      (Matrix.diagonal (![2, 0] : Fin 2 → ℝ)).trace = 2 ∧
      criticalIndex (![2, 0] : Fin 2 → ℝ) = 0 ∧
      (![2, 0] : Fin 2 → ℝ) (criticalIndex (![2, 0] : Fin 2 → ℝ)) = 2 ∧
      ∀ θ, 0 < θ → θ < 2 →
        zetaWhite (![2, 0] : Fin 2 → ℝ) θ < 0 ∧
          zetaAgnostic (![2, 0] : Fin 2 → ℝ) 1 θ < 0 := by
  have hant : Antitone (![2, 0] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hnn : ∀ j, 0 ≤ (![2, 0] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have hpsd : (Matrix.diagonal (![2, 0] : Fin 2 → ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal hnn
  have htr : (Matrix.diagonal (![2, 0] : Fin 2 → ℝ)).trace = 2 := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hci : criticalIndex (![2, 0] : Fin 2 → ℝ) = 0 := by
    have hsum : ∑ j : Fin 2, (![2, 0] : Fin 2 → ℝ) j = (2 : ℝ) := by
      rw [Fin.sum_univ_two]; norm_num
    have hgr := criticalIndex_isGreatest hsum
    have hm := hgr.1
    rw [Set.mem_ofPred_eq] at hm
    generalize criticalIndex (![2, 0] : Fin 2 → ℝ) = c at hm
    fin_cases c
    · rfl
    · norm_num at hm
  refine ⟨hant, hnn, hpsd, htr, hci, by rw [hci]; norm_num, fun θ hθ0 hθ2 ↦ ?_⟩
  have hzw : zetaWhite (![2, 0] : Fin 2 → ℝ) θ < 0 := by
    rw [zetaWhite_def, sum_activeEmb _ θ (fun j ↦ uWhite (![2, 0] : Fin 2 → ℝ) θ j - 1),
      Finset.sum_filter, Fin.sum_univ_two]
    have h0 : (![2, 0] : Fin 2 → ℝ) 0 = 2 := rfl
    have h1 : (![2, 0] : Fin 2 → ℝ) 1 = 0 := rfl
    rw [h0, h1, ite_eq_left_iff.mpr fun h ↦ absurd hθ2 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθ0.le), add_zero,
      uWhite_sub_one (by rw [h0]; norm_num), h0]
    have hc : 0 < 1 / (2 * Real.log 2) := div_pos one_pos (mul_pos two_pos log_two_pos_w)
    have hneg : (2 - θ) * (1 - 2) / (2 : ℝ) ^ 2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg hc hneg
  exact ⟨hzw, (zetaWhite_eq_zetaAgnostic_one hθ0).symm.trans_lt hzw⟩

/-- Non-vacuity witness: for $\lambda^{\mathrm{ok}} = (3/2, 1/2)$, the critical eigenvalue is
$\lambda_{\bar{k}}^{\mathrm{ok}} = 3/2$ and $\theta = 3/8 \in (0, 3/2)$ satisfies
$\zeta_I(3/8) = \zeta(\Sigma^{\mathrm{ok}}, I_2, 3/8) = 0$. -/
theorem benchmark_white_critical_root :
    0 < (3 / 8 : ℝ) ∧
      (3 / 8 : ℝ) <
        (![3 / 2, 1 / 2] : Fin 2 → ℝ) (criticalIndex (![3 / 2, 1 / 2] : Fin 2 → ℝ)) ∧
      zetaWhite (![3 / 2, 1 / 2] : Fin 2 → ℝ) (3 / 8) = 0 ∧
      zetaAgnostic (![3 / 2, 1 / 2] : Fin 2 → ℝ) 1 (3 / 8) = 0 := by
  have hpos : ∀ j : Fin 2, 0 < (![3 / 2, 1 / 2] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have hci : criticalIndex (![3 / 2, 1 / 2] : Fin 2 → ℝ) = 0 := by
    have hsum : ∑ j : Fin 2, (![3 / 2, 1 / 2] : Fin 2 → ℝ) j = (2 : ℝ) := by
      rw [Fin.sum_univ_two]; norm_num
    have hm := (criticalIndex_isGreatest hsum).1
    rw [Set.mem_ofPred_eq] at hm
    generalize criticalIndex (![3 / 2, 1 / 2] : Fin 2 → ℝ) = c at hm
    fin_cases c
    · rfl
    · norm_num at hm
  have hzw : zetaWhite (![3 / 2, 1 / 2] : Fin 2 → ℝ) (3 / 8) = 0 := by
    rw [zetaWhite_eq_max_sum hpos (3 / 8), Fin.sum_univ_two]
    norm_num
  refine ⟨by norm_num, by rw [hci]; norm_num, hzw, ?_⟩
  exact (zetaWhite_eq_zetaAgnostic_one (by norm_num)).symm.trans hzw

end Theorem1AndErratum1

end Papers.arxiv_2110_02579
