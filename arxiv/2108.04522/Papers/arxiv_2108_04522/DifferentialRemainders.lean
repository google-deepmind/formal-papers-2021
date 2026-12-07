module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu,
   "Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities", arXiv:2108.04522 (v1),
   https://arxiv.org/abs/2108.04522. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2108_04522.GradientRemainders

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hardy and Maz'ya Inequalities with Differential Remainder Terms

This module formalizes the superquadratic orthant Hardy and Maz'ya inequalities with differential
remainder terms `|∇δ|^p / δ^p` under distributional divergence hypotheses, together with their
Poincaré, Leray, and radial Hardy remainder corollaries on orthant and upper half-space domains, in
Lean with standard axioms for `arXiv:2108.04522v1`.

## Main declarations

* `Papers.arxiv_2108_04522.orthant_hardy_remainder_of_nonneg_neg_div`:
  orthant Hardy inequality with `|∇δ|^p / δ^p` remainder under
  `-div(x₁⋯xₙ |∇δ|^{p-2} δ^{2-p} ∇δ) ≥ 0`.
* `Papers.arxiv_2108_04522.orthant_hardy_poincare_ball_le`,
  `Papers.arxiv_2108_04522.orthant_hardy_leray_ball_le`,
  `Papers.arxiv_2108_04522.orthant_hardy_radial_remainder_le`:
  Poincaré, Leray, and radial Hardy remainder inequalities on orthant domains.
* `Papers.arxiv_2108_04522.mazya_remainder_of_nonneg_neg_div`:
  Maz'ya inequality with `xₙ^{p-1} |∇δ|^p / δ^p` remainder under
  `-div(xₙ^{p-1} (x_{n-1}² + xₙ²)^{-1/2} |∇δ|^{p-2} δ^{2-p} ∇δ) ≥ 0`.
* `Papers.arxiv_2108_04522.mazya_poincare_ball_le`,
  `Papers.arxiv_2108_04522.mazya_leray_ball_le`,
  `Papers.arxiv_2108_04522.mazya_radial_remainder_le`:
  Poincaré, Leray, and radial Hardy remainder inequalities on upper half-space domains.

## Source correspondence

* `main.tex`:
  * Section 3, Theorem 3.3 / Equation `(3.13)`: `orthant_hardy_remainder_of_nonneg_neg_div`.
  * Section 3.1, Corollary 3.1 / Equation `(3.17)`: `orthant_hardy_poincare_ball_le`.
  * Section 3.1, Corollary 3.2 / Equation `(3.18)`: `orthant_hardy_leray_ball_le`.
  * Section 3.1, Corollary 3.3 / Equation `(3.19)`: `orthant_hardy_radial_remainder_le`.
  * Section 4, Theorem 4.2 / Equation `(4.12)`: `mazya_remainder_of_nonneg_neg_div`.
  * Section 4.1, Corollary 4.3 / Equation `(4.17)`: `mazya_poincare_ball_le`.
  * Section 4.1, Corollary 4.4 / Equation `(4.18)`: `mazya_leray_ball_le`.
  * Section 4.1, Corollary 4.5 / Equation `(4.19)`: `mazya_radial_remainder_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_04522

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-- Orthant Hardy inequality with `|∇δ|ᵖ / δᵖ` remainder under
`-div(x₁⋯xₙ |∇δ|^{p-2} δ^{2-p} ∇δ) ≥ 0` in the sense of distributions on `Ω ≤ firstOrthant n`. -/
theorem orthant_hardy_remainder_of_nonneg_neg_div {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n)
    {δ : EuclideanSpace ℝ (Fin n) → ℝ} (hδ_diff : ContDiffOn ℝ 2 δ Ω)
    (hδ_nonneg : ∀ x ∈ Ω, 0 ≤ δ x)
    (hδ_div : HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (coordProd x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x))
    (φ : 𝓓(Ω, ℝ))
    (h_int : IntegrableOn (fun x ↦ (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p) Ω volume) :
    ((1 / p ^ p) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
      ((1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 := orthant_hardy_gradient_remainder_le hn hp.le hΩ φ
  have hpt_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      coordProd x * (‖∇ δ x‖ ^ p / δ x ^ p) * |orthantTestMul hΩ p φ x| ^ p =
        (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p := by
    intro x hx
    have hxf : x ∈ firstOrthant n := hΩ hx
    have hcp : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant hxf
    rw [orthantTestMul_apply hΩ p φ hxf, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hcp.le _),
      Real.mul_rpow (Real.rpow_nonneg hcp.le _) (abs_nonneg _), ← Real.rpow_mul hcp.le,
      show (-1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
    calc coordProd x * (‖∇ δ x‖ ^ p / δ x ^ p) * ((coordProd x)⁻¹ * |φ x| ^ p)
        = (coordProd x * (coordProd x)⁻¹) * ((‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p) := by ring
      _ = (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p := by rw [mul_inv_cancel₀ hcp.ne', one_mul]
  have hF_int : IntegrableOn
      (fun x ↦ coordProd x * (‖∇ δ x‖ ^ p / δ x ^ p) * |orthantTestMul hΩ p φ x| ^ p)
      Ω volume :=
    h_int.congr_fun (fun x hx ↦ (hpt_eq x hx).symm) Ω.isOpen.measurableSet
  have h2 := weighted_delta_remainder_le (W := coordProd) hp.le
    contDiff_coordProd.continuous.continuousOn
    (fun x hx ↦ (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le)
    hδ_diff hδ_nonneg hδ_div (orthantTestMul hΩ p φ) hF_int
  have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        coordProd x * (‖∇ δ x‖ ^ p / δ x ^ p) * |orthantTestMul hΩ p φ x| ^ p =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p :=
    setIntegral_congr_fun Ω.isOpen.measurableSet hpt_eq
  have hc_nonneg : 0 ≤ (1 / ((2 : ℝ) ^ (p - 1) - 1)) := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := by
      have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    exact div_nonneg zero_le_one (by linarith)
  rw [heq] at h2
  have h2' := mul_le_mul_of_nonneg_left h2 hc_nonneg
  rw [← mul_assoc] at h2'
  linarith

/-- Maz'ya inequality with `xₙ^{p-1} |∇δ|ᵖ / δᵖ` remainder under
`-div(xₙ^{p-1} (x_{n-1}² + xₙ²)^{-1/2} |∇δ|^{p-2} δ^{2-p} ∇δ) ≥ 0` in the sense of
distributions on `Ω ≤ upperHalfSpace n`. -/
theorem mazya_remainder_of_nonneg_neg_div {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n)
    {δ : EuclideanSpace ℝ (Fin n) → ℝ} (hδ_diff : ContDiffOn ℝ 2 δ Ω)
    (hδ_nonneg : ∀ x ∈ Ω, 0 ≤ δ x)
    (hδ_div : HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
        (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x))
    (φ : 𝓓(Ω, ℝ))
    (h_int : IntegrableOn
      (fun x ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p)
      Ω volume) :
    ((1 / p ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
      ((1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  let W : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ)
  have hW_cont : ContinuousOn W Ω := by
    refine ContinuousOn.mul ?_ ?_
    · have h0 : ContinuousOn
          (fun x : EuclideanSpace ℝ (Fin n) ↦ |x ⟨n - 1, by omega⟩| ^ (p - 1)) Ω :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).continuous.abs.rpow_const
          (p := p - 1) fun _ ↦ Or.inr (by linarith)).continuousOn
      exact h0.congr fun x hx ↦ by
        dsimp; rw [abs_of_pos ((mem_upperHalfSpace_iff x).mp (hΩ hx))]
    · intro x hx
      exact ((contDiff_lastTwoSqSum hn).continuous.continuousAt.rpow_const
        (Or.inl (lastTwoSqSum_pos_of_mem_upperHalfSpace hn (hΩ hx)).ne')).continuousWithinAt
  have hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg ((mem_upperHalfSpace_iff x).mp (hΩ hx)).le _)
      (Real.rpow_nonneg (lastTwoSqSum_pos_of_mem_upperHalfSpace hn (hΩ hx)).le _)
  have h1 := mazya_gradient_remainder_le hn hp hΩ φ
  have hpt_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |halfSpaceTestMul hn hΩ p φ x| ^ p =
        x ⟨n - 1, by omega⟩ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p := by
    intro x hx
    have hxu : x ∈ upperHalfSpace n := hΩ hx
    have hρ : 0 < lastTwoSqSum hn x := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hxu
    rw [halfSpaceTestMul_apply hn hΩ p φ hxu, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hρ.le _),
      Real.mul_rpow (Real.rpow_nonneg hρ.le _) (abs_nonneg _), ← Real.rpow_mul hρ.le,
      show (1 / (2 * p)) * p = 1 / 2 by field_simp]
    have hρ_inv : lastTwoSqSum hn x ^ (-1 / 2 : ℝ) * lastTwoSqSum hn x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hρ, show (-1 / 2 + 1 / 2 : ℝ) = 0 by ring, Real.rpow_zero]
    dsimp only [W]
    calc x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
          (‖∇ δ x‖ ^ p / δ x ^ p) * (lastTwoSqSum hn x ^ (1 / 2 : ℝ) * |φ x| ^ p)
        = (lastTwoSqSum hn x ^ (-1 / 2 : ℝ) * lastTwoSqSum hn x ^ (1 / 2 : ℝ)) *
            (x ⟨n - 1, by omega⟩ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p) := by ring
      _ = x ⟨n - 1, by omega⟩ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p := by
          rw [hρ_inv, one_mul]
  have hF_int : IntegrableOn
      (fun x ↦ W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |halfSpaceTestMul hn hΩ p φ x| ^ p)
      Ω volume :=
    h_int.congr_fun (fun x hx ↦ (hpt_eq x hx).symm) Ω.isOpen.measurableSet
  have h2 := weighted_delta_remainder_le (W := W) hp hW_cont hW_nonneg hδ_diff hδ_nonneg hδ_div
    (halfSpaceTestMul hn hΩ p φ) hF_int
  have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |halfSpaceTestMul hn hΩ p φ x| ^ p =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ x| ^ p :=
    setIntegral_congr_fun Ω.isOpen.measurableSet hpt_eq
  have hc_nonneg : 0 ≤ (1 / ((2 : ℝ) ^ (p - 1) - 1)) := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := by
      have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    exact div_nonneg zero_le_one (by linarith)
  rw [heq] at h2
  have h2' := mul_le_mul_of_nonneg_left h2 hc_nonneg
  rw [← mul_assoc] at h2'
  dsimp only [W] at h2'
  linarith

/-! ### Radial Euler-Homogeneous Divergence and Remainder Corollaries -/

private lemma contDiffOn_norm_sq_sub_origin {n : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) {0}ᶜ := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  have h1 : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = fun y ↦ (‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
    ext y; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg y)]
  rw [h1]
  exact ((contDiffAt_id.norm_sq ℝ).rpow_const_of_ne (by simpa using hx0)).contDiffWithinAt

private lemma hasGradientAt_norm_of_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ((‖x‖⁻¹) • x) x := by
  have h1 : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = fun y ↦ (‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
    ext y; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg y)]
  rw [h1]
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 0 x
  have hderiv_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * (‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1)) (‖x‖ ^ 2) :=
    (Real.hasStrictDerivAt_rpow_const_of_ne (by simpa using hx : ‖x‖ ^ 2 ≠ 0)
      (1 / 2 : ℝ)).hasDerivAt
  have hpow : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2) ^ (1 / 2 : ℝ))
      (((1 / 2 : ℝ) * (‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1)) • ((2 : ℝ) • x)) x :=
    HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      hderiv_rpow hsq
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrp : (‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1) = ‖x‖⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hxn.le]
  have hcoef : ((1 / 2 : ℝ) * (‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1)) • ((2 : ℝ) • x) = (‖x‖⁻¹) • x := by
    rw [smul_smul, hrp, show (1 / 2 : ℝ) * ‖x‖⁻¹ * 2 = ‖x‖⁻¹ by ring]
  rwa [hcoef] at hpow

private lemma radial_hasNonnegNegDistributionalDiv {n : ℕ} {p : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ_nz : ∀ x ∈ Ω, x ≠ 0)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW_diff : ContDiffOn ℝ 1 W Ω)
    (hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x) {k : ℝ}
    (hW_euler : ∀ x ∈ Ω, ⟪∇ W x, x⟫_ℝ = k * W x)
    {S_dom : Set ℝ} (hS_open : IsOpen S_dom) (hΩ_S : ∀ x ∈ Ω, ‖x‖ ∈ S_dom)
    {g : ℝ → ℝ} (hg_diff : ContDiffOn ℝ 2 g S_dom)
    (hg_pos : ∀ x ∈ Ω, 0 < g ‖x‖) (hg_neg_deriv : ∀ x ∈ Ω, deriv g ‖x‖ < 0)
    (hmono : ∀ x ∈ Ω, 0 ≤ deriv (fun r : ℝ ↦
      r ^ ((n : ℝ) + k - 1) * (-deriv g r) ^ (p - 1) / g r ^ (p - 2)) ‖x‖) :
    HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ (fun y ↦ g ‖y‖) x‖ ^ (p - 2) / g ‖x‖ ^ (p - 2))) •
        ∇ (fun y ↦ g ‖y‖) x) := by
  let δ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g ‖y‖
  let h : ℝ → ℝ := fun r ↦ (-deriv g r) ^ (p - 1) / g r ^ (p - 2)
  let φ_rad : ℝ → ℝ := fun r ↦ r⁻¹ * h r
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (W x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x
  let V_rad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (-(W x * φ_rad ‖x‖)) • x
  have hnorm_pos (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) : 0 < ‖x‖ :=
    norm_pos_iff.mpr (hΩ_nz x hx)
  have hdg_cd : ContDiffOn ℝ 1 (deriv g) S_dom := by
    have heq : deriv g = fun t ↦ (fderiv ℝ g t) 1 := funext fun t ↦ fderiv_apply_one_eq_deriv
    rw [heq]
    intro r hr
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ g) r :=
      (hg_diff.contDiffAt (hS_open.mem_nhds hr)).fderiv_right (by norm_num)
    exact (hfd.clm_apply contDiffAt_const).contDiffWithinAt
  let U : Set ℝ := (S_dom ∩ g ⁻¹' Set.Ioi 0) ∩ (S_dom ∩ (deriv g) ⁻¹' Set.Iio 0) ∩ Set.Ioi 0
  have hU_open : IsOpen U :=
    ((hg_diff.continuousOn.isOpen_inter_preimage hS_open isOpen_Ioi).inter
      (hdg_cd.continuousOn.isOpen_inter_preimage hS_open isOpen_Iio)).inter isOpen_Ioi
  have hmemU (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) : ‖x‖ ∈ U :=
    ⟨⟨⟨hΩ_S x hx, hg_pos x hx⟩, ⟨hΩ_S x hx, hg_neg_deriv x hx⟩⟩, hnorm_pos x hx⟩
  have hh_cd : ContDiffOn ℝ 1 h U := by
    intro r hr
    rcases hr with ⟨⟨⟨hrS, hgr_pos⟩, ⟨_, hdg_neg⟩⟩, _⟩
    have hdg_at : ContDiffAt ℝ 1 (deriv g) r := hdg_cd.contDiffAt (hS_open.mem_nhds hrS)
    have hg_at : ContDiffAt ℝ 1 g r :=
      (hg_diff.contDiffAt (hS_open.mem_nhds hrS)).of_le (by norm_num)
    have hnum : ContDiffAt ℝ 1 (fun t ↦ (-deriv g t) ^ (p - 1)) r :=
      (hdg_at.neg).rpow_const_of_ne (neg_pos.mpr hdg_neg).ne'
    have hden : ContDiffAt ℝ 1 (fun t ↦ g t ^ (p - 2)) r :=
      hg_at.rpow_const_of_ne hgr_pos.ne'
    exact (hnum.div hden (Real.rpow_pos_of_pos hgr_pos _).ne').contDiffWithinAt
  have hφ_cd : ContDiffOn ℝ 1 φ_rad U := by
    intro r hr
    exact ((contDiffAt_id.inv hr.2.ne').mul
      (hh_cd.contDiffAt (hU_open.mem_nhds hr))).contDiffWithinAt
  have hV_eq : ∀ x ∈ Ω, V x = V_rad x := by
    intro x hx
    have hxn : 0 < ‖x‖ := hnorm_pos x hx
    have hg_at : HasDerivAt g (deriv g ‖x‖) ‖x‖ :=
      ((hg_diff.contDiffAt (hS_open.mem_nhds (hΩ_S x hx))).differentiableAt
        (by norm_num)).hasDerivAt
    have hδ_grad : ∇ δ x = (deriv g ‖x‖ * ‖x‖⁻¹) • x := by
      have h1 : HasGradientAt δ (deriv g ‖x‖ • ((‖x‖⁻¹) • x)) x :=
        hg_at.comp_hasGradientAt (hasGradientAt_norm_of_ne_zero (hΩ_nz x hx))
      rw [h1.gradient, smul_smul]
    have hδ_norm : ‖∇ δ x‖ = -deriv g ‖x‖ := by
      have hneg : deriv g ‖x‖ < 0 := hg_neg_deriv x hx
      rw [hδ_grad, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_neg hneg,
        abs_of_pos (inv_pos.mpr hxn), mul_assoc, inv_mul_cancel₀ hxn.ne', mul_one]
    have h1 : (W x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x =
        (-(W x * φ_rad ‖x‖)) • x := by
      rw [hδ_norm, hδ_grad, smul_smul]
      have hpow : (-deriv g ‖x‖) ^ (p - 2) * (-deriv g ‖x‖) = (-deriv g ‖x‖) ^ (p - 1) := by
        rw [show p - 1 = (p - 2) + 1 by ring,
          Real.rpow_add (neg_pos.mpr (hg_neg_deriv x hx)), Real.rpow_one]
      congr 1
      dsimp [φ_rad, h, δ]
      calc W x * ((-deriv g ‖x‖) ^ (p - 2) / g ‖x‖ ^ (p - 2)) * (deriv g ‖x‖ * ‖x‖⁻¹)
          = -(W x * (‖x‖⁻¹ * (((-deriv g ‖x‖) ^ (p - 2) * (-deriv g ‖x‖)) / g ‖x‖ ^ (p - 2)))) := by
            ring
        _ = -(W x * (‖x‖⁻¹ * ((-deriv g ‖x‖) ^ (p - 1) / g ‖x‖ ^ (p - 2)))) := by rw [hpow]
    exact h1
  have hV_rad_div : HasNonnegNegDistributionalDiv Ω V_rad := by
    refine hasNonnegNegDistributionalDiv_of_trace_fderiv_nonpos ?_ ?_
    · refine ((hW_diff.mul ?_).neg).smul (contDiff_id (n := 1)).contDiffOn
      intro x hx
      have hn_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
        (contDiffOn_norm_sq_sub_origin.contDiffAt
          (isOpen_compl_singleton.mem_nhds (hΩ_nz x hx))).of_le (by simp)
      have hφ_at : ContDiffAt ℝ 1 φ_rad ‖x‖ := hφ_cd.contDiffAt (hU_open.mem_nhds (hmemU x hx))
      exact (hφ_at.comp x hn_cd).contDiffWithinAt
    · intro x hx
      have hxn : 0 < ‖x‖ := hnorm_pos x hx
      have hW_at : DifferentiableAt ℝ W x :=
        (hW_diff.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
      have hφ_at : DifferentiableAt ℝ φ_rad ‖x‖ :=
        (hφ_cd.contDiffAt (hU_open.mem_nhds (hmemU x hx))).differentiableAt one_ne_zero
      have hφ_grad : HasGradientAt (fun y ↦ φ_rad ‖y‖)
          ((deriv φ_rad ‖x‖ * ‖x‖⁻¹) • x) x := by
        have h1 : HasGradientAt (fun y ↦ φ_rad ‖y‖) (deriv φ_rad ‖x‖ • ((‖x‖⁻¹) • x)) x :=
          hφ_at.hasDerivAt.comp_hasGradientAt (hasGradientAt_norm_of_ne_zero (hΩ_nz x hx))
        rwa [smul_smul] at h1
      have hc_fd : HasFDerivAt (fun y ↦ -(W y * φ_rad ‖y‖))
          (toDual ℝ (EuclideanSpace ℝ (Fin n))
            (-(W x • ((deriv φ_rad ‖x‖ * ‖x‖⁻¹) • x) + φ_rad ‖x‖ • ∇ W x))) x := by
        have h1 := ((hW_at.hasGradientAt.hasFDerivAt).mul hφ_grad.hasFDerivAt).neg
        refine h1.congr_fderiv ?_
        simp only [map_neg, map_add, map_smul]
      have hV_fd : HasFDerivAt V_rad
          (-(W x * φ_rad ‖x‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
            (toDual ℝ (EuclideanSpace ℝ (Fin n))
              (-(W x • ((deriv φ_rad ‖x‖ * ‖x‖⁻¹) • x) + φ_rad ‖x‖ • ∇ W x))).smulRight x) x :=
        hc_fd.smul (hasFDerivAt_id x)
      have htr_id : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (((-(W x * φ_rad ‖x‖)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          -(n : ℝ) * W x * φ_rad ‖x‖ := by
        change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          ((-(W x * φ_rad ‖x‖)) • LinearMap.id) = _
        rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]
        ring
      have htr_smul : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (((toDual ℝ (EuclideanSpace ℝ (Fin n))
              (-(W x • ((deriv φ_rad ‖x‖ * ‖x‖⁻¹) • x) + φ_rad ‖x‖ • ∇ W x))).smulRight x :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          ⟪-(W x • ((deriv φ_rad ‖x‖ * ‖x‖⁻¹) • x) + φ_rad ‖x‖ • ∇ W x), x⟫_ℝ := by
        change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          ((toDual ℝ (EuclideanSpace ℝ (Fin n)) _).toLinearMap.smulRight x) = _
        rw [LinearMap.trace_smulRight]
        change (toDual ℝ (EuclideanSpace ℝ (Fin n)) _) x = _
        rw [toDual_apply_apply]
      rw [hV_fd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add, htr_id, htr_smul]
      have hinner_x : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
      have hprod_eval :
          -(n : ℝ) * W x * φ_rad ‖x‖ +
            ⟪-(W x • ((deriv φ_rad ‖x‖ * ‖x‖⁻¹) • x) + φ_rad ‖x‖ • ∇ W x), x⟫_ℝ =
          -(W x * ((n + k) * φ_rad ‖x‖ + ‖x‖ * deriv φ_rad ‖x‖)) := by
        rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hinner_x, hW_euler x hx]
        have hinv_sq : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by
          rw [sq, ← mul_assoc, inv_mul_cancel₀ hxn.ne', one_mul]
        calc -(n : ℝ) * W x * φ_rad ‖x‖ +
              -(W x * (deriv φ_rad ‖x‖ * ‖x‖⁻¹ * ‖x‖ ^ 2) + φ_rad ‖x‖ * (k * W x))
            = -(W x * (deriv φ_rad ‖x‖ * (‖x‖⁻¹ * ‖x‖ ^ 2) + k * φ_rad ‖x‖) +
                (n : ℝ) * W x * φ_rad ‖x‖) := by ring
          _ = -(W x * ((n + k) * φ_rad ‖x‖ + ‖x‖ * deriv φ_rad ‖x‖)) := by
              rw [hinv_sq]; ring
      rw [hprod_eval]
      have h_at : DifferentiableAt ℝ h ‖x‖ :=
        (hh_cd.contDiffAt (hU_open.mem_nhds (hmemU x hx))).differentiableAt one_ne_zero
      have hderiv_phi : deriv φ_rad ‖x‖ = -‖x‖ ^ (-2 : ℝ) * h ‖x‖ + ‖x‖⁻¹ * deriv h ‖x‖ := by
        have hd_inv : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-‖x‖ ^ (-2 : ℝ)) ‖x‖ := by
          have := hasDerivAt_inv hxn.ne'
          convert this using 1
          rw [Real.rpow_neg hxn.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, neg_inv]
        have hd_phi : HasDerivAt φ_rad (-‖x‖ ^ (-2 : ℝ) * h ‖x‖ + ‖x‖⁻¹ * deriv h ‖x‖) ‖x‖ :=
          hd_inv.mul h_at.hasDerivAt
        exact hd_phi.deriv
      have hM_deriv :
          deriv (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) * (-deriv g r) ^ (p - 1) / g r ^ (p - 2)) ‖x‖ =
            ‖x‖ ^ ((n : ℝ) + k - 1) *
              (((n : ℝ) + k) * φ_rad ‖x‖ + ‖x‖ * deriv φ_rad ‖x‖) := by
        have hMeq : (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) * (-deriv g r) ^ (p - 1) / g r ^ (p - 2)) =
            fun r ↦ r ^ ((n : ℝ) + k - 1) * h r := by
          ext r; dsimp [h]; ring
        rw [hMeq]
        have hd_pow : HasDerivAt (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1))
            (((n : ℝ) + k - 1) * ‖x‖ ^ ((n : ℝ) + k - 2)) ‖x‖ := by
          have hd := (Real.hasStrictDerivAt_rpow_const_of_ne hxn.ne' ((n : ℝ) + k - 1)).hasDerivAt
          rwa [show ((n : ℝ) + k - 1) - 1 = (n : ℝ) + k - 2 by ring] at hd
        have hd_prod : HasDerivAt (fun r ↦ r ^ ((n : ℝ) + k - 1) * h r)
            (((n : ℝ) + k - 1) * ‖x‖ ^ ((n : ℝ) + k - 2) * h ‖x‖ +
              ‖x‖ ^ ((n : ℝ) + k - 1) * deriv h ‖x‖) ‖x‖ :=
          hd_pow.mul h_at.hasDerivAt
        rw [hd_prod.deriv, hderiv_phi]
        dsimp [φ_rad]
        have hsplit : ‖x‖ ^ ((n : ℝ) + k - 2) = ‖x‖ ^ ((n : ℝ) + k - 1) * ‖x‖⁻¹ := by
          conv_rhs => rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hxn]
          congr 1; ring
        have hinv2 : ‖x‖ * (‖x‖ ^ (-2 : ℝ)) = ‖x‖⁻¹ := by
          rw [Real.rpow_neg hxn.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul]
        have hc1 : ‖x‖ * (‖x‖⁻¹ * deriv h ‖x‖) = deriv h ‖x‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul]
        have hc2 : ‖x‖ * (-‖x‖ ^ (-2 : ℝ) * h ‖x‖) = -(‖x‖⁻¹ * h ‖x‖) := by
          rw [show ‖x‖ * (-‖x‖ ^ (-2 : ℝ) * h ‖x‖) = -(‖x‖ * ‖x‖ ^ (-2 : ℝ)) * h ‖x‖ by ring,
            hinv2]
          ring
        have hrhs : ((n : ℝ) + k) * (‖x‖⁻¹ * h ‖x‖) +
              ‖x‖ * (-‖x‖ ^ (-2 : ℝ) * h ‖x‖ + ‖x‖⁻¹ * deriv h ‖x‖) =
            ((n : ℝ) + k - 1) * (‖x‖⁻¹ * h ‖x‖) + deriv h ‖x‖ := by
          rw [mul_add, hc1, hc2]; ring
        rw [hrhs, hsplit]
        ring
      have hfactor_nn : 0 ≤ ((n : ℝ) + k) * φ_rad ‖x‖ + ‖x‖ * deriv φ_rad ‖x‖ := by
        have h1 : 0 ≤ ‖x‖ ^ ((n : ℝ) + k - 1) *
            (((n : ℝ) + k) * φ_rad ‖x‖ + ‖x‖ * deriv φ_rad ‖x‖) := by
          rw [← hM_deriv]
          exact hmono x hx
        exact nonneg_of_mul_nonneg_right h1 (Real.rpow_pos_of_pos hxn _)
      exact neg_nonpos.mpr (mul_nonneg (hW_nonneg x hx) hfactor_nn)
  intro η hη
  have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪V x, ∇ (η : _ → ℝ) x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪V_rad x, ∇ (η : _ → ℝ) x⟫_ℝ :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [hV_eq x hx]
  rw [heq]
  exact hV_rad_div η hη

private lemma norm_grad_radial_div_rpow {n : ℕ} {p : ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hx : x ≠ 0) {S_dom : Set ℝ} (hS_open : IsOpen S_dom) (hxS : ‖x‖ ∈ S_dom)
    {g : ℝ → ℝ} (hg_diff : ContDiffOn ℝ 2 g S_dom) (hg_pos : 0 < g ‖x‖)
    (hg_neg : deriv g ‖x‖ < 0) :
    ‖∇ (fun y ↦ g ‖y‖) x‖ ^ p / g ‖x‖ ^ p = ((-deriv g ‖x‖) / g ‖x‖) ^ p := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg_at : HasDerivAt g (deriv g ‖x‖) ‖x‖ :=
    ((hg_diff.contDiffAt (hS_open.mem_nhds hxS)).differentiableAt (by norm_num)).hasDerivAt
  have hgrad : ∇ (fun y ↦ g ‖y‖) x = (deriv g ‖x‖ * ‖x‖⁻¹) • x := by
    have h1 : HasGradientAt (fun y ↦ g ‖y‖) (deriv g ‖x‖ • ((‖x‖⁻¹) • x)) x :=
      hg_at.comp_hasGradientAt (hasGradientAt_norm_of_ne_zero hx)
    rw [h1.gradient, smul_smul]
  have hnorm : ‖∇ (fun y ↦ g ‖y‖) x‖ = -deriv g ‖x‖ := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_neg hg_neg,
      abs_of_pos (inv_pos.mpr hxn), mul_assoc, inv_mul_cancel₀ hxn.ne', mul_one]
  rw [hnorm, Real.div_rpow (neg_pos.mpr hg_neg).le hg_pos.le]

private lemma euler_coordProd {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ coordProd x, x⟫_ℝ = (n : ℝ) * coordProd x := by
  rw [inner_gradient_left, (hasFDerivAt_coordProd x).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
  calc ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) * x i
      = ∑ i : Fin n, coordProd x := Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_comm, coordProd_apply]
          exact Finset.mul_prod_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ i)
    _ = (n : ℝ) * coordProd x := by simp [nsmul_eq_mul]

private lemma euler_mazyaWeight {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    ⟪∇ (fun y ↦ y ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn y ^ (-1 / 2 : ℝ)) x, x⟫_ℝ =
      (p - 2) * (x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ)) := by
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  set z := x i₂
  set ρ := lastTwoSqSum hn x
  have hz : 0 < z := (mem_upperHalfSpace_iff x).mp hx
  have hρ : 0 < ρ := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx
  have hpy : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₁)
      (EuclideanSpace.proj (𝕜 := ℝ) i₁) x := (EuclideanSpace.proj (𝕜 := ℝ) i₁).hasFDerivAt
  have hpz : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₂)
      (EuclideanSpace.proj (𝕜 := ℝ) i₂) x := (EuclideanSpace.proj (𝕜 := ℝ) i₂).hasFDerivAt
  have hdzp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₂ ^ (p - 1))
      (((p - 1) * z ^ (p - 2)) • EuclideanSpace.proj (𝕜 := ℝ) i₂) x := by
    have hd := (Real.hasStrictDerivAt_rpow_const_of_ne hz.ne' (p - 1)).hasDerivAt
    rw [show (p - 1 : ℝ) - 1 = p - 2 by ring] at hd
    exact hd.comp_hasFDerivAt x hpz
  have hdρ : HasFDerivAt (lastTwoSqSum hn)
      ((2 * x i₁) • EuclideanSpace.proj (𝕜 := ℝ) i₁ +
        (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂) x := by
    have heq : lastTwoSqSum hn = fun w ↦ w i₁ ^ 2 + w i₂ ^ 2 := funext (lastTwoSqSum_apply hn)
    rw [heq]
    exact ((hpy.pow 2).add (hpz.pow 2)).congr_fderiv (by ext v; simp [z])
  have hdρp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ lastTwoSqSum hn w ^ (-1 / 2 : ℝ))
      (((-1 / 2 : ℝ) * ρ ^ (-3 / 2 : ℝ)) •
        ((2 * x i₁) • EuclideanSpace.proj (𝕜 := ℝ) i₁ +
          (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂)) x := by
    refine (hdρ.rpow_const (p := -1 / 2) (Or.inl hρ.ne')).congr_fderiv ?_
    ext v
    change (-1 / 2 : ℝ) * ρ ^ (-1 / 2 - 1 : ℝ) * (2 * x i₁ * v i₁ + 2 * z * v i₂) = _
    rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num]
    simp [smul_eq_mul]
    ring
  have hfd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y i₂ ^ (p - 1) * lastTwoSqSum hn y ^ (-1 / 2 : ℝ))
      (x i₂ ^ (p - 1) • (((-1 / 2 : ℝ) * ρ ^ (-3 / 2 : ℝ)) •
          ((2 * x i₁) • EuclideanSpace.proj (𝕜 := ℝ) i₁ +
            (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂)) +
        lastTwoSqSum hn x ^ (-1 / 2 : ℝ) •
          (((p - 1) * z ^ (p - 2)) • EuclideanSpace.proj (𝕜 := ℝ) i₂)) x :=
    hdzp.mul hdρp
  rw [inner_gradient_left, hfd.fderiv]
  simp only [add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
  have hz_pow : z ^ (p - 2) * z = z ^ (p - 1) := by
    rw [← Real.rpow_add_one hz.ne']; congr 1; ring
  have hρ_pow : ρ ^ (-3 / 2 : ℝ) * ρ = ρ ^ (-1 / 2 : ℝ) := by
    conv_rhs => rw [show (-1 / 2 : ℝ) = (-3 / 2) + 1 by norm_num]
    rw [Real.rpow_add hρ, Real.rpow_one]
  have hρ_eq : x i₁ * x i₁ + z * z = ρ := by
    rw [show ρ = lastTwoSqSum hn x from rfl, lastTwoSqSum_apply hn x]
    dsimp [z, i₁, i₂]; ring
  calc z ^ (p - 1) * (-1 / 2 * ρ ^ (-3 / 2 : ℝ) * (2 * x i₁ * x i₁ + 2 * z * z)) +
        ρ ^ (-1 / 2 : ℝ) * ((p - 1) * z ^ (p - 2) * z)
      = z ^ (p - 1) * (-(ρ ^ (-3 / 2 : ℝ) * (x i₁ * x i₁ + z * z))) +
          (p - 1) * (z ^ (p - 2) * z) * ρ ^ (-1 / 2 : ℝ) := by ring
    _ = z ^ (p - 1) * (-(ρ ^ (-3 / 2 : ℝ) * ρ)) +
          (p - 1) * z ^ (p - 1) * ρ ^ (-1 / 2 : ℝ) := by rw [hρ_eq, hz_pow]
    _ = (p - 2) * (z ^ (p - 1) * ρ ^ (-1 / 2 : ℝ)) := by rw [hρ_pow]; ring

private lemma radial_exp_div {n : ℕ} {p c k : ℝ} (hc : 0 < c)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ_nz : ∀ x ∈ Ω, x ≠ 0)
    (hΩ_rad : ∀ x ∈ Ω, c * ‖x‖ ≤ (n : ℝ) + k - 1)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW_diff : ContDiffOn ℝ 1 W Ω)
    (hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x) (hW_euler : ∀ x ∈ Ω, ⟪∇ W x, x⟫_ℝ = k * W x) :
    HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ (p - 2) /
        Real.exp (-c * ‖x‖) ^ (p - 2))) • ∇ (fun y ↦ Real.exp (-c * ‖y‖)) x) ∧
    ∀ x ∈ Ω, ‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ p / Real.exp (-c * ‖x‖) ^ p = c ^ p := by
  have hg_cd : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.exp (-c * r)) (Set.Ioi 0) :=
    ((contDiff_const.mul contDiff_id).exp).contDiffOn
  have hg_hd (r : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * r)) r := by
    have h1 := ((hasDerivAt_id r).const_mul (-c)).exp
    simpa [mul_comm] using h1
  have hg_deriv (r : ℝ) : deriv (fun t : ℝ ↦ Real.exp (-c * t)) r = -c * Real.exp (-c * r) :=
    (hg_hd r).deriv
  have hg_neg (x : EuclideanSpace ℝ (Fin n)) (_ : x ∈ Ω) :
      deriv (fun t : ℝ ↦ Real.exp (-c * t)) ‖x‖ < 0 :=
    lt_of_eq_of_lt (hg_deriv ‖x‖) (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (Real.exp_pos _))
  have hmono : ∀ x ∈ Ω, 0 ≤ deriv (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) *
      (-deriv (fun t : ℝ ↦ Real.exp (-c * t)) r) ^ (p - 1) / Real.exp (-c * r) ^ (p - 2)) ‖x‖ := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (hΩ_nz x hx)
    have hM_eq : (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) *
          (-deriv (fun t : ℝ ↦ Real.exp (-c * t)) r) ^ (p - 1) / Real.exp (-c * r) ^ (p - 2)) =
        fun r ↦ c ^ (p - 1) * (r ^ ((n : ℝ) + k - 1) * Real.exp (-c * r)) := by
      ext r
      refine (congrArg
        (fun d ↦ r ^ ((n : ℝ) + k - 1) * (-d) ^ (p - 1) / Real.exp (-c * r) ^ (p - 2))
        (hg_deriv r)).trans ?_
      rw [neg_mul, neg_neg, Real.mul_rpow hc.le (Real.exp_pos _).le]
      have hpow :
          Real.exp (-c * r) ^ (p - 1) / Real.exp (-c * r) ^ (p - 2) = Real.exp (-c * r) := by
        rw [← Real.rpow_sub (Real.exp_pos _), show p - 1 - (p - 2) = 1 by ring, Real.rpow_one]
      calc r ^ ((n : ℝ) + k - 1) * (c ^ (p - 1) * Real.exp (-c * r) ^ (p - 1)) /
              Real.exp (-c * r) ^ (p - 2)
          = c ^ (p - 1) * r ^ ((n : ℝ) + k - 1) *
              (Real.exp (-c * r) ^ (p - 1) / Real.exp (-c * r) ^ (p - 2)) := by ring
        _ = c ^ (p - 1) * (r ^ ((n : ℝ) + k - 1) * Real.exp (-c * r)) := by rw [hpow]; ring
    have hd_pow : HasDerivAt (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1))
        (((n : ℝ) + k - 1) * ‖x‖ ^ ((n : ℝ) + k - 2)) ‖x‖ := by
      have hd := (Real.hasStrictDerivAt_rpow_const_of_ne hxn.ne' ((n : ℝ) + k - 1)).hasDerivAt
      rwa [show ((n : ℝ) + k - 1) - 1 = (n : ℝ) + k - 2 by ring] at hd
    have hd_M : HasDerivAt (fun r ↦ c ^ (p - 1) * (r ^ ((n : ℝ) + k - 1) * Real.exp (-c * r)))
        (c ^ (p - 1) * ((((n : ℝ) + k - 1) * ‖x‖ ^ ((n : ℝ) + k - 2)) * Real.exp (-c * ‖x‖) +
          ‖x‖ ^ ((n : ℝ) + k - 1) * (-c * Real.exp (-c * ‖x‖)))) ‖x‖ :=
      (hd_pow.mul (hg_hd ‖x‖)).const_mul _
    have hderiv_eq : deriv (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) *
          (-deriv (fun t : ℝ ↦ Real.exp (-c * t)) r) ^ (p - 1) / Real.exp (-c * r) ^ (p - 2)) ‖x‖ =
        c ^ (p - 1) * ((((n : ℝ) + k - 1) * ‖x‖ ^ ((n : ℝ) + k - 2)) * Real.exp (-c * ‖x‖) +
          ‖x‖ ^ ((n : ℝ) + k - 1) * (-c * Real.exp (-c * ‖x‖))) :=
      (congrArg (fun F ↦ deriv F ‖x‖) hM_eq).trans hd_M.deriv
    refine le_of_le_of_eq ?_ hderiv_eq.symm
    have hsplit : ‖x‖ ^ ((n : ℝ) + k - 1) = ‖x‖ ^ ((n : ℝ) + k - 2) * ‖x‖ := by
      conv_lhs => rw [show (n : ℝ) + k - 1 = ((n : ℝ) + k - 2) + 1 by ring]
      rw [Real.rpow_add hxn, Real.rpow_one]
    rw [hsplit]
    have hfac : c ^ (p - 1) * (((n : ℝ) + k - 1) * ‖x‖ ^ ((n : ℝ) + k - 2) * Real.exp (-c * ‖x‖) +
          ‖x‖ ^ ((n : ℝ) + k - 2) * ‖x‖ * (-c * Real.exp (-c * ‖x‖))) =
        c ^ (p - 1) * ‖x‖ ^ ((n : ℝ) + k - 2) * Real.exp (-c * ‖x‖) *
          ((n : ℝ) + k - 1 - c * ‖x‖) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _)
      (Real.rpow_nonneg hxn.le _)) (Real.exp_pos _).le) (sub_nonneg.mpr (hΩ_rad x hx))
  have hdiv : HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ (p - 2) /
        Real.exp (-c * ‖x‖) ^ (p - 2))) • ∇ (fun y ↦ Real.exp (-c * ‖y‖)) x) :=
    radial_hasNonnegNegDistributionalDiv (n := n) (p := p) (Ω := Ω) hΩ_nz
      (W := W) hW_diff hW_nonneg (k := k) hW_euler (S_dom := Set.Ioi 0) isOpen_Ioi
      (fun x hx ↦ norm_pos_iff.mpr (hΩ_nz x hx)) (g := fun r ↦ Real.exp (-c * r)) hg_cd
      (fun _ _ ↦ Real.exp_pos _) hg_neg hmono
  refine ⟨hdiv, fun x hx ↦ ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (hΩ_nz x hx)
  refine (norm_grad_radial_div_rpow (p := p) x (hΩ_nz x hx) (S_dom := Set.Ioi 0) isOpen_Ioi hxn
    (g := fun r ↦ Real.exp (-c * r)) hg_cd (Real.exp_pos _) (hg_neg x hx)).trans ?_
  refine (congrArg (fun d ↦ ((-d) / Real.exp (-c * ‖x‖)) ^ p) (hg_deriv ‖x‖)).trans ?_
  rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

private lemma radial_logInv_div {n : ℕ} {p c k : ℝ} (hc : 0 < c)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ_nz : ∀ x ∈ Ω, x ≠ 0)
    (hΩ_lt1 : ∀ x ∈ Ω, ‖x‖ < 1)
    (hΩ_rad : ∀ x ∈ Ω,
      ((c - 1) * (p - 1) - c * (p - 2)) ≤ ((n : ℝ) + k - p) * Real.log (1 / ‖x‖))
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW_diff : ContDiffOn ℝ 1 W Ω)
    (hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x) (hW_euler : ∀ x ∈ Ω, ⟪∇ W x, x⟫_ℝ = k * W x) :
    HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ (p - 2) /
        (Real.log (1 / ‖x‖) ^ c) ^ (p - 2))) • ∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x) ∧
    ∀ x ∈ Ω, ‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ p / (Real.log (1 / ‖x‖) ^ c) ^ p =
      c ^ p / (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p) := by
  have hlog_eq (r : ℝ) : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have hlog_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.log (1 / r) :=
    Real.log_pos ((one_lt_div hr.1).mpr hr.2)
  have hg_cd : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.log (1 / r) ^ c) (Set.Ioo 0 1) := by
    intro r hr
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 / t)) r := by
      have heq : (fun t : ℝ ↦ Real.log (1 / t)) = fun t ↦ -Real.log t := funext hlog_eq
      rw [heq]
      exact (Real.contDiffAt_log.2 hr.1.ne').neg
    exact (h1.rpow_const_of_ne (hlog_pos hr).ne').contDiffWithinAt
  have hg_hd {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ Real.log (1 / t) ^ c) (-c * r⁻¹ * Real.log (1 / r) ^ (c - 1)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 / t)) (-r⁻¹) r := by
      have heq : (fun t : ℝ ↦ Real.log (1 / t)) = fun t ↦ -Real.log t := funext hlog_eq
      rw [heq]
      exact (Real.hasDerivAt_log hr.1.ne').neg
    have h2 := (Real.hasStrictDerivAt_rpow_const_of_ne (hlog_pos hr).ne' c).hasDerivAt.comp r h1
    refine h2.congr_deriv ?_; ring
  have hg_deriv {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      deriv (fun t : ℝ ↦ Real.log (1 / t) ^ c) r = -c * r⁻¹ * Real.log (1 / r) ^ (c - 1) :=
    (hg_hd hr).deriv
  have hmemIoo (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨norm_pos_iff.mpr (hΩ_nz x hx), hΩ_lt1 x hx⟩
  have hg_neg (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
      deriv (fun t : ℝ ↦ Real.log (1 / t) ^ c) ‖x‖ < 0 := by
    have hxI := hmemIoo x hx
    exact lt_of_eq_of_lt (hg_deriv hxI)
      (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (inv_pos.mpr hxI.1))
        (Real.rpow_pos_of_pos (hlog_pos hxI) _))
  have hmono : ∀ x ∈ Ω, 0 ≤ deriv (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) *
      (-deriv (fun t : ℝ ↦ Real.log (1 / t) ^ c) r) ^ (p - 1) /
        (Real.log (1 / r) ^ c) ^ (p - 2)) ‖x‖ := by
    intro x hx
    have hxI := hmemIoo x hx
    set L := Real.log (1 / ‖x‖)
    have hL : 0 < L := hlog_pos hxI
    let q : ℝ := (n : ℝ) + k - p
    let β : ℝ := (c - 1) * (p - 1) - c * (p - 2)
    have hM_ev : (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) *
          (-deriv (fun t : ℝ ↦ Real.log (1 / t) ^ c) r) ^ (p - 1) /
            (Real.log (1 / r) ^ c) ^ (p - 2)) =ᶠ[𝓝 ‖x‖]
        fun r ↦ c ^ (p - 1) * (r ^ q * Real.log (1 / r) ^ β) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxI] with r hr
      have hLr : 0 < Real.log (1 / r) := hlog_pos hr
      refine (congrArg
        (fun d ↦ r ^ ((n : ℝ) + k - 1) * (-d) ^ (p - 1) / (Real.log (1 / r) ^ c) ^ (p - 2))
        (hg_deriv hr)).trans ?_
      rw [show -(-c * r⁻¹ * Real.log (1 / r) ^ (c - 1)) =
          c * r⁻¹ * Real.log (1 / r) ^ (c - 1) by ring,
        Real.mul_rpow (mul_nonneg hc.le (inv_nonneg.mpr hr.1.le)) (Real.rpow_nonneg hLr.le _),
        Real.mul_rpow hc.le (inv_nonneg.mpr hr.1.le),
        ← Real.rpow_neg_one r, ← Real.rpow_mul hr.1.le, ← Real.rpow_mul hLr.le,
        show (Real.log (1 / r) ^ c) ^ (p - 2) = Real.log (1 / r) ^ (c * (p - 2)) by
          rw [← Real.rpow_mul hLr.le]]
      have hr_pow : r ^ ((n : ℝ) + k - 1) * r ^ (-1 * (p - 1)) = r ^ q := by
        rw [← Real.rpow_add hr.1]; congr 1; dsimp [q]; ring
      have hL_pow : Real.log (1 / r) ^ ((c - 1) * (p - 1)) / Real.log (1 / r) ^ (c * (p - 2)) =
          Real.log (1 / r) ^ β :=
        (Real.rpow_sub hLr _ _).symm
      calc r ^ ((n : ℝ) + k - 1) *
              (c ^ (p - 1) * r ^ (-1 * (p - 1)) * Real.log (1 / r) ^ ((c - 1) * (p - 1))) /
            Real.log (1 / r) ^ (c * (p - 2))
          = c ^ (p - 1) * ((r ^ ((n : ℝ) + k - 1) * r ^ (-1 * (p - 1))) *
              (Real.log (1 / r) ^ ((c - 1) * (p - 1)) / Real.log (1 / r) ^ (c * (p - 2)))) := by
            ring
        _ = c ^ (p - 1) * (r ^ q * Real.log (1 / r) ^ β) := by rw [hr_pow, hL_pow]
    have hd_r : HasDerivAt (fun r : ℝ ↦ r ^ q) (q * ‖x‖ ^ (q - 1)) ‖x‖ :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hxI.1.ne' q).hasDerivAt
    have hd_log : HasDerivAt (fun r : ℝ ↦ Real.log (1 / r) ^ β)
        (β * L ^ (β - 1) * (-‖x‖⁻¹)) ‖x‖ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 / t)) (-‖x‖⁻¹) ‖x‖ := by
        have heq : (fun t : ℝ ↦ Real.log (1 / t)) = fun t ↦ -Real.log t := funext hlog_eq
        rw [heq]; exact (Real.hasDerivAt_log hxI.1.ne').neg
      exact (Real.hasStrictDerivAt_rpow_const_of_ne hL.ne' β).hasDerivAt.comp ‖x‖ h1
    have hd_M : HasDerivAt (fun r ↦ c ^ (p - 1) * (r ^ q * Real.log (1 / r) ^ β))
        (c ^ (p - 1) * (q * ‖x‖ ^ (q - 1) * L ^ β +
          ‖x‖ ^ q * (β * L ^ (β - 1) * (-‖x‖⁻¹)))) ‖x‖ :=
      (hd_r.mul hd_log).const_mul _
    refine le_of_le_of_eq ?_ (hM_ev.deriv_eq.trans hd_M.deriv).symm
    have hL_split : L ^ β = L ^ (β - 1) * L := by
      conv_lhs => rw [show β = (β - 1) + 1 by ring]
      rw [Real.rpow_add hL, Real.rpow_one]
    have hr_split : ‖x‖ ^ q * ‖x‖⁻¹ = ‖x‖ ^ (q - 1) := by
      rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hxI.1]; congr 1
    have hfac : c ^ (p - 1) * (q * ‖x‖ ^ (q - 1) * L ^ β +
          ‖x‖ ^ q * (β * L ^ (β - 1) * (-‖x‖⁻¹))) =
        c ^ (p - 1) * ‖x‖ ^ (q - 1) * L ^ (β - 1) * (q * L - β) := by
      calc c ^ (p - 1) * (q * ‖x‖ ^ (q - 1) * L ^ β +
              ‖x‖ ^ q * (β * L ^ (β - 1) * (-‖x‖⁻¹)))
          = c ^ (p - 1) * (q * ‖x‖ ^ (q - 1) * (L ^ (β - 1) * L) -
              β * (‖x‖ ^ q * ‖x‖⁻¹) * L ^ (β - 1)) := by rw [hL_split]; ring
        _ = c ^ (p - 1) * ‖x‖ ^ (q - 1) * L ^ (β - 1) * (q * L - β) := by
            rw [hr_split]; ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _)
      (Real.rpow_nonneg hxI.1.le _)) (Real.rpow_nonneg hL.le _)) (sub_nonneg.mpr (hΩ_rad x hx))
  have hdiv : HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ (p - 2) /
        (Real.log (1 / ‖x‖) ^ c) ^ (p - 2))) • ∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x) :=
    radial_hasNonnegNegDistributionalDiv (n := n) (p := p) (Ω := Ω) hΩ_nz
      (W := W) hW_diff hW_nonneg (k := k) hW_euler (S_dom := Set.Ioo 0 1) isOpen_Ioo hmemIoo
      (g := fun r ↦ Real.log (1 / r) ^ c) hg_cd
      (fun x hx ↦ Real.rpow_pos_of_pos (hlog_pos (hmemIoo x hx)) _) hg_neg hmono
  refine ⟨hdiv, fun x hx ↦ ?_⟩
  have hxI := hmemIoo x hx
  have hL : 0 < Real.log (1 / ‖x‖) := hlog_pos hxI
  refine (norm_grad_radial_div_rpow (p := p) x (hΩ_nz x hx) (S_dom := Set.Ioo 0 1) isOpen_Ioo hxI
    (g := fun r ↦ Real.log (1 / r) ^ c) hg_cd
    (Real.rpow_pos_of_pos hL _) (hg_neg x hx)).trans ?_
  refine (congrArg (fun d ↦ ((-d) / Real.log (1 / ‖x‖) ^ c) ^ p) (hg_deriv hxI)).trans ?_
  have hratio : -(-c * ‖x‖⁻¹ * Real.log (1 / ‖x‖) ^ (c - 1)) / Real.log (1 / ‖x‖) ^ c =
      c / (‖x‖ * Real.log (1 / ‖x‖)) := by
    have hsplit : Real.log (1 / ‖x‖) ^ c = Real.log (1 / ‖x‖) ^ (c - 1) * Real.log (1 / ‖x‖) := by
      conv_lhs => rw [show c = (c - 1) + 1 by ring]
      rw [Real.rpow_add hL, Real.rpow_one]
    rw [hsplit]
    field_simp [hxI.1.ne', (Real.rpow_pos_of_pos hL (c - 1)).ne']
  rw [hratio, Real.div_rpow hc.le (mul_nonneg hxI.1.le hL.le),
    Real.mul_rpow hxI.1.le hL.le]

private lemma radial_rpowNeg_div {n : ℕ} {p α k : ℝ} (hα : 0 < α)
    (hk : α ≤ (n : ℝ) + k - p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ_nz : ∀ x ∈ Ω, x ≠ 0)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW_diff : ContDiffOn ℝ 1 W Ω)
    (hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x) (hW_euler : ∀ x ∈ Ω, ⟪∇ W x, x⟫_ℝ = k * W x) :
    HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ (p - 2) /
        (‖x‖ ^ (-α)) ^ (p - 2))) • ∇ (fun y ↦ ‖y‖ ^ (-α)) x) ∧
    ∀ x ∈ Ω, ‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ p / (‖x‖ ^ (-α)) ^ p = α ^ p / ‖x‖ ^ p := by
  have hg_cd : ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ (-α)) (Set.Ioi 0) := fun r hr ↦
    (contDiffAt_id.rpow_const_of_ne (Set.mem_Ioi.mp hr).ne').contDiffWithinAt
  have hg_hd {r : ℝ} (hr : 0 < r) : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * r ^ (-α - 1)) r :=
    (Real.hasStrictDerivAt_rpow_const_of_ne hr.ne' (-α)).hasDerivAt
  have hg_deriv {r : ℝ} (hr : 0 < r) : deriv (fun t : ℝ ↦ t ^ (-α)) r = -α * r ^ (-α - 1) :=
    (hg_hd hr).deriv
  have hg_neg (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
      deriv (fun t : ℝ ↦ t ^ (-α)) ‖x‖ < 0 := by
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (hΩ_nz x hx)
    exact lt_of_eq_of_lt (hg_deriv hxn)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hα) (Real.rpow_pos_of_pos hxn _))
  have hmono : ∀ x ∈ Ω, 0 ≤ deriv (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) *
      (-deriv (fun t : ℝ ↦ t ^ (-α)) r) ^ (p - 1) / (r ^ (-α)) ^ (p - 2)) ‖x‖ := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (hΩ_nz x hx)
    let q : ℝ := (n : ℝ) + k - p - α
    have hM_ev : (fun r : ℝ ↦ r ^ ((n : ℝ) + k - 1) *
          (-deriv (fun t : ℝ ↦ t ^ (-α)) r) ^ (p - 1) / (r ^ (-α)) ^ (p - 2)) =ᶠ[𝓝 ‖x‖]
        fun r ↦ α ^ (p - 1) * r ^ q := by
      filter_upwards [isOpen_Ioi.mem_nhds hxn] with r hr
      refine (congrArg
        (fun d ↦ r ^ ((n : ℝ) + k - 1) * (-d) ^ (p - 1) / (r ^ (-α)) ^ (p - 2))
        (hg_deriv hr)).trans ?_
      rw [neg_mul, neg_neg,
        Real.mul_rpow hα.le (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, show (r ^ (-α)) ^ (p - 2) = r ^ (-α * (p - 2)) by
          rw [← Real.rpow_mul hr.le]]
      have hr_comb : r ^ ((n : ℝ) + k - 1) *
            (r ^ ((-α - 1) * (p - 1)) / r ^ (-α * (p - 2))) = r ^ q := by
        rw [← Real.rpow_sub hr, ← Real.rpow_add hr]
        congr 1; dsimp [q]; ring
      calc r ^ ((n : ℝ) + k - 1) * (α ^ (p - 1) * r ^ ((-α - 1) * (p - 1))) /
              r ^ (-α * (p - 2))
          = α ^ (p - 1) * (r ^ ((n : ℝ) + k - 1) *
              (r ^ ((-α - 1) * (p - 1)) / r ^ (-α * (p - 2)))) := by ring
        _ = α ^ (p - 1) * r ^ q := by rw [hr_comb]
    have hd_M : HasDerivAt (fun r : ℝ ↦ α ^ (p - 1) * r ^ q)
        (α ^ (p - 1) * (q * ‖x‖ ^ (q - 1))) ‖x‖ :=
      ((Real.hasStrictDerivAt_rpow_const_of_ne hxn.ne' q).hasDerivAt).const_mul _
    refine le_of_le_of_eq ?_ (hM_ev.deriv_eq.trans hd_M.deriv).symm
    exact mul_nonneg (Real.rpow_nonneg hα.le _)
      (mul_nonneg (sub_nonneg.mpr hk) (Real.rpow_nonneg hxn.le _))
  have hdiv : HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ (p - 2) /
        (‖x‖ ^ (-α)) ^ (p - 2))) • ∇ (fun y ↦ ‖y‖ ^ (-α)) x) :=
    radial_hasNonnegNegDistributionalDiv (n := n) (p := p) (Ω := Ω) hΩ_nz
      (W := W) hW_diff hW_nonneg (k := k) hW_euler (S_dom := Set.Ioi 0) isOpen_Ioi
      (fun x hx ↦ norm_pos_iff.mpr (hΩ_nz x hx)) (g := fun r ↦ r ^ (-α)) hg_cd
      (fun x hx ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (hΩ_nz x hx)) _) hg_neg hmono
  refine ⟨hdiv, fun x hx ↦ ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (hΩ_nz x hx)
  refine (norm_grad_radial_div_rpow (p := p) x (hΩ_nz x hx) (S_dom := Set.Ioi 0) isOpen_Ioi hxn
    (g := fun r ↦ r ^ (-α)) hg_cd (Real.rpow_pos_of_pos hxn _) (hg_neg x hx)).trans ?_
  refine (congrArg (fun d ↦ ((-d) / ‖x‖ ^ (-α)) ^ p) (hg_deriv hxn)).trans ?_
  have hratio : -(-α * ‖x‖ ^ (-α - 1)) / ‖x‖ ^ (-α) = α / ‖x‖ := by
    rw [neg_mul, neg_neg, mul_div_assoc, ← Real.rpow_sub hxn,
      show -α - 1 - -α = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hratio, Real.div_rpow hα.le hxn.le]

private lemma two_rpow_sub_one_pos {p : ℝ} (hp : 2 < p) : 0 < (2 : ℝ) ^ (p - 1) - 1 := by
  have : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (0 : ℝ) < p - 1)
    simpa using h
  linarith

private lemma two_rpow_sub_one_rpow_lt_two {p : ℝ} (hp : 2 < p) :
    ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) < 2 := by
  have hp0 : 0 < p := by linarith
  have h1 : (2 : ℝ) ^ (p - 1) - 1 < (2 : ℝ) ^ p := by
    have hlt : (2 : ℝ) ^ (p - 1) < (2 : ℝ) ^ p :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  have h2 := Real.rpow_lt_rpow (two_rpow_sub_one_pos hp).le h1 (by positivity : (0 : ℝ) < 1 / p)
  rwa [← Real.rpow_mul zero_le_two, mul_one_div_cancel hp0.ne', Real.rpow_one] at h2

private lemma orthantBall_ne_zero {n : ℕ} {p R : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ orthantBall n R) : x ≠ 0 := by
  have hn1 : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  intro h0
  have hpos := ((mem_orthantBall_iff x).mp hx).2 ⟨0, hn1⟩
  simp [h0] at hpos

private lemma upperHalfSpace_ne_zero {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ upperHalfSpace n) : x ≠ 0 := by
  intro h0
  have hpos := (mem_upperHalfSpace_iff x).mp hx
  simp [h0] at hpos

private lemma integrableOn_mul_abs_rpow_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContinuousOn w Ω) {q : ℝ} (hq : 0 < q) (φ : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ w x * |φ x| ^ q) Ω volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → ℝ := fun x ↦ w x * |φ x| ^ q
  have hsupp : Function.support g ⊆ tsupport (φ : E → ℝ) := fun x hx ↦ by
    by_contra hnot
    apply hx
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    dsimp only [g]
    rw [h0, abs_zero, Real.zero_rpow hq.ne', mul_zero]
  have hts : tsupport g ⊆ (Ω : Set E) :=
    (closure_minimal hsupp (isClosed_tsupport _)).trans φ.tsupport_subset
  have hcomp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    φ.hasCompactSupport hsupp
  have hcont : ContinuousOn g Ω :=
    hw.mul (((φ.contDiff.continuous.abs).rpow_const fun _ ↦ Or.inr hq.le).continuousOn)
  have hg_int_ts : Integrable g (volume.restrict (tsupport g)) :=
    ((hcont.mono hts).integrableOn_compact hcomp).integrable
  have hg_int : Integrable g volume :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).mp hg_int_ts
  exact hg_int.integrableOn

/-- Orthant Hardy-Poincaré inequality on `orthantBall n R` for `2 < p < n` and
`R = ((2n - 1) / n) (2^{p-1} - 1)^{-1/p}`. -/
theorem orthant_hardy_poincare_ball_le {n : ℕ} {p R : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    (hR : R = ((2 * (n : ℝ) - 1) / (n : ℝ)) * (1 / ((2 : ℝ) ^ (p - 1) - 1)) ^ (1 / p))
    (φ : 𝓓(orthantBall n R, ℝ)) :
    ((1 / p ^ p) *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
      (((n : ℝ) / p) ^ p *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p) ≤
      ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hn : 2 ≤ n := by
    have h2n : (2 : ℝ) < n := hp.trans hpn
    exact_mod_cast h2n.le
  have h2p : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos hp
  let c : ℝ := ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) * (n : ℝ)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos h2p _) (by exact_mod_cast (by omega : 0 < n))
  have hrad : ∀ x ∈ orthantBall n R, c * ‖x‖ ≤ (n : ℝ) + (n : ℝ) - 1 := by
    intro x hx
    have hlt : ‖x‖ < R := ((mem_orthantBall_iff x).mp hx).1
    have hcR : c * R = (n : ℝ) + (n : ℝ) - 1 := by
      dsimp [c]; rw [hR]
      rw [one_div ((2 : ℝ) ^ (p - 1) - 1), Real.inv_rpow h2p.le]
      field_simp [(Real.rpow_pos_of_pos h2p (1 / p)).ne', (by positivity : (n : ℝ) ≠ 0)]
      ring
    exact (mul_le_mul_of_nonneg_left hlt.le hc.le).trans_eq hcR
  have hdiv := radial_exp_div (p := p) hc (fun x hx ↦ orthantBall_ne_zero hp hpn hx) hrad
    (contDiff_coordProd.contDiffOn.of_le (by simp))
    (fun x hx ↦ (coordProd_pos_of_mem_firstOrthant ((orthantBall_le_firstOrthant n R) hx)).le)
    (fun x _ ↦ euler_coordProd x)
  have hint_rem : IntegrableOn
      (fun x ↦ (‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ p / Real.exp (-c * ‖x‖) ^ p) * |φ x| ^ p)
      (orthantBall n R) volume :=
    (integrableOn_mul_abs_rpow_of_continuousOn continuousOn_const hp0 φ).congr_fun
      (fun x hx ↦ by dsimp; rw [hdiv.2 x hx]) (orthantBall n R).isOpen.measurableSet
  have hmain := orthant_hardy_remainder_of_nonneg_neg_div hn hp (orthantBall_le_firstOrthant n R)
    ((((contDiffOn_const (c := -c)).mul contDiffOn_norm_sq_sub_origin).exp).mono
      (fun x hx ↦ orthantBall_ne_zero hp hpn hx) |>.of_le (by simp))
    (fun _ _ ↦ (Real.exp_pos _).le) hdiv.1 φ hint_rem
  have hc_pow : c ^ p = ((2 : ℝ) ^ (p - 1) - 1) * (n : ℝ) ^ p := by
    dsimp [c]
    rw [Real.mul_rpow (Real.rpow_nonneg h2p.le _) (by positivity),
      ← Real.rpow_mul h2p.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have heq : (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ p / Real.exp (-c * ‖x‖) ^ p) * |φ x| ^ p =
      ((n : ℝ) / p) ^ p *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p := by
    have hcongr : ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ p / Real.exp (-c * ‖x‖) ^ p) * |φ x| ^ p =
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), c ^ p * |φ x| ^ p :=
      setIntegral_congr_fun (orthantBall n R).isOpen.measurableSet fun x hx ↦ by
        rw [hdiv.2 x hx]
    rw [hcongr, integral_const_mul, hc_pow, Real.div_rpow (by positivity) hp0.le]
    field_simp [h2p.ne', hp0.ne']
  rw [heq] at hmain
  exact hmain

/-- Orthant Hardy-Leray inequality on `orthantBall n R` for `2 < p < n` and
`R = exp((1 - p)((2^{p-1} - 1)^{1/p} - 1) / (2n - p))`. -/
theorem orthant_hardy_leray_ball_le {n : ℕ} {p R : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    (hR : R = Real.exp
      ((1 - p) * (((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) - 1) / (2 * (n : ℝ) - p)))
    (φ : 𝓓(orthantBall n R, ℝ)) :
    ((1 / p ^ p) *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
      (((p - 1) / p) ^ p *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          |φ x| ^ p / (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p)) ≤
      ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hn : 2 ≤ n := by
    have h2n : (2 : ℝ) < n := hp.trans hpn
    exact_mod_cast h2n.le
  have h2p : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos hp
  have h2p_gt1 : 1 < (2 : ℝ) ^ (p - 1) - 1 := by
    have h2 : (2 : ℝ) < (2 : ℝ) ^ (p - 1) := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (1 : ℝ) < p - 1)
      simpa using this
    linarith
  have hroot_gt1 : 1 < ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) :=
    Real.one_lt_rpow h2p_gt1 (by positivity)
  have hR_lt1 : R < 1 := by
    rw [hR, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
  let c : ℝ := ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) * (p - 1)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos h2p _) (by linarith)
  have hrad : ∀ x ∈ orthantBall n R,
      ((c - 1) * (p - 1) - c * (p - 2)) ≤ ((n : ℝ) + (n : ℝ) - p) * Real.log (1 / ‖x‖) := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (orthantBall_ne_zero hp hpn hx)
    have hltR : ‖x‖ < R := ((mem_orthantBall_iff x).mp hx).1
    have hlog_ge : -((1 - p) * (((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) - 1) / (2 * (n : ℝ) - p)) ≤
        Real.log (1 / ‖x‖) := by
      rw [one_div ‖x‖, Real.log_inv, neg_le_neg_iff]
      calc Real.log ‖x‖ ≤ Real.log R := (Real.log_le_log hxn hltR.le)
        _ = (1 - p) * (((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) - 1) / (2 * (n : ℝ) - p) := by
            rw [hR, Real.log_exp]
    have hq_pos : 0 < 2 * (n : ℝ) - p := by linarith
    have hm := mul_le_mul_of_nonneg_left hlog_ge hq_pos.le
    have hcancel : (2 * (n : ℝ) - p) *
          (-((1 - p) * (((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) - 1) / (2 * (n : ℝ) - p))) =
        (c - 1) * (p - 1) - c * (p - 2) := by
      dsimp [c]; field_simp [hq_pos.ne']; ring
    rw [hcancel] at hm
    rwa [show (n : ℝ) + (n : ℝ) - p = 2 * (n : ℝ) - p by ring]
  have hdiv := radial_logInv_div (p := p) hc
    (fun x hx ↦ orthantBall_ne_zero hp hpn hx)
    (fun x hx ↦ (((mem_orthantBall_iff x).mp hx).1).trans hR_lt1) hrad
    (contDiff_coordProd.contDiffOn.of_le (by simp))
    (fun x hx ↦ (coordProd_pos_of_mem_firstOrthant ((orthantBall_le_firstOrthant n R) hx)).le)
    (fun x _ ↦ euler_coordProd x)
  have hδ_diff : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 / ‖y‖) ^ c)
      (orthantBall n R) := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (orthantBall_ne_zero hp hpn hx)
    have hlt1 : ‖x‖ < 1 := (((mem_orthantBall_iff x).mp hx).1).trans hR_lt1
    have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      (contDiffOn_norm_sq_sub_origin.contDiffAt
        (isOpen_compl_singleton.mem_nhds (orthantBall_ne_zero hp hpn hx))).of_le (by simp)
    have hlog_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 / t)) ‖x‖ := by
      have heq : (fun t : ℝ ↦ Real.log (1 / t)) = fun t ↦ -Real.log t :=
        funext fun t ↦ by rw [one_div, Real.log_inv]
      rw [heq]; exact (Real.contDiffAt_log.2 hxn.ne').neg
    have hpos_log : 0 < Real.log (1 / ‖x‖) := Real.log_pos ((one_lt_div hxn).mpr hlt1)
    exact ((hlog_cd.rpow_const_of_ne hpos_log.ne').comp x hnorm_cd).contDiffWithinAt
  have hint_rem : IntegrableOn
      (fun x ↦ (‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ p / (Real.log (1 / ‖x‖) ^ c) ^ p) *
        |φ x| ^ p)
      (orthantBall n R) volume := by
    have hw : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        c ^ p / (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p)) (orthantBall n R) := by
      refine continuousOn_const.div ?_ fun x hx ↦ ?_
      · exact (continuous_norm.continuousOn.rpow_const fun _ _ ↦ Or.inr hp0.le).mul
          (((continuousOn_const.div continuous_norm.continuousOn fun x hx ↦
            (norm_pos_iff.mpr (orthantBall_ne_zero hp hpn hx)).ne').log fun x hx ↦ by
            have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (orthantBall_ne_zero hp hpn hx)
            exact (div_pos one_pos hxn).ne').rpow_const fun _ _ ↦ Or.inr hp0.le)
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (orthantBall_ne_zero hp hpn hx)
        have hlt1 : ‖x‖ < 1 := (((mem_orthantBall_iff x).mp hx).1).trans hR_lt1
        have hlog : 0 < Real.log (1 / ‖x‖) := Real.log_pos ((one_lt_div hxn).mpr hlt1)
        exact mul_ne_zero (Real.rpow_pos_of_pos hxn p).ne' (Real.rpow_pos_of_pos hlog p).ne'
    exact (integrableOn_mul_abs_rpow_of_continuousOn hw hp0 φ).congr_fun
      (fun x hx ↦ by dsimp; rw [hdiv.2 x hx]) (orthantBall n R).isOpen.measurableSet
  have hmain := orthant_hardy_remainder_of_nonneg_neg_div hn hp (orthantBall_le_firstOrthant n R)
    hδ_diff (fun x hx ↦ by
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (orthantBall_ne_zero hp hpn hx)
      have hlt1 : ‖x‖ < 1 := (((mem_orthantBall_iff x).mp hx).1).trans hR_lt1
      exact (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hxn).mpr hlt1)) _).le)
    hdiv.1 φ hint_rem
  have hc_pow : c ^ p = ((2 : ℝ) ^ (p - 1) - 1) * (p - 1) ^ p := by
    dsimp [c]
    rw [Real.mul_rpow (Real.rpow_nonneg h2p.le _) (by linarith),
      ← Real.rpow_mul h2p.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have heq : (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ p / (Real.log (1 / ‖x‖) ^ c) ^ p) *
            |φ x| ^ p =
      ((p - 1) / p) ^ p *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          |φ x| ^ p / (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p) := by
    have hcongr : ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ p / (Real.log (1 / ‖x‖) ^ c) ^ p) *
            |φ x| ^ p =
        c ^ p * ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          |φ x| ^ p / (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (orthantBall n R).isOpen.measurableSet fun x hx ↦ ?_
      rw [hdiv.2 x hx]; ring
    rw [hcongr, hc_pow, Real.div_rpow (by linarith) hp0.le]
    field_simp [h2p.ne', hp0.ne']
  rw [heq] at hmain
  exact hmain

/-- Combined orthant Hardy and radial Hardy inequality on `Ω ≤ firstOrthant n` for `2 < p < n`. -/
theorem orthant_hardy_radial_remainder_le {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    ((1 / p ^ p) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
      ((((n : ℝ) - p) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p / ‖x‖ ^ p) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hn1 : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hn : 2 ≤ n := by
    have h2n : (2 : ℝ) < n := hp.trans hpn
    exact_mod_cast h2n.le
  have hΩ_nz : ∀ x ∈ Ω, x ≠ 0 := fun x hx h0 ↦ by
    have hpos := (hΩ hx) ⟨0, hn1⟩
    simp [h0] at hpos
  have h2p : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos hp
  let α : ℝ := ((n : ℝ) - p) * ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p)
  have hα : 0 < α := mul_pos (by linarith) (Real.rpow_pos_of_pos h2p _)
  have hk : α ≤ (n : ℝ) + (n : ℝ) - p := by
    have hlt2 := two_rpow_sub_one_rpow_lt_two hp
    have h1 : α ≤ ((n : ℝ) - p) * 2 := mul_le_mul_of_nonneg_left hlt2.le (by linarith)
    linarith
  have hdiv := radial_rpowNeg_div (p := p) hα hk hΩ_nz
    (contDiff_coordProd.contDiffOn.of_le (by simp))
    (fun x hx ↦ (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le) (fun x _ ↦ euler_coordProd x)
  have hδ_diff : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-α)) Ω := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (hΩ_nz x hx)
    have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      (contDiffOn_norm_sq_sub_origin.contDiffAt
        (isOpen_compl_singleton.mem_nhds (hΩ_nz x hx))).of_le (by simp)
    exact ((contDiffAt_id.rpow_const_of_ne hxn.ne').comp x hnorm_cd).contDiffWithinAt
  have hint_rem : IntegrableOn
      (fun x ↦ (‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ p / (‖x‖ ^ (-α)) ^ p) * |φ x| ^ p) Ω volume := by
    have hw : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ α ^ p / ‖x‖ ^ p) Ω :=
      continuousOn_const.div (continuous_norm.continuousOn.rpow_const fun _ _ ↦ Or.inr hp0.le)
        fun x hx ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hΩ_nz x hx)) p).ne'
    exact (integrableOn_mul_abs_rpow_of_continuousOn hw hp0 φ).congr_fun
      (fun x hx ↦ by dsimp; rw [hdiv.2 x hx]) Ω.isOpen.measurableSet
  have hmain := orthant_hardy_remainder_of_nonneg_neg_div hn hp hΩ hδ_diff
    (fun x hx ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hΩ_nz x hx)) _).le) hdiv.1 φ hint_rem
  have hα_pow : α ^ p = ((2 : ℝ) ^ (p - 1) - 1) * ((n : ℝ) - p) ^ p := by
    dsimp [α]
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg h2p.le _),
      ← Real.rpow_mul h2p.le, one_div_mul_cancel hp0.ne', Real.rpow_one, mul_comm]
  have heq : (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ p / (‖x‖ ^ (-α)) ^ p) * |φ x| ^ p =
      (((n : ℝ) - p) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p / ‖x‖ ^ p := by
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ p / (‖x‖ ^ (-α)) ^ p) * |φ x| ^ p =
        α ^ p * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p / ‖x‖ ^ p := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      rw [hdiv.2 x hx]; ring
    rw [hcongr, hα_pow, Real.div_rpow (by linarith) hp0.le]
    field_simp [h2p.ne', hp0.ne']
  rw [heq] at hmain
  exact hmain

private lemma mazyaWeight_contDiffOn {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p : ℝ) :
    ContDiffOn ℝ 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ))
      (upperHalfSpace n) := by
  intro x hx
  have hz : (x ⟨n - 1, by omega⟩) ≠ 0 := ((mem_upperHalfSpace_iff x).mp hx).ne'
  have hρ : lastTwoSqSum hn x ≠ 0 := (lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx).ne'
  have h1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y ⟨n - 1, by omega⟩ ^ (p - 1)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).contDiff.contDiffAt
      (n := (⊤ : ℕ∞))).of_le (by simp) |>.rpow_const_of_ne hz
  have h2 : ContDiffAt ℝ 1
      (fun y : EuclideanSpace ℝ (Fin n) ↦ lastTwoSqSum hn y ^ (-1 / 2 : ℝ)) x :=
    ((contDiff_lastTwoSqSum hn).contDiffAt (n := (⊤ : ℕ∞))).of_le (by simp) |>.rpow_const_of_ne hρ
  exact (h1.mul h2).contDiffWithinAt

/-- Maz'ya-Poincaré inequality on `halfSpaceBall n R` for `2 < p < n` and
`R = (n + p - 3) / (n (2^{p-1} - 1)^{1/p})`. -/
theorem mazya_poincare_ball_le {n : ℕ} [NeZero n] {p R : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    (hR : R = ((n : ℝ) + p - 3) / ((n : ℝ) * ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p)))
    (φ : 𝓓(halfSpaceBall n R, ℝ)) :
    ((1 / p ^ p) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) /
            lastTwoSqSum (by exact_mod_cast (hp.trans hpn).le : 2 ≤ n) x ^ (p / 2) * |φ x| ^ p) +
      (((n : ℝ) / p) ^ p *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) * |φ x| ^ p) ≤
      ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
  have hp0 : 0 < p := by linarith
  have h2p : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos hp
  let c : ℝ := ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) * (n : ℝ)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos h2p _) (by exact_mod_cast (by omega : 0 < n))
  have hrad : ∀ x ∈ halfSpaceBall n R, c * ‖x‖ ≤ (n : ℝ) + (p - 2) - 1 := by
    intro x hx
    have hlt : ‖x‖ < R := ((mem_halfSpaceBall_iff x).mp hx).1
    have hcR : c * R = (n : ℝ) + (p - 2) - 1 := by
      dsimp [c]; rw [hR]
      field_simp [(Real.rpow_pos_of_pos h2p (1 / p)).ne', (by positivity : (n : ℝ) ≠ 0)]
      ring
    exact (mul_le_mul_of_nonneg_left hlt.le hc.le).trans_eq hcR
  have hdiv := radial_exp_div (p := p) hc
    (fun x hx ↦ upperHalfSpace_ne_zero ((halfSpaceBall_le_upperHalfSpace n R) hx)) hrad
    ((mazyaWeight_contDiffOn hn p).mono (halfSpaceBall_le_upperHalfSpace n R))
    (fun x hx ↦ mul_nonneg
      (Real.rpow_nonneg
        ((mem_upperHalfSpace_iff x).mp ((halfSpaceBall_le_upperHalfSpace n R) hx)).le _)
      (Real.rpow_nonneg (lastTwoSqSum_pos_of_mem_upperHalfSpace hn
        ((halfSpaceBall_le_upperHalfSpace n R) hx)).le _))
    (fun x hx ↦ euler_mazyaWeight hn ((halfSpaceBall_le_upperHalfSpace n R) hx))
  have hint_rem : IntegrableOn
      (fun x ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) *
        (‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ p / Real.exp (-c * ‖x‖) ^ p) * |φ x| ^ p)
      (halfSpaceBall n R) volume := by
    have hw : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        x ⟨n - 1, by omega⟩ ^ (p - 1) * c ^ p) (halfSpaceBall n R) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).continuous.continuousOn.rpow_const
        fun x hx ↦ Or.inl ((mem_upperHalfSpace_iff x).mp
          ((halfSpaceBall_le_upperHalfSpace n R) hx)).ne').mul continuousOn_const
    exact (integrableOn_mul_abs_rpow_of_continuousOn hw hp0 φ).congr_fun
      (fun x hx ↦ by dsimp; rw [hdiv.2 x hx]) (halfSpaceBall n R).isOpen.measurableSet
  have hmain := mazya_remainder_of_nonneg_neg_div hn hp.le (halfSpaceBall_le_upperHalfSpace n R)
    ((((contDiffOn_const (c := -c)).mul contDiffOn_norm_sq_sub_origin).exp).mono
      (fun x hx ↦ upperHalfSpace_ne_zero ((halfSpaceBall_le_upperHalfSpace n R) hx)) |>.of_le
      (by simp))
    (fun _ _ ↦ (Real.exp_pos _).le) hdiv.1 φ hint_rem
  have hc_pow : c ^ p = ((2 : ℝ) ^ (p - 1) - 1) * (n : ℝ) ^ p := by
    dsimp [c]
    rw [Real.mul_rpow (Real.rpow_nonneg h2p.le _) (by positivity),
      ← Real.rpow_mul h2p.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have heq : (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) *
            (‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ p / Real.exp (-c * ‖x‖) ^ p) * |φ x| ^ p =
      ((n : ℝ) / p) ^ p *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p := by
    have hcongr : ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) *
            (‖∇ (fun y ↦ Real.exp (-c * ‖y‖)) x‖ ^ p / Real.exp (-c * ‖x‖) ^ p) * |φ x| ^ p =
        c ^ p * ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ ?_
      rw [hdiv.2 x hx]; ring
    rw [hcongr, hc_pow, Real.div_rpow (by positivity) hp0.le]
    field_simp [h2p.ne', hp0.ne']
  rw [heq] at hmain
  exact hmain

/-- Maz'ya-Leray inequality on `halfSpaceBall n R` for `2 < p < n` and
`R = exp((1 - p)((2^{p-1} - 1)^{1/p} - 1) / (n - 2))`. -/
theorem mazya_leray_ball_le {n : ℕ} [NeZero n] {p R : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    (hR : R = Real.exp ((1 - p) * (((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) - 1) / ((n : ℝ) - 2)))
    (φ : 𝓓(halfSpaceBall n R, ℝ)) :
    ((1 / p ^ p) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) /
            lastTwoSqSum (by exact_mod_cast (hp.trans hpn).le : 2 ≤ n) x ^ (p / 2) * |φ x| ^ p) +
      (((p - 1) / p) ^ p *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) * |φ x| ^ p /
            (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p)) ≤
      ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
  have hp0 : 0 < p := by linarith
  have h2p : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos hp
  have h2p_gt1 : 1 < (2 : ℝ) ^ (p - 1) - 1 := by
    have h2 : (2 : ℝ) < (2 : ℝ) ^ (p - 1) := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (1 : ℝ) < p - 1)
      simpa using this
    linarith
  have hroot_gt1 : 1 < ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) :=
    Real.one_lt_rpow h2p_gt1 (by positivity)
  have hR_lt1 : R < 1 := by
    rw [hR, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
  let c : ℝ := ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) * (p - 1)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos h2p _) (by linarith)
  have hrad : ∀ x ∈ halfSpaceBall n R,
      ((c - 1) * (p - 1) - c * (p - 2)) ≤ ((n : ℝ) + (p - 2) - p) * Real.log (1 / ‖x‖) := by
    intro x hx
    have hxn : 0 < ‖x‖ :=
      norm_pos_iff.mpr (upperHalfSpace_ne_zero ((halfSpaceBall_le_upperHalfSpace n R) hx))
    have hltR : ‖x‖ < R := ((mem_halfSpaceBall_iff x).mp hx).1
    have hlog_ge : -((1 - p) * (((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) - 1) / ((n : ℝ) - 2)) ≤
        Real.log (1 / ‖x‖) := by
      rw [one_div ‖x‖, Real.log_inv, neg_le_neg_iff]
      calc Real.log ‖x‖ ≤ Real.log R := (Real.log_le_log hxn hltR.le)
        _ = (1 - p) * (((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) - 1) / ((n : ℝ) - 2) := by
            rw [hR, Real.log_exp]
    have hq_pos : 0 < (n : ℝ) - 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hlog_ge hq_pos.le
    have hcancel : ((n : ℝ) - 2) *
          (-((1 - p) * (((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p) - 1) / ((n : ℝ) - 2))) =
        (c - 1) * (p - 1) - c * (p - 2) := by
      dsimp [c]; field_simp [hq_pos.ne']; ring
    rw [hcancel] at hm
    rwa [show (n : ℝ) + (p - 2) - p = (n : ℝ) - 2 by ring]
  have hdiv := radial_logInv_div (p := p) hc
    (fun x hx ↦ upperHalfSpace_ne_zero ((halfSpaceBall_le_upperHalfSpace n R) hx))
    (fun x hx ↦ (((mem_halfSpaceBall_iff x).mp hx).1).trans hR_lt1) hrad
    ((mazyaWeight_contDiffOn hn p).mono (halfSpaceBall_le_upperHalfSpace n R))
    (fun x hx ↦ mul_nonneg
      (Real.rpow_nonneg
        ((mem_upperHalfSpace_iff x).mp ((halfSpaceBall_le_upperHalfSpace n R) hx)).le _)
      (Real.rpow_nonneg (lastTwoSqSum_pos_of_mem_upperHalfSpace hn
        ((halfSpaceBall_le_upperHalfSpace n R) hx)).le _))
    (fun x hx ↦ euler_mazyaWeight hn ((halfSpaceBall_le_upperHalfSpace n R) hx))
  have hδ_diff : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 / ‖y‖) ^ c)
      (halfSpaceBall n R) := by
    intro x hx
    have hnz := upperHalfSpace_ne_zero ((halfSpaceBall_le_upperHalfSpace n R) hx)
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hnz
    have hlt1 : ‖x‖ < 1 := (((mem_halfSpaceBall_iff x).mp hx).1).trans hR_lt1
    have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      (contDiffOn_norm_sq_sub_origin.contDiffAt
        (isOpen_compl_singleton.mem_nhds hnz)).of_le (by simp)
    have hlog_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 / t)) ‖x‖ := by
      have heq : (fun t : ℝ ↦ Real.log (1 / t)) = fun t ↦ -Real.log t :=
        funext fun t ↦ by rw [one_div, Real.log_inv]
      rw [heq]; exact (Real.contDiffAt_log.2 hxn.ne').neg
    have hpos_log : 0 < Real.log (1 / ‖x‖) := Real.log_pos ((one_lt_div hxn).mpr hlt1)
    exact ((hlog_cd.rpow_const_of_ne hpos_log.ne').comp x hnorm_cd).contDiffWithinAt
  have hint_rem : IntegrableOn
      (fun x ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) *
        (‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ p / (Real.log (1 / ‖x‖) ^ c) ^ p) *
        |φ x| ^ p)
      (halfSpaceBall n R) volume := by
    have hw1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        x ⟨n - 1, by omega⟩ ^ (p - 1)) (halfSpaceBall n R) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).continuous.continuousOn.rpow_const
        fun x hx ↦ Or.inl ((mem_upperHalfSpace_iff x).mp
          ((halfSpaceBall_le_upperHalfSpace n R) hx)).ne'
    have hw2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        c ^ p / (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p)) (halfSpaceBall n R) := by
      refine continuousOn_const.div ?_ fun x hx ↦ ?_
      · exact (continuous_norm.continuousOn.rpow_const fun _ _ ↦ Or.inr hp0.le).mul
          (((continuousOn_const.div continuous_norm.continuousOn fun x hx ↦
            (norm_pos_iff.mpr (upperHalfSpace_ne_zero
              ((halfSpaceBall_le_upperHalfSpace n R) hx))).ne').log fun x hx ↦ by
            have hxn : 0 < ‖x‖ := norm_pos_iff.mpr
              (upperHalfSpace_ne_zero ((halfSpaceBall_le_upperHalfSpace n R) hx))
            exact (div_pos one_pos hxn).ne').rpow_const fun _ _ ↦ Or.inr hp0.le)
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr
          (upperHalfSpace_ne_zero ((halfSpaceBall_le_upperHalfSpace n R) hx))
        have hlt1 : ‖x‖ < 1 := (((mem_halfSpaceBall_iff x).mp hx).1).trans hR_lt1
        have hlog : 0 < Real.log (1 / ‖x‖) := Real.log_pos ((one_lt_div hxn).mpr hlt1)
        exact mul_ne_zero (Real.rpow_pos_of_pos hxn p).ne' (Real.rpow_pos_of_pos hlog p).ne'
    exact (integrableOn_mul_abs_rpow_of_continuousOn (hw1.mul hw2) hp0 φ).congr_fun
      (fun x hx ↦ by dsimp; rw [hdiv.2 x hx, mul_assoc]) (halfSpaceBall n R).isOpen.measurableSet
  have hmain := mazya_remainder_of_nonneg_neg_div hn hp.le (halfSpaceBall_le_upperHalfSpace n R)
    hδ_diff (fun x hx ↦ by
      have hxn : 0 < ‖x‖ :=
        norm_pos_iff.mpr (upperHalfSpace_ne_zero ((halfSpaceBall_le_upperHalfSpace n R) hx))
      have hlt1 : ‖x‖ < 1 := (((mem_halfSpaceBall_iff x).mp hx).1).trans hR_lt1
      exact (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hxn).mpr hlt1)) _).le)
    hdiv.1 φ hint_rem
  have hc_pow : c ^ p = ((2 : ℝ) ^ (p - 1) - 1) * (p - 1) ^ p := by
    dsimp [c]
    rw [Real.mul_rpow (Real.rpow_nonneg h2p.le _) (by linarith),
      ← Real.rpow_mul h2p.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have heq : (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) *
            (‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ p / (Real.log (1 / ‖x‖) ^ c) ^ p) *
            |φ x| ^ p =
      ((p - 1) / p) ^ p *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p / (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p) := by
    have hcongr : ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) *
            (‖∇ (fun y ↦ Real.log (1 / ‖y‖) ^ c) x‖ ^ p / (Real.log (1 / ‖x‖) ^ c) ^ p) *
            |φ x| ^ p =
        c ^ p * ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p / (‖x‖ ^ p * Real.log (1 / ‖x‖) ^ p) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ ?_
      rw [hdiv.2 x hx]; ring
    rw [hcongr, hc_pow, Real.div_rpow (by linarith) hp0.le]
    field_simp [h2p.ne', hp0.ne']
  rw [heq] at hmain
  exact hmain

/-- Combined Maz'ya and radial Hardy inequality on `Ω ≤ upperHalfSpace n` for
`n / 2 + 1 ≤ p < n`. -/
theorem mazya_radial_remainder_le {n : ℕ} [NeZero n] {p : ℝ} (hnp : (n : ℝ) / 2 + 1 ≤ p)
    (hpn : p < (n : ℝ)) {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n)
    (φ : 𝓓(Ω, ℝ)) :
    ((1 / p ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) /
            lastTwoSqSum (by exact_mod_cast (by linarith : (2 : ℝ) < (n : ℝ)).le : 2 ≤ n) x ^
              (p / 2) * |φ x| ^ p) +
      ((((n : ℝ) - p) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) * |φ x| ^ p / ‖x‖ ^ p) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hn : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) < (n : ℝ)).le
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have h2p : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos hp2
  let α : ℝ := ((n : ℝ) - p) * ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p)
  have hα : 0 < α := mul_pos (by linarith) (Real.rpow_pos_of_pos h2p _)
  have hk : α ≤ (n : ℝ) + (p - 2) - p := by
    have hlt2 := two_rpow_sub_one_rpow_lt_two hp2
    have h1 : α ≤ ((n : ℝ) - p) * 2 := mul_le_mul_of_nonneg_left hlt2.le (by linarith)
    linarith
  have hdiv := radial_rpowNeg_div (p := p) hα hk
    (fun x hx ↦ upperHalfSpace_ne_zero (hΩ hx))
    ((mazyaWeight_contDiffOn hn p).mono hΩ)
    (fun x hx ↦ mul_nonneg
      (Real.rpow_nonneg ((mem_upperHalfSpace_iff x).mp (hΩ hx)).le _)
      (Real.rpow_nonneg (lastTwoSqSum_pos_of_mem_upperHalfSpace hn (hΩ hx)).le _))
    (fun x hx ↦ euler_mazyaWeight hn (hΩ hx))
  have hδ_diff : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-α)) Ω := by
    intro x hx
    have hnz := upperHalfSpace_ne_zero (hΩ hx)
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hnz
    have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      (contDiffOn_norm_sq_sub_origin.contDiffAt
        (isOpen_compl_singleton.mem_nhds hnz)).of_le (by simp)
    exact ((contDiffAt_id.rpow_const_of_ne hxn.ne').comp x hnorm_cd).contDiffWithinAt
  have hint_rem : IntegrableOn
      (fun x ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) *
        (‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ p / (‖x‖ ^ (-α)) ^ p) * |φ x| ^ p) Ω volume := by
    have hw1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        x ⟨n - 1, by omega⟩ ^ (p - 1)) Ω :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).continuous.continuousOn.rpow_const
        fun x hx ↦ Or.inl ((mem_upperHalfSpace_iff x).mp (hΩ hx)).ne'
    have hw2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ α ^ p / ‖x‖ ^ p) Ω :=
      continuousOn_const.div (continuous_norm.continuousOn.rpow_const fun _ _ ↦ Or.inr hp0.le)
        fun x hx ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (upperHalfSpace_ne_zero (hΩ hx)))
          p).ne'
    exact (integrableOn_mul_abs_rpow_of_continuousOn (hw1.mul hw2) hp0 φ).congr_fun
      (fun x hx ↦ by dsimp; rw [hdiv.2 x hx, mul_assoc]) Ω.isOpen.measurableSet
  have hmain := mazya_remainder_of_nonneg_neg_div hn hp2.le hΩ hδ_diff
    (fun x hx ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (upperHalfSpace_ne_zero (hΩ hx))) _).le)
    hdiv.1 φ hint_rem
  have hα_pow : α ^ p = ((2 : ℝ) ^ (p - 1) - 1) * ((n : ℝ) - p) ^ p := by
    dsimp [α]
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg h2p.le _),
      ← Real.rpow_mul h2p.le, one_div_mul_cancel hp0.ne', Real.rpow_one, mul_comm]
  have heq : (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) *
            (‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ p / (‖x‖ ^ (-α)) ^ p) * |φ x| ^ p =
      (((n : ℝ) - p) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p / ‖x‖ ^ p := by
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) *
            (‖∇ (fun y ↦ ‖y‖ ^ (-α)) x‖ ^ p / (‖x‖ ^ (-α)) ^ p) * |φ x| ^ p =
        α ^ p * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p / ‖x‖ ^ p := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      rw [hdiv.2 x hx]; ring
    rw [hcongr, hα_pow, Real.div_rpow (by linarith) hp0.le]
    field_simp [h2p.ne', hp0.ne']
  rw [heq] at hmain
  exact hmain

/-! ### Domain Nonemptiness at Critical Poincaré and Leray Radii -/

/-- For every `0 < R`, `orthantBall n R` is nonempty. -/
theorem orthantBall_nonempty_of_pos {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  let c : ℝ := R / (2 * ((n : ℝ) + 1))
  have hc : 0 < c := div_pos hR (by positivity)
  refine ⟨∑ i : Fin n, c • EuclideanSpace.single i (1 : ℝ), (mem_orthantBall_iff _).mpr ⟨?_, ?_⟩⟩
  · calc ‖∑ i : Fin n, c • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ∑ i : Fin n, ‖c • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ _i : Fin n, c := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, PiLp.norm_single, norm_one, mul_one]
      _ = (n : ℝ) * c := by simp
      _ < R := by
          dsimp [c]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          have : (n : ℝ) < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith
  · intro i
    have hi : (∑ j : Fin n, c • EuclideanSpace.single j (1 : ℝ)) i = c := by
      simp [Finset.sum_apply, Pi.single_apply]
    rwa [hi]

/-- For every `0 < R` and `[NeZero n]`, `halfSpaceBall n R` is nonempty. -/
theorem halfSpaceBall_nonempty_of_pos {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  let iₙ : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  refine ⟨(R / 2) • EuclideanSpace.single iₙ (1 : ℝ), (mem_halfSpaceBall_iff _).mpr ⟨?_, ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), PiLp.norm_single, norm_one, mul_one]
    linarith
  · have hpos : (0 : ℝ) < R / 2 := by linarith
    simp [iₙ, hpos]

/-- Under `2 < p < n`, the critical orthant Hardy-Poincaré radius `R` is positive and
`orthantBall n R` is nonempty. -/
theorem orthant_poincare_ball_nonempty {n : ℕ} {p R : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    (hR : R = ((2 * (n : ℝ) - 1) / (n : ℝ)) * (1 / ((2 : ℝ) ^ (p - 1) - 1)) ^ (1 / p)) :
    0 < R ∧ (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  have hn : 3 ≤ n := by
    have h2 : 2 < n := by exact_mod_cast (hp.trans hpn)
    omega
  have h2p : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos hp
  have hRn : 0 < (2 * (n : ℝ) - 1) / (n : ℝ) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  have hR_pos : 0 < R := by
    rw [hR]
    exact mul_pos hRn (Real.rpow_pos_of_pos (one_div_pos.mpr h2p) _)
  exact ⟨hR_pos, orthantBall_nonempty_of_pos hR_pos⟩

/-- Under `2 < p < n`, the critical Maz'ya-Poincaré radius `R` is positive and `halfSpaceBall n R`
is nonempty. -/
theorem mazya_poincare_ball_nonempty {n : ℕ} [NeZero n] {p R : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    (hR : R = ((n : ℝ) + p - 3) / ((n : ℝ) * ((2 : ℝ) ^ (p - 1) - 1) ^ (1 / p))) :
    0 < R ∧ (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  have hn : 3 ≤ n := by
    have h2 : 2 < n := by exact_mod_cast (hp.trans hpn)
    omega
  have h2p : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos hp
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hR_pos : 0 < R := by
    rw [hR]
    exact div_pos (by linarith) (mul_pos (by linarith) (Real.rpow_pos_of_pos h2p _))
  exact ⟨hR_pos, halfSpaceBall_nonempty_of_pos hR_pos⟩

end Papers.arxiv_2108_04522
