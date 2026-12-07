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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2108_04522.GradientRemainders
public import Papers.arxiv_2108_04522.MonomialSobolev

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2108_04522.MonomialTransport
import TauCeti.Analysis.Calculus.Gradient

/-!
# Maz'ya-Type Inequalities with Weighted Sobolev Remainder Terms

This module formalizes the Maz'ya--Sobolev interpolation inequalities and superquadratic Maz'ya-type
inequalities with weighted Sobolev remainder terms on open subsets of the upper half-space
`ℝ_+^n` and half-space balls `B_R ∩ ℝ_+^n` in Lean with standard axioms for `arXiv:2108.04522v1`.

## Main declarations

* `Papers.arxiv_2108_04522.mazya_sobolev_interp_le`,
  `Papers.arxiv_2108_04522.mazya_sobolev_interp_upperHalfSpace_le`:
  weighted Maz'ya--Sobolev interpolation inequality on open subsets `Ω ≤ upperHalfSpace n` and in
  upper-half-space integral form (`2 ≤ n`, `1 < p`, `0 ≤ s ≤ p`).
* `Papers.arxiv_2108_04522.mazya_type_upperHalfSpace_le`:
  weighted Maz'ya-type inequality with `(x_{n-1}^2 + x_n^2)^{p/2}` denominator on open subsets
  `Ω ≤ upperHalfSpace n` (`2 ≤ n`, `2 ≤ p`).
* `Papers.arxiv_2108_04522.mazya_sobolev_remainder_ball_le`:
  weighted Maz'ya-type inequality on `halfSpaceBall n R` improved by a critical weighted Sobolev
  remainder term (`2 ≤ n`, `2 ≤ p`, `0 < R`).
* `Papers.arxiv_2108_04522.mazya_sobolev_interp_remainder_ball_le`,
  `Papers.arxiv_2108_04522.mazya_sobolev_interp_remainder_ball_two_rpow_le`:
  repaired sharp and `(2^p - 1) R`-denominator Maz'ya-type inequalities on `halfSpaceBall n R` with
  interpolated weighted Maz'ya--Sobolev remainder terms (`2 ≤ n`, `2 ≤ p`, `0 ≤ s ≤ p`, `0 < R`).
* `Papers.arxiv_2108_04522.exists_counterexample_mazya_interp_remainder_ball_literal`:
  scaling counterexample (`n = 3`, `p = 2`, `s = 0`) showing that the literal printed remainder
  integrand without the `(x_{n-1}^2 + x_n^2)^{p*(s)/(2p)}` back-substitution factor fails for
  sufficiently small `R > 0`.
* `Papers.arxiv_2108_04522.mazya_type_sobolev_interp_le`:
  Hölder interpolation between `mazya_type_upperHalfSpace_le` and the Cabré--Ros-Oton upper
  half-space Sobolev inequality (`2 ≤ n`, `2 ≤ p`, `0 ≤ s ≤ p`).

## Source correspondence

* `main.tex` (`arXiv:2108.04522v1`):
  * Section 4, Lemma / Equation `(4.1)`:
    `mazya_sobolev_interp_le`, `mazya_sobolev_interp_upperHalfSpace_le`.
  * Section 4, Theorem 4.1 / Equations `(4.2)` and `(4.3)`:
    `mazya_type_upperHalfSpace_le`, `mazya_sobolev_remainder_ball_le`.
  * Section 4, Corollary / Equation `(4.10)`:
    `mazya_sobolev_interp_remainder_ball_le`,
    `mazya_sobolev_interp_remainder_ball_two_rpow_le`,
    `exists_counterexample_mazya_interp_remainder_ball_literal`.
  * Section 4, Corollary / Equation `(4.11)`:
    `mazya_type_sobolev_interp_le`.

## Formalization notes

* **Section 4, Corollary 4.1 (Equation `(4.10)` in `arXiv:2108.04522v1`,
  `main.tex` lines 613--622)**: Equation `(4.10)` is derived by applying the Maz'ya--Sobolev
  interpolation inequality `(4.1)` to `ψ = (x_{n-1}^2 + x_n^2)^{1/(2p)} φ` inside Equation `(4.8)`.
  Because `|ψ|^{p*(s)} = (x_{n-1}^2 + x_n^2)^{p*(s)/(2p)} |φ|^{p*(s)}`, back-substituting `ψ`
  multiplies `(x_{n-1}^2 + x_n^2)^{-s/(2p)}` by `(x_{n-1}^2 + x_n^2)^{p*(s)/(2p)}`, yielding
  `(x_{n-1}^2 + x_n^2)^{(p*(s) - s)/(2p)}` in the numerator (with denominator `(2^{p-1} - 1) R`
  from `(4.8)`, hence a fortiori `(2^p - 1) R`). In the printed Equation `(4.10)`, this
  `(x_{n-1}^2 + x_n^2)^{p*(s)/(2p)}` factor is omitted, leaving `(x_{n-1}^2 + x_n^2)^{s/(2p)}` in
  the denominator and breaking scaling homogeneity under `x ↦ R x`: at `n = 3`, `p = 2`, `s = 0`,
  the left-hand gradient integral of `φ_R(x) = φ_0(R⁻¹ x)` scales as `R^2` whereas the literal
  second right-hand term scales as `R`, violating the literal inequality as `R → 0⁺`
  (`exists_counterexample_mazya_interp_remainder_ball_literal`). Both the sharp `(2^{p-1} - 1) R`
  form (`mazya_sobolev_interp_remainder_ball_le`) and the `(2^p - 1) R` form
  (`mazya_sobolev_interp_remainder_ball_two_rpow_le`) of the back-substituted inequality are proved.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_04522

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Upper-half-space monomial weight, integrability, and Hölder helpers -/

private lemma lt_halfSpaceDim {n : ℕ} (hn : 2 ≤ n) (p : ℝ) : p < (n : ℝ) + p - 1 := by
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private def halfSpaceExpVec (n : ℕ) (p : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 = n - 1 then p - 1 else 0

private lemma halfSpaceExpVec_nonneg {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (i : Fin n) :
    0 ≤ halfSpaceExpVec n p i := by
  dsimp [halfSpaceExpVec]
  split_ifs <;> linarith

private lemma upperHalfSpace_le_monomialDomain_halfSpaceExpVec (n : ℕ) [NeZero n] (p : ℝ) :
    upperHalfSpace n ≤ monomialDomain (halfSpaceExpVec n p) := by
  intro x hx
  rw [mem_upperHalfSpace_iff] at hx
  rw [mem_monomialDomain_iff]
  intro i hi
  dsimp [halfSpaceExpVec] at hi
  by_cases hval : i.1 = n - 1
  · have hi_eq : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := Fin.ext hval
    rwa [hi_eq]
  · simp [hval] at hi

private lemma monomialWeight_halfSpaceExpVec_eq {n : ℕ} [NeZero n] (p : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    monomialWeight (halfSpaceExpVec n p) x =
      x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ^ (p - 1) := by
  have hx_pos : 0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
    (mem_upperHalfSpace_iff x).mp hx
  rw [monomialWeight_apply]
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  rw [Finset.prod_eq_single iLast]
  · dsimp [halfSpaceExpVec, iLast]
    split_ifs with h
    · rw [abs_of_pos hx_pos]
    · exact absurd rfl h
  · intro j _ hj
    have hjv : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
    dsimp [halfSpaceExpVec]
    simp [hjv]
  · intro h
    exact (h (Finset.mem_univ iLast)).elim

private lemma contDiffOn_proj_last_rpow {n : ℕ} [NeZero n] (α : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ^ α) (upperHalfSpace n) := by
  intro x hx
  have hx_pos : 0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
    (mem_upperHalfSpace_iff x).mp hx
  exact (((EuclideanSpace.proj (𝕜 := ℝ)
    (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n)).contDiff.contDiffAt
    (n := (⊤ : ℕ∞))).rpow_const_of_ne hx_pos.ne').contDiffWithinAt

private lemma continuousOn_proj_last_rpow {n : ℕ} [NeZero n] (α : ℝ) :
    ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ^ α) (upperHalfSpace n) :=
  (contDiffOn_proj_last_rpow α).continuousOn

private lemma continuousOn_lastTwoSqSum_rpow {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : ℝ) :
    ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦ lastTwoSqSum hn x ^ α) (upperHalfSpace n) := by
  intro x hx
  exact ((((contDiff_lastTwoSqSum hn).contDiffAt (n := (⊤ : ℕ∞))).rpow_const_of_ne
    (lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx).ne').continuousAt).continuousWithinAt

private lemma integrableOn_mul_abs_rpow_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContinuousOn w Ω) {r : ℝ} (hr : 0 < r) (φ : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun x ↦ w x * |φ x| ^ r) Ω := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := tsupport (φ : E → ℝ)
  let g : E → ℝ := fun x ↦ w x * |φ x| ^ r
  have hg_cont : ContinuousOn g K :=
    (hw.mono φ.tsupport_subset).mul
      ((φ.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hr.le).continuousOn)
  have hgK : IntegrableOn g K := hg_cont.integrableOn_compact φ.hasCompactSupport
  rw [← integrable_indicator_iff (isClosed_tsupport _).measurableSet] at hgK
  rw [← integrable_indicator_iff Ω.isOpen.measurableSet]
  refine hgK.congr (.of_forall fun x ↦ ?_)
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, indicator_of_mem (φ.tsupport_subset hxK)]
  · rw [indicator_of_notMem hxK]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ]
      simp [image_eq_zero_of_notMem_tsupport hxK, Real.zero_rpow hr.ne']
    · rw [indicator_of_notMem hxΩ]

private lemma integrableOn_mul_norm_gradient_rpow_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContinuousOn w Ω) {p : ℝ} (hp : 0 < p) (φ : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun x ↦ w x * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) Ω := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := tsupport (φ : E → ℝ)
  let g : E → ℝ := fun x ↦ w x * ‖∇ (φ : E → ℝ) x‖ ^ p
  have hgrad_cont : Continuous (fun x : E ↦ ∇ (φ : E → ℝ) x) :=
    (φ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_gradient one_ne_zero
  have hg_cont : ContinuousOn g K :=
    (hw.mono φ.tsupport_subset).mul
      ((hgrad_cont.norm.rpow_const fun _ ↦ Or.inr hp.le).continuousOn)
  have hgK : IntegrableOn g K := hg_cont.integrableOn_compact φ.hasCompactSupport
  rw [← integrable_indicator_iff (isClosed_tsupport _).measurableSet] at hgK
  rw [← integrable_indicator_iff Ω.isOpen.measurableSet]
  refine hgK.congr (.of_forall fun x ↦ ?_)
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, indicator_of_mem (φ.tsupport_subset hxK)]
  · rw [indicator_of_notMem hxK]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ]
      simp [TauCeti.gradient_of_notMem_tsupport hxK, Real.zero_rpow hp.ne']
    · rw [indicator_of_notMem hxΩ]

private lemma halfSpace_sobolev_subdomain_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n) (φ : 𝓓(Ω, ℝ)) :
    let D := (n : ℝ) + p - 1
    let p0Star := monomialConjugate D p
    halfSpaceSobolevConst n p *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p0Star) ^ (1 / p0Star) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ^ (1 / p) := by
  intro D p0Star
  have hn1 : 1 ≤ n := by omega
  have hA : ∀ i : Fin n, 0 ≤ halfSpaceExpVec n p i := halfSpaceExpVec_nonneg hp.le
  have hDim : monomialDim (halfSpaceExpVec n p) = D := monomialDim_last_sub_one hn1 p
  have hpD : p < monomialDim (halfSpaceExpVec n p) := by
    rw [hDim]
    have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hΩ_mono : Ω ≤ monomialDomain (halfSpaceExpVec n p) :=
    hΩ.trans (upperHalfSpace_le_monomialDomain_halfSpaceExpVec n p)
  have hcab := cabre_ros_oton_sobolev_subdomain hn1 hA hp hpD hΩ_mono φ
  dsimp only at hcab
  have hS_eq : monomialSobolevConst (halfSpaceExpVec n p) p = halfSpaceSobolevConst n p :=
    (halfSpaceSobolevConst_def n p).symm
  rw [hDim, hS_eq] at hcab
  have hval : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        monomialWeight (halfSpaceExpVec n p) x * |φ x| ^ p0Star =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p0Star :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
      rw [monomialWeight_halfSpaceExpVec_eq p (hΩ hx)]
  have hgrad : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        monomialWeight (halfSpaceExpVec n p) x *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
      rw [monomialWeight_halfSpaceExpVec_eq p (hΩ hx)]
  rwa [hval, hgrad] at hcab

private lemma setIntegral_rpow_mul_rpow_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (hs : MeasurableSet s) {F G H : E → ℝ}
    (hF_int : IntegrableOn F s μ) (hG_int : IntegrableOn G s μ)
    (hF_nn : ∀ x ∈ s, 0 ≤ F x) (hG_nn : ∀ x ∈ s, 0 ≤ G x)
    {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hsum : θ + η = 1)
    (hH_eq : ∀ x ∈ s, H x = F x ^ θ * G x ^ η) :
    ∫ x in s, H x ∂μ ≤ (∫ x in s, F x ∂μ) ^ θ * (∫ x in s, G x ∂μ) ^ η := by
  have hH_congr : ∫ x in s, H x ∂μ = ∫ x in s, F x ^ θ * G x ^ η ∂μ :=
    setIntegral_congr_fun hs hH_eq
  rw [hH_congr]
  let ν := μ.restrict s
  have hF_ae : 0 ≤ᵐ[ν] F := ae_restrict_of_forall_mem hs hF_nn
  have hG_ae : 0 ≤ᵐ[ν] G := ae_restrict_of_forall_mem hs hG_nn
  have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (F x)) ν :=
    hF_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (G x)) ν :=
    hG_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlin := ENNReal.lintegral_mul_norm_pow_le hf_meas hg_meas hθ hη hsum
  have hlhs_lin : ∫⁻ x, ENNReal.ofReal (F x) ^ θ * ENNReal.ofReal (G x) ^ η ∂ν =
      ∫⁻ x, ENNReal.ofReal (F x ^ θ * G x ^ η) ∂ν := by
    refine lintegral_congr_ae (ae_restrict_of_forall_mem hs fun x hx ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_rpow_of_nonneg (hF_nn x hx) hθ,
      ENNReal.ofReal_rpow_of_nonneg (hG_nn x hx) hη,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hF_nn x hx) θ)]
  rw [hlhs_lin, ← ofReal_integral_eq_lintegral_ofReal hF_int hF_ae,
    ← ofReal_integral_eq_lintegral_ofReal hG_int hG_ae] at hlin
  have hF_int_nn : 0 ≤ ∫ x in s, F x ∂μ := setIntegral_nonneg hs hF_nn
  have hG_int_nn : 0 ≤ ∫ x in s, G x ∂μ := setIntegral_nonneg hs hG_nn
  rw [ENNReal.ofReal_rpow_of_nonneg hF_int_nn hθ,
    ENNReal.ofReal_rpow_of_nonneg hG_int_nn hη,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hF_int_nn θ)] at hlin
  have hprod_int : Integrable (fun x ↦ F x ^ θ * G x ^ η) ν := by
    refine ⟨((hF_int.aestronglyMeasurable.aemeasurable.pow_const θ).mul
      (hG_int.aestronglyMeasurable.aemeasurable.pow_const η)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : ∫⁻ x, ‖F x ^ θ * G x ^ η‖ₑ ∂ν =
        ∫⁻ x, ENNReal.ofReal (F x ^ θ * G x ^ η) ∂ν := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem hs fun x hx ↦ ?_)
      dsimp only
      have hnn : 0 ≤ F x ^ θ * G x ^ η :=
        mul_nonneg (Real.rpow_nonneg (hF_nn x hx) θ) (Real.rpow_nonneg (hG_nn x hx) η)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    rw [henorm]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hprod_ae : 0 ≤ᵐ[ν] fun x ↦ F x ^ θ * G x ^ η :=
    ae_restrict_of_forall_mem hs fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (hF_nn x hx) θ) (Real.rpow_nonneg (hG_nn x hx) η)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_ae] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hF_int_nn θ) (Real.rpow_nonneg hG_int_nn η))).mp hlin

private lemma holder_sobolev_algebra_le {D p s S M I_maz I_sob I_interp I_grad : ℝ}
    (hp : 1 < p) (hpD : p < D) (hs0 : 0 ≤ s) (hsp : s ≤ p) (hS : 0 < S) (hM : 0 < M)
    (hImaz_nn : 0 ≤ I_maz) (hIsob_nn : 0 ≤ I_sob) (hIinterp_nn : 0 ≤ I_interp)
    (hIgrad_nn : 0 ≤ I_grad)
    (hmaz : I_maz ≤ M ^ p * I_grad)
    (hsob : S * I_sob ^ (1 / monomialConjugate D p) ≤ I_grad ^ (1 / p))
    (hholder : I_interp ≤ I_maz ^ (s / p) * I_sob ^ ((p - s) / p)) :
    let pStar := monomialInterpExp D p s
    (S ^ (D * (p - s) / (p * (D - s))) / M ^ (s / pStar)) * I_interp ^ (1 / pStar) ≤
      I_grad ^ (1 / p) := by
  intro pStar
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hDp : 0 < D - p := sub_pos.mpr hpD
  have hsD : s < D := hsp.trans_lt hpD
  have hDs : 0 < D - s := sub_pos.mpr hsD
  have hp0Star_pos : 0 < monomialConjugate D p := monomialConjugate_pos hp0 hpD
  have hpStar_pos : 0 < pStar := monomialInterpExp_pos hp0 hpD hsD
  let θ := s / p
  let η := (p - s) / p
  have hθ : 0 ≤ θ := div_nonneg hs0 hp0.le
  have hη : 0 ≤ η := div_nonneg (sub_nonneg.mpr hsp) hp0.le
  have h1 : I_maz ^ θ ≤ M ^ s * I_grad ^ θ := by
    calc I_maz ^ θ
        ≤ (M ^ p * I_grad) ^ θ := Real.rpow_le_rpow hImaz_nn hmaz hθ
      _ = (M ^ p) ^ θ * I_grad ^ θ := Real.mul_rpow (Real.rpow_nonneg hM.le p) hIgrad_nn
      _ = M ^ s * I_grad ^ θ := by
        rw [← Real.rpow_mul hM.le, show p * θ = s by dsimp only [θ]; field_simp]
  let q := monomialConjugate D p * η
  have hq : 0 ≤ q := mul_nonneg hp0Star_pos.le hη
  have h2 : S ^ q * I_sob ^ η ≤ I_grad ^ (q / p) := by
    calc S ^ q * I_sob ^ η
        = S ^ q * (I_sob ^ (1 / monomialConjugate D p)) ^ q := by
          rw [← Real.rpow_mul hIsob_nn,
            show (1 / monomialConjugate D p) * q = η by
              dsimp only [q]; rw [one_div, inv_mul_cancel_left₀ hp0Star_pos.ne']]
      _ = (S * I_sob ^ (1 / monomialConjugate D p)) ^ q :=
          (Real.mul_rpow hS.le (Real.rpow_nonneg hIsob_nn _)).symm
      _ ≤ (I_grad ^ (1 / p)) ^ q :=
          Real.rpow_le_rpow (mul_nonneg hS.le (Real.rpow_nonneg hIsob_nn _)) hsob hq
      _ = I_grad ^ (q / p) := by
          rw [← Real.rpow_mul hIgrad_nn, one_div_mul_eq_div]
  have hexp_sum : θ + q / p = pStar / p := by
    dsimp only [θ, q, η, pStar]
    rw [monomialConjugate_def, monomialInterpExp_def]
    have hp_ne : p ≠ 0 := hp0.ne'
    have hDp_ne : D - p ≠ 0 := hDp.ne'
    field_simp
    ring
  have h3 : S ^ q * I_interp ≤ M ^ s * I_grad ^ (pStar / p) := by
    calc S ^ q * I_interp
        ≤ S ^ q * (I_maz ^ θ * I_sob ^ η) :=
          mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hS.le q)
      _ = I_maz ^ θ * (S ^ q * I_sob ^ η) := by ring
      _ ≤ (M ^ s * I_grad ^ θ) * I_grad ^ (q / p) :=
          mul_le_mul h1 h2 (mul_nonneg (Real.rpow_nonneg hS.le q) (Real.rpow_nonneg hIsob_nn η))
            (mul_nonneg (Real.rpow_nonneg hM.le s) (Real.rpow_nonneg hIgrad_nn θ))
      _ = M ^ s * (I_grad ^ θ * I_grad ^ (q / p)) := by ring
      _ = M ^ s * I_grad ^ (θ + q / p) := by
          rw [← Real.rpow_add_of_nonneg hIgrad_nn hθ (div_nonneg hq hp0.le)]
      _ = M ^ s * I_grad ^ (pStar / p) := by rw [hexp_sum]
  have h4 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hS.le q) hIinterp_nn) h3
    (one_div_nonneg.mpr hpStar_pos.le)
  have hq_div : q * (1 / pStar) = D * (p - s) / (p * (D - s)) := by
    dsimp only [q, η, pStar]
    rw [monomialConjugate_def, monomialInterpExp_def]
    have hp_ne : p ≠ 0 := hp0.ne'
    have hDp_ne : D - p ≠ 0 := hDp.ne'
    have hDs_ne : D - s ≠ 0 := hDs.ne'
    field_simp
  rw [Real.mul_rpow (Real.rpow_nonneg hS.le q) hIinterp_nn, ← Real.rpow_mul hS.le, hq_div,
    Real.mul_rpow (Real.rpow_nonneg hM.le s) (Real.rpow_nonneg hIgrad_nn _),
    ← Real.rpow_mul hM.le, ← Real.rpow_mul hIgrad_nn, mul_one_div s pStar,
    show (pStar / p) * (1 / pStar) = 1 / p by
      have := hpStar_pos.ne'; have := hp0.ne'; field_simp] at h4
  rw [div_mul_eq_mul_div, div_le_iff₀' (Real.rpow_pos_of_pos hM _)]
  linarith

/-! ### 2. Weighted Maz'ya--Sobolev interpolation inequality -/

/-- Weighted Maz'ya--Sobolev interpolation inequality on open subsets `Ω ≤ upperHalfSpace n` for
`2 ≤ n`, `1 < p`, and `0 ≤ s ≤ p`: with `D = n + p - 1` and `p* = monomialInterpExp D p s`, the
weighted `L^{p*}` norm of `φ ∈ 𝓓(Ω, ℝ)` with weight
`x_n ^ ((p - 1) * (p - s) / p) / (x_{n-1}^2 + x_n^2) ^ (s / (2 * p))` is controlled by the
`x_n ^ (p - 1)`-weighted `L^p` gradient norm of `φ`. -/
theorem mazya_sobolev_interp_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p s : ℝ} (hp : 1 < p)
    (hs0 : 0 ≤ s) (hsp : s ≤ p) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ upperHalfSpace n) (φ : 𝓓(Ω, ℝ)) :
    (halfSpaceSobolevConst n p ^ (((n : ℝ) + p - 1) * (p - s) / (p * ((n : ℝ) + p - 1 - s))) /
        (2 * p) ^ (s / monomialInterpExp ((n : ℝ) + p - 1) p s)) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) /
            lastTwoSqSum hn x ^ (s / (2 * p))) *
            |φ x| ^ monomialInterpExp ((n : ℝ) + p - 1) p s) ^
          (1 / monomialInterpExp ((n : ℝ) + p - 1) p s) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ^ (1 / p) := by
  let D : ℝ := (n : ℝ) + p - 1
  let pStar : ℝ := monomialInterpExp D p s
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpD : p < D := by
    have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [D]; linarith
  have hsD : s < D := hsp.trans_lt hpD
  let p0Star := monomialConjugate D p
  have hp0Star_pos : 0 < p0Star := monomialConjugate_pos hp0 hpD
  let F : E → ℝ := fun x ↦ |φ x| ^ p / Real.sqrt (lastTwoSqSum hn x)
  let G : E → ℝ := fun x ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p0Star
  let H : E → ℝ := fun x ↦
    (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) / lastTwoSqSum hn x ^ (s / (2 * p))) *
      |φ x| ^ pStar
  have hF_int : IntegrableOn F Ω :=
    (integrable_abs_rpow_div_sqrt_lastTwoSqSum hn hp (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport).integrableOn
  have hG_int : IntegrableOn G Ω :=
    integrableOn_mul_abs_rpow_of_continuousOn
      ((continuousOn_proj_last_rpow (p - 1)).mono hΩ) hp0Star_pos φ
  have hF_nn : ∀ x ∈ (Ω : Set E), 0 ≤ F x := fun x _ ↦ by dsimp [F]; positivity
  have hG_nn : ∀ x ∈ (Ω : Set E), 0 ≤ G x := fun x hx ↦ by
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
    dsimp [G]; positivity
  have hH_nn : ∀ x ∈ (Ω : Set E), 0 ≤ H x := fun x hx ↦ by
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
    have hρ_nn : 0 ≤ lastTwoSqSum hn x := lastTwoSqSum_nonneg hn x
    dsimp [H]; positivity
  let θ := s / p
  let η := (p - s) / p
  have hθ : 0 ≤ θ := div_nonneg hs0 hp0.le
  have hη : 0 ≤ η := div_nonneg (sub_nonneg.mpr hsp) hp0.le
  have hsum : θ + η = 1 := by dsimp [θ, η]; have := hp0.ne'; field_simp; ring
  have hH_eq : ∀ x ∈ (Ω : Set E), H x = F x ^ θ * G x ^ η := by
    intro x hx
    have hx_uhs : x ∈ upperHalfSpace n := hΩ hx
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp hx_uhs
    have hρ_pos : 0 < lastTwoSqSum hn x := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx_uhs
    dsimp only [F, G, H]
    rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (abs_nonneg (φ x)), ← Real.rpow_mul hρ_pos.le,
      ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul (abs_nonneg (φ x))]
    have he1 : p * θ = s := by dsimp only [θ]; have := hp0.ne'; field_simp
    have he2 : (1 / 2 : ℝ) * θ = s / (2 * p) := by dsimp only [θ]; ring
    have he3 : (p - 1) * η = (p - 1) * (p - s) / p := by dsimp only [η]; ring
    have he4 : s + p0Star * η = pStar := by
      dsimp only [p0Star, η, pStar]
      rw [monomialConjugate_def, monomialInterpExp_def]
      have := hp0.ne'; have : D - p ≠ 0 := (sub_pos.mpr hpD).ne'
      field_simp; ring
    rw [he1, he2, he3]
    exact (calc (|φ x| ^ s / lastTwoSqSum hn x ^ (s / (2 * p))) *
          (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) * |φ x| ^ (p0Star * η))
        = (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) / lastTwoSqSum hn x ^ (s / (2 * p))) *
            (|φ x| ^ s * |φ x| ^ (p0Star * η)) := by ring
      _ = (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) / lastTwoSqSum hn x ^ (s / (2 * p))) *
            |φ x| ^ pStar := by
          rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hs0
            (mul_nonneg hp0Star_pos.le hη), he4]).symm
  have hholder := setIntegral_rpow_mul_rpow_le Ω.isOpen.measurableSet hF_int hG_int hF_nn hG_nn
    hθ hη hsum hH_eq
  have hmaz_raw := mazya_inequality_testFunction hn hp φ
  have hmaz_rhs : ∫ x in (Ω : Set E),
        |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ (φ : E → ℝ) x‖ ^ p =
      ∫ x in (Ω : Set E), x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : E → ℝ) x‖ ^ p :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
      have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
      rw [abs_of_pos hx_pos]
  rw [hmaz_rhs, one_div_mul_eq_div, div_le_iff₀' (by positivity)] at hmaz_raw
  have hsob := halfSpace_sobolev_subdomain_le hn hp hΩ φ
  have hgrad_nn : 0 ≤ ∫ x in (Ω : Set E),
      x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : E → ℝ) x‖ ^ p :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ by
      have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
      positivity
  exact holder_sobolev_algebra_le hp hpD hs0 hsp (halfSpaceSobolevConst_pos hn hp) (by positivity)
    (setIntegral_nonneg Ω.isOpen.measurableSet hF_nn)
    (setIntegral_nonneg Ω.isOpen.measurableSet hG_nn)
    (setIntegral_nonneg Ω.isOpen.measurableSet hH_nn)
    hgrad_nn hmaz_raw hsob hholder

/-- Upper-half-space integral form of `mazya_sobolev_interp_le` (`2 ≤ n`, `1 < p`, `0 ≤ s ≤ p`),
writing both integrals over `upperHalfSpace n` for any test function `φ ∈ 𝓓(Ω, ℝ)` supported in
`Ω ≤ upperHalfSpace n`. -/
theorem mazya_sobolev_interp_upperHalfSpace_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p s : ℝ}
    (hp : 1 < p) (hs0 : 0 ≤ s) (hsp : s ≤ p) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ upperHalfSpace n) (φ : 𝓓(Ω, ℝ)) :
    let D := (n : ℝ) + p - 1
    let pStar := monomialInterpExp D p s
    (halfSpaceSobolevConst n p ^ (D * (p - s) / (p * (D - s))) / (2 * p) ^ (s / pStar)) *
        (∫ x in (upperHalfSpace n : Set (EuclideanSpace ℝ (Fin n))),
          (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) /
            lastTwoSqSum hn x ^ (s / (2 * p))) * |φ x| ^ pStar) ^ (1 / pStar) ≤
      (∫ x in (upperHalfSpace n : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ^ (1 / p) := by
  intro D pStar
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpD : p < D := by
    have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [D]; linarith
  have hpStar_pos : 0 < pStar := monomialInterpExp_pos hp0 hpD (hsp.trans_lt hpD)
  have hmain := mazya_sobolev_interp_le hn hp hs0 hsp hΩ φ
  dsimp only at hmain
  have hlhs : ∫ x in (upperHalfSpace n : Set E),
        (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) /
          lastTwoSqSum hn x ^ (s / (2 * p))) * |φ x| ^ pStar =
      ∫ x in (Ω : Set E),
        (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) /
          lastTwoSqSum hn x ^ (s / (2 * p))) * |φ x| ^ pStar := by
    rw [← integral_indicator (upperHalfSpace n).isOpen.measurableSet,
      ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, indicator_of_mem (hΩ hxΩ)]
    · have hnot : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hxΩ (φ.tsupport_subset h)
      simp [hxΩ, image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hpStar_pos.ne']
  have hrhs : ∫ x in (upperHalfSpace n : Set E),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : E → ℝ) x‖ ^ p =
      ∫ x in (Ω : Set E),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : E → ℝ) x‖ ^ p := by
    rw [← integral_indicator (upperHalfSpace n).isOpen.measurableSet,
      ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, indicator_of_mem (hΩ hxΩ)]
    · have hnot : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hxΩ (φ.tsupport_subset h)
      simp [hxΩ, TauCeti.gradient_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne']
  rwa [hlhs, hrhs]

/-! ### 3. Superquadratic Maz'ya-type inequality and critical Sobolev remainder on balls -/

/-- Superquadratic Maz'ya-type inequality (`2 ≤ n`, `2 ≤ p`) on any open subset
`Ω ≤ upperHalfSpace n`: for every test function `φ ∈ 𝓓(Ω, ℝ)`,
`(1 / p ^ p) * ∫_Ω x_n ^ (p - 1) / (x_{n-1}^2 + x_n^2) ^ (p / 2) * |φ| ^ p ≤
  ∫_Ω x_n ^ (p - 1) * ‖∇ φ‖ ^ p`. -/
theorem mazya_type_upperHalfSpace_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n) (φ : 𝓓(Ω, ℝ)) :
    (1 / p ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hrem := mazya_gradient_remainder_le hn hp hΩ φ
  have htwo : 0 ≤ (1 / ((2 : ℝ) ^ (p - 1) - 1)) := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := by
      have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using h0
    exact div_nonneg zero_le_one (by linarith)
  have hint_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
        ‖∇ (halfSpaceTestMul hn hΩ p φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ by
      have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
      have hρ_nn : 0 ≤ lastTwoSqSum hn x := lastTwoSqSum_nonneg hn x
      positivity
  have hterm_nn : 0 ≤ (1 / ((2 : ℝ) ^ (p - 1) - 1)) *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
          ‖∇ (halfSpaceTestMul hn hΩ p φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p :=
    mul_nonneg htwo hint_nn
  linarith

private lemma mazya_gradient_remainder_ball_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p R : ℝ}
    (hp : 2 ≤ p) (hR : 0 < R) (φ : 𝓓(halfSpaceBall n R, ℝ)) :
    let hΩ := halfSpaceBall_le_upperHalfSpace n R
    ((1 / p ^ p) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
      ((1 / (((2 : ℝ) ^ (p - 1) - 1) * R)) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) *
            ‖∇ (halfSpaceTestMul hn hΩ p φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ≤
      ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  intro hΩ
  let E := EuclideanSpace ℝ (Fin n)
  let ψ : 𝓓(halfSpaceBall n R, ℝ) := halfSpaceTestMul hn hΩ p φ
  have hp0 : 0 < p := by linarith
  have hrem := mazya_gradient_remainder_le hn hp hΩ φ
  have hw1 : ContinuousOn (fun x : E ↦ (1 / R) * x ⟨n - 1, by omega⟩ ^ (p - 1))
      (halfSpaceBall n R) :=
    continuousOn_const.mul ((continuousOn_proj_last_rpow (p - 1)).mono hΩ)
  have hw2 : ContinuousOn
      (fun x : E ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ))
      (halfSpaceBall n R) :=
    ((continuousOn_proj_last_rpow (p - 1)).mul
      (continuousOn_lastTwoSqSum_rpow hn (-1 / 2 : ℝ))).mono hΩ
  have hint1 : IntegrableOn
      (fun x : E ↦ ((1 / R) * x ⟨n - 1, by omega⟩ ^ (p - 1)) * ‖∇ (ψ : E → ℝ) x‖ ^ p)
      (halfSpaceBall n R) :=
    integrableOn_mul_norm_gradient_rpow_of_continuousOn hw1 hp0 ψ
  have hint2 : IntegrableOn
      (fun x : E ↦
        (x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ)) *
          ‖∇ (ψ : E → ℝ) x‖ ^ p) (halfSpaceBall n R) :=
    integrableOn_mul_norm_gradient_rpow_of_continuousOn hw2 hp0 ψ
  have hmono : ∫ x in (halfSpaceBall n R : Set E),
        ((1 / R) * x ⟨n - 1, by omega⟩ ^ (p - 1)) * ‖∇ (ψ : E → ℝ) x‖ ^ p ≤
      ∫ x in (halfSpaceBall n R : Set E),
        (x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ)) *
          ‖∇ (ψ : E → ℝ) x‖ ^ p := by
    refine setIntegral_mono_on hint1 hint2 (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ ?_
    have hx_ball := (mem_halfSpaceBall_iff x).mp hx
    have hx_uhs : x ∈ upperHalfSpace n := hΩ hx
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := hx_ball.2
    have hρ_pos : 0 < lastTwoSqSum hn x := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx_uhs
    have hρ_le : lastTwoSqSum hn x ≤ R ^ 2 :=
      (lastTwoSqSum_le_norm_sq hn x).trans
        (pow_le_pow_left₀ (norm_nonneg x) hx_ball.1.le 2)
    have hsqrt_le : Real.sqrt (lastTwoSqSum hn x) ≤ R := by
      calc Real.sqrt (lastTwoSqSum hn x)
          ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hρ_le
        _ = R := Real.sqrt_sq hR.le
    have hinv_le : 1 / R ≤ lastTwoSqSum hn x ^ (-1 / 2 : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt (lastTwoSqSum hn x) := Real.sqrt_pos.mpr hρ_pos
      calc 1 / R
          ≤ 1 / Real.sqrt (lastTwoSqSum hn x) := one_div_le_one_div_of_le hsqrt_pos hsqrt_le
        _ = (lastTwoSqSum hn x ^ (1 / 2 : ℝ))⁻¹ := by rw [one_div, Real.sqrt_eq_rpow]
        _ = lastTwoSqSum hn x ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_neg hρ_pos.le, show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring]
    calc ((1 / R) * x ⟨n - 1, by omega⟩ ^ (p - 1)) * ‖∇ (ψ : E → ℝ) x‖ ^ p
        = (1 / R) * (x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ ^ p) := by ring
      _ ≤ lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
            (x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ ^ p) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ)) *
            ‖∇ (ψ : E → ℝ) x‖ ^ p := by ring
  have hpull : ∫ x in (halfSpaceBall n R : Set E),
        ((1 / R) * x ⟨n - 1, by omega⟩ ^ (p - 1)) * ‖∇ (ψ : E → ℝ) x‖ ^ p =
      (1 / R) * ∫ x in (halfSpaceBall n R : Set E),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ ^ p := by
    simp_rw [mul_assoc (1 / R)]
    exact integral_const_mul (1 / R) _
  rw [hpull] at hmono
  have htwo_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := by
    have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at h0
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg zero_le_one htwo_pos.le)
  have hconst : (1 / ((2 : ℝ) ^ (p - 1) - 1)) * ((1 / R) *
      ∫ x in (halfSpaceBall n R : Set E),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ ^ p) =
      (1 / (((2 : ℝ) ^ (p - 1) - 1) * R)) *
        ∫ x in (halfSpaceBall n R : Set E),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ ^ p := by
    have := htwo_pos.ne'; have := hR.ne'; field_simp
  rw [hconst] at hmul
  linarith

/-- Superquadratic Maz'ya-type inequality on `halfSpaceBall n R` (`2 ≤ n`, `2 ≤ p`, `0 < R`)
improved by a critical Cabré--Ros-Oton weighted Sobolev remainder term with sharp constant
`halfSpaceSobolevConst n p ^ p / ((2 ^ (p - 1) - 1) * R)`. -/
theorem mazya_sobolev_remainder_ball_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p R : ℝ}
    (hp : 2 ≤ p) (hR : 0 < R) (φ : 𝓓(halfSpaceBall n R, ℝ)) :
    let D := (n : ℝ) + p - 1
    ((1 / p ^ p) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
      ((halfSpaceSobolevConst n p ^ p / (((2 : ℝ) ^ (p - 1) - 1) * R)) *
        (∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (D / (2 * (D - p))) *
            |φ x| ^ (D * p / (D - p))) ^ ((D - p) / D)) ≤
      ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  intro D
  let E := EuclideanSpace ℝ (Fin n)
  let hΩ := halfSpaceBall_le_upperHalfSpace n R
  let ψ : 𝓓(halfSpaceBall n R, ℝ) := halfSpaceTestMul hn hΩ p φ
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpD : p < D := lt_halfSpaceDim hn p
  have hDp : 0 < D - p := sub_pos.mpr hpD
  have hD_pos : 0 < D := by linarith
  have hball := mazya_gradient_remainder_ball_le hn hp hR φ
  dsimp only at hball
  have hsob := halfSpace_sobolev_subdomain_le hn hp1 hΩ ψ
  dsimp only at hsob
  have hS_pos : 0 < halfSpaceSobolevConst n p := halfSpaceSobolevConst_pos hn hp1
  have hval_nn : 0 ≤ ∫ x in (halfSpaceBall n R : Set E),
      x ⟨n - 1, by omega⟩ ^ (p - 1) * |ψ x| ^ monomialConjugate D p :=
    setIntegral_nonneg (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ by
      have hx_pos : 0 < x ⟨n - 1, by omega⟩ := ((mem_halfSpaceBall_iff x).mp hx).2
      positivity
  have hgrad_nn : 0 ≤ ∫ x in (halfSpaceBall n R : Set E),
      x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ ^ p :=
    setIntegral_nonneg (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ by
      have hx_pos : 0 < x ⟨n - 1, by omega⟩ := ((mem_halfSpaceBall_iff x).mp hx).2
      positivity
  have hsob_pow := Real.rpow_le_rpow
    (mul_nonneg hS_pos.le (Real.rpow_nonneg hval_nn _)) hsob hp0.le
  rw [Real.mul_rpow hS_pos.le (Real.rpow_nonneg hval_nn _),
    ← Real.rpow_mul hval_nn, ← Real.rpow_mul hgrad_nn,
    one_div_mul_cancel hp0.ne', Real.rpow_one] at hsob_pow
  have hexp : (1 / monomialConjugate D p) * p = (D - p) / D := by
    rw [monomialConjugate_def]
    have := hp0.ne'; have := hD_pos.ne'; have := hDp.ne'
    field_simp
  rw [hexp] at hsob_pow
  have hsub_eq : ∫ x in (halfSpaceBall n R : Set E),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * |ψ x| ^ monomialConjugate D p =
      ∫ x in (halfSpaceBall n R : Set E),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (D / (2 * (D - p))) *
          |φ x| ^ (D * p / (D - p)) := by
    refine setIntegral_congr_fun (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ ?_
    have hx_uhs : x ∈ upperHalfSpace n := hΩ hx
    have hρ_pos : 0 < lastTwoSqSum hn x := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx_uhs
    rw [monomialConjugate_def, halfSpaceTestMul_apply hn hΩ p φ hx_uhs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hρ_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg hρ_pos.le _) (abs_nonneg (φ x)),
      ← Real.rpow_mul hρ_pos.le,
      show (1 / (2 * p)) * (D * p / (D - p)) = D / (2 * (D - p)) by
        have := hp0.ne'; have := hDp.ne'; field_simp]
    ring
  rw [hsub_eq] at hsob_pow
  have htwo_pos : 0 < ((2 : ℝ) ^ (p - 1) - 1) * R := by
    have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at h0
    exact mul_pos (by linarith) hR
  have hmul := mul_le_mul_of_nonneg_left hsob_pow (div_nonneg zero_le_one htwo_pos.le)
  rw [← mul_assoc, one_div_mul_eq_div] at hmul
  linarith

/-! ### 4. Interpolated Maz'ya--Sobolev remainder on balls and scaling counterexample -/

/-- Superquadratic Maz'ya-type inequality on `halfSpaceBall n R` (`2 ≤ n`, `2 ≤ p`, `0 ≤ s ≤ p`,
`0 < R`) with an interpolated weighted Maz'ya--Sobolev remainder term obtained by applying
`mazya_sobolev_interp_le` to `halfSpaceTestMul`: the remainder integrand carries the
back-substituted weight `x_n ^ ((p - 1) * (p - s) / p) * (x_{n-1}^2 + x_n^2) ^ ((p* - s) / (2 * p))`
with sharp denominator `(2 ^ (p - 1) - 1) * R`. -/
theorem mazya_sobolev_interp_remainder_ball_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p s R : ℝ}
    (hp : 2 ≤ p) (hs0 : 0 ≤ s) (hsp : s ≤ p) (hR : 0 < R) (φ : 𝓓(halfSpaceBall n R, ℝ)) :
    let D := (n : ℝ) + p - 1
    let pStar := monomialInterpExp D p s
    let C := halfSpaceSobolevConst n p ^ (D * (p - s) / (p * (D - s))) / (2 * p) ^ (s / pStar)
    ((1 / p ^ p) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
      ((C ^ p / (((2 : ℝ) ^ (p - 1) - 1) * R)) *
        (∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) *
            lastTwoSqSum hn x ^ ((pStar - s) / (2 * p))) * |φ x| ^ pStar) ^ (p / pStar)) ≤
      ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  intro D pStar C
  let E := EuclideanSpace ℝ (Fin n)
  let hΩ := halfSpaceBall_le_upperHalfSpace n R
  let ψ : 𝓓(halfSpaceBall n R, ℝ) := halfSpaceTestMul hn hΩ p φ
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpD : p < D := lt_halfSpaceDim hn p
  have hpStar_pos : 0 < pStar := monomialInterpExp_pos hp0 hpD (hsp.trans_lt hpD)
  have hC_pos : 0 < C := by
    have hS : 0 < halfSpaceSobolevConst n p := halfSpaceSobolevConst_pos hn hp1
    dsimp [C]; positivity
  have hball := mazya_gradient_remainder_ball_le hn hp hR φ
  dsimp only at hball
  have hinterp := mazya_sobolev_interp_le hn hp1 hs0 hsp hΩ ψ
  change C *
      (∫ x in (halfSpaceBall n R : Set E),
        (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) /
          lastTwoSqSum hn x ^ (s / (2 * p))) * |ψ x| ^ pStar) ^ (1 / pStar) ≤
    (∫ x in (halfSpaceBall n R : Set E),
      x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ ^ p) ^ (1 / p) at hinterp
  have hval_nn : 0 ≤ ∫ x in (halfSpaceBall n R : Set E),
      (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) /
        lastTwoSqSum hn x ^ (s / (2 * p))) * |ψ x| ^ pStar :=
    setIntegral_nonneg (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ by
      have hx_pos : 0 < x ⟨n - 1, by omega⟩ := ((mem_halfSpaceBall_iff x).mp hx).2
      have hρ_nn : 0 ≤ lastTwoSqSum hn x := lastTwoSqSum_nonneg hn x
      positivity
  have hgrad_nn : 0 ≤ ∫ x in (halfSpaceBall n R : Set E),
      x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ ^ p :=
    setIntegral_nonneg (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ by
      have hx_pos : 0 < x ⟨n - 1, by omega⟩ := ((mem_halfSpaceBall_iff x).mp hx).2
      positivity
  have hinterp_pow := Real.rpow_le_rpow
    (mul_nonneg hC_pos.le (Real.rpow_nonneg hval_nn _)) hinterp hp0.le
  rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hval_nn _),
    ← Real.rpow_mul hval_nn, ← Real.rpow_mul hgrad_nn,
    one_div_mul_eq_div pStar p, one_div_mul_cancel hp0.ne', Real.rpow_one] at hinterp_pow
  have hsub_eq : ∫ x in (halfSpaceBall n R : Set E),
        (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) /
          lastTwoSqSum hn x ^ (s / (2 * p))) * |ψ x| ^ pStar =
      ∫ x in (halfSpaceBall n R : Set E),
        (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) *
          lastTwoSqSum hn x ^ ((pStar - s) / (2 * p))) * |φ x| ^ pStar := by
    refine setIntegral_congr_fun (halfSpaceBall n R).isOpen.measurableSet fun x hx ↦ ?_
    have hx_uhs : x ∈ upperHalfSpace n := hΩ hx
    have hρ_pos : 0 < lastTwoSqSum hn x := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx_uhs
    rw [halfSpaceTestMul_apply hn hΩ p φ hx_uhs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hρ_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg hρ_pos.le _) (abs_nonneg (φ x)),
      ← Real.rpow_mul hρ_pos.le, one_div_mul_eq_div (2 * p) pStar]
    calc (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) / lastTwoSqSum hn x ^ (s / (2 * p))) *
          (lastTwoSqSum hn x ^ (pStar / (2 * p)) * |φ x| ^ pStar)
        = (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) *
            (lastTwoSqSum hn x ^ (pStar / (2 * p)) / lastTwoSqSum hn x ^ (s / (2 * p)))) *
            |φ x| ^ pStar := by ring
      _ = (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) *
            lastTwoSqSum hn x ^ ((pStar - s) / (2 * p))) * |φ x| ^ pStar := by
          rw [← Real.rpow_sub hρ_pos, sub_div]
  rw [hsub_eq] at hinterp_pow
  have htwo_pos : 0 < ((2 : ℝ) ^ (p - 1) - 1) * R := by
    have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at h0
    exact mul_pos (by linarith) hR
  have hmul := mul_le_mul_of_nonneg_left hinterp_pow (div_nonneg zero_le_one htwo_pos.le)
  rw [← mul_assoc, one_div_mul_eq_div] at hmul
  linarith

/-- Consequence of `mazya_sobolev_interp_remainder_ball_le` with the larger denominator
`(2 ^ p - 1) * R` (`2 ≤ n`, `2 ≤ p`, `0 ≤ s ≤ p`, `0 < R`). -/
theorem mazya_sobolev_interp_remainder_ball_two_rpow_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p s R : ℝ} (hp : 2 ≤ p) (hs0 : 0 ≤ s) (hsp : s ≤ p) (hR : 0 < R)
    (φ : 𝓓(halfSpaceBall n R, ℝ)) :
    let D := (n : ℝ) + p - 1
    let pStar := monomialInterpExp D p s
    let C := halfSpaceSobolevConst n p ^ (D * (p - s) / (p * (D - s))) / (2 * p) ^ (s / pStar)
    ((1 / p ^ p) *
        ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
      ((C ^ p / (((2 : ℝ) ^ p - 1) * R)) *
        (∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) *
            lastTwoSqSum hn x ^ ((pStar - s) / (2 * p))) * |φ x| ^ pStar) ^ (p / pStar)) ≤
      ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  intro D pStar C
  have hsharp := mazya_sobolev_interp_remainder_ball_le hn hp hs0 hsp hR φ
  dsimp only at hsharp
  have hp1 : 1 < p := by linarith
  have hC_nn : 0 ≤ C ^ p := by
    have hS : 0 < halfSpaceSobolevConst n p := halfSpaceSobolevConst_pos hn hp1
    dsimp [C]; positivity
  have h2p1_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := by
    have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at h0
    linarith
  have h2p_le : ((2 : ℝ) ^ (p - 1) - 1) * R ≤ ((2 : ℝ) ^ p - 1) * R := by
    have hle : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have hcoeff_le : C ^ p / (((2 : ℝ) ^ p - 1) * R) ≤ C ^ p / (((2 : ℝ) ^ (p - 1) - 1) * R) :=
    div_le_div_of_nonneg_left hC_nn (mul_pos h2p1_pos hR) h2p_le
  have hint_nn : 0 ≤ (∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))),
      (x ⟨n - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) *
        lastTwoSqSum hn x ^ ((pStar - s) / (2 * p))) * |φ x| ^ pStar) ^ (p / pStar) := by
    refine Real.rpow_nonneg (setIntegral_nonneg (halfSpaceBall n R).isOpen.measurableSet ?_) _
    intro x hx
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := ((mem_halfSpaceBall_iff x).mp hx).2
    have hρ_nn : 0 ≤ lastTwoSqSum hn x := lastTwoSqSum_nonneg hn x
    positivity
  have hterm_le := mul_le_mul_of_nonneg_right hcoeff_le hint_nn
  linarith

private def bumpCenter3 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single ⟨2, by omega⟩ (1 / 2 : ℝ)

private def unitHalfSpaceBump : ContDiffBump bumpCenter3 :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma closedBall_bumpCenter3_subset_halfSpaceBall {R : ℝ} (hR : 0 < R) :
    Metric.closedBall (R • bumpCenter3) (R / 4) ⊆
      (halfSpaceBall 3 R : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [coe_halfSpaceBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, coe_upperHalfSpace,
    Set.mem_ofPred_eq]
  have hnorm_sq : ‖bumpCenter3‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [bumpCenter3]
  have hnorm_c : ‖bumpCenter3‖ = (1 / 2 : ℝ) := by
    nlinarith [norm_nonneg bumpCenter3]
  have hnorm_rc : ‖R • bumpCenter3‖ = R / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, hnorm_c]; ring
  constructor
  · calc ‖x‖ = ‖(x - R • bumpCenter3) + R • bumpCenter3‖ := by abel_nf
      _ ≤ ‖x - R • bumpCenter3‖ + ‖R • bumpCenter3‖ := norm_add_le _ _
      _ ≤ R / 4 + R / 2 := by linarith
      _ < R := by linarith
  · let i₂ : Fin 3 := ⟨3 - 1, Nat.sub_lt (NeZero.pos 3) zero_lt_one⟩
    have hc_i₂ : (R • bumpCenter3) i₂ = R / 2 := by
      simp [bumpCenter3, i₂]
      ring
    have hcoord : |x i₂ - R / 2| ≤ R / 4 := by
      calc |x i₂ - R / 2| = |(x - R • bumpCenter3) i₂| := by simp [hc_i₂]
        _ ≤ ‖x - R • bumpCenter3‖ := PiLp.norm_apply_le (x - R • bumpCenter3) i₂
        _ ≤ R / 4 := hx
    linarith [(abs_le.mp hcoord).1]

private def scaledHalfSpaceBump {R : ℝ} (hR : 0 < R) : 𝓓(halfSpaceBall 3 R, ℝ) where
  toFun := fun x ↦ unitHalfSpaceBump (R⁻¹ • x)
  contDiff' := (unitHalfSpaceBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (R • bumpCenter3) (R / 4)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hmem : R⁻¹ • x ∈ Function.support unitHalfSpaceBump := hx
    have hrOut : unitHalfSpaceBump.rOut = 1 / 4 := rfl
    rw [unitHalfSpaceBump.support_eq, hrOut, Metric.mem_ball, dist_eq_norm] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsmul : x - R • bumpCenter3 = R • (R⁻¹ • x - bumpCenter3) := by
      rw [smul_sub, smul_inv_smul₀ hR.ne']
    rw [hsmul, norm_smul, Real.norm_of_nonneg hR.le]
    have := mul_lt_mul_of_pos_left hmem hR
    linarith
  tsupport_subset' := by
    have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin 3) ↦ unitHalfSpaceBump (R⁻¹ • x)) ⊆
        Metric.closedBall (R • bumpCenter3) (R / 4) := by
      intro x hx
      rw [Function.mem_support] at hx
      have hmem : R⁻¹ • x ∈ Function.support unitHalfSpaceBump := hx
      have hrOut : unitHalfSpaceBump.rOut = 1 / 4 := rfl
      rw [unitHalfSpaceBump.support_eq, hrOut, Metric.mem_ball, dist_eq_norm] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsmul : x - R • bumpCenter3 = R • (R⁻¹ • x - bumpCenter3) := by
        rw [smul_sub, smul_inv_smul₀ hR.ne']
      rw [hsmul, norm_smul, Real.norm_of_nonneg hR.le]
      have := mul_lt_mul_of_pos_left hmem hR
      linarith
    exact (closure_minimal hsupp Metric.isClosed_closedBall).trans
      (closedBall_bumpCenter3_subset_halfSpaceBall hR)

private lemma norm_gradient_scaledHalfSpaceBump {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖∇ (scaledHalfSpaceBump hR : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ =
      R⁻¹ * ‖∇ (unitHalfSpaceBump : EuclideanSpace ℝ (Fin 3) → ℝ) (R⁻¹ • x)‖ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let φ₀ : E3 → ℝ := unitHalfSpaceBump
  have hdiff₀ : DifferentiableAt ℝ φ₀ (R⁻¹ • x) :=
    ((unitHalfSpaceBump.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero) (R⁻¹ • x)
  let L : E3 →L[ℝ] E3 := R⁻¹ • ContinuousLinearMap.id ℝ E3
  have hfderiv : HasFDerivAt (fun y : E3 ↦ φ₀ (R⁻¹ • y))
      ((fderiv ℝ φ₀ (R⁻¹ • x)).comp L) x :=
    hdiff₀.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)
  have hcomp_eq : (fderiv ℝ φ₀ (R⁻¹ • x)).comp L = R⁻¹ • fderiv ℝ φ₀ (R⁻¹ • x) := by
    ext v
    simp [L]
  have hfn_eq : (scaledHalfSpaceBump hR : E3 → ℝ) = fun y : E3 ↦ φ₀ (R⁻¹ • y) := rfl
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hfn_eq, hfderiv.fderiv, hcomp_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← TauCeti.norm_gradient_eq_norm_fderiv]

/-- Counterexample (`n = 3`, `p = 2`, `s = 0`) showing that if the back-substitution factor
`(x_{n-1}^2 + x_n^2) ^ (p* / (2 * p))` is omitted from the interpolated Maz'ya--Sobolev remainder
on `halfSpaceBall 3 R` (leaving `lastTwoSqSum _ x ^ (s / (2 * p))` in the denominator and
`(2 ^ p - 1) * R` in the outer denominator), then there exist `R > 0` and a smooth compactly
supported test function `φ ∈ 𝓓(halfSpaceBall 3 R, ℝ)` strictly violating the inequality. -/
theorem exists_counterexample_mazya_interp_remainder_ball_literal :
    let p : ℝ := 2
    let s : ℝ := 0
    let D : ℝ := (3 : ℝ) + p - 1
    let pStar : ℝ := monomialInterpExp D p s
    let C : ℝ :=
      halfSpaceSobolevConst 3 p ^ (D * (p - s) / (p * (D - s))) / (2 * p) ^ (s / pStar)
    ∃ R > (0 : ℝ), ∃ φ : 𝓓(halfSpaceBall 3 R, ℝ),
      (∫ x in (halfSpaceBall 3 R : Set (EuclideanSpace ℝ (Fin 3))),
        x ⟨3 - 1, by omega⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ p) <
      ((1 / p ^ p) *
          ∫ x in (halfSpaceBall 3 R : Set (EuclideanSpace ℝ (Fin 3))),
            x ⟨3 - 1, by omega⟩ ^ (p - 1) /
              lastTwoSqSum (by omega : 2 ≤ 3) x ^ (p / 2) * |φ x| ^ p) +
        ((C ^ p / (((2 : ℝ) ^ p - 1) * R)) *
          (∫ x in (halfSpaceBall 3 R : Set (EuclideanSpace ℝ (Fin 3))),
            (x ⟨3 - 1, by omega⟩ ^ ((p - 1) * (p - s) / p) /
              lastTwoSqSum (by omega : 2 ≤ 3) x ^ (s / (2 * p))) *
                |φ x| ^ pStar) ^ (p / pStar)) := by
  intro p s D pStar C
  let E3 := EuclideanSpace ℝ (Fin 3)
  let i₂ : Fin 3 := ⟨3 - 1, by omega⟩
  let φ₀ : E3 → ℝ := unitHalfSpaceBump
  have hpStar_val : pStar = 4 := by
    dsimp only [pStar, D, p, s]
    rw [monomialInterpExp_def]
    norm_num
  have hC_eq : C = halfSpaceSobolevConst 3 2 := by
    dsimp only [C]
    rw [hpStar_val]
    dsimp only [D, p, s]
    norm_num
  have hC_pos : 0 < C := by
    rw [hC_eq]
    exact halfSpaceSobolevConst_pos (by omega : 2 ≤ 3) (by norm_num : (1 : ℝ) < 2)
  let g_val : E3 → ℝ := fun y ↦ y i₂ * |φ₀ y| ^ (4 : ℝ)
  let g_grad : E3 → ℝ := fun y ↦ y i₂ * ‖∇ φ₀ y‖ ^ (2 : ℝ)
  have hg_val_cont : Continuous g_val :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₂).continuous.mul
      ((unitHalfSpaceBump.contDiff (n := (⊤ : ℕ∞))).continuous.abs.rpow_const
        fun _ ↦ Or.inr (by norm_num))
  have hg_val_supp : HasCompactSupport g_val :=
    ((unitHalfSpaceBump.hasCompactSupport.comp_left abs_zero).rpow_const
      (by norm_num : (4 : ℝ) ≠ 0)).mul_left
  have hg_val_int : Integrable g_val := hg_val_cont.integrable_of_hasCompactSupport hg_val_supp
  have hg_val_nn : 0 ≤ g_val := by
    intro y
    change 0 ≤ g_val y
    by_cases hy : y ∈ Metric.closedBall bumpCenter3 (1 / 4)
    · have hball := closedBall_bumpCenter3_subset_halfSpaceBall (by norm_num : (0 : ℝ) < 1)
      rw [one_smul] at hball
      have hy_pos : 0 < y i₂ := ((mem_halfSpaceBall_iff y).mp (hball hy)).2
      dsimp only [g_val]; positivity
    · have hnot : y ∉ tsupport φ₀ := by rwa [unitHalfSpaceBump.tsupport_eq]
      dsimp only [g_val]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hg_val_c : g_val bumpCenter3 ≠ 0 := by
    have hrIn : (0 : ℝ) ≤ unitHalfSpaceBump.rIn := by
      change (0 : ℝ) ≤ 1 / 8
      norm_num
    have hc1 : φ₀ bumpCenter3 = 1 :=
      unitHalfSpaceBump.one_of_mem_closedBall (Metric.mem_closedBall_self hrIn)
    have hci₂ : bumpCenter3 i₂ = 1 / 2 := by simp [bumpCenter3, i₂]
    dsimp only [g_val]
    rw [hc1, hci₂]
    norm_num
  have hI_val_pos : 0 < ∫ y : E3, g_val y :=
    integral_pos_of_integrable_nonneg_ne_zero hg_val_cont hg_val_int hg_val_nn hg_val_c
  have hg_grad_nn : 0 ≤ g_grad := by
    intro y
    change 0 ≤ g_grad y
    by_cases hy : y ∈ Metric.closedBall bumpCenter3 (1 / 4)
    · have hball := closedBall_bumpCenter3_subset_halfSpaceBall (by norm_num : (0 : ℝ) < 1)
      rw [one_smul] at hball
      have hy_pos : 0 < y i₂ := ((mem_halfSpaceBall_iff y).mp (hball hy)).2
      dsimp only [g_grad]; positivity
    · have hnot : y ∉ tsupport φ₀ := by rwa [unitHalfSpaceBump.tsupport_eq]
      dsimp only [g_grad]
      simp [TauCeti.gradient_of_notMem_tsupport hnot]
  have hI_grad_nn : 0 ≤ ∫ y : E3, g_grad y := integral_nonneg hg_grad_nn
  let K : ℝ := (C ^ (2 : ℝ) / 3) * (∫ y : E3, g_val y) ^ (1 / 2 : ℝ)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let R : ℝ := min 1 (K / ((∫ y : E3, g_grad y) + 1))
  have hR_pos : 0 < R := lt_min zero_lt_one (div_pos hK_pos (by linarith))
  refine ⟨R, hR_pos, scaledHalfSpaceBump hR_pos, ?_⟩
  let φ : 𝓓(halfSpaceBall 3 R, ℝ) := scaledHalfSpaceBump hR_pos
  have hfin3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hlhs_eq : ∫ x in (halfSpaceBall 3 R : Set E3),
        x i₂ ^ (p - 1) * ‖∇ (φ : E3 → ℝ) x‖ ^ p =
      R ^ 2 * ∫ y : E3, g_grad y := by
    have hcompl : ∫ x in (halfSpaceBall 3 R : Set E3),
          x i₂ ^ (p - 1) * ‖∇ (φ : E3 → ℝ) x‖ ^ p =
        ∫ x : E3, x i₂ ^ (p - 1) * ‖∇ (φ : E3 → ℝ) x‖ ^ p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : E3 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
        dsimp [p]; simp [TauCeti.gradient_of_notMem_tsupport hnot]
    rw [hcompl]
    have hpt : ∀ x : E3, x i₂ ^ (p - 1) * ‖∇ (φ : E3 → ℝ) x‖ ^ p =
        R⁻¹ * g_grad (R⁻¹ • x) := by
      intro x
      dsimp only [p, φ, g_grad]
      rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one,
        norm_gradient_scaledHalfSpaceBump hR_pos x,
        Real.mul_rpow (inv_nonneg.mpr hR_pos.le) (norm_nonneg _), Real.rpow_two, Real.rpow_two]
      have hx_coord : x i₂ = R * (R⁻¹ • x) i₂ := by
        change x i₂ = R * (R⁻¹ * x i₂)
        rw [mul_inv_cancel_left₀ hR_pos.ne']
      rw [hx_coord]
      have := hR_pos.ne'
      field_simp
    simp_rw [hpt]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g_grad hR_pos.le,
      hfin3, smul_eq_mul]
    have := hR_pos.ne'
    field_simp
  have hrhs2_int : ∫ x in (halfSpaceBall 3 R : Set E3),
        (x i₂ ^ ((p - 1) * (p - s) / p) /
          lastTwoSqSum (by omega : 2 ≤ 3) x ^ (s / (2 * p))) * |φ x| ^ pStar =
      R ^ 4 * ∫ y : E3, g_val y := by
    have hcompl : ∫ x in (halfSpaceBall 3 R : Set E3),
          (x i₂ ^ ((p - 1) * (p - s) / p) /
            lastTwoSqSum (by omega : 2 ≤ 3) x ^ (s / (2 * p))) * |φ x| ^ pStar =
        ∫ x : E3,
          (x i₂ ^ ((p - 1) * (p - s) / p) /
            lastTwoSqSum (by omega : 2 ≤ 3) x ^ (s / (2 * p))) * |φ x| ^ pStar :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : E3 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
        rw [hpStar_val]
        simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hcompl]
    have hpt : ∀ x : E3,
        (x i₂ ^ ((p - 1) * (p - s) / p) /
          lastTwoSqSum (by omega : 2 ≤ 3) x ^ (s / (2 * p))) * |φ x| ^ pStar =
        R * g_val (R⁻¹ • x) := by
      intro x
      have hφ_apply : φ x = φ₀ (R⁻¹ • x) := rfl
      rw [hpStar_val, hφ_apply]
      dsimp only [p, s, g_val]
      rw [show ((2 - 1) * (2 - 0) / 2 : ℝ) = 1 by norm_num,
        show (0 / (2 * 2) : ℝ) = 0 by norm_num, Real.rpow_one, Real.rpow_zero, div_one]
      have hx_coord : x i₂ = R * (R⁻¹ • x) i₂ := by
        change x i₂ = R * (R⁻¹ * x i₂)
        rw [mul_inv_cancel_left₀ hR_pos.ne']
      rw [hx_coord]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g_val hR_pos.le,
      hfin3, smul_eq_mul]
    ring
  have hrhs1_nn : 0 ≤ (1 / p ^ p) *
      ∫ x in (halfSpaceBall 3 R : Set E3),
        x i₂ ^ (p - 1) / lastTwoSqSum (by omega : 2 ≤ 3) x ^ (p / 2) * |φ x| ^ p := by
    refine mul_nonneg (by dsimp [p]; positivity)
      (setIntegral_nonneg (halfSpaceBall 3 R).isOpen.measurableSet fun x hx ↦ ?_)
    have hx_pos : 0 < x i₂ := ((mem_halfSpaceBall_iff x).mp hx).2
    have hρ_nn : 0 ≤ lastTwoSqSum (by omega : 2 ≤ 3) x := lastTwoSqSum_nonneg _ x
    dsimp [p]; positivity
  have hrhs2_eq : (C ^ p / (((2 : ℝ) ^ p - 1) * R)) *
      (∫ x in (halfSpaceBall 3 R : Set E3),
        (x i₂ ^ ((p - 1) * (p - s) / p) /
          lastTwoSqSum (by omega : 2 ≤ 3) x ^ (s / (2 * p))) * |φ x| ^ pStar) ^ (p / pStar) =
      R * K := by
    rw [hrhs2_int, hpStar_val]
    dsimp [p, K]
    rw [show (2 / 4 : ℝ) = 1 / 2 by norm_num,
      Real.mul_rpow (pow_nonneg hR_pos.le 4) hI_val_pos.le,
      show (R ^ 4 : ℝ) ^ (1 / 2 : ℝ) = R ^ 2 by
        rw [← Real.rpow_natCast R 4, ← Real.rpow_mul hR_pos.le]
        norm_num,
      show ((2 : ℝ) ^ (2 : ℝ) - 1) = 3 by norm_num]
    have := hR_pos.ne'
    field_simp
  have hR_le : R ≤ K / ((∫ y : E3, g_grad y) + 1) := min_le_right _ _
  have hRK : R * ((∫ y : E3, g_grad y) + 1) ≤ K :=
    (le_div_iff₀ (by linarith)).mp hR_le
  have hstrict : R ^ 2 * (∫ y : E3, g_grad y) < R * K := by
    have hlt : R * (∫ y : E3, g_grad y) < K := by nlinarith [hR_pos]
    have hmul := mul_lt_mul_of_pos_left hlt hR_pos
    linarith [show R * (R * ∫ y : E3, g_grad y) = R ^ 2 * ∫ y : E3, g_grad y by ring]
  change (∫ x in (halfSpaceBall 3 R : Set E3),
      x i₂ ^ (p - 1) * ‖∇ (φ : E3 → ℝ) x‖ ^ p) < _
  rw [hlhs_eq]
  linarith [hrhs1_nn, hrhs2_eq]

/-! ### 5. Maz'ya-type Sobolev interpolation inequality -/

/-- Superquadratic Maz'ya-type Sobolev interpolation inequality (`2 ≤ n`, `2 ≤ p`, `0 ≤ s ≤ p`) on
any open subset `Ω ≤ upperHalfSpace n`: interpolating via Hölder's inequality between
`mazya_type_upperHalfSpace_le` and the Cabré--Ros-Oton upper-half-space Sobolev inequality bounds
the `x_n ^ (p - 1) / (x_{n-1}^2 + x_n^2) ^ (s / 2)`-weighted `L^{p*}` norm of `φ ∈ 𝓓(Ω, ℝ)` by its
`x_n ^ (p - 1)`-weighted `L^p` gradient norm. -/
theorem mazya_type_sobolev_interp_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p s : ℝ}
    (hp : 2 ≤ p) (hs0 : 0 ≤ s) (hsp : s ≤ p) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ upperHalfSpace n) (φ : 𝓓(Ω, ℝ)) :
    let D := (n : ℝ) + p - 1
    let pStar := monomialInterpExp D p s
    (halfSpaceSobolevConst n p ^ (D * (p - s) / (p * (D - s))) / p ^ (s / pStar)) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (s / 2)) *
            |φ x| ^ pStar) ^ (1 / pStar) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ^ (1 / p) := by
  intro D pStar
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpD : p < D := lt_halfSpaceDim hn p
  let p0Star := monomialConjugate D p
  have hp0Star_pos : 0 < p0Star := monomialConjugate_pos hp0 hpD
  let F : E → ℝ := fun x ↦
    (x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2)) * |φ x| ^ p
  let G : E → ℝ := fun x ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) * |φ x| ^ p0Star
  let H : E → ℝ := fun x ↦
    (x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (s / 2)) * |φ x| ^ pStar
  have hF_w : ContinuousOn
      (fun x : E ↦ x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2)) Ω :=
    ((continuousOn_proj_last_rpow (p - 1)).div
      (continuousOn_lastTwoSqSum_rpow hn (p / 2)) fun x hx ↦
        (Real.rpow_pos_of_pos (lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx) _).ne').mono hΩ
  have hF_int : IntegrableOn F Ω := integrableOn_mul_abs_rpow_of_continuousOn hF_w hp0 φ
  have hG_int : IntegrableOn G Ω :=
    integrableOn_mul_abs_rpow_of_continuousOn
      ((continuousOn_proj_last_rpow (p - 1)).mono hΩ) hp0Star_pos φ
  have hF_nn : ∀ x ∈ (Ω : Set E), 0 ≤ F x := fun x hx ↦ by
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
    have hρ_nn : 0 ≤ lastTwoSqSum hn x := lastTwoSqSum_nonneg hn x
    dsimp [F]; positivity
  have hG_nn : ∀ x ∈ (Ω : Set E), 0 ≤ G x := fun x hx ↦ by
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
    dsimp [G]; positivity
  have hH_nn : ∀ x ∈ (Ω : Set E), 0 ≤ H x := fun x hx ↦ by
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
    have hρ_nn : 0 ≤ lastTwoSqSum hn x := lastTwoSqSum_nonneg hn x
    dsimp [H]; positivity
  let θ := s / p
  let η := (p - s) / p
  have hθ : 0 ≤ θ := div_nonneg hs0 hp0.le
  have hη : 0 ≤ η := div_nonneg (sub_nonneg.mpr hsp) hp0.le
  have hsum : θ + η = 1 := by dsimp [θ, η]; have := hp0.ne'; field_simp; ring
  have hH_eq : ∀ x ∈ (Ω : Set E), H x = F x ^ θ * G x ^ η := by
    intro x hx
    have hx_uhs : x ∈ upperHalfSpace n := hΩ hx
    have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp hx_uhs
    have hρ_pos : 0 < lastTwoSqSum hn x := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx_uhs
    dsimp only [F, G, H]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hρ_pos.le,
      ← Real.rpow_mul (abs_nonneg (φ x)), ← Real.rpow_mul hx_pos.le,
      ← Real.rpow_mul (abs_nonneg (φ x))]
    have he1 : p * θ = s := by dsimp only [θ]; have := hp0.ne'; field_simp
    have he2 : (p / 2) * θ = s / 2 := by dsimp only [θ]; have := hp0.ne'; field_simp
    have he3 : (p - 1) * θ + (p - 1) * η = p - 1 := by linear_combination (p - 1) * hsum
    have he4 : s + p0Star * η = pStar := by
      dsimp only [p0Star, η, pStar]
      rw [monomialConjugate_def, monomialInterpExp_def]
      have := hp0.ne'; have : D - p ≠ 0 := (sub_pos.mpr hpD).ne'
      field_simp; ring
    rw [he1, he2]
    exact (calc (x ⟨n - 1, by omega⟩ ^ ((p - 1) * θ) / lastTwoSqSum hn x ^ (s / 2) * |φ x| ^ s) *
          (x ⟨n - 1, by omega⟩ ^ ((p - 1) * η) * |φ x| ^ (p0Star * η))
        = ((x ⟨n - 1, by omega⟩ ^ ((p - 1) * θ) * x ⟨n - 1, by omega⟩ ^ ((p - 1) * η)) /
            lastTwoSqSum hn x ^ (s / 2)) * (|φ x| ^ s * |φ x| ^ (p0Star * η)) := by ring
      _ = (x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (s / 2)) * |φ x| ^ pStar := by
          rw [← Real.rpow_add hx_pos, he3,
            ← Real.rpow_add_of_nonneg (abs_nonneg _) hs0
              (mul_nonneg hp0Star_pos.le hη), he4]).symm
  have hholder := setIntegral_rpow_mul_rpow_le Ω.isOpen.measurableSet hF_int hG_int hF_nn hG_nn
    hθ hη hsum hH_eq
  have hmaz_raw := mazya_type_upperHalfSpace_le hn hp hΩ φ
  rw [one_div_mul_eq_div, div_le_iff₀' (Real.rpow_pos_of_pos hp0 p)] at hmaz_raw
  have hsob := halfSpace_sobolev_subdomain_le hn hp1 hΩ φ
  have hgrad_nn : 0 ≤ ∫ x in (Ω : Set E),
      x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : E → ℝ) x‖ ^ p :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ by
      have hx_pos : 0 < x ⟨n - 1, by omega⟩ := (mem_upperHalfSpace_iff x).mp (hΩ hx)
      positivity
  exact holder_sobolev_algebra_le hp1 hpD hs0 hsp (halfSpaceSobolevConst_pos hn hp1) hp0
    (setIntegral_nonneg Ω.isOpen.measurableSet hF_nn)
    (setIntegral_nonneg Ω.isOpen.measurableSet hG_nn)
    (setIntegral_nonneg Ω.isOpen.measurableSet hH_nn)
    hgrad_nn hmaz_raw hsob hholder

end Papers.arxiv_2108_04522
