module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Liouville-type results in two dimensions for stationary points of functionals with linear
   growth", arXiv:2101.00623 (v2), https://arxiv.org/abs/2101.00623. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2101_00623.RadialProfile

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Tangential Curvature and Weighted Sternberg–Zumbrun Inequality for Radial Integrands

This module builds the planar geometric curvature apparatus and the weighted Sternberg–Zumbrun
stability inequality in Lean with standard axioms for `arXiv:2101.00623v2`:
- **Planar quarter-turn frame**: counterclockwise quarter-turn `perpVec`, orthogonality,
  isometry, adapted orthonormal frame `(ν, τ)` along `∇ u ≠ 0`, and basis-independence of the
  bilinear trace.
- **Tangential curvature density**: definition, nonnegativity, continuity on `{∇ u ≠ 0}`, and
  local integrability on compact subsets of `ℝ²` of `radialCurvatureDensity g u`.
- **Weighted Sternberg–Zumbrun curvature inequality**: combining difference-quotient
  linearization with regularized stability testing `√(‖∇ u‖² + ε²) φ` (`ε ↓ 0`) for `C²`
  stationary points of `Z ↦ g ‖Z‖`.

## Main declarations

* `Papers.arxiv_2101_00623.perpVec`,
  `Papers.arxiv_2101_00623.inner_perpVec_self`,
  `Papers.arxiv_2101_00623.norm_perpVec`
* `Papers.arxiv_2101_00623.radialCurvatureDensity`,
  `Papers.arxiv_2101_00623.radialCurvatureDensity_nonneg`,
  `Papers.arxiv_2101_00623.continuousOn_radialCurvatureDensity_grad_ne_zero`,
  `Papers.arxiv_2101_00623.integrableOn_radialCurvatureDensity_of_isCompact`,
  `Papers.arxiv_2101_00623.weighted_sternberg_zumbrun_radial`

## Source correspondence

* Section 4, stability transformation and Sternberg–Zumbrun curvature inequality:
  `radialCurvatureDensity`, `weighted_sternberg_zumbrun_radial`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00623

/-! ### Section 1: Planar Quarter-Turn Frame and Tangential Curvature Density -/

section TangentialCurvature

/-- Counterclockwise quarter-turn `Z ↦ (-Z₁, Z₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perpVec (Z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Z 1, Z 0]

/-- Definitional expansion of `perpVec`. -/
theorem perpVec_def (Z : EuclideanSpace ℝ (Fin 2)) :
    perpVec Z = WithLp.toLp 2 ![-Z 1, Z 0] := rfl

/-- First coordinate of `perpVec Z`. -/
@[simp, grind =]
theorem perpVec_apply_zero (Z : EuclideanSpace ℝ (Fin 2)) : perpVec Z 0 = -Z 1 := rfl

/-- Second coordinate of `perpVec Z`. -/
@[simp, grind =]
theorem perpVec_apply_one (Z : EuclideanSpace ℝ (Fin 2)) : perpVec Z 1 = Z 0 := rfl

/-- `perpVec` maps `0` to `0`. -/
@[simp]
theorem perpVec_zero : perpVec 0 = 0 := by ext i; fin_cases i <;> simp

/-- `perpVec Z` is orthogonal to `Z` for every `Z : EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem inner_perpVec_self (Z : EuclideanSpace ℝ (Fin 2)) : ⟪perpVec Z, Z⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

/-- `perpVec` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem norm_perpVec (Z : EuclideanSpace ℝ (Fin 2)) : ‖perpVec Z‖ = ‖Z‖ := by
  have hsq : ‖perpVec Z‖ ^ 2 = ‖Z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [perpVec_apply_zero, perpVec_apply_one, Real.norm_eq_abs, abs_neg]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma continuous_perpVec : Continuous perpVec := by
  have heq : perpVec = fun Z : EuclideanSpace ℝ (Fin 2) ↦
      (-Z 1) • EuclideanSpace.single 0 (1 : ℝ) + Z 0 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext Z i; fin_cases i <;> simp
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.neg.smul continuous_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.smul continuous_const))

lemma exists_planar_adapted_orthonormalBasis {Z : EuclideanSpace ℝ (Fin 2)} (hZ : Z ≠ 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      b 0 = ‖Z‖⁻¹ • Z ∧ b 1 = ‖Z‖⁻¹ • perpVec Z := by
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![‖Z‖⁻¹ • Z, ‖Z‖⁻¹ • perpVec Z]
  have horth : Orthonormal ℝ ((Set.univ : Set (Fin 2)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with ⟨i, _⟩; rcases j with ⟨j, _⟩
    fin_cases i <;> fin_cases j
    · simp [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hZ_pos.le), hZ_pos.ne']
    · dsimp [v]; simp [inner_smul_left, inner_smul_right, real_inner_comm (perpVec Z) Z]
    · dsimp [v]; simp [inner_smul_left, inner_smul_right]
    · simp [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hZ_pos.le), hZ_pos.ne']
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Fintype.card (Fin 2) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb 0 (mem_univ 0), hb 1 (mem_univ 1)⟩

private lemma sum_bilinear_orthonormalBasis_eq
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (b₁ b₂ : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 2, B (H (b₁ i)) (H (b₁ i)) = ∑ j : Fin 2, B (H (b₂ j)) (H (b₂ j)) := by
  have hexp : ∀ i : Fin 2,
      B (H (b₁ i)) (H (b₁ i)) =
        ∑ j : Fin 2, ∑ k : Fin 2,
          (⟪b₁ i, b₂ j⟫ * ⟪b₁ i, b₂ k⟫) * B (H (b₂ j)) (H (b₂ k)) := fun i ↦ by
    have hv : H (b₁ i) = ∑ j : Fin 2, ⟪b₂ j, b₁ i⟫ • H (b₂ j) := by
      conv_lhs => rw [← b₂.sum_repr' (b₁ i)]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul H _ _
    have h1 : B (H (b₁ i)) = ∑ j : Fin 2, ⟪b₂ j, b₁ i⟫ • B (H (b₂ j)) := by
      rw [hv, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul B _ _
    rw [h1, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, hv, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, real_inner_comm (b₂ j) (b₁ i), real_inner_comm (b₂ k) (b₁ i)]
    ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner_jk : ∀ k : Fin 2,
      (∑ i : Fin 2, (⟪b₁ i, b₂ j⟫ * ⟪b₁ i, b₂ k⟫) * B (H (b₂ j)) (H (b₂ k))) =
        if j = k then B (H (b₂ j)) (H (b₂ k)) else 0 := fun k ↦ by
    rw [← Finset.sum_mul]
    have hsum : ∑ i : Fin 2, ⟪b₁ i, b₂ j⟫ * ⟪b₁ i, b₂ k⟫ = ⟪b₂ j, b₂ k⟫ :=
      (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b₂ j) (b₁ i)]).trans
        (b₁.sum_inner_mul_inner (b₂ j) (b₂ k))
    rw [hsum, orthonormal_iff_ite.1 b₂.orthonormal j k]
    split_ifs <;> ring
  simp_rw [hinner_jk]; simp

/-- Weighted tangential curvature density of `u` for the radial integrand `Z ↦ g ‖Z‖`, equal to
`D²F(∇ u(x))(D(∇ u)(x) τ, D(∇ u)(x) τ)` where `τ = ‖∇ u(x)‖⁻¹ • perpVec (∇ u(x))` when
`∇ u(x) ≠ 0`, and `0` when `∇ u(x) = 0`. -/
noncomputable def radialCurvatureDensity (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ∇ u x = 0 then 0
  else
    fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
      (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • perpVec (∇ u x)))
      (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • perpVec (∇ u x)))

/-- Definitional expansion of `radialCurvatureDensity`. -/
theorem radialCurvatureDensity_def (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialCurvatureDensity g u x =
      if ∇ u x = 0 then 0
      else
        fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
          (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • perpVec (∇ u x)))
          (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • perpVec (∇ u x))) := rfl

/-- At critical points `∇ u x = 0`, `radialCurvatureDensity g u x` vanishes. -/
@[simp, grind =]
theorem radialCurvatureDensity_of_grad_eq_zero (g : ℝ → ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (h0 : ∇ u x = 0) :
    radialCurvatureDensity g u x = 0 := by
  simp [radialCurvatureDensity_def, h0]

/-- At noncritical points `∇ u x ≠ 0`, `radialCurvatureDensity g u x` evaluates the Hessian
quadratic form of `W ↦ g ‖W‖` on the tangential directional derivative of `∇ u`. -/
theorem radialCurvatureDensity_of_grad_ne_zero (g : ℝ → ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hne : ∇ u x ≠ 0) :
    radialCurvatureDensity g u x =
      fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
        (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • perpVec (∇ u x)))
        (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • perpVec (∇ u x))) := by
  simp [radialCurvatureDensity_def, hne]

/-- Pointwise nonnegativity of `radialCurvatureDensity g u` everywhere on `ℝ²`. -/
theorem radialCurvatureDensity_nonneg {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ radialCurvatureDensity g u x := by
  by_cases h0 : ∇ u x = 0
  · simp [h0]
  · rw [radialCurvatureDensity_of_grad_ne_zero g h0]
    exact hessian_comp_norm_nonneg hg hg0 hg2_pos (∇ u x) _

private lemma sum_hessian_basis_eq_radial_add_curvature (g : ℝ → ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hne : ∇ u x ≠ 0) :
    (∑ α : Fin 2,
      fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
        (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
        (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) =
      fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
        (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • ∇ u x))
        (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • ∇ u x)) +
        radialCurvatureDensity g u x := by
  obtain ⟨b, hb0, hb1⟩ := exists_planar_adapted_orthonormalBasis hne
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have htr := sum_bilinear_orthonormalBasis_eq
    (fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x))
    (fderiv ℝ (∇ u) x) e b
  simp only [e, EuclideanSpace.basisFun_apply] at htr
  rw [htr, Fin.sum_univ_two, hb0, hb1, radialCurvatureDensity_of_grad_ne_zero g hne]

lemma radialCurvatureDensity_le_sum_hessian_basis {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialCurvatureDensity g u x ≤
      ∑ α : Fin 2,
        fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1)) := by
  by_cases h0 : ∇ u x = 0
  · rw [radialCurvatureDensity_of_grad_eq_zero g h0]
    exact Finset.sum_nonneg fun α _ ↦ hessian_comp_norm_nonneg hg hg0 hg2_pos (∇ u x) _
  · rw [sum_hessian_basis_eq_radial_add_curvature g h0]
    linarith [hessian_comp_norm_nonneg hg hg0 hg2_pos (∇ u x)
      (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • ∇ u x))]

private lemma continuous_hessian_comp_norm_grad {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)) :=
  (((contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0).fderiv_right (m := 1)
    (by norm_num)).continuous_fderiv one_ne_zero).comp
    (hu.continuous_gradient (by norm_num))

/-- Continuity of `radialCurvatureDensity g u` on the open noncritical set `{x | ∇ u x ≠ 0}` for a
`C²` function `u`. -/
theorem continuousOn_radialCurvatureDensity_grad_ne_zero {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    ContinuousOn (radialCurvatureDensity g u) {x | ∇ u x ≠ 0} := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hA_cont := continuous_hessian_comp_norm_grad hg hg0 hu
  have hH_cont : Continuous (fderiv ℝ (∇ u)) :=
    (hu.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hτ_cont : ContinuousOn (fun x : E ↦ ‖∇ u x‖⁻¹ • perpVec (∇ u x)) {x | ∇ u x ≠ 0} :=
    ((hu.continuous_gradient (by norm_num)).norm.continuousOn.inv₀
      (fun _ hx ↦ norm_ne_zero_iff.2 hx)).smul
      (continuous_perpVec.comp (hu.continuous_gradient (by norm_num))).continuousOn
  have hHτ_cont := hH_cont.continuousOn.clm_apply hτ_cont
  exact ((hA_cont.continuousOn.clm_apply hHτ_cont).clm_apply hHτ_cont).congr
    fun _ hx ↦ radialCurvatureDensity_of_grad_ne_zero g hx

lemma continuous_sum_hessian_basis {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ α : Fin 2,
        fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hA_cont := continuous_hessian_comp_norm_grad hg hg0 hu
  have hH_cont : Continuous (fderiv ℝ (∇ u)) :=
    (hu.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  refine continuous_finsetSum _ fun α _ ↦ ?_
  have hv : Continuous (fun x : E ↦ fderiv ℝ (∇ u) x (EuclideanSpace.single α 1)) :=
    hH_cont.clm_apply continuous_const
  exact (hA_cont.clm_apply hv).clm_apply hv

lemma aestronglyMeasurable_radialCurvatureDensity {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    AEStronglyMeasurable (radialCurvatureDensity g u) volume := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∇ u x ≠ 0}
  have hΩ_open : IsOpen Ω := isOpen_ne_fun (hu.continuous_gradient (by norm_num)) continuous_const
  have hind : Ω.indicator (radialCurvatureDensity g u) = radialCurvatureDensity g u := by
    ext x; by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (radialCurvatureDensity_of_grad_eq_zero g (not_not.1 hx)).symm
  rw [← hind, aestronglyMeasurable_indicator_iff hΩ_open.measurableSet]
  exact (continuousOn_radialCurvatureDensity_grad_ne_zero hg hg0 hu).aestronglyMeasurable
    hΩ_open.measurableSet

/-- Local integrability of `radialCurvatureDensity g u` on every compact subset of `ℝ²`. -/
theorem integrableOn_radialCurvatureDensity_of_isCompact {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    IntegrableOn (radialCurvatureDensity g u) K volume := by
  have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ α : Fin 2,
        fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) K volume :=
    (continuous_sum_hessian_basis hg hg0 hu).continuousOn.integrableOn_compact hK
  refine hdom.mono' (aestronglyMeasurable_radialCurvatureDensity hg hg0 hu).restrict ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_of_nonneg (radialCurvatureDensity_nonneg hg hg0 hg2_pos u x)]
  exact radialCurvatureDensity_le_sum_hessian_basis hg hg0 hg2_pos u x

end TangentialCurvature

/-! ### Section 2: Weighted Sternberg–Zumbrun Curvature Inequality -/

section WeightedSternbergZumbrun

lemma hessian_comp_norm_symm {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (Z X Y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z X Y =
      fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z Y X := by
  by_cases hZ : Z = 0
  · subst hZ
    rw [hessian_comp_norm_zero hg hg0 X Y, hessian_comp_norm_zero hg hg0 Y X, real_inner_comm]
  · rw [hessian_comp_norm_of_ne_zero hg hg0 hZ X Y, hessian_comp_norm_of_ne_zero hg hg0 hZ Y X,
      real_inner_comm X Y, mul_comm ⟪X, Z⟫ ⟪Y, Z⟫]

lemma hessian_u_symm {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (x v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪fderiv ℝ (∇ u) x v, w⟫ = ⟪v, fderiv ℝ (∇ u) x w⟫ :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall (hu.differentiable (by norm_num)))
    (((hu.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt) v w

private lemma gradient_coord_grad_eq {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    ∇ (fun y ↦ (∇ u y) α) x = fderiv ℝ (∇ u) x (EuclideanSpace.single α 1) := by
  have hdu := ((hu.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hfd := (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x hdu
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left]
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) α) ∘ ∇ u) x v = _
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (∇ u) x v) α = _
  have hcoord : (fderiv ℝ (∇ u) x v) α =
      ⟪fderiv ℝ (∇ u) x v, EuclideanSpace.single α (1 : ℝ)⟫ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hcoord, hessian_u_symm hu x v (EuclideanSpace.single α 1), real_inner_comm]

lemma gradient_mul_apply {f h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    ∇ (fun y ↦ f y * h y) x = h x • ∇ f x + f x • ∇ h x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left]
  change (fderiv ℝ (f * h) x) v = ⟪h x • ∇ f x + f x • ∇ h x, v⟫
  rw [(hf.hasFDerivAt.mul hh.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left, conj_trivial,
    inner_gradient_left]
  ring

lemma gradient_sq_apply {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ (f y) ^ 2) x = (2 * f x) • ∇ f x := by
  have heq : (fun y ↦ (f y) ^ 2) = fun y ↦ f y * f y := funext fun y ↦ sq (f y)
  rw [heq, gradient_mul_apply hf hf, ← add_smul, two_mul]

private lemma contDiff_grad_coord {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (α : Fin 2) : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∇ u y α) :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp (hu.gradient_right (m := 1) (by norm_num))

private lemma linearized_weighted_sum_eq_zero {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {u φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∫ x, (φ x) ^ 2 *
        ∑ α : Fin 2,
          fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) +
      ∫ x, (2 * φ x) *
        fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) (∇ u x)
          (fderiv ℝ (∇ u) x (∇ u x)) (∇ φ x) = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E → ℝ := fun W ↦ g ‖W‖
  have hF : ContDiff ℝ 2 F := contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  have hA_cont : Continuous (fun x : E ↦ fderiv ℝ (fderiv ℝ F) (∇ u x)) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp
      (hu.continuous_gradient (by norm_num))
  have hH_cont : Continuous (fderiv ℝ (∇ u)) :=
    (hu.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hsupp_prod : ∀ α : Fin 2,
      HasCompactSupport (fun y : E ↦ (∇ u y α) * (φ y) ^ 2) := fun α ↦ by
    have heq : (fun y : E ↦ (∇ u y α) * (φ y) ^ 2) = fun y ↦ (∇ u y α * φ y) * φ y :=
      funext fun y ↦ by ring
    rw [heq]; exact hφc.mul_left
  have hcoord_zero : ∀ α : Fin 2,
      ∫ x : E, fderiv ℝ (fderiv ℝ F) (∇ u x)
        (∇ (fun y ↦ (∇ u y) α) x) (∇ (fun y ↦ (∇ u y α) * (φ y) ^ 2) x) = 0 := fun α ↦
    hsol.linearized_weakForm hF hu α ((contDiff_grad_coord hu α).mul (hφ.pow 2)) (hsupp_prod α)
  have hint_α : ∀ α : Fin 2, Integrable (fun x : E ↦
      fderiv ℝ (fderiv ℝ F) (∇ u x)
        (∇ (fun y ↦ (∇ u y) α) x) (∇ (fun y ↦ (∇ u y α) * (φ y) ^ 2) x)) := fun α ↦ by
    have hdu_coord := contDiff_grad_coord hu α
    have hψ := hdu_coord.mul (hφ.pow 2)
    exact ((hA_cont.clm_apply (hdu_coord.continuous_gradient one_ne_zero)).clm_apply
      (hψ.continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport
      ((hsupp_prod α).gradient.mono fun x hx h0 ↦ hx (by dsimp only; rw [h0, map_zero]))
  have hsum0 : ∫ x : E, ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
      (∇ (fun y ↦ (∇ u y) α) x) (∇ (fun y ↦ (∇ u y α) * (φ y) ^ 2) x) = 0 := by
    rw [integral_finsetSum _ (fun α _ ↦ hint_α α)]; simp [hcoord_zero]
  have hpoint : ∀ x : E,
      (∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
        (∇ (fun y ↦ (∇ u y) α) x) (∇ (fun y ↦ (∇ u y α) * (φ y) ^ 2) x)) =
      (φ x) ^ 2 *
          (∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) +
        (2 * φ x) * fderiv ℝ (fderiv ℝ F) (∇ u x) (fderiv ℝ (∇ u) x (∇ u x)) (∇ φ x) := fun x ↦ by
    have hdφ : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
    have hexp : ∀ α : Fin 2,
        fderiv ℝ (fderiv ℝ F) (∇ u x)
          (∇ (fun y ↦ (∇ u y) α) x) (∇ (fun y ↦ (∇ u y α) * (φ y) ^ 2) x) =
        (φ x) ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1)) +
          (2 * φ x) * fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x ((∇ u x α) • EuclideanSpace.single α 1)) (∇ φ x) := fun α ↦ by
      have hd_coord := (contDiff_grad_coord hu α).differentiable one_ne_zero x
      have hgrad_prod : ∇ (fun y : E ↦ ∇ u y α * (φ y) ^ 2) x =
          (φ x) ^ 2 • ∇ (fun y ↦ ∇ u y α) x + (∇ u x α * (2 * φ x)) • ∇ φ x := by
        rw [gradient_mul_apply hd_coord (hdφ.fun_pow 2), gradient_sq_apply hdφ, smul_smul]
      rw [hgrad_prod, gradient_coord_grad_eq hu x α]
      simp only [map_add, map_smul, smul_apply, smul_eq_mul]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hvec : (∑ α : Fin 2, (∇ u x α) • EuclideanSpace.single α (1 : ℝ)) = ∇ u x := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_two]
    congr 1
    calc ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
          (fderiv ℝ (∇ u) x ((∇ u x α) • EuclideanSpace.single α 1)) (∇ φ x)
        = fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (∑ α : Fin 2, (∇ u x α) • EuclideanSpace.single α 1)) (∇ φ x) := by
          rw [map_sum, map_sum, sum_apply]
      _ = fderiv ℝ (fderiv ℝ F) (∇ u x) (fderiv ℝ (∇ u) x (∇ u x)) (∇ φ x) := by rw [hvec]
  simp_rw [hpoint] at hsum0
  have hint1 : Integrable (fun x : E ↦ (φ x) ^ 2 *
      ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
        (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
        (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) :=
    ((hφ.continuous.pow 2).mul
      (continuous_sum_hessian_basis hg hg0 hu)).integrable_of_hasCompactSupport
      (hφc.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint2 : Integrable (fun x : E ↦ (2 * φ x) *
      fderiv ℝ (fderiv ℝ F) (∇ u x) (fderiv ℝ (∇ u) x (∇ u x)) (∇ φ x)) :=
    ((continuous_const.mul hφ.continuous).mul
      ((hA_cont.clm_apply (hH_cont.clm_apply (hu.continuous_gradient (by norm_num)))).clm_apply
        (hφ.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      (hφc.mono fun x hx h0 ↦ hx (by simp [h0]))
  rwa [integral_add hint1 hint2] at hsum0

private lemma gradient_sqrt_grad_sq_add {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y ↦ Real.sqrt (‖∇ u y‖ ^ 2 + ε ^ 2)) x =
      (Real.sqrt (‖∇ u x‖ ^ 2 + ε ^ 2))⁻¹ • fderiv ℝ (∇ u) x (∇ u x) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hpos : 0 < ‖∇ u x‖ ^ 2 + ε ^ 2 := by positivity
  have hr_pos : 0 < Real.sqrt (‖∇ u x‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.2 hpos
  have hdu := ((hu.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hsq : HasFDerivAt (fun y : E ↦ ‖∇ u y‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • (innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ u) x)) x := by
    simpa only [Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ 2] using (hdu.norm_sq).add_const (ε ^ 2)
  have hsqrt := hsq.sqrt hpos.ne'
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hsqrt.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, inner_smul_left, conj_trivial]
  rw [hessian_u_symm hu x (∇ u x) v]
  field_simp [hr_pos.ne']

/-- Weighted Sternberg–Zumbrun geometric stability inequality for `C²` stationary points `u` of a
strictly convex radial variational functional `Z ↦ g ‖Z‖`: for every compactly supported `C¹` test
function `φ`,
`∫ x, φ(x)² * radialCurvatureDensity g u x ≤ ∫ x, ‖∇ u(x)‖² * D²F(∇ u(x))(∇ φ(x), ∇ φ(x))`. -/
theorem weighted_sternberg_zumbrun_radial {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {u φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, (φ x) ^ 2 * radialCurvatureDensity g u x ≤
      ∫ x, ‖∇ u x‖ ^ 2 *
        fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖))
          (∇ u x) (∇ φ x) (∇ φ x) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E → ℝ := fun W ↦ g ‖W‖
  have hF : ContDiff ℝ 2 F := contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  have hlin_sum := linearized_weighted_sum_eq_zero hg hg0 hu hsol hφ hφc
  have hA_cont := continuous_hessian_comp_norm_grad hg hg0 hu
  have hH_cont : Continuous (fderiv ℝ (∇ u)) :=
    (hu.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hint_curv : Integrable (fun x : E ↦ (φ x) ^ 2 * radialCurvatureDensity g u x) := by
    have hdom : Integrable (fun x : E ↦ (φ x) ^ 2 *
        ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) :=
      ((hφ.continuous.pow 2).mul
        (continuous_sum_hessian_basis hg hg0 hu)).integrable_of_hasCompactSupport
        (hφc.mono fun x hx h0 ↦ hx (by simp [h0]))
    refine hdom.mono' ((hφ.continuous.pow 2).aestronglyMeasurable.mul
      (aestronglyMeasurable_radialCurvatureDensity hg hg0 hu)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (radialCurvatureDensity_nonneg hg hg0 hg2_pos u x))]
    exact mul_le_mul_of_nonneg_left
      (radialCurvatureDensity_le_sum_hessian_basis hg hg0 hg2_pos u x) (sq_nonneg _)
  have hint_φ := integrable_hessian_comp_norm_grad hg hg0 hu hφ hφc
  have hint_wφ : Integrable (fun x : E ↦
      ‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x)) :=
    (((hu.continuous_gradient (by norm_num)).norm.pow 2).mul
      ((hA_cont.clm_apply (hφ.continuous_gradient one_ne_zero)).clm_apply
        (hφ.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      (hφc.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ∫ x : E, (φ x) ^ 2 * radialCurvatureDensity g u x ≤
        (∫ x : E, ‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x)) +
          ε ^ 2 * ∫ x : E, fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x) := by
    intro ε hε
    let r : E → ℝ := fun y ↦ Real.sqrt (‖∇ u y‖ ^ 2 + ε ^ 2)
    let ξ : E → ℝ := fun y ↦ r y * φ y
    have hstab : 0 ≤ ∫ x : E, fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ ξ x) (∇ ξ x) :=
      integral_hessian_comp_norm_grad_nonneg hg hg0 hg2_pos u ξ
    have hr_c1 : ContDiff ℝ 1 r := by
      have hnsq : ContDiff ℝ 1 (fun y : E ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) := by
        have heq : (fun y : E ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) =
            fun y ↦ (∇ u y 0) ^ 2 + (∇ u y 1) ^ 2 + ε ^ 2 := by
          ext y; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rw [heq]
        exact (((contDiff_grad_coord hu 0).pow 2).add
          ((contDiff_grad_coord hu 1).pow 2)).add contDiff_const
      exact hnsq.sqrt fun y ↦ by positivity
    have hξ_grad : ∀ x : E,
        ∇ ξ x = (φ x * (r x)⁻¹) • fderiv ℝ (∇ u) x (∇ u x) + r x • ∇ φ x := fun x ↦ by
      have h1 := gradient_mul_apply (hr_c1.differentiable one_ne_zero x)
        (hφ.differentiable one_ne_zero x)
      change ∇ ξ x = φ x • ∇ r x + r x • ∇ φ x at h1
      rw [h1, gradient_sqrt_grad_sq_add hu hε x, smul_smul]
    let radTerm : E → ℝ := fun x ↦ (φ x) ^ 2 * (fderiv ℝ (fderiv ℝ F) (∇ u x)
      (fderiv ℝ (∇ u) x (∇ u x)) (fderiv ℝ (∇ u) x (∇ u x)) / (‖∇ u x‖ ^ 2 + ε ^ 2))
    let crossTerm : E → ℝ := fun x ↦
      (2 * φ x) * fderiv ℝ (fderiv ℝ F) (∇ u x) (fderiv ℝ (∇ u) x (∇ u x)) (∇ φ x)
    let wφTerm : E → ℝ := fun x ↦
      ‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x)
    let eTerm : E → ℝ := fun x ↦
      ε ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x)
    have hξ_quad : (fun x : E ↦ fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ ξ x) (∇ ξ x)) =
        fun x : E ↦ (radTerm x + crossTerm x) + wφTerm x + eTerm x := by
      ext x
      have hr_pos : 0 < r x := Real.sqrt_pos.2 (by positivity)
      have hr_sq : (r x) ^ 2 = ‖∇ u x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have hsymm := hessian_comp_norm_symm hg hg0 (∇ u x) (∇ φ x) (fderiv ℝ (∇ u) x (∇ u x))
      rw [hξ_grad x]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, radTerm, crossTerm,
        wφTerm, eTerm]
      rw [hsymm]
      have hcancel : (r x)⁻¹ * r x = 1 := inv_mul_cancel₀ hr_pos.ne'
      have hinv_sq : (r x)⁻¹ * (r x)⁻¹ = (‖∇ u x‖ ^ 2 + ε ^ 2)⁻¹ := by
        rw [← mul_inv, ← sq, hr_sq]
      calc φ x * (r x)⁻¹ * (φ x * (r x)⁻¹ *
              fderiv ℝ (fderiv ℝ F) (∇ u x)
                (fderiv ℝ (∇ u) x (∇ u x)) (fderiv ℝ (∇ u) x (∇ u x)) +
            r x * fderiv ℝ (fderiv ℝ F) (∇ u x) (fderiv ℝ (∇ u) x (∇ u x)) (∇ φ x)) +
            r x * (φ x * (r x)⁻¹ *
              fderiv ℝ (fderiv ℝ F) (∇ u x) (fderiv ℝ (∇ u) x (∇ u x)) (∇ φ x) +
            r x * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x))
          = (φ x) ^ 2 * ((r x)⁻¹ * (r x)⁻¹) *
              fderiv ℝ (fderiv ℝ F) (∇ u x)
                (fderiv ℝ (∇ u) x (∇ u x)) (fderiv ℝ (∇ u) x (∇ u x)) +
            (2 * φ x) * ((r x)⁻¹ * r x) *
              fderiv ℝ (fderiv ℝ F) (∇ u x) (fderiv ℝ (∇ u) x (∇ u x)) (∇ φ x) +
            (r x) ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x) := by ring
        _ = _ := by rw [hinv_sq, hcancel, hr_sq, div_eq_mul_inv]; ring
    have hint_rad : Integrable radTerm volume := by
      have hnum : Continuous (fun x : E ↦ fderiv ℝ (fderiv ℝ F) (∇ u x)
          (fderiv ℝ (∇ u) x (∇ u x)) (fderiv ℝ (∇ u) x (∇ u x))) :=
        (hA_cont.clm_apply (hH_cont.clm_apply (hu.continuous_gradient (by norm_num)))).clm_apply
          (hH_cont.clm_apply (hu.continuous_gradient (by norm_num)))
      have hden : Continuous (fun x : E ↦ ‖∇ u x‖ ^ 2 + ε ^ 2) :=
        ((hu.continuous_gradient (by norm_num)).norm.pow 2).add continuous_const
      have hc_rad := (hφ.continuous.pow 2).mul (hnum.div hden fun x ↦ by positivity)
      exact hc_rad.integrable_of_hasCompactSupport
        (hφc.mono fun x hx h0 ↦ hx (by dsimp [radTerm]; rw [h0]; simp))
    have hint_cross : Integrable crossTerm volume :=
      ((continuous_const.mul hφ.continuous).mul
        ((hA_cont.clm_apply (hH_cont.clm_apply (hu.continuous_gradient (by norm_num)))).clm_apply
          (hφ.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
        (hφc.mono fun x hx h0 ↦ hx (by dsimp [crossTerm]; rw [h0]; simp))
    have hint_tr : Integrable (fun x : E ↦ (φ x) ^ 2 *
        ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
          (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) :=
      ((hφ.continuous.pow 2).mul
        (continuous_sum_hessian_basis hg hg0 hu)).integrable_of_hasCompactSupport
        (hφc.mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [hξ_quad] at hstab
    have hsplit1 := integral_add ((hint_rad.add hint_cross).add hint_wφ) (hint_φ.const_mul (ε ^ 2))
    have hsplit2 := integral_add (hint_rad.add hint_cross) hint_wφ
    have hsplit3 := integral_add hint_rad hint_cross
    dsimp only [Pi.add_apply] at hsplit1 hsplit2 hsplit3
    change ∫ x : E, (radTerm x + crossTerm x) + wφTerm x + eTerm x =
        (∫ x : E, (radTerm x + crossTerm x) + wφTerm x) + ∫ x : E, eTerm x at hsplit1
    change ∫ x : E, (radTerm x + crossTerm x) + wφTerm x =
        (∫ x : E, radTerm x + crossTerm x) + ∫ x : E, wφTerm x at hsplit2
    change ∫ x : E, radTerm x + crossTerm x =
        (∫ x : E, radTerm x) + ∫ x : E, crossTerm x at hsplit3
    rw [hsplit1, hsplit2, hsplit3] at hstab
    have he_int : ∫ x : E, eTerm x =
        ε ^ 2 * ∫ x : E, fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x) :=
      integral_const_mul _ _
    rw [he_int] at hstab
    have hdiff_bound : ∫ x : E, (φ x) ^ 2 * radialCurvatureDensity g u x ≤
        (∫ x : E, (φ x) ^ 2 *
          ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) -
          ∫ x : E, radTerm x := by
      rw [← integral_sub hint_tr hint_rad]
      refine integral_mono hint_curv (hint_tr.sub hint_rad) fun x ↦ ?_
      change (φ x) ^ 2 * radialCurvatureDensity g u x ≤
        (φ x) ^ 2 *
          (∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
            (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) - radTerm x
      dsimp [radTerm]
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases hZ : ∇ u x = 0
      · simp only [hZ, radialCurvatureDensity_of_grad_eq_zero, map_zero, zero_div, sub_zero]
        exact Finset.sum_nonneg fun α _ ↦ hessian_comp_norm_nonneg hg hg0 hg2_pos 0 _
      · have hZ_pos : 0 < ‖∇ u x‖ := norm_pos_iff.2 hZ
        rw [sum_hessian_basis_eq_radial_add_curvature g hZ]
        have hν : fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • ∇ u x))
            (fderiv ℝ (∇ u) x (‖∇ u x‖⁻¹ • ∇ u x)) =
          fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (∇ u x)) (fderiv ℝ (∇ u) x (∇ u x)) / ‖∇ u x‖ ^ 2 := by
          simp only [map_smul, smul_apply, smul_eq_mul]; field_simp [hZ_pos.ne']
        rw [hν]
        have hnn := hessian_comp_norm_nonneg hg hg0 hg2_pos (∇ u x) (fderiv ℝ (∇ u) x (∇ u x))
        have hdiv : fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (∇ u x)) (fderiv ℝ (∇ u) x (∇ u x)) / (‖∇ u x‖ ^ 2 + ε ^ 2) ≤
          fderiv ℝ (fderiv ℝ F) (∇ u x)
            (fderiv ℝ (∇ u) x (∇ u x)) (fderiv ℝ (∇ u) x (∇ u x)) / ‖∇ u x‖ ^ 2 :=
          div_le_div_of_nonneg_left hnn (sq_pos_of_pos hZ_pos)
            (le_add_of_nonneg_right (sq_nonneg ε))
        linarith
    linarith
  by_contra hlt
  push Not at hlt
  set IL := ∫ x : E, (φ x) ^ 2 * radialCurvatureDensity g u x
  set IR := ∫ x : E, ‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x)
  set IE := ∫ x : E, fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x)
  by_cases hIE : IE ≤ 0
  · have h1 := hbound_eps 1 zero_lt_one; nlinarith
  · push Not at hIE
    let ε₀ : ℝ := Real.sqrt ((IL - IR) / (2 * IE))
    have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))
    have hε₀_sq : ε₀ ^ 2 * IE = (IL - IR) / 2 := by
      dsimp [ε₀]; rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
      field_simp [hIE.ne']
    have h1 := hbound_eps ε₀ hε₀_pos
    linarith

end WeightedSternbergZumbrun

end Papers.arxiv_2101_00623

end
