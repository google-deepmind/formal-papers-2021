module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sectional Volume, Polynomial Moments, and Radical-Polynomial Radon Transforms

This module develops the real-valued hyperplane sectional volume function $A_K(\xi, t)$ on
$\mathbb{R}^n$ (`MeasureTheory.sectionalVolume`), establishes its reflection symmetry, translation
equivariance, bridge to the complex hyperplane Radon transform, compact-support and polynomial
moment identities, defines polynomially integrable bodies
(`MeasureTheory.IsPolynomiallyIntegrable`), radical-polynomial Radon transform bodies
(`MeasureTheory.HasRadicalPolynomialRadonTransform`), and the open radical-polynomial sectional
conjecture (`MeasureTheory.RadicalPolynomialSectionalConjecture`), and proves explicit closed-form
sectional volume formulas, exact polynomial degrees, and affine ellipsoid theorems across all
dimensions under standard Lean axioms.

## Main declarations

- `MeasureTheory.sectionalVolume`, `MeasureTheory.sectionalVolume_def`,
  `MeasureTheory.sectionalVolume_apply`, `MeasureTheory.sectionalVolume_nonneg`,
  `MeasureTheory.sectionalVolume_neg`, `MeasureTheory.sectionalVolume_vadd`: hyperplane sectional
  volume $A_K(\xi, t) = \mathrm{vol}_{n-1}(K \cap (t\xi + \xi^\perp))$ and its symmetries.
- `MeasureTheory.ofReal_sectionalVolume_eq_radonTransform`,
  `MeasureTheory.sectionalVolume_eq_radonTransform_re`,
  `MeasureTheory.sectionalVolume_eq_zero_of_lt_sInf`,
  `MeasureTheory.sectionalVolume_eq_zero_of_sSup_lt`,
  `MeasureTheory.integrable_sectionalVolume_mul_pow`,
  `MeasureTheory.integral_sectionalVolume_mul_pow`: Radon transform bridge, bounded support, and
  the polynomial moment identity $\int_{\mathbb{R}} A_K(\xi, t)\, t^k\, dt =
  \int_K \langle x, \xi \rangle^k\, dx$.
- `MeasureTheory.IsPolynomiallyIntegrable`,
  `MeasureTheory.HasRadicalPolynomialRadonTransform`,
  `MeasureTheory.RadicalPolynomialSectionalConjecture`: predicates for polynomial and
  radical-polynomial integrability and the open sectional-volume characterization conjecture.
- `MeasureTheory.unitBallSectionFactor`, `MeasureTheory.sectionalVolume_closedBall_zero_one`,
  `MeasureTheory.sectionalVolume_closedBall_zero_one_odd`,
  `MeasureTheory.sq_sectionalVolume_closedBall_zero_one`,
  `MeasureTheory.hasRadicalPolynomialRadonTransform_two_of_isEllipsoid`,
  `MeasureTheory.isPolynomiallyIntegrable_of_isEllipsoid_odd`: unit-ball and general ellipsoid
  sectional-volume formulas, exact degrees, and low-dimensional witnesses.
-/

public section

namespace MeasureTheory

open InnerProductSpace Module Polynomial
open scoped NNReal Pointwise RealInnerProductSpace

section SectionalVolume

variable {n : ℕ}

/-- The $(n - 1)$-dimensional sectional volume $A_K(\xi, t) =
\mathrm{vol}_{n-1}(\{y \in \xi^\perp \mid t\xi + y \in K\})$ of the slice of $K \subseteq
\mathbb{R}^n$ orthogonal to $\xi$ at signed offset $t \in \mathbb{R}$. -/
noncomputable def sectionalVolume (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (volume : Measure (orthogonalHyperplane ξ)).real
    {y : orthogonalHyperplane ξ | t • ξ + y.1 ∈ K}

/-- Function-level unfolding of `MeasureTheory.sectionalVolume`. -/
lemma sectionalVolume_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    sectionalVolume K ξ = fun t : ℝ ↦
      (volume : Measure (orthogonalHyperplane ξ)).real
        {y : orthogonalHyperplane ξ | t • ξ + y.1 ∈ K} := by rfl

/-- Pointwise evaluation of `MeasureTheory.sectionalVolume`. -/
@[simp, grind =] theorem sectionalVolume_apply (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sectionalVolume K ξ t =
      (volume : Measure (orthogonalHyperplane ξ)).real
        {y : orthogonalHyperplane ξ | t • ξ + y.1 ∈ K} := by rfl

/-- Sectional volume is everywhere nonnegative. -/
theorem sectionalVolume_nonneg (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    0 ≤ sectionalVolume K ξ t :=
  measureReal_nonneg

/-- Sectional volume of the empty set is identically zero. -/
theorem sectionalVolume_empty (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sectionalVolume (∅ : Set (EuclideanSpace ℝ (Fin n))) ξ t = 0 := by
  simp [sectionalVolume_apply]

/-- Antipodal symmetry of sectional volume: $A_K(-\xi, -t) = A_K(\xi, t)$. -/
theorem sectionalVolume_neg (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sectionalVolume K (-ξ) (-t) = sectionalVolume K ξ t := by
  let e : ↥(orthogonalHyperplane (-ξ)) ≃ᵐ ↥(orthogonalHyperplane ξ) :=
    (orthogonalHyperplaneNegEquiv ξ).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (orthogonalHyperplaneNegEquiv ξ).measurePreserving
  have hset : {y : ↥(orthogonalHyperplane (-ξ)) | (-t) • (-ξ) + y.1 ∈ K} =
      e ⁻¹' {y : ↥(orthogonalHyperplane ξ) | t • ξ + y.1 ∈ K} := by
    ext y
    simp [e, LinearIsometryEquiv.coe_toHomeomorph, smul_neg, neg_smul]
  rw [sectionalVolume_apply, sectionalVolume_apply, hset, Measure.real_def,
    ← e.map_apply (μ := volume), hmp.map_eq, ← Measure.real_def]

/-- Translation equivariance of sectional volume: for unit $\xi$ ($\|\xi\| = 1$),
$A_{v + K}(\xi, t) = A_K(\xi, t - \langle v, \xi \rangle)$. -/
theorem sectionalVolume_vadd (K : Set (EuclideanSpace ℝ (Fin n)))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sectionalVolume (v +ᵥ K) ξ t = sectionalVolume K ξ (t - ⟪v, ξ⟫_ℝ) := by
  let vperp : ↥(orthogonalHyperplane ξ) :=
    ⟨v - ⟪v, ξ⟫_ℝ • ξ, sub_inner_smul_mem_orthogonalHyperplane ξ hξ v⟩
  have hset : {y : ↥(orthogonalHyperplane ξ) | t • ξ + y.1 ∈ v +ᵥ K} =
      (fun y : ↥(orthogonalHyperplane ξ) ↦ y + (-vperp)) ⁻¹'
        {y : ↥(orthogonalHyperplane ξ) | (t - ⟪v, ξ⟫_ℝ) • ξ + y.1 ∈ K} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    have hvec : -v + (t • ξ + y.1) = (t - ⟪v, ξ⟫_ℝ) • ξ + (y + (-vperp)).1 := by
      rw [Submodule.coe_add, Submodule.coe_neg]
      dsimp only [vperp]
      module
    rw [hvec]
  rw [sectionalVolume_apply, sectionalVolume_apply, hset, Measure.real_def,
    measure_preimage_add_right, ← Measure.real_def]

/-- Complex coercion of sectional volume coincides with the hyperplane Radon transform of the
indicator $\mathbf{1}_K$ when $K$ is compact. -/
theorem ofReal_sectionalVolume_eq_radonTransform
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (sectionalVolume K ξ t : ℂ) =
      radonTransform (Set.indicator K (fun _ ↦ (1 : ℂ))) ξ t := by
  let S : Set ↥(orthogonalHyperplane ξ) :=
    {y : ↥(orthogonalHyperplane ξ) | t • ξ + y.1 ∈ K}
  have hS_closed : IsClosed S :=
    hK.isClosed.preimage (continuous_const.add continuous_subtype_val)
  have hind : (fun y : ↥(orthogonalHyperplane ξ) ↦
      Set.indicator K (fun _ ↦ (1 : ℂ)) (t • ξ + y.1)) =
      Set.indicator S (fun _ ↦ (1 : ℂ)) := by
    ext y
    by_cases hy : y ∈ S
    · simp [S] at hy; simp [S, hy]
    · simp [S] at hy; simp [S, hy]
  rw [radonTransform_apply, hind, integral_indicator hS_closed.measurableSet, setIntegral_const,
    Complex.real_smul, mul_one, sectionalVolume_apply]

/-- Sectional volume equals the real part of the hyperplane Radon transform of $\mathbf{1}_K$
when $K$ is compact. -/
theorem sectionalVolume_eq_radonTransform_re
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sectionalVolume K ξ t =
      (radonTransform (Set.indicator K (fun _ ↦ (1 : ℂ))) ξ t).re := by
  rw [← ofReal_sectionalVolume_eq_radonTransform hK ξ t, Complex.ofReal_re]

/-- Imaginary part of the Radon transform of $\mathbf{1}_K$ vanishes when $K$ is compact. -/
theorem im_radonTransform_indicator_eq_zero
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (radonTransform (Set.indicator K (fun _ ↦ (1 : ℂ))) ξ t).im = 0 := by
  rw [← ofReal_sectionalVolume_eq_radonTransform hK ξ t, Complex.ofReal_im]

/-- If $K \subseteq \overline{B}(0, R)$ and $\|\xi\| = 1$, then $A_K(\xi, t) = 0$ for $|t| > R$. -/
theorem sectionalVolume_eq_zero_of_subset_closedBall
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hK : K ⊆ Metric.closedBall 0 R)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : R < |t|) :
    sectionalVolume K ξ t = 0 := by
  have hS : {y : ↥(orthogonalHyperplane ξ) | t • ξ + y.1 ∈ K} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hnorm := mem_closedBall_zero_iff.mp (hK hy)
    have hinner : |t| = |⟪t • ξ + y.1, ξ⟫_ℝ| := by
      rw [inner_smul_add_orthogonalHyperplane ξ hξ t y]
    have hcs := abs_real_inner_le_norm (t • ξ + y.1) ξ
    rw [hξ, mul_one, ← hinner] at hcs
    linarith
  rw [sectionalVolume_apply, hS, measureReal_empty]

/-- If $K$ is bounded and $\|\xi\| = 1$, then $A_K(\xi, t) = 0$ for
$t < \inf_{x \in K} \langle x, \xi \rangle$. -/
theorem sectionalVolume_eq_zero_of_lt_sInf
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Bornology.IsBounded K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) {t : ℝ}
    (ht : t < sInf ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K)) :
    sectionalVolume K ξ t = 0 := by
  have hbdd : BddBelow ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by
    obtain ⟨R, hR⟩ := hK.subset_closedBall 0
    refine ⟨-R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle := (abs_le.mp (by simpa [hξ] using abs_real_inner_le_norm x ξ)).1
    linarith [mem_closedBall_zero_iff.mp (hR hx)]
  have hS : {y : ↥(orthogonalHyperplane ξ) | t • ξ + y.1 ∈ K} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hmem : t ∈ (fun x ↦ ⟪x, ξ⟫_ℝ) '' K :=
      ⟨t • ξ + y.1, hy, inner_smul_add_orthogonalHyperplane ξ hξ t y⟩
    exact not_le_of_gt ht (csInf_le hbdd hmem)
  rw [sectionalVolume_apply, hS, measureReal_empty]

/-- If $K$ is bounded and $\|\xi\| = 1$, then $A_K(\xi, t) = 0$ for
$\sup_{x \in K} \langle x, \xi \rangle < t$. -/
theorem sectionalVolume_eq_zero_of_sSup_lt
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Bornology.IsBounded K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) {t : ℝ}
    (ht : sSup ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) < t) :
    sectionalVolume K ξ t = 0 := by
  have hbdd : BddAbove ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by
    obtain ⟨R, hR⟩ := hK.subset_closedBall 0
    refine ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle := (abs_le.mp (by simpa [hξ] using abs_real_inner_le_norm x ξ)).2
    linarith [mem_closedBall_zero_iff.mp (hR hx)]
  have hS : {y : ↥(orthogonalHyperplane ξ) | t • ξ + y.1 ∈ K} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hmem : t ∈ (fun x ↦ ⟪x, ξ⟫_ℝ) '' K :=
      ⟨t • ξ + y.1, hy, inner_smul_add_orthogonalHyperplane ξ hξ t y⟩
    exact not_le_of_gt ht (le_csSup hbdd hmem)
  rw [sectionalVolume_apply, hS, measureReal_empty]

/-- If $K$ is bounded and $\|\xi\| = 1$, then $t \mapsto A_K(\xi, t)$ has compact support. -/
theorem hasCompactSupport_sectionalVolume
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Bornology.IsBounded K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) :
    HasCompactSupport (sectionalVolume K ξ) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -max R 0) (b := max R 0)) fun t ht ↦ ?_
  rw [Function.mem_support] at ht
  by_contra hc
  have hgt : max R 0 < |t| := by
    rw [Set.mem_Icc, not_and_or] at hc
    rcases hc with h1 | h2
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (by linarith))
  exact ht (sectionalVolume_eq_zero_of_subset_closedBall
    (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))) hξ hgt)

/-- **Hyperplane linear pullback formula**: for any linear equivalence $T : \mathbb{R}^n
\simeq_{\mathbb{R}} \mathbb{R}^n$ and unit vector $\xi$ ($\|\xi\| = 1$), setting $\eta = T^* \xi$
gives $\eta \neq 0$, and there exists $c > 0$ (independent of $K$ and $t$) such that
$A_{T(K)}(\xi, t) = c \, A_K(\eta / \|\eta\|, t / \|\eta\|)$ for every $K$ and $t$. -/
theorem sectionalVolume_linearEquiv_image
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) :
    let η : EuclideanSpace ℝ (Fin n) := (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).adjoint ξ
    η ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ),
      sectionalVolume (T '' K) ξ t = c * sectionalVolume K (‖η‖⁻¹ • η) (t / ‖η‖) := by
  let Tₗ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := T
  let η : EuclideanSpace ℝ (Fin n) := Tₗ.adjoint ξ
  have hη_ne : η ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = ‖ξ‖ ^ 2 := by rw [hξ, one_pow]
        _ = ⟪ξ, ξ⟫_ℝ := (real_inner_self_eq_norm_sq ξ).symm
        _ = ⟪Tₗ (T.symm ξ), ξ⟫_ℝ := by simp [Tₗ]
        _ = ⟪T.symm ξ, Tₗ.adjoint ξ⟫_ℝ := (LinearMap.adjoint_inner_right Tₗ (T.symm ξ) ξ).symm
        _ = 0 := by change ⟪T.symm ξ, η⟫_ℝ = 0; rw [h0, inner_zero_right]
    norm_num at h1
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
  let ω : EuclideanSpace ℝ (Fin n) := ‖η‖⁻¹ • η
  have hω : ‖ω‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne']
  let L : ↥(orthogonalHyperplane ξ) ≃ₗ[ℝ] ↥(orthogonalHyperplane ω) :=
    { toFun := fun y ↦ ⟨T.symm y.1, by
        rw [mem_orthogonalHyperplane_iff]
        dsimp only [ω]
        rw [inner_smul_right]
        have hadj : ⟪T.symm y.1, η⟫_ℝ = ⟪Tₗ (T.symm y.1), ξ⟫_ℝ :=
          LinearMap.adjoint_inner_right Tₗ (T.symm y.1) ξ
        rw [hadj]
        simp only [Tₗ, LinearEquiv.coe_coe, T.apply_symm_apply]
        rw [(mem_orthogonalHyperplane_iff ξ y.1).mp y.2, mul_zero]⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (T.symm.map_add y₁.1 y₂.1)
      map_smul' := fun r y ↦ Subtype.ext (T.symm.map_smul r y.1)
      invFun := fun w ↦ ⟨T w.1, by
        rw [mem_orthogonalHyperplane_iff]
        change ⟪Tₗ w.1, ξ⟫_ℝ = 0
        rw [← LinearMap.adjoint_inner_right Tₗ w.1 ξ]
        have hw0 : ⟪w.1, ω⟫_ℝ = 0 := (mem_orthogonalHyperplane_iff ω w.1).mp w.2
        have hwη : ⟪w.1, η⟫_ℝ = 0 := by
          have : ‖η‖⁻¹ * ⟪w.1, η⟫_ℝ = 0 := by simpa [ω, inner_smul_right] using hw0
          exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hη_pos.ne')
        exact hwη⟩
      left_inv := fun y ↦ Subtype.ext (T.apply_symm_apply y.1)
      right_inv := fun w ↦ Subtype.ext (T.symm_apply_apply w.1) }
  have hL_cont : Continuous L :=
    (L : ↥(orthogonalHyperplane ξ) →ₗ[ℝ]
      ↥(orthogonalHyperplane ω)).continuous_of_finiteDimensional
  have hL_symm_cont : Continuous L.symm :=
    (L.symm : ↥(orthogonalHyperplane ω) →ₗ[ℝ]
      ↥(orthogonalHyperplane ξ)).continuous_of_finiteDimensional
  let Lc : ↥(orthogonalHyperplane ξ) ≃L[ℝ] ↥(orthogonalHyperplane ω) :=
    { L with continuous_toFun := hL_cont, continuous_invFun := hL_symm_cont }
  let Lm : ↥(orthogonalHyperplane ξ) ≃ᵐ ↥(orthogonalHyperplane ω) :=
    Lc.toHomeomorph.toMeasurableEquiv
  let μ' : Measure ↥(orthogonalHyperplane ω) :=
    Measure.map L (volume : Measure ↥(orthogonalHyperplane ξ))
  have : Measure.IsAddHaarMeasure μ' :=
    (L : ↥(orthogonalHyperplane ξ) ≃+ ↥(orthogonalHyperplane ω)).isAddHaarMeasure_map
      volume hL_cont hL_symm_cont
  have hhaar := Measure.isAddLeftInvariant_eq_smul μ' (volume : Measure ↥(orthogonalHyperplane ω))
  let cnn : ℝ≥0 := Measure.addHaarScalarFactor μ' (volume : Measure ↥(orthogonalHyperplane ω))
  have hcnn_pos : 0 < cnn :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' volume
  refine ⟨hη_ne, (cnn : ℝ), NNReal.coe_pos.mpr hcnn_pos, fun K t ↦ ?_⟩
  let v₀ : ↥(orthogonalHyperplane ω) :=
    ⟨T.symm ξ - ⟪T.symm ξ, ω⟫_ℝ • ω, sub_inner_smul_mem_orthogonalHyperplane ω hω (T.symm ξ)⟩
  have hinner_ω : ⟪T.symm ξ, ω⟫_ℝ = ‖η‖⁻¹ := by
    dsimp [ω]
    rw [inner_smul_right]
    have h1 : ⟪T.symm ξ, η⟫_ℝ = 1 := by
      change ⟪T.symm ξ, Tₗ.adjoint ξ⟫_ℝ = 1
      rw [LinearMap.adjoint_inner_right Tₗ]
      simp [Tₗ, hξ]
    rw [h1, mul_one]
  have himg (x : EuclideanSpace ℝ (Fin n)) : x ∈ T '' K ↔ T.symm x ∈ K :=
    ⟨fun ⟨z, hz, hzx⟩ ↦ by rwa [← hzx, T.symm_apply_apply],
     fun h ↦ ⟨T.symm x, h, T.apply_symm_apply x⟩⟩
  have hset : {y : ↥(orthogonalHyperplane ξ) | t • ξ + y.1 ∈ T '' K} =
      Lm ⁻¹' ((fun w : ↥(orthogonalHyperplane ω) ↦ w + t • v₀) ⁻¹'
        {w : ↥(orthogonalHyperplane ω) | (t / ‖η‖) • ω + w.1 ∈ K}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, himg]
    have hsub : (Lm y + t • v₀).1 = T.symm y.1 + t • v₀.1 := by
      rw [Submodule.coe_add, Submodule.coe_smul]
      rfl
    have hv : T.symm ξ = ‖η‖⁻¹ • ω + v₀.1 := by
      dsimp only [v₀]
      rw [hinner_ω]
      module
    have hvec : T.symm (t • ξ + y.1) = (t / ‖η‖) • ω + (Lm y + t • v₀).1 := by
      rw [hsub, map_add, map_smul, hv, smul_add, smul_smul, div_eq_mul_inv]
      module
    rw [hvec]
  rw [sectionalVolume_apply, sectionalVolume_apply, hset, Measure.real_def,
    ← Lm.map_apply (μ := volume)]
  change (μ' ((fun w : ↥(orthogonalHyperplane ω) ↦ w + t • v₀) ⁻¹'
    {w : ↥(orthogonalHyperplane ω) | (t / ‖η‖) • ω + w.1 ∈ K})).toReal = _
  rw [hhaar, _root_.smul_apply, measure_preimage_add_right, ENNReal.toReal_smul,
    NNReal.smul_def, smul_eq_mul, ← Measure.real_def]

private lemma integrable_sectionalVolume_aux
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) (k : ℕ) :
    Integrable (fun t : ℝ ↦ sectionalVolume K ξ t * t ^ k) volume ∧
      ∫ t : ℝ, sectionalVolume K ξ t * t ^ k = ∫ x in K, ⟪x, ξ⟫_ℝ ^ k := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hKR' : K ⊆ Metric.closedBall 0 R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  let f : EuclideanSpace ℝ (Fin n) → ℂ := Set.indicator K (fun _ ↦ (1 : ℂ))
  have hf : Integrable f volume :=
    (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
  let g : ℝ → ℂ := Set.indicator (Set.Icc (-R') R') (fun t : ℝ ↦ ((t ^ k : ℝ) : ℂ))
  have hg_meas : Measurable g :=
    (Continuous.measurable (by fun_prop)).indicator measurableSet_Icc
  have hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ R' ^ k := fun s ↦ by
    dsimp only [g]
    by_cases hs : s ∈ Set.Icc (-R') R'
    · rw [Set.indicator_of_mem hs, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hs) k
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact pow_nonneg (le_max_right R 0) k
  have hrad_eq : (fun s : ℝ ↦ radonTransform f ξ s * g s) =
      fun s : ℝ ↦ ((sectionalVolume K ξ s * s ^ k : ℝ) : ℂ) := by
    ext s
    rw [← ofReal_sectionalVolume_eq_radonTransform hK ξ s]
    dsimp only [g]
    by_cases hs : s ∈ Set.Icc (-R') R'
    · rw [Set.indicator_of_mem hs]
      push_cast
      rfl
    · have hgt : R' < |s| := by
        rw [Set.mem_Icc, not_and_or] at hs
        rcases hs with h1 | h2
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl (by linarith))
      rw [Set.indicator_of_notMem hs, sectionalVolume_eq_zero_of_subset_closedBall hKR' hξ hgt]
      simp
  have hx_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ f x * g ⟪x, ξ⟫_ℝ) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        ((Set.indicator K (fun y ↦ ⟪y, ξ⟫_ℝ ^ k) x : ℝ) : ℂ) := by
    ext x
    by_cases hx : x ∈ K
    · have hmem : ⟪x, ξ⟫_ℝ ∈ Set.Icc (-R') R' := by
        refine abs_le.mp ?_
        calc |⟪x, ξ⟫_ℝ| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
          _ = ‖x‖ := by rw [hξ, mul_one]
          _ ≤ R' := mem_closedBall_zero_iff.mp (hKR' hx)
      simp [f, g, hx, hmem]
    · simp [f, hx]
  have hf_mul : Integrable (fun x ↦ f x * g ⟪x, ξ⟫_ℝ) volume :=
    hf.mul_bdd (hg_meas.comp (Continuous.measurable (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hg_bdd ⟪x, ξ⟫_ℝ)
  have hint_c : Integrable (fun s : ℝ ↦ ((sectionalVolume K ξ s * s ^ k : ℝ) : ℂ)) volume := by
    rw [← hrad_eq]
    exact integrable_radonTransform_mul ξ hξ hf_mul
  refine ⟨by simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hint_c, ?_⟩
  have hmain := integral_radonTransform_mul_of_bdd ξ hξ hf hg_meas hg_bdd
  rw [hrad_eq, hx_eq, integral_complex_ofReal, integral_complex_ofReal] at hmain
  have hreal := Complex.ofReal_injective hmain
  rwa [integral_indicator hK.measurableSet] at hreal

/-- For compact $K \subseteq \mathbb{R}^n$, unit $\xi$, and $k \in \mathbb{N}$,
$t \mapsto A_K(\xi, t) t^k$ is integrable on $\mathbb{R}$. -/
theorem integrable_sectionalVolume_mul_pow
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) (k : ℕ) :
    Integrable (fun t : ℝ ↦ sectionalVolume K ξ t * t ^ k) volume :=
  (integrable_sectionalVolume_aux hK hξ k).1

/-- **Polynomial moment identity**: for compact $K \subseteq \mathbb{R}^n$, unit $\xi$, and
$k \in \mathbb{N}$,
$\int_{\mathbb{R}} A_K(\xi, t) t^k \, dt = \int_K \langle x, \xi \rangle^k \, dx$. -/
theorem integral_sectionalVolume_mul_pow
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) (k : ℕ) :
    ∫ t : ℝ, sectionalVolume K ξ t * t ^ k = ∫ x in K, ⟪x, ξ⟫_ℝ ^ k :=
  (integrable_sectionalVolume_aux hK hξ k).2

/-- For compact $K \subseteq \mathbb{R}^n$ and unit $\xi$, $t \mapsto A_K(\xi, t)$ is
integrable on $\mathbb{R}$. -/
theorem integrable_sectionalVolume
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) :
    Integrable (sectionalVolume K ξ) volume := by
  simpa only [pow_zero, mul_one] using integrable_sectionalVolume_mul_pow hK hξ 0

/-- Cavalieri's principle: for compact $K \subseteq \mathbb{R}^n$ and unit $\xi$,
$\int_{\mathbb{R}} A_K(\xi, t) \, dt = \mathrm{vol}(K)$. -/
theorem integral_sectionalVolume
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) :
    ∫ t : ℝ, sectionalVolume K ξ t = volume.real K := by
  have h := integral_sectionalVolume_mul_pow hK hξ 0
  simpa only [pow_zero, mul_one, setIntegral_const, smul_eq_mul] using h

end SectionalVolume

section PredicatesAndConjecture

open InnerProductSpace
open scoped Pointwise RealInnerProductSpace

variable {n : ℕ}

/-- A set $K \subseteq \mathbb{R}^n$ is **polynomially integrable** if for every unit vector
$\xi \in \mathbb{R}^n$, its sectional volume $t \mapsto A_K(\xi, t)$ coincides with a real
polynomial on its support $\{t \in \mathbb{R} \mid A_K(\xi, t) \neq 0\}$. -/
def IsPolynomiallyIntegrable (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 →
    ∃ P : ℝ[X], ∀ t : ℝ, sectionalVolume K ξ t ≠ 0 → sectionalVolume K ξ t = P.eval t

/-- Definitional unfolding of `MeasureTheory.IsPolynomiallyIntegrable`. -/
lemma isPolynomiallyIntegrable_def (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsPolynomiallyIntegrable K =
      ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 →
        ∃ P : ℝ[X], ∀ t : ℝ, sectionalVolume K ξ t ≠ 0 → sectionalVolume K ξ t = P.eval t := by
  rfl

/-- Characterization of `MeasureTheory.IsPolynomiallyIntegrable`. -/
@[simp, grind =] theorem isPolynomiallyIntegrable_iff
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsPolynomiallyIntegrable K ↔
      ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 →
        ∃ P : ℝ[X], ∀ t : ℝ, sectionalVolume K ξ t ≠ 0 → sectionalVolume K ξ t = P.eval t :=
  Iff.rfl

/-- A set $K \subseteq \mathbb{R}^n$ has a **radical-polynomial Radon transform of order $m$** if
$0 < m$ and for every unit vector $\xi \in \mathbb{R}^n$, $t \mapsto A_K(\xi, t)^m$ coincides with
a real polynomial on $\{t \in \mathbb{R} \mid A_K(\xi, t) \neq 0\}$. -/
def HasRadicalPolynomialRadonTransform
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : Prop :=
  0 < m ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 →
    ∃ P : ℝ[X], ∀ t : ℝ, sectionalVolume K ξ t ≠ 0 → sectionalVolume K ξ t ^ m = P.eval t

/-- Definitional unfolding of `MeasureTheory.HasRadicalPolynomialRadonTransform`. -/
lemma hasRadicalPolynomialRadonTransform_def
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    HasRadicalPolynomialRadonTransform K m =
      (0 < m ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 →
        ∃ P : ℝ[X], ∀ t : ℝ, sectionalVolume K ξ t ≠ 0 →
          sectionalVolume K ξ t ^ m = P.eval t) := by rfl

/-- Characterization of `MeasureTheory.HasRadicalPolynomialRadonTransform`. -/
@[simp, grind =] theorem hasRadicalPolynomialRadonTransform_iff
    {K : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ} :
    HasRadicalPolynomialRadonTransform K m ↔
      0 < m ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 →
        ∃ P : ℝ[X], ∀ t : ℝ, sectionalVolume K ξ t ≠ 0 →
          sectionalVolume K ξ t ^ m = P.eval t :=
  Iff.rfl

/-- **Radical-polynomial sectional volume conjecture** in dimension $n$: every compact connected
body $K \subseteq \mathbb{R}^n$ with nonempty interior, $K = \overline{\mathrm{int}(K)}$, and
$C^\infty$ boundary admitting a radical-polynomial Radon transform of some order $m \ge 1$ is an
ellipsoid. -/
def RadicalPolynomialSectionalConjecture (n : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact K → (interior K).Nonempty → IsConnected K → closure (interior K) = K →
      EuclideanGeometry.HasSmoothBoundary (⊤ : WithTop ℕ∞) (interior K) →
      (∃ m : ℕ, HasRadicalPolynomialRadonTransform K m) → Convex.IsEllipsoid K

/-- Definitional unfolding of `MeasureTheory.RadicalPolynomialSectionalConjecture`. -/
lemma radicalPolynomialSectionalConjecture_def (n : ℕ) :
    RadicalPolynomialSectionalConjecture n =
      ∀ K : Set (EuclideanSpace ℝ (Fin n)),
        IsCompact K → (interior K).Nonempty → IsConnected K → closure (interior K) = K →
          EuclideanGeometry.HasSmoothBoundary (⊤ : WithTop ℕ∞) (interior K) →
          (∃ m : ℕ, HasRadicalPolynomialRadonTransform K m) → Convex.IsEllipsoid K := by rfl

/-- Characterization of `MeasureTheory.RadicalPolynomialSectionalConjecture`. -/
@[simp, grind =] theorem radicalPolynomialSectionalConjecture_iff (n : ℕ) :
    RadicalPolynomialSectionalConjecture n ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)),
        IsCompact K → (interior K).Nonempty → IsConnected K → closure (interior K) = K →
          EuclideanGeometry.HasSmoothBoundary (⊤ : WithTop ℕ∞) (interior K) →
          (∃ m : ℕ, HasRadicalPolynomialRadonTransform K m) → Convex.IsEllipsoid K :=
  Iff.rfl

/-- Positivity of the order $m$ in `HasRadicalPolynomialRadonTransform K m`. -/
theorem HasRadicalPolynomialRadonTransform.pos
    {K : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (h : HasRadicalPolynomialRadonTransform K m) : 0 < m :=
  h.1

/-- Every polynomially integrable set has radical-polynomial Radon transform of order $1$. -/
theorem IsPolynomiallyIntegrable.hasRadicalPolynomialRadonTransform_one
    {K : Set (EuclideanSpace ℝ (Fin n))} (h : IsPolynomiallyIntegrable K) :
    HasRadicalPolynomialRadonTransform K 1 := by
  refine ⟨Nat.one_pos, fun ξ hξ ↦ ?_⟩
  obtain ⟨P, hP⟩ := h ξ hξ
  exact ⟨P, fun t ht ↦ by simpa using hP t ht⟩

/-- Order-$1$ radical-polynomial Radon transform is equivalent to polynomial integrability. -/
theorem hasRadicalPolynomialRadonTransform_one_iff
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    HasRadicalPolynomialRadonTransform K 1 ↔ IsPolynomiallyIntegrable K := by
  refine ⟨fun h ξ hξ ↦ ?_, IsPolynomiallyIntegrable.hasRadicalPolynomialRadonTransform_one⟩
  obtain ⟨P, hP⟩ := h.2 ξ hξ
  exact ⟨P, fun t ht ↦ by simpa using hP t ht⟩

/-- Passing to a positive multiple of the radical order preserves
`HasRadicalPolynomialRadonTransform`. -/
theorem HasRadicalPolynomialRadonTransform.mul_pow
    {K : Set (EuclideanSpace ℝ (Fin n))} {m k : ℕ}
    (h : HasRadicalPolynomialRadonTransform K m) (hk : 0 < k) :
    HasRadicalPolynomialRadonTransform K (m * k) := by
  refine ⟨Nat.mul_pos h.1 hk, fun ξ hξ ↦ ?_⟩
  obtain ⟨P, hP⟩ := h.2 ξ hξ
  refine ⟨P ^ k, fun t ht ↦ ?_⟩
  rw [pow_mul, hP t ht, Polynomial.eval_pow]

/-- Polynomial integrability is invariant under translation. -/
theorem IsPolynomiallyIntegrable.vadd
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsPolynomiallyIntegrable K)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsPolynomiallyIntegrable (v +ᵥ K) := by
  intro ξ hξ
  obtain ⟨P, hP⟩ := hK ξ hξ
  refine ⟨P.comp (X - C ⟪v, ξ⟫_ℝ), fun t ht ↦ ?_⟩
  rw [sectionalVolume_vadd K hξ v t] at ht ⊢
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact hP _ ht

/-- The radical-polynomial Radon transform property is invariant under translation. -/
theorem HasRadicalPolynomialRadonTransform.vadd
    {K : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (hK : HasRadicalPolynomialRadonTransform K m) (v : EuclideanSpace ℝ (Fin n)) :
    HasRadicalPolynomialRadonTransform (v +ᵥ K) m := by
  refine ⟨hK.1, fun ξ hξ ↦ ?_⟩
  obtain ⟨P, hP⟩ := hK.2 ξ hξ
  refine ⟨P.comp (X - C ⟪v, ξ⟫_ℝ), fun t ht ↦ ?_⟩
  rw [sectionalVolume_vadd K hξ v t] at ht ⊢
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact hP _ ht

/-- Polynomial integrability is invariant under linear equivalences. -/
theorem IsPolynomiallyIntegrable.image_linearEquiv
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsPolynomiallyIntegrable K)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsPolynomiallyIntegrable (T '' K) := by
  intro ξ hξ
  obtain ⟨hη_ne, c, hc_pos, hvol⟩ := sectionalVolume_linearEquiv_image T hξ
  set η : EuclideanSpace ℝ (Fin n) := (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).adjoint ξ
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
  have hω : ‖‖η‖⁻¹ • η‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne']
  obtain ⟨P, hP⟩ := hK (‖η‖⁻¹ • η) hω
  refine ⟨C c * P.comp (C (‖η‖⁻¹) * X), fun t ht ↦ ?_⟩
  rw [hvol K t] at ht ⊢
  have ht' : sectionalVolume K (‖η‖⁻¹ • η) (t / ‖η‖) ≠ 0 := fun h0 ↦ ht (by rw [h0, mul_zero])
  rw [hP (t / ‖η‖) ht']
  simp [div_eq_mul_inv, mul_comm t]

/-- The radical-polynomial Radon transform property is invariant under linear equivalences. -/
theorem HasRadicalPolynomialRadonTransform.image_linearEquiv
    {K : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (hK : HasRadicalPolynomialRadonTransform K m)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    HasRadicalPolynomialRadonTransform (T '' K) m := by
  refine ⟨hK.1, fun ξ hξ ↦ ?_⟩
  obtain ⟨hη_ne, c, hc_pos, hvol⟩ := sectionalVolume_linearEquiv_image T hξ
  set η : EuclideanSpace ℝ (Fin n) := (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).adjoint ξ
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
  have hω : ‖‖η‖⁻¹ • η‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne']
  obtain ⟨P, hP⟩ := hK.2 (‖η‖⁻¹ • η) hω
  refine ⟨C (c ^ m) * P.comp (C (‖η‖⁻¹) * X), fun t ht ↦ ?_⟩
  rw [hvol K t] at ht ⊢
  have ht' : sectionalVolume K (‖η‖⁻¹ • η) (t / ‖η‖) ≠ 0 := fun h0 ↦ ht (by rw [h0, mul_zero])
  rw [_root_.mul_pow, hP (t / ‖η‖) ht']
  simp [div_eq_mul_inv, mul_comm t]

/-- Polynomial integrability is invariant under affine equivalences. -/
theorem IsPolynomiallyIntegrable.image_affineEquiv
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsPolynomiallyIntegrable K)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsPolynomiallyIntegrable (e '' K) := by
  have himg : e '' K = e 0 +ᵥ (e.linear '' K) := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    have he_eq (x : EuclideanSpace ℝ (Fin n)) : e x = e 0 + e.linear x := by
      have h := e.map_vadd 0 x
      simpa [vadd_eq_add, add_comm] using h
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩, by rw [← hxy, he_eq x]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, he_eq x]⟩⟩
  rw [himg]
  exact (hK.image_linearEquiv e.linear).vadd (e 0)

/-- The radical-polynomial Radon transform property is invariant under affine equivalences. -/
theorem HasRadicalPolynomialRadonTransform.image_affineEquiv
    {K : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (hK : HasRadicalPolynomialRadonTransform K m)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    HasRadicalPolynomialRadonTransform (e '' K) m := by
  have himg : e '' K = e 0 +ᵥ (e.linear '' K) := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    have he_eq (x : EuclideanSpace ℝ (Fin n)) : e x = e 0 + e.linear x := by
      have h := e.map_vadd 0 x
      simpa [vadd_eq_add, add_comm] using h
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩, by rw [← hxy, he_eq x]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, he_eq x]⟩⟩
  rw [himg]
  exact (hK.image_linearEquiv e.linear).vadd (e 0)

end PredicatesAndConjecture

section UnitBallAndEllipsoids

open InnerProductSpace Module Polynomial
open scoped RealInnerProductSpace

/-- Volume of the closed unit ball in $\mathbb{R}^{n-1}$, serving as the normalizing factor for
hyperplane sections of the unit ball in $\mathbb{R}^n$. -/
noncomputable def unitBallSectionFactor (n : ℕ) : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)

/-- Definitional unfolding of `MeasureTheory.unitBallSectionFactor`. -/
lemma unitBallSectionFactor_def :
    unitBallSectionFactor = fun n : ℕ ↦
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by rfl

/-- Pointwise evaluation of `MeasureTheory.unitBallSectionFactor`. -/
@[simp, grind =] theorem unitBallSectionFactor_apply (n : ℕ) :
    unitBallSectionFactor n =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by rfl

private lemma zero_mem_parallelepiped {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) : (0 : E) ∈ parallelepiped v :=
  (mem_parallelepiped_iff v 0).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

private lemma volume_univ_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Subsingleton E] : (volume : Measure E) Set.univ = 1 := by
  have hpar : parallelepiped (stdOrthonormalBasis ℝ E) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦
      Subsingleton.elim x 0 ▸ zero_mem_parallelepiped (stdOrthonormalBasis ℝ E)
  rw [← hpar, (stdOrthonormalBasis ℝ E).volume_parallelepiped]

/-- The unit-ball section factor `unitBallSectionFactor n` is strictly positive for every $n$. -/
theorem unitBallSectionFactor_pos (n : ℕ) : 0 < unitBallSectionFactor n := by
  rw [unitBallSectionFactor_apply]
  refine ENNReal.toReal_pos ?_
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1).measure_lt_top.ne
  exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self one_pos⟩)
    (measure_mono Metric.ball_subset_closedBall) |>.ne'

/-- Explicit unit-ball section factor in dimension $1$: `unitBallSectionFactor 1 = 1`. -/
theorem unitBallSectionFactor_one : unitBallSectionFactor 1 = 1 := by
  rw [unitBallSectionFactor_apply, Measure.real_def, show (1 : ℕ) - 1 = 0 from rfl]
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b ↦ by ext i; exact Fin.elim0 i⟩
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      rw [Subsingleton.elim x 0]
      exact Metric.mem_closedBall_self zero_le_one
  rw [hball, volume_univ_of_subsingleton, ENNReal.toReal_one]

/-- Explicit unit-ball section factor in dimension $2$: `unitBallSectionFactor 2 = 2`. -/
theorem unitBallSectionFactor_two : unitBallSectionFactor 2 = 2 := by
  rw [unitBallSectionFactor_apply, Measure.real_def, EuclideanSpace.volume_closedBall]
  have hgam : Real.Gamma ((Fintype.card (Fin (2 - 1)) : ℝ) / 2 + 1) = √Real.pi / 2 := by
    simp only [Fintype.card_fin, Nat.add_one_sub_one, Nat.cast_one]
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hgam]
  simp only [Fintype.card_fin, Nat.add_one_sub_one, ENNReal.ofReal_one, pow_one, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]

/-- Explicit unit-ball section factor in dimension $3$: `unitBallSectionFactor 3 = π`. -/
theorem unitBallSectionFactor_three : unitBallSectionFactor 3 = Real.pi := by
  rw [unitBallSectionFactor_apply, Measure.real_def, EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_nonneg]

private lemma finrank_orthogonalHyperplane {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) :
    finrank ℝ (orthogonalHyperplane ξ) = n - 1 := by
  have hne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
  have hspan : finrank ℝ (ℝ ∙ ξ) = 1 := finrank_span_singleton hne
  have heuc : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  change finrank ℝ (ℝ ∙ ξ) + finrank ℝ (orthogonalHyperplane ξ) =
    finrank ℝ (EuclideanSpace ℝ (Fin n)) at hsum
  omega

/-- Sectional volume of the closed unit ball in $\mathbb{R}^n$ for $|t| \le 1$ and $\|\xi\| = 1$. -/
theorem sectionalVolume_closedBall_zero_one_of_abs_le {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : |t| ≤ 1) :
    sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t =
      unitBallSectionFactor n * (Real.sqrt (1 - t ^ 2)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hzero : ξ = 0 := Subsingleton.elim ξ 0
    rw [hzero, norm_zero] at hξ
    norm_num at hξ
  have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
  let r : ℝ := Real.sqrt (1 - t ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hset : {y : ↥(orthogonalHyperplane ξ) |
      t • ξ + y.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} =
      Metric.closedBall (0 : ↥(orthogonalHyperplane ξ)) r := by
    ext y
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have horth : ⟪t • ξ, y.1⟫_ℝ = 0 := by
      rw [inner_smul_left, conj_trivial, real_inner_comm,
        (mem_orthogonalHyperplane_iff ξ y.1).mp y.2, mul_zero]
    have hsq : ‖t • ξ + y.1‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hξ, mul_one,
        sq_abs, Submodule.norm_coe]
    have hnorm_iff : ‖t • ξ + y.1‖ ≤ 1 ↔ ‖t • ξ + y.1‖ ^ 2 ≤ 1 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg (t • ξ + y.1)],
       fun h ↦ by nlinarith [norm_nonneg (t • ξ + y.1)]⟩
    have hy_iff : ‖y‖ ≤ r ↔ ‖y‖ ^ 2 ≤ r ^ 2 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg y],
       fun h ↦ by nlinarith [norm_nonneg y]⟩
    rw [hnorm_iff, hsq, hy_iff, Real.sq_sqrt hnn]
    constructor <;> intro h <;> linarith
  have hdim := finrank_orthogonalHyperplane hξ
  by_cases heq1 : n = 1
  · subst heq1
    have hsub : Subsingleton ↥(orthogonalHyperplane ξ) :=
      Module.finrank_zero_iff.mp hdim
    have hball : Metric.closedBall (0 : ↥(orthogonalHyperplane ξ)) r = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ by
        rw [Subsingleton.elim y 0]
        exact Metric.mem_closedBall_self hr
    rw [sectionalVolume_apply, hset, hball, Measure.real_def, volume_univ_of_subsingleton,
      ENNReal.toReal_one, unitBallSectionFactor_one, Nat.sub_self, pow_zero, mul_one]
  · have hn2 : 2 ≤ n := by omega
    have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial ↥(orthogonalHyperplane ξ) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [sectionalVolume_apply, hset, Measure.real_def, InnerProductSpace.volume_closedBall, hdim]
    have hunit : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) =
        ENNReal.ofReal (√Real.pi ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) / 2 + 1)) := by
      rw [EuclideanSpace.volume_closedBall]
      simp
    rw [← hunit, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ← Measure.real_def, ← unitBallSectionFactor_apply, mul_comm]

/-- Sectional volume of the closed unit ball vanishes for $1 < |t|$. -/
theorem sectionalVolume_closedBall_zero_one_of_one_lt_abs {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 1 < |t|) :
    sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t = 0 :=
  sectionalVolume_eq_zero_of_subset_closedBall Set.Subset.rfl hξ ht

/-- Full sectional volume profile of the closed unit ball in $\mathbb{R}^n$. -/
theorem sectionalVolume_closedBall_zero_one {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t =
      if |t| ≤ 1 then unitBallSectionFactor n * (Real.sqrt (1 - t ^ 2)) ^ (n - 1) else 0 := by
  split_ifs with ht
  · exact sectionalVolume_closedBall_zero_one_of_abs_le hξ ht
  · exact sectionalVolume_closedBall_zero_one_of_one_lt_abs hξ (lt_of_not_ge ht)

private lemma natDegree_C_mul_one_sub_X_sq_pow {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    (C c * (1 - X ^ 2) ^ k).natDegree = 2 * k := by
  have hbase : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, add_comm]
    have hdeg : (-X ^ 2 : ℝ[X]).natDegree = 2 := by simp
    have hlt : (1 : ℝ[X]).natDegree < (-X ^ 2 : ℝ[X]).natDegree := by simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg]
  have hpow_ne : (1 - X ^ 2 : ℝ[X]) ^ k ≠ 0 := by
    refine pow_ne_zero k ?_
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hbase
    norm_num at hbase
  have hpow : ((1 - X ^ 2 : ℝ[X]) ^ k).natDegree = 2 * k := by
    rw [Polynomial.natDegree_pow, hbase, mul_comm]
  rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) hpow_ne, Polynomial.natDegree_C,
    zero_add, hpow]

/-- In odd dimension $n$, the sectional volume of the closed unit ball is given on $[-1, 1]$
(and on its nonvanishing set) by a polynomial of exact `natDegree = n - 1`. -/
theorem sectionalVolume_closedBall_zero_one_odd {n : ℕ} (hn : Odd n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) :
    ∃ P : ℝ[X], P.natDegree = n - 1 ∧
      (∀ t : ℝ, |t| ≤ 1 →
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t = P.eval t) ∧
      (∀ t : ℝ,
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t ≠ 0 →
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t = P.eval t) := by
  obtain ⟨k, rfl⟩ := hn
  refine ⟨C (unitBallSectionFactor (2 * k + 1)) * (1 - X ^ 2) ^ k, ?_, ?_, ?_⟩
  · simpa [Nat.add_sub_cancel] using
      natDegree_C_mul_one_sub_X_sq_pow (unitBallSectionFactor_pos (2 * k + 1)).ne' k
  · intro t ht
    rw [sectionalVolume_closedBall_zero_one_of_abs_le hξ ht]
    have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
    have hpow : (Real.sqrt (1 - t ^ 2)) ^ (2 * k + 1 - 1) = (1 - t ^ 2) ^ k := by
      rw [Nat.add_sub_cancel, pow_mul, Real.sq_sqrt hnn]
    rw [hpow]
    simp
  · intro t ht
    have hle : |t| ≤ 1 := by
      by_contra hgt
      exact ht (sectionalVolume_closedBall_zero_one_of_one_lt_abs hξ (lt_of_not_ge hgt))
    rw [sectionalVolume_closedBall_zero_one_of_abs_le hξ hle]
    have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp hle]
    have hpow : (Real.sqrt (1 - t ^ 2)) ^ (2 * k + 1 - 1) = (1 - t ^ 2) ^ k := by
      rw [Nat.add_sub_cancel, pow_mul, Real.sq_sqrt hnn]
    rw [hpow]
    simp

/-- In odd dimension $n$, the closed unit ball is polynomially integrable. -/
theorem isPolynomiallyIntegrable_closedBall_zero_one_odd {n : ℕ} (hn : Odd n) :
    IsPolynomiallyIntegrable (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  intro ξ hξ
  obtain ⟨P, _, _, hP⟩ := sectionalVolume_closedBall_zero_one_odd hn hξ
  exact ⟨P, hP⟩

/-- For any dimension $n$, the square of the sectional volume of the closed unit ball is given
on $[-1, 1]$ (and on its nonvanishing set) by a polynomial of exact `natDegree = 2 * (n - 1)` when
$\|\xi\| = 1$. -/
theorem sq_sectionalVolume_closedBall_zero_one {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) :
    ∃ P : ℝ[X], P.natDegree = 2 * (n - 1) ∧
      (∀ t : ℝ, |t| ≤ 1 →
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t ^ 2 =
          P.eval t) ∧
      (∀ t : ℝ,
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t ≠ 0 →
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ξ t ^ 2 =
          P.eval t) := by
  refine ⟨C (unitBallSectionFactor n ^ 2) * (1 - X ^ 2) ^ (n - 1), ?_, ?_, ?_⟩
  · exact natDegree_C_mul_one_sub_X_sq_pow
      (sq_pos_of_pos (unitBallSectionFactor_pos n)).ne' (n - 1)
  · intro t ht
    rw [sectionalVolume_closedBall_zero_one_of_abs_le hξ ht, _root_.mul_pow, ← pow_mul,
      mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (by nlinarith [abs_le.mp ht])]
    simp
  · intro t ht
    have hle : |t| ≤ 1 := by
      by_contra hgt
      exact ht (sectionalVolume_closedBall_zero_one_of_one_lt_abs hξ (lt_of_not_ge hgt))
    rw [sectionalVolume_closedBall_zero_one_of_abs_le hξ hle, _root_.mul_pow, ← pow_mul,
      mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (by nlinarith [abs_le.mp hle])]
    simp

/-- The closed unit ball in $\mathbb{R}^n$ has radical-polynomial Radon transform of order $2$. -/
theorem hasRadicalPolynomialRadonTransform_two_closedBall_zero_one (n : ℕ) :
    HasRadicalPolynomialRadonTransform
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) 2 := by
  refine ⟨by norm_num, fun ξ hξ ↦ ?_⟩
  obtain ⟨P, _, _, hP⟩ := sq_sectionalVolume_closedBall_zero_one hξ
  exact ⟨P, hP⟩

/-- Every affine ellipsoid $E \subseteq \mathbb{R}^n$ has a radical-polynomial Radon transform of
order $2$. -/
theorem hasRadicalPolynomialRadonTransform_two_of_isEllipsoid {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : Convex.IsEllipsoid E) :
    HasRadicalPolynomialRadonTransform E 2 := by
  obtain ⟨e, rfl⟩ := hE
  exact (hasRadicalPolynomialRadonTransform_two_closedBall_zero_one n).image_affineEquiv e

/-- In odd dimension $n$, every affine ellipsoid $E \subseteq \mathbb{R}^n$ is polynomially
integrable. -/
theorem isPolynomiallyIntegrable_of_isEllipsoid_odd {n : ℕ} (hn : Odd n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : Convex.IsEllipsoid E) :
    IsPolynomiallyIntegrable E := by
  obtain ⟨e, rfl⟩ := hE
  exact (isPolynomiallyIntegrable_closedBall_zero_one_odd hn).image_affineEquiv e

end UnitBallAndEllipsoids

section Witnesses

open InnerProductSpace Polynomial
open scoped RealInnerProductSpace

/-- Concrete $n = 2$ unit-ball witness: $A_B(\xi, t) = 2\sqrt{1 - t^2}$ on $[-1, 1]$, its square
$4(1 - t^2)$ has exact `natDegree = 2 ≠ 1`, and $B$ has radical-polynomial Radon transform of
order $2$. -/
theorem sectionalVolume_closedBall_fin_two_witness
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    (∀ t : ℝ, |t| ≤ 1 →
      sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ξ t =
        2 * Real.sqrt (1 - t ^ 2)) ∧
    (∃ P : ℝ[X], P.natDegree = 2 ∧ P.natDegree ≠ 1 ∧
      (∀ t : ℝ, |t| ≤ 1 →
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ξ t ^ 2 =
          P.eval t) ∧
      (∀ t : ℝ,
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ξ t ≠ 0 →
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ξ t ^ 2 =
          P.eval t)) ∧
    HasRadicalPolynomialRadonTransform
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 := by
  refine ⟨fun t ht ↦ ?_, ?_, hasRadicalPolynomialRadonTransform_two_closedBall_zero_one 2⟩
  · rw [sectionalVolume_closedBall_zero_one_of_abs_le hξ ht, unitBallSectionFactor_two]
    simp
  · obtain ⟨P, hdeg, hIcc, hnz⟩ := sq_sectionalVolume_closedBall_zero_one (n := 2) hξ
    refine ⟨P, by simpa using hdeg, by rw [hdeg]; decide, hIcc, hnz⟩

/-- Negative witness in $n = 2$: the closed unit disk is not polynomially integrable. -/
theorem not_isPolynomiallyIntegrable_closedBall_fin_two :
    ¬ IsPolynomiallyIntegrable (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hpi
  let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  obtain ⟨P, hP⟩ := hpi ξ hξ
  have hsub : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (P ^ 2 - C 4 * (1 - X ^ 2)).eval t = 0 := by
    intro t ht
    have hlt : |t| < 1 := abs_lt.mpr ht
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hval : sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ξ t =
        2 * Real.sqrt (1 - t ^ 2) := by
      rw [sectionalVolume_closedBall_zero_one_of_abs_le hξ hlt.le, unitBallSectionFactor_two]
      simp
    have hnz : sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ξ t ≠ 0 := by
      rw [hval]
      exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr h1)
    have hPt := hP t hnz
    rw [hval] at hPt
    have hsq : P.eval t ^ 2 = 4 * (1 - t ^ 2) := by
      rw [← hPt, _root_.mul_pow, Real.sq_sqrt h1.le]
      norm_num
    simp [Polynomial.eval_sub, hsq]
  have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  have hzero : P ^ 2 - C 4 * (1 - X ^ 2) = 0 := by
    by_contra hne
    exact hinf ((Polynomial.finite_setOfPred_isRoot hne).subset fun t ht ↦ hsub t ht)
  have heq : P ^ 2 = C 4 * (1 - X ^ 2) := sub_eq_zero.mp hzero
  have hdeg2 : (C 4 * (1 - X ^ 2) : ℝ[X]).natDegree = 2 := by
    simpa using natDegree_C_mul_one_sub_X_sq_pow (by norm_num : (4 : ℝ) ≠ 0) 1
  have hdegP : P.natDegree = 1 := by
    have hPne : P ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at heq
      rw [← heq, Polynomial.natDegree_zero] at hdeg2
      norm_num at hdeg2
    have hdeg_sq : (P ^ 2).natDegree = 2 * P.natDegree := by
      rw [Polynomial.natDegree_pow, mul_comm]
    rw [heq, hdeg2] at hdeg_sq
    omega
  have hlead := congrArg Polynomial.leadingCoeff heq
  rw [Polynomial.leadingCoeff_pow] at hlead
  have hlead_rhs : (C 4 * (1 - X ^ 2) : ℝ[X]).leadingCoeff = -4 := by
    rw [Polynomial.leadingCoeff, hdeg2]
    norm_num [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]
  rw [hlead_rhs] at hlead
  nlinarith [sq_nonneg P.leadingCoeff]

/-- Concrete $n = 3$ unit-ball witness: $A_B(\xi, t) = \pi(1 - t^2)$ on $[-1, 1]$ has exact
`natDegree = 2 ≠ 1`, and $B$ is polynomially integrable. -/
theorem sectionalVolume_closedBall_fin_three_witness
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) :
    (∀ t : ℝ, |t| ≤ 1 →
      sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ξ t =
        Real.pi * (1 - t ^ 2)) ∧
    (∃ P : ℝ[X], P.natDegree = 2 ∧ P.natDegree ≠ 1 ∧
      (∀ t : ℝ, |t| ≤ 1 →
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ξ t = P.eval t) ∧
      (∀ t : ℝ,
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ξ t ≠ 0 →
        sectionalVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ξ t = P.eval t)) ∧
    IsPolynomiallyIntegrable (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun t ht ↦ ?_, ?_, isPolynomiallyIntegrable_closedBall_zero_one_odd ⟨1, rfl⟩⟩
  · rw [sectionalVolume_closedBall_zero_one_of_abs_le hξ ht, unitBallSectionFactor_three,
      show (3 : ℕ) - 1 = 2 from rfl, Real.sq_sqrt (by nlinarith [abs_le.mp ht])]
  · obtain ⟨P, hdeg, hIcc, hnz⟩ :=
      sectionalVolume_closedBall_zero_one_odd (n := 3) ⟨1, rfl⟩ hξ
    refine ⟨P, by simpa using hdeg, by rw [hdeg]; decide, hIcc, hnz⟩

/-- Non-vacuity witness: for every $n \ge 1$, the closed unit ball in $\mathbb{R}^n$ satisfies all
hypotheses and the conclusion of `RadicalPolynomialSectionalConjecture n`. -/
theorem closedBall_zero_one_satisfies_conjecture_hypotheses {n : ℕ} (hn : 1 ≤ n) :
    let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
    IsCompact K ∧ (interior K).Nonempty ∧ IsConnected K ∧ closure (interior K) = K ∧
      EuclideanGeometry.HasSmoothBoundary (⊤ : WithTop ℕ∞) (interior K) ∧
      (∃ m : ℕ, HasRadicalPolynomialRadonTransform K m) ∧ Convex.IsEllipsoid K := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ)]
    simp only [finrank_euclideanSpace_fin]
    omega
  have hint : interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    interior_closedBall 0 one_ne_zero
  refine ⟨isCompact_closedBall 0 1, ?_, ?_, ?_, ?_,
    ⟨2, hasRadicalPolynomialRadonTransform_two_closedBall_zero_one n⟩,
    Convex.isEllipsoid_closedBall_one⟩
  · rw [hint]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  · exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  · rw [hint]
    exact closure_ball 0 one_ne_zero
  · rw [hint]
    exact EuclideanGeometry.hasSmoothBoundary_ball 0 one_pos

end Witnesses

end MeasureTheory
