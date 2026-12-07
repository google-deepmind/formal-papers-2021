module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Measure Equivalence and Polar Coordinates on `ℝ²`

Helper module providing the Lebesgue measure equivalence `ℝ² ≃ᵐ ℝ × ℝ`, the polar-coordinate
change-of-variables formula `integral_eq_polar2D` and integrability equivalence
`integrableOn_polar2D_iff`, together with radial integrability bounds (`log ‖·‖` on balls,
the Cauchy kernel `2 / (‖·‖² + 1)²`, and `‖·‖⁻⁴` outside balls) used in the proof of Wente's
inequality.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- First standard coordinate unit vector in `ℝ²`. -/
@[expose] def wBasisX : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Unfolding equality for `wBasisX`. -/
lemma wBasisX_def : wBasisX = EuclideanSpace.single 0 1 := rfl

/-- Second standard coordinate unit vector in `ℝ²`. -/
@[expose] def wBasisY : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- Unfolding equality for `wBasisY`. -/
lemma wBasisY_def : wBasisY = EuclideanSpace.single 1 1 := rfl

@[simp]
lemma wBasisX_zero : wBasisX 0 = 1 := by simp [wBasisX]

@[simp]
lemma wBasisX_one : wBasisX 1 = 0 := by simp [wBasisX]

@[simp]
lemma wBasisY_zero : wBasisY 0 = 0 := by simp [wBasisY]

@[simp]
lemma wBasisY_one : wBasisY 1 = 1 := by simp [wBasisY]

lemma norm_wBasisX : ‖wBasisX‖ = 1 := by simp [wBasisX, PiLp.norm_single]

lemma norm_wBasisY : ‖wBasisY‖ = 1 := by simp [wBasisY, PiLp.norm_single]

/-- Measurable equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
@[expose] def e2ProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma measurePreserving_e2ProdEquiv :
    MeasurePreserving e2ProdEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (ℝ × ℝ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
      (volume : Measure E2) (volume : Measure (Fin 2 → ℝ)) :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin 2 ↦ ℝ)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure (ℝ × ℝ)) :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

lemma e2ProdEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) : e2ProdEquiv x = (x 0, x 1) := rfl

lemma e2ProdEquiv_symm_apply (p : ℝ × ℝ) :
    e2ProdEquiv.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

lemma integral_e2_eq_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : EuclideanSpace ℝ (Fin 2) → F) :
    ∫ x : EuclideanSpace ℝ (Fin 2), h x = ∫ p : ℝ × ℝ, h (WithLp.toLp 2 ![p.1, p.2]) := by
  have hmp := measurePreserving_e2ProdEquiv.symm
  rw [← hmp.integral_comp' (g := h)]
  congr 1

lemma setIntegral_e2_eq_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (h : EuclideanSpace ℝ (Fin 2) → F) :
    ∫ x in e2ProdEquiv ⁻¹' s, h x = ∫ p in s, h (WithLp.toLp 2 ![p.1, p.2]) := by
  have hmp := measurePreserving_e2ProdEquiv.symm
  have himg : (e2ProdEquiv.symm '' s) = e2ProdEquiv ⁻¹' s := by
    ext x
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ by subst hpx; simpa using hp,
      fun hx ↦ ⟨e2ProdEquiv x, hx, by simp⟩⟩
  rw [← himg, hmp.setIntegral_image_emb e2ProdEquiv.symm.measurableEmbedding h s]
  refine setIntegral_congr_fun hs fun p _ ↦ ?_
  simp [e2ProdEquiv_symm_apply]

/-- Planar point `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def polarPt (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

/-- Unfolding equality for `polarPt`. -/
lemma polarPt_def (r θ : ℝ) :
    polarPt r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := rfl

private def polarMap (p : E2) : E2 :=
  polarPt (p 0) (p 1)

private def polarSet : Set E2 :=
  {p : E2 | 0 < p 0 ∧ -Real.pi < p 1 ∧ p 1 < Real.pi}

private lemma measurableSet_polarSet : MeasurableSet polarSet := by
  have h0 : IsOpen {p : E2 | 0 < p 0} :=
    isOpen_Ioi.preimage (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).continuous
  have h1 : IsOpen {p : E2 | -Real.pi < p 1 ∧ p 1 < Real.pi} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).continuous
  exact (h0.inter h1).measurableSet

lemma norm_polarPt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarPt r θ‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [polarPt, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  rw [h, Real.sqrt_sq hr]

private lemma injOn_polarMap : Set.InjOn polarMap polarSet := by
  intro p hp q hq hpq
  have hp0 : 0 < p 0 := hp.1
  have hq0 : 0 < q 0 := hq.1
  have hnorm : ‖polarMap p‖ = ‖polarMap q‖ := by rw [hpq]
  dsimp only [polarMap] at hnorm hpq
  rw [norm_polarPt hp0.le, norm_polarPt hq0.le] at hnorm
  have hr : p 0 = q 0 := hnorm
  have h0 : p 0 * Real.cos (p 1) = q 0 * Real.cos (q 1) := by
    have := congr_arg (fun v : E2 ↦ v 0) hpq
    simpa [polarPt] using this
  have h1 : p 0 * Real.sin (p 1) = q 0 * Real.sin (q 1) := by
    have := congr_arg (fun v : E2 ↦ v 1) hpq
    simpa [polarPt] using this
  rw [hr] at h0 h1
  have hcos : Real.cos (p 1) = Real.cos (q 1) := mul_left_cancel₀ hq0.ne' h0
  have hsin : Real.sin (p 1) = Real.sin (q 1) := mul_left_cancel₀ hq0.ne' h1
  have hθ : p 1 = q 1 := by
    by_cases hp_nonneg : 0 ≤ p 1
    · by_cases hq_nonneg : 0 ≤ q 1
      · exact Real.injOn_cos ⟨hp_nonneg, hp.2.2.le⟩ ⟨hq_nonneg, hq.2.2.le⟩ hcos
      · have hq_neg : q 1 < 0 := lt_of_not_ge hq_nonneg
        have hsin_q : Real.sin (q 1) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt hq_neg hq.2.1
        have hsin_p : 0 ≤ Real.sin (p 1) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hp_nonneg hp.2.2.le
        linarith
    · have hp_neg : p 1 < 0 := lt_of_not_ge hp_nonneg
      by_cases hq_nonneg : 0 ≤ q 1
      · have hsin_p : Real.sin (p 1) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt hp_neg hp.2.1
        have hsin_q : 0 ≤ Real.sin (q 1) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hq_nonneg hq.2.2.le
        linarith
      · have hq_neg : q 1 < 0 := lt_of_not_ge hq_nonneg
        have hcos_neg : Real.cos (-p 1) = Real.cos (-q 1) := by simpa [Real.cos_neg] using hcos
        have heq := Real.injOn_cos ⟨by linarith, by linarith [hp.2.1]⟩
          ⟨by linarith, by linarith [hq.2.1]⟩ hcos_neg
        linarith
  ext i; fin_cases i <;> [exact hr; exact hθ]

private noncomputable def polarFDeriv (p : E2) : E2 →L[ℝ] E2 :=
  ((Real.cos (p 1) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) -
      (p 0 * Real.sin (p 1)) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)).smulRight wBasisX) +
  ((Real.sin (p 1) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) +
      (p 0 * Real.cos (p 1)) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)).smulRight wBasisY)

private lemma hasFDerivAt_polarMap (p : E2) : HasFDerivAt polarMap (polarFDeriv p) p := by
  have h0 : HasFDerivAt (fun q : E2 ↦ q 0 * Real.cos (q 1))
      (Real.cos (p 1) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) -
        (p 0 * Real.sin (p 1)) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)) p := by
    have ha := (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt (x := p)
    have hb := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p
      (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt
    refine (ha.mul hb).congr_fderiv ?_
    ext v
    simp [sub_eq_add_neg]
    ring
  have h1 : HasFDerivAt (fun q : E2 ↦ q 0 * Real.sin (q 1))
      (Real.sin (p 1) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) +
        (p 0 * Real.cos (p 1)) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)) p := by
    have ha := (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt (x := p)
    have hb := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p
      (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt
    refine (ha.mul hb).congr_fderiv ?_
    ext v
    simp
    ring
  have hpolar : polarMap = fun q : E2 ↦
      (q 0 * Real.cos (q 1)) • wBasisX + (q 0 * Real.sin (q 1)) • wBasisY := by
    funext q; ext i; fin_cases i <;> simp [polarMap, polarPt]
  rw [hpolar]
  exact (h0.smul_const wBasisX).add (h1.smul_const wBasisY)

private lemma det_polarFDeriv (p : E2) : (polarFDeriv p).det = p 0 := by
  change LinearMap.det (polarFDeriv p : E2 →ₗ[ℝ] E2) = p 0
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis (polarFDeriv p : E2 →ₗ[ℝ] E2)]
  have hm : LinearMap.toMatrix b.toBasis b.toBasis (polarFDeriv p : E2 →ₗ[ℝ] E2) =
      !![Real.cos (p 1), -(p 0 * Real.sin (p 1));
         Real.sin (p 1), p 0 * Real.cos (p 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, polarFDeriv, b]
  rw [hm, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc Real.cos (p 1) * (p 0 * Real.cos (p 1)) - -(p 0 * Real.sin (p 1)) * Real.sin (p 1)
      = p 0 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by ring
    _ = p 0 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma volume_compl_polarMap_image_eq_zero :
    volume (polarMap '' polarSet)ᶜ = 0 := by
  have hsub : (polarMap '' polarSet)ᶜ ⊆ {w : E2 | ⟪w, wBasisY⟫_ℝ = 0} := by
    intro w hw
    change w ∉ polarMap '' polarSet at hw
    by_contra hne
    have hwy : w 1 ≠ 0 := by
      intro h0
      apply hne
      simp [EuclideanSpace.inner_eq_star_dotProduct, h0]
    let z : ℂ := ⟨w 0, w 1⟩
    have hz : z ≠ 0 := fun h0 ↦ hwy (by simpa [z] using congr_arg Complex.im h0)
    have harg_ne_pi : Complex.arg z ≠ Real.pi := by
      intro hpi
      have him := (Complex.arg_eq_pi_iff.mp hpi).2
      exact hwy (by simpa [z] using him)
    have harg_mem : -Real.pi < Complex.arg z ∧ Complex.arg z < Real.pi :=
      ⟨lt_of_le_of_ne (Complex.neg_pi_lt_arg z).le (fun h ↦ (Complex.neg_pi_lt_arg z).ne h),
        lt_of_le_of_ne (Complex.arg_le_pi z) harg_ne_pi⟩
    apply hw
    refine ⟨WithLp.toLp 2 ![‖z‖, Complex.arg z],
      ⟨norm_pos_iff.mpr hz, harg_mem.1, harg_mem.2⟩, ?_⟩
    ext i
    fin_cases i
    · have := Complex.norm_mul_cos_arg z
      simp [polarMap, polarPt, z] at this ⊢
    · have := Complex.norm_mul_sin_arg z
      simp [polarMap, polarPt, z] at this ⊢
  refine measure_mono_null hsub ?_
  exact Measure.addHaar_setOf_inner_eq volume (by
    intro h0
    have := congr_arg (fun v : E2 ↦ v 1) h0
    simp at this) 0

lemma integral_eq_polar2D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : EuclideanSpace ℝ (Fin 2) → F} (hh : Integrable h volume) :
    ∫ w : EuclideanSpace ℝ (Fin 2), h w =
      ∫ r in Ioi (0 : ℝ), r • ∫ θ in (-Real.pi)..Real.pi, h (polarPt r θ) := by
  have hm_img : MeasurableSet (polarMap '' polarSet) :=
    measurable_image_of_fderivWithin measurableSet_polarSet
      (fun p _ ↦ (hasFDerivAt_polarMap p).hasFDerivWithinAt) injOn_polarMap
  have h1 : ∫ w : E2, h w = ∫ w in polarMap '' polarSet, h w := by
    rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
        ← integral_indicator hm_img]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr volume_compl_polarMap_image_eq_zero] with w hw
    have hwm : w ∈ polarMap '' polarSet := by simpa using hw
    simp [hwm]
  have h2 : ∫ w in polarMap '' polarSet, h w =
      ∫ p in polarSet, (p 0) • h (polarMap p) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_polarSet
      (fun p _ ↦ (hasFDerivAt_polarMap p).hasFDerivWithinAt) injOn_polarMap h]
    refine setIntegral_congr_fun measurableSet_polarSet fun p hp ↦ ?_
    rw [det_polarFDeriv p, abs_of_pos hp.1]
  have h3 : polarSet = e2ProdEquiv ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    ext p; rfl
  have h4 : ∫ p in polarSet, (p 0) • h (polarMap p) =
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, q.1 • h (polarPt q.1 q.2) := by
    rw [h3, setIntegral_e2_eq_prod (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ ↦ ?_
    simp [polarMap]
  have hint_polar : IntegrableOn (fun p : E2 ↦ (p 0) • h (polarMap p)) polarSet volume := by
    have := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_polarSet (fun p _ ↦ (hasFDerivAt_polarMap p).hasFDerivWithinAt)
      injOn_polarMap h).mp hh.integrableOn
    refine this.congr_fun (fun p hp ↦ ?_) measurableSet_polarSet
    dsimp only
    rw [det_polarFDeriv p, abs_of_pos hp.1]
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦ q.1 • h (polarPt q.1 q.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    change IntegrableOn (fun q : ℝ × ℝ ↦ q.1 • h (polarPt q.1 q.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume
    have hmp := measurePreserving_e2ProdEquiv.symm
    have heq : (e2ProdEquiv.symm ⁻¹' polarSet) = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by
      ext q; simp [polarSet, e2ProdEquiv_symm_apply]
    rw [← heq]
    have := (hmp.integrableOn_comp_preimage e2ProdEquiv.symm.measurableEmbedding
      (f := fun p : E2 ↦ (p 0) • h (polarMap p))).mpr hint_polar
    refine this.congr_fun (fun q _ ↦ ?_)
      (e2ProdEquiv.symm.measurable measurableSet_polarSet)
    simp [e2ProdEquiv_symm_apply, polarMap]
  rw [h1, h2, h4, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.prod_restrict, integral_prod _ hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [integral_smul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]

lemma integrableOn_polar2D_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ} :
    Integrable h volume ↔
      Integrable (fun q : ℝ × ℝ ↦ q.1 * h (polarPt q.1 q.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
  have hcompl : volume (polarMap '' polarSet)ᶜ = 0 := volume_compl_polarMap_image_eq_zero
  have h1 : Integrable h volume ↔ IntegrableOn h (polarMap '' polarSet) volume := by
    refine ⟨fun hh ↦ hh.integrableOn, fun hh ↦ ?_⟩
    rw [← integrableOn_univ]
    have huniv : (univ : Set E2) = (polarMap '' polarSet) ∪ (polarMap '' polarSet)ᶜ := by
      ext x; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]; exact em _
    rw [huniv]
    exact hh.union (IntegrableOn.of_measure_zero hcompl)
  have h2 : IntegrableOn h (polarMap '' polarSet) volume ↔
      IntegrableOn (fun p : E2 ↦ (p 0) * h (polarMap p)) polarSet volume := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_polarSet (fun p _ ↦ (hasFDerivAt_polarMap p).hasFDerivWithinAt)
      injOn_polarMap h]
    refine integrableOn_congr_fun (fun p hp ↦ ?_) measurableSet_polarSet
    dsimp only
    rw [det_polarFDeriv p, abs_of_pos hp.1, smul_eq_mul]
  have h3 : IntegrableOn (fun p : E2 ↦ (p 0) * h (polarMap p)) polarSet volume ↔
      Integrable (fun q : ℝ × ℝ ↦ q.1 * h (polarPt q.1 q.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have hmp := measurePreserving_e2ProdEquiv.symm
    have heq : (e2ProdEquiv.symm ⁻¹' polarSet) = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by
      ext q; simp [polarSet, e2ProdEquiv_symm_apply]
    rw [← hmp.integrableOn_comp_preimage e2ProdEquiv.symm.measurableEmbedding
      (f := fun p : E2 ↦ (p 0) * h (polarMap p)), heq]
    unfold IntegrableOn
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict]
    refine integrable_congr (ae_of_all _ fun q ↦ ?_)
    simp [e2ProdEquiv_symm_apply, polarMap]
  exact h1.trans (h2.trans h3)

lemma continuous_mul_log_Ici :
    Continuous (fun r : ℝ ↦ r * Real.log r) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 ((ε / 2) ^ 2), lt_min zero_lt_one (by positivity), fun t htlt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at htlt
    rw [Real.dist_eq, zero_mul, sub_zero]
    by_cases ht0 : t = 0
    · subst ht0; simpa using hε
    have habs_pos : 0 < |t| := abs_pos.mpr ht0
    have habs_lt1 : |t| < 1 := lt_of_lt_of_le htlt (min_le_left _ _)
    have habs_eps : |t| < (ε / 2) ^ 2 := lt_of_lt_of_le htlt (min_le_right _ _)
    have hsqrt : Real.sqrt |t| < ε / 2 := (Real.sqrt_lt' (by positivity)).2 habs_eps
    have hlog_neg : Real.log |t| < 0 := Real.log_neg habs_pos habs_lt1
    have hinv : -Real.log |t| = 2 * Real.log ((Real.sqrt |t|)⁻¹) := by
      rw [Real.log_inv, Real.log_sqrt habs_pos.le]; ring
    have hle : Real.log ((Real.sqrt |t|)⁻¹) ≤ (Real.sqrt |t|)⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.2 (Real.sqrt_pos.2 habs_pos))).trans
        (sub_le_self _ zero_le_one)
    have hmul : |t| * (-Real.log |t|) ≤ 2 * Real.sqrt |t| := by
      rw [hinv]
      calc |t| * (2 * Real.log ((Real.sqrt |t|)⁻¹))
          ≤ |t| * (2 * (Real.sqrt |t|)⁻¹) := by gcongr
        _ = 2 * (|t| * (Real.sqrt |t|)⁻¹) := by ring
        _ = 2 * Real.sqrt |t| := by
            have hs_ne : Real.sqrt |t| ≠ 0 := (Real.sqrt_pos.2 habs_pos).ne'
            field_simp [hs_ne]; rw [sq, Real.mul_self_sqrt habs_pos.le]
    rw [abs_mul, ← Real.log_abs t, abs_of_neg hlog_neg]
    linarith
  · exact continuousAt_id.mul (Real.continuousAt_log hr)

lemma integrableOn_log_norm_ball (R : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume := by
  by_cases hR : R ≤ 0
  · rw [Metric.ball_eq_empty.2 hR]
    exact integrableOn_empty
  have hRpos : 0 < R := lt_of_not_ge hR
  let h : E2 → ℝ := (ball (0 : E2) R).indicator (fun y ↦ Real.log ‖y‖)
  rw [← integrable_indicator_iff measurableSet_ball]
  change Integrable h volume
  rw [integrableOn_polar2D_iff]
  have hind : Integrable
      ((Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ ↦ q.1 * Real.log q.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 * Real.log q.1)
        (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) :=
      continuous_mul_log_Ici.continuousOn.comp continuousOn_fst (fun _ hq ↦ hq.1)
    have hint_box : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 * Real.log q.1)
        (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) volume :=
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    unfold IntegrableOn at hint_box
    rw [integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
    change IntegrableOn (fun q : ℝ × ℝ ↦ q.1 * Real.log q.1)
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))
    unfold IntegrableOn
    rw [Measure.prod_restrict,
        Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo)]
    have hsub : (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) ∩
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ⊆
        (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) := Set.inter_subset_left
    exact hint_box.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine hind.congr ?_
  have hae : ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))),
      q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
  filter_upwards [hae] with ⟨r, θ⟩ ⟨hr0, hθ⟩
  by_cases hrR : r < R
  · have hmem : polarPt r θ ∈ ball (0 : E2) R := by
      rw [mem_ball_zero_iff, norm_polarPt hr0.le]; exact hrR
    have hmem_prod : (r, θ) ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hr0, hrR⟩, hθ⟩
    dsimp only [h]
    rw [Set.indicator_of_mem hmem_prod, Set.indicator_of_mem hmem, norm_polarPt hr0.le]
  · have hnot : polarPt r θ ∉ ball (0 : E2) R := by
      rw [mem_ball_zero_iff, norm_polarPt hr0.le]; exact hrR
    have hnot_prod : (r, θ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi :=
      fun hq ↦ hrR hq.1.2
    dsimp only [h]
    rw [Set.indicator_of_notMem hnot_prod, Set.indicator_of_notMem hnot, mul_zero]

private lemma integrableOn_cauchyRadial :
    IntegrableOn (fun r : ℝ ↦ r * (2 / (r ^ 2 + 1) ^ 2)) (Ioi (0 : ℝ)) volume := by
  have hanti : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ ↦ -(r ^ 2 + 1)⁻¹) (x * (2 / (x ^ 2 + 1) ^ 2)) x := by
    intro x _
    have hne : x ^ 2 + 1 ≠ 0 := by positivity
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (1 : ℝ))
    convert hd.inv hne |>.neg using 1
    field_simp
  have hlim : Tendsto (fun r : ℝ ↦ -(r ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  exact integrableOn_Ioi_deriv_of_nonneg' hanti
    (fun x hx ↦ mul_nonneg (le_of_lt hx) (by positivity)) hlim

lemma integrable_cauchyKernel2D :
    Integrable (fun η : EuclideanSpace ℝ (Fin 2) ↦ 2 / (‖η‖ ^ 2 + 1) ^ 2) volume := by
  rw [integrableOn_polar2D_iff]
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (by simp)
  have hp := integrableOn_cauchyRadial.mul_prod hconst
  refine hp.congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with ⟨r, θ⟩ ⟨hr, _⟩
  simp [norm_polarPt hr.le]

lemma integral_cauchyKernel2D :
    ∫ η : EuclideanSpace ℝ (Fin 2), 2 / (‖η‖ ^ 2 + 1) ^ 2 = 2 * Real.pi := by
  rw [integral_eq_polar2D integrable_cauchyKernel2D]
  have h1 : ∀ r ∈ Ioi (0 : ℝ),
      r • ∫ θ in (-Real.pi)..Real.pi, 2 / (‖polarPt r θ‖ ^ 2 + 1) ^ 2 =
        (2 * Real.pi) * (r * (2 / (r ^ 2 + 1) ^ 2)) := by
    intro r hr
    rw [smul_eq_mul]
    have hcon : ∫ θ in (-Real.pi)..Real.pi, 2 / (‖polarPt r θ‖ ^ 2 + 1) ^ 2 =
        (2 * Real.pi) * (2 / (r ^ 2 + 1) ^ 2) := by
      have : ∀ θ, 2 / (‖polarPt r θ‖ ^ 2 + 1) ^ 2 = 2 / (r ^ 2 + 1) ^ 2 := fun θ ↦ by
        rw [norm_polarPt hr.le]
      simp_rw [this, intervalIntegral.integral_const, sub_neg_eq_add, two_mul, smul_eq_mul]
    rw [hcon]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
  have hanti : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ ↦ -(r ^ 2 + 1)⁻¹) (x * (2 / (x ^ 2 + 1) ^ 2)) x := by
    intro x _
    have hne : x ^ 2 + 1 ≠ 0 := by positivity
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (1 : ℝ))
    convert hd.inv hne |>.neg using 1
    field_simp
  have hlim : Tendsto (fun r : ℝ ↦ -(r ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun r : ℝ ↦ -(r ^ 2 + 1)⁻¹) (f' := fun r : ℝ ↦ r * (2 / (r ^ 2 + 1) ^ 2))
    (a := (0 : ℝ)) hanti integrableOn_cauchyRadial hlim
  rw [hint]
  norm_num

lemma integrableOn_norm_rpow_neg_four_compl {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ (-4 : ℝ))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ volume := by
  let h : E2 → ℝ := (closedBall (0 : E2) R)ᶜ.indicator (fun z ↦ ‖z‖ ^ (-4 : ℝ))
  rw [← integrable_indicator_iff isClosed_closedBall.isOpen_compl.measurableSet]
  change Integrable h volume
  rw [integrableOn_polar2D_iff]
  have hind : Integrable
      ((fun q : ℝ × ℝ ↦ (Ioi R).indicator (fun r : ℝ ↦ r ^ (-3 : ℝ)) q.1 * (1 : ℝ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    refine Integrable.mul_prod ?_ (integrableOn_const (by simp))
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hsub : Ioi R ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hR.le
    change IntegrableOn (fun r : ℝ ↦ r ^ (-3 : ℝ)) (Ioi R) (volume.restrict (Ioi (0 : ℝ)))
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 hsub]
    have hanti : ∀ x ∈ Ici R,
        HasDerivAt (fun r : ℝ ↦ -(2 : ℝ)⁻¹ * r ^ (-2 : ℝ)) (x ^ (-3 : ℝ)) x := by
      intro x hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hR hx).ne'
      have hd := Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hx0)
      convert hd.const_mul (-(2 : ℝ)⁻¹) using 1
      norm_num; ring
    have hlim : Tendsto (fun r : ℝ ↦ -(2 : ℝ)⁻¹ * r ^ (-2 : ℝ)) atTop (𝓝 0) := by
      rw [← mul_zero (-(2 : ℝ)⁻¹)]
      exact (tendsto_rpow_neg_atTop (by norm_num)).const_mul _
    exact integrableOn_Ioi_deriv_of_nonneg' hanti
      (fun x hx ↦ Real.rpow_nonneg (le_trans hR.le (le_of_lt hx)) _) hlim
  refine hind.congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with ⟨r, θ⟩ ⟨hr0, _⟩
  by_cases hrR : R < r
  · have hmem : polarPt r θ ∈ (closedBall (0 : E2) R)ᶜ := by
      simp [norm_polarPt hr0.le, hrR]
    have hrR_mem : r ∈ Ioi R := hrR
    simp only [h, Set.indicator_of_mem hmem, Set.indicator_of_mem hrR_mem, mul_one,
      norm_polarPt hr0.le]
    rw [show (-4 : ℝ) = -1 + (-3 : ℝ) by norm_num, Real.rpow_add hr0, Real.rpow_neg_one]
    field_simp [hr0.ne']
  · have hnot : polarPt r θ ∉ (closedBall (0 : E2) R)ᶜ := by
      simp [norm_polarPt hr0.le, not_lt.1 hrR]
    have hrR_not : r ∉ Ioi R := hrR
    simp [h, hnot, hrR_not]

lemma volumeReal_closedBall_e2_le (r : ℝ) (hr : 0 ≤ r) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) ≤ 4 * r ^ 2 := by
  let S : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
  have hsub : closedBall (0 : E2) r ⊆ e2ProdEquiv ⁻¹' S := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have h0 : |x 0| ≤ r := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hx
    have h1 : |x 1| ≤ r := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1).trans hx
    exact ⟨abs_le.mp h0, abs_le.mp h1⟩
  have hmS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hvolS : volume S = ENNReal.ofReal (4 * r ^ 2) := by
    rw [show S = Icc (-r) r ×ˢ Icc (-r) r from rfl, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hle : volume (closedBall (0 : E2) r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
    calc volume (closedBall (0 : E2) r)
        ≤ volume (e2ProdEquiv ⁻¹' S) := measure_mono hsub
      _ = volume S := measurePreserving_e2ProdEquiv.measure_preimage hmS.nullMeasurableSet
      _ = ENNReal.ofReal (4 * r ^ 2) := hvolS
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

end Papers.arxiv_2104_01513
