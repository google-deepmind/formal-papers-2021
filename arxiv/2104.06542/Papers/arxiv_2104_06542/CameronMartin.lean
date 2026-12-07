module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Cameron--Martin Hilbert Space `C'_{a,b}[0, T]` and Derivative Operator `D`

This module formalizes the Cameron--Martin space `C'_{a,b}[0, T]` of paths
`w(t) = ∫_0^t z(s) db(s)` with `z ∈ L²_{a,b}[0, T]`, the derivative operator
`Dw(t) = w'(t) / b'(t)` (`\eqref{eq:Dt}`), its inverse `D⁻¹`, the inner product
`(w₁, w₂)_{C'_{a,b}}`, and the canonical drift and variance elements `a, b ∈ C'_{a,b}[0, T]`
from Section 1 of Jae Gil Choi, *Cameron--Storvick theorem associated with Gaussian paths on
function space* (`arXiv:2104.06542v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.06542».GBMPParams.integralOp`: integral operator
  `D⁻¹(z)(t) = ∫_0^t z(s) db(s)`.
* `Papers.«arxiv-2104.06542».GBMPParams.CameronMartinSpace`: the Cameron--Martin space
  `C'_{a,b}[0, T]`.
* `Papers.«arxiv-2104.06542».GBMPParams.CameronMartinSpace.derivOp`: the derivative operator
  `Dw(t) = w'(t) / b'(t)` (`\eqref{eq:Dt}`).
* `Papers.«arxiv-2104.06542».GBMPParams.CameronMartinSpace.driftElem`,
  `Papers.«arxiv-2104.06542».GBMPParams.CameronMartinSpace.varElem`: the drift path `a` and
  variance path `b` in `C'_{a,b}[0, T]`.
* `Papers.«arxiv-2104.06542».GBMPParams.cameronMartinInner`,
  `Papers.«arxiv-2104.06542».GBMPParams.cameronMartinNormSq`: inner product and squared norm on
  `C'_{a,b}[0, T]`.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 1 (`\label{sec:intro}`,
  lines 310--352, `\label{eq:Dt}`).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GBMPParams

variable (P : GBMPParams)

/-- Integral operator `D⁻¹(z)(t) = ∫_0^t z(s) db(s) = ∫_0^t z(s) b'(s) ds` producing a path in
`C_{a,b}[0, T]` from a function `z ∈ L²_{a,b}[0, T]`. -/
noncomputable def integralOp {z : ℝ → ℝ} (hz : P.IsMemL2ab z) : PathSpace P :=
  ⟨⟨fun t ↦ ∫ s in (0 : ℝ)..t.1, z s * P.bDeriv s, by
      have hint : IntegrableOn (fun s ↦ z s * P.bDeriv s) (uIcc 0 P.T) volume := by
        rw [uIcc_of_le P.hT.le]
        exact P.integrableOn_mul_bDeriv_of_isMemL2ab hz
      have hprim := intervalIntegral.continuousOn_primitive_interval hint
      rw [uIcc_of_le P.hT.le] at hprim
      exact hprim.comp_continuous continuous_subtype_val Subtype.prop⟩,
    by simp⟩

theorem eval_integralOp {z : ℝ → ℝ} (hz : P.IsMemL2ab z) (t : P.TimeInterval) :
    PathSpace.eval t (P.integralOp hz) = ∫ s in (0 : ℝ)..t.1, z s * P.bDeriv s := by
  rw [PathSpace.eval_apply]
  rfl

/-- The Cameron--Martin space `C'_{a,b}[0, T]` of paths `w ∈ C_{a,b}[0, T]` of the form
`w(t) = ∫_0^t z(s) db(s)` for some `z ∈ L²_{a,b}[0, T]`. -/
structure CameronMartinSpace where
  /-- Underlying continuous path `w ∈ C_{a,b}[0, T]`. -/
  toPath : PathSpace P
  /-- Existence of `z ∈ L²_{a,b}[0, T]` such that `w(t) = ∫_0^t z(s) db(s)` on `[0, T]`. -/
  exists_density :
    ∃ z : ℝ → ℝ, P.IsMemL2ab z ∧ ∀ t : P.TimeInterval,
      PathSpace.eval t toPath = ∫ s in (0 : ℝ)..t.1, z s * P.bDeriv s

namespace CameronMartinSpace

variable {P}

@[ext]
theorem ext {w₁ w₂ : CameronMartinSpace P} (h : w₁.toPath = w₂.toPath) : w₁ = w₂ := by
  cases w₁; cases w₂; congr

/-- Real extension of `w ∈ C'_{a,b}[0, T]` clamped to `[0, T]`, equal to `0` on `(-∞, 0]` and
`w(T)` on `[T, ∞)`. -/
noncomputable def extendReal (w : CameronMartinSpace P) (t : ℝ) : ℝ :=
  w.toPath.toContinuousMap (projIcc 0 P.T P.hT.le t)

@[simp, grind =]
theorem extendReal_coe (w : CameronMartinSpace P) (t : P.TimeInterval) :
    w.extendReal t.1 = PathSpace.eval t w.toPath := by
  rw [extendReal, projIcc_of_mem P.hT.le t.2, PathSpace.eval_apply]

/-- The operator `D : C'_{a,b}[0, T] → (ℝ → ℝ)` defined by `Dw(t) = w'(t) / b'(t)`
(`\eqref{eq:Dt}`). -/
noncomputable def derivOp (w : CameronMartinSpace P) (t : ℝ) : ℝ :=
  derivWithin w.extendReal (Icc 0 P.T) t / P.bDeriv t

theorem derivOp_def (w : CameronMartinSpace P) :
    w.derivOp = fun t ↦ derivWithin w.extendReal (Icc 0 P.T) t / P.bDeriv t := by
  rfl

@[simp, grind =]
theorem derivOp_apply (w : CameronMartinSpace P) (t : ℝ) :
    w.derivOp t = derivWithin w.extendReal (Icc 0 P.T) t / P.bDeriv t := by
  rfl

/-- Any witnessing density `z ∈ L²_{a,b}[0, T]` for `w ∈ C'_{a,b}[0, T]` agrees almost everywhere
on `[0, T]` with `Dw(t) = w'(t) / b'(t)`. -/
theorem derivOp_ae_eq_of_eq_integral (w : CameronMartinSpace P) {z : ℝ → ℝ}
    (hz : P.IsMemL2ab z)
    (hw : ∀ t : P.TimeInterval, PathSpace.eval t w.toPath = ∫ s in (0 : ℝ)..t.1, z s * P.bDeriv s) :
    w.derivOp =ᵐ[volume.restrict (Icc 0 P.T)] z := by
  have hint : IntervalIntegrable (fun s ↦ z s * P.bDeriv s) volume 0 P.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le P.hT.le]
    exact P.integrableOn_mul_bDeriv_of_isMemL2ab hz
  have hae := hint.ae_hasDerivAt_integral
  have hIoo : volume.restrict (Ioo 0 P.T) = volume.restrict (Icc 0 P.T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [← hIoo, EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t ht ht_mem
  have ht_Icc : t ∈ Icc 0 P.T := Ioo_subset_Icc_self ht_mem
  have ht_uIcc : t ∈ uIcc 0 P.T := by rwa [uIcc_of_le P.hT.le]
  have h0_uIcc : (0 : ℝ) ∈ uIcc 0 P.T := by rw [uIcc_of_le P.hT.le]; exact left_mem_Icc.mpr P.hT.le
  have hd_prim : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, z s * P.bDeriv s) (z t * P.bDeriv t) t :=
    ht ht_uIcc 0 h0_uIcc
  have heq_nhds : w.extendReal =ᶠ[𝓝 t] fun x ↦ ∫ s in (0 : ℝ)..x, z s * P.bDeriv s := by
    filter_upwards [Icc_mem_nhds ht_mem.1 ht_mem.2] with x hx
    exact (w.extendReal_coe ⟨x, hx⟩).trans (hw ⟨x, hx⟩)
  have hd_ext : HasDerivAt w.extendReal (z t * P.bDeriv t) t :=
    hd_prim.congr_of_eventuallyEq heq_nhds
  have hd_within : derivWithin w.extendReal (Icc 0 P.T) t = z t * P.bDeriv t := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht_mem.1 ht_mem.2)]
    exact hd_ext.deriv
  rw [derivOp_apply, hd_within, mul_div_cancel_right₀ _ (P.bDeriv_pos ht_Icc).ne']

/-- For every `w ∈ C'_{a,b}[0, T]`, `Dw ∈ L²_{a,b}[0, T]`. -/
theorem isMemL2ab_derivOp (w : CameronMartinSpace P) : P.IsMemL2ab w.derivOp := by
  obtain ⟨z, hz, hw⟩ := w.exists_density
  have hae := w.derivOp_ae_eq_of_eq_integral hz hw
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have ha_ac : P.varAMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [varAMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hzp := (isMemL2ab_iff (P := P)).mp hz
  exact (isMemL2ab_iff (P := P)).mpr
    ⟨hzp.1.ae_eq (hb_ac.ae_eq hae.symm), hzp.2.ae_eq (ha_ac.ae_eq hae.symm)⟩

/-- Fundamental identity `w(t) = ∫_0^t Dw(s) db(s) = ∫_0^t Dw(s) b'(s) ds` for
`w ∈ C'_{a,b}[0, T]`. -/
theorem eval_eq_integral_derivOp (w : CameronMartinSpace P) (t : P.TimeInterval) :
    PathSpace.eval t w.toPath = ∫ s in (0 : ℝ)..t.1, w.derivOp s * P.bDeriv s := by
  obtain ⟨z, hz, hw⟩ := w.exists_density
  have hae := w.derivOp_ae_eq_of_eq_integral hz hw
  rw [hw t]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc 0 t.1 ⊆ Icc 0 P.T := by
    rw [uIoc_of_le t.2.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  have hae_all : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T → w.derivOp s = z s :=
    (ae_restrict_iff' measurableSet_Icc).mp hae
  filter_upwards [hae_all] with s hs hs_mem
  rw [hs (hsub hs_mem)]

/-- Constructor for `CameronMartinSpace` from a density `z ∈ L²_{a,b}[0, T]`. -/
noncomputable def ofDensity {z : ℝ → ℝ} (hz : P.IsMemL2ab z) : CameronMartinSpace P :=
  ⟨P.integralOp hz, ⟨z, hz, fun t ↦ P.eval_integralOp hz t⟩⟩

@[simp, grind =]
theorem toPath_ofDensity {z : ℝ → ℝ} (hz : P.IsMemL2ab z) :
    (ofDensity hz).toPath = P.integralOp hz := by
  rfl

/-- Almost-everywhere inversion formula `D(D⁻¹ z) = z` on `[0, T]`. -/
theorem derivOp_ofDensity_ae_eq {z : ℝ → ℝ} (hz : P.IsMemL2ab z) :
    (ofDensity hz).derivOp =ᵐ[volume.restrict (Icc 0 P.T)] z :=
  (ofDensity hz).derivOp_ae_eq_of_eq_integral hz fun t ↦ P.eval_integralOp hz t

/-- If `z` is continuous on `[0, T]`, then `D(D⁻¹ z)(t) = z(t)` holds at every `t ∈ [0, T]`. -/
theorem derivOp_ofDensity_eq_of_continuousOn {z : ℝ → ℝ} (hz : P.IsMemL2ab z)
    (hcont : ContinuousOn z (Icc 0 P.T)) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    (ofDensity hz).derivOp t = z t := by
  let proj : ℝ → ℝ := fun s ↦ (projIcc 0 P.T P.hT.le s).1
  have hproj_cont : Continuous proj := continuous_subtype_val.comp continuous_projIcc
  have hproj_mem : ∀ s : ℝ, proj s ∈ Icc 0 P.T := fun s ↦ (projIcc 0 P.T P.hT.le s).2
  let g : ℝ → ℝ := fun s ↦ z (proj s) * P.bDeriv (proj s)
  have hg_cont : Continuous g :=
    (hcont.comp_continuous hproj_cont hproj_mem).mul
      (P.continuousOn_bDeriv.comp_continuous hproj_cont hproj_mem)
  have hg_eq : EqOn g (fun s ↦ z s * P.bDeriv s) (Icc 0 P.T) := fun s hs ↦ by
    simp [g, proj, projIcc_of_mem P.hT.le hs]
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  have heq_Icc : EqOn (ofDensity hz).extendReal F (Icc 0 P.T) := fun x hx ↦ by
    rw [(ofDensity hz).extendReal_coe ⟨x, hx⟩, toPath_ofDensity, P.eval_integralOp hz ⟨x, hx⟩]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.1] at hs
    exact (hg_eq ⟨hs.1, hs.2.trans hx.2⟩).symm
  have hd_F : HasDerivWithinAt F (g t) (Icc 0 P.T) t :=
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have hd_ext : HasDerivWithinAt (ofDensity hz).extendReal (g t) (Icc 0 P.T) t :=
    hd_F.congr heq_Icc (heq_Icc ht)
  rw [derivOp_apply, hd_ext.derivWithin (uniqueDiffOn_Icc P.hT t ht), hg_eq ht,
    mul_div_cancel_right₀ _ (P.bDeriv_pos ht).ne']

/-- Zero element in `C'_{a,b}[0, T]`. -/
instance instZero : Zero (CameronMartinSpace P) where
  zero :=
    ⟨0, ⟨0, P.isMemL2ab_of_bdd aestronglyMeasurable_const (M := 0) (by simp), fun _ ↦ by
      simp⟩⟩

@[simp, grind =]
theorem toPath_zero : (0 : CameronMartinSpace P).toPath = 0 := by
  rfl

/-- Addition in `C'_{a,b}[0, T]`. -/
instance instAdd : Add (CameronMartinSpace P) where
  add w₁ w₂ :=
    ⟨w₁.toPath + w₂.toPath, by
      obtain ⟨z₁, hz₁, hw₁⟩ := w₁.exists_density
      obtain ⟨z₂, hz₂, hw₂⟩ := w₂.exists_density
      have hzp₁ := (isMemL2ab_iff (P := P)).mp hz₁
      have hzp₂ := (isMemL2ab_iff (P := P)).mp hz₂
      refine ⟨fun s ↦ z₁ s + z₂ s,
        (isMemL2ab_iff (P := P)).mpr ⟨hzp₁.1.add hzp₂.1, hzp₁.2.add hzp₂.2⟩, fun t ↦ ?_⟩
      have hi₁ : IntervalIntegrable (fun s ↦ z₁ s * P.bDeriv s) volume 0 t.1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
          ((P.integrableOn_mul_bDeriv_of_isMemL2ab hz₁).mono_set (Icc_subset_Icc_right t.2.2))
      have hi₂ : IntervalIntegrable (fun s ↦ z₂ s * P.bDeriv s) volume 0 t.1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
          ((P.integrableOn_mul_bDeriv_of_isMemL2ab hz₂).mono_set (Icc_subset_Icc_right t.2.2))
      simp only [PathSpace.eval_add, hw₁ t, hw₂ t, add_mul]
      exact (intervalIntegral.integral_add hi₁ hi₂).symm⟩

@[simp, grind =]
theorem toPath_add (w₁ w₂ : CameronMartinSpace P) :
    (w₁ + w₂).toPath = w₁.toPath + w₂.toPath := by
  rfl

/-- Negation in `C'_{a,b}[0, T]`. -/
instance instNeg : Neg (CameronMartinSpace P) where
  neg w :=
    ⟨-w.toPath, by
      obtain ⟨z, hz, hw⟩ := w.exists_density
      have hzp := (isMemL2ab_iff (P := P)).mp hz
      refine ⟨fun s ↦ -z s, (isMemL2ab_iff (P := P)).mpr ⟨hzp.1.neg, hzp.2.neg⟩, fun t ↦ ?_⟩
      simp only [PathSpace.eval_neg, hw t, neg_mul, intervalIntegral.integral_neg]⟩

@[simp, grind =]
theorem toPath_neg (w : CameronMartinSpace P) : (-w).toPath = -w.toPath := by
  rfl

/-- Subtraction in `C'_{a,b}[0, T]`. -/
instance instSub : Sub (CameronMartinSpace P) where
  sub w₁ w₂ := w₁ + -w₂

@[simp, grind =]
theorem toPath_sub (w₁ w₂ : CameronMartinSpace P) :
    (w₁ - w₂).toPath = w₁.toPath - w₂.toPath :=
  PathSpace.ext fun t ↦ by
    change PathSpace.eval t (w₁ + -w₂).toPath = PathSpace.eval t (w₁.toPath - w₂.toPath)
    simp only [toPath_add, toPath_neg, PathSpace.eval_add, PathSpace.eval_neg, sub_eq_add_neg]

/-- Real scalar multiplication in `C'_{a,b}[0, T]`. -/
instance instSMul : SMul ℝ (CameronMartinSpace P) where
  smul c w :=
    ⟨c • w.toPath, by
      obtain ⟨z, hz, hw⟩ := w.exists_density
      have hzp := (isMemL2ab_iff (P := P)).mp hz
      refine ⟨fun s ↦ c * z s, (isMemL2ab_iff (P := P)).mpr ⟨hzp.1.const_mul c, hzp.2.const_mul c⟩,
        fun t ↦ ?_⟩
      simp only [PathSpace.eval_smul, hw t, mul_assoc, intervalIntegral.integral_const_mul]⟩

@[simp, grind =]
theorem toPath_smul (c : ℝ) (w : CameronMartinSpace P) :
    (c • w).toPath = c • w.toPath := by
  rfl

instance instAddCommGroup : AddCommGroup (CameronMartinSpace P) where
  add_assoc w₁ w₂ w₃ := ext (add_assoc _ _ _)
  zero_add w := ext (zero_add _)
  add_zero w := ext (add_zero _)
  nsmul n w := (n : ℝ) • w
  nsmul_zero w := ext (PathSpace.ext fun t ↦ by
    change PathSpace.eval t (((0 : ℕ) : ℝ) • w.toPath) = PathSpace.eval t 0
    simp only [PathSpace.eval_smul, PathSpace.eval_zero_path, Nat.cast_zero, zero_mul])
  nsmul_succ n w := ext (PathSpace.ext fun t ↦ by
    change PathSpace.eval t (((n + 1 : ℕ) : ℝ) • w.toPath) =
      PathSpace.eval t (((n : ℝ) • w.toPath) + w.toPath)
    simp only [PathSpace.eval_smul, PathSpace.eval_add, Nat.cast_add, Nat.cast_one]; ring)
  zsmul n w := (n : ℝ) • w
  zsmul_zero' w := ext (PathSpace.ext fun t ↦ by
    change PathSpace.eval t (((0 : ℤ) : ℝ) • w.toPath) = PathSpace.eval t 0
    simp only [PathSpace.eval_smul, PathSpace.eval_zero_path, Int.cast_zero, zero_mul])
  zsmul_succ' n w := ext (PathSpace.ext fun t ↦ by
    change PathSpace.eval t ((((n + 1 : ℕ) : ℤ) : ℝ) • w.toPath) =
      PathSpace.eval t ((((n : ℤ) : ℝ) • w.toPath) + w.toPath)
    simp only [PathSpace.eval_smul, PathSpace.eval_add]; push_cast; ring)
  zsmul_neg' n w := ext (PathSpace.ext fun t ↦ by
    change PathSpace.eval t (((Int.negSucc n : ℤ) : ℝ) • w.toPath) =
      PathSpace.eval t (-((((n + 1 : ℕ) : ℤ) : ℝ) • w.toPath))
    simp only [PathSpace.eval_smul, PathSpace.eval_neg]; push_cast; ring)
  neg_add_cancel w := ext (neg_add_cancel _)
  add_comm w₁ w₂ := ext (add_comm _ _)
  sub_eq_add_neg w₁ w₂ := rfl

instance instModule : Module ℝ (CameronMartinSpace P) where
  one_smul w := ext (one_smul ℝ _)
  mul_smul r s w := ext (mul_smul r s _)
  smul_zero r := ext (smul_zero r)
  smul_add r w₁ w₂ := ext (smul_add r _ _)
  add_smul r s w := ext (by simp only [toPath_smul, toPath_add, add_smul])
  zero_smul w := ext (PathSpace.ext fun t ↦ by
    simp only [toPath_smul, PathSpace.eval_smul, toPath_zero, PathSpace.eval_zero_path, zero_mul])

/-- Almost-everywhere linearity of `derivOp` under addition. -/
theorem derivOp_add_ae_eq (w₁ w₂ : CameronMartinSpace P) :
    (w₁ + w₂).derivOp =ᵐ[volume.restrict (Icc 0 P.T)] fun t ↦ w₁.derivOp t + w₂.derivOp t := by
  have hd₁ := (isMemL2ab_iff (P := P)).mp w₁.isMemL2ab_derivOp
  have hd₂ := (isMemL2ab_iff (P := P)).mp w₂.isMemL2ab_derivOp
  refine (w₁ + w₂).derivOp_ae_eq_of_eq_integral
    ((isMemL2ab_iff (P := P)).mpr ⟨hd₁.1.add hd₂.1, hd₁.2.add hd₂.2⟩) fun t ↦ ?_
  have hi₁ : IntervalIntegrable (fun s ↦ w₁.derivOp s * P.bDeriv s) volume 0 t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((P.integrableOn_mul_bDeriv_of_isMemL2ab w₁.isMemL2ab_derivOp).mono_set
        (Icc_subset_Icc_right t.2.2))
  have hi₂ : IntervalIntegrable (fun s ↦ w₂.derivOp s * P.bDeriv s) volume 0 t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((P.integrableOn_mul_bDeriv_of_isMemL2ab w₂.isMemL2ab_derivOp).mono_set
        (Icc_subset_Icc_right t.2.2))
  simp only [toPath_add, PathSpace.eval_add, w₁.eval_eq_integral_derivOp t,
    w₂.eval_eq_integral_derivOp t, add_mul]
  exact (intervalIntegral.integral_add hi₁ hi₂).symm

/-- Almost-everywhere linearity of `derivOp` under scalar multiplication. -/
theorem derivOp_smul_ae_eq (c : ℝ) (w : CameronMartinSpace P) :
    (c • w).derivOp =ᵐ[volume.restrict (Icc 0 P.T)] fun t ↦ c * w.derivOp t := by
  have hd := (isMemL2ab_iff (P := P)).mp w.isMemL2ab_derivOp
  refine (c • w).derivOp_ae_eq_of_eq_integral
    ((isMemL2ab_iff (P := P)).mpr ⟨hd.1.const_mul c, hd.2.const_mul c⟩) fun t ↦ ?_
  simp only [toPath_smul, PathSpace.eval_smul, w.eval_eq_integral_derivOp t, mul_assoc,
    intervalIntegral.integral_const_mul]

/-- Almost-everywhere linearity of `derivOp` under subtraction. -/
theorem derivOp_sub_ae_eq (w₁ w₂ : CameronMartinSpace P) :
    (w₁ - w₂).derivOp =ᵐ[volume.restrict (Icc 0 P.T)] fun t ↦ w₁.derivOp t - w₂.derivOp t := by
  have hsub : w₁ - w₂ = w₁ + (-1 : ℝ) • w₂ := by ext t; simp [sub_eq_add_neg]
  rw [hsub]
  filter_upwards [w₁.derivOp_add_ae_eq ((-1 : ℝ) • w₂),
    w₂.derivOp_smul_ae_eq (-1 : ℝ)] with s h1 h2
  rw [h1, h2]
  ring

/-- The drift path `a` as an element of the Cameron--Martin space `C'_{a,b}[0, T]`. -/
def driftElem (P : GBMPParams) : CameronMartinSpace P where
  toPath := PathSpace.driftPath P
  exists_density := by
    refine ⟨fun t ↦ deriv P.a t / P.bDeriv t, P.isMemL2ab_deriv_a_div_bDeriv, fun t ↦ ?_⟩
    have hcongr :
        (∫ s in (0 : ℝ)..t.1, deriv P.a s / P.bDeriv s * P.bDeriv s) =
          ∫ s in (0 : ℝ)..t.1, deriv P.a s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.2.1] at hs
      exact div_mul_cancel₀ _ (P.bDeriv_pos ⟨hs.1, hs.2.trans t.2.2⟩).ne'
    rw [hcongr, P.integral_deriv_a (left_mem_Icc.mpr P.hT.le) t.2, P.ha_zero, sub_zero,
      PathSpace.eval_driftPath]

@[simp, grind =]
theorem toPath_driftElem : (driftElem P).toPath = PathSpace.driftPath P := by
  rfl

/-- Almost everywhere on `[0, T]`, `Da(t) = a'(t) / b'(t)`. -/
theorem derivOp_driftElem_ae_eq :
    (driftElem P).derivOp =ᵐ[volume.restrict (Icc 0 P.T)] fun t ↦ deriv P.a t / P.bDeriv t := by
  refine (driftElem P).derivOp_ae_eq_of_eq_integral P.isMemL2ab_deriv_a_div_bDeriv fun t ↦ ?_
  have hcongr :
      (∫ s in (0 : ℝ)..t.1, deriv P.a s / P.bDeriv s * P.bDeriv s) =
        ∫ s in (0 : ℝ)..t.1, deriv P.a s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.2.1] at hs
    exact div_mul_cancel₀ _ (P.bDeriv_pos ⟨hs.1, hs.2.trans t.2.2⟩).ne'
  rw [hcongr, P.integral_deriv_a (left_mem_Icc.mpr P.hT.le) t.2, P.ha_zero, sub_zero,
    toPath_driftElem, PathSpace.eval_driftPath]

/-- The variance path `b` as an element of the Cameron--Martin space `C'_{a,b}[0, T]`, with
constant density `Db = 1`. -/
def varElem (P : GBMPParams) : CameronMartinSpace P where
  toPath := PathSpace.varPath P
  exists_density := by
    refine ⟨fun _ ↦ 1, P.isMemL2ab_of_bdd aestronglyMeasurable_const (M := 1) (by simp), fun t ↦ ?_⟩
    simp only [one_mul, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) t.2 t.2.1, P.hb_zero, sub_zero,
      PathSpace.eval_varPath]

@[simp, grind =]
theorem toPath_varElem : (varElem P).toPath = PathSpace.varPath P := by
  rfl

/-- For every `t ∈ [0, T]`, `Db(t) = 1`. -/
theorem derivOp_varElem_eq_one {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    (varElem P).derivOp t = 1 := by
  have heq : varElem P = ofDensity (P := P)
      (P.isMemL2ab_of_bdd (v := fun _ ↦ 1) aestronglyMeasurable_const (M := 1) (by simp)) := by
    ext s
    rw [toPath_varElem, toPath_ofDensity, P.eval_integralOp]
    simp only [one_mul, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) s.2 s.2.1, P.hb_zero, sub_zero,
      PathSpace.eval_varPath]
  rw [heq]
  exact derivOp_ofDensity_eq_of_continuousOn _ continuousOn_const ht

end CameronMartinSpace

/-- Inner product `(w₁, w₂)_{C'_{a,b}} = ∫_0^T Dw₁(t) Dw₂(t) db(t)` on `C'_{a,b}[0, T]`. -/
noncomputable def cameronMartinInner (w₁ w₂ : P.CameronMartinSpace) : ℝ :=
  ∫ t, w₁.derivOp t * w₂.derivOp t ∂P.bMeasure

theorem cameronMartinInner_def (w₁ w₂ : P.CameronMartinSpace) :
    P.cameronMartinInner w₁ w₂ = ∫ t, w₁.derivOp t * w₂.derivOp t ∂P.bMeasure := by
  rfl

/-- Squared norm `‖w‖²_{C'_{a,b}} = (w, w)_{C'_{a,b}} = ∫_0^T (Dw(t))² db(t)` on
`C'_{a,b}[0, T]`. -/
noncomputable def cameronMartinNormSq (w : P.CameronMartinSpace) : ℝ :=
  P.cameronMartinInner w w

theorem cameronMartinNormSq_def (w : P.CameronMartinSpace) :
    P.cameronMartinNormSq w = P.cameronMartinInner w w := by
  rfl

theorem cameronMartinInner_self (w : P.CameronMartinSpace) :
    P.cameronMartinInner w w = P.cameronMartinNormSq w := by
  rfl

/-- Symmetry of `(·, ·)_{C'_{a,b}}`. -/
theorem cameronMartinInner_comm (w₁ w₂ : P.CameronMartinSpace) :
    P.cameronMartinInner w₁ w₂ = P.cameronMartinInner w₂ w₁ := by
  simp only [cameronMartinInner_def, mul_comm]

theorem cameronMartinInner_zero_left (w : P.CameronMartinSpace) :
    P.cameronMartinInner 0 w = 0 := by
  rw [cameronMartinInner_def]
  have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by
    ext t; simp
  have hzero : (0 : P.CameronMartinSpace).derivOp =ᵐ[P.bMeasure] 0 := by
    have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
      rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
    refine hb_ac.ae_eq ?_
    have hd := (0 : P.CameronMartinSpace).derivOp_smul_ae_eq (0 : ℝ)
    filter_upwards [hd] with t ht
    rw [← hz] at ht
    simpa using ht
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hzero] with t ht
  rw [ht, Pi.zero_apply, zero_mul]

/-- Nonnegativity `0 ≤ ‖w‖²_{C'_{a,b}}`. -/
theorem cameronMartinNormSq_nonneg (w : P.CameronMartinSpace) :
    0 ≤ P.cameronMartinNormSq w :=
  integral_nonneg fun t ↦ mul_self_nonneg (w.derivOp t)

/-- Linearity of `cameronMartinInner` in the first argument under scalar multiplication. -/
theorem cameronMartinInner_smul_left (c : ℝ) (w₁ w₂ : P.CameronMartinSpace) :
    P.cameronMartinInner (c • w₁) w₂ = c * P.cameronMartinInner w₁ w₂ := by
  rw [cameronMartinInner_def, cameronMartinInner_def, ← integral_const_mul]
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
  refine integral_congr_ae ?_
  filter_upwards [hb_ac.ae_eq (w₁.derivOp_smul_ae_eq c)] with t ht
  rw [ht]; ring

/-- Linearity of `cameronMartinInner` in the first argument under addition. -/
theorem cameronMartinInner_add_left (w₁ w₂ w₃ : P.CameronMartinSpace) :
    P.cameronMartinInner (w₁ + w₂) w₃ =
      P.cameronMartinInner w₁ w₃ + P.cameronMartinInner w₂ w₃ := by
  have hd₁ := ((isMemL2ab_iff (P := P)).mp w₁.isMemL2ab_derivOp).1
  have hd₂ := ((isMemL2ab_iff (P := P)).mp w₂.isMemL2ab_derivOp).1
  have hd₃ := ((isMemL2ab_iff (P := P)).mp w₃.isMemL2ab_derivOp).1
  rw [cameronMartinInner_def, cameronMartinInner_def, cameronMartinInner_def,
    ← integral_add (f := fun t ↦ w₁.derivOp t * w₃.derivOp t)
      (g := fun t ↦ w₂.derivOp t * w₃.derivOp t)
      (hd₁.integrable_mul hd₃) (hd₂.integrable_mul hd₃)]
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
  refine integral_congr_ae ?_
  filter_upwards [hb_ac.ae_eq (w₁.derivOp_add_ae_eq w₂)] with t ht
  rw [ht]; ring

/-- Quadratic scaling `‖c • w‖²_{C'_{a,b}} = c² ‖w‖²_{C'_{a,b}}`. -/
theorem cameronMartinNormSq_smul (c : ℝ) (w : P.CameronMartinSpace) :
    P.cameronMartinNormSq (c • w) = c ^ 2 * P.cameronMartinNormSq w := by
  rw [cameronMartinNormSq_def, cameronMartinInner_smul_left, cameronMartinInner_comm,
    cameronMartinInner_smul_left, cameronMartinInner_comm, cameronMartinNormSq_def]
  ring

/-- Drift pairing `(w, a)_{C'_{a,b}} = ∫_0^T Dw(t) Da(t) db(t) = ∫_0^T Dw(t) a'(t) dt`. -/
theorem cameronMartinInner_driftElem (w : P.CameronMartinSpace) :
    P.cameronMartinInner w (CameronMartinSpace.driftElem P) =
      ∫ t in Icc 0 P.T, w.derivOp t * deriv P.a t := by
  rw [cameronMartinInner_def, P.integral_bMeasure]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hae : ∀ᵐ t ∂volume, t ∈ Icc 0 P.T →
      (CameronMartinSpace.driftElem P).derivOp t = deriv P.a t / P.bDeriv t :=
    (ae_restrict_iff' measurableSet_Icc).mp (CameronMartinSpace.derivOp_driftElem_ae_eq (P := P))
  filter_upwards [hae] with t ht ht_mem
  rw [ht ht_mem, smul_eq_mul]
  have hb_ne : P.bDeriv t ≠ 0 := (P.bDeriv_pos ht_mem).ne'
  field_simp [hb_ne]

end GBMPParams

end Papers.arxiv_2104_06542
