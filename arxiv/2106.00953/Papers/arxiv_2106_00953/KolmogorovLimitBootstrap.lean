module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.KolmogorovLimitEstimates

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Quantitative Fourier Bootstrap Estimates for Appendix A (`arxiv-2106.00953`)

Provides the recursive parabolic-Fourier weight bootstrap and explicit $C^0$ (`supNorm`) and
spatial gradient $C^1_x$ bounds for smooth spatial mean-zero solutions of
`kolmogorovOp v σ u = f`, supporting the $\varepsilon \to 0$ limit in
`Papers/arxiv-2106.00953/KolmogorovLimit.lean` (`TDFlows-JSCV6.tex`,
Appendix A, `sec:Limit-K-Flow`).

## Main declarations

* `Papers.«arxiv-2106.00953».kolmogorovParaBound`,
  `Papers.«arxiv-2106.00953».kolmogorovSupBound`,
  `Papers.«arxiv-2106.00953».kolmogorovGradSupBound`
* `Papers.«arxiv-2106.00953».supNorm_le_of_kolmogorovOp_eq`,
  `Papers.«arxiv-2106.00953».supNorm_partialSpace_le_of_kolmogorovOp_eq`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Appendix A (`sec:Limit-K-Flow`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2106_00953

section FourierBootstrap

/-- Explicit recursive parabolic-Fourier weight bound for solutions of
`kolmogorovOp v σ u = f` given velocity Fourier moment bounds `V`, source Fourier decay bounds
`F`, and source $L^2$ norm bound `Lf`. -/
def kolmogorovParaBound (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) : ℕ → ℝ
  | 0 => Lf / (2 * π ^ 2 * σ ^ 2)
  | 1 => 3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ * (F 0 + d * (Lf / (π * σ ^ 2)) * V 0)
  | 2 => 3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ * (F 0 + d * (Lf / (π * σ ^ 2)) * V 0)
  | m + 3 =>
      3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ *
        (Real.sqrt (d + 1 : ℝ) ^ (m + 1) * F (m + 1) +
          d * (2 * π * Real.sqrt 2 ^ (m + 1) * kolmogorovParaBound d σ V F Lf (m + 2) *
            Real.sqrt (d + 1 : ℝ) ^ (m + 1) * V (m + 1)))

@[simp] theorem kolmogorovParaBound_zero (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) :
    kolmogorovParaBound d σ V F Lf 0 = Lf / (2 * π ^ 2 * σ ^ 2) := by
  rfl

@[simp] theorem kolmogorovParaBound_one (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) :
    kolmogorovParaBound d σ V F Lf 1 =
      3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ * (F 0 + d * (Lf / (π * σ ^ 2)) * V 0) := by
  rfl

@[simp] theorem kolmogorovParaBound_two (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) :
    kolmogorovParaBound d σ V F Lf 2 =
      3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ * (F 0 + d * (Lf / (π * σ ^ 2)) * V 0) := by
  rfl

@[simp] theorem kolmogorovParaBound_add_three (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) (m : ℕ) :
    kolmogorovParaBound d σ V F Lf (m + 3) =
      3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ *
        (Real.sqrt (d + 1 : ℝ) ^ (m + 1) * F (m + 1) +
          d * (2 * π * Real.sqrt 2 ^ (m + 1) * kolmogorovParaBound d σ V F Lf (m + 2) *
            Real.sqrt (d + 1 : ℝ) ^ (m + 1) * V (m + 1))) := by
  rfl

/-- Explicit uniform $C^0$ (`supNorm`) bound produced by the quantitative Fourier bootstrap. -/
def kolmogorovSupBound (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) : ℝ :=
  2 ^ (d + 2) * kolmogorovParaBound d σ V F Lf (2 * (d + 2)) *
    ∑' k : Fin (d + 1) → ℤ, ((1 + ‖k‖) ^ (d + 2))⁻¹

/-- Explicit uniform spatial-gradient $C^0$ (`supNorm`) bound produced by the quantitative Fourier
bootstrap. -/
def kolmogorovGradSupBound (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) : ℝ :=
  2 * π * 2 ^ (d + 2) * kolmogorovParaBound d σ V F Lf (2 * (d + 2) + 1) *
    ∑' k : Fin (d + 1) → ℤ, ((1 + ‖k‖) ^ (d + 2))⁻¹

/-- Definitional unfolding of `kolmogorovSupBound`. -/
theorem kolmogorovSupBound_def (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) :
    kolmogorovSupBound d σ V F Lf =
      2 ^ (d + 2) * kolmogorovParaBound d σ V F Lf (2 * (d + 2)) *
        ∑' k : Fin (d + 1) → ℤ, ((1 + ‖k‖) ^ (d + 2))⁻¹ := by
  rfl

/-- Definitional unfolding of `kolmogorovGradSupBound`. -/
theorem kolmogorovGradSupBound_def (d : ℕ) (σ : ℝ) (V F : ℕ → ℝ) (Lf : ℝ) :
    kolmogorovGradSupBound d σ V F Lf =
      2 * π * 2 ^ (d + 2) * kolmogorovParaBound d σ V F Lf (2 * (d + 2) + 1) *
        ∑' k : Fin (d + 1) → ℤ, ((1 + ‖k‖) ^ (d + 2))⁻¹ := by
  rfl

private theorem kolmogorovParaBound_nonneg {d : ℕ} {σ : ℝ} {V F : ℕ → ℝ} {Lf : ℝ}
    (hV0 : ∀ m, 0 ≤ V m) (hF0 : ∀ m, 0 ≤ F m) (hLf0 : 0 ≤ Lf) (n : ℕ) :
    0 ≤ kolmogorovParaBound d σ V F Lf n := by
  induction n with
  | zero => exact div_nonneg hLf0 (by positivity)
  | succ n ih =>
    rcases n with _ | _ | m
    · exact mul_nonneg (by positivity)
        (add_nonneg (hF0 0)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hLf0 (by positivity))) (hV0 0)))
    · exact mul_nonneg (by positivity)
        (add_nonneg (hF0 0)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hLf0 (by positivity))) (hV0 0)))
    · exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (by positivity) (hF0 (m + 1)))
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ih)
            (by positivity)) (hV0 (m + 1)))))

private theorem paraWeight_pow_norm_mFourierCoeff_le {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ}
    (hσ : σ ≠ 0) {u f : SpaceTimeTorus d → ℝ} (hu_sm : IsSmoothSpaceTime d u)
    (hu_mean : IsMeanZeroSpace d u) (hf_sm : IsSmoothSpaceTime d f)
    (hEq : ∀ p, kolmogorovOp v σ u p = f p) {V F : ℕ → ℝ} (hV0 : ∀ m, 0 ≤ V m)
    (hF0 : ∀ m, 0 ≤ F m)
    (hV : ∀ m i, ∑' r : Fin (d + 1) → ℤ,
      (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ ≤ V m)
    (hF : ∀ m k, (1 + ‖k‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ ≤ F m)
    {Lf : ℝ} (hLf0 : 0 ≤ Lf) (hLf : ∫ p : SpaceTimeTorus d, f p ^ 2 ≤ Lf ^ 2) (n : ℕ)
    (k : Fin (d + 1) → ℤ) :
    Real.sqrt (paraWeight k) ^ n * ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖ ≤
      kolmogorovParaBound d σ V F Lf n := by
  let uC : C(UnitAddTorus (Fin (d + 1)), ℂ) :=
    ⟨liftToTorus u, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (liftToTorus_mem_smoothFunctions hu_sm)⟩
  let uLp : L2ST d := ContinuousMap.toLp 2 volume ℂ uC
  have hu_norm_le : ‖uLp‖ ≤ Lf / (2 * π ^ 2 * σ ^ 2) := by
    have hL2 := (kolmogorovOp_L2_le v hσ hu_sm hu_mean hf_sm hEq).trans
      (mul_le_mul_of_nonneg_left hLf (by positivity))
    rw [← norm_sq_liftToTorus_eq hu_sm] at hL2
    have hsq : ‖uLp‖ ^ 2 ≤ (Lf / (2 * π ^ 2 * σ ^ 2)) ^ 2 := by
      refine hL2.trans_eq ?_; ring
    exact (le_of_sq_le_sq hsq (div_nonneg hLf0 (by positivity)))
  have hu_mean0 : UnitAddTorus.mFourierCoeff (liftToTorus u) 0 = 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, UnitAddTorus.mFourier_zero,
      ← integral_spaceTime_eq]
    have hpt : (fun p : SpaceTimeTorus d ↦
        (1 : C(UnitAddTorus (Fin (d + 1)), ℂ)) (spaceTimeEquiv d p) •
          liftToTorus u (spaceTimeEquiv d p)) =
        fun p ↦ Complex.ofRealCLM (u p) := funext fun p ↦ by simp [liftToTorus_apply]
    have hint_u : Integrable u (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact integrable_of_cont_st hu_sm.continuous
    rw [hpt, Complex.ofRealCLM.integral_comp_comm (integrable_of_cont_st hu_sm.continuous),
      Measure.volume_eq_prod, MeasureTheory.integral_prod u hint_u]
    simp [isMeanZeroSpace_iff.mp hu_mean]
  have hd_norm_le (i : Fin d) (r : Fin (d + 1) → ℤ) :
      ‖(2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r‖ ≤
        Lf / (π * σ ^ 2) := by
    let dUC : C(UnitAddTorus (Fin (d + 1)), ℂ) :=
      ⟨liftToTorus (partialSpace i u), TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
        (liftToTorus_mem_smoothFunctions (isSmoothSpaceTime_partialSpace i hu_sm))⟩
    let dULp : L2ST d := ContinuousMap.toLp 2 volume ℂ dUC
    have hcoeff : (2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r =
        UnitAddTorus.mFourierCoeff dULp r := by
      rw [mFourierCoeff_toLp_vol]
      have hd_eq : liftToTorus (partialSpace i u) =
          UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single i.succ 1) := by
        ext z; obtain ⟨p, rfl⟩ := (spaceTimeEquiv d).surjective z
        rw [lineDeriv_liftToTorus_succ i hu_sm p, liftToTorus_apply, AddEquiv.symm_apply_apply]
      change _ = UnitAddTorus.mFourierCoeff (liftToTorus (partialSpace i u)) r
      rw [hd_eq, mFourierCoeff_lineDeriv_single (liftToTorus_mem_smoothFunctions hu_sm) i.succ r]
    have hnorm := (hcoeff ▸ norm_mFourierCoeff_L2_le dULp r)
    have hL2i : ‖dULp‖ ^ 2 ≤ (Lf / (π * σ ^ 2)) ^ 2 := by
      rw [norm_sq_liftToTorus_eq (isSmoothSpaceTime_partialSpace i hu_sm)]
      have hsingle : ∫ p : SpaceTimeTorus d, partialSpace i u p ^ 2 ≤
          ∫ p : SpaceTimeTorus d, ∑ j : Fin d, partialSpace j u p ^ 2 := by
        refine integral_mono
          (integrable_of_cont_st ((isSmoothSpaceTime_partialSpace i hu_sm).continuous.pow 2))
          (integrable_of_cont_st (continuous_finsetSum _ fun j _ ↦
            (isSmoothSpaceTime_partialSpace j hu_sm).continuous.pow 2))
          fun p ↦ Finset.single_le_sum (f := fun j : Fin d ↦ partialSpace j u p ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (hsingle.trans ((kolmogorovOp_grad_L2_le v hσ hu_sm hu_mean hf_sm hEq).trans
        (mul_le_mul_of_nonneg_left hLf (by positivity)))).trans_eq (by ring)
    exact hnorm.trans (le_of_sq_le_sq hL2i (div_nonneg hLf0 (by positivity)))
  have hu_rec {j : Fin (d + 1) → ℤ} (hj : j ≠ 0) :
      UnitAddTorus.mFourierCoeff (liftToTorus u) j = lamInvSym σ j *
        (UnitAddTorus.mFourierCoeff (liftToTorus f) j - ∑ i : Fin d, ∑' r : Fin (d + 1) → ℤ,
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)) := by
    have hc := liftToTorus_kolmogorovOp_coeffs v hu_sm hEq j
    have hsub : lamSym σ j * UnitAddTorus.mFourierCoeff (liftToTorus u) j =
        UnitAddTorus.mFourierCoeff (liftToTorus f) j - ∑ i : Fin d, ∑' r : Fin (d + 1) → ℤ,
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r) := by
      linear_combination hc
    rw [← hsub, ← mul_assoc, lamInvSym_mul_lamSym hσ hj, one_mul]
  have h2_bound (j : Fin (d + 1) → ℤ) :
      paraWeight j * ‖UnitAddTorus.mFourierCoeff (liftToTorus u) j‖ ≤
        kolmogorovParaBound d σ V F Lf 2 := by
    by_cases hj : j = 0
    · subst hj; rw [hu_mean0, norm_zero, mul_zero]
      exact kolmogorovParaBound_nonneg hV0 hF0 hLf0 2
    · have hsum_v (i : Fin d) : Summable fun r : Fin (d + 1) → ℤ ↦
          ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ := by
        have hbase : Summable fun r : Fin (d + 1) → ℤ ↦
            ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ := by
          simpa using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
            (liftToTorus_mem_smoothFunctions (v.smooth i)) zero_le_one 0
        have hvj := (Equiv.subLeft j).summable_iff.2 hbase
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
          (hvj.mul_right (Lf / (π * σ ^ 2)))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hd_norm_le i r) (norm_nonneg _)
      have hvi (i : Fin d) :
          ‖∑' r : Fin (d + 1) → ℤ, UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r) *
              ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ ≤
            (Lf / (π * σ ^ 2)) * V 0 := by
        have hbase : Summable fun r : Fin (d + 1) → ℤ ↦
            ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ := by
          simpa using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
            (liftToTorus_mem_smoothFunctions (v.smooth i)) zero_le_one 0
        have hvj := (Equiv.subLeft j).summable_iff.2 hbase
        calc ‖∑' r, UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r) *
                ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖
            ≤ ∑' r, ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r) *
                ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ :=
              norm_tsum_le_tsum_norm (hsum_v i)
          _ ≤ ∑' r, ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r)‖ *
                (Lf / (π * σ ^ 2)) :=
              (hsum_v i).tsum_le_tsum (fun r ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hd_norm_le i r) (norm_nonneg _))
                (hvj.mul_right _)
          _ = (Lf / (π * σ ^ 2)) *
                ∑' r, ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ := by
              rw [tsum_mul_right, mul_comm]
              congr 1
              exact (Equiv.subLeft j).tsum_eq fun r ↦
                ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖
          _ ≤ (Lf / (π * σ ^ 2)) * V 0 := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hLf0 (by positivity))
              simpa using hV 0 i
      rw [hu_rec hj, norm_mul, ← mul_assoc]
      refine mul_le_mul (paraWeight_mul_norm_lamInvSym_le hσ j) ?_ (norm_nonneg _) (by positivity)
      calc ‖UnitAddTorus.mFourierCoeff (liftToTorus f) j - ∑ i : Fin d, ∑' r,
              UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r) *
                ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖
          ≤ ‖UnitAddTorus.mFourierCoeff (liftToTorus f) j‖ + ∑ i : Fin d, ‖∑' r,
              UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (j - r) *
                ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ F 0 + ∑ _i : Fin d, (Lf / (π * σ ^ 2)) * V 0 :=
            add_le_add (by simpa using hF 0 j) (Finset.sum_le_sum fun i _ ↦ hvi i)
        _ = F 0 + d * (Lf / (π * σ ^ 2)) * V 0 := by simp [mul_assoc]
  induction n generalizing k with
  | zero =>
    have hcoeff_le : ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖ ≤
        Lf / (2 * π ^ 2 * σ ^ 2) := by
      have h0 := (norm_mFourierCoeff_L2_le uLp k).trans hu_norm_le
      rwa [mFourierCoeff_toLp_vol] at h0
    simpa [kolmogorovParaBound] using hcoeff_le
  | succ n ih =>
    rcases n with _ | _ | m
    · have hs1 : Real.sqrt (paraWeight k) ≤ paraWeight k := by
        have h1 := one_le_paraWeight k
        calc Real.sqrt (paraWeight k) ≤ Real.sqrt (paraWeight k ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = paraWeight k := Real.sqrt_sq (by linarith)
      calc Real.sqrt (paraWeight k) ^ 1 * ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖
          ≤ paraWeight k * ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖ := by
            rw [pow_one]; exact mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
        _ ≤ kolmogorovParaBound d σ V F Lf 2 := h2_bound k
        _ = kolmogorovParaBound d σ V F Lf 1 := rfl
    · change Real.sqrt (paraWeight k) ^ 2 * ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖ ≤
          kolmogorovParaBound d σ V F Lf 2
      rw [Real.sq_sqrt (by linarith [one_le_paraWeight k])]
      exact h2_bound k
    · set m' := m + 1
      by_cases hk : k = 0
      · subst hk; rw [hu_mean0, norm_zero, mul_zero]
        exact kolmogorovParaBound_nonneg hV0 hF0 hLf0 (m' + 2)
      · have hs2 : Real.sqrt (paraWeight k) ^ (m' + 2) =
            Real.sqrt (paraWeight k) ^ m' * paraWeight k := by
          rw [pow_add, Real.sq_sqrt (by linarith [one_le_paraWeight k])]
        have hsk : Real.sqrt (paraWeight k) ≤ Real.sqrt (d + 1 : ℝ) * (1 + ‖k‖) := calc
          Real.sqrt (paraWeight k) ≤ Real.sqrt ((d + 1 : ℝ) * (1 + ‖k‖) ^ 2) :=
            Real.sqrt_le_sqrt (paraWeight_le_mul_one_add_norm_sq k)
          _ = Real.sqrt (d + 1 : ℝ) * (1 + ‖k‖) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [norm_nonneg k])]
        have hfk : Real.sqrt (paraWeight k) ^ m' * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ ≤
            Real.sqrt (d + 1 : ℝ) ^ m' * F m' := calc
          Real.sqrt (paraWeight k) ^ m' * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖
              ≤ (Real.sqrt (d + 1 : ℝ) * (1 + ‖k‖)) ^ m' *
                  ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsk m') (norm_nonneg _)
          _ = Real.sqrt (d + 1 : ℝ) ^ m' * ((1 + ‖k‖) ^ m' *
                ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖) := by rw [mul_pow]; ring
          _ ≤ Real.sqrt (d + 1 : ℝ) ^ m' * F m' :=
              mul_le_mul_of_nonneg_left (hF m' k) (by positivity)
        have hvi (i : Fin d) : Real.sqrt (paraWeight k) ^ m' *
            ‖∑' r : Fin (d + 1) → ℤ, UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
              ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ ≤
            2 * π * Real.sqrt 2 ^ m' * kolmogorovParaBound d σ V F Lf (m' + 1) *
              Real.sqrt (d + 1 : ℝ) ^ m' * V m' := by
          let C := kolmogorovParaBound d σ V F Lf (m' + 1)
          let maj (r : Fin (d + 1) → ℤ) : ℝ :=
            (2 * π * Real.sqrt 2 ^ m' * C * Real.sqrt (d + 1 : ℝ) ^ m') *
              ((1 + ‖k - r‖) ^ m' * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r)‖)
          have hmv : Summable fun r : Fin (d + 1) → ℤ ↦
              (1 + ‖r‖) ^ m' * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ := by
            simpa only [one_mul, mul_comm] using
              TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
                (liftToTorus_mem_smoothFunctions (v.smooth i)) zero_le_one m'
          have hmaj_sum : Summable maj := ((Equiv.subLeft k).summable_iff.2 hmv).mul_left _
          have hpt (r : Fin (d + 1) → ℤ) : Real.sqrt (paraWeight k) ^ m' *
              ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ ≤
              maj r := by
            have hpeet : Real.sqrt (paraWeight k) ≤
                Real.sqrt 2 * Real.sqrt (paraWeight (k - r)) * Real.sqrt (paraWeight r) := by
              have hp := paraWeight_add_le (k - r) r; rw [sub_add_cancel] at hp
              calc Real.sqrt (paraWeight k) ≤
                    Real.sqrt (2 * paraWeight (k - r) * paraWeight r) := Real.sqrt_le_sqrt hp
                _ = Real.sqrt 2 * Real.sqrt (paraWeight (k - r)) * Real.sqrt (paraWeight r) := by
                    rw [Real.sqrt_mul (by linarith [one_le_paraWeight (k - r)]),
                      Real.sqrt_mul (by positivity)]
            have hskr : Real.sqrt (paraWeight (k - r)) ≤
                Real.sqrt (d + 1 : ℝ) * (1 + ‖k - r‖) := calc
              Real.sqrt (paraWeight (k - r)) ≤
                  Real.sqrt ((d + 1 : ℝ) * (1 + ‖k - r‖) ^ 2) :=
                Real.sqrt_le_sqrt (paraWeight_le_mul_one_add_norm_sq (k - r))
              _ = Real.sqrt (d + 1 : ℝ) * (1 + ‖k - r‖) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [norm_nonneg (k - r)])]
            have hr_le : |(r i.succ : ℝ)| ≤ Real.sqrt (paraWeight r) := Real.abs_le_sqrt (by
              rw [paraWeight_apply]; linarith [abs_nonneg (r 0 : ℝ),
                Finset.single_le_sum (f := fun l : Fin d ↦ (r l.succ : ℝ) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)])
            have hn : ‖(2 * π * I * (r i.succ : ℂ))‖ ≤ 2 * π * Real.sqrt (paraWeight r) := by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, Complex.norm_intCast]
              exact mul_le_mul_of_nonneg_left hr_le (by positivity)
            have hpow_le : Real.sqrt (paraWeight k) ^ m' ≤
                (Real.sqrt 2 * (Real.sqrt (d + 1 : ℝ) * (1 + ‖k - r‖)) *
                  Real.sqrt (paraWeight r)) ^ m' := pow_le_pow_left₀ (Real.sqrt_nonneg _)
                (hpeet.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hskr (by positivity)) (by positivity))) m'
            calc Real.sqrt (paraWeight k) ^ m' *
                  ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                    ((2 * π * I * (r i.succ : ℂ)) *
                      UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖
                ≤ (Real.sqrt 2 * (Real.sqrt (d + 1 : ℝ) * (1 + ‖k - r‖)) *
                    Real.sqrt (paraWeight r)) ^ m' *
                    (‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r)‖ *
                      (2 * π * Real.sqrt (paraWeight r) *
                        ‖UnitAddTorus.mFourierCoeff (liftToTorus u) r‖)) := by
                  rw [norm_mul, norm_mul]
                  exact mul_le_mul hpow_le (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (norm_nonneg _))
                    (by positivity) (by positivity)
              _ = (2 * π * Real.sqrt 2 ^ m' * Real.sqrt (d + 1 : ℝ) ^ m') *
                    ((1 + ‖k - r‖) ^ m' *
                      ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r)‖) *
                    (Real.sqrt (paraWeight r) ^ (m' + 1) *
                      ‖UnitAddTorus.mFourierCoeff (liftToTorus u) r‖) := by
                  simp only [pow_succ, mul_pow]; ring
              _ ≤ (2 * π * Real.sqrt 2 ^ m' * Real.sqrt (d + 1 : ℝ) ^ m') *
                    ((1 + ‖k - r‖) ^ m' *
                      ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r)‖) * C :=
                  mul_le_mul_of_nonneg_left (ih r) (by positivity)
              _ = maj r := by simp only [maj]; ring
          have hterm_sum : Summable fun r : Fin (d + 1) → ℤ ↦
              ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                ((2 * π * I * (r i.succ : ℂ)) *
                  UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ :=
            Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦
              (le_mul_of_one_le_left (norm_nonneg _)
                (one_le_pow₀ (Real.one_le_sqrt.2 (one_le_paraWeight k)))).trans (hpt r)) hmaj_sum
          calc Real.sqrt (paraWeight k) ^ m' * ‖∑' r,
                  UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                    ((2 * π * I * (r i.succ : ℂ)) *
                      UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖
              ≤ ∑' r, Real.sqrt (paraWeight k) ^ m' *
                  ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                    ((2 * π * I * (r i.succ : ℂ)) *
                      UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ := by
                rw [tsum_mul_left]
                exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_sum) (by positivity)
            _ ≤ ∑' r, maj r := (hterm_sum.mul_left _).tsum_le_tsum hpt hmaj_sum
            _ = (2 * π * Real.sqrt 2 ^ m' * C * Real.sqrt (d + 1 : ℝ) ^ m') *
                  ∑' r, (1 + ‖r‖) ^ m' *
                    ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ := by
                simp only [maj, tsum_mul_left]; congr 1
                exact (Equiv.subLeft k).tsum_eq fun r ↦
                  (1 + ‖r‖) ^ m' * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖
            _ ≤ 2 * π * Real.sqrt 2 ^ m' * C * Real.sqrt (d + 1 : ℝ) ^ m' * V m' := by
                exact mul_le_mul_of_nonneg_left (hV m' i)
                  (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                    (kolmogorovParaBound_nonneg hV0 hF0 hLf0 (m' + 1))) (by positivity))
        rw [hu_rec hk, norm_mul, hs2]
        set rhs := UnitAddTorus.mFourierCoeff (liftToTorus f) k - ∑ i : Fin d, ∑' r,
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r)
        calc Real.sqrt (paraWeight k) ^ m' * paraWeight k * (‖lamInvSym σ k‖ * ‖rhs‖)
            = (paraWeight k * ‖lamInvSym σ k‖) * (Real.sqrt (paraWeight k) ^ m' * ‖rhs‖) := by
              ring
          _ ≤ (3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹) *
                (Real.sqrt (d + 1 : ℝ) ^ m' * F m' +
                  d * (2 * π * Real.sqrt 2 ^ m' * kolmogorovParaBound d σ V F Lf (m' + 1) *
                    Real.sqrt (d + 1 : ℝ) ^ m' * V m')) := by
              refine mul_le_mul (paraWeight_mul_norm_lamInvSym_le hσ k) ?_ (by positivity)
                (by positivity)
              calc Real.sqrt (paraWeight k) ^ m' * ‖rhs‖
                  ≤ Real.sqrt (paraWeight k) ^ m' *
                      (‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ + ∑ i : Fin d, ‖∑' r,
                        UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                          ((2 * π * I * (r i.succ : ℂ)) *
                            UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖) :=
                    mul_le_mul_of_nonneg_left
                      ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
                      (by positivity)
                _ = Real.sqrt (paraWeight k) ^ m' *
                      ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ +
                      ∑ i : Fin d, Real.sqrt (paraWeight k) ^ m' * ‖∑' r,
                        UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                          ((2 * π * I * (r i.succ : ℂ)) *
                            UnitAddTorus.mFourierCoeff (liftToTorus u) r)‖ := by
                    rw [mul_add, Finset.mul_sum]
                _ ≤ Real.sqrt (d + 1 : ℝ) ^ m' * F m' + ∑ _i : Fin d,
                      (2 * π * Real.sqrt 2 ^ m' * kolmogorovParaBound d σ V F Lf (m' + 1) *
                        Real.sqrt (d + 1 : ℝ) ^ m' * V m') :=
                    add_le_add hfk (Finset.sum_le_sum fun i _ ↦ hvi i)
                _ = _ := by simp

private lemma one_add_norm_pow_le_paraWeight_pow {d : ℕ} (k : Fin (d + 1) → ℤ) :
    (1 + ‖k‖) ^ (d + 2) ≤ 2 ^ (d + 2) * Real.sqrt (paraWeight k) ^ (2 * (d + 2)) := by
  have hle : 1 + ‖k‖ ≤ 2 * paraWeight k := by
    linarith [norm_le_paraWeight k, one_le_paraWeight k]
  calc (1 + ‖k‖) ^ (d + 2) ≤ (2 * paraWeight k) ^ (d + 2) :=
        pow_le_pow_left₀ (by positivity) hle (d + 2)
    _ = 2 ^ (d + 2) * paraWeight k ^ (d + 2) := by rw [mul_pow]
    _ = 2 ^ (d + 2) * Real.sqrt (paraWeight k) ^ (2 * (d + 2)) := by
        rw [pow_mul, Real.sq_sqrt (by linarith [one_le_paraWeight k])]

private lemma supNorm_le_of_mFourierCoeff_decay {d : ℕ} {g : SpaceTimeTorus d → ℝ}
    (hg_sm : IsSmoothSpaceTime d g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k : Fin (d + 1) → ℤ,
      ‖UnitAddTorus.mFourierCoeff (liftToTorus g) k‖ ≤ C * ((1 + ‖k‖) ^ (d + 2))⁻¹) :
    supNorm g ≤ C * ∑' k : Fin (d + 1) → ℤ, ((1 + ‖k‖) ^ (d + 2))⁻¹ := by
  have hsum_inv : Summable fun k : Fin (d + 1) → ℤ ↦ ((1 + ‖k‖) ^ (d + 2))⁻¹ := by
    simpa [Fintype.card_fin] using
      (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin (d + 1)))
  have hsum_g : Summable fun k : Fin (d + 1) → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff (liftToTorus g) k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hC (hsum_inv.mul_left C)
  refine supNorm_le (mul_nonneg hC0 (tsum_nonneg fun _ ↦ by positivity)) fun p ↦ ?_
  have hhas := Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
    (liftToTorus_mem_smoothFunctions hg_sm)) (spaceTimeEquiv d p)
  simp only [Pi.smul_apply] at hhas
  have hsum_pt : Summable fun k : Fin (d + 1) → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff (liftToTorus g) k •
        UnitAddTorus.mFourier k (spaceTimeEquiv d p)‖ := by
    simpa [norm_smul, UnitAddTorus.norm_mFourier_apply] using hsum_g
  calc |g p| = ‖liftToTorus g (spaceTimeEquiv d p)‖ := by
        simp [liftToTorus_apply, Complex.norm_real]
    _ = ‖∑' k, UnitAddTorus.mFourierCoeff (liftToTorus g) k •
          UnitAddTorus.mFourier k (spaceTimeEquiv d p)‖ := by rw [hhas.tsum_eq]
    _ ≤ ∑' k, ‖UnitAddTorus.mFourierCoeff (liftToTorus g) k •
          UnitAddTorus.mFourier k (spaceTimeEquiv d p)‖ := norm_tsum_le_tsum_norm hsum_pt
    _ = ∑' k, ‖UnitAddTorus.mFourierCoeff (liftToTorus g) k‖ := by
        simp [UnitAddTorus.norm_mFourier_apply]
    _ ≤ ∑' k, C * ((1 + ‖k‖) ^ (d + 2))⁻¹ :=
        hsum_g.tsum_le_tsum hC (hsum_inv.mul_left C)
    _ = C * ∑' k, ((1 + ‖k‖) ^ (d + 2))⁻¹ := tsum_mul_left

/-- **Quantitative uniform $C^0$ (`supNorm`) bootstrap estimate** for smooth spatial mean-zero
solutions to `kolmogorovOp v σ u = f`. -/
theorem supNorm_le_of_kolmogorovOp_eq {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {u f : SpaceTimeTorus d → ℝ} (hu_sm : IsSmoothSpaceTime d u)
    (hu_mean : IsMeanZeroSpace d u) (hf_sm : IsSmoothSpaceTime d f)
    (hEq : ∀ p, kolmogorovOp v σ u p = f p) {V F : ℕ → ℝ} (hV0 : ∀ m, 0 ≤ V m)
    (hF0 : ∀ m, 0 ≤ F m)
    (hV : ∀ m i, ∑' r : Fin (d + 1) → ℤ,
      (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ ≤ V m)
    (hF : ∀ m k, (1 + ‖k‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ ≤ F m)
    {Lf : ℝ} (hLf0 : 0 ≤ Lf) (hLf : ∫ p : SpaceTimeTorus d, f p ^ 2 ≤ Lf ^ 2) :
    supNorm u ≤ kolmogorovSupBound d σ V F Lf := by
  rw [kolmogorovSupBound_def]
  refine supNorm_le_of_mFourierCoeff_decay hu_sm
    (mul_nonneg (by positivity) (kolmogorovParaBound_nonneg hV0 hF0 hLf0 _)) fun k ↦ ?_
  have hpb := paraWeight_pow_norm_mFourierCoeff_le v hσ hu_sm hu_mean hf_sm hEq hV0 hF0 hV hF hLf0
    hLf (2 * (d + 2)) k
  have h1 := one_add_norm_pow_le_paraWeight_pow k
  have hpos : (0 : ℝ) < (1 + ‖k‖) ^ (d + 2) := by positivity
  have hmul : ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖ * (1 + ‖k‖) ^ (d + 2) ≤
      2 ^ (d + 2) * kolmogorovParaBound d σ V F Lf (2 * (d + 2)) := by
    calc ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖ * (1 + ‖k‖) ^ (d + 2)
        ≤ ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖ *
            (2 ^ (d + 2) * Real.sqrt (paraWeight k) ^ (2 * (d + 2))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = 2 ^ (d + 2) * (Real.sqrt (paraWeight k) ^ (2 * (d + 2)) *
            ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖) := by ring
      _ ≤ 2 ^ (d + 2) * kolmogorovParaBound d σ V F Lf (2 * (d + 2)) :=
          mul_le_mul_of_nonneg_left hpb (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  exact hmul

/-- **Quantitative spatial-gradient $C^0$ (`supNorm`) bootstrap estimate** for smooth spatial
mean-zero solutions to `kolmogorovOp v σ u = f`. -/
theorem supNorm_partialSpace_le_of_kolmogorovOp_eq {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ}
    (hσ : σ ≠ 0) {u f : SpaceTimeTorus d → ℝ} (hu_sm : IsSmoothSpaceTime d u)
    (hu_mean : IsMeanZeroSpace d u) (hf_sm : IsSmoothSpaceTime d f)
    (hEq : ∀ p, kolmogorovOp v σ u p = f p) {V F : ℕ → ℝ} (hV0 : ∀ m, 0 ≤ V m)
    (hF0 : ∀ m, 0 ≤ F m)
    (hV : ∀ m i, ∑' r : Fin (d + 1) → ℤ,
      (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ ≤ V m)
    (hF : ∀ m k, (1 + ‖k‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ ≤ F m)
    {Lf : ℝ} (hLf0 : 0 ≤ Lf) (hLf : ∫ p : SpaceTimeTorus d, f p ^ 2 ≤ Lf ^ 2) (i : Fin d) :
    supNorm (partialSpace i u) ≤ kolmogorovGradSupBound d σ V F Lf := by
  rw [kolmogorovGradSupBound_def]
  refine supNorm_le_of_mFourierCoeff_decay (isSmoothSpaceTime_partialSpace i hu_sm)
    (mul_nonneg (by positivity) (kolmogorovParaBound_nonneg hV0 hF0 hLf0 _)) fun k ↦ ?_
  have hd_eq : liftToTorus (partialSpace i u) =
      UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single i.succ 1) := by
    ext z; obtain ⟨p, rfl⟩ := (spaceTimeEquiv d).surjective z
    rw [lineDeriv_liftToTorus_succ i hu_sm p, liftToTorus_apply, AddEquiv.symm_apply_apply]
  have hcoeff : ‖UnitAddTorus.mFourierCoeff (liftToTorus (partialSpace i u)) k‖ ≤
      2 * π * Real.sqrt (paraWeight k) * ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖ := by
    rw [hd_eq, mFourierCoeff_lineDeriv_single (liftToTorus_mem_smoothFunctions hu_sm) i.succ k,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, Complex.norm_intCast]
    have hki : |(k i.succ : ℝ)| ≤ Real.sqrt (paraWeight k) := Real.abs_le_sqrt (by
      rw [paraWeight_apply]
      linarith [abs_nonneg (k 0 : ℝ),
        Finset.single_le_sum (f := fun l : Fin d ↦ (k l.succ : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)])
    gcongr
  have hpb := paraWeight_pow_norm_mFourierCoeff_le v hσ hu_sm hu_mean hf_sm hEq hV0 hF0 hV hF hLf0
    hLf (2 * (d + 2) + 1) k
  have h1 := one_add_norm_pow_le_paraWeight_pow k
  have hpos : (0 : ℝ) < (1 + ‖k‖) ^ (d + 2) := by positivity
  rw [← div_eq_mul_inv]
  rw [le_div_iff₀ hpos]
  calc ‖UnitAddTorus.mFourierCoeff (liftToTorus (partialSpace i u)) k‖ * (1 + ‖k‖) ^ (d + 2)
      ≤ (2 * π * Real.sqrt (paraWeight k) * ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖) *
          (2 ^ (d + 2) * Real.sqrt (paraWeight k) ^ (2 * (d + 2))) :=
        mul_le_mul hcoeff h1 (by positivity) (by positivity)
    _ = 2 * π * 2 ^ (d + 2) * (Real.sqrt (paraWeight k) ^ (2 * (d + 2) + 1) *
          ‖UnitAddTorus.mFourierCoeff (liftToTorus u) k‖) := by rw [pow_succ]; ring
    _ ≤ 2 * π * 2 ^ (d + 2) * kolmogorovParaBound d σ V F Lf (2 * (d + 2) + 1) :=
        mul_le_mul_of_nonneg_left hpb (by positivity)

end FourierBootstrap

end Papers.arxiv_2106_00953
