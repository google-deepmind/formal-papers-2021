module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Michael Perlmutter, Nada
   Sissouno, Aditya Viswanathan, "Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably
   Accurate and Noise Robust Numerical Inversion of Spectrogram Measurements", arXiv:2106.02517,
   https://arxiv.org/abs/2106.02517, DOI: https://doi.org/10.1007/s00041-022-09988-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02517.Algorithms
public import Papers.arxiv_2106_02517.CompactInformalCounterexample

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Non-Vacuity Witnesses for the Main Phase Retrieval Theorems

Unconditional, non-degenerate joint-hypothesis non-vacuity witnesses (verified under standard Lean
axioms) for Theorem 2, Corollary 2, Corollary 1, and Theorem 3 using `ptycNonvacuousSignal` and
`counterexampleSignal`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_02517

/-! ### 1. Compactly Supported `C^4` Witness Signal and Smoothness -/

section PtycSignal

/-- Non-zero `C^4` witness signal `cos^6(x)` on `[-π/2, π/2]`, supported in `(-2, 2)`. -/
noncomputable def ptycNonvacuousSignal (x : ℝ) : ℂ :=
  if x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then ((Real.cos x ^ 6 : ℝ) : ℂ) else 0

/-- Definitional formula for `ptycNonvacuousSignal`. -/
theorem ptycNonvacuousSignal_def : ptycNonvacuousSignal = fun x : ℝ ↦
    if x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then ((Real.cos x ^ 6 : ℝ) : ℂ) else 0 := by
  ext x; simp only [ptycNonvacuousSignal]

/-- Pointwise evaluation formula for `ptycNonvacuousSignal`. -/
@[simp, grind =]
theorem ptycNonvacuousSignal_apply (x : ℝ) : ptycNonvacuousSignal x =
    if x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then ((Real.cos x ^ 6 : ℝ) : ℂ) else 0 := by
  simp only [ptycNonvacuousSignal]

/-- `ptycNonvacuousSignal` is non-zero (equal to `1` at `0`). -/
theorem ptycNonvacuousSignal_ne_zero : ptycNonvacuousSignal ≠ 0 := fun h0 ↦ by
  have hval := congrFun h0 0
  have h0m : (0 : ℝ) ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp [ptycNonvacuousSignal_apply, h0m] at hval

/-- Support containment `supp(ptycNonvacuousSignal) ⊆ (-2, 2)`. -/
theorem ptycNonvacuousSignal_support : Function.support ptycNonvacuousSignal ⊆ Set.Ioo (-2) 2 := by
  intro x hx; by_contra hx'
  have hnot : x ∉ Set.Icc (-Real.pi / 2) (Real.pi / 2) := fun hcc ↦
    hx' ⟨by linarith [Real.pi_lt_d2, hcc.1], by linarith [Real.pi_lt_d2, hcc.2]⟩
  simp [ptycNonvacuousSignal_apply, hnot] at hx

private lemma hasDerivAt_ite_Icc_half {g g' : ℝ → ℂ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hneg : g (-Real.pi / 2) = 0) (hpos : g (Real.pi / 2) = 0)
    (hneg' : g' (-Real.pi / 2) = 0) (hpos' : g' (Real.pi / 2) = 0) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then g t else 0)
      (if x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then g' x else 0) x := by
  have hend : ∀ a ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), g a = 0 → g' a = 0 →
      HasDerivAt (fun t ↦ if t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then g t else 0) 0 a :=
    fun a ha hga hg'a ↦ by
      have ho := hasDerivAt_iff_isLittleO.mp (hg a)
      rw [hg'a, Asymptotics.isLittleO_iff] at ho
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [ho hc] with t ht
      simp only [ha, ↓reduceIte, hga, sub_zero, smul_zero] at ht ⊢
      exact (by split_ifs <;> simp :
        ‖if t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then g t else 0‖ ≤ ‖g t‖).trans ht
  by_cases hx : x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)
  · simp only [hx, ↓reduceIte]
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · rw [hneg']; exact hend (-Real.pi / 2) hx hneg hneg'
    · rcases eq_or_lt_of_le hx.2 with rfl | h2
      · rw [hpos']; exact hend (Real.pi / 2) hx hpos hpos'
      · refine (hg x).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with t ht
        simp [Set.mem_Icc, ht.1.le, ht.2.le]
  · simp only [hx, ↓reduceIte]
    refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht
    simp [show t ∉ Set.Icc (-Real.pi / 2) (Real.pi / 2) from ht]

private lemma hasDerivAt_ite_cos_pow_mul_half {m : ℕ} (hm : 2 ≤ m) {P : ℝ → ℂ}
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then
        ((Real.cos t ^ m : ℝ) : ℂ) * P t else 0)
      (if x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then ((Real.cos x ^ (m - 1) : ℝ) : ℂ) *
        (-(m : ℂ) * (Real.sin x : ℂ) * P x + (Real.cos x : ℂ) * deriv P x) else 0) x := by
  have hneg : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hmul : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ ((Real.cos u ^ m : ℝ) : ℂ) * P u)
      (((Real.cos t ^ (m - 1) : ℝ) : ℂ) *
        (-(m : ℂ) * (Real.sin t : ℂ) * P t + (Real.cos t : ℂ) * deriv P t)) t := fun t ↦ by
    refine ((((Real.hasDerivAt_cos t).pow m).ofReal_comp).mul
      ((contDiff_infty_iff_deriv.mp hP).1 t).hasDerivAt).congr_deriv ?_
    have hs : Real.cos t ^ m = Real.cos t ^ (m - 1) * Real.cos t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [Pi.pow_apply]; rw [hs]; push_cast; ring
  exact hasDerivAt_ite_Icc_half hmul (by simp [hneg, zero_pow (by omega : m ≠ 0)])
    (by simp [Real.cos_pi_div_two, zero_pow (by omega : m ≠ 0)])
    (by simp [hneg, zero_pow (by omega : m - 1 ≠ 0)])
    (by simp [Real.cos_pi_div_two, zero_pow (by omega : m - 1 ≠ 0)]) x

private lemma contDiff_ite_cos_pow_mul_half :
    ∀ (k m : ℕ), k + 2 ≤ m → ∀ (P : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) P →
      ContDiff ℝ (k : ℕ) (fun x : ℝ ↦ if x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then
        ((Real.cos x ^ m : ℝ) : ℂ) * P x else 0)
  | 0, m, hm, P, hP => by
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun x ↦
      (hasDerivAt_ite_cos_pow_mul_half hm hP x).differentiableAt
  | k + 1, m, hm, P, hP => by
    let P' : ℝ → ℂ := fun x ↦ -(m : ℂ) * (Real.sin x : ℂ) * P x + (Real.cos x : ℂ) * deriv P x
    have hP'_cd : ContDiff ℝ (⊤ : ℕ∞) P' :=
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin)).mul hP).add
        ((Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).mul (contDiff_infty_iff_deriv.mp hP).2)
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_ite_cos_pow_mul_half (by omega) hP x).differentiableAt,
      fun hk_top ↦ by simp at hk_top, ?_⟩
    rw [show deriv (fun t ↦ if t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then
        ((Real.cos t ^ m : ℝ) : ℂ) * P t else 0) = fun x ↦
      if x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) then ((Real.cos x ^ (m - 1) : ℝ) : ℂ) * P' x
      else 0 from funext fun x ↦ (hasDerivAt_ite_cos_pow_mul_half (by omega) hP x).deriv]
    exact contDiff_ite_cos_pow_mul_half k (m - 1) (by omega) P' hP'_cd

/-- Smoothness `ContDiff ℝ 4 ptycNonvacuousSignal`. -/
theorem ptycNonvacuousSignal_contDiff : ContDiff ℝ 4 ptycNonvacuousSignal := by
  simpa [ptycNonvacuousSignal_def] using
    contDiff_ite_cos_pow_mul_half 4 6 (by decide) (fun _ ↦ (1 : ℂ)) contDiff_const

end PtycSignal

/-! ### 2. Exact Fourier Coefficients and `3`-Fourier Decay -/

section PtycFourierDecay

private lemma cos_pow_six_eq (x : ℝ) : Real.cos x ^ 6 =
    (10 + 15 * Real.cos (2 * x) + 6 * Real.cos (4 * x) + Real.cos (6 * x)) / 32 := by
  have h4 : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
    rw [show (4 : ℝ) * x = 2 * (2 * x) by ring, Real.cos_two_mul]
  have hs : Real.sin (2 * x) * Real.sin (2 * x) = 1 - Real.cos (2 * x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * x)]
  have h6 : Real.cos (6 * x) = 4 * Real.cos (2 * x) ^ 3 - 3 * Real.cos (2 * x) := by
    rw [show (6 : ℝ) * x = 2 * (2 * x) + 2 * x by ring, Real.cos_add, Real.cos_two_mul,
      Real.sin_two_mul, show 2 * Real.sin (2 * x) * Real.cos (2 * x) * Real.sin (2 * x) =
      2 * Real.cos (2 * x) * (Real.sin (2 * x) * Real.sin (2 * x)) by ring, hs]; ring
  rw [h4, h6, Real.cos_two_mul]; ring

private lemma fourierCoeffPi_ptycNonvacuousSignal_eq (n : ℤ) :
    fourierCoeffPi ptycNonvacuousSignal n = (((2 * Real.pi)⁻¹ *
      ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x ^ 6 * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) := by
  let h : ℝ → ℂ := fun x ↦ ptycNonvacuousSignal x * Complex.exp (-Complex.I * n * x)
  have hh_int : ∀ a b : ℝ, IntervalIntegrable h MeasureTheory.volume a b := fun a b ↦
    (ptycNonvacuousSignal_contDiff.continuous.mul (by fun_prop)).intervalIntegrable a b
  have hz_int : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Icc a b, x ≤ -Real.pi / 2 ∨ Real.pi / 2 ≤ x) →
      ∫ x in a..b, h x = 0 := fun a b hab hbd ↦
    (intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; dsimp [h]
      have hz : ptycNonvacuousSignal x = 0 := by
        rw [ptycNonvacuousSignal_apply]; split_ifs with hc
        · rcases hbd x hx with h1 | h2
          · rw [show x = -Real.pi / 2 by linarith [hc.1]]; simp [neg_div, Real.cos_pi_div_two]
          · rw [show x = Real.pi / 2 by linarith [hc.2]]; simp [Real.cos_pi_div_two]
        · rfl
      rw [hz, zero_mul]).trans intervalIntegral.integral_zero
  have hL := hz_int (-Real.pi) (-Real.pi / 2) (by linarith [Real.pi_pos]) fun _ hx ↦ Or.inl hx.2
  have hR := hz_int (Real.pi / 2) Real.pi (by linarith [Real.pi_pos]) fun _ hx ↦ Or.inr hx.1
  have hsplit : ∫ x in (-Real.pi)..Real.pi, h x = ∫ x in (-Real.pi / 2)..(Real.pi / 2), h x := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hh_int (-Real.pi) (-Real.pi / 2)) (hh_int (-Real.pi / 2) (Real.pi / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hh_int (-Real.pi) (Real.pi / 2)) (hh_int (Real.pi / 2) Real.pi)
    rw [hL, zero_add] at h1; rw [← h1, hR, add_zero] at h2; exact h2.symm
  have hmid : ∫ x in (-Real.pi / 2)..(Real.pi / 2), h x = ∫ x in (-Real.pi / 2)..(Real.pi / 2),
      (((Real.cos x ^ 6 * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
        Complex.I * ((Real.cos x ^ 6 * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      dsimp [h]; rw [ptycNonvacuousSignal_apply, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      have hexp : Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) =
          ((Real.cos ((n : ℝ) * x) : ℝ) : ℂ) - Complex.I * ((Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := by
        rw [show -Complex.I * (n : ℂ) * (x : ℂ) = (-((n : ℝ) * x) : ℝ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]; push_cast; ring
      rw [hexp]; push_cast; ring
  have hsin0 : ∫ x in (-Real.pi / 2)..(Real.pi / 2),
      Real.cos x ^ 6 * Real.sin ((n : ℝ) * x) = 0 := by
    have hc := intervalIntegral.integral_comp_neg (a := -Real.pi / 2) (b := Real.pi / 2)
      (fun x : ℝ ↦ Real.cos x ^ 6 * Real.sin ((n : ℝ) * x))
    rw [show -(Real.pi / 2) = -Real.pi / 2 by ring,
      show -(-Real.pi / 2) = Real.pi / 2 by ring] at hc
    have hneg : ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x ^ 6 * Real.sin ((n : ℝ) * x) =
        ∫ x in (-Real.pi / 2)..(Real.pi / 2), -(Real.cos x ^ 6 * Real.sin ((n : ℝ) * x)) :=
      hc.symm.trans (intervalIntegral.integral_congr fun x _ ↦ by simp [mul_neg])
    rw [intervalIntegral.integral_neg] at hneg; linarith
  rw [fourierCoeffPi_def]; change (1 / (2 * Real.pi : ℂ)) * ∫ x in (-Real.pi)..Real.pi, h x = _
  rw [hsplit, hmid, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin0,
    Complex.ofReal_zero, mul_zero, sub_zero]
  push_cast; ring

private lemma integral_cos_int_mul_half_pi (k : ℤ) :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos ((k : ℝ) * x) =
      if k = 0 then Real.pi else if k % 2 = 0 then 0
      else 2 * Real.sin ((k : ℝ) * Real.pi / 2) / (k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [intervalIntegral.integral_const]; ring
  · have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hint : ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos ((k : ℝ) * x) =
        2 * Real.sin ((k : ℝ) * Real.pi / 2) / (k : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
          ((((hasDerivAt_id' x).const_mul (k : ℝ)).sin).div_const (k : ℝ)).congr_deriv (by
            simp only [mul_one]; field_simp)) (Continuous.intervalIntegrable (by fun_prop) _ _),
        show (k : ℝ) * (-Real.pi / 2) = -((k : ℝ) * Real.pi / 2) by ring, Real.sin_neg,
        show (k : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi / 2 by ring]; ring
    rw [hint, ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]
    split_ifs with hev
    · rw [show (k : ℝ) * Real.pi / 2 = ((k / 2 : ℤ) : ℝ) * Real.pi by
        have hq : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : k = 2 * (k / 2))
        rw [hq]; ring, Real.sin_int_mul_pi, mul_zero, zero_div]
    · rfl

private lemma ptyc_cos_integral_eq (n : ℤ) :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x ^ 6 * Real.cos ((n : ℝ) * x) =
      (20 * (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos ((n : ℝ) * x)) +
       15 * (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos (((n - 2 : ℤ) : ℝ) * x)) +
       15 * (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos (((n + 2 : ℤ) : ℝ) * x)) +
       6 * (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos (((n - 4 : ℤ) : ℝ) * x)) +
       6 * (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos (((n + 4 : ℤ) : ℝ) * x)) +
       (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos (((n - 6 : ℤ) : ℝ) * x)) +
       (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos (((n + 6 : ℤ) : ℝ) * x))) / 64 := by
  have hfx : ∀ x : ℝ, Real.cos x ^ 6 * Real.cos ((n : ℝ) * x) =
      (20 * Real.cos ((n : ℝ) * x) + 15 * Real.cos (((n - 2 : ℤ) : ℝ) * x) +
       15 * Real.cos (((n + 2 : ℤ) : ℝ) * x) + 6 * Real.cos (((n - 4 : ℤ) : ℝ) * x) +
       6 * Real.cos (((n + 4 : ℤ) : ℝ) * x) + Real.cos (((n - 6 : ℤ) : ℝ) * x) +
       Real.cos (((n + 6 : ℤ) : ℝ) * x)) / 64 := fun x ↦ by
    have t2 := Real.two_mul_cos_mul_cos ((n : ℝ) * x) (2 * x)
    have t4 := Real.two_mul_cos_mul_cos ((n : ℝ) * x) (4 * x)
    have t6 := Real.two_mul_cos_mul_cos ((n : ℝ) * x) (6 * x)
    have hs : ∀ m : ℤ, ((n - m : ℤ) : ℝ) * x = (n : ℝ) * x - (m : ℝ) * x ∧
        ((n + m : ℤ) : ℝ) * x = (n : ℝ) * x + (m : ℝ) * x :=
      fun m ↦ ⟨by push_cast; ring, by push_cast; ring⟩
    rw [(hs 2).1, (hs 2).2, (hs 4).1, (hs 4).2, (hs 6).1, (hs 6).2, cos_pow_six_eq]; linarith
  simp_rw [hfx, intervalIntegral.integral_div]
  repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]

private noncomputable def ptycCoeffAbs (k : ℕ) : ℝ :=
  if k % 2 = 0 then
    if k = 0 then 5 / 32 else if k = 2 then 15 / 128
    else if k = 4 then 3 / 64 else if k = 6 then 1 / 128 else 0
  else 720 / (Real.pi * |(k : ℝ) * ((k : ℝ) ^ 2 - 4) * ((k : ℝ) ^ 2 - 16) * ((k : ℝ) ^ 2 - 36)|)

private lemma ptycCoeffAbs_nonneg (k : ℕ) : 0 ≤ ptycCoeffAbs k := by
  unfold ptycCoeffAbs; split_ifs <;> positivity

private lemma ptycCoeffAbs_even_gt_six {k : ℕ} (hk : 8 ≤ k) (he : k % 2 = 0) :
    ptycCoeffAbs k = 0 := by
  simp [ptycCoeffAbs, he, show k ≠ 0 by omega, show k ≠ 2 by omega, show k ≠ 4 by omega,
    show k ≠ 6 by omega]

private lemma ptyc_odd_alg {n s : ℝ} (h0 : n ≠ 0) (h2m : n - 2 ≠ 0) (h2p : n + 2 ≠ 0)
    (h4m : n - 4 ≠ 0) (h4p : n + 4 ≠ 0) (h6m : n - 6 ≠ 0) (h6p : n + 6 ≠ 0) :
    (2 * Real.pi)⁻¹ * ((20 * (2 * s / n) + 15 * (2 * (-s) / (n - 2)) +
      15 * (2 * (-s) / (n + 2)) + 6 * (2 * s / (n - 4)) + 6 * (2 * s / (n + 4)) +
      2 * (-s) / (n - 6) + 2 * (-s) / (n + 6)) / 64) =
    (-720 * s) / (Real.pi * (n * (n ^ 2 - 4) * (n ^ 2 - 16) * (n ^ 2 - 36))) := by
  have hn4 : n ^ 2 - 4 ≠ 0 := by
    rw [show n ^ 2 - 4 = (n - 2) * (n + 2) by ring]; exact mul_ne_zero h2m h2p
  have hn16 : n ^ 2 - 16 ≠ 0 := by
    rw [show n ^ 2 - 16 = (n - 4) * (n + 4) by ring]; exact mul_ne_zero h4m h4p
  have hn36 : n ^ 2 - 36 ≠ 0 := by
    rw [show n ^ 2 - 36 = (n - 6) * (n + 6) by ring]; exact mul_ne_zero h6m h6p
  have hpi := Real.pi_ne_zero; field_simp; ring

private lemma norm_fourierCoeffPi_ptycNonvacuousSignal (n : ℤ) :
    ‖fourierCoeffPi ptycNonvacuousSignal n‖ = ptycCoeffAbs n.natAbs := by
  rw [fourierCoeffPi_ptycNonvacuousSignal_eq, Complex.norm_real, Real.norm_eq_abs,
    ptyc_cos_integral_eq]
  simp_rw [integral_cos_int_mul_half_pi]
  by_cases hn : n % 2 = 0
  · have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    rcases (show n = 0 ∨ n = 2 ∨ n = -2 ∨ n = 4 ∨ n = -4 ∨ n = 6 ∨ n = -6 ∨
        (n ≠ 0 ∧ n - 2 ≠ 0 ∧ n + 2 ≠ 0 ∧ n - 4 ≠ 0 ∧ n + 4 ≠ 0 ∧ n - 6 ≠ 0 ∧ n + 6 ≠ 0 ∧
          8 ≤ n.natAbs) by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb
    all_goals try (
      unfold ptycCoeffAbs; norm_num; rw [abs_of_pos (by positivity)]; field_simp; norm_num)
    simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hn, show (n - 2) % 2 = 0 by omega, show (n + 2) % 2 = 0 by omega,
      show (n - 4) % 2 = 0 by omega, show (n + 4) % 2 = 0 by omega,
      show (n - 6) % 2 = 0 by omega, show (n + 6) % 2 = 0 by omega, ↓reduceIte]
    rw [ptycCoeffAbs_even_gt_six hb.2.2.2.2.2.2.2 (by omega)]; norm_num
  · have hnz : n ≠ 0 ∧ n - 2 ≠ 0 ∧ n + 2 ≠ 0 ∧ n - 4 ≠ 0 ∧ n + 4 ≠ 0 ∧ n - 6 ≠ 0 ∧ n + 6 ≠ 0 :=
      by omega
    simp only [hnz.1, hnz.2.1, hnz.2.2.1, hnz.2.2.2.1, hnz.2.2.2.2.1, hnz.2.2.2.2.2.1,
      hnz.2.2.2.2.2.2, hn, show ¬ (n - 2) % 2 = 0 by omega, show ¬ (n + 2) % 2 = 0 by omega,
      show ¬ (n - 4) % 2 = 0 by omega, show ¬ (n + 4) % 2 = 0 by omega,
      show ¬ (n - 6) % 2 = 0 by omega, show ¬ (n + 6) % 2 = 0 by omega, ↓reduceIte]
    set s : ℝ := Real.sin ((n : ℝ) * Real.pi / 2)
    have hsh (k : ℤ) (c : ℝ) (hk : ∃ j : ℤ, k = n + 2 * j ∧ (-1 : ℝ) ^ j = c) :
        Real.sin ((k : ℝ) * Real.pi / 2) = c * s := by
      rcases hk with ⟨j, rfl, rfl⟩
      rw [show ((n + 2 * j : ℤ) : ℝ) * Real.pi / 2 = (n : ℝ) * Real.pi / 2 + (j : ℝ) * Real.pi
        by push_cast; ring, Real.sin_add, Real.sin_int_mul_pi, Real.cos_int_mul_pi]; ring
    rw [hsh (n - 2) (-1) ⟨-1, by omega, by norm_num⟩, hsh (n + 2) (-1) ⟨1, by omega, by norm_num⟩,
      hsh (n - 4) 1 ⟨-2, by omega, by norm_num⟩, hsh (n + 4) 1 ⟨2, by omega, by norm_num⟩,
      hsh (n - 6) (-1) ⟨-3, by omega, by norm_num⟩, hsh (n + 6) (-1) ⟨3, by omega, by norm_num⟩]
    simp only [neg_one_mul, one_mul]
    have halg : (2 * Real.pi)⁻¹ * ((20 * (2 * s / (n : ℝ)) +
          15 * (2 * (-s) / ((n - 2 : ℤ) : ℝ)) + 15 * (2 * (-s) / ((n + 2 : ℤ) : ℝ)) +
          6 * (2 * s / ((n - 4 : ℤ) : ℝ)) + 6 * (2 * s / ((n + 4 : ℤ) : ℝ)) +
          2 * (-s) / ((n - 6 : ℤ) : ℝ) + 2 * (-s) / ((n + 6 : ℤ) : ℝ)) / 64) =
        (-720 * s) / (Real.pi * ((n : ℝ) * ((n : ℝ) ^ 2 - 4) * ((n : ℝ) ^ 2 - 16) *
          ((n : ℝ) ^ 2 - 36))) := by
      push_cast; exact ptyc_odd_alg (Int.cast_ne_zero.mpr hnz.1)
        (fun h ↦ hnz.2.1 (by exact_mod_cast h)) (fun h ↦ hnz.2.2.1 (by exact_mod_cast h))
        (fun h ↦ hnz.2.2.2.1 (by exact_mod_cast h)) (fun h ↦ hnz.2.2.2.2.1 (by exact_mod_cast h))
        (fun h ↦ hnz.2.2.2.2.2.1 (by exact_mod_cast h))
        (fun h ↦ hnz.2.2.2.2.2.2 (by exact_mod_cast h))
    have hsin_abs : |s| = 1 := by
      have harg : (n : ℝ) * Real.pi / 2 = ((n / 2 : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
        have hq : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + 1 := by
          exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
        rw [hq]; ring
      dsimp [s]; rw [harg, Real.sin_add_pi_div_two, Real.cos_int_mul_pi, abs_neg_one_zpow]
    have hna : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hnsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by rw [← sq_abs (n : ℝ), hna]
    have hnn : (0 : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_nonneg _
    unfold ptycCoeffAbs
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, halg, abs_div, abs_mul, abs_neg, abs_mul,
      show |(720 : ℝ)| = 720 by norm_num, hsin_abs, mul_one, abs_of_pos Real.pi_pos]
    simp only [abs_mul, hna, hnsq, abs_of_nonneg hnn]

private lemma ptycCoeffAbs_succ_le_small :
    ∀ k : ℕ, k < 7 → ptycCoeffAbs (k + 1) ≤ ptycCoeffAbs k := fun k hk ↦ by
  have hpi_gt := Real.pi_gt_three; have hpi_lt := Real.pi_lt_d2
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold ptycCoeffAbs; norm_num; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma ptycCoeffAbs_antitone_small {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 7) :
    ptycCoeffAbs b ≤ ptycCoeffAbs a := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ptycCoeffAbs_succ_le_small b (by omega)).trans (ih (by omega) (by omega))

private lemma ptycCoeffAbs_antitone_odd {a b : ℕ} (ha : 7 ≤ a) (hoa : a % 2 = 1) (hob : b % 2 = 1)
    (hab : a ≤ b) : ptycCoeffAbs b ≤ ptycCoeffAbs a := by
  unfold ptycCoeffAbs
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
  have ha_r : (7 : ℝ) ≤ a := by exact_mod_cast ha
  have hab_r : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb_r : (7 : ℝ) ≤ b := by linarith
  have hp : ∀ {x : ℝ}, 7 ≤ x → 0 < x * (x ^ 2 - 4) * (x ^ 2 - 16) * (x ^ 2 - 36) := fun hx ↦
    mul_pos (mul_pos (mul_pos (by linarith) (by nlinarith)) (by nlinarith)) (by nlinarith)
  rw [abs_of_pos (hp ha_r), abs_of_pos (hp hb_r)]
  have hm1 := mul_le_mul hab_r (by nlinarith : (a : ℝ) ^ 2 - 4 ≤
    b ^ 2 - 4) (by nlinarith) (by linarith)
  have hm2 := mul_le_mul hm1 (by nlinarith : (a : ℝ) ^ 2 - 16 ≤ b ^ 2 - 16) (by nlinarith)
    (mul_nonneg (by linarith) (by nlinarith))
  have hmono := mul_le_mul hm2 (by nlinarith : (a : ℝ) ^ 2 - 36 ≤ b ^ 2 - 36) (by nlinarith)
    (mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by nlinarith))
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos (hp ha_r))
    (mul_le_mul_of_nonneg_left hmono Real.pi_pos.le)

private def ptycSupIdx (k : ℕ) : ℕ :=
  if k ≤ 7 then k - 1 else if k % 2 = 0 then k - 1 else k

private lemma ptycSupIdx_antitone {a b : ℕ} (hab : a ≤ b) :
    ptycCoeffAbs (ptycSupIdx b) ≤ ptycCoeffAbs (ptycSupIdx a) := by
  by_cases hb7 : b ≤ 7
  · simp only [ptycSupIdx, hab.trans hb7, hb7, ↓reduceIte]
    exact ptycCoeffAbs_antitone_small (by omega) (by omega)
  · by_cases ha8 : 8 ≤ a
    · apply ptycCoeffAbs_antitone_odd <;> (dsimp [ptycSupIdx]; split_ifs <;> omega)
    · have h1 : ptycCoeffAbs (ptycSupIdx b) ≤ ptycCoeffAbs 7 := by
        apply ptycCoeffAbs_antitone_odd le_rfl rfl <;> (dsimp [ptycSupIdx]; split_ifs <;> omega)
      have h2 : ptycCoeffAbs 7 ≤ ptycCoeffAbs (ptycSupIdx a) := by
        rw [show ptycSupIdx a = a - 1 by simp [ptycSupIdx, show a ≤ 7 by omega]]
        exact ptycCoeffAbs_antitone_small (by omega) le_rfl
      exact h1.trans h2

private lemma fourierDecaySup_three_eq_max (f : ℝ → ℂ) (n : ℤ) :
    fourierDecaySup 3 f n =
      max ‖fourierCoeffPi f (n - 1)‖ (max ‖fourierCoeffPi f n‖ ‖fourierCoeffPi f (n + 1)‖) := by
  refine le_antisymm ?_ (max_le
    (norm_fourierCoeffPi_le_fourierDecaySup (by rw [mem_fourierWindow_iff]; simp))
    (max_le (norm_fourierCoeffPi_le_fourierDecaySup (by rw [mem_fourierWindow_iff]; simp))
      (norm_fourierCoeffPi_le_fourierDecaySup (by rw [mem_fourierWindow_iff]; simp))))
  rw [fourierDecaySup_def]
  have hle : ((fourierWindow 3 n).sup fun m ↦ ‖fourierCoeffPi f m‖₊) ≤
      max ‖fourierCoeffPi f (n - 1)‖₊ (max ‖fourierCoeffPi f n‖₊ ‖fourierCoeffPi f (n + 1)‖₊) := by
    refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_fourierWindow_iff] at hm; norm_num at hm
    have hlt : |m - n| < 2 := by linarith
    rw [abs_lt] at hlt
    rcases (show m = n - 1 ∨ m = n ∨ m = n + 1 by omega) with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact_mod_cast hle

private lemma fourierDecaySup_three_ptycNonvacuousSignal (n : ℤ) :
    fourierDecaySup 3 ptycNonvacuousSignal n = ptycCoeffAbs (ptycSupIdx n.natAbs) := by
  simp only [fourierDecaySup_three_eq_max, norm_fourierCoeffPi_ptycNonvacuousSignal]
  by_cases hn0 : n = 0
  · subst hn0; simp [ptycSupIdx, ptycCoeffAbs_antitone_small (a := 0) (b :=
    1) (by omega) (by omega)]
  · have hmax_symm : max (ptycCoeffAbs (n - 1).natAbs)
        (max (ptycCoeffAbs n.natAbs) (ptycCoeffAbs (n + 1).natAbs)) =
        max (ptycCoeffAbs (n.natAbs - 1))
          (max (ptycCoeffAbs n.natAbs) (ptycCoeffAbs (n.natAbs + 1))) := by
      rcases lt_or_gt_of_ne hn0 with hneg | hpos
      · rw [show (n - 1).natAbs = n.natAbs + 1 by omega, show (n + 1).natAbs =
        n.natAbs - 1 by omega,
          max_left_comm, max_comm (ptycCoeffAbs (n.natAbs + 1)), max_left_comm]
      · rw [show (n - 1).natAbs = n.natAbs - 1 by omega, show (n + 1).natAbs =
        n.natAbs + 1 by omega]
    rw [hmax_symm]
    by_cases h7 : n.natAbs ≤ 7
    · have h1 := ptycCoeffAbs_antitone_small (a := n.natAbs - 1) (b := n.natAbs) (by omega) h7
      have h2 : ptycCoeffAbs (n.natAbs + 1) ≤ ptycCoeffAbs (n.natAbs - 1) := by
        by_cases hn7 : n.natAbs = 7
        · rw [hn7, ptycCoeffAbs_even_gt_six (by decide) rfl]; exact ptycCoeffAbs_nonneg _
        · exact ptycCoeffAbs_antitone_small (by omega) (by omega)
      rw [max_eq_left (max_le h1 h2)]; simp [ptycSupIdx, h7]
    · by_cases hev : n.natAbs % 2 = 0
      · have hle := ptycCoeffAbs_antitone_odd (by omega) (by omega) (by omega)
          (by omega : n.natAbs - 1 ≤ n.natAbs + 1)
        rw [ptycCoeffAbs_even_gt_six (by omega) hev, max_eq_right (ptycCoeffAbs_nonneg _),
          max_eq_left hle]; simp [ptycSupIdx, show ¬ n.natAbs ≤ 7 by omega, hev]
      · rw [ptycCoeffAbs_even_gt_six (k := n.natAbs - 1) (by omega) (by omega),
          ptycCoeffAbs_even_gt_six (k := n.natAbs + 1) (by omega) (by omega),
          max_eq_left (ptycCoeffAbs_nonneg _), max_eq_right (ptycCoeffAbs_nonneg _)]
        simp [ptycSupIdx, show ¬ n.natAbs ≤ 7 by omega, hev]

/-- `ptycNonvacuousSignal` satisfies `hasFourierDecay 3`. -/
theorem ptycNonvacuousSignal_hasFourierDecay_three : hasFourierDecay 3 ptycNonvacuousSignal := by
  rw [hasFourierDecay_iff]; refine ⟨by decide, fun n n' hnn' ↦ ?_⟩
  rw [fourierDecaySup_three_ptycNonvacuousSignal n, fourierDecaySup_three_ptycNonvacuousSignal n']
  exact ptycSupIdx_antitone (by rw [← Int.ofNat_le]; simp [hnn'])

end PtycFourierDecay

/-! ### 3. Unconditional Joint Non-Vacuity Witnesses -/

section JointNonvacuity

private lemma exists_ptyc_mask : ∃ m_tilde : ℝ → ℂ, m_tilde ≠ 0 ∧ ContDiff ℝ 4 m_tilde ∧
    Function.support m_tilde ⊆ Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) ∧ 0 < mu2 m_tilde 35 45 369 := by
  have hκ_lt : (35 : ℝ) < (3 / 4 : ℝ) * (369 : ℝ) / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_lt_d2]
  obtain ⟨m_tilde, hm_cd, hm_supp, hmu2⟩ := exists_smooth_compact_mask_mu2_pos (s := 45)
    (by norm_num) (by linarith [Real.two_le_pi]) (by decide : Odd 369) (by decide : 2 ≤ 35)
    (by decide : 2 * 35 - 1 ≤ 369) hκ_lt
  have hne : m_tilde ≠ 0 := fun h0 ↦ by
    have hle := mu2_le_norm_dftVec m_tilde (d := 369) (zero_mem_centeredRange (2 * 35 - 1))
      (zero_mem_centeredRange (2 * 45 - 1))
    have hz : vecZ m_tilde 369 = 0 := by ext p; simp [h0]
    simp [hz, dftVec_apply] at hle; linarith
  exact ⟨m_tilde, hne, hm_cd.of_le (WithTop.coe_le_coe.mpr le_top), hm_supp, hmu2⟩

private lemma ceil_369_eq_45 : (45 : ℕ) = Nat.ceil ((369 : ℝ) * (3 / 4) / (2 * Real.pi)) := by
  symm; rw [Nat.ceil_eq_iff (by norm_num)]; have := Real.pi_gt_d4; have := Real.pi_lt_d4
  refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩ <;> nlinarith

private lemma floor_369_eq_88 : (88 : ℕ) = Nat.floor ((369 : ℝ) * (3 / 4) / Real.pi) := by
  symm; rw [Nat.floor_eq_iff (by positivity)]; have := Real.pi_gt_d4; have := Real.pi_lt_d4
  refine ⟨(le_div_iff₀ Real.pi_pos).mpr ?_, (div_lt_iff₀ Real.pi_pos).mpr ?_⟩ <;> nlinarith

private lemma counterexampleSignal_ne_zero' : counterexampleSignal ≠ 0 := fun h0 ↦ by
  have hval := congrArg Complex.re (congrFun h0 0)
  have h0m : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  simp only [counterexampleSignal_apply, h0m, ↓reduceIte, zero_div, Real.cos_zero, one_pow,
    Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Pi.zero_apply] at hval; norm_num at hval

/-- Joint non-vacuity witness for Theorem 2 at
`k = 4, d = 369, r = 45, s = 45, K = 123, δ = 88, κ = 35, β = 3, a = 2`. -/
theorem thm_ptycmainres_nonvacuous :
    ∃ (f m_tilde : ℝ → ℂ), f ≠ 0 ∧ m_tilde ≠ 0 ∧ 4 ≤ (4 : ℕ) ∧ 0 < (2 : ℝ) ∧
      (2 : ℝ) < Real.pi - 3 / 4 ∧ ContDiff ℝ 4 f ∧ Function.support f ⊆ Set.Ioo (-(2 : ℝ)) 2 ∧
      ContDiff ℝ 4 m_tilde ∧ Function.support m_tilde ⊆ Set.Ioo (-(3 / 4)) (3 / 4) ∧
      Odd 369 ∧ 3 ∣ 369 ∧ Odd 45 ∧ 1 ≤ (3 : ℕ) ∧ (3 : ℝ) < (45 : ℝ) - 1 / 2 ∧
      45 = Nat.ceil ((369 : ℝ) * (3 / 4) / (2 * Real.pi)) ∧ 45 = (45 : ℕ) ∧
      (45 : ℝ) < (369 : ℝ) / 8 - 1 ∧ 88 = Nat.floor ((369 : ℝ) * (3 / 4) / Real.pi) ∧
      5 * (369 : ℝ) / 21 < (88 : ℝ) ∧ (88 : ℝ) < (369 : ℝ) / 4 ∧ 123 = 369 / 3 ∧
      35 = 123 - 88 ∧ hasFourierDecay 3 f ∧ 0 < mu2 m_tilde 35 45 369 ∧
      ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ (hd : Odd 369)
        {Y η : Matrix (centeredRange 369) (centeredRange 369) ℂ}, Y = measZ f m_tilde 369 + η →
        ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
          ∀ (hK : 123 ∣ 369) (hsd : 45 ≤ 369) (h2s : 2 * 45 - 1 ≤ 369)
            (h2κ : 2 * 35 - 1 ≤ 369) (h2κK : 2 * 35 - 1 ≤ 123),
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
              compactMaskPhaseRetrieval m_tilde 3 Y hd hK hsd h2s h2κ h2κK x) ≤
            C_fm * ((mu2 m_tilde 35 45 369 * sigmaMinPartialFourier 369 35 45 h2κ hsd *
                (369 : ℝ) ^ 4)⁻¹ +
              (mu2 m_tilde 35 45 369 * sigmaMinPartialFourier 369 35 45 h2κ hsd)⁻¹ *
                frobNorm (subsampleMatrix hK dvd_rfl η) + ((369 : ℝ)⁻¹) ^ (2 * 4 - 2)) := by
  obtain ⟨m_tilde, hm_ne, hm_cd4, hm_supp, hmu2⟩ := exists_ptyc_mask
  have ha_lt : (2 : ℝ) < Real.pi - 3 / 4 := by linarith [Real.pi_gt_three]
  obtain ⟨C_fm, hC_pos, hbound⟩ := thm_ptycmainres (by decide : 4 ≤ 4) (by norm_num : (0 : ℝ) < 2)
    ha_lt ptycNonvacuousSignal_contDiff ptycNonvacuousSignal_support hm_cd4 hm_supp
  refine ⟨ptycNonvacuousSignal, m_tilde, ptycNonvacuousSignal_ne_zero, hm_ne, by decide,
    by norm_num, ha_lt, ptycNonvacuousSignal_contDiff, ptycNonvacuousSignal_support, hm_cd4,
    hm_supp, by decide, by decide, by decide, by decide, by norm_num, ceil_369_eq_45, rfl,
    by norm_num, floor_369_eq_88, by norm_num, by norm_num, by decide, by decide,
    ptycNonvacuousSignal_hasFourierDecay_three, hmu2, C_fm, hC_pos, fun hd {Y η} hY ↦
    hbound hd (by decide) (by decide) (by decide) (by norm_num) ceil_369_eq_45 rfl (by norm_num)
      floor_369_eq_88 (by norm_num) (by norm_num) (by decide) (by decide)
      ptycNonvacuousSignal_hasFourierDecay_three hmu2 hY⟩

/-- Joint non-vacuity witness for both parts of Corollary 2 at
`k = 4, d = 369, r = 45, s = 45, K = 123, κ = 35, β = 3, a = 2, b = 3/4`. -/
theorem cor_compact_nonvacuous :
    ∃ (f m_tilde : ℝ → ℂ), f ≠ 0 ∧ m_tilde ≠ 0 ∧ 2 ≤ (4 : ℕ) ∧ ContDiff ℝ 4 f ∧
      Function.support f ⊆ Set.Icc (-Real.pi) Real.pi ∧
      Function.support f ⊆ Set.Ioo (-(2 : ℝ)) 2 ∧ ContDiff ℝ 4 m_tilde ∧
      Function.support m_tilde ⊆ Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) ∧ (0 : ℝ) < 3 / 4 ∧
      (3 / 4 : ℝ) ≤ Real.pi ∧ (2 : ℝ) + (3 / 4) ≤ Real.pi ∧ Odd 369 ∧ Odd 45 ∧ Odd 45 ∧
      45 + 45 < 369 ∧ 2 ≤ (45 : ℕ) ∧ 2 ≤ (45 : ℕ) ∧ 123 ∣ 369 ∧
      123 = Nat.floor ((3 / 4 : ℝ) * (369 : ℝ) / Real.pi) + 35 ∧ 2 ≤ (35 : ℕ) ∧
      35 ≤ Nat.floor ((3 / 4 : ℝ) * (369 : ℝ) / Real.pi) ∧ 45 < 2 * 35 - 1 ∧
      2 * 45 - 1 ≤ 369 ∧ 2 * 35 - 1 ≤ 369 ∧ 2 * 35 - 1 ≤ 123 ∧ 1 ≤ (3 : ℕ) ∧
      2 * 3 ≤ 2 * 45 - 1 ∧ hasFourierDecay 3 f ∧ 0 < mu2 m_tilde 35 45 369 ∧
      (369 : ℝ) * (3 / 4) / (2 * Real.pi) ≤ (45 : ℝ) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (hd : Odd 369) (hK : 123 ∣ 369) (hsκ : 45 < 2 * 35 - 1)
        (h2s : 2 * 45 - 1 ≤ 369) (h2κ : 2 * 35 - 1 ≤ 369) (h2κK : 2 * 35 - 1 ≤ 123)
        {Y η : Matrix (centeredRange 369) (centeredRange 369) ℂ}, Y = measZ f m_tilde 369 + η →
        ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
              compactMaskPhaseRetrieval m_tilde 3 Y hd hK (hsκ.le.trans h2κ) h2s h2κ h2κK x) ≤
            C₁ * (((369 : ℝ) / ((45 : ℝ) * mu2 m_tilde 35 45 369 *
                sigmaMinPartialFourier 369 35 45 h2κ (hsκ.le.trans h2κ))) *
              (((45 : ℝ)⁻¹) ^ (4 - 1) + ((45 : ℝ)⁻¹) ^ (4 - 1) +
                (Real.sqrt ((123 * 369 : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)) +
              ((45 : ℝ)⁻¹) ^ (2 * 4 - 2))) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (hd : Odd 369) (hK : 123 ∣ 369) (hsκ : 45 < 2 * 35 - 1)
        (h2s : 2 * 45 - 1 ≤ 369) (h2κ : 2 * 35 - 1 ≤ 369) (h2κK : 2 * 35 - 1 ≤ 123)
        {Y η : Matrix (centeredRange 369) (centeredRange 369) ℂ}, Y = measZ f m_tilde 369 + η →
        ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
              compactMaskPhaseRetrieval m_tilde 3 Y hd hK (hsκ.le.trans h2κ) h2s h2κ h2κK x) ≤
            C₂ * ((mu2 m_tilde 35 45 369 * sigmaMinPartialFourier 369 35 45 h2κ (hsκ.le.trans h2κ)
                * (3 / 4 : ℝ) ^ (4 - 1) * (369 : ℝ) ^ 4)⁻¹ +
              (Real.sqrt (369 : ℝ) / (Real.sqrt (123 : ℝ) * mu2 m_tilde 35 45 369 *
                sigmaMinPartialFourier 369 35 45 h2κ (hsκ.le.trans h2κ))) *
                frobNorm (subsampleMatrix hK dvd_rfl η) +
              (((3 / 4 : ℝ) * (369 : ℝ))⁻¹) ^ (2 * 4 - 2))) := by
  obtain ⟨m_tilde, hm_ne, hm_cd4, hm_supp, hmu2⟩ := exists_ptyc_mask
  have hf_supp : Function.support ptycNonvacuousSignal ⊆ Set.Icc (-Real.pi) Real.pi := fun _ hx ↦ by
    have hxa := ptycNonvacuousSignal_support hx; rw [Set.mem_Ioo] at hxa
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hb_le : (3 / 4 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hab : (2 : ℝ) + (3 / 4) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hfloor : Nat.floor ((3 / 4 : ℝ) * (369 : ℝ) / Real.pi) = 88 := by
    rw [mul_comm (3 / 4 : ℝ) (369 : ℝ)]; exact floor_369_eq_88.symm
  have hK_eq : 123 = Nat.floor ((3 / 4 : ℝ) * (369 : ℝ) / Real.pi) + 35 := by rw [hfloor]
  have hκδ : 35 ≤ Nat.floor ((3 / 4 : ℝ) * (369 : ℝ) / Real.pi) := by rw [hfloor]; decide
  have hlb : (369 : ℝ) * (3 / 4) / (2 * Real.pi) ≤ (45 : ℝ) :=
    (Nat.le_ceil _).trans_eq (by exact_mod_cast ceil_369_eq_45.symm)
  obtain ⟨C₁, hC₁_pos, hb1⟩ := cor_compact_part1 (by decide : 2 ≤ 4) ptycNonvacuousSignal_contDiff
    hf_supp ptycNonvacuousSignal_support hm_cd4 hm_supp hb_le hab
  obtain ⟨C₂, hC₂_pos, hb2⟩ := cor_compact_part2 (by decide : 2 ≤ 4) ptycNonvacuousSignal_contDiff
    hf_supp ptycNonvacuousSignal_support hm_cd4 hm_supp (by norm_num) hb_le hab
  refine ⟨ptycNonvacuousSignal, m_tilde, ptycNonvacuousSignal_ne_zero, hm_ne, by decide,
    ptycNonvacuousSignal_contDiff, hf_supp, ptycNonvacuousSignal_support, hm_cd4, hm_supp,
    by norm_num, hb_le, hab, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, hK_eq, by decide, hκδ, by decide, by decide, by decide, by decide, by decide,
    by decide, ptycNonvacuousSignal_hasFourierDecay_three, hmu2, hlb,
    ⟨C₁, hC₁_pos, fun hd hK hsκ h2s h2κ h2κK {Y η} hY ↦
      hb1 hd (by decide) (by decide) (by decide) (by decide) (by decide) hK hK_eq (by decide) hκδ
        hsκ h2s h2κ h2κK (by decide)
          (by decide) ptycNonvacuousSignal_hasFourierDecay_three hmu2 hY⟩,
    ⟨C₂, hC₂_pos, fun hd hK hsκ h2s h2κ h2κK {Y η} hY ↦
      hb2 hd (by decide) (by decide) (by decide) (by decide) (by decide) hK hK_eq (by decide) hκδ
        hsκ h2s h2κ h2κK (by decide) (by decide) ptycNonvacuousSignal_hasFourierDecay_three hmu2
        hlb hlb hY⟩⟩

/-- Joint non-vacuity witness for Corollary 1 (part 1) at
`k = 5, ρ = 6, d = 27, r = 11, s = 15, κ = 3, β = 1, L = 9`. -/
theorem cor_trigpoly_part1_nonvacuous :
    ∃ (c : ℤ → ℂ) (f : ℝ → ℂ), f ≠ 0 ∧ 2 ≤ (5 : ℕ) ∧ ContDiff ℝ 5 f ∧
      Function.support f ⊆ Set.Icc (-Real.pi) Real.pi ∧ Even 6 ∧ Odd 27 ∧ Odd 11 ∧ Odd 15 ∧
      11 + 15 < 27 ∧ 2 ≤ (15 : ℕ) ∧ 6 ≤ 11 - 1 ∧ 2 ≤ (3 : ℕ) ∧ 3 ≤ (6 : ℕ) ∧ 9 = 6 + 3 ∧
      9 ∣ 27 ∧ 1 ≤ (1 : ℕ) ∧ 2 * 1 ≤ (3 : ℕ) ∧ hasFourierDecay 1 f ∧ 0 < mu1 c 6 3 27 ∧
      ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ (hL : 9 ∣ 27) {Y η : Matrix (centeredRange 27) (centeredRange 27) ℂ},
        Y = measZ f (trigPolyMask c 6) 27 + η → ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
              trigPolyPhaseRetrieval c 6 3 15 1 27 9 hL Y x) ≤
            C_fm * (((15 : ℝ) * (27 : ℝ) ^ ((3 : ℝ) / 2) / ((3 : ℝ) ^ 2 * mu1 c 6 3 27)) *
              (((15 : ℝ)⁻¹) ^ (5 - 1) +
                (Real.sqrt ((27 * 9 : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η)) +
              ((15 : ℝ)⁻¹) ^ (2 * 5 - 2)) := by
  obtain ⟨c, _, _, hmu⟩ := exists_trigPolyMask_coeffs_lower_bound (by decide : Even 6) (by decide)
  obtain ⟨hmu_pos, _⟩ := hmu (d := 27) (κ := 3) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨C_fm, hC_pos, hbound⟩ := cor_trigpoly_part1 (by decide : 2 ≤ 5)
    counterexampleSignal_contDiff counterexampleSignal_support c (by decide : Even 6)
  refine ⟨c, counterexampleSignal, counterexampleSignal_ne_zero', by decide,
    counterexampleSignal_contDiff, counterexampleSignal_support, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, counterexampleSignal_hasFourierDecay_one, hmu_pos, C_fm, hC_pos,
    fun hL {Y η} hY ↦
    hbound (r := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl hL (by decide) (by decide)
      counterexampleSignal_hasFourierDecay_one hmu_pos hY⟩

/-- Joint non-vacuity witness for Theorem 3 at
`k = 5, d = 27, s = 15, γ = 3, β = 1` with `A, N` instantiated via
`bandRestrict_dftAutocorr_eq_trigPolyApprox_add_noise`. -/
theorem thm_angular_synch_nonvacuous :
    ∃ (f : ℝ → ℂ) (A N : Matrix (centeredRange 27) (centeredRange 27) ℂ),
      f ≠ 0 ∧ 2 ≤ (5 : ℕ) ∧ ContDiff ℝ 5 f ∧
      (Function.Periodic f (2 * Real.pi) ∨ Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) ∧
      Odd 27 ∧ Odd 15 ∧ 2 ≤ (15 : ℕ) ∧ 15 ≤ (27 : ℕ) ∧ 1 ≤ (3 : ℕ) ∧ 3 ≤ (27 : ℕ) ∧
      1 ≤ (1 : ℕ) ∧ 2 * 1 ≤ (3 : ℕ) ∧ hasFourierDecay 1 f ∧
      bandRestrict 3 27 (Matrix.of fun i j : centeredRange 27 ↦
        dftVec 27 (vecX f 27 15) i.1 * star (dftVec 27 (vecX f 27 15) j.1)) = A + N ∧
      ∃ C : ℝ, 0 < C ∧ ∃ C_f : ℝ, 0 < C_f ∧
        (∀ {A' N' : Matrix (centeredRange 27) (centeredRange 27) ℂ},
          bandRestrict 3 27 (Matrix.of fun i j : centeredRange 27 ↦
            dftVec 27 (vecX f 27 15) i.1 * star (dftVec 27 (vecX f 27 15) j.1)) = A' + N' →
          ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
            intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
                trigPolyEstimate A' 15 3 1 x) ≤
              C * (15 : ℝ) * ((27 : ℝ) / (3 : ℝ)) ^ 2 * entrySupNorm N' +
                C_f * ((15 : ℝ)⁻¹) ^ (2 * 5 - 2)) ∧
        ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x - trigPolyEstimate A 15 3 1 x) ≤
            C * (15 : ℝ) * ((27 : ℝ) / (3 : ℝ)) ^ 2 * entrySupNorm N +
              C_f * ((15 : ℝ)⁻¹) ^ (2 * 5 - 2) := by
  obtain ⟨c, _, _, hmu⟩ := exists_trigPolyMask_coeffs_lower_bound (by decide : Even 6) (by decide)
  obtain ⟨hmu_pos, _⟩ := hmu (d := 27) (κ := 3) (by decide) (by decide) (by decide) (by decide)
  have hL : 9 ∣ 27 := by decide
  let Y := measZ counterexampleSignal (trigPolyMask c 6) 27
  let A := trigPolyApproxMatrix c 6 3 27 9 (subsampleMatrix dvd_rfl hL Y)
  let N := trigPolyNoiseMatrix c 6 3 27 9 (subsampleMatrix dvd_rfl hL
    (Y - measTPrime (vecX counterexampleSignal 27 15) (vecZ (trigPolyMask c 6) 27) 27))
  have hsetup := bandRestrict_dftAutocorr_eq_trigPolyApprox_add_noise (by decide : Even 6)
    (by decide : 2 ≤ 3) (by decide : 3 ≤ 6) (by decide : Odd 27) (rfl : 9 = 6 + 3) hL c hmu_pos
    (vecX counterexampleSignal 27 15) Y
  obtain ⟨C, hC_pos, hsync_all⟩ := intervalL2Sq_sub_trigPolyEstimate_le
  obtain ⟨C_f, hCf_pos, hsync⟩ := hsync_all (by decide : 2 ≤ 5) counterexampleSignal_contDiff
    (Or.inr counterexampleSignal_support)
  refine ⟨counterexampleSignal, A, N, counterexampleSignal_ne_zero', by decide,
    counterexampleSignal_contDiff, Or.inr counterexampleSignal_support, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    counterexampleSignal_hasFourierDecay_one, hsetup, C, hC_pos, C_f, hCf_pos,
    fun hsetup' ↦ hsync (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) counterexampleSignal_hasFourierDecay_one hsetup',
    hsync (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) counterexampleSignal_hasFourierDecay_one hsetup⟩

end JointNonvacuity

end Papers.arxiv_2106_02517
