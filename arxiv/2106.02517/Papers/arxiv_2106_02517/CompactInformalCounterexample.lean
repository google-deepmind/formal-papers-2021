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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexample to the Literal Statement of Theorem 1

Disproofs of the literal Introduction statement of Theorem 1 (`k = 5, ρ = 6`,
missing `2 * β ≤ L - ρ`), plus a joint non-vacuity witness for the repaired theorem
(`k = 5, ρ = 6, β = 1, L = 9, d = 27`).

## Main declarations

* `Papers.arxiv_2106_02517.counterexampleSignal`,
  `Papers.arxiv_2106_02517.counterexampleSignal_support`,
  `Papers.arxiv_2106_02517.counterexampleSignal_contDiff`,
  `Papers.arxiv_2106_02517.counterexampleSignal_hasFourierDecay_three`,
  `Papers.arxiv_2106_02517.counterexampleSignal_hasFourierDecay_one`: compactly supported
  `C^5` trigonometric-modulated bump signal with `3`-Fourier decay (`ρ / 2` for `ρ = 6`).
* `Papers.arxiv_2106_02517.thm_compact_informal_literal_false`,
  `Papers.arxiv_2106_02517.thm_compact_informal_unrestricted_beta_false`,
  `Papers.arxiv_2106_02517.literal_alg3_stalls_on_counterexample`: disproofs of the
  literal statement of Theorem 1 lacking `2 * β ≤ L - ρ` and proof that literal Algorithm 3
  loops infinitely on `counterexampleSignal` when `ρ = 6, L = 9, β = 3`.
* `Papers.arxiv_2106_02517.thm_compact_informal_nonvacuous`: joint non-vacuity witness for the
  repaired theorem `thm_compact_informal` at `k = 5, ρ = 6, β = 1, L = 9, d = 27`.

## Source correspondence

* `arXiv_main.tex:224-234`: Theorem 1; `arXiv_main.tex:1130-1133`: Algorithm 3.

## Formalization notes

* `arXiv_main.tex:224-234`: literal Theorem 1
  omits the Corollary 1 hypothesis `2 * β ≤ L - ρ`; for odd `d` and divisor `L ∣ d` in
  `[ρ + 2, 2ρ]`, `L` is odd and `L - ρ < ρ = 2 * (ρ / 2)`. See `## Formalization Notes` in
  `README.md`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_02517

/-! ### 1. Counterexample Signal, Support, and `C^5` Smoothness -/

section CounterexampleSignal

/-- Compactly supported `C^5` counterexample signal on `[-π, π]` whose Fourier coefficients
exhibit `3`-Fourier decay (`ρ / 2` for `ρ = 6`) while forcing a persistent phase-alignment error
when `L = 9` (`κ = L - ρ = 3 < 2 * 3`). -/
noncomputable def counterexampleSignal (x : ℝ) : ℂ :=
  if x ∈ Set.Icc (-Real.pi) Real.pi then
    ((Real.cos (x / 2) ^ 6 : ℝ) : ℂ) *
      (100 * (1 + Complex.I) + Complex.exp (3 * Complex.I * x) +
        Complex.I * Complex.exp (-3 * Complex.I * x))
  else 0

/-- Definitional formula for `counterexampleSignal`. -/
theorem counterexampleSignal_def : counterexampleSignal = fun x : ℝ ↦
    if x ∈ Set.Icc (-Real.pi) Real.pi then ((Real.cos (x / 2) ^ 6 : ℝ) : ℂ) *
      (100 * (1 + Complex.I) + Complex.exp (3 * Complex.I * x) +
        Complex.I * Complex.exp (-3 * Complex.I * x)) else 0 := by
  ext x; simp only [counterexampleSignal]

/-- Pointwise evaluation formula for `counterexampleSignal`. -/
@[simp] theorem counterexampleSignal_apply (x : ℝ) : counterexampleSignal x =
    if x ∈ Set.Icc (-Real.pi) Real.pi then ((Real.cos (x / 2) ^ 6 : ℝ) : ℂ) *
      (100 * (1 + Complex.I) + Complex.exp (3 * Complex.I * x) +
        Complex.I * Complex.exp (-3 * Complex.I * x)) else 0 := by
  simp only [counterexampleSignal]

/-- Support containment `supp(counterexampleSignal) ⊆ [-π, π]`. -/
theorem counterexampleSignal_support :
    Function.support counterexampleSignal ⊆ Set.Icc (-Real.pi) Real.pi := by
  intro x hx; by_contra hx'; simp [counterexampleSignal_apply, hx'] at hx

private lemma counterexampleSignal_ne_zero : counterexampleSignal ≠ 0 := fun h0 ↦ by
  have hval := congrArg Complex.re (congrFun h0 0)
  have h0m : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  simp only [counterexampleSignal_apply, h0m, ↓reduceIte, zero_div, Real.cos_zero, one_pow,
    Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Pi.zero_apply] at hval
  norm_num at hval

private lemma continuous_ite_Icc {g : ℝ → ℂ} (hg : Continuous g) (hneg : g (-Real.pi) = 0)
    (hpos : g Real.pi = 0) :
    Continuous (fun x : ℝ ↦ if x ∈ Set.Icc (-Real.pi) Real.pi then g x else 0) := by
  have hend : ∀ a ∈ Set.Icc (-Real.pi) Real.pi, g a = 0 → ContinuousAt
      (fun t ↦ if t ∈ Set.Icc (-Real.pi) Real.pi then g t else 0) a := fun a ha hga ↦ by
    rw [ContinuousAt, show (if a ∈ Set.Icc (-Real.pi) Real.pi then g a else 0) = 0 by
      simp [ha, hga]]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun y ↦ ‖g y‖)
      (fun _ ↦ norm_nonneg _) (fun y ↦ by rw [sub_zero]; split_ifs <;> simp)
      (by simpa [hga] using (hg.continuousAt (x := a)).tendsto.norm))
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ Set.Icc (-Real.pi) Real.pi
  · rcases eq_or_lt_of_le hx.1 with rfl | h1
    · exact hend (-Real.pi) hx hneg
    · rcases eq_or_lt_of_le hx.2 with rfl | h2
      · exact hend Real.pi hx hpos
      · refine (hg.continuousAt (x := x)).congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with y hy
        simp [Set.mem_Icc, hy.1.le, hy.2.le]
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    simp [show y ∉ Set.Icc (-Real.pi) Real.pi from hy]

private lemma hasDerivAt_ite_Icc {g g' : ℝ → ℂ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hneg : g (-Real.pi) = 0) (hpos : g Real.pi = 0)
    (hneg' : g' (-Real.pi) = 0) (hpos' : g' Real.pi = 0) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ∈ Set.Icc (-Real.pi) Real.pi then g t else 0)
      (if x ∈ Set.Icc (-Real.pi) Real.pi then g' x else 0) x := by
  have hend : ∀ a ∈ Set.Icc (-Real.pi) Real.pi, g a = 0 → g' a = 0 →
      HasDerivAt (fun t ↦ if t ∈ Set.Icc (-Real.pi) Real.pi then g t else 0) 0 a :=
    fun a ha hga hg'a ↦ by
      have ho := hasDerivAt_iff_isLittleO.mp (hg a)
      rw [hg'a, Asymptotics.isLittleO_iff] at ho
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [ho hc] with t ht
      simp only [ha, ↓reduceIte, hga, sub_zero, smul_zero] at ht ⊢
      exact (by split_ifs <;> simp : ‖if t ∈ Set.Icc (-Real.pi) Real.pi then g t else 0‖ ≤
        ‖g t‖).trans ht
  by_cases hx : x ∈ Set.Icc (-Real.pi) Real.pi
  · simp only [hx, ↓reduceIte]
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · rw [hneg']; exact hend (-Real.pi) hx hneg hneg'
    · rcases eq_or_lt_of_le hx.2 with rfl | h2
      · rw [hpos']; exact hend Real.pi hx hpos hpos'
      · refine (hg x).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with t ht
        simp [Set.mem_Icc, ht.1.le, ht.2.le]
  · simp only [hx, ↓reduceIte]
    refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht
    simp [show t ∉ Set.Icc (-Real.pi) Real.pi from ht]

private lemma hasDerivAt_cos_pow_mul {m : ℕ} (hm : 1 ≤ m) {P : ℝ → ℂ}
    (hP : Differentiable ℝ P) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.cos (t / 2) ^ m : ℝ) : ℂ) * P t)
      (((Real.cos (x / 2) ^ (m - 1) : ℝ) : ℂ) * (-((m : ℂ) / 2) * (Real.sin (x / 2) : ℂ) * P x +
        (Real.cos (x / 2) : ℂ) * deriv P x)) x := by
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (x / 2) * (1 / 2)) x := by
    simpa using ((hasDerivAt_id x).div_const (2 : ℝ)).cos
  refine (((hcos.pow m).ofReal_comp).mul (hP x).hasDerivAt).congr_deriv ?_
  have hsplit : Real.cos (x / 2) ^ m = Real.cos (x / 2) ^ (m - 1) * Real.cos (x / 2) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  simp only [Pi.pow_apply]; rw [hsplit]; push_cast; ring

private lemma contDiff_ite_cos_pow_mul :
    ∀ (k m : ℕ), k < m → ∀ (P : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) P →
      ContDiff ℝ (k : ℕ) (fun x : ℝ ↦ if x ∈ Set.Icc (-Real.pi) Real.pi then
        ((Real.cos (x / 2) ^ m : ℝ) : ℂ) * P x else 0)
  | 0, m, hm, P, hP => by
    rw [Nat.cast_zero, contDiff_zero]
    have hneg : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    exact continuous_ite_Icc ((Complex.continuous_ofReal.comp ((Real.continuous_cos.comp
      (continuous_id.div_const 2)).pow m)).mul hP.continuous)
      (by simp [hneg, zero_pow (by omega : m ≠ 0)])
      (by simp [Real.cos_pi_div_two, zero_pow (by omega : m ≠ 0)])
  | k + 1, m, hm, P, hP => by
    let P' : ℝ → ℂ := fun x ↦
      -((m : ℂ) / 2) * (Real.sin (x / 2) : ℂ) * P x + (Real.cos (x / 2) : ℂ) * deriv P x
    have hneg : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    have hderiv : ∀ x, HasDerivAt (fun t ↦ if t ∈ Set.Icc (-Real.pi) Real.pi then
          ((Real.cos (t / 2) ^ m : ℝ) : ℂ) * P t else 0) (if x ∈ Set.Icc (-Real.pi) Real.pi then
          ((Real.cos (x / 2) ^ (m - 1) : ℝ) : ℂ) * P' x else 0) x :=
      hasDerivAt_ite_Icc (hasDerivAt_cos_pow_mul (by omega) (contDiff_infty_iff_deriv.mp hP).1)
        (by simp [hneg, zero_pow (by omega : m ≠ 0)])
        (by simp [Real.cos_pi_div_two, zero_pow (by omega : m ≠ 0)])
        (by simp [hneg, zero_pow (by omega : m - 1 ≠ 0)])
        (by simp [Real.cos_pi_div_two, zero_pow (by omega : m - 1 ≠ 0)])
    have hP'_cd : ContDiff ℝ (⊤ : ℕ∞) P' := ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_id.div_const 2)))).mul hP).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.div_const 2))).mul
        (contDiff_infty_iff_deriv.mp hP).2)
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, fun hk_top ↦ by simp at hk_top, ?_⟩
    rw [show deriv (fun t ↦ if t ∈ Set.Icc (-Real.pi) Real.pi then
        ((Real.cos (t / 2) ^ m : ℝ) : ℂ) * P t else 0) = fun x ↦
      if x ∈ Set.Icc (-Real.pi) Real.pi then ((Real.cos (x / 2) ^ (m - 1) : ℝ) : ℂ) * P' x else 0
      from funext fun x ↦ (hderiv x).deriv]
    exact contDiff_ite_cos_pow_mul k (m - 1) (by omega) P' hP'_cd

/-- Smoothness `ContDiff ℝ 5 counterexampleSignal`. -/
theorem counterexampleSignal_contDiff : ContDiff ℝ 5 counterexampleSignal := by
  let P : ℝ → ℂ := fun x ↦ 100 * (1 + Complex.I) + Complex.exp (3 * Complex.I * x) +
    Complex.I * Complex.exp (-3 * Complex.I * x)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).add
      (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
  simpa [counterexampleSignal_def, P] using contDiff_ite_cos_pow_mul 5 6 (by decide) P hP

end CounterexampleSignal

/-! ### 2. Exact Fourier Coefficients and Fourier Decay -/

section FourierDecay

private def signalCoeff64 : ℤ → ℂ
  | 0 => 2001 * (1 + Complex.I) | 1 => 1500 * (1 + Complex.I) + 6
  | -1 => 1500 * (1 + Complex.I) + 6 * Complex.I | 2 => 600 * (1 + Complex.I) + 15
  | -2 => 600 * (1 + Complex.I) + 15 * Complex.I | 3 => 100 * (1 + Complex.I) + 20
  | -3 => 100 * (1 + Complex.I) + 20 * Complex.I | 4 => 15 | -4 => 15 * Complex.I
  | 5 => 6 | -5 => 6 * Complex.I | 6 => 1 | -6 => Complex.I | _ => 0

private lemma fourierCoeffPi_trigSum (A : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    fourierCoeffPi (fun x : ℝ ↦ ∑ m ∈ A, a m * Complex.exp (Complex.I * m * x)) n =
      if n ∈ A then a n else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [fourierCoeffPi_def]
  | insert m s hm ih =>
    simp_rw [Finset.sum_insert hm]
    rw [fourierCoeffPi_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), fourierCoeffPi_const_mul,
      fourierCoeffPi_exp, ih]
    by_cases hmn : m = n
    · subst hmn; simp [hm]
    · simp [Finset.mem_insert, hmn, Ne.symm hmn]

private lemma counterexampleSignal_eq_trigSum {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    counterexampleSignal x = ∑ m ∈ Finset.Icc (-6 : ℤ) 6,
      ((64 : ℂ)⁻¹ * signalCoeff64 m) * Complex.exp (Complex.I * m * x) := by
  rw [counterexampleSignal_apply]; simp only [hx, ↓reduceIte]
  let u : ℂ := Complex.exp (Complex.I * (x : ℂ) / 2)
  have hcos : ((Real.cos (x / 2) : ℝ) : ℂ) = (u + u⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg]
    congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
  have hp : ∀ m : ℤ, Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) = u ^ (2 * m) := fun m ↦ by
    dsimp [u]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have hp3 : Complex.exp (3 * Complex.I * x) = u ^ (6 : ℤ) ∧
      Complex.exp (-3 * Complex.I * x) = u ^ (-6 : ℤ) :=
    ⟨by simpa [mul_comm, mul_assoc] using hp 3, by simpa [mul_comm, mul_assoc] using hp (-3)⟩
  simp_rw [hp]
  rw [show Finset.Icc (-6 : ℤ) 6 = {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, Complex.ofReal_pow, hcos, hp3.1, hp3.2]
  simp only [signalCoeff64, zpow_neg, zpow_ofNat]; norm_num
  field_simp [show u ≠ 0 from Complex.exp_ne_zero _]; ring

private lemma fourierCoeffPi_counterexampleSignal (n : ℤ) :
    fourierCoeffPi counterexampleSignal n =
      if n ∈ Finset.Icc (-6 : ℤ) 6 then (64 : ℂ)⁻¹ * signalCoeff64 n else 0 := by
  rw [← fourierCoeffPi_trigSum (Finset.Icc (-6 : ℤ) 6) (fun m ↦ (64 : ℂ)⁻¹ * signalCoeff64 m)
    n, fourierCoeffPi_def, fourierCoeffPi_def]
  congr 1; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx; rw [counterexampleSignal_eq_trigSum hx]

private def decayWeight : ℕ → ℕ
  | 0 => 8008002 | 1 => 4518036 | 2 => 738225 | 3 => 24400
  | 4 => 225 | 5 => 36 | 6 => 1 | _ + 7 => 0

private lemma decayWeight_antitone : Antitone decayWeight :=
  antitone_nat_of_succ_le fun k ↦ by
    rcases k with _ | _ | _ | _ | _ | _ | _ | n <;> simp [decayWeight]

private lemma norm_sq_fourierCoeffPi_counterexampleSignal (m : ℤ) :
    ‖fourierCoeffPi counterexampleSignal m‖ ^ 2 = (decayWeight m.natAbs : ℝ) / 4096 := by
  rw [fourierCoeffPi_counterexampleSignal]
  by_cases hm : m ∈ Finset.Icc (-6 : ℤ) 6
  · simp only [hm, ↓reduceIte, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    rw [Finset.mem_Icc] at hm
    have hcalc : ‖signalCoeff64 m‖ ^ 2 = (decayWeight m.natAbs : ℝ) := by
      rcases (show m = -6 ∨ m = -5 ∨ m = -4 ∨ m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨
          m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [signalCoeff64, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
            Complex.re_ofNat, Complex.im_ofNat]; norm_num [decayWeight]
    rw [hcalc]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rw [show m.natAbs = (m.natAbs - 7) + 7 by omega]; simp [decayWeight]

private lemma norm_fourierCoeffPi_antitone {a b : ℤ} (hab : |a| ≤ |b|) :
    ‖fourierCoeffPi counterexampleSignal b‖ ≤ ‖fourierCoeffPi counterexampleSignal a‖ := by
  have hsq : ‖fourierCoeffPi counterexampleSignal b‖ ^ 2 ≤
      ‖fourierCoeffPi counterexampleSignal a‖ ^ 2 := by
    rw [norm_sq_fourierCoeffPi_counterexampleSignal, norm_sq_fourierCoeffPi_counterexampleSignal]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (decayWeight_antitone (by rw [← Int.ofNat_le]; simp [hab]))) (by norm_num)
  nlinarith [norm_nonneg (fourierCoeffPi counterexampleSignal a),
    norm_nonneg (fourierCoeffPi counterexampleSignal b)]

private lemma abs_shrink_eq (x : ℤ) :
    |if x = 0 then 0 else if 0 < x then x - 1 else x + 1| =
      if x = 0 then 0 else |x| - 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx.ne, hx.not_gt, abs_of_neg hx, abs_of_nonpos (by omega : x + 1 ≤ 0)]; ring
  · simp
  · simp [hx.ne', hx, abs_of_pos hx, abs_of_nonneg (by omega : 0 ≤ x - 1)]

private lemma fourierDecaySup_three_eq {f : ℝ → ℂ}
    (hanti : ∀ {a b : ℤ}, |a| ≤ |b| → ‖fourierCoeffPi f b‖ ≤ ‖fourierCoeffPi f a‖) (n : ℤ) :
    fourierDecaySup 3 f n =
      ‖fourierCoeffPi f (if n = 0 then 0 else if 0 < n then n - 1 else n + 1)‖ := by
  let c : ℤ := if n = 0 then 0 else if 0 < n then n - 1 else n + 1
  have hc_win : c ∈ fourierWindow 3 n := by
    rw [mem_fourierWindow_iff]; dsimp [c]; split_ifs with hn
    · simp [hn]
    · rw [sub_sub_cancel_left, abs_neg, abs_one]; decide
    · rw [add_sub_cancel_left, abs_one]; decide
  refine le_antisymm ?_ (norm_fourierCoeffPi_le_fourierDecaySup hc_win)
  rw [fourierDecaySup_def]
  have hle : ((fourierWindow 3 n).sup fun m ↦ ‖fourierCoeffPi f m‖₊) ≤ ‖fourierCoeffPi f c‖₊ := by
    refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_fourierWindow_iff] at hm
    have htri := abs_sub_abs_le_abs_sub n m
    have hm1 : |n - m| ≤ 1 := by have := abs_nonneg (m - n); rw [abs_sub_comm]; omega
    have hc_le_m : |c| ≤ |m| := by
      dsimp [c]; rw [abs_shrink_eq]; split_ifs <;> [exact abs_nonneg m; linarith]
    exact_mod_cast hanti hc_le_m
  exact_mod_cast hle

/-- `counterexampleSignal` satisfies `hasFourierDecay 3` (`β = ρ / 2` for `ρ = 6`). -/
theorem counterexampleSignal_hasFourierDecay_three :
    hasFourierDecay 3 counterexampleSignal := by
  rw [hasFourierDecay_iff]; refine ⟨by decide, fun n n' hnn' ↦ ?_⟩
  rw [fourierDecaySup_three_eq norm_fourierCoeffPi_antitone n,
    fourierDecaySup_three_eq norm_fourierCoeffPi_antitone n']
  refine norm_fourierCoeffPi_antitone ?_
  rw [abs_shrink_eq, abs_shrink_eq]
  by_cases hn : n = 0 <;> by_cases hn' : n' = 0 <;> simp only [hn, hn', ↓reduceIte]
  · exact le_rfl
  · exact le_trans (by norm_num) (sub_nonneg.mpr (Int.one_le_abs hn'))
  · have h1 := Int.one_le_abs hn; rw [hn', abs_zero] at hnn'; omega
  · omega

/-- `counterexampleSignal` satisfies `hasFourierDecay 1`. -/
theorem counterexampleSignal_hasFourierDecay_one :
    hasFourierDecay 1 counterexampleSignal := by
  have h1 : ∀ x : ℤ, fourierDecaySup 1 counterexampleSignal x =
      ‖fourierCoeffPi counterexampleSignal x‖ := fun x ↦ by
    rw [fourierDecaySup_def, show fourierWindow 1 x = {x} by
      ext m; simp only [mem_fourierWindow_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ sub_eq_zero.mp (abs_eq_zero.mp (by have := abs_nonneg (m - x); omega)),
        fun h ↦ by subst h; simp⟩, Finset.sup_singleton]; rfl
  rw [hasFourierDecay_iff]; refine ⟨by decide, fun n n' hnn' ↦ ?_⟩
  rw [h1, h1]; exact norm_fourierCoeffPi_antitone hnn'

end FourierDecay

/-! ### 3. Persistent Phase-Error Lower Bound at `ρ = 6, L = 9, κ = 3` -/

section LowerBound

private lemma trigPolyApproxMatrix_eq_zero_of_band (c : ℤ → ℂ) (d : ℕ)
    (M : Matrix (centeredRange d) (centeredRange 9) ℂ)
    {i j : centeredRange d} (hij : 3 ≤ |i.1 - j.1|) :
    trigPolyApproxMatrix c 6 3 d 9 M i j = 0 := by
  have h1 : ¬ (|i.1 - j.1| ≤ ((3 : ℕ) : ℤ) - 1 ∧ i.1 - j.1 ∈ centeredRange 9) := by omega
  have h2 : ¬ (|j.1 - i.1| ≤ ((3 : ℕ) : ℤ) - 1 ∧ j.1 - i.1 ∈ centeredRange 9) := by
    rw [abs_sub_comm]; omega
  simp only [trigPolyApproxMatrix_apply, hermitianize_apply, trigPolyWignerMatrix_apply, h1, h2,
    ↓reduceDIte, star_zero, add_zero, mul_zero]

private lemma alphaEst_greedy_eq_zero_of_dist (c : ℤ → ℂ) (d s : ℕ)
    (M : Matrix (centeredRange d) (centeredRange 9) ℂ) {n n₀ : ℤ}
    (hhead : (greedyEntrySelection (estAmp (trigPolyApproxMatrix c 6 3 d 9 M)) s 3 3 n).head? =
      some n₀) (hdist : 3 ≤ |n - n₀|) :
    alphaEst (trigPolyApproxMatrix c 6 3 d 9 M)
      (greedyEntrySelection (estAmp (trigPolyApproxMatrix c 6 3 d 9 M)) s 3 3 n) = 0 := by
  rw [greedyEntrySelection_eq_pair_of_not_le (estAmp _) s 3 3 (by decide) n n₀ hhead,
    alphaEst_cons_cons, alphaEst_singleton, add_zero]
  split_ifs <;> [rw [trigPolyApproxMatrix_eq_zero_of_band c d M hdist, Complex.arg_zero]; rfl]

private lemma fourierCoeffPi_trigPolyEstimate {d : ℕ}
    (A : Matrix (centeredRange d) (centeredRange d) ℂ) (s γ β : ℕ) (n : ℤ) :
    fourierCoeffPi (trigPolyEstimate A s γ β) n = if n ∈ centeredRange s then (estAmp A n : ℂ) *
      Complex.exp (Complex.I * alphaEst A (greedyEntrySelection (estAmp A) s γ β n)) else 0 := by
  rw [show trigPolyEstimate A s γ β = fun x : ℝ ↦ ∑ m ∈ centeredRange s,
      ((estAmp A m : ℂ) * Complex.exp (Complex.I * alphaEst A (greedyEntrySelection (estAmp A) s γ β
        m))) * Complex.exp (Complex.I * m * x) from by ext x; rw [trigPolyEstimate_apply]]
  exact fourierCoeffPi_trigSum (centeredRange s) _ n

private lemma fourier_coeff_im_sq_le (c : ℤ → ℂ) (d s : ℕ)
    (M : Matrix (centeredRange d) (centeredRange 9) ℂ) (θ : ℝ) {n n₀ : ℤ}
    (hhead : (greedyEntrySelection (estAmp (trigPolyApproxMatrix c 6 3 d 9 M)) s 3 3 n).head? =
      some n₀) (hn : 3 ≤ |n - n₀|) :
    (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n).im ^ 2 ≤
      ‖Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n -
        fourierCoeffPi (trigPolyEstimate (trigPolyApproxMatrix c 6 3 d 9 M) s 3 3) n‖ ^ 2 := by
  have him0 : (fourierCoeffPi (trigPolyEstimate (trigPolyApproxMatrix c 6 3 d 9 M) s 3 3) n).im =
      0 := by
    rw [fourierCoeffPi_trigPolyEstimate]; split_ifs
    · rw [alphaEst_greedy_eq_zero_of_dist c d s M hhead hn]; simp [Complex.ofReal_im]
    · simp
  rw [← show (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n -
      fourierCoeffPi (trigPolyEstimate (trigPolyApproxMatrix c 6 3 d 9 M) s 3 3) n).im =
      (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n).im by
        rw [Complex.sub_im, him0, sub_zero], ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith [sq_nonneg (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n -
    fourierCoeffPi (trigPolyEstimate (trigPolyApproxMatrix c 6 3 d 9 M) s 3 3) n).re]

private lemma fourier_three_point_lower_bound (c : ℤ → ℂ) (d s : ℕ)
    (M : Matrix (centeredRange d) (centeredRange 9) ℂ) (θ : ℝ) :
    (1 : ℝ) / 12288 ≤ ∑ n ∈ ({-6, 0, 6} : Finset ℤ),
      ‖Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n -
        fourierCoeffPi (trigPolyEstimate (trigPolyApproxMatrix c 6 3 d 9 M) s 3 3) n‖ ^ 2 := by
  obtain ⟨n₀, _, _, hhead0⟩ :=
    greedyEntrySelection_head? (estAmp (trigPolyApproxMatrix c 6 3 d 9 M)) s 3 3 0
  let t : ℤ → ℝ := fun n ↦ ‖Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n -
    fourierCoeffPi (trigPolyEstimate (trigPolyApproxMatrix c 6 3 d 9 M) s 3 3) n‖ ^ 2
  have ht_nn : ∀ n : ℤ, 0 ≤ t n := fun _ ↦ sq_nonneg _
  have hterm : ∀ n : ℤ, 3 ≤ |n - n₀| →
      (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n).im ^ 2 ≤ t n :=
    fun n hn ↦ fourier_coeff_im_sq_le c d s M θ
      ((greedyEntrySelection_head?_indep _ s 3 3 n 0).trans hhead0) hn
  let x : ℝ := Real.cos θ; let y : ℝ := Real.sin θ
  have hxy : x ^ 2 + y ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = (x : ℂ) + (y : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him (m : ℤ) (hm : m ∈ Finset.Icc (-6 : ℤ) 6) :
      (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal m).im =
        (((x : ℂ) + (y : ℂ) * Complex.I) * ((64 : ℂ)⁻¹ * signalCoeff64 m)).im := by
    rw [fourierCoeffPi_counterexampleSignal, ite_eq_left_iff.mpr fun h ↦ (h hm).elim, hexp]
  have him_neg6 : (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal (-6)).im =
      x / 64 := by rw [him (-6) (by decide)]; simp [signalCoeff64]; ring
  have him_pos6 : (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal 6).im =
      y / 64 := by rw [him 6 (by decide)]; simp [signalCoeff64]; ring
  have him_zero0 : (Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal 0).im =
      2001 * (x + y) / 64 := by rw [him 0 (by decide)]; simp [signalCoeff64]; ring
  change (1 : ℝ) / 12288 ≤ ∑ n ∈ ({-6, 0, 6} : Finset ℤ), t n
  simp only [Finset.sum_insert (by decide : (-6 : ℤ) ∉ ({0, 6} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({6} : Finset ℤ)), Finset.sum_singleton]
  have hpair : ∀ u v : ℝ, (u ^ 2 + v ^ 2) / 3 ≤ u ^ 2 + (u + v) ^ 2 :=
    fun u v ↦ by nlinarith [sq_nonneg (5 * u + 3 * v), sq_nonneg v]
  rcases le_or_gt n₀ (-3) with hn₀_lo | hn₀_gt
  · have h0 := hterm 0 (le_abs.mpr (.inl (by omega))); rw [him_zero0] at h0
    have h6 := hterm 6 (le_abs.mpr (.inl (by omega))); rw [him_pos6] at h6
    have := hpair y x; nlinarith [ht_nn (-6), sq_nonneg (x + y)]
  · rcases le_or_gt n₀ 2 with hn₀_mid | hn₀_hi
    · have hm6 := hterm (-6) (le_abs.mpr (.inr (by omega))); rw [him_neg6] at hm6
      have h6 := hterm 6 (le_abs.mpr (.inl (by omega))); rw [him_pos6] at h6
      nlinarith [ht_nn 0]
    · have hm6 := hterm (-6) (le_abs.mpr (.inr (by omega))); rw [him_neg6] at hm6
      have h0 := hterm 0 (le_abs.mpr (.inr (by omega))); rw [him_zero0] at h0
      have := hpair x y; nlinarith [ht_nn 6, sq_nonneg (x + y)]

private lemma intervalL2Sq_counterexample_lower_bound (c : ℤ → ℂ) {d : ℕ} (s : ℕ)
    (hL : 9 ∣ d) (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (θ : ℝ) :
    2 * Real.pi / 12288 ≤
      intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * counterexampleSignal x -
        trigPolyPhaseRetrieval c 6 (9 - 6) s (6 / 2) d 9 hL Y x) := by
  let A := trigPolyApproxMatrix c 6 3 d 9 (subsampleMatrix dvd_rfl hL Y)
  let g : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * θ) * counterexampleSignal x -
    trigPolyEstimate A s 3 3 x
  have hg_cont : Continuous g :=
    (continuous_const.mul counterexampleSignal_contDiff.continuous).sub
      (trigPolyEstimate_continuous A s 3 3)
  have hcoeff : ∀ n : ℤ, fourierCoeffPi g n =
      Complex.exp (Complex.I * θ) * fourierCoeffPi counterexampleSignal n -
        fourierCoeffPi (trigPolyEstimate A s 3 3) n := fun n ↦ by
    have hf : IntervalIntegrable (fun x ↦ Complex.exp (Complex.I * θ) * counterexampleSignal x)
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (continuous_const.mul counterexampleSignal_contDiff.continuous).intervalIntegrable _ _
    have he : IntervalIntegrable (trigPolyEstimate A s 3 3) MeasureTheory.volume (-Real.pi)
        Real.pi := (trigPolyEstimate_continuous A s 3 3).intervalIntegrable _ _
    change fourierCoeffPi (fun x ↦ (Complex.exp (Complex.I * θ) * counterexampleSignal x) -
      trigPolyEstimate A s 3 3 x) n = _
    rw [fourierCoeffPi_sub hf he, fourierCoeffPi_const_mul]
  have hsum_le : (1 : ℝ) / 12288 ≤ (2 * Real.pi)⁻¹ * intervalL2Sq g := by
    have hlow : (1 : ℝ) / 12288 ≤ ∑ n ∈ ({-6, 0, 6} : Finset ℤ), ‖fourierCoeffPi g n‖ ^ 2 := by
      refine (fourier_three_point_lower_bound c d s (subsampleMatrix dvd_rfl hL Y) θ).trans_eq
        (Finset.sum_congr rfl fun n _ ↦ ?_); rw [hcoeff n]
    rw [← tsum_norm_sq_fourierCoeffPi_eq hg_cont]
    exact hlow.trans ((summable_norm_sq_fourierCoeffPi hg_cont).sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc 2 * Real.pi / 12288 = (2 * Real.pi) * ((1 : ℝ) / 12288) := by ring
    _ ≤ (2 * Real.pi) * ((2 * Real.pi)⁻¹ * intervalL2Sq g) := by gcongr
    _ = _ := by
      rw [show (fun x ↦ Complex.exp (Complex.I * θ) * counterexampleSignal x -
          trigPolyPhaseRetrieval c 6 (9 - 6) s (6 / 2) d 9 hL Y x) = g by
        ext x; simp only [trigPolyPhaseRetrieval_apply, g, A]]; field_simp

end LowerBound

/-! ### 4. Main Disproofs and Joint Non-Vacuity Witness -/

section MainTheorems

/-- Disproof of the literal Introduction statement of Theorem 1
at `k = 5, ρ = 6, β = 6 / 2 = 3` when the Corollary 1 hypothesis `2 * β ≤ L - ρ` is omitted
(refuted uniformly across every truncation `s : ℕ`, hence also for the deterministic choice of
`s` used in `thm_compact_informal`). -/
theorem thm_compact_informal_literal_false :
    ¬ ∃ c : ℤ → ℂ, ∀ {f : ℝ → ℂ}, ContDiff ℝ 5 f →
      Function.support f ⊆ Set.Icc (-Real.pi) Real.pi →
      hasFourierDecay (6 / 2) f →
      ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d L : ℕ},
        Odd d → 2 * 6 + 6 ≤ d → ∀ (hL : L ∣ d),
        2 + 6 ≤ L → L ≤ 2 * 6 →
        ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
        Y = measZ f (trigPolyMask c 6) d + η →
        ∃ (s : ℕ) (θ : ℝ), θ ∈ Set.Icc 0 (2 * Real.pi) ∧
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
              trigPolyPhaseRetrieval c 6 (L - 6) s (6 / 2) d L hL Y x) ≤
            C_fm * (((d : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) +
              ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) * frobNorm (subsampleMatrix dvd_rfl hL η)) := by
  rintro ⟨c, hc⟩
  obtain ⟨C_fm, hC_pos, hbound⟩ := hc counterexampleSignal_contDiff counterexampleSignal_support
    counterexampleSignal_hasFourierDecay_three
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((C_fm * 6144 / Real.pi) ^ 2)
  have hM_pos : 0 < M := Nat.cast_pos.mp ((sq_nonneg _).trans_lt hM_gt)
  let d : ℕ := 9 * (2 * M + 1)
  have hd_odd : Odd d := ⟨9 * M + 4, by dsimp [d]; ring⟩
  have hL : 9 ∣ d := ⟨2 * M + 1, rfl⟩
  let Y : Matrix (centeredRange d) (centeredRange d) ℂ :=
    measZ counterexampleSignal (trigPolyMask c 6) d
  obtain ⟨s, θ, _, hup⟩ := hbound hd_odd (by dsimp [d]; omega) hL (by decide) (by decide)
    (Y := Y) (η := 0) (add_zero _).symm
  rw [show subsampleMatrix dvd_rfl hL (0 : Matrix (centeredRange d) (centeredRange d) ℂ) = 0 by
    ext; simp, frobNorm_zero, mul_zero, add_zero] at hup
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_odd.pos
  have hsqrt_gt : C_fm * 6144 / Real.pi < Real.sqrt (d : ℝ) :=
    Real.lt_sqrt_of_sq_lt (hM_gt.trans_le (by exact_mod_cast (by dsimp [d]; omega : M ≤ d)))
  have hC_lt : C_fm * ((d : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) < 2 * Real.pi / 12288 := by
    rw [show (5 : ℝ) - 9 / 2 = (1 / 2 : ℝ) by norm_num, Real.inv_rpow hd_pos.le,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      div_lt_div_iff₀ (Real.sqrt_pos.mpr hd_pos) (by norm_num)]
    linarith [(div_lt_iff₀ Real.pi_pos).mp hsqrt_gt]
  linarith [intervalL2Sq_counterexample_lower_bound c s hL Y θ]

/-- Disproof of the unrestricted-`β` version of Theorem 1 lacking the
condition `2 * β ≤ L - ρ` (stronger than negating the fixed-`C_fm`, fixed-`s` statement, since
every `β ≥ 1`, `C_fm`, and `s : ℕ` is covered). -/
theorem thm_compact_informal_unrestricted_beta_false :
    ¬ ∃ c : ℤ → ℂ, ∀ {f : ℝ → ℂ}, ContDiff ℝ 5 f →
      Function.support f ⊆ Set.Icc (-Real.pi) Real.pi →
      ∀ {β : ℕ}, 1 ≤ β → hasFourierDecay β f →
      ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d L : ℕ},
        Odd d → 2 * 6 + 6 ≤ d → ∀ (hL : L ∣ d),
        2 + 6 ≤ L → L ≤ 2 * 6 →
        ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
        Y = measZ f (trigPolyMask c 6) d + η →
        ∃ (s : ℕ) (θ : ℝ), θ ∈ Set.Icc 0 (2 * Real.pi) ∧
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
              trigPolyPhaseRetrieval c 6 (L - 6) s β d L hL Y x) ≤
            C_fm * (((d : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) +
              ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) * frobNorm (subsampleMatrix dvd_rfl hL η)) := by
  rintro ⟨c, hc⟩
  exact thm_compact_informal_literal_false
    ⟨c, fun hf hf_supp hf_decay ↦ hc hf hf_supp (by decide : 1 ≤ 6 / 2) hf_decay⟩

/-- Literal Algorithm 3 stalls on `counterexampleSignal` in the noiseless regime (`η = 0`,
`ρ = 6`, `L = 9`, `κ = γ = 3`, `β = 3`): for the mask `c` of Theorem 1 and every sufficiently
large odd `d` divisible by `9` (with `s` as in `thm_compact_informal`), `entrySupNorm N ≤ 1`
and `0 ∈ centeredRange s` is the strict unique maximizer of `estAmp A` on `centeredRange s`,
on `[0 + 3 - 3, 0 + 3) = {0, 1, 2}`, and on `(0 - 3, 0 - 3 + 3] = {-2, -1, 0}`. Consequently,
literal Algorithm 3 chooses `n₀ = 0`, enters the `While |n - n_b| ≥ 3` loop for `n = 6` or
`n = -6`, and updates `n_{b+1} = 0 = n_b` on every iteration without terminating. -/
theorem literal_alg3_stalls_on_counterexample :
    ∃ (c : ℤ → ℂ) (d₀ : ℕ), ∀ {d : ℕ}, Odd d → ∀ (hL : 9 ∣ d), d₀ ≤ d →
      let s : ℕ := if Odd ((d + 1) / 2) then (d + 1) / 2 else (d + 3) / 2
      let Y := measZ counterexampleSignal (trigPolyMask c 6) d
      let A := trigPolyApproxMatrix c 6 3 d 9 (subsampleMatrix dvd_rfl hL Y)
      let N := trigPolyNoiseMatrix c 6 3 d 9 (subsampleMatrix dvd_rfl hL
        (Y - measTPrime (vecX counterexampleSignal d s) (vecZ (trigPolyMask c 6) d) d))
      bandRestrict 3 d (Matrix.of fun i j : centeredRange d ↦
        dftVec d (vecX counterexampleSignal d s) i.1 *
          star (dftVec d (vecX counterexampleSignal d s) j.1)) = A + N ∧
        entrySupNorm N ≤ 1 ∧
        (0 : ℤ) ∈ centeredRange s ∧ (6 : ℤ) ∈ centeredRange s ∧ (-6 : ℤ) ∈ centeredRange s ∧
        (∀ m ∈ centeredRange s, m ≠ 0 → estAmp A m < estAmp A 0) ∧
        (0 : ℤ) ∈ Finset.Icc (0 + (3 : ℤ) - (3 : ℤ)) (0 + (3 : ℤ) - 1) ∧
        (∀ m ∈ Finset.Icc (0 + (3 : ℤ) - (3 : ℤ)) (0 + (3 : ℤ) - 1),
          m ≠ 0 → estAmp A m < estAmp A 0) ∧
        (0 : ℤ) ∈ Finset.Icc (0 - (3 : ℤ) + 1) (0 - (3 : ℤ) + (3 : ℤ)) ∧
        (∀ m ∈ Finset.Icc (0 - (3 : ℤ) + 1) (0 - (3 : ℤ) + (3 : ℤ)),
          m ≠ 0 → estAmp A m < estAmp A 0) := by
  obtain ⟨c, C_m, hCm_pos, hmu_bound⟩ :=
    exists_trigPolyMask_coeffs_lower_bound (by decide : Even 6) (by decide : 2 ≤ 6)
  obtain ⟨C₂, hC₂_pos, hnoise⟩ := frobNorm_trigPolyNoiseMatrix_le (by decide : 2 ≤ 5)
    counterexampleSignal_contDiff counterexampleSignal_support c (by decide : Even 6)
  refine ⟨c, max 27 (Nat.ceil (16 * C₂ * C_m) + 1), fun {d} hd hL hd_ge ↦ ?_⟩
  intro s Y A N
  obtain ⟨m, hm_eq⟩ := hd
  have hd_odd : Odd d := ⟨m, hm_eq⟩
  have hm_ge : 13 ≤ m := by omega
  have hs_eq : s = if Odd m then m + 2 else m + 1 := by
    have hdiv1 : (d + 1) / 2 = m + 1 := by omega
    have hdiv3 : (d + 3) / 2 = m + 2 := by omega
    dsimp only [s]; rw [hdiv1, hdiv3]
    by_cases hm_odd : Odd m
    · have hnot : ¬ Odd (m + 1) := by
        obtain ⟨t, ht⟩ := hm_odd; exact Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩
      simp [hm_odd, hnot]
    · have hodd1 : Odd (m + 1) := (Nat.not_odd_iff_even.mp hm_odd).add_odd (by decide)
      simp [hm_odd, hodd1]
  let r : ℕ := if Odd m then m - 2 else m - 1
  have hs_odd : Odd s := by
    rw [hs_eq]; split_ifs with hm_odd
    · exact hm_odd.add_even (by decide)
    · exact (Nat.not_odd_iff_even.mp hm_odd).add_odd (by decide)
  have hr_odd : Odd r := by
    dsimp only [r]; split_ifs with hm_odd
    · obtain ⟨t, ht⟩ := hm_odd; exact ⟨t - 1, by omega⟩
    · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hm_odd; exact ⟨t - 1, by omega⟩
  have hrs : r + s < d := by rw [hs_eq]; dsimp only [r]; split_ifs <;> omega
  have hs2 : 2 ≤ s := by rw [hs_eq]; split_ifs <;> omega
  have hs14 : 14 ≤ s := by rw [hs_eq]; split_ifs <;> omega
  have hρr : 6 ≤ r := by dsimp only [r]; split_ifs <;> omega
  have hsd : s ≤ d := by omega
  have hs_half : (d : ℝ) / 2 < (s : ℝ) := by
    have h2s : d < 2 * s := by rw [hs_eq]; split_ifs <;> omega
    have h2s_real : (d : ℝ) < 2 * (s : ℝ) := by exact_mod_cast h2s
    linarith
  obtain ⟨hmu_pos, hmu_inv⟩ :=
    hmu_bound hd_odd (by decide : 2 ≤ 3) (by decide : 3 ≤ 6) (by omega)
  have hsetup := bandRestrict_dftAutocorr_eq_trigPolyApprox_add_noise (by decide : Even 6)
    (by decide : 2 ≤ 3) (by decide : 3 ≤ 6) hd_odd (rfl : 9 = 6 + 3) hL c hmu_pos
    (vecX counterexampleSignal d s) Y
  have hN_frob := hnoise hd_odd hr_odd hs_odd hrs hs2 hρr (by decide : 2 ≤ 3)
    (by decide : 3 ≤ 6) (rfl : 9 = 6 + 3) hL hmu_pos (η := 0) (add_zero _).symm
  rw [show subsampleMatrix dvd_rfl hL (0 : Matrix (centeredRange d) (centeredRange d) ℂ) = 0 by
    ext; simp, frobNorm_zero, mul_zero, add_zero] at hN_frob
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_odd.pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsinv_le : (s : ℝ)⁻¹ ≤ 2 * (d : ℝ)⁻¹ := by
    rw [inv_le_comm₀ hs_pos (by positivity)]
    have hinv_inv : (2 * (d : ℝ)⁻¹)⁻¹ = (d : ℝ) / 2 := by field_simp
    rw [hinv_inv]; exact hs_half.le
  have hpow4 : ((s : ℝ)⁻¹) ^ (5 - 1) ≤ 16 * ((d : ℝ)⁻¹) ^ 4 := by
    calc ((s : ℝ)⁻¹) ^ (5 - 1)
        = ((s : ℝ)⁻¹) ^ 4 := rfl
      _ ≤ (2 * (d : ℝ)⁻¹) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hsinv_le 4
      _ = 16 * ((d : ℝ)⁻¹) ^ 4 := by ring
  have hinv_mu : (Real.sqrt (d : ℝ))⁻¹ / mu1 c 6 3 d ≤ C_m * Real.sqrt (d : ℝ) := by
    calc (Real.sqrt (d : ℝ))⁻¹ / mu1 c 6 3 d
        = (Real.sqrt (d : ℝ))⁻¹ * (mu1 c 6 3 d)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Real.sqrt (d : ℝ))⁻¹ * (C_m * (d : ℝ)) := by gcongr
      _ = C_m * ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (Real.sqrt (d : ℝ))⁻¹) := by
          rw [Real.mul_self_sqrt hd_pos.le]; ring
      _ = C_m * Real.sqrt (d : ℝ) := by rw [mul_inv_cancel_right₀ hsq_pos.ne']
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hd_pos.le, by nlinarith⟩
  have hd_inv_le1 : (d : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hd_pos).mpr hd_ge1
  have hterm_le : Real.sqrt (d : ℝ) * ((d : ℝ)⁻¹) ^ 4 ≤ (d : ℝ)⁻¹ := by
    have hsq : ((d : ℝ)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hd_inv_le1
    calc Real.sqrt (d : ℝ) * ((d : ℝ)⁻¹) ^ 4
        ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ 4 := by gcongr
      _ = ((d : ℝ) * (d : ℝ)⁻¹) * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ 2 := by ring
      _ = (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hd_pos.ne', one_mul]
      _ ≤ (d : ℝ)⁻¹ * 1 := by gcongr
      _ = (d : ℝ)⁻¹ := mul_one _
  have h16_le_d : 16 * C₂ * C_m ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (16 * C₂ * C_m) ≤ d))
  have hN_le1 : entrySupNorm N ≤ 1 := by
    calc entrySupNorm N
        ≤ frobNorm N := entrySupNorm_le_frobNorm N
      _ ≤ C₂ * ((Real.sqrt (d : ℝ))⁻¹ / mu1 c 6 3 d) * ((s : ℝ)⁻¹) ^ (5 - 1) := hN_frob
      _ ≤ C₂ * (C_m * Real.sqrt (d : ℝ)) * (16 * ((d : ℝ)⁻¹) ^ 4) := by gcongr
      _ = (16 * C₂ * C_m) * (Real.sqrt (d : ℝ) * ((d : ℝ)⁻¹) ^ 4) := by ring
      _ ≤ (d : ℝ) * (d : ℝ)⁻¹ := mul_le_mul h16_le_d hterm_le (by positivity) hd_pos.le
      _ = 1 := mul_inv_cancel₀ hd_pos.ne'
  have hsqrt3 : Real.sqrt (3 * entrySupNorm N) < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hf0_gt : (44 : ℝ) < ‖fourierCoeffPi counterexampleSignal 0‖ := by
    have hsq : (44 : ℝ) ^ 2 < ‖fourierCoeffPi counterexampleSignal 0‖ ^ 2 := by
      rw [norm_sq_fourierCoeffPi_counterexampleSignal]; norm_num [decayWeight]
    nlinarith [norm_nonneg (fourierCoeffPi counterexampleSignal 0)]
  have hf1_lt : ‖fourierCoeffPi counterexampleSignal 1‖ < 34 := by
    have hsq : ‖fourierCoeffPi counterexampleSignal 1‖ ^ 2 < (34 : ℝ) ^ 2 := by
      rw [norm_sq_fourierCoeffPi_counterexampleSignal]; norm_num [decayWeight]
    nlinarith [norm_nonneg (fourierCoeffPi counterexampleSignal 1)]
  have h0_mem : (0 : ℤ) ∈ centeredRange s := mem_centeredRange_iff.mpr ⟨by omega, by omega⟩
  have h6_mem : (6 : ℤ) ∈ centeredRange s := mem_centeredRange_iff.mpr ⟨by omega, by omega⟩
  have hm6_mem : (-6 : ℤ) ∈ centeredRange s := mem_centeredRange_iff.mpr ⟨by omega, by omega⟩
  have hA0_gt : 42 < estAmp A 0 := by
    have h0 := abs_estAmp_sub_norm_fourierCoeffPi_le hd_odd hs_odd hsd (by decide : 1 ≤ 3)
      hsetup h0_mem
    rw [abs_le] at h0; linarith
  have hAm_lt : ∀ m ∈ centeredRange s, m ≠ 0 → estAmp A m < estAmp A 0 := fun m hm hm0 ↦ by
    have herr := abs_estAmp_sub_norm_fourierCoeffPi_le hd_odd hs_odd hsd (by decide : 1 ≤ 3)
      hsetup hm
    have hm_le :
        ‖fourierCoeffPi counterexampleSignal m‖ ≤ ‖fourierCoeffPi counterexampleSignal 1‖ :=
      norm_fourierCoeffPi_antitone (by simpa using Int.one_le_abs hm0)
    rw [abs_le] at herr; linarith
  refine ⟨hsetup, hN_le1, h0_mem, h6_mem, hm6_mem, hAm_lt, by decide, fun m hm hm0 ↦ ?_,
    by decide, fun m hm hm0 ↦ ?_⟩
  · rw [Finset.mem_Icc] at hm
    exact hAm_lt m (mem_centeredRange_iff.mpr ⟨by omega, by omega⟩) hm0
  · rw [Finset.mem_Icc] at hm
    exact hAm_lt m (mem_centeredRange_iff.mpr ⟨by omega, by omega⟩) hm0

/-- Joint non-vacuity witness for the repaired Theorem 1 at
`k = 5, ρ = 6, β = 1, L = 9, d = 27`, exhibiting a non-zero `C^5` signal `f`, mask coefficients `c`
with `0 < mu1 c 6 (9 - 6) 27`, and satisfaction of the repaired reconstruction bound at the
deterministic truncation `s = 15`. -/
theorem thm_compact_informal_nonvacuous :
    ∃ (c : ℤ → ℂ) (f : ℝ → ℂ),
      f ≠ 0 ∧ ContDiff ℝ 5 f ∧ Function.support f ⊆ Set.Icc (-Real.pi) Real.pi ∧
      1 ≤ (1 : ℕ) ∧ hasFourierDecay 1 f ∧
      Odd 27 ∧ 2 * 6 + 6 ≤ 27 ∧ 9 ∣ 27 ∧ 2 + 6 ≤ 9 ∧ 9 ≤ 2 * 6 ∧
      2 * 1 ≤ 9 - 6 ∧ 0 < mu1 c 6 (9 - 6) 27 ∧
      ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ (hL : 9 ∣ 27)
        {Y η : Matrix (centeredRange 27) (centeredRange 27) ℂ},
        Y = measZ f (trigPolyMask c 6) 27 + η →
        let s : ℕ := if Odd ((27 + 1) / 2) then (27 + 1) / 2 else (27 + 3) / 2
        ∃ θ : ℝ, θ ∈ Set.Icc 0 (2 * Real.pi) ∧
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
              trigPolyPhaseRetrieval c 6 (9 - 6) s 1 27 9 hL Y x) ≤
            C_fm * (((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) +
              ((27 : ℝ) ^ 3 / Real.sqrt (9 : ℝ)) * frobNorm (subsampleMatrix dvd_rfl hL η)) := by
  obtain ⟨c, _, _, hmu_bound⟩ :=
    exists_trigPolyMask_coeffs_lower_bound (by decide : Even 6) (by decide : 2 ≤ 6)
  obtain ⟨hmu_pos, _⟩ := hmu_bound (κ := 3) (by decide : Odd 27) (by decide) (by decide) (by decide)
  obtain ⟨C₁, hC₁_pos, hcor⟩ := cor_trigpoly_part2 (by decide : 2 ≤ 5) counterexampleSignal_contDiff
    counterexampleSignal_support c (by decide : Even 6)
  refine ⟨c, counterexampleSignal, counterexampleSignal_ne_zero, counterexampleSignal_contDiff,
    counterexampleSignal_support, by decide, counterexampleSignal_hasFourierDecay_one,
    by decide, by decide, by decide, by decide, by decide, by decide, hmu_pos, ?_⟩
  let μ : ℝ := mu1 c 6 3 27; let C_fm : ℝ := C₁ * (μ⁻¹ + 1)
  refine ⟨C_fm, by positivity, fun hL {Y η} hY ↦ ?_⟩
  intro s
  have hs_val : s = 15 := rfl
  obtain ⟨θ, hθ, hbound⟩ := hcor (d := 27) (r := 11) (s := 15) (κ := 3) (β := 1) (L := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) (by decide) rfl hL (by decide) (by decide) counterexampleSignal_hasFourierDecay_one
    hmu_pos hY
  refine ⟨θ, hθ, ?_⟩
  rw [hs_val]
  have h27 : (0 : ℝ) < 27 := by norm_num
  have hμ_inv : (9 * 27 * μ)⁻¹ ≤ μ⁻¹ := (inv_le_inv₀ (by positivity) hmu_pos).mpr (by linarith)
  have hrpow1 : (27 : ℝ)⁻¹ * ((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) =
      ((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 7 / 2) := by
    rw [Real.inv_rpow h27.le, Real.inv_rpow h27.le, ← Real.rpow_neg_one (27 : ℝ),
      ← Real.rpow_neg h27.le, ← Real.rpow_neg h27.le, ← Real.rpow_add h27]; congr 1; ring
  have hrpow2 : ((27 : ℝ)⁻¹) ^ (2 * 5 - 2) ≤ ((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr h27) (by norm_num) (by norm_num)
  have hterm1 : (((3 : ℕ) : ℝ) ^ 2 * μ)⁻¹ * ((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 7 / 2) ≤
      μ⁻¹ * ((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) := by
    rw [← hrpow1, show (((3 : ℕ) : ℝ) ^ 2 * μ)⁻¹ * ((27 : ℝ)⁻¹ *
        ((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2)) =
        (9 * 27 * μ)⁻¹ * ((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) by norm_num; ring]; gcongr
  have hterm2 : ((27 : ℝ) ^ 2 / (((3 : ℕ) : ℝ) ^ 2 * Real.sqrt (9 : ℝ) * μ)) *
        frobNorm (subsampleMatrix dvd_rfl hL η) ≤ (μ⁻¹ + 1) * (((27 : ℝ) ^ 3 / Real.sqrt (9 : ℝ)) *
          frobNorm (subsampleMatrix dvd_rfl hL η)) := by
    rw [show (27 : ℝ) ^ 2 / (((3 : ℕ) : ℝ) ^ 2 * Real.sqrt (9 : ℝ) * μ) *
        frobNorm (subsampleMatrix dvd_rfl hL η) = (9 * 27 * μ)⁻¹ *
        ((27 : ℝ) ^ 3 / Real.sqrt (9 : ℝ) * frobNorm (subsampleMatrix dvd_rfl hL η)) by
      norm_num; ring]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by positivity) (frobNorm_nonneg _))
  have hsum : (((3 : ℕ) : ℝ) ^ 2 * μ)⁻¹ * ((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 7 / 2) + ((27 : ℝ) ^ 2 /
        (((3 : ℕ) : ℝ) ^ 2 * Real.sqrt (9 : ℝ) * μ)) * frobNorm (subsampleMatrix dvd_rfl hL η) +
        ((27 : ℝ)⁻¹) ^ (2 * 5 - 2) ≤ (μ⁻¹ + 1) * (((27 : ℝ)⁻¹) ^ ((5 : ℝ) - 9 / 2) +
        ((27 : ℝ) ^ 3 / Real.sqrt (9 : ℝ)) * frobNorm (subsampleMatrix dvd_rfl hL η)) := by
    linarith [hterm1, hterm2, hrpow2]
  exact hbound.trans ((mul_le_mul_of_nonneg_left hsum hC₁_pos.le).trans_eq (by dsimp [C_fm]; ring))

end MainTheorems

end Papers.arxiv_2106_02517
