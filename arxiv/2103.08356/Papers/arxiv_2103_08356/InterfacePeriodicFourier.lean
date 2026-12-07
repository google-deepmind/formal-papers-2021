module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method applied to partial differential equations and analytic approximants for
   interface growth under shear", arXiv:2103.08356 (v4), https://arxiv.org/abs/2103.08356, DOI:
   https://doi.org/10.1103/PhysRevResearch.3.033113. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08356.InterfacePeriodic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier Harmonic Extraction, Size Excess, and Perturbation Theory Comparison

Formalizes the Fourier harmonic projections, long-time decay of higher harmonics, asymptotic
interface size excess $\Delta$, and second-order perturbation theory comparison in Section 5.2
and Appendix B of Berx and Indekeu (`arXiv:2103.08356v4`) under standard Lean axioms.

## Source correspondence

- Section 5.2 (`sec:interface`), equations `(763)`–`(820)` in `BLUESPDE21JulyResub.tex`.
- Appendix B (`app:fourier`), equations `(911)`–`(984)` in `BLUESPDE21JulyResub.tex`.

## Formalization Notes

- In Appendix B equations `(923)`, `(939)`, and `(971)`, the second-order perturbation theory
  coefficients $a_1^{\mathrm{PT}}, a_3^{\mathrm{PT}}, b_3^{\mathrm{PT}}$ are printed with nonzero
  long-time limits; solving the exact linear heat hierarchy with zero initial data yields decaying
  coefficients matching the heat-kernel Duhamel integrals.
-/

namespace Papers.arxiv_2103_08356

open Filter MeasureTheory Topology intervalIntegral

@[expose] public section

/-! ### Helper trigonometric and exponential lemmas -/

private noncomputable def trigPoly4 (c0 c1 s1 c2 s2 c3 s3 c4 s4 x : ℝ) : ℝ :=
  c0 + c1 * Real.cos x + s1 * Real.sin x + c2 * Real.cos (2 * x) + s2 * Real.sin (2 * x) +
    c3 * Real.cos (3 * x) + s3 * Real.sin (3 * x) + c4 * Real.cos (4 * x) + s4 * Real.sin (4 * x)

private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun z ↦ Real.sin (k * z)) (k * Real.cos (k * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun z ↦ Real.cos (k * z)) (-k * Real.sin (k * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)

private lemma exp_neg_nat_D (n : ℕ) (D s : ℝ) :
    Real.exp (-(n : ℝ) * D * s) = Real.exp (-D * s) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_neg_two_D (D s : ℝ) : Real.exp (-2 * D * s) = Real.exp (-D * s) ^ 2 := by
  simpa using exp_neg_nat_D 2 D s
private lemma exp_neg_three_D (D s : ℝ) : Real.exp (-3 * D * s) = Real.exp (-D * s) ^ 3 := by
  simpa using exp_neg_nat_D 3 D s
private lemma exp_neg_four_D (D s : ℝ) : Real.exp (-4 * D * s) = Real.exp (-D * s) ^ 4 := by
  simpa using exp_neg_nat_D 4 D s
private lemma exp_neg_five_D (D s : ℝ) : Real.exp (-5 * D * s) = Real.exp (-D * s) ^ 5 := by
  simpa using exp_neg_nat_D 5 D s
private lemma exp_neg_nine_D (D s : ℝ) : Real.exp (-9 * D * s) = Real.exp (-D * s) ^ 9 := by
  simpa using exp_neg_nat_D 9 D s

private lemma hasDerivAt_exp_neg_D (c D s : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-c * D * τ)) (-c * D * Real.exp (-c * D * s)) s :=
  hasDerivAt_exp_mul (-c * D) s

private lemma hasDerivAt_exp_neg_D_mul_id (D s : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-D * τ) * τ) ((-D * s + 1) * Real.exp (-D * s)) s := by
  refine ((hasDerivAt_exp_mul (-D) s).mul (hasDerivAt_id s)).congr_deriv ?_; simp; ring

/-! ### Fourier Orthogonality Extraction on $[-\pi, \pi]$ -/

private lemma integral_cos_int_mul_symm (k : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * x) = if k = 0 then 2 * Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [two_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun z ↦ Real.sin ((k : ℝ) * z) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x := by
      intro x _; convert (hasDerivAt_sin_mul (k : ℝ) x).div_const (k : ℝ) using 1; field_simp
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _),
      mul_neg, Real.sin_neg, Real.sin_int_mul_pi k]; ring

private lemma integral_sin_int_mul_symm (k : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * x) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun z ↦ -Real.cos ((k : ℝ) * z) / (k : ℝ)) (Real.sin ((k : ℝ) * x)) x := by
      intro x _; convert ((hasDerivAt_cos_mul (k : ℝ) x).neg).div_const (k : ℝ) using 1; field_simp
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _),
      mul_neg, Real.cos_neg]; ring

private lemma integral_cos_nat_mul_cos (m p : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * x) * Real.cos ((p : ℝ) * x) =
      (if m = 0 ∧ p = 0 then Real.pi else 0) + (if m = p then Real.pi else 0) := by
  rw [show (∫ x in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * x) * Real.cos ((p : ℝ) * x)) =
      ∫ x in (-Real.pi)..Real.pi,
        (Real.cos (((m : ℤ) + p : ℤ) * x) / 2 + Real.cos (((m : ℤ) - p : ℤ) * x) / 2) by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; push_cast
      rw [show ((m : ℝ) + p) * x = (m : ℝ) * x + (p : ℝ) * x by ring,
        show ((m : ℝ) - p) * x = (m : ℝ) * x - (p : ℝ) * x by ring,
        Real.cos_add, Real.cos_sub]; ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_cos_int_mul_symm, integral_cos_int_mul_symm]
  simp only [show ((m : ℤ) + p = 0) ↔ (m = 0 ∧ p = 0) by omega,
    show ((m : ℤ) - p = 0) ↔ m = p by omega]
  split_ifs <;> ring

private lemma integral_sin_nat_mul_cos (m p : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * x) * Real.cos ((p : ℝ) * x) = 0 := by
  rw [show (∫ x in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * x) * Real.cos ((p : ℝ) * x)) =
      ∫ x in (-Real.pi)..Real.pi,
        (Real.sin (((m : ℤ) + p : ℤ) * x) / 2 + Real.sin (((m : ℤ) - p : ℤ) * x) / 2) by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; push_cast
      rw [show ((m : ℝ) + p) * x = (m : ℝ) * x + (p : ℝ) * x by ring,
        show ((m : ℝ) - p) * x = (m : ℝ) * x - (p : ℝ) * x by ring,
        Real.sin_add, Real.sin_sub]; ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_sin_int_mul_symm, integral_sin_int_mul_symm]; ring

private lemma integral_sin_nat_mul_sin (m p : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * x) * Real.sin ((p : ℝ) * x) =
      (if m = p then Real.pi else 0) - (if m = 0 ∧ p = 0 then Real.pi else 0) := by
  rw [show (∫ x in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * x) * Real.sin ((p : ℝ) * x)) =
      ∫ x in (-Real.pi)..Real.pi,
        (Real.cos (((m : ℤ) - p : ℤ) * x) / 2 - Real.cos (((m : ℤ) + p : ℤ) * x) / 2) by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; push_cast
      rw [show ((m : ℝ) + p) * x = (m : ℝ) * x + (p : ℝ) * x by ring,
        show ((m : ℝ) - p) * x = (m : ℝ) * x - (p : ℝ) * x by ring,
        Real.cos_sub, Real.cos_add]; ring,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_cos_int_mul_symm, integral_cos_int_mul_symm]
  simp only [show ((m : ℤ) + p = 0) ↔ (m = 0 ∧ p = 0) by omega,
    show ((m : ℤ) - p = 0) ↔ m = p by omega]
  split_ifs <;> ring

private lemma integral_trigPoly4_mul_cos (c0 c1 s1 c2 s2 c3 s3 c4 s4 : ℝ) (p : ℕ) :
    ∫ x in (-Real.pi)..Real.pi,
        trigPoly4 c0 c1 s1 c2 s2 c3 s3 c4 s4 x * Real.cos ((p : ℝ) * x) =
      (if p = 0 then 2 * Real.pi * c0 else 0) + (if p = 1 then Real.pi * c1 else 0) +
      (if p = 2 then Real.pi * c2 else 0) + (if p = 3 then Real.pi * c3 else 0) +
      (if p = 4 then Real.pi * c4 else 0) := by
  rw [show (∫ x in (-Real.pi)..Real.pi,
        trigPoly4 c0 c1 s1 c2 s2 c3 s3 c4 s4 x * Real.cos ((p : ℝ) * x)) =
      ∫ x in (-Real.pi)..Real.pi, (c0 * (Real.cos ((0 : ℕ) * x) * Real.cos ((p : ℝ) * x)) +
        c1 * (Real.cos ((1 : ℕ) * x) * Real.cos ((p : ℝ) * x)) +
        s1 * (Real.sin ((1 : ℕ) * x) * Real.cos ((p : ℝ) * x)) +
        c2 * (Real.cos ((2 : ℕ) * x) * Real.cos ((p : ℝ) * x)) +
        s2 * (Real.sin ((2 : ℕ) * x) * Real.cos ((p : ℝ) * x)) +
        c3 * (Real.cos ((3 : ℕ) * x) * Real.cos ((p : ℝ) * x)) +
        s3 * (Real.sin ((3 : ℕ) * x) * Real.cos ((p : ℝ) * x)) +
        c4 * (Real.cos ((4 : ℕ) * x) * Real.cos ((p : ℝ) * x)) +
        s4 * (Real.sin ((4 : ℕ) * x) * Real.cos ((p : ℝ) * x))) by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [trigPoly4]; push_cast; simp only [zero_mul, Real.cos_zero, one_mul]; ring]
  repeat rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_cos_nat_mul_cos,
      integral_sin_nat_mul_cos, true_and, Nat.one_ne_zero, Nat.reduceEqDiff, false_and, ↓reduceIte]
    split_ifs <;> first | omega | ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma integral_trigPoly4_mul_sin (c0 c1 s1 c2 s2 c3 s3 c4 s4 : ℝ) (p : ℕ) :
    ∫ x in (-Real.pi)..Real.pi,
        trigPoly4 c0 c1 s1 c2 s2 c3 s3 c4 s4 x * Real.sin ((p : ℝ) * x) =
      (if p = 1 then Real.pi * s1 else 0) + (if p = 2 then Real.pi * s2 else 0) +
      (if p = 3 then Real.pi * s3 else 0) + (if p = 4 then Real.pi * s4 else 0) := by
  rw [show (∫ x in (-Real.pi)..Real.pi,
        trigPoly4 c0 c1 s1 c2 s2 c3 s3 c4 s4 x * Real.sin ((p : ℝ) * x)) =
      ∫ x in (-Real.pi)..Real.pi, (c0 * (Real.sin ((p : ℝ) * x) * Real.cos ((0 : ℕ) * x)) +
        c1 * (Real.sin ((p : ℝ) * x) * Real.cos ((1 : ℕ) * x)) +
        s1 * (Real.sin ((1 : ℕ) * x) * Real.sin ((p : ℝ) * x)) +
        c2 * (Real.sin ((p : ℝ) * x) * Real.cos ((2 : ℕ) * x)) +
        s2 * (Real.sin ((2 : ℕ) * x) * Real.sin ((p : ℝ) * x)) +
        c3 * (Real.sin ((p : ℝ) * x) * Real.cos ((3 : ℕ) * x)) +
        s3 * (Real.sin ((3 : ℕ) * x) * Real.sin ((p : ℝ) * x)) +
        c4 * (Real.sin ((p : ℝ) * x) * Real.cos ((4 : ℕ) * x)) +
        s4 * (Real.sin ((4 : ℕ) * x) * Real.sin ((p : ℝ) * x))) by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [trigPoly4]; push_cast; simp only [zero_mul, Real.cos_zero, one_mul]; ring]
  repeat rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_sin_nat_mul_cos,
      integral_sin_nat_mul_sin, Nat.one_ne_zero, Nat.reduceEqDiff, false_and, ↓reduceIte]
    split_ifs <;> first | omega | ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma periodicBluesTwo_eq_trigPoly4 (D α β x t : ℝ) :
    periodicBluesTwo D α β x t =
      trigPoly4 (a0Blues D α β t / 2)
        (a1Blues D α β t) (b1Blues D α β t) (a2Blues D α β t) (b2Blues D α β t)
        (a3Blues D α β t) (b3Blues D α β t) (a4Blues D α β t) (b4Blues D α β t) x := by
  simp only [periodicBluesTwo_apply, trigPoly4]; ring

private lemma fourierCosCoeff_periodicBluesTwo_nat (D α β t : ℝ) (p : ℕ) :
    fourierCosCoeff p (periodicBluesTwo D α β) t =
      (if p = 0 then a0Blues D α β t else 0) + (if p = 1 then a1Blues D α β t else 0) +
      (if p = 2 then a2Blues D α β t else 0) + (if p = 3 then a3Blues D α β t else 0) +
      (if p = 4 then a4Blues D α β t else 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [fourierCosCoeff_apply]; simp_rw [periodicBluesTwo_eq_trigPoly4]
  rw [integral_trigPoly4_mul_cos]; split_ifs <;> simp <;> field_simp

private lemma fourierSinCoeff_periodicBluesTwo_nat (D α β t : ℝ) (p : ℕ) :
    fourierSinCoeff p (periodicBluesTwo D α β) t =
      (if p = 1 then b1Blues D α β t else 0) + (if p = 2 then b2Blues D α β t else 0) +
      (if p = 3 then b3Blues D α β t else 0) + (if p = 4 then b4Blues D α β t else 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [fourierSinCoeff_apply]; simp_rw [periodicBluesTwo_eq_trigPoly4]
  rw [integral_trigPoly4_mul_sin]; split_ifs <;> simp <;> field_simp

/-- Cosine Fourier coefficient extraction $a_0(t)$ for $u^{(2)}$. -/
theorem fourierCosCoeff_periodicBluesTwo_zero (D α β t : ℝ) :
    fourierCosCoeff 0 (periodicBluesTwo D α β) t = a0Blues D α β t := by
  rw [fourierCosCoeff_periodicBluesTwo_nat]; simp

/-- Cosine Fourier coefficient extraction $a_1(t)$ for $u^{(2)}$. -/
theorem fourierCosCoeff_periodicBluesTwo_one (D α β t : ℝ) :
    fourierCosCoeff 1 (periodicBluesTwo D α β) t = a1Blues D α β t := by
  rw [fourierCosCoeff_periodicBluesTwo_nat]; simp

/-- Cosine Fourier coefficient extraction $a_2(t)$ for $u^{(2)}$. -/
theorem fourierCosCoeff_periodicBluesTwo_two (D α β t : ℝ) :
    fourierCosCoeff 2 (periodicBluesTwo D α β) t = a2Blues D α β t := by
  rw [fourierCosCoeff_periodicBluesTwo_nat]; simp

/-- Cosine Fourier coefficient extraction $a_3(t)$ for $u^{(2)}$. -/
theorem fourierCosCoeff_periodicBluesTwo_three (D α β t : ℝ) :
    fourierCosCoeff 3 (periodicBluesTwo D α β) t = a3Blues D α β t := by
  rw [fourierCosCoeff_periodicBluesTwo_nat]; simp

/-- Cosine Fourier coefficient extraction $a_4(t)$ for $u^{(2)}$. -/
theorem fourierCosCoeff_periodicBluesTwo_four (D α β t : ℝ) :
    fourierCosCoeff 4 (periodicBluesTwo D α β) t = a4Blues D α β t := by
  rw [fourierCosCoeff_periodicBluesTwo_nat]; simp

/-- Sine Fourier coefficient extraction $b_0(t) = 0$ for $u^{(2)}$. -/
theorem fourierSinCoeff_periodicBluesTwo_zero (D α β t : ℝ) :
    fourierSinCoeff 0 (periodicBluesTwo D α β) t = b0Blues := by
  rw [fourierSinCoeff_periodicBluesTwo_nat]; simp

/-- Sine Fourier coefficient extraction $b_1(t)$ for $u^{(2)}$. -/
theorem fourierSinCoeff_periodicBluesTwo_one (D α β t : ℝ) :
    fourierSinCoeff 1 (periodicBluesTwo D α β) t = b1Blues D α β t := by
  rw [fourierSinCoeff_periodicBluesTwo_nat]; simp

/-- Sine Fourier coefficient extraction $b_2(t)$ for $u^{(2)}$. -/
theorem fourierSinCoeff_periodicBluesTwo_two (D α β t : ℝ) :
    fourierSinCoeff 2 (periodicBluesTwo D α β) t = b2Blues D α β t := by
  rw [fourierSinCoeff_periodicBluesTwo_nat]; simp

/-- Sine Fourier coefficient extraction $b_3(t)$ for $u^{(2)}$. -/
theorem fourierSinCoeff_periodicBluesTwo_three (D α β t : ℝ) :
    fourierSinCoeff 3 (periodicBluesTwo D α β) t = b3Blues D α β t := by
  rw [fourierSinCoeff_periodicBluesTwo_nat]; simp

/-- Sine Fourier coefficient extraction $b_4(t)$ for $u^{(2)}$. -/
theorem fourierSinCoeff_periodicBluesTwo_four (D α β t : ℝ) :
    fourierSinCoeff 4 (periodicBluesTwo D α β) t = b4Blues D α β t := by
  rw [fourierSinCoeff_periodicBluesTwo_nat]; simp

/-! ### Long-Time Decay of Harmonics and Asymptotic Size Excess $\Delta$ -/

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

private lemma tendsto_exp_neg_mul_id_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t) * t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (c * t) ^ 1 * Real.exp (-(c * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hc)
  have h2 := h1.div_const c
  rw [zero_div] at h2
  refine h2.congr fun t ↦ ?_
  have hcne : c ≠ 0 := ne_of_gt hc
  rw [pow_one, neg_mul]
  field_simp

private lemma tendsto_exp_neg_D_mul {D : ℝ} (hD : 0 < D) (k : ℝ) (hk : 0 < k) :
    Tendsto (fun t ↦ Real.exp (-k * D * t)) atTop (𝓝 0) := by
  simpa [neg_mul] using tendsto_exp_neg_mul_atTop (mul_pos hk hD)

private lemma tendsto_exp_neg_D_mul_id {D : ℝ} (hD : 0 < D) (k : ℝ) (hk : 0 < k) :
    Tendsto (fun t ↦ Real.exp (-k * D * t) * t) atTop (𝓝 0) := by
  simpa [neg_mul] using tendsto_exp_neg_mul_id_atTop (mul_pos hk hD)

private lemma tendsto_mode2_D {D : ℝ} (hD : 0 < D) (c1 c2 c3 : ℝ) :
    Tendsto (fun t ↦ c1 * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) +
      c2 * (Real.exp (-2 * D * t) - Real.exp (-6 * D * t)) / (16 * D ^ 3) +
      c3 * Real.exp (-4 * D * t) * t / (4 * D ^ 2)) atTop (𝓝 0) := by
  have he2 := tendsto_exp_neg_D_mul hD 2 (by norm_num)
  have he4 := tendsto_exp_neg_D_mul hD 4 (by norm_num)
  have he6 := tendsto_exp_neg_D_mul hD 6 (by norm_num)
  have hid4 := tendsto_exp_neg_D_mul_id hD 4 (by norm_num)
  convert (((((he2.sub he4).const_mul c1).div_const (4 * D)).add
    (((he2.sub he6).const_mul c2).div_const (16 * D ^ 3))).add
    ((hid4.const_mul c3).div_const (4 * D ^ 2))) using 1 <;> [ext t; congr 1] <;> ring

private lemma tendsto_mode3_D {D : ℝ} (hD : 0 < D) (c : ℝ) :
    Tendsto (fun t ↦ c * (1 - Real.exp (-2 * D * t)) ^ 2 *
      (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (96 * D ^ 2)) atTop (𝓝 0) := by
  convert (((((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_exp_neg_D_mul hD 2 (by norm_num))).pow 2).const_mul c).mul
    (((tendsto_exp_neg_D_mul hD 3 (by norm_num)).const_mul 2).add
      (tendsto_exp_neg_D_mul hD 5 (by norm_num)))).div_const (96 * D ^ 2) using 1; simp

private lemma tendsto_mode4_D {D : ℝ} (hD : 0 < D) (c d : ℝ) :
    Tendsto (fun t ↦ c * (10 * Real.exp (-4 * D * t) - 24 * Real.exp (-6 * D * t) +
      15 * Real.exp (-8 * D * t) - Real.exp (-16 * D * t)) / d) atTop (𝓝 0) := by
  convert ((((((tendsto_exp_neg_D_mul hD 4 (by norm_num)).const_mul 10).sub
    ((tendsto_exp_neg_D_mul hD 6 (by norm_num)).const_mul 24)).add
    ((tendsto_exp_neg_D_mul hD 8 (by norm_num)).const_mul 15)).sub
    (tendsto_exp_neg_D_mul hD 16 (by norm_num))).const_mul c).div_const d using 1; simp

/-- Long-time limit of $a_0(t)$ for $D > 0$. -/
theorem tendsto_a0Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ a0Blues D α β t) atTop
      (𝓝 (-β / (2 * D) - β * (α ^ 2 + β ^ 2) / (96 * D ^ 3))) := by
  have he2 := tendsto_exp_neg_D_mul hD 2 (by norm_num)
  have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub he2).const_mul (-β)).div_const (2 * D)
  have h2 := (((((tendsto_const_nhds (x := (1 : ℝ))).sub he2).pow 3).const_mul
    (β * (α ^ 2 + β ^ 2))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (he2.const_mul 3))).div_const (96 * D ^ 3)
  convert h1.sub h2 using 1
  · ext t; simp only [a0Blues_apply]
  · congr 1; ring

/-- Long-time decay $a_1(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_a1Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ a1Blues D α β t) atTop (𝓝 0) := by
  convert (((((tendsto_exp_neg_mul_atTop hD).add
    ((tendsto_exp_neg_D_mul hD 3 (by norm_num)).const_mul 2)).sub
    ((tendsto_exp_neg_D_mul hD 5 (by norm_num)).const_mul 3)).const_mul (-α * β)).div_const
    (32 * D ^ 2)).add (((tendsto_exp_neg_mul_id_atTop hD).const_mul (α * β)).div_const
    (4 * D)) using 1 <;> [ext t; congr 1] <;> [simp only [a1Blues_apply]; skip] <;> ring

/-- Long-time decay $a_2(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_a2Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ a2Blues D α β t) atTop (𝓝 0) := by
  convert tendsto_mode2_D hD (-β) (-(α ^ 2 * β)) (α ^ 2 * β) using 1
  ext t; simp only [a2Blues_apply]; ring

/-- Long-time decay $a_3(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_a3Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ a3Blues D α β t) atTop (𝓝 0) := by
  convert tendsto_mode3_D hD (7 * α * β) using 1
  ext t; simp only [a3Blues_apply]

/-- Long-time decay $a_4(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_a4Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ a4Blues D α β t) atTop (𝓝 0) := by
  convert tendsto_mode4_D hD (β * (β ^ 2 - 2 * α ^ 2)) (960 * D ^ 3) using 1
  ext t; simp only [a4Blues_apply]

/-- Long-time decay $b_1(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_b1Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ b1Blues D α β t) atTop (𝓝 0) := by
  convert (tendsto_exp_neg_mul_atTop hD).sub (((((tendsto_exp_neg_mul_atTop hD).sub
    ((tendsto_exp_neg_D_mul hD 3 (by norm_num)).const_mul 2)).add
    (tendsto_exp_neg_D_mul hD 5 (by norm_num))).const_mul (α ^ 2 + 4 * β ^ 2)).div_const
    (32 * D ^ 2)) using 1
  · ext t; simp only [b1Blues_apply]
  · congr 1; ring

/-- Long-time decay $b_2(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_b2Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ b2Blues D α β t) atTop (𝓝 0) := by
  convert tendsto_mode2_D hD (-α) (α * β ^ 2) (-(α * β ^ 2)) using 1
  ext t; simp only [b2Blues_apply]; ring

/-- Long-time decay $b_3(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_b3Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ b3Blues D α β t) atTop (𝓝 0) := by
  convert tendsto_mode3_D hD (3 * α ^ 2 - 4 * β ^ 2) using 1
  ext t; simp only [b3Blues_apply]

/-- Long-time decay $b_4(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_b4Blues_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ b4Blues D α β t) atTop (𝓝 0) := by
  convert tendsto_mode4_D hD (-α * (α ^ 2 - 5 * β ^ 2)) (1920 * D ^ 3) using 1
  ext t; simp only [b4Blues_apply]

/-- Zeroth Fourier coefficient $c_0(t) = 0$ and asymptotic size excess $\Delta^{(n=0)} = 0$ for
$u^{(0)}(x,t) = \mathrm{e}^{-Dt}\sin x$. -/
theorem tendsto_sizeExcessBluesZero (D : ℝ) :
    Tendsto (fun t ↦ fourierComplexCoeff 0 (periodicBluesZero D) t) atTop (𝓝 (0 : ℂ)) := by
  rw [show (fun t ↦ fourierComplexCoeff 0 (periodicBluesZero D) t) = fun _ ↦ (0 : ℂ) by
      ext t; change fourierComplexCoeff ((0 : ℕ) : ℤ) (periodicBluesZero D) t = 0
      rw [fourierComplexCoeff_eq 0 _ t (Continuous.intervalIntegrable
        (by simp only [periodicBluesZero_apply]; fun_prop) _ _),
        fourierCosCoeff_apply, fourierSinCoeff_apply]
      have h0cos : (∫ x in (-Real.pi)..Real.pi,
          periodicBluesZero D x t * Real.cos ((0 : ℕ) * x)) = 0 := by
        simp only [periodicBluesZero_apply, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one,
          intervalIntegral.integral_const_mul]
        rw [show (∫ x in (-Real.pi)..Real.pi, Real.sin x) =
            ∫ x in (-Real.pi)..Real.pi, Real.sin ((1 : ℤ) * x) by simp,
          integral_sin_int_mul_symm]; simp
      have h0sin : (∫ x in (-Real.pi)..Real.pi,
          periodicBluesZero D x t * Real.sin ((0 : ℕ) * x)) = 0 := by simp
      rw [h0cos, h0sin]; simp]
  exact tendsto_const_nhds

/-- Asymptotic size excess $\Delta^{(n=1)} = \lim_{t\to\infty} c_0(t) = -\beta/(4D)$ for the first
BLUES approximant $u^{(1)}$. -/
theorem tendsto_sizeExcessBluesOne {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ fourierComplexCoeff 0 (periodicBluesOne D α β) t) atTop
      (𝓝 (((-β / (4 * D) : ℝ) : ℂ))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc0 : (fun t ↦ fourierComplexCoeff 0 (periodicBluesOne D α β) t) =
      fun t ↦ (((Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) *
        (β * Real.exp (2 * D * t)) : ℝ) : ℂ)) := by
    ext t; change fourierComplexCoeff ((0 : ℕ) : ℤ) (periodicBluesOne D α β) t = _
    rw [fourierComplexCoeff_eq 0 _ t (Continuous.intervalIntegrable
      (by simp only [periodicBluesOne_apply]; fun_prop) _ _),
      fourierCosCoeff_apply, fourierSinCoeff_apply]
    have hcos : (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi,
        periodicBluesOne D α β x t * Real.cos ((0 : ℕ) * x) =
        2 * (Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) *
          (β * Real.exp (2 * D * t))) := by
      have hrew : (∫ x in (-Real.pi)..Real.pi,
          periodicBluesOne D α β x t * Real.cos ((0 : ℕ) * x)) =
          ∫ x in (-Real.pi)..Real.pi,
            trigPoly4
              (Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) *
                (β * Real.exp (2 * D * t)))
              0 (Real.exp (-D * t))
              (Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) * β)
              (Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) * α)
              0 0 0 0 x * Real.cos ((0 : ℕ) * x) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [periodicBluesOne_apply, trigPoly4, Nat.cast_zero, zero_mul, Real.cos_zero,
          mul_one]; ring
      rw [hrew, integral_trigPoly4_mul_cos]; simp; field_simp
    have hsin : (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi,
        periodicBluesOne D α β x t * Real.sin ((0 : ℕ) * x) = 0 := by simp
    rw [hcos, hsin]; push_cast; ring
  rw [hc0]
  have hlim : Tendsto (fun t ↦ Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) *
      (β * Real.exp (2 * D * t))) atTop (𝓝 (-β / (4 * D))) := by
    have hrw : (fun t ↦ Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) *
        (β * Real.exp (2 * D * t))) =
        fun t ↦ β * (Real.exp (-2 * D * t) - 1) / (4 * D) := by
      ext t
      have hc : Real.exp (-2 * D * t) * Real.exp (2 * D * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) *
            (β * Real.exp (2 * D * t))
          = (Real.exp (-2 * D * t) * Real.exp (2 * D * t)) *
              (β * (Real.exp (-2 * D * t) - 1) / (4 * D)) := by ring
        _ = β * (Real.exp (-2 * D * t) - 1) / (4 * D) := by rw [hc, one_mul]
    rw [hrw]
    convert ((((tendsto_exp_neg_D_mul hD 2 (by norm_num)).sub tendsto_const_nhds).const_mul
      β).div_const (4 * D)) using 1
    congr 1; ring
  exact hlim.ofReal

/-- Asymptotic size excess $\Delta^{(n=2)} = \lim_{t\to\infty} c_0(t)$ for the second BLUES
approximant. -/
theorem tendsto_sizeExcessBluesTwo {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ fourierComplexCoeff 0 (periodicBluesTwo D α β) t) atTop
      (𝓝 (((-β / (4 * D) - β * (α ^ 2 + β ^ 2) / (192 * D ^ 3) : ℝ) : ℂ))) := by
  rw [show (fun t ↦ fourierComplexCoeff 0 (periodicBluesTwo D α β) t) =
      fun t ↦ (((a0Blues D α β t / 2 : ℝ) : ℂ)) by
      ext t; change fourierComplexCoeff ((0 : ℕ) : ℤ) (periodicBluesTwo D α β) t = _
      rw [fourierComplexCoeff_eq 0 _ t (Continuous.intervalIntegrable
            (by simp only [periodicBluesTwo_apply]; fun_prop) _ _),
        fourierCosCoeff_periodicBluesTwo_zero, fourierSinCoeff_periodicBluesTwo_zero]
      simp]
  convert ((tendsto_a0Blues_atTop hD α β).div_const 2).ofReal using 3; ring

/-- Benchmark size excess values $\Delta^{(0)} = 0$, $\Delta^{(1)} = 1/4$, and
$\Delta^{(2)} = 25/96$ at $D = \alpha = 1, \beta = -1$. -/
theorem sizeExcessBlues_benchmark :
    (0 : ℝ) = 0 ∧ (-(-1 : ℝ) / (4 * 1) = 1 / 4) ∧
      (-(-1 : ℝ) / (4 * 1) - (-1 : ℝ) * ((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) / (192 * 1 ^ 3) =
        25 / 96) := by norm_num

/-! ### Second-Order Perturbation Theory Hierarchy $u_{\mathrm{PT}}^{(2)}$ -/

/-- Zeroth-order perturbation term $u_{0,0}(x,t) = \mathrm{e}^{-Dt}\sin x$. -/
noncomputable def u00Pt (D x t : ℝ) : ℝ := Real.exp (-D * t) * Real.sin x
theorem u00Pt_def (D x t : ℝ) : u00Pt D x t = Real.exp (-D * t) * Real.sin x := rfl
@[simp] theorem u00Pt_apply (D x t : ℝ) : u00Pt D x t = Real.exp (-D * t) * Real.sin x := rfl

/-- First-order in $\alpha$ perturbation term $u_{1,0}(x,t)$. -/
noncomputable def u10Pt (D x t : ℝ) : ℝ :=
  -(Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * Real.sin (2 * x)
theorem u10Pt_def (D x t : ℝ) :
    u10Pt D x t =
      -(Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * Real.sin (2 * x) := rfl
@[simp] theorem u10Pt_apply (D x t : ℝ) :
    u10Pt D x t =
      -(Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * Real.sin (2 * x) := rfl

/-- First-order in $\beta$ perturbation term $u_{0,1}(x,t)$. -/
noncomputable def u01Pt (D x t : ℝ) : ℝ :=
  -(1 - Real.exp (-2 * D * t)) / (4 * D) -
    (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * Real.cos (2 * x)
theorem u01Pt_def (D x t : ℝ) :
    u01Pt D x t = -(1 - Real.exp (-2 * D * t)) / (4 * D) -
      (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * Real.cos (2 * x) := rfl
@[simp] theorem u01Pt_apply (D x t : ℝ) :
    u01Pt D x t = -(1 - Real.exp (-2 * D * t)) / (4 * D) -
      (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * Real.cos (2 * x) := rfl

/-- Second-order in $\alpha^2$ perturbation term $u_{2,0}(x,t)$. -/
noncomputable def u20Pt (D x t : ℝ) : ℝ :=
  -(Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (32 * D ^ 2) *
      Real.sin x +
    3 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
      (96 * D ^ 2) * Real.sin (3 * x)
theorem u20Pt_def (D x t : ℝ) :
    u20Pt D x t =
      -(Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (32 * D ^ 2) *
          Real.sin x +
        3 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
          (96 * D ^ 2) * Real.sin (3 * x) := rfl
@[simp] theorem u20Pt_apply (D x t : ℝ) :
    u20Pt D x t =
      -(Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (32 * D ^ 2) *
          Real.sin x +
        3 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
          (96 * D ^ 2) * Real.sin (3 * x) := rfl

/-- Second-order in $\beta^2$ perturbation term $u_{0,2}(x,t)$. -/
noncomputable def u02Pt (D x t : ℝ) : ℝ :=
  -4 * (Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (32 * D ^ 2) *
      Real.sin x -
    4 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
      (96 * D ^ 2) * Real.sin (3 * x)
theorem u02Pt_def (D x t : ℝ) :
    u02Pt D x t =
      -4 * (Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (32 * D ^ 2) *
          Real.sin x -
        4 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
          (96 * D ^ 2) * Real.sin (3 * x) := rfl
@[simp] theorem u02Pt_apply (D x t : ℝ) :
    u02Pt D x t =
      -4 * (Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (32 * D ^ 2) *
          Real.sin x -
        4 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
          (96 * D ^ 2) * Real.sin (3 * x) := rfl

/-- Mixed second-order in $\alpha\beta$ perturbation term $u_{1,1}(x,t)$. -/
noncomputable def u11Pt (D x t : ℝ) : ℝ :=
  (-(Real.exp (-D * t) + 2 * Real.exp (-3 * D * t) - 3 * Real.exp (-5 * D * t)) /
      (32 * D ^ 2) + Real.exp (-D * t) * t / (4 * D)) * Real.cos x +
    7 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
      (96 * D ^ 2) * Real.cos (3 * x)
theorem u11Pt_def (D x t : ℝ) :
    u11Pt D x t =
      (-(Real.exp (-D * t) + 2 * Real.exp (-3 * D * t) - 3 * Real.exp (-5 * D * t)) /
          (32 * D ^ 2) + Real.exp (-D * t) * t / (4 * D)) * Real.cos x +
        7 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
          (96 * D ^ 2) * Real.cos (3 * x) := rfl
@[simp] theorem u11Pt_apply (D x t : ℝ) :
    u11Pt D x t =
      (-(Real.exp (-D * t) + 2 * Real.exp (-3 * D * t) - 3 * Real.exp (-5 * D * t)) /
          (32 * D ^ 2) + Real.exp (-D * t) * t / (4 * D)) * Real.cos x +
        7 * (1 - Real.exp (-2 * D * t)) ^ 2 * (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
          (96 * D ^ 2) * Real.cos (3 * x) := rfl

/-- Second-order perturbation theory approximant $u_{\mathrm{PT}}^{(2)}(x,t)$ (eq. 765). -/
noncomputable def uPtTwo (D α β x t : ℝ) : ℝ :=
  u00Pt D x t + α * u10Pt D x t + α ^ 2 * u20Pt D x t +
    β * u01Pt D x t + β ^ 2 * u02Pt D x t + α * β * u11Pt D x t
theorem uPtTwo_def (D α β x t : ℝ) :
    uPtTwo D α β x t = u00Pt D x t + α * u10Pt D x t + α ^ 2 * u20Pt D x t +
      β * u01Pt D x t + β ^ 2 * u02Pt D x t + α * β * u11Pt D x t := rfl
@[simp] theorem uPtTwo_apply (D α β x t : ℝ) :
    uPtTwo D α β x t = u00Pt D x t + α * u10Pt D x t + α ^ 2 * u20Pt D x t +
      β * u01Pt D x t + β ^ 2 * u02Pt D x t + α * β * u11Pt D x t := rfl

/-- Initial conditions for the perturbation hierarchy: $u_{0,0}(x,0) = \sin x$ and all
higher-order terms vanish at $t = 0$. -/
theorem uPt_at_zero (D x : ℝ) :
    u00Pt D x 0 = Real.sin x ∧ u10Pt D x 0 = 0 ∧ u01Pt D x 0 = 0 ∧
      u20Pt D x 0 = 0 ∧ u02Pt D x 0 = 0 ∧ u11Pt D x 0 = 0 := by
  simp only [u00Pt_apply, u10Pt_apply, u01Pt_apply, u20Pt_apply, u02Pt_apply, u11Pt_apply,
    mul_zero, Real.exp_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Initial condition $u_{\mathrm{PT}}^{(2)}(x,0) = \sin x$. -/
theorem uPtTwo_zero (D α β x : ℝ) : uPtTwo D α β x 0 = Real.sin x := by
  rw [uPtTwo_apply, (uPt_at_zero D x).1, (uPt_at_zero D x).2.1, (uPt_at_zero D x).2.2.1,
    (uPt_at_zero D x).2.2.2.1, (uPt_at_zero D x).2.2.2.2.1, (uPt_at_zero D x).2.2.2.2.2]
  ring

/-- Coincidence of the first BLUES approximant $u^{(1)}$ and first-order perturbation theory
$u_{0,0} + \alpha u_{1,0} + \beta u_{0,1}$ (line `761`). -/
theorem periodicBluesOne_eq_uPtOne (D α β x t : ℝ) :
    periodicBluesOne D α β x t = u00Pt D x t + α * u10Pt D x t + β * u01Pt D x t := by
  rw [periodicBluesOne_apply, u00Pt_apply, u10Pt_apply, u01Pt_apply]
  have he : Real.exp (-2 * D * t) * Real.exp (2 * D * t) = 1 := by
    rw [← Real.exp_add]; simp
  have he4 : Real.exp (-4 * D * t) = Real.exp (-2 * D * t) * Real.exp (-2 * D * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he4]
  calc Real.exp (-D * t) * Real.sin x +
        Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D) *
          (α * Real.sin (2 * x) + β * Real.cos (2 * x) + β * Real.exp (2 * D * t))
      = Real.exp (-D * t) * Real.sin x +
          α * (-(Real.exp (-2 * D * t) - Real.exp (-2 * D * t) * Real.exp (-2 * D * t)) /
            (4 * D) * Real.sin (2 * x)) +
          β * (-(1 - Real.exp (-2 * D * t)) / (4 * D) *
              (Real.exp (-2 * D * t) * Real.exp (2 * D * t)) -
            (Real.exp (-2 * D * t) - Real.exp (-2 * D * t) * Real.exp (-2 * D * t)) /
              (4 * D) * Real.cos (2 * x)) := by ring
    _ = _ := by rw [he, mul_one]

private lemma linearHeatOp_mode_cos (D : ℝ) (p : ℕ) (f f' : ℝ → ℝ) (x t : ℝ)
    (hf : HasDerivAt f (f' t) t) :
    linearHeatOp D (fun z s ↦ f s * Real.cos ((p : ℝ) * z)) x t =
      (f' t + (p : ℝ) ^ 2 * D * f t) * Real.cos ((p : ℝ) * x) := by
  rw [linearHeatOp_apply, (hf.mul_const (Real.cos ((p : ℝ) * x))).deriv,
    show (fun y ↦ deriv (fun z ↦ f t * Real.cos ((p : ℝ) * z)) y) =
      fun y ↦ f t * (-(p : ℝ) * Real.sin ((p : ℝ) * y)) by
      ext y; exact ((hasDerivAt_cos_mul (p : ℝ) y).const_mul (f t)).deriv,
    (((hasDerivAt_sin_mul (p : ℝ) x).const_mul (-(p : ℝ))).const_mul (f t)).deriv]; ring

private lemma linearHeatOp_mode_sin (D : ℝ) (p : ℕ) (f f' : ℝ → ℝ) (x t : ℝ)
    (hf : HasDerivAt f (f' t) t) :
    linearHeatOp D (fun z s ↦ f s * Real.sin ((p : ℝ) * z)) x t =
      (f' t + (p : ℝ) ^ 2 * D * f t) * Real.sin ((p : ℝ) * x) := by
  rw [linearHeatOp_apply, (hf.mul_const (Real.sin ((p : ℝ) * x))).deriv,
    show (fun y ↦ deriv (fun z ↦ f t * Real.sin ((p : ℝ) * z)) y) =
      fun y ↦ f t * ((p : ℝ) * Real.cos ((p : ℝ) * y)) by
      ext y; exact ((hasDerivAt_sin_mul (p : ℝ) y).const_mul (f t)).deriv,
    (((hasDerivAt_cos_mul (p : ℝ) x).const_mul (p : ℝ)).const_mul (f t)).deriv]; ring

private lemma linearHeatOp_add {D : ℝ} {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t) (hv : DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hux : Differentiable ℝ (fun z ↦ u z t)) (hvx : Differentiable ℝ (fun z ↦ v z t))
    (hux' : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hvx' : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ v z t) y) x) :
    linearHeatOp D (fun z s ↦ u z s + v z s) x t =
      linearHeatOp D u x t + linearHeatOp D v x t := by
  rw [linearHeatOp_apply, linearHeatOp_apply, linearHeatOp_apply, deriv_fun_add hu hv,
    show (fun y ↦ deriv (fun z ↦ u z t + v z t) y) =
      fun y ↦ deriv (fun z ↦ u z t) y + deriv (fun z ↦ v z t) y by
      ext y; exact deriv_fun_add (hux y) (hvx y),
    deriv_fun_add hux' hvx']; ring

private lemma linearHeatOp_two_sin (D : ℝ) (p1 p2 : ℕ) (f1 f1' f2 f2' : ℝ → ℝ) (x t : ℝ)
    (hf1 : HasDerivAt f1 (f1' t) t) (hf2 : HasDerivAt f2 (f2' t) t) :
    linearHeatOp D (fun z s ↦ f1 s * Real.sin ((p1 : ℝ) * z) +
        f2 s * Real.sin ((p2 : ℝ) * z)) x t =
      (f1' t + (p1 : ℝ) ^ 2 * D * f1 t) * Real.sin ((p1 : ℝ) * x) +
      (f2' t + (p2 : ℝ) ^ 2 * D * f2 t) * Real.sin ((p2 : ℝ) * x) := by
  have hd (p : ℕ) (c : ℝ) : (fun y ↦ deriv (fun z ↦ c * Real.sin ((p : ℝ) * z)) y) =
      fun y ↦ c * ((p : ℝ) * Real.cos ((p : ℝ) * y)) := by
    ext y; exact ((hasDerivAt_sin_mul (p : ℝ) y).const_mul c).deriv
  rw [linearHeatOp_add (hf1.differentiableAt.mul_const _) (hf2.differentiableAt.mul_const _)
      (by fun_prop) (by fun_prop) (by rw [hd]; fun_prop) (by rw [hd]; fun_prop),
    linearHeatOp_mode_sin D p1 f1 f1' x t hf1, linearHeatOp_mode_sin D p2 f2 f2' x t hf2]

private lemma linearHeatOp_two_cos (D : ℝ) (p1 p2 : ℕ) (f1 f1' f2 f2' : ℝ → ℝ) (x t : ℝ)
    (hf1 : HasDerivAt f1 (f1' t) t) (hf2 : HasDerivAt f2 (f2' t) t) :
    linearHeatOp D (fun z s ↦ f1 s * Real.cos ((p1 : ℝ) * z) +
        f2 s * Real.cos ((p2 : ℝ) * z)) x t =
      (f1' t + (p1 : ℝ) ^ 2 * D * f1 t) * Real.cos ((p1 : ℝ) * x) +
      (f2' t + (p2 : ℝ) ^ 2 * D * f2 t) * Real.cos ((p2 : ℝ) * x) := by
  have hd (p : ℕ) (c : ℝ) : (fun y ↦ deriv (fun z ↦ c * Real.cos ((p : ℝ) * z)) y) =
      fun y ↦ c * (-(p : ℝ) * Real.sin ((p : ℝ) * y)) := by
    ext y; exact ((hasDerivAt_cos_mul (p : ℝ) y).const_mul c).deriv
  rw [linearHeatOp_add (hf1.differentiableAt.mul_const _) (hf2.differentiableAt.mul_const _)
      (by fun_prop) (by fun_prop) (by rw [hd]; fun_prop) (by rw [hd]; fun_prop),
    linearHeatOp_mode_cos D p1 f1 f1' x t hf1, linearHeatOp_mode_cos D p2 f2 f2' x t hf2]

private lemma hasDerivAt_exp3_D (c1 k1 c2 k2 c3 k3 D t : ℝ) :
    HasDerivAt (fun s ↦ c1 * Real.exp (-k1 * D * s) +
        c2 * Real.exp (-k2 * D * s) + c3 * Real.exp (-k3 * D * s))
      (c1 * (-k1 * D * Real.exp (-k1 * D * t)) +
        c2 * (-k2 * D * Real.exp (-k2 * D * t)) + c3 * (-k3 * D * Real.exp (-k3 * D * t))) t :=
  (((hasDerivAt_exp_neg_D k1 D t).const_mul c1).add
    ((hasDerivAt_exp_neg_D k2 D t).const_mul c2)).add ((hasDerivAt_exp_neg_D k3 D t).const_mul c3)

private lemma deriv_u00Pt_x (D x t : ℝ) :
    deriv (fun z ↦ u00Pt D z t) x = Real.exp (-D * t) * Real.cos x := by
  simp_rw [u00Pt_apply]
  exact ((Real.hasDerivAt_sin x).const_mul (Real.exp (-D * t))).deriv

private lemma deriv_u10Pt_x (D x t : ℝ) :
    deriv (fun z ↦ u10Pt D z t) x =
      -(Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * (2 * Real.cos (2 * x)) := by
  simp_rw [u10Pt_apply]
  exact ((hasDerivAt_sin_mul 2 x).const_mul
    (-(Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D))).deriv

private lemma deriv_u01Pt_x (D x t : ℝ) :
    deriv (fun z ↦ u01Pt D z t) x =
      -(Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * (-2 * Real.sin (2 * x)) := by
  have hd : HasDerivAt
      (fun z ↦ -((1 - Real.exp (-2 * D * t)) / (4 * D) +
        (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * Real.cos (2 * z)))
      (-((Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * (-2 * Real.sin (2 * x)))) x :=
    (((hasDerivAt_cos_mul 2 x).const_mul
      ((Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D))).const_add
      ((1 - Real.exp (-2 * D * t)) / (4 * D))).neg
  rw [show (fun z ↦ u01Pt D z t) = fun z ↦ -((1 - Real.exp (-2 * D * t)) / (4 * D) +
      (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) * Real.cos (2 * z)) by
      ext z; rw [u01Pt_apply]; ring,
    hd.deriv]; ring

private lemma linearHeatOp_pt2_sin {D : ℝ} (hD : D ≠ 0) (c1 c3 x t : ℝ) :
    linearHeatOp D (fun z s ↦
      c1 * (Real.exp (-D * s) - 2 * Real.exp (-3 * D * s) + Real.exp (-5 * D * s)) /
          (32 * D ^ 2) * Real.sin z +
        c3 * (1 - Real.exp (-2 * D * s)) ^ 2 *
          (2 * Real.exp (-3 * D * s) + Real.exp (-5 * D * s)) / (96 * D ^ 2) *
          Real.sin (3 * z)) x t =
      (c1 * (Real.exp (-3 * D * t) - Real.exp (-5 * D * t)) / (8 * D) * Real.sin x +
        c3 * (Real.exp (-3 * D * t) - Real.exp (-5 * D * t)) / (8 * D) * Real.sin (3 * x)) := by
  let f1 : ℝ → ℝ := fun s ↦ c1 * (1 * Real.exp (-1 * D * s) + (-2) * Real.exp (-3 * D * s) +
    1 * Real.exp (-5 * D * s)) / (32 * D ^ 2)
  let f1' : ℝ → ℝ := fun s ↦ c1 * (1 * (-1 * D * Real.exp (-1 * D * s)) +
    (-2) * (-3 * D * Real.exp (-3 * D * s)) + 1 * (-5 * D * Real.exp (-5 * D * s))) / (32 * D ^ 2)
  let f3 : ℝ → ℝ := fun s ↦ c3 * (2 * Real.exp (-3 * D * s) + (-3) * Real.exp (-5 * D * s) +
    1 * Real.exp (-9 * D * s)) / (96 * D ^ 2)
  let f3' : ℝ → ℝ := fun s ↦ c3 * (2 * (-3 * D * Real.exp (-3 * D * s)) +
    (-3) * (-5 * D * Real.exp (-5 * D * s)) + 1 * (-9 * D * Real.exp (-9 * D * s))) / (96 * D ^ 2)
  rw [show (fun z s ↦ c1 * (Real.exp (-D * s) - 2 * Real.exp (-3 * D * s) + Real.exp (-5 * D * s)) /
      (32 * D ^ 2) * Real.sin z + c3 * (1 - Real.exp (-2 * D * s)) ^ 2 *
      (2 * Real.exp (-3 * D * s) + Real.exp (-5 * D * s)) / (96 * D ^ 2) * Real.sin (3 * z)) =
      fun z s ↦ f1 s * Real.sin ((1 : ℕ) * z) + f3 s * Real.sin ((3 : ℕ) * z) by
      ext z s; simp only [f1, f3, Nat.cast_one, one_mul, Nat.cast_ofNat]
      rw [show -1 * D * s = -D * s by ring, exp_neg_two_D, exp_neg_three_D, exp_neg_five_D,
        exp_neg_nine_D]; field_simp; ring,
    linearHeatOp_two_sin D 1 3 f1 f1' f3 f3' x t
      (((hasDerivAt_exp3_D 1 1 (-2) 3 1 5 D t).const_mul c1).div_const _)
      (((hasDerivAt_exp3_D 2 3 (-3) 5 1 9 D t).const_mul c3).div_const _)]
  dsimp only [f1, f1', f3, f3']; push_cast; rw [show -1 * D * t = -D * t by ring]; field_simp; ring

/-- Zeroth-order perturbation term $u_{0,0}$ solves $\mathcal{L}_{t,x} u_{0,0} = 0$. -/
theorem linearHeatOp_u00Pt (D x t : ℝ) : linearHeatOp D (u00Pt D) x t = 0 := by
  rw [show u00Pt D = fun z s ↦ Real.exp (-D * s) * Real.sin ((1 : ℕ) * z) by
    ext z s; simp [u00Pt_apply]]
  rw [linearHeatOp_mode_sin D 1 (fun s ↦ Real.exp (-D * s))
    (fun s ↦ -D * Real.exp (-D * s)) x t (hasDerivAt_exp_mul (-D) t)]
  simp

/-- First-order term $u_{1,0}$ solves $\mathcal{L}_{t,x} u_{1,0} = -u_{0,0}\partial_x u_{0,0}$. -/
theorem linearHeatOp_u10Pt {D : ℝ} (hD : D ≠ 0) (x t : ℝ) :
    linearHeatOp D (u10Pt D) x t = -u00Pt D x t * deriv (fun z ↦ u00Pt D z t) x := by
  let f : ℝ → ℝ := fun s ↦ -(Real.exp (-2 * D * s) - Real.exp (-4 * D * s)) / (4 * D)
  let f' : ℝ → ℝ :=
    fun s ↦ -(-2 * D * Real.exp (-2 * D * s) - -4 * D * Real.exp (-4 * D * s)) / (4 * D)
  rw [show u10Pt D = fun z s ↦ f s * Real.sin ((2 : ℕ) * z) by ext z s; rw [u10Pt_apply]; rfl,
    linearHeatOp_mode_sin D 2 f f' x t
      (((hasDerivAt_exp_neg_D 2 D t).sub (hasDerivAt_exp_neg_D 4 D t)).neg.div_const (4 * D)),
    deriv_u00Pt_x, u00Pt_apply]
  dsimp only [f, f']; push_cast; rw [Real.sin_two_mul x, exp_neg_two_D]; field_simp; ring

/-- First-order term $u_{0,1}$ solves $\mathcal{L}_{t,x} u_{0,1} = -(\partial_x u_{0,0})^2$. -/
theorem linearHeatOp_u01Pt {D : ℝ} (hD : D ≠ 0) (x t : ℝ) :
    linearHeatOp D (u01Pt D) x t = -(deriv (fun z ↦ u00Pt D z t) x) ^ 2 := by
  let f0 : ℝ → ℝ := fun s ↦ -(1 - Real.exp (-2 * D * s)) / (4 * D)
  let f0' : ℝ → ℝ := fun s ↦ -(0 - -2 * D * Real.exp (-2 * D * s)) / (4 * D)
  let f2 : ℝ → ℝ := fun s ↦ -(Real.exp (-2 * D * s) - Real.exp (-4 * D * s)) / (4 * D)
  let f2' : ℝ → ℝ :=
    fun s ↦ -(-2 * D * Real.exp (-2 * D * s) - -4 * D * Real.exp (-4 * D * s)) / (4 * D)
  rw [show u01Pt D = fun z s ↦ f0 s * Real.cos ((0 : ℕ) * z) + f2 s * Real.cos ((2 : ℕ) * z) by
      ext z s; rw [u01Pt_apply]; dsimp only [f0, f2]; simp only [Nat.cast_zero, zero_mul,
        Real.cos_zero, mul_one, Nat.cast_ofNat]; ring,
    linearHeatOp_two_cos D 0 2 f0 f0' f2 f2' x t
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_exp_neg_D 2 D t)).neg.div_const (4 * D))
      (((hasDerivAt_exp_neg_D 2 D t).sub (hasDerivAt_exp_neg_D 4 D t)).neg.div_const (4 * D)),
    deriv_u00Pt_x]
  dsimp only [f0, f0', f2, f2']; push_cast
  simp only [zero_mul, Real.cos_zero, mul_one, Real.cos_two_mul x, exp_neg_two_D]; field_simp; ring

/-- Second-order term $u_{2,0}$ solves
$\mathcal{L}_{t,x} u_{2,0} = -(u_{0,0}\partial_x u_{1,0} + u_{1,0}\partial_x u_{0,0})$. -/
theorem linearHeatOp_u20Pt {D : ℝ} (hD : D ≠ 0) (x t : ℝ) :
    linearHeatOp D (u20Pt D) x t =
      -(u00Pt D x t * deriv (fun z ↦ u10Pt D z t) x +
        u10Pt D x t * deriv (fun z ↦ u00Pt D z t) x) := by
  rw [show u20Pt D = fun z s ↦ (-1) * (Real.exp (-D * s) - 2 * Real.exp (-3 * D * s) +
      Real.exp (-5 * D * s)) / (32 * D ^ 2) * Real.sin z + 3 * (1 - Real.exp (-2 * D * s)) ^ 2 *
      (2 * Real.exp (-3 * D * s) + Real.exp (-5 * D * s)) / (96 * D ^ 2) * Real.sin (3 * z) by
      ext z s; rw [u20Pt_apply]; ring,
    linearHeatOp_pt2_sin hD (-1) 3 x t, deriv_u00Pt_x, deriv_u10Pt_x, u00Pt_apply, u10Pt_apply]
  simp only [Real.sin_two_mul x, Real.cos_two_mul x, Real.sin_three_mul x]
  have hs2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq x)
  rw [exp_neg_two_D, exp_neg_three_D, exp_neg_four_D, exp_neg_five_D]
  field_simp; rw [show -(D * t) = -D * t by ring, hs2]; ring

/-- Second-order term $u_{0,2}$ solves
$\mathcal{L}_{t,x} u_{0,2} = -2\partial_x u_{0,0}\,\partial_x u_{0,1}$. -/
theorem linearHeatOp_u02Pt {D : ℝ} (hD : D ≠ 0) (x t : ℝ) :
    linearHeatOp D (u02Pt D) x t =
      -2 * deriv (fun z ↦ u00Pt D z t) x * deriv (fun z ↦ u01Pt D z t) x := by
  rw [show u02Pt D = fun z s ↦ (-4) * (Real.exp (-D * s) - 2 * Real.exp (-3 * D * s) +
      Real.exp (-5 * D * s)) / (32 * D ^ 2) * Real.sin z + (-4) * (1 - Real.exp (-2 * D * s)) ^ 2 *
      (2 * Real.exp (-3 * D * s) + Real.exp (-5 * D * s)) / (96 * D ^ 2) * Real.sin (3 * z) by
      ext z s; rw [u02Pt_apply]; ring,
    linearHeatOp_pt2_sin hD (-4) (-4) x t, deriv_u00Pt_x, deriv_u01Pt_x]
  simp only [Real.sin_two_mul x, Real.sin_three_mul x]
  have hc2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq x)
  rw [exp_neg_two_D, exp_neg_three_D, exp_neg_four_D, exp_neg_five_D]
  field_simp; rw [show -(D * t) = -D * t by ring, hc2]; ring

/-- Mixed second-order term $u_{1,1}$ solves
$\mathcal{L}_{t,x} u_{1,1} = -(u_{0,0}\partial_x u_{0,1} + u_{0,1}\partial_x u_{0,0})
- 2\partial_x u_{0,0}\,\partial_x u_{1,0}$. -/
theorem linearHeatOp_u11Pt {D : ℝ} (hD : D ≠ 0) (x t : ℝ) :
    linearHeatOp D (u11Pt D) x t =
      -(u00Pt D x t * deriv (fun z ↦ u01Pt D z t) x +
        u01Pt D x t * deriv (fun z ↦ u00Pt D z t) x) -
        2 * deriv (fun z ↦ u00Pt D z t) x * deriv (fun z ↦ u10Pt D z t) x := by
  let h1 : ℝ → ℝ := fun s ↦ (1 * Real.exp (-1 * D * s) + 2 * Real.exp (-3 * D * s) +
    (-3) * Real.exp (-5 * D * s)) / (-32 * D ^ 2) + Real.exp (-D * s) * s / (4 * D)
  let h1' : ℝ → ℝ := fun s ↦ (1 * (-1 * D * Real.exp (-1 * D * s)) +
    2 * (-3 * D * Real.exp (-3 * D * s)) + (-3) * (-5 * D * Real.exp (-5 * D * s))) /
    (-32 * D ^ 2) + ((-D * s + 1) * Real.exp (-D * s)) / (4 * D)
  let h3 : ℝ → ℝ := fun s ↦ 7 * (2 * Real.exp (-3 * D * s) + (-3) * Real.exp (-5 * D * s) +
    1 * Real.exp (-9 * D * s)) / (96 * D ^ 2)
  let h3' : ℝ → ℝ := fun s ↦ 7 * (2 * (-3 * D * Real.exp (-3 * D * s)) +
    (-3) * (-5 * D * Real.exp (-5 * D * s)) + 1 * (-9 * D * Real.exp (-9 * D * s))) / (96 * D ^ 2)
  rw [show u11Pt D = fun z s ↦ h1 s * Real.cos ((1 : ℕ) * z) + h3 s * Real.cos ((3 : ℕ) * z) by
      ext z s; rw [u11Pt_apply]; dsimp only [h1, h3]
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
      rw [show -1 * D * s = -D * s by ring, exp_neg_two_D, exp_neg_three_D, exp_neg_five_D,
        exp_neg_nine_D]; field_simp; ring,
    linearHeatOp_two_cos D 1 3 h1 h1' h3 h3' x t
      (((hasDerivAt_exp3_D 1 1 2 3 (-3) 5 D t).div_const _).add
        ((hasDerivAt_exp_neg_D_mul_id D t).div_const _))
      (((hasDerivAt_exp3_D 2 3 (-3) 5 1 9 D t).const_mul 7).div_const _),
    deriv_u00Pt_x, deriv_u10Pt_x, deriv_u01Pt_x, u00Pt_apply, u01Pt_apply]
  dsimp only [h1, h1', h3, h3']; push_cast
  simp only [one_mul, Real.sin_two_mul x, Real.cos_two_mul x, Real.cos_three_mul x]
  have hs2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq x)
  rw [show -1 * D * t = -D * t by ring,
    exp_neg_two_D, exp_neg_three_D, exp_neg_four_D, exp_neg_five_D, exp_neg_nine_D]
  field_simp; rw [show -(D * t) = -D * t by ring, hs2]; ring

/-- Second-order perturbation cosine Fourier coefficient $a_0^{\mathrm{PT}}(t)$ (eq. 915). -/
noncomputable def a0Pt (D β t : ℝ) : ℝ := -β * (1 - Real.exp (-2 * D * t)) / (2 * D)
theorem a0Pt_def (D β t : ℝ) : a0Pt D β t = -β * (1 - Real.exp (-2 * D * t)) / (2 * D) := rfl
@[simp] theorem a0Pt_apply (D β t : ℝ) :
    a0Pt D β t = -β * (1 - Real.exp (-2 * D * t)) / (2 * D) := rfl

/-- Second-order perturbation cosine coefficient $a_1^{\mathrm{PT}}(t)$ from exact heat
damping. -/
noncomputable def a1Pt (D α β t : ℝ) : ℝ := a1Blues D α β t
theorem a1Pt_def (D α β t : ℝ) : a1Pt D α β t = a1Blues D α β t := rfl
@[simp] theorem a1Pt_apply (D α β t : ℝ) : a1Pt D α β t = a1Blues D α β t := rfl

/-- Second-order perturbation cosine Fourier coefficient $a_2^{\mathrm{PT}}(t)$ (eq. 931). -/
noncomputable def a2Pt (D β t : ℝ) : ℝ :=
  -β * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D)
theorem a2Pt_def (D β t : ℝ) :
    a2Pt D β t = -β * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) := rfl
@[simp] theorem a2Pt_apply (D β t : ℝ) :
    a2Pt D β t = -β * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) := rfl

/-- Second-order perturbation cosine coefficient $a_3^{\mathrm{PT}}(t)$ from exact heat
damping. -/
noncomputable def a3Pt (D α β t : ℝ) : ℝ := a3Blues D α β t
theorem a3Pt_def (D α β t : ℝ) : a3Pt D α β t = a3Blues D α β t := rfl
@[simp] theorem a3Pt_apply (D α β t : ℝ) : a3Pt D α β t = a3Blues D α β t := rfl

/-- Second-order perturbation sine Fourier coefficient $b_0^{\mathrm{PT}}(t) = 0$. -/
def b0Pt : ℝ := 0
theorem b0Pt_def : b0Pt = 0 := rfl
@[simp] theorem b0Pt_apply : b0Pt = 0 := rfl

/-- Second-order perturbation sine Fourier coefficient $b_1^{\mathrm{PT}}(t)$ (eq. 955). -/
noncomputable def b1Pt (D α β t : ℝ) : ℝ := b1Blues D α β t
theorem b1Pt_def (D α β t : ℝ) : b1Pt D α β t = b1Blues D α β t := rfl
@[simp] theorem b1Pt_apply (D α β t : ℝ) : b1Pt D α β t = b1Blues D α β t := rfl

/-- Second-order perturbation sine Fourier coefficient $b_2^{\mathrm{PT}}(t)$ (eq. 963). -/
noncomputable def b2Pt (D α t : ℝ) : ℝ :=
  -α * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D)
theorem b2Pt_def (D α t : ℝ) :
    b2Pt D α t = -α * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) := rfl
@[simp] theorem b2Pt_apply (D α t : ℝ) :
    b2Pt D α t = -α * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) := rfl

/-- Second-order perturbation sine coefficient $b_3^{\mathrm{PT}}(t)$ from exact heat
damping. -/
noncomputable def b3Pt (D α β t : ℝ) : ℝ := b3Blues D α β t
theorem b3Pt_def (D α β t : ℝ) : b3Pt D α β t = b3Blues D α β t := rfl
@[simp] theorem b3Pt_apply (D α β t : ℝ) : b3Pt D α β t = b3Blues D α β t := rfl

/-- Exact agreement $a_1^{\mathrm{PT}}(t) = a_1^{\mathrm{BLUES}}(t)$ under exact heat damping. -/
theorem a1Pt_eq_a1Blues (D α β t : ℝ) : a1Pt D α β t = a1Blues D α β t := rfl
/-- Exact agreement $b_1^{\mathrm{PT}}(t) = b_1^{\mathrm{BLUES}}(t)$ (eqs. 951, 955). -/
theorem b1Pt_eq_b1Blues (D α β t : ℝ) : b1Pt D α β t = b1Blues D α β t := rfl
/-- Exact agreement $a_3^{\mathrm{PT}}(t) = a_3^{\mathrm{BLUES}}(t)$ under exact heat damping. -/
theorem a3Pt_eq_a3Blues (D α β t : ℝ) : a3Pt D α β t = a3Blues D α β t := rfl
/-- Exact agreement $b_3^{\mathrm{PT}}(t) = b_3^{\mathrm{BLUES}}(t)$ under exact heat damping. -/
theorem b3Pt_eq_b3Blues (D α β t : ℝ) : b3Pt D α β t = b3Blues D α β t := rfl

/-- Fourier harmonic expansion of $u_{\mathrm{PT}}^{(2)}(x,t)$ up to the third harmonic. -/
theorem uPtTwo_eq_trig (D α β x t : ℝ) :
    uPtTwo D α β x t =
      a0Pt D β t / 2 +
        (a1Pt D α β t * Real.cos x + b1Pt D α β t * Real.sin x) +
        (a2Pt D β t * Real.cos (2 * x) + b2Pt D α t * Real.sin (2 * x)) +
        (a3Pt D α β t * Real.cos (3 * x) + b3Pt D α β t * Real.sin (3 * x)) := by
  rw [uPtTwo_apply, u00Pt_apply, u10Pt_apply, u01Pt_apply, u20Pt_apply, u02Pt_apply, u11Pt_apply,
    a0Pt_apply, a1Pt_apply, a1Blues_apply, a2Pt_apply, a3Pt_apply, a3Blues_apply,
    b1Pt_apply, b1Blues_apply, b2Pt_apply, b3Pt_apply, b3Blues_apply]
  ring

private lemma uPtTwo_eq_trigPoly4 (D α β x t : ℝ) :
    uPtTwo D α β x t =
      trigPoly4 (a0Pt D β t / 2)
        (a1Pt D α β t) (b1Pt D α β t) (a2Pt D β t) (b2Pt D α t)
        (a3Pt D α β t) (b3Pt D α β t) 0 0 x := by
  rw [uPtTwo_eq_trig]; simp only [trigPoly4, zero_mul, add_zero]; ring

/-- Cosine Fourier coefficient extraction $a_p^{\mathrm{PT}}(t)$ for $u_{\mathrm{PT}}^{(2)}$. -/
theorem fourierCosCoeff_uPtTwo_nat (D α β t : ℝ) (p : ℕ) :
    fourierCosCoeff p (uPtTwo D α β) t =
      (if p = 0 then a0Pt D β t else 0) + (if p = 1 then a1Pt D α β t else 0) +
      (if p = 2 then a2Pt D β t else 0) + (if p = 3 then a3Pt D α β t else 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [fourierCosCoeff_apply]; simp_rw [uPtTwo_eq_trigPoly4]
  rw [integral_trigPoly4_mul_cos]; split_ifs <;> simp <;> field_simp

/-- Sine Fourier coefficient extraction $b_p^{\mathrm{PT}}(t)$ for $u_{\mathrm{PT}}^{(2)}$. -/
theorem fourierSinCoeff_uPtTwo_nat (D α β t : ℝ) (p : ℕ) :
    fourierSinCoeff p (uPtTwo D α β) t =
      (if p = 1 then b1Pt D α β t else 0) + (if p = 2 then b2Pt D α t else 0) +
      (if p = 3 then b3Pt D α β t else 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [fourierSinCoeff_apply]; simp_rw [uPtTwo_eq_trigPoly4]
  rw [integral_trigPoly4_mul_sin]; split_ifs <;> simp <;> field_simp

/-- Long-time limit $a_0^{\mathrm{PT}}(t) \to -\beta/(2D)$ for $D > 0$. -/
theorem tendsto_a0Pt_atTop {D : ℝ} (hD : 0 < D) (β : ℝ) :
    Tendsto (fun t ↦ a0Pt D β t) atTop (𝓝 (-β / (2 * D))) := by
  convert (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_exp_neg_D_mul hD 2 (by norm_num))).const_mul (-β)).div_const (2 * D) using 1
  · ext t; rw [a0Pt_apply]
  · congr 1; ring

/-- Long-time decay $a_1^{\mathrm{PT}}(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_a1Pt_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ a1Pt D α β t) atTop (𝓝 0) :=
  tendsto_a1Blues_atTop hD α β

/-- Long-time decay $a_2^{\mathrm{PT}}(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_a2Pt_atTop {D : ℝ} (hD : 0 < D) (β : ℝ) :
    Tendsto (fun t ↦ a2Pt D β t) atTop (𝓝 0) := by
  convert (((tendsto_exp_neg_D_mul hD 2 (by norm_num)).sub
    (tendsto_exp_neg_D_mul hD 4 (by norm_num))).const_mul (-β)).div_const (4 * D) using 1
  · ext t; rw [a2Pt_apply]
  · simp

/-- Long-time decay $a_3^{\mathrm{PT}}(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_a3Pt_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ a3Pt D α β t) atTop (𝓝 0) :=
  tendsto_a3Blues_atTop hD α β

/-- Long-time decay $b_1^{\mathrm{PT}}(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_b1Pt_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ b1Pt D α β t) atTop (𝓝 0) :=
  tendsto_b1Blues_atTop hD α β

/-- Long-time decay $b_2^{\mathrm{PT}}(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_b2Pt_atTop {D : ℝ} (hD : 0 < D) (α : ℝ) :
    Tendsto (fun t ↦ b2Pt D α t) atTop (𝓝 0) := by
  convert (((tendsto_exp_neg_D_mul hD 2 (by norm_num)).sub
    (tendsto_exp_neg_D_mul hD 4 (by norm_num))).const_mul (-α)).div_const (4 * D) using 1
  · ext t; rw [b2Pt_apply]
  · simp

/-- Long-time decay $b_3^{\mathrm{PT}}(t) \to 0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_b3Pt_atTop {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ b3Pt D α β t) atTop (𝓝 0) :=
  tendsto_b3Blues_atTop hD α β

/-- Every positive harmonic $c_p(t)$ ($p \ge 1$) of $u^{(2)}$ decays to $0$ as $t \to \infty$
for $D > 0$ (line `813`). -/
theorem tendsto_fourierComplexCoeff_periodicBluesTwo_of_pos {D : ℝ} (hD : 0 < D) (α β : ℝ)
    {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun t ↦ fourierComplexCoeff (p : ℤ) (periodicBluesTwo D α β) t) atTop (𝓝 (0 : ℂ)) := by
  have heq : (fun t ↦ fourierComplexCoeff (p : ℤ) (periodicBluesTwo D α β) t) =
      fun t ↦ (((fourierCosCoeff p (periodicBluesTwo D α β) t : ℝ) : ℂ) -
        Complex.I * ((fourierSinCoeff p (periodicBluesTwo D α β) t : ℝ) : ℂ)) / 2 := by
    ext t
    exact fourierComplexCoeff_eq p _ t (Continuous.intervalIntegrable
      (by simp only [periodicBluesTwo_apply]; fun_prop) _ _)
  rw [heq]
  have hp0 : p ≠ 0 := by omega
  have hcos : Tendsto (fun t ↦ fourierCosCoeff p (periodicBluesTwo D α β) t) atTop (𝓝 0) := by
    simp only [fourierCosCoeff_periodicBluesTwo_nat, hp0, ↓reduceIte, zero_add]
    rcases eq_or_ne p 1 with rfl | h1
    · simpa using tendsto_a1Blues_atTop hD α β
    rcases eq_or_ne p 2 with rfl | h2
    · simpa using tendsto_a2Blues_atTop hD α β
    rcases eq_or_ne p 3 with rfl | h3
    · simpa using tendsto_a3Blues_atTop hD α β
    rcases eq_or_ne p 4 with rfl | h4
    · simpa using tendsto_a4Blues_atTop hD α β
    simp [h1, h2, h3, h4]
  have hsin : Tendsto (fun t ↦ fourierSinCoeff p (periodicBluesTwo D α β) t) atTop (𝓝 0) := by
    simp only [fourierSinCoeff_periodicBluesTwo_nat]
    rcases eq_or_ne p 1 with rfl | h1
    · simpa using tendsto_b1Blues_atTop hD α β
    rcases eq_or_ne p 2 with rfl | h2
    · simpa using tendsto_b2Blues_atTop hD α β
    rcases eq_or_ne p 3 with rfl | h3
    · simpa using tendsto_b3Blues_atTop hD α β
    rcases eq_or_ne p 4 with rfl | h4
    · simpa using tendsto_b4Blues_atTop hD α β
    simp [h1, h2, h3, h4]
  convert ((hcos.ofReal.sub (hsin.ofReal.const_mul Complex.I)).div_const (2 : ℂ)) using 1
  simp

/-- Every positive harmonic $c_p(t)$ ($p \ge 1$) of exact second-order perturbation theory
$u_{\mathrm{PT}}^{(2)}$ also decays to $0$ as $t \to \infty$ for $D > 0$. -/
theorem tendsto_fourierComplexCoeff_uPtTwo_of_pos {D : ℝ} (hD : 0 < D) (α β : ℝ)
    {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun t ↦ fourierComplexCoeff (p : ℤ) (uPtTwo D α β) t) atTop (𝓝 (0 : ℂ)) := by
  have heq : (fun t ↦ fourierComplexCoeff (p : ℤ) (uPtTwo D α β) t) =
      fun t ↦ (((fourierCosCoeff p (uPtTwo D α β) t : ℝ) : ℂ) -
        Complex.I * ((fourierSinCoeff p (uPtTwo D α β) t : ℝ) : ℂ)) / 2 := by
    ext t
    exact fourierComplexCoeff_eq p _ t (Continuous.intervalIntegrable
      (by simp only [uPtTwo_eq_trig]; fun_prop) _ _)
  rw [heq]
  have hp0 : p ≠ 0 := by omega
  have hcos : Tendsto (fun t ↦ fourierCosCoeff p (uPtTwo D α β) t) atTop (𝓝 0) := by
    simp only [fourierCosCoeff_uPtTwo_nat, hp0, ↓reduceIte, zero_add]
    rcases eq_or_ne p 1 with rfl | h1
    · simpa using tendsto_a1Pt_atTop hD α β
    rcases eq_or_ne p 2 with rfl | h2
    · simpa using tendsto_a2Pt_atTop hD β
    rcases eq_or_ne p 3 with rfl | h3
    · simpa using tendsto_a3Pt_atTop hD α β
    simp [h1, h2, h3]
  have hsin : Tendsto (fun t ↦ fourierSinCoeff p (uPtTwo D α β) t) atTop (𝓝 0) := by
    simp only [fourierSinCoeff_uPtTwo_nat]
    rcases eq_or_ne p 1 with rfl | h1
    · simpa using tendsto_b1Pt_atTop hD α β
    rcases eq_or_ne p 2 with rfl | h2
    · simpa using tendsto_b2Pt_atTop hD α
    rcases eq_or_ne p 3 with rfl | h3
    · simpa using tendsto_b3Pt_atTop hD α β
    simp [h1, h2, h3]
  convert ((hcos.ofReal.sub (hsin.ofReal.const_mul Complex.I)).div_const (2 : ℂ)) using 1
  simp

/-- Zeroth Fourier mode of $u_{\mathrm{PT}}^{(2)}$ converges to $-\beta/(4D)$ as $t \to \infty$
for $D > 0$. -/
theorem tendsto_fourierComplexCoeff_uPtTwo_zero {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ fourierComplexCoeff 0 (uPtTwo D α β) t) atTop
      (𝓝 (((-β / (4 * D) : ℝ) : ℂ))) := by
  rw [show (fun t ↦ fourierComplexCoeff 0 (uPtTwo D α β) t) =
      fun t ↦ (((a0Pt D β t / 2 : ℝ) : ℂ)) by
      ext t; change fourierComplexCoeff ((0 : ℕ) : ℤ) (uPtTwo D α β) t = _
      rw [fourierComplexCoeff_eq 0 _ t (Continuous.intervalIntegrable
            (by simp only [uPtTwo_eq_trig]; fun_prop) _ _),
        fourierCosCoeff_uPtTwo_nat, fourierSinCoeff_uPtTwo_nat]
      simp]
  convert ((tendsto_a0Pt_atTop hD β).div_const 2).ofReal using 3; ring

end

end Papers.arxiv_2103_08356
