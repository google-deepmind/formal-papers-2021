module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Sharp lower bounds for moments
   of $\zeta'(\rho)$", arXiv:2106.03057, https://arxiv.org/abs/2106.03057. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03057.Defs
public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
import PaperLib.Analysis.CompactAbelianProjection.Weissler
import PaperLib.NumberTheory.ZetaDerivativeMoments.ZeroMeanValue
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Steinhaus Random-Model Expectations and Bessel $I_0$ Bounds (Proposition 3.6 Setup)

Builds Steinhaus random-model Dirichlet polynomials, Bessel $I_0$ bounds, finite-coordinate
block factorization on `TauCeti.haarProb (ℕ → Circle)`, Parseval moment bounds, and per-block
expectation estimates for Proposition 3.6 in Peng Gao's paper *Sharp lower bounds for moments
of $\zeta'(\rho)$* (`arXiv:2106.03057v1`, Subsection 3.10).
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology
open RiemannZeta.DerivativeMoments SteinhausMultiplicative

/-! ## Section 1: Random Block Polynomials on `ℕ → Circle` -/

private noncomputable abbrev μH : Measure (ℕ → Circle) := TauCeti.haarProb (ℕ → Circle)
private lemma haarInt {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup E] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)
private lemma haarIntN {E : Type*} [NormedAddCommGroup E] {f : (ℕ → Circle) → E}
    (hf : Continuous f) : Integrable f μH := haarInt μH hf
private lemma cont_circle_coe : Continuous fun w : Circle ↦ (w : ℂ) := continuous_subtype_val
private lemma cont_steinhaus (n : ℕ) :
    Continuous (fun x : ℕ → Circle ↦ (steinhausChar n x : ℂ)) :=
  (PontryaginDual.toContinuousMap (steinhausChar n)).continuous.congr
    (PontryaginDual.toContinuousMap_apply (steinhausChar n))
private lemma cont_primePowSum (P : Finset ℕ) (e : ℕ) (c : ℕ → ℂ) :
    Continuous (fun x : ℕ → Circle ↦ ∑ p ∈ P, c p * (steinhausChar (p ^ e) x : ℂ)) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (cont_steinhaus _)
private lemma cont_re_primePowSum (P : Finset ℕ) (e : ℕ) (c : ℕ → ℝ) :
    Continuous (fun x : ℕ → Circle ↦ ∑ p ∈ P, c p * (steinhausChar (p ^ e) x : ℂ).re) :=
  continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (Complex.continuous_re.comp (cont_steinhaus _))
/-- Random Steinhaus model for the smoothed dyadic prime/prime-square sum `G_{l, j}`. -/
noncomputable def randKirilaSum (Y : ℝ) (l j : ℕ) (T : ℝ) (x : ℕ → Circle) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊,
    ((kirilaWeight Y j T n / Real.sqrt n : ℝ) : ℂ) * (steinhausChar n x : ℂ)).re
/-- Definitional unfolding of `randKirilaSum`. -/
theorem randKirilaSum_def (Y : ℝ) (l j : ℕ) (T : ℝ) (x : ℕ → Circle) :
    randKirilaSum Y l j T x = (∑ n ∈ Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊
      ⌊T ^ kirilaAlpha l T⌋₊, ((kirilaWeight Y j T n / Real.sqrt n : ℝ) : ℂ) *
        (steinhausChar n x : ℂ)).re := by rfl
/-- At `l = 0`, `randKirilaSum Y 0 j T x = 0`. -/
@[simp, grind =] theorem randKirilaSum_zero_left (Y : ℝ) (j : ℕ) (T : ℝ) (x : ℕ → Circle) :
    randKirilaSum Y 0 j T x = 0 := by simp [randKirilaSum_def]
/-- Continuity of `randKirilaSum Y l j T` on `ℕ → Circle`. -/
theorem continuous_randKirilaSum (Y : ℝ) (l j : ℕ) (T : ℝ) :
    Continuous (randKirilaSum Y l j T) :=
  (Complex.continuous_re.comp <| continuous_finsetSum _ fun n _ ↦ continuous_const.mul
    (cont_steinhaus n)).congr fun x ↦ (randKirilaSum_def Y l j T x).symm
/-- Measurability of `randKirilaSum Y l j T` on `ℕ → Circle`. -/
theorem measurable_randKirilaSum (Y : ℝ) (l j : ℕ) (T : ℝ) :
    Measurable (randKirilaSum Y l j T) := (continuous_randKirilaSum Y l j T).measurable
/-- Random Steinhaus model for the dyadic prime polynomial `P_j`. -/
noncomputable def randPrimePoly (j : ℕ) (T : ℝ) (x : ℕ → Circle) : ℂ :=
  ∑ p ∈ primeBlock j T, ((1 / Real.sqrt p : ℝ) : ℂ) * (steinhausChar p x : ℂ)
/-- Definitional unfolding of `randPrimePoly`. -/
theorem randPrimePoly_def (j : ℕ) (T : ℝ) (x : ℕ → Circle) : randPrimePoly j T x =
    ∑ p ∈ primeBlock j T, ((1 / Real.sqrt p : ℝ) : ℂ) * (steinhausChar p x : ℂ) := by rfl
/-- At `j = 0`, `randPrimePoly 0 T x = 0`. -/
@[simp, grind =] theorem randPrimePoly_zero_left (T : ℝ) (x : ℕ → Circle) :
    randPrimePoly 0 T x = 0 := by simp [randPrimePoly_def]
/-- Continuity of `randPrimePoly j T` on `ℕ → Circle`. -/
theorem continuous_randPrimePoly (j : ℕ) (T : ℝ) : Continuous (randPrimePoly j T) :=
  (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (cont_steinhaus p)).congr
    fun x ↦ (randPrimePoly_def j T x).symm
/-- Measurability of `randPrimePoly j T` on `ℕ → Circle`. -/
theorem measurable_randPrimePoly (j : ℕ) (T : ℝ) : Measurable (randPrimePoly j T) :=
  (continuous_randPrimePoly j T).measurable
/-- Random Steinhaus block truncated-exponential polynomial `N_j(X, α)`. -/
noncomputable def randBlockPoly (k : ℝ) (j : ℕ) (T : ℝ) (x : ℕ → Circle) (α : ℝ) : ℂ :=
  truncExp (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))) ((α : ℂ) * randPrimePoly j T x)
/-- Definitional unfolding of `randBlockPoly`. -/
theorem randBlockPoly_def (k : ℝ) (j : ℕ) (T : ℝ) (x : ℕ → Circle) (α : ℝ) :
    randBlockPoly k j T x α = truncExp (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)))
      ((α : ℂ) * randPrimePoly j T x) := by rfl
/-- At `j = 0`, `randBlockPoly k 0 T x α = 1`. -/
@[simp, grind =] theorem randBlockPoly_zero_left (k T : ℝ) (x : ℕ → Circle) (α : ℝ) :
    randBlockPoly k 0 T x α = 1 := by simp [randBlockPoly_def]
/-- At `α = 0`, `randBlockPoly k j T x 0 = 1`. -/
@[simp, grind =] theorem randBlockPoly_zero_right (k : ℝ) (j : ℕ) (T : ℝ) (x : ℕ → Circle) :
    randBlockPoly k j T x 0 = 1 := by simp [randBlockPoly_def]
/-- Continuity of `x ↦ randBlockPoly k j T x α` on `ℕ → Circle`. -/
theorem continuous_randBlockPoly (k : ℝ) (j : ℕ) (T α : ℝ) :
    Continuous (fun x : ℕ → Circle ↦ randBlockPoly k j T x α) :=
  (continuous_finsetSum (range (⌈Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))⌉₊ + 1))
    fun r _ ↦ (((continuous_const (y := (α : ℂ))).mul
      (continuous_randPrimePoly j T)).pow r).div_const (r.factorial : ℂ)).congr
    fun _ ↦ by rw [randBlockPoly_def, truncExp_def]; simp only [Pi.mul_apply, Pi.pow_apply]
/-- Measurability of `x ↦ randBlockPoly k j T x α` on `ℕ → Circle`. -/
theorem measurable_randBlockPoly (k : ℝ) (j : ℕ) (T α : ℝ) :
    Measurable (fun x : ℕ → Circle ↦ randBlockPoly k j T x α) :=
  (continuous_randBlockPoly k j T α).measurable
/-- Truncation degree `max 8 ⌈e^2 α_j(T)^{-3/4}⌉₊` for smoothed log-derivative sums. -/
noncomputable def randBlockDegG (j : ℕ) (T : ℝ) : ℕ :=
  max 8 ⌈Real.exp 2 * kirilaAlpha j T ^ (-(3 / 4 : ℝ))⌉₊
/-- Definitional unfolding of `randBlockDegG`. -/
theorem randBlockDegG_def (j : ℕ) (T : ℝ) :
    randBlockDegG j T = max 8 ⌈Real.exp 2 * kirilaAlpha j T ^ (-(3 / 4 : ℝ))⌉₊ := by rfl
/-- `8 ≤ randBlockDegG j T` for all `j` and `T`. -/
theorem eight_le_randBlockDegG (j : ℕ) (T : ℝ) : 8 ≤ randBlockDegG j T := le_max_left _ _
/-- Upper bound `randBlockDegG j T ≤ (2 / k + 8) * blockDeg k j T` for `0 < k ≤ 1 / 2`. -/
theorem randBlockDegG_le_div_mul_blockDeg {k : ℝ} (hk : 0 < k) (_hk2 : k ≤ 1 / 2) {j : ℕ}
    (hj : 1 ≤ j) {T : ℝ} (hT : Real.exp 1 < T) :
    (randBlockDegG j T : ℝ) ≤ (2 / k + 8) * (blockDeg k j T : ℝ) := by
  have hB1 : (1 : ℝ) ≤ blockDeg k j T := Nat.one_le_cast.mpr (one_le_blockDeg hk hj hT)
  have hc1 := (Nat.ceil_lt_add_one (mul_nonneg (Real.exp_pos 2).le
    (Real.rpow_nonneg (kirilaAlpha_nonneg j T) (-(3 / 4 : ℝ))))).le
  have hmk : Real.exp 2 * kirilaAlpha j T ^ (-(3 / 4 : ℝ)) ≤ (1 / k) * (blockDeg k j T : ℝ) := by
    rw [blockDeg_def, one_div, inv_mul_eq_div, le_div_iff₀ hk, mul_right_comm]; exact Nat.le_ceil _
  rw [randBlockDegG_def]; push_cast
  exact max_le (by nlinarith only [hB1, div_nonneg zero_le_two hk.le])
    (by nlinarith only [hB1, hc1, hmk, div_le_div_of_nonneg_right one_le_two hk.le])
/-- Lower bound `kirilaAlpha j T ^ (-(3 / 4 : ℝ)) ≤ randBlockDegG j T / Real.exp 2`. -/
theorem kirilaAlpha_rpow_neg_le_randBlockDegG_div (j : ℕ) (T : ℝ) :
    kirilaAlpha j T ^ (-(3 / 4 : ℝ)) ≤ (randBlockDegG j T : ℝ) / Real.exp 2 := by
  rw [le_div_iff₀ (Real.exp_pos 2), mul_comm]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

/-! ## Section 2: Bessel $I_0$ Upper Bounds and Circle Integrals -/

private lemma besselI_neg_even (n : ℕ) (κ : ℝ) : besselI (2 * n) (-κ) = besselI (2 * n) κ := by
  have h t : HasSum (fun j : ℕ ↦ (t / 2) ^ (2 * j + 2 * n) /
      ((j.factorial : ℝ) * ((j + 2 * n).factorial : ℝ))) (besselI (2 * n) t) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hasSum_besselI_natCast (2 * n) t
  refine (h (-κ)).unique ?_; convert h κ using 2 with j
  rw [show 2 * j + 2 * n = 2 * (j + n) by ring, pow_mul, pow_mul, neg_div, neg_sq]
/-- Evenness of `Real.besselI 0` under negation of the argument. -/
theorem besselI_zero_neg (κ : ℝ) : Real.besselI 0 (-κ) = Real.besselI 0 κ := by
  simpa using besselI_neg_even 0 κ
/-- Evenness of `Real.besselI 2` under negation of the argument. -/
theorem besselI_two_neg (κ : ℝ) : Real.besselI 2 (-κ) = Real.besselI 2 κ := by
  simpa using besselI_neg_even 1 κ
/-- Nonnegativity of `Real.besselI 2 κ` for every real `κ`. -/
theorem besselI_two_nonneg (κ : ℝ) : 0 ≤ Real.besselI 2 κ :=
  (by simpa only [Nat.cast_ofNat] using hasSum_besselI_natCast 2 κ : HasSum (fun j : ℕ ↦
    (κ / 2) ^ (2 * j + 2) / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ))) _).nonneg
    fun j ↦ by rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]; positivity
/-- Gaussian-type upper bound `Real.besselI 0 κ ≤ Real.exp (κ ^ 2 / 4)`. -/
theorem besselI_zero_le_exp_sq_div_four (κ : ℝ) : Real.besselI 0 κ ≤ Real.exp (κ ^ 2 / 4) := by
  refine hasSum_le (fun j ↦ ?_)
    (by simpa only [Nat.cast_zero, add_zero] using hasSum_besselI_natCast 0 κ :
      HasSum (fun j : ℕ ↦ (κ / 2) ^ (2 * j) / ((j.factorial : ℝ) * j.factorial)) _)
    (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp _)
  rw [pow_mul, show (κ / 2) ^ 2 = κ ^ 2 / 4 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos j))
    (by exact_mod_cast Nat.le_mul_self j.factorial)
/-- Comparison bound `Real.besselI 2 κ ≤ (κ ^ 2 / 8) * Real.besselI 0 κ` for `0 ≤ κ`. -/
theorem besselI_two_le_sq_div_eight_mul_zero {κ : ℝ} (_hκ : 0 ≤ κ) :
    Real.besselI 2 κ ≤ (κ ^ 2 / 8) * Real.besselI 0 κ := by
  refine hasSum_le (fun j ↦ ?_) (by simpa only [Nat.cast_ofNat] using hasSum_besselI_natCast 2 κ :
      HasSum (fun j : ℕ ↦ (κ / 2) ^ (2 * j + 2) / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ)))
        _)
    (by simpa only [Nat.cast_zero, add_zero] using (hasSum_besselI_natCast 0 κ).mul_left _ :
      HasSum (fun j : ℕ ↦ (κ ^ 2 / 8) * ((κ / 2) ^ (2 * j) / ((j.factorial : ℝ) * j.factorial)))
        _)
  have hfN : 2 * j.factorial ≤ (j + 2).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hf : (2 : ℝ) * j.factorial ≤ (j + 2).factorial := by exact_mod_cast hfN
  rw [pow_add, show (κ / 2) ^ 2 = κ ^ 2 / 4 by ring]
  exact (div_le_div_of_nonneg_left (by rw [pow_mul]; positivity)
    (by positivity) (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))).trans_eq (by ring)
/-- Absolute comparison bound `|Real.besselI 2 κ| ≤ (κ ^ 2 / 8) * Real.besselI 0 κ`. -/
theorem abs_besselI_two_le_sq_div_eight_mul_zero (κ : ℝ) :
    |Real.besselI 2 κ| ≤ (κ ^ 2 / 8) * Real.besselI 0 κ := by
  rw [abs_of_nonneg (besselI_two_nonneg κ)]; rcases le_total 0 κ with hκ | hκ
  · exact besselI_two_le_sq_div_eight_mul_zero hκ
  · simpa only [besselI_two_neg, besselI_zero_neg, neg_sq] using
      besselI_two_le_sq_div_eight_mul_zero (neg_nonneg.mpr hκ)
/-- Circle Haar integral `∫ w, exp (κ * Re w) dμ = I_0(κ)`. -/
theorem circle_integral_exp_cos_eq_besselI (κ : ℝ) :
    (∫ w : Circle, Real.exp (κ * (w : ℂ).re) ∂TauCeti.haarProb Circle) = Real.besselI 0 κ := by
  rw [Circle.integral_haarProb_eq_neg_pi_pi, smul_eq_mul]
  simp_rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hI := integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hI
  rw [hI, inv_mul_cancel_left₀ two_pi_pos.ne']
/-- Circle Haar integral `∫ w, exp (κ * Re w) * Re (w^2) dμ = I_2(κ)`. -/
theorem circle_integral_exp_cos_mul_cos_two_eq_besselI (κ : ℝ) :
    (∫ w : Circle, Real.exp (κ * (w : ℂ).re) * ((w : ℂ) ^ 2).re ∂TauCeti.haarProb Circle) =
      Real.besselI 2 κ := by
  rw [Circle.integral_haarProb_eq_neg_pi_pi, smul_eq_mul]
  have h2 θ : ((Circle.exp θ : ℂ) ^ 2).re = Real.cos (2 * θ) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, show (2 : ℕ) * ((θ : ℂ) * I) =
      ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  simp_rw [h2, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hI := integral_exp_mul_cos_mul_cos κ 2
  simp only [Nat.cast_ofNat] at hI; rw [hI, inv_mul_cancel_left₀ two_pi_pos.ne']
/-- Perturbed circle Bessel bound for `|b| ≤ 1`. -/
theorem circle_integral_exp_cos_add_cos_two_le {a b : ℝ} (hb : |b| ≤ 1) :
    (∫ w : Circle, Real.exp (a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re) ∂TauCeti.haarProb Circle) ≤
      (1 + |b| * (a ^ 2 / 8) + 2 * b ^ 2) * Real.besselI 0 a := by
  have hcw : Continuous fun w : Circle ↦ Real.exp (a * (w : ℂ).re) :=
    Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp cont_circle_coe))
  have hcw2 : Continuous fun w : Circle ↦ ((w : ℂ) ^ 2).re :=
    Complex.continuous_re.comp (cont_circle_coe.pow 2)
  have hpt (w : Circle) : Real.exp (a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re) ≤
      (1 + b ^ 2) * Real.exp (a * (w : ℂ).re) +
        b * (Real.exp (a * (w : ℂ).re) * ((w : ℂ) ^ 2).re) := by
    have hw2 : |((w : ℂ) ^ 2).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, Circle.norm_coe, one_pow])
    have h := Real.exp_bound ((abs_mul _ _).trans_le ((mul_le_mul hb hw2 (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1))) (n := 2) (by decide)
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, sq_abs] at h
    norm_num at h
    have hsq : b ^ 2 * |((w : ℂ) ^ 2).re| ^ 2 ≤ b ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg b) (pow_le_one₀ (abs_nonneg _) hw2)
    have hsq2 : (b * ((w : ℂ) ^ 2).re) ^ 2 = b ^ 2 * |((w : ℂ) ^ 2).re| ^ 2 := by
      rw [mul_pow, sq_abs]
    have hlin : Real.exp (b * ((w : ℂ) ^ 2).re) ≤ 1 + b * ((w : ℂ) ^ 2).re + b ^ 2 := by
      linarith only [(abs_le.mp h).2, sq_nonneg (b * ((w : ℂ) ^ 2).re), hsq, hsq2]
    rw [Real.exp_add]; exact (mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le).trans_eq (by ring)
  have hi0 : Integrable (fun w : Circle ↦ Real.exp (a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re))
      (TauCeti.haarProb Circle) := haarInt _ (Real.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_re.comp cont_circle_coe)).add
      (continuous_const.mul hcw2)))
  have hi1 : Integrable (fun w : Circle ↦ (1 + b ^ 2) * Real.exp (a * (w : ℂ).re))
      (TauCeti.haarProb Circle) := haarInt _ (continuous_const.mul hcw)
  have hi2 : Integrable (fun w : Circle ↦ b * (Real.exp (a * (w : ℂ).re) * ((w : ℂ) ^ 2).re))
      (TauCeti.haarProb Circle) := haarInt _ (continuous_const.mul (hcw.mul hcw2))
  have hint := (integral_mono hi0 (hi1.add hi2) hpt).trans_eq (integral_add hi1 hi2)
  rw [integral_const_mul, integral_const_mul, circle_integral_exp_cos_eq_besselI,
    circle_integral_exp_cos_mul_cos_two_eq_besselI] at hint
  have hI2 : b * besselI 2 a ≤ |b| * (a ^ 2 / 8) * besselI 0 a := (le_abs_self _).trans
    (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_besselI_two_le_sq_div_eight_mul_zero a)
      (abs_nonneg b)).trans_eq (by ring))
  linarith only [hint, hI2, mul_le_mul_of_nonneg_right
    (by linarith only [sq_nonneg b] : 1 + b ^ 2 ≤ 1 + 2 * b ^ 2) (besselI_zero_left_pos a).le]

/-! ## Section 3: Finite-Coordinate Independence and Block Factorization -/

private lemma nthPrime_primeCounting_sub_one {p : ℕ} (hp : p.Prime) :
    nthPrime (Nat.primeCounting p - 1) = p := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
    ite_eq_left_iff.mpr (fun h ↦ absurd hp h), Nat.add_sub_cancel, nthPrime_def, Nat.nth_count hp]
/-- On primes `p`, `steinhausChar p x` is the `(Nat.primeCounting p - 1)`-th coordinate. -/
theorem steinhausChar_prime_eq_apply {p : ℕ} (hp : p.Prime) (x : ℕ → Circle) :
    steinhausChar p x = x (Nat.primeCounting p - 1) := by
  nth_rw 1 [← nthPrime_primeCounting_sub_one hp]; exact steinhausChar_nthPrime_apply _ x
private lemma primeCounting_sub_one_injOn :
    Set.InjOn (fun p ↦ Nat.primeCounting p - 1) {p : ℕ | p.Prime} := fun _ hp _ hq h ↦ by
  dsimp only at h; rw [← nthPrime_primeCounting_sub_one hp, h, nthPrime_primeCounting_sub_one hq]
private lemma prime_of_mem_primeBlock {j : ℕ} {T : ℝ} {p : ℕ} (hp : p ∈ primeBlock j T) :
    p.Prime := (mem_filter.mp (primeBlock_def j T ▸ hp)).2
private lemma continuous_fin_cons {r : ℕ} (w : Circle) :
    Continuous (fun z' : Fin r → Circle ↦ (Fin.cons w z' : Fin (r + 1) → Circle)) :=
  continuous_pi fun j ↦ by
    cases j using Fin.cases with | zero => simpa using continuous_const | succ _ => fun_prop
private lemma integral_prod_fin_disjoint_haarProb :
    ∀ (r : ℕ) (A B : Finset (Fin r)), Disjoint A B →
      ∀ (f g : (Fin r → Circle) → ℝ), Continuous f → Continuous g →
        (∀ z₁ z₂ : Fin r → Circle, (∀ i ∈ A, z₁ i = z₂ i) → f z₁ = f z₂) →
        (∀ z₁ z₂ : Fin r → Circle, (∀ i ∈ B, z₁ i = z₂ i) → g z₁ = g z₂) →
        (∫ z, f z * g z ∂TauCeti.haarProb (Fin r → Circle)) =
          (∫ z, f z ∂TauCeti.haarProb (Fin r → Circle)) *
            (∫ z, g z ∂TauCeti.haarProb (Fin r → Circle)) := by
  intro r; induction r with
  | zero =>
    intro _ _ _ f g _ _ _ _
    have h0 (h : (Fin 0 → Circle) → ℝ) :
        (∫ z, h z ∂TauCeti.haarProb (Fin 0 → Circle)) = h Fin.elim0 := by
      simp_rw [show ∀ z : Fin 0 → Circle, z = Fin.elim0 from fun z ↦ Subsingleton.elim z _]; simp
    rw [h0 (fun z ↦ f z * g z), h0 f, h0 g]
  | succ r ih =>
    intro A B hdisj f g hf hg hf_dep hg_dep
    wlog h0 : (0 : Fin (r + 1)) ∉ A generalizing A B f g
    · simpa only [mul_comm] using this B A hdisj.symm g f hg hf hg_dep hf_dep
        (disjoint_left.mp hdisj (not_not.mp h0))
    let f₁ : (Fin r → Circle) → ℝ := fun z' ↦ f (Fin.cons 1 z')
    have hf₁ (w : Circle) (z' : Fin r → Circle) : f (Fin.cons w z') = f₁ z' := hf_dep _ _
      fun j hj ↦ by cases j using Fin.cases with | zero => exact absurd hj h0 | succ _ => simp
    have hinner (w : Circle) : (∫ z', f (Fin.cons w z') * g (Fin.cons w z')
        ∂TauCeti.haarProb (Fin r → Circle)) = (∫ z', f₁ z' ∂TauCeti.haarProb (Fin r → Circle)) *
        (∫ z', g (Fin.cons w z') ∂TauCeti.haarProb (Fin r → Circle)) := by
      simp_rw [hf₁ w]
      refine ih (univ.filter fun i : Fin r ↦ i.succ ∈ A) (univ.filter fun i : Fin r ↦ i.succ ∈ B)
        (disjoint_left.mpr fun _ h1 h2 ↦ disjoint_left.mp hdisj (mem_filter.mp h1).2
          (mem_filter.mp h2).2) f₁ _ (hf.comp (continuous_fin_cons 1))
        (hg.comp (continuous_fin_cons w)) (fun _ _ h ↦ hf_dep _ _ fun j hj ↦ by
          cases j using Fin.cases with
          | zero => exact absurd hj h0 | succ i => exact h i (by simp [hj]))
        (fun _ _ h ↦ hg_dep _ _ fun j hj ↦ by
          cases j using Fin.cases with | zero => rfl | succ i => exact h i (by simp [hj]))
    rw [Circle.integral_haarProb_pi_fin_succ (F := fun z ↦ f z * g z) (haarInt _ (hf.mul hg)),
      integral_congr_ae (Eventually.of_forall hinner), integral_const_mul,
      ← Circle.integral_haarProb_pi_fin_succ (F := g) (haarInt _ hg),
      Circle.integral_haarProb_pi_fin_succ (F := f) (haarInt _ hf)]; simp [hf₁]
private lemma integral_prod_disjoint_coords_haarProb {A B : Finset ℕ} (hdisj : Disjoint A B)
    {F G : (ℕ → Circle) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_dep : ∀ x y : ℕ → Circle, (∀ k ∈ A, x k = y k) → F x = F y)
    (hG_dep : ∀ x y : ℕ → Circle, (∀ k ∈ B, x k = y k) → G x = G y) :
    (∫ x, F x * G x ∂μH) = (∫ x, F x ∂μH) * (∫ x, G x ∂μH) := by
  let r : ℕ := (A ∪ B).sup id + 1
  let ext : (Fin r → Circle) → ℕ → Circle := fun w k ↦ if hk : k < r then w ⟨k, hk⟩ else 1
  have hce : Continuous ext := continuous_pi fun k ↦ by
    by_cases hk : k < r
    · exact (continuous_apply (⟨k, hk⟩ : Fin r)).congr fun _ ↦ by simp [ext, hk]
    · exact (continuous_const (y := (1 : Circle))).congr fun _ ↦ by simp [ext, hk]
  have hdep {S : Finset ℕ} (hS : S ⊆ A ∪ B) (H : (ℕ → Circle) → ℝ)
      (hH : ∀ x y, (∀ k ∈ S, x k = y k) → H x = H y) (z₁ z₂ : Fin r → Circle)
      (h : ∀ i ∈ univ.filter (fun i : Fin r ↦ i.1 ∈ S), z₁ i = z₂ i) :
      (H ∘ ext) z₁ = (H ∘ ext) z₂ := hH _ _ fun k hk ↦ by
    have hk' : k < r := Nat.lt_succ_of_le (le_sup (f := id) (hS hk))
    simp only [ext, hk', ↓reduceDIte]; exact h ⟨k, hk'⟩ (mem_filter.mpr ⟨mem_univ _, hk⟩)
  have hmap {S : Finset ℕ} (hS : S ⊆ A ∪ B) (H : (ℕ → Circle) → ℝ) (hHc : Continuous H)
      (hHd : ∀ x y, (∀ k ∈ S, x k = y k) → H x = H y) :
      (∫ x, H x ∂μH) = ∫ w, (H ∘ ext) w ∂TauCeti.haarProb (Fin r → Circle) := by
    have heq x : H x = (H ∘ ext) (truncTorus r x) := hHd _ _ fun k hk ↦ by
      have hk' : k < r := Nat.lt_succ_of_le (le_sup (f := id) (hS hk))
      simp [ext, hk', truncTorus_apply]
    rw [integral_congr_ae (Eventually.of_forall heq), ← map_truncTorus_haarProb r]
    exact (integral_map (continuous_truncTorus r).aemeasurable
      (hHc.comp hce).aestronglyMeasurable).symm
  rw [hmap Subset.rfl (fun x ↦ F x * G x) (hF.mul hG) (fun _ _ h ↦ congrArg₂ (· * ·)
      (hF_dep _ _ fun k hk ↦ h k (mem_union_left _ hk))
      (hG_dep _ _ fun k hk ↦ h k (mem_union_right _ hk))),
    hmap subset_union_left F hF hF_dep, hmap subset_union_right G hG hG_dep]
  exact integral_prod_fin_disjoint_haarProb r _ _ (disjoint_left.mpr fun _ h1 h2 ↦
    disjoint_left.mp hdisj (mem_filter.mp h1).2 (mem_filter.mp h2).2) _ _ (hF.comp hce)
    (hG.comp hce) (hdep subset_union_left F hF_dep) (hdep subset_union_right G hG_dep)
/-- Finite-product factorization on `TauCeti.haarProb (ℕ → Circle)` for disjoint coords. -/
theorem integral_finset_prod_disjoint_coords_haarProb {ι : Type*} (S : Finset ι)
    (coord : ι → Finset ℕ) (hdisj : (S : Set ι).PairwiseDisjoint coord)
    (F : ι → (ℕ → Circle) → ℝ) (hF_cont : ∀ i ∈ S, Continuous (F i))
    (hF_dep : ∀ i ∈ S, ∀ x y : ℕ → Circle, (∀ k ∈ coord i, x k = y k) → F i x = F i y) :
    (∫ x : ℕ → Circle, (∏ i ∈ S, F i x) ∂TauCeti.haarProb (ℕ → Circle)) =
      ∏ i ∈ S, ∫ x : ℕ → Circle, F i x ∂TauCeti.haarProb (ℕ → Circle) := by
  classical
  induction S using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    have hFc : ∀ i ∈ s, Continuous (F i) := fun i hi ↦ hF_cont i (mem_insert_of_mem hi)
    have hFd : ∀ i ∈ s, ∀ x y, (∀ k ∈ coord i, x k = y k) → F i x = F i y :=
      fun i hi ↦ hF_dep i (mem_insert_of_mem hi)
    have hda : Disjoint (coord a) (s.biUnion coord) := disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨_, hi, hki⟩ := mem_biUnion.mp h2
      disjoint_left.mp (hdisj (mem_insert_self a s) (mem_insert_of_mem hi)
        (by rintro rfl; exact ha hi)) h1 hki
    simp_rw [prod_insert ha]
    rw [integral_prod_disjoint_coords_haarProb hda (hF_cont a (mem_insert_self a s))
      (continuous_finsetProd s hFc) (hF_dep a (mem_insert_self a s))
      (fun x y h ↦ prod_congr rfl fun i hi ↦ hFd i hi x y
        fun k hk ↦ h k (mem_biUnion.mpr ⟨i, hi, hk⟩)),
      ih (hdisj.subset (coe_subset.mpr (subset_insert a s))) hFc hFd]
private lemma integral_fin_coord_haarProb : ∀ (n : ℕ) (j : Fin n) {g : Circle → ℝ}, Continuous g →
    (∫ z, g (z j) ∂TauCeti.haarProb (Fin n → Circle)) =
      ∫ w : Circle, g w ∂TauCeti.haarProb Circle := by
  intro n; induction n with | zero => intro j; exact Fin.elim0 j | succ n ih =>
    intro j g hg
    rw [Circle.integral_haarProb_pi_fin_succ (F := fun z ↦ g (z j))
      (haarInt _ (hg.comp (continuous_apply j)))]
    cases j using Fin.cases with | zero => simp | succ i => simp [ih i hg]
/-- Marginal Haar integration for a single coordinate `x ↦ g (x k)` on `ℕ → Circle`. -/
theorem integral_coord_haarProb (k : ℕ) {g : Circle → ℝ} (hg : Continuous g) :
    (∫ x : ℕ → Circle, g (x k) ∂TauCeti.haarProb (ℕ → Circle)) =
      ∫ w : Circle, g w ∂TauCeti.haarProb Circle := by
  let idx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  rw [← integral_fin_coord_haarProb (k + 1) idx hg, ← map_truncTorus_haarProb (k + 1),
    show (fun x : ℕ → Circle ↦ g (x k)) = (fun z : Fin (k + 1) → Circle ↦ g (z idx)) ∘
      truncTorus (k + 1) from funext fun x ↦ (by simp [idx, truncTorus_apply])]
  exact (integral_map (continuous_truncTorus (k + 1)).aemeasurable
    (hg.comp (continuous_apply idx)).aestronglyMeasurable).symm
/-- Finite-prime product expectation on `TauCeti.haarProb (ℕ → Circle)`. -/
theorem integral_prod_primes_haarProb {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (g : ℕ → Circle → ℝ) (hg : ∀ p ∈ P, Continuous (g p)) :
    (∫ x : ℕ → Circle, (∏ p ∈ P, g p (x (Nat.primeCounting p - 1)))
        ∂TauCeti.haarProb (ℕ → Circle)) =
      ∏ p ∈ P, ∫ w : Circle, g p w ∂TauCeti.haarProb Circle := by
  rw [integral_finset_prod_disjoint_coords_haarProb P (fun p ↦ {Nat.primeCounting p - 1})
    (fun p hp q hq hne ↦ disjoint_singleton.mpr
      (fun heq ↦ hne (primeCounting_sub_one_injOn (hP p hp) (hP q hq) heq)))
    (fun p x ↦ g p (x (Nat.primeCounting p - 1))) (fun p hp ↦ (hg p hp).comp (continuous_apply _))
    (fun _ _ _ _ h ↦ by rw [h _ (mem_singleton_self _)])]
  exact prod_congr rfl fun _ hp ↦ integral_coord_haarProb _ (hg _ hp)
/-- Block-coordinate product expectation over disjoint prime blocks `B l` (`1 ≤ l ≤ J`). -/
theorem integral_prod_blocks_haarProb (J : ℕ) (B : ℕ → Finset ℕ)
    (hBp : ∀ l ∈ Finset.Icc 1 J, ∀ p ∈ B l, p.Prime)
    (hBdisj : (Finset.Icc 1 J : Set ℕ).PairwiseDisjoint B) (F : ℕ → (ℕ → Circle) → ℝ)
    (hF_cont : ∀ l ∈ Finset.Icc 1 J, Continuous (F l))
    (hF_dep : ∀ l ∈ Finset.Icc 1 J, ∀ x y : ℕ → Circle,
      (∀ p ∈ B l, x (Nat.primeCounting p - 1) = y (Nat.primeCounting p - 1)) → F l x = F l y) :
    (∫ x : ℕ → Circle, (∏ l ∈ Finset.Icc 1 J, F l x) ∂TauCeti.haarProb (ℕ → Circle)) =
      ∏ l ∈ Finset.Icc 1 J, ∫ x : ℕ → Circle, F l x ∂TauCeti.haarProb (ℕ → Circle) := by
  let coord : ℕ → Finset ℕ := fun l ↦ (B l).image (fun p ↦ Nat.primeCounting p - 1)
  have hdisj : (Icc 1 J : Set ℕ).PairwiseDisjoint coord := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    change Disjoint (coord l₁) (coord l₂); rw [disjoint_left]; intro _ hk₁ hk₂
    obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hk₁; obtain ⟨p₂, hp₂, heq⟩ := mem_image.mp hk₂
    exact disjoint_left.mp (hBdisj hl₁ hl₂ hne) hp₁
      ((primeCounting_sub_one_injOn (hBp l₁ hl₁ p₁ hp₁) (hBp l₂ hl₂ p₂ hp₂) heq.symm) ▸ hp₂)
  exact integral_finset_prod_disjoint_coords_haarProb (Icc 1 J) coord hdisj F hF_cont
    fun l hl x y h ↦ hF_dep l hl x y fun p hp ↦ h _ (mem_image_of_mem _ hp)
/-- Coordinate dependence of `randPrimePoly j T` on `primeBlock j T`. -/
theorem randPrimePoly_eq_of_eqOn {j : ℕ} {T : ℝ} {x y : ℕ → Circle}
    (hxy : ∀ p ∈ primeBlock j T, x (Nat.primeCounting p - 1) = y (Nat.primeCounting p - 1)) :
    randPrimePoly j T x = randPrimePoly j T y := by
  rw [randPrimePoly_def, randPrimePoly_def]; refine sum_congr rfl fun p hp ↦ ?_
  have hp_p := prime_of_mem_primeBlock hp
  rw [steinhausChar_prime_eq_apply hp_p x, steinhausChar_prime_eq_apply hp_p y, hxy p hp]
/-- Coordinate dependence of `randBlockPoly k j T _ α` on `primeBlock j T`. -/
theorem randBlockPoly_eq_of_eqOn {k : ℝ} {j : ℕ} {T α : ℝ} {x y : ℕ → Circle}
    (hxy : ∀ p ∈ primeBlock j T, x (Nat.primeCounting p - 1) = y (Nat.primeCounting p - 1)) :
    randBlockPoly k j T x α = randBlockPoly k j T y α := by
  rw [randBlockPoly_def, randBlockPoly_def, randPrimePoly_eq_of_eqOn hxy]
private lemma T_bounds_of_exp_exp_25 {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T) :
    Real.exp (Real.exp 10) ≤ T ∧ 1 < T ∧ Real.exp 1 < T ∧ 25 ≤ Real.log (Real.log T) := by
  have h25 : (26 : ℝ) ≤ Real.exp 25 := by linarith only [add_one_le_exp (25 : ℝ)]
  have hlT : Real.exp 25 ≤ Real.log T := by
    simpa [Real.log_exp] using log_le_log (Real.exp_pos _) hT
  exact ⟨(Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))).trans hT,
    (one_lt_exp_iff.mpr (by linarith only [h25])).trans_le hT,
    (Real.exp_lt_exp.mpr (by linarith only [h25])).trans_le hT,
    by simpa [Real.log_exp] using log_le_log (Real.exp_pos _) hlT⟩
/-- For `exp (exp 25) ≤ T`, `log T < T ^ kirilaAlpha 1 T`. -/
theorem log_lt_rpow_kirilaAlpha_one {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T) :
    Real.log T < T ^ kirilaAlpha 1 T := by
  obtain ⟨_, hT1, _, hllT⟩ := T_bounds_of_exp_exp_25 hT
  have hlogT_pos : 0 < Real.log T := log_pos hT1
  set u := Real.log (Real.log T); have hu_pos : 0 < u := by linarith only [hllT]
  have hpow := Real.pow_div_factorial_le_exp u hu_pos.le 4
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num, Real.exp_log hlogT_pos] at hpow
  have hu3 : u ^ 3 < Real.log T := by
    nlinarith only [hllT, hpow, pow_pos hu_pos 3, show u ^ 4 = u * u ^ 3 by ring]
  have hlt : u < kirilaAlpha 1 T * Real.log T := by
    rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero, one_div, inv_mul_eq_div,
      lt_div_iff₀ (sq_pos_of_pos hu_pos)]; linarith only [hu3, show u * u ^ 2 = u ^ 3 by ring]
  nth_rw 1 [← Real.exp_log hlogT_pos]; rw [rpow_def_of_pos (zero_lt_one.trans hT1), mul_comm]
  exact Real.exp_lt_exp.mpr hlt
private lemma mem_kirilaLambda_supp {Y : ℝ} {n : ℕ} (h : kirilaLambda Y n ≠ 0) :
    n.Prime ∨ ∃ p, p.Prime ∧ n = p ^ 2 ∧ (n : ℝ) ≤ Y := by
  rw [kirilaLambda_def] at h; split_ifs at h with c; exacts [c, absurd rfl h]
/-- For `2 ≤ l`, `Y ≤ log T`, and `exp (exp 25) ≤ T`, `randKirilaSum` is a pure prime sum. -/
theorem randKirilaSum_eq_sum_primeBlock {T Y : ℝ} (hY : Y ≤ Real.log T) {l j : ℕ} (hl : 2 ≤ l)
    (hT : Real.exp (Real.exp 25) ≤ T) (x : ℕ → Circle) :
    randKirilaSum Y l j T x = ∑ p ∈ primeBlock l T,
      (kirilaWeight Y j T p / Real.sqrt p) * (steinhausChar p x : ℂ).re := by
  have hT1 := (T_bounds_of_exp_exp_25 hT).2.1
  have hlog_lt : Real.log T < T ^ kirilaAlpha (l - 1) T := (log_lt_rpow_kirilaAlpha_one hT).trans_le
    (rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono (by omega) T))
  rw [randKirilaSum_def, Complex.re_sum]
  set A := ⌊T ^ kirilaAlpha (l - 1) T⌋₊; set B := ⌊T ^ kirilaAlpha l T⌋₊
  have hzero (n : ℕ) (hn : n ∈ Ioc A B) (hnp : ¬ n.Prime) :
      (((kirilaWeight Y j T n / sqrt n : ℝ) : ℂ) * (steinhausChar n x : ℂ)).re = 0 := by
    by_cases hlam : kirilaLambda Y n = 0
    · simp [kirilaWeight_def, hlam]
    · rcases mem_kirilaLambda_supp hlam with hp | ⟨_, _, rfl, hleY⟩
      · exact absurd hp hnp
      · have := Nat.le_floor (hleY.trans (hY.trans hlog_lt.le)); have := (mem_Ioc.mp hn).1; omega
  rw [← sum_filter_add_sum_filter_not (Ioc A B) Nat.Prime,
    sum_eq_zero (fun n hn ↦ hzero n (mem_filter.mp hn).1 (mem_filter.mp hn).2),
    add_zero, ← primeBlock_def]
  exact sum_congr rfl fun _ _ ↦ Complex.re_ofReal_mul _ _
private lemma steinhausChar_pow_coe (n m : ℕ) (x : ℕ → Circle) :
    (steinhausChar (n ^ m) x : ℂ) = (steinhausChar n x : ℂ) ^ m := by
  rw [steinhausChar_pow]; simp [Circle.coe_pow]
/-- At `l = 1` and `1 < T`, `randKirilaSum Y 1 j T x` sums solely over `p ∈ primeBlock 1 T`. -/
theorem randKirilaSum_one_eq_sum_primeBlock (Y : ℝ) (j : ℕ) {T : ℝ} (hT : 1 < T)
    (x : ℕ → Circle) : randKirilaSum Y 1 j T x = ∑ p ∈ primeBlock 1 T,
      ((kirilaWeight Y j T p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
        if ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha 1 T then
          (kirilaWeight Y j T (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re else 0) := by
  have ha0 : ⌊T ^ kirilaAlpha 0 T⌋₊ = 1 := by simp
  rw [randKirilaSum_def, Complex.re_sum, Nat.sub_self, ha0]; set B := ⌊T ^ kirilaAlpha 1 T⌋₊
  have hP1 : (Ioc 1 B).filter Nat.Prime = primeBlock 1 T := by
    rw [primeBlock_def, Nat.sub_self, ha0]
  rw [← sum_filter_add_sum_filter_not (Ioc 1 B) Nat.Prime, hP1]
  have hsq : (∑ n ∈ (Ioc 1 B).filter (fun n ↦ ¬ n.Prime),
      (((kirilaWeight Y j T n / sqrt n : ℝ) : ℂ) * (steinhausChar n x : ℂ)).re) =
      ∑ p ∈ primeBlock 1 T,
        (if ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha 1 T then
          (kirilaWeight Y j T (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re else 0) := by
    rw [← sum_filter]; refine (sum_bij_ne_zero (fun p _ _ ↦ p ^ 2) ?_ ?_ ?_ ?_).symm
    · intro p hp _; obtain ⟨hpm, _, hpl⟩ := mem_filter.mp hp
      have hp' := prime_of_mem_primeBlock hpm
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by nlinarith only [hp'.two_le], Nat.le_floor hpl⟩, ?_⟩
      exact fun h ↦ (h.eq_one_or_self_of_dvd p (dvd_pow_self p (by decide))).elim hp'.ne_one
        fun h2 ↦ by nlinarith only [hp'.two_le, h2]
    · exact fun _ _ _ _ _ _ h ↦ Nat.pow_left_injective (by decide : 2 ≠ 0) h
    · intro n hn hne0; obtain ⟨hnI, hnp⟩ := mem_filter.mp hn
      have hlam : kirilaLambda Y n ≠ 0 := fun h0 ↦ by simp [kirilaWeight_def, h0] at hne0
      rcases mem_kirilaLambda_supp hlam with hp | ⟨p, hp, rfl, hleY⟩
      · exact absurd hp hnp
      · have hp2_le := (mem_Ioc.mp hnI).2
        have hpm : p ∈ primeBlock 1 T := hP1 ▸ mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨hp.one_lt, (Nat.le_self_pow (by decide) p).trans hp2_le⟩, hp⟩
        refine ⟨p, mem_filter.mpr ⟨hpm, hleY, (Nat.cast_le.mpr hp2_le).trans
          (Nat.floor_le (rpow_nonneg (by linarith) _))⟩, fun h0 ↦ hne0 ?_, rfl⟩
        rwa [Complex.re_ofReal_mul, steinhausChar_pow_coe, Nat.cast_pow,
          sqrt_sq (Nat.cast_nonneg p)]
    · intro p _ _
      rw [Complex.re_ofReal_mul, steinhausChar_pow_coe, Nat.cast_pow, sqrt_sq (Nat.cast_nonneg p)]
  rw [hsq, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by rw [Complex.re_ofReal_mul]
/-- Coordinate dependence of `randKirilaSum Y l j T` on `primeBlock l T`. -/
theorem randKirilaSum_eq_of_eqOn {T Y : ℝ} (hY : Y ≤ Real.log T) {l j : ℕ} (hl : 1 ≤ l)
    (hT : Real.exp (Real.exp 25) ≤ T) {x y : ℕ → Circle}
    (hxy : ∀ p ∈ primeBlock l T, x (Nat.primeCounting p - 1) = y (Nat.primeCounting p - 1)) :
    randKirilaSum Y l j T x = randKirilaSum Y l j T y := by
  have hch (p : ℕ) (hp : p ∈ primeBlock l T) :
      (steinhausChar p x : ℂ) = (steinhausChar p y : ℂ) := by
    have hp_p := prime_of_mem_primeBlock hp
    rw [steinhausChar_prime_eq_apply hp_p x, steinhausChar_prime_eq_apply hp_p y, hxy p hp]
  rcases eq_or_lt_of_le hl with rfl | hl2
  · have hT1 := (T_bounds_of_exp_exp_25 hT).2.1
    rw [randKirilaSum_one_eq_sum_primeBlock Y j hT1 x,
      randKirilaSum_one_eq_sum_primeBlock Y j hT1 y]
    exact sum_congr rfl fun p hp ↦ by rw [hch p hp]
  · rw [randKirilaSum_eq_sum_primeBlock hY hl2 hT x, randKirilaSum_eq_sum_primeBlock hY hl2 hT y]
    exact sum_congr rfl fun p hp ↦ by rw [hch p hp]

/-! ## Section 4: Parseval Moment Bounds and Per-Block Expectation Estimates -/

private lemma prod_prime_pow_factorization {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (d : ℕ → ℕ) (q : ℕ) : (∏ p ∈ P, p ^ d p).factorization q = if q ∈ P then d q else 0 := by
  rw [Nat.factorization_prod_apply fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero]
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [sum_congr rfl fun p hp ↦ (show d p * p.factorization q = if p = q then d p else 0 from by
    rw [(hP p hp).factorization, Finsupp.single_apply]
    by_cases h : p = q <;> simp [h]), sum_ite_eq']
private lemma steinhausChar_prod_prime_pow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (e : ℕ) (d : ℕ → ℕ) (x : ℕ → Circle) : (∏ p ∈ P, (steinhausChar (p ^ e) x : ℂ) ^ d p) =
    (steinhausChar (∏ p ∈ P, p ^ (e * d p)) x : ℂ) := by
  classical
  induction P using Finset.induction_on with | empty => simp | @insert p s hp ih =>
    have hPs : ∀ q ∈ s, q.Prime := fun q hq ↦ hP q (mem_insert_of_mem hq)
    rw [prod_insert hp, prod_insert hp, ih hPs, steinhausChar_mul (pow_ne_zero _
        (hP p (mem_insert_self p s)).ne_zero) (prod_ne_zero_iff.mpr fun q hq ↦
        pow_ne_zero _ (hPs q hq).ne_zero),
      PontryaginDual.mul_apply, Circle.coe_mul, steinhausChar_pow_coe, steinhausChar_pow_coe,
      ← pow_mul]
private lemma prod_prime_pow_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {e : ℕ} (he : 1 ≤ e) (D : Finset (ℕ → ℕ)) (hD : ∀ d ∈ D, ∀ p, d p ≠ 0 → p ∈ P) :
    Set.InjOn (fun d : ℕ → ℕ ↦ ∏ p ∈ P, p ^ (e * d p)) (D : Set (ℕ → ℕ)) :=
  fun d₁ h1 d₂ h2 heq ↦ funext fun p ↦ by
    by_cases hp : p ∈ P
    · have hf := congrArg (fun n : ℕ ↦ n.factorization p) heq; dsimp only at hf
      rw [prod_prime_pow_factorization hP (fun q ↦ e * d₁ q) p,
        prod_prime_pow_factorization hP (fun q ↦ e * d₂ q) p,
        ite_eq_left_iff.mpr (absurd hp), ite_eq_left_iff.mpr (absurd hp)] at hf
      exact Nat.eq_of_mul_eq_mul_left he hf
    · exact (by_contra fun h0 ↦ hp (hD d₁ h1 p h0) : d₁ p = 0).trans
        (by_contra fun h0 ↦ hp (hD d₂ h2 p h0) : d₂ p = 0).symm
private lemma integral_norm_sq_sum_antidiag_primePow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {e : ℕ} (he : 1 ≤ e) (D : Finset (ℕ → ℕ)) (hD : ∀ d ∈ D, ∀ p, d p ≠ 0 → p ∈ P)
    (a : (ℕ → ℕ) → ℂ) :
    (∫ x, ‖∑ d ∈ D, a d * (steinhausChar (∏ p ∈ P, p ^ (e * d p)) x : ℂ)‖ ^ 2 ∂μH) =
      ∑ d ∈ D, ‖a d‖ ^ 2 := by
  classical
  let φ : (ℕ → ℕ) → ℕ := fun d ↦ ∏ p ∈ P, p ^ (e * d p)
  have hinj := prod_prime_pow_injOn hP he D hD; let U := D.image φ; let N := U.sup id + 1
  let C : ℕ → ℂ := fun u ↦ ∑ d ∈ D.filter (fun d ↦ φ d = u), a d
  have hCa d (hd : d ∈ D) : C (φ d) = a d := by
    have hf : D.filter (fun d' ↦ φ d' = φ d) = {d} := by
      ext d'; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hd', h⟩ ↦ hinj hd' hd h, by rintro rfl; exact ⟨hd, rfl⟩⟩
    dsimp only [C]; rw [hf, sum_singleton]
  have hCz u (hu : u ∉ U) : C u = 0 := sum_eq_zero fun d hd ↦
    False.elim (hu (mem_image.mpr ⟨d, (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩))
  have hUs : U ⊆ Icc 1 N := fun u hu ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr ⟨prod_pos fun p hp ↦ pow_pos (hP p hp).pos _,
      (le_sup (f := id) hu).trans (Nat.le_succ _)⟩
  have hse x : (∑ d ∈ D, a d * (steinhausChar (∏ p ∈ P, p ^ (e * d p)) x : ℂ)) =
      ∑ u ∈ Icc 1 N, C u * (steinhausChar u x : ℂ) := by
    rw [← sum_subset hUs fun u _ hu ↦ by rw [hCz u hu, zero_mul], sum_image hinj]
    exact sum_congr rfl fun d hd ↦ by rw [hCa d hd]
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hse x]),
    steinhaus_univariate_integral_eq N C,
    ← sum_subset hUs fun u _ hu ↦ by rw [hCz u hu, norm_zero, sq, mul_zero], sum_image hinj]
  exact sum_congr rfl fun d hd ↦ by rw [hCa d hd]
private lemma integral_norm_primePowSum_pow_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {e : ℕ} (he : 1 ≤ e) (c : ℕ → ℂ) (m : ℕ) :
    (∫ x, ‖∑ p ∈ P, c p * (steinhausChar (p ^ e) x : ℂ)‖ ^ (2 * m) ∂μH) ≤
      (m.factorial : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2) ^ m := by
  classical
  let a : (ℕ → ℕ) → ℂ := fun d ↦ (Nat.multinomial P d : ℂ) * ∏ p ∈ P, c p ^ d p
  have hpow x : ‖∑ p ∈ P, c p * (steinhausChar (p ^ e) x : ℂ)‖ ^ (2 * m) =
      ‖∑ d ∈ P.piAntidiag m, a d * (steinhausChar (∏ p ∈ P, p ^ (e * d p)) x : ℂ)‖ ^ 2 := by
    rw [mul_comm 2 m, pow_mul, ← norm_pow, sum_pow_eq_sum_piAntidiag]; congr 2
    refine sum_congr rfl fun d _ ↦ ?_; simp_rw [mul_pow, prod_mul_distrib]
    rw [steinhausChar_prod_prime_pow hP e d x]; dsimp only [a]; ring
  rw [integral_congr_ae (Eventually.of_forall hpow), integral_norm_sq_sum_antidiag_primePow hP he
    (P.piAntidiag m) (fun _ hd _ hp ↦ (mem_piAntidiag.mp hd).2 _ hp) a]
  have hterm d (hd : d ∈ P.piAntidiag m) : ‖a d‖ ^ 2 ≤
      (m.factorial : ℝ) * ((Nat.multinomial P d : ℝ) * ∏ p ∈ P, (‖c p‖ ^ 2) ^ d p) := by
    have hml := (Nat.le_mul_of_pos_left _ (prod_pos fun _ _ ↦ Nat.factorial_pos _)).trans_eq
      ((Nat.multinomial_spec P d).trans (by rw [(mem_piAntidiag.mp hd).1]))
    have ha : ‖a d‖ ^ 2 = (Nat.multinomial P d : ℝ) ^ 2 * ∏ p ∈ P, (‖c p‖ ^ 2) ^ d p := by
      dsimp only [a]; rw [norm_mul, mul_pow, Complex.norm_natCast, norm_prod, ← prod_pow]
      congr 1; exact prod_congr rfl fun p _ ↦ by rw [norm_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    rw [ha, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hml)
      (Nat.cast_nonneg _)) (prod_nonneg (s := P) fun _ _ ↦ pow_nonneg (sq_nonneg _) _)
  exact (sum_le_sum hterm).trans_eq (by rw [← mul_sum, ← sum_pow_eq_sum_piAntidiag])
/-- Parseval `2m`-th moment bound for prime Steinhaus sums on `TauCeti.haarProb (ℕ → Circle)`. -/
theorem integral_norm_primeSum_pow_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (c : ℕ → ℂ)
    (m : ℕ) : (∫ x : ℕ → Circle, ‖∑ p ∈ P, c p * (steinhausChar p x : ℂ)‖ ^ (2 * m)
        ∂TauCeti.haarProb (ℕ → Circle)) ≤ (m.factorial : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2) ^ m := by
  simpa only [pow_one] using integral_norm_primePowSum_pow_le hP le_rfl c m
private lemma integral_re_primePowSum_pow_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {e : ℕ} (he : 1 ≤ e) (c : ℕ → ℝ) (m : ℕ) :
    (∫ x, (∑ p ∈ P, c p * (steinhausChar (p ^ e) x : ℂ).re) ^ (2 * m) ∂μH) ≤
      (m.factorial : ℝ) * (∑ p ∈ P, (c p) ^ 2) ^ m := by
  have hm := integral_mono (haarIntN ((cont_re_primePowSum P e c).pow (2 * m)))
    (haarIntN (((cont_primePowSum P e (fun p ↦ (c p : ℂ))).norm).pow (2 * m))) fun x ↦ by
      have hre : (∑ p ∈ P, c p * (steinhausChar (p ^ e) x : ℂ).re) =
          (∑ p ∈ P, (c p : ℂ) * (steinhausChar (p ^ e) x : ℂ)).re := by
        rw [Complex.re_sum]; exact sum_congr rfl fun _ _ ↦ (Complex.re_ofReal_mul _ _).symm
      dsimp only [Pi.pow_apply]; rw [pow_mul, ← sq_abs, ← pow_mul, hre]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hbd := integral_norm_primePowSum_pow_le hP he (fun p ↦ (c p : ℂ)) m
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hbd; exact hm.trans hbd
/-- Parseval `2m`-th moment bound for real parts of prime Steinhaus sums. -/
theorem integral_re_primeSum_pow_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (c : ℕ → ℝ) (m : ℕ) :
    (∫ x : ℕ → Circle, (∑ p ∈ P, c p * (steinhausChar p x : ℂ).re) ^ (2 * m)
        ∂TauCeti.haarProb (ℕ → Circle)) ≤ (m.factorial : ℝ) * (∑ p ∈ P, (c p) ^ 2) ^ m := by
  simpa only [pow_one] using integral_re_primePowSum_pow_le hP le_rfl c m
private lemma sum_inv_sq_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 := by
  set N := S.sup id
  have htel (k : ℕ) : ∑ n ∈ Icc 2 (k + 2), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
      1 - 1 / ((k + 2 : ℕ) : ℝ) := by
    induction k with | zero => norm_num | succ k ih =>
      rw [sum_Icc_succ_top (by omega : 2 ≤ k + 3), ih]; push_cast; ring
  refine ((sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_Icc.mpr ⟨hS p hp,
    (le_sup (f := id) hp).trans (Nat.le_add_right _ 2)⟩) fun _ _ _ ↦ by positivity).trans
    (sum_le_sum fun n hn ↦ ?_)).trans (by rw [htel N]; exact sub_le_self _ (by positivity))
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr (mem_Icc.mp hn).1
  rw [div_sub_div _ _ (by linarith) (by linarith), one_mul, mul_one,
    div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
private lemma sum_kirilaWeight_sq_div_le {T Y : ℝ} {l j : ℕ} (hl : 1 ≤ l) (hlj : l ≤ j)
    (hT : Real.exp (Real.exp 25) ≤ T) {B : ℝ} (hB : ∑ p ∈ primeBlock l T, (1 : ℝ) / p ≤ B) :
    ∑ p ∈ primeBlock l T, (kirilaWeight Y j T p / sqrt p) ^ 2 ≤ B := by
  obtain ⟨_, hT1, hTe, _⟩ := T_bounds_of_exp_exp_25 hT; refine (sum_le_sum fun p hp ↦ ?_).trans hB
  have hm := (mem_primeBlock_iff hl hT1).mp hp
  have hw0 := kirilaWeight_nonneg (Y := Y) hT1
    (hm.2.2.trans (rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hlj T)))
  have hw1 := kirilaWeight_prime_le_one (Y := Y) (hl.trans hlj) hTe hm.1
  rw [div_pow, sq_sqrt (Nat.cast_nonneg p)]
  exact div_le_div_of_nonneg_right (by nlinarith only [hw0, hw1]) (Nat.cast_nonneg p)
private noncomputable abbrev primeSqSet (Y T : ℝ) : Finset ℕ := (primeBlock 1 T).filter
  (fun p ↦ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha 1 T)
private lemma sum_kirilaWeight_primeSq_le {T Y : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hT : Real.exp (Real.exp 25) ≤ T) :
    ∑ p ∈ primeSqSet Y T, (kirilaWeight Y j T (p ^ 2) / (p : ℝ)) ^ 2 ≤ 1 := by
  obtain ⟨_, hT1, hTe, _⟩ := T_bounds_of_exp_exp_25 hT
  refine (sum_le_sum fun p hp ↦ ?_).trans
    (sum_inv_sq_le_one fun p hp ↦ (prime_of_mem_primeBlock (mem_filter.mp hp).1).two_le)
  obtain ⟨hpm, _, hp2⟩ := mem_filter.mp hp
  have hw0 := kirilaWeight_nonneg (Y := Y) hT1
    (hp2.trans (rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hj T)))
  have hw_h := kirilaWeight_prime_sq_le_half (Y := Y) hj hTe (prime_of_mem_primeBlock hpm)
  rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith only [hw0, hw_h]) (sq_nonneg _)
private lemma randKirilaSum_one_split (Y : ℝ) (j : ℕ) {T : ℝ} (hT : 1 < T) (x : ℕ → Circle) :
    randKirilaSum Y 1 j T x =
      (∑ p ∈ primeBlock 1 T, (kirilaWeight Y j T p / sqrt p) * (steinhausChar p x : ℂ).re) +
      ∑ p ∈ primeSqSet Y T, (kirilaWeight Y j T (p ^ 2) / (p : ℝ)) *
        (steinhausChar (p ^ 2) x : ℂ).re := by
  rw [randKirilaSum_one_eq_sum_primeBlock Y j hT x, sum_add_distrib, ← sum_filter]
  congr 2; ext p; rw [steinhausChar_pow_coe]
/-- Exact Parseval `2m`-th moment bound for `randKirilaSum Y l j T` when `2 ≤ l`. -/
theorem integral_randKirilaSum_pow_le_sum {T Y : ℝ} (hY : Y ≤ Real.log T) {l j : ℕ} (hl : 2 ≤ l)
    (hT : Real.exp (Real.exp 25) ≤ T) (m : ℕ) :
    (∫ x : ℕ → Circle, (randKirilaSum Y l j T x) ^ (2 * m) ∂TauCeti.haarProb (ℕ → Circle)) ≤
      (m.factorial : ℝ) * (∑ p ∈ primeBlock l T, kirilaWeight Y j T p ^ 2 / p) ^ m := by
  rw [show (fun x : ℕ → Circle ↦ (randKirilaSum Y l j T x) ^ (2 * m)) = fun x ↦
      (∑ p ∈ primeBlock l T, (kirilaWeight Y j T p / sqrt p) * (steinhausChar p x : ℂ).re) ^
        (2 * m) from funext fun x ↦ (by rw [randKirilaSum_eq_sum_primeBlock hY hl hT x])]
  refine (integral_re_primeSum_pow_le (fun _ hp ↦ prime_of_mem_primeBlock hp)
    (fun p ↦ kirilaWeight Y j T p / sqrt p) m).trans_eq ?_
  congr 2; exact sum_congr rfl fun p _ ↦ by rw [div_pow, sq_sqrt (Nat.cast_nonneg p)]
/-- Uniform `2m`-th moment bound `≤ m! * 10 ^ m` for `randKirilaSum Y l j T` (`2 ≤ l ≤ j`). -/
theorem integral_randKirilaSum_pow_le {T Y : ℝ} (hY : Y ≤ Real.log T) {l j : ℕ} (hl : 2 ≤ l)
    (hlj : l ≤ j) (hT : Real.exp (Real.exp 25) ≤ T) (m : ℕ) :
    (∫ x : ℕ → Circle, (randKirilaSum Y l j T x) ^ (2 * m) ∂TauCeti.haarProb (ℕ → Circle)) ≤
      (m.factorial : ℝ) * 10 ^ m := by
  have hsum : ∑ p ∈ primeBlock l T, kirilaWeight Y j T p ^ 2 / p ≤ 10 := by
    simpa only [div_pow, sq_sqrt (Nat.cast_nonneg _)] using sum_kirilaWeight_sq_div_le
      (Y := Y) (by omega) hlj hT (sum_primeBlock_one_div_le_ten hl (T_bounds_of_exp_exp_25 hT).1)
  exact (integral_randKirilaSum_pow_le_sum hY hl hT m).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hsum m)
    (Nat.cast_nonneg _))
/-- First-block `2m`-th moment bound for `randKirilaSum Y 1 j T`. -/
theorem integral_randKirilaSum_one_pow_le :
    ∃ C > 0, ∀ {T Y : ℝ} {j : ℕ}, 1 ≤ j → Y ≤ Real.log T → Real.exp (Real.exp 25) ≤ T →
      ∀ m : ℕ, (∫ x : ℕ → Circle, (randKirilaSum Y 1 j T x) ^ (2 * m)
          ∂TauCeti.haarProb (ℕ → Circle)) ≤
        (m.factorial : ℝ) * (4 * (Real.log (Real.log T) + C)) ^ m := by
  obtain ⟨CM, hCM_pos, hCM⟩ := sum_primeBlock_one_one_div_le
  refine ⟨CM + 1, by linarith, fun {T Y j} hj _hY hT m ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    obtain ⟨hT10, hT1, _, hllT⟩ := T_bounds_of_exp_exp_25 hT
    let cP p := kirilaWeight Y j T p / sqrt p; let cQ p := kirilaWeight Y j T (p ^ 2) / (p : ℝ)
    let P1 x := ∑ p ∈ primeBlock 1 T, cP p * (steinhausChar p x : ℂ).re
    let Q1 x := ∑ p ∈ primeSqSet Y T, cQ p * (steinhausChar (p ^ 2) x : ℂ).re
    have hiP : Integrable (fun x ↦ P1 x ^ (2 * (k + 1))) μH := haarIntN
      (((by simpa only [P1, pow_one] using cont_re_primePowSum (primeBlock 1 T) 1 cP :
        Continuous P1)).pow _)
    have hiQ : Integrable (fun x ↦ Q1 x ^ (2 * (k + 1))) μH :=
      haarIntN ((cont_re_primePowSum (primeSqSet Y T) 2 cQ).pow _)
    have hm : (∫ x, randKirilaSum Y 1 j T x ^ (2 * (k + 1)) ∂μH) ≤
        (4 : ℝ) ^ (k + 1) * (∫ x, P1 x ^ (2 * (k + 1)) ∂μH + ∫ x, Q1 x ^ (2 * (k + 1)) ∂μH) := by
      have hm0 := integral_mono (haarIntN ((continuous_randKirilaSum Y 1 j T).pow _))
        ((hiP.add hiQ).const_mul ((4 : ℝ) ^ (k + 1))) fun x ↦ by
          dsimp only [Pi.pow_apply, Pi.add_apply]; rw [randKirilaSum_one_split Y j hT1 x]
          have h2 : (2 : ℝ) ^ (2 * (k + 1) - 1) ≤ (4 : ℝ) ^ (k + 1) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
            exact pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
          have hnn : 0 ≤ P1 x ^ (2 * (k + 1)) + Q1 x ^ (2 * (k + 1)) := by
            rw [pow_mul, pow_mul]; positivity
          exact (even_two_mul (k + 1)).add_pow_le.trans (mul_le_mul_of_nonneg_right h2 hnn)
      dsimp only [Pi.pow_apply, Pi.add_apply] at hm0
      rwa [integral_const_mul, integral_add hiP hiQ] at hm0
    have hP_bd : (∫ x, P1 x ^ (2 * (k + 1)) ∂μH) ≤
        ((k + 1).factorial : ℝ) * (Real.log (Real.log T) + CM) ^ (k + 1) :=
      (integral_re_primeSum_pow_le (fun _ hp ↦ prime_of_mem_primeBlock hp) _ (k + 1)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sum_kirilaWeight_sq_div_le (Y := Y) le_rfl hj hT (hCM hT10)) _) (Nat.cast_nonneg _))
    have hQ_bd : (∫ x, Q1 x ^ (2 * (k + 1)) ∂μH) ≤ ((k + 1).factorial : ℝ) := by
      simpa only [Q1, one_pow, mul_one] using
        (integral_re_primePowSum_pow_le (fun _ hp ↦ prime_of_mem_primeBlock (mem_filter.mp hp).1)
          (by decide : 1 ≤ 2) cQ (k + 1)).trans (mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _)
              (sum_kirilaWeight_primeSq_le (Y := Y) hj hT) (k + 1)).trans_eq (one_pow _))
            (Nat.cast_nonneg _))
    set L := Real.log (Real.log T) + CM; have hL0 : 0 ≤ L := by linarith only [hllT, hCM_pos]
    have hsp : L ^ (k + 1) + 1 ≤ (L + 1) ^ (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 (by linarith : L ≤ L + 1) k) hL0
      have h2 : (1 : ℝ) ≤ (L + 1) ^ k := one_le_pow₀ (by linarith only [hL0])
      rw [pow_succ', pow_succ']; nlinarith only [h1, h2]
    refine hm.trans ((mul_le_mul_of_nonneg_left (add_le_add hP_bd hQ_bd)
      (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1))).trans ?_)
    have h4 : (4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) * L ^ (k + 1) +
        ((k + 1).factorial : ℝ)) = ((k + 1).factorial : ℝ) * 4 ^ (k + 1) * (L ^ (k + 1) + 1) := by
      ring
    rw [h4]; exact (mul_le_mul_of_nonneg_left hsp (by positivity)).trans_eq
      (by rw [mul_pow, Nat.succ_eq_add_one]; dsimp only [L]; ring)
private lemma integral_exp_mul_le_of_even_moment_bound {Z : (ℕ → Circle) → ℝ} (hZc : Continuous Z)
    {B : ℝ} (hB : 0 ≤ B) (hZm : ∀ m : ℕ, (∫ x, (Z x) ^ (2 * m) ∂μH) ≤ (m.factorial : ℝ) * B ^ m)
    (a : ℝ) : (∫ x, Real.exp (a * Z x) ∂μH) ≤ 2 * Real.exp (a ^ 2 * B) := by
  let F : ℕ → (ℕ → Circle) → ℝ := fun m x ↦ (a * Z x) ^ (2 * m) / ((2 * m).factorial : ℝ)
  have hF_nn m x : 0 ≤ F m x := by dsimp [F]; rw [pow_mul]; positivity
  have hfac m : (m.factorial : ℝ) / ((2 * m).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
    have hle : (m.factorial : ℝ) * m.factorial ≤ (2 * m).factorial := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega : m ≤ 2 * m))).trans_eq
        (by rw [← mul_assoc]; simpa [two_mul] using
          Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m))
    rwa [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]
  have hF_bd m : ∫ x, ‖F m x‖ ∂μH ≤ (a ^ 2 * B) ^ m / (m.factorial : ℝ) := by
    simp_rw [Real.norm_of_nonneg (hF_nn m _),
      show ∀ x, F m x = (a ^ (2 * m) / ((2 * m).factorial : ℝ)) * (Z x) ^ (2 * m)
        from fun x ↦ by dsimp [F]; rw [mul_pow]; ring, integral_const_mul]
    calc _ ≤ (a ^ (2 * m) / ((2 * m).factorial : ℝ)) * ((m.factorial : ℝ) * B ^ m) :=
          mul_le_mul_of_nonneg_left (hZm m)
            (div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))
      _ = ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) * (a ^ 2 * B) ^ m := by
          rw [pow_mul a 2 m, mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hfac m) (by positivity)).trans_eq (by ring)
  have hE : HasSum (fun m : ℕ ↦ (a ^ 2 * B) ^ m / (m.factorial : ℝ)) (Real.exp (a ^ 2 * B)) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (a ^ 2 * B)
  have hF_sum : Summable fun m ↦ ∫ x, ‖F m x‖ ∂μH :=
    .of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bd hE.summable
  have hcosh_le : ∫ x, Real.cosh (a * Z x) ∂μH ≤ Real.exp (a ^ 2 * B) := by
    simp_rw [Real.cosh_eq_tsum]; change (∫ x, ∑' m, F m x ∂μH) ≤ Real.exp (a ^ 2 * B)
    rw [← integral_tsum_of_summable_integral_norm
      (fun m ↦ (haarIntN (((continuous_const.mul hZc).pow (2 * m)).div_const _) :
        Integrable (F m) μH)) hF_sum]
    have hF_sum' : Summable fun m ↦ ∫ x, F m x ∂μH := by
      simpa only [Real.norm_of_nonneg (hF_nn _ _)] using hF_sum
    exact (hF_sum'.tsum_le_tsum (fun m ↦ by
      simpa only [Real.norm_of_nonneg (hF_nn m _)] using hF_bd m) hE.summable).trans_eq hE.tsum_eq
  have hi1 : Integrable (fun x ↦ Real.exp (a * Z x)) μH :=
    haarIntN (Real.continuous_exp.comp ((continuous_const (y := a)).mul hZc))
  have hi2 : Integrable (fun x ↦ 2 * Real.cosh (a * Z x)) μH := haarIntN
    ((continuous_const (y := (2 : ℝ))).mul
      (Real.continuous_cosh.comp ((continuous_const (y := a)).mul hZc)))
  have hm := integral_mono hi1 hi2 fun x ↦ by
    rw [Real.cosh_eq]; linarith only [Real.exp_pos (-(a * Z x))]
  rw [integral_const_mul] at hm; exact hm.trans (mul_le_mul_of_nonneg_left hcosh_le zero_le_two)
/-- Sub-Gaussian exponential moment bound for prime Steinhaus sums. -/
theorem integral_exp_mul_norm_primeSum_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (c : ℕ → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℕ → Circle, Real.exp (a * ‖∑ p ∈ P, c p * (steinhausChar p x : ℂ)‖)
        ∂TauCeti.haarProb (ℕ → Circle)) ≤ 2 * Real.exp (a ^ 2 * ∑ p ∈ P, ‖c p‖ ^ 2) := by
  have _ := ha; simpa only [pow_one] using integral_exp_mul_le_of_even_moment_bound
    (cont_primePowSum P 1 c).norm (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun m ↦ integral_norm_primePowSum_pow_le hP le_rfl c m) a
private lemma integral_exp_mul_abs_re_primePowSum_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {e : ℕ} (he : 1 ≤ e) (c : ℕ → ℝ) {B : ℝ} (hB : ∑ p ∈ P, (c p) ^ 2 ≤ B)
    {a : ℝ} (_ha : 0 ≤ a) :
    (∫ x, Real.exp (a * |∑ p ∈ P, c p * (steinhausChar (p ^ e) x : ℂ).re|) ∂μH) ≤
      2 * Real.exp (a ^ 2 * B) :=
  integral_exp_mul_le_of_even_moment_bound (cont_re_primePowSum P e c).abs
    ((sum_nonneg fun _ _ ↦ sq_nonneg _).trans hB) (fun m ↦ by
      rw [integral_congr_ae (Eventually.of_forall fun x ↦ by rw [pow_mul, sq_abs, ← pow_mul])]
      exact (integral_re_primePowSum_pow_le hP he c m).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) hB m) (Nat.cast_nonneg _))) a
/-- Global exponential upper bound `‖truncExp ℓ z‖ ≤ Real.exp ‖z‖`. -/
theorem norm_truncExp_le_exp_norm (ℓ : ℝ) (z : ℂ) : ‖truncExp ℓ z‖ ≤ Real.exp ‖z‖ := by
  rw [truncExp_def]; refine (norm_sum_le _ _).trans ?_
  calc _ = ∑ r ∈ range (⌈ℓ⌉₊ + 1), ‖z‖ ^ r / (r.factorial : ℝ) :=
        sum_congr rfl fun r _ ↦ by rw [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ Real.exp ‖z‖ := sum_le_exp_of_nonneg (norm_nonneg z) _
/-- Quantitative truncated-exponential bound whenever `‖z‖ ≤ ⌈ℓ⌉₊ / exp 2`. -/
theorem norm_truncExp_le_of_norm_le {ℓ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ (⌈ℓ⌉₊ : ℝ) / Real.exp 2) :
    ‖truncExp ℓ z‖ ≤ (1 + (1 / 2 : ℝ) ^ ⌈ℓ⌉₊) * Real.exp z.re := by
  set r := ⌈ℓ⌉₊; set A := Real.exp (-2 : ℝ)
  have hzA : ‖z‖ ≤ (r : ℝ) * A := by simpa only [A, Real.exp_neg, div_eq_mul_inv] using hz
  have hdiv : ‖z‖ / (((r + 1).succ : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _)) two_pos]
    have hA : 2 * A ≤ 1 := by
      dsimp only [A]; rw [Real.exp_neg]
      nlinarith only [add_one_le_exp (2 : ℝ), mul_inv_cancel₀ (Real.exp_pos 2).ne']
    have hr1 : (r : ℝ) ≤ (((r + 1).succ : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ (r + 1).succ)
    nlinarith only [hzA, hA, hr1, norm_nonneg z]
  have hb := Complex.exp_bound' (x := z) (n := r + 1) hdiv; rw [← truncExp_def] at hb
  have htri : ‖truncExp ℓ z‖ ≤ Real.exp z.re + ‖z‖ ^ (r + 1) / ((r + 1).factorial : ℝ) * 2 := by
    have h1 : ‖truncExp ℓ z‖ ≤ ‖Complex.exp z - truncExp ℓ z‖ + ‖Complex.exp z‖ := by
      simpa [norm_sub_rev] using norm_add_le (truncExp ℓ z - Complex.exp z) (Complex.exp z)
    rw [Complex.norm_exp] at h1; linarith only [hb, h1]
  have hpow : ‖z‖ ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ Real.exp (r + 1) * A ^ (r + 1) := by
    have h1 : (r : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ Real.exp (r + 1) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.le_succ r)) _) (Nat.cast_nonneg _)).trans
        (by rw [← Nat.cast_add_one]
            exact Real.pow_div_factorial_le_exp ((r + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) (r + 1))
    exact ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzA _)
      (Nat.cast_nonneg _)).trans_eq (by rw [mul_pow]; ring)).trans
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  have h1le : 1 ≤ Real.exp ((r : ℝ) * A) * Real.exp z.re := by
    rw [← Real.exp_add, one_le_exp_iff]
    linarith only [(neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hzA)]
  have h2e : 2 * Real.exp 1 * A ≤ 1 := by
    dsimp only [A]; rw [mul_assoc, ← Real.exp_add, show (1 : ℝ) + -2 = -1 by norm_num]
    linarith only [exp_neg_one_lt_half]
  have hstep : Real.exp (1 + A) * A ≤ 1 / 2 := by
    have hn2 : A < 1 / 7 := by
      dsimp only [A]; rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
      nlinarith only [exp_neg_one_lt_d9, (Real.exp_pos (-1 : ℝ)).le]
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hn2, log_two_lt_d9] :
      1 + A + -2 ≤ -Real.log 2)).trans_eq (by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div])
  have herr : ‖z‖ ^ (r + 1) / ((r + 1).factorial : ℝ) * 2 ≤ (1 / 2 : ℝ) ^ r * Real.exp z.re := by
    have hmul := (mul_le_mul_of_nonneg_right hpow zero_le_two).trans
      (le_mul_of_one_le_right (by positivity) h1le)
    have hep : Real.exp (r : ℝ) * Real.exp ((r : ℝ) * A) = Real.exp (1 + A) ^ r := by
      rw [← Real.exp_add, show (r : ℝ) + (r : ℝ) * A = (r : ℝ) * (1 + A) by ring, Real.exp_nat_mul]
    calc _ ≤ (2 * Real.exp 1 * A) * (Real.exp (1 + A) * A) ^ r * Real.exp z.re :=
          hmul.trans_eq (by rw [Real.exp_add (r : ℝ) 1, pow_succ A r, mul_pow, ← hep]; ring)
      _ ≤ 1 * (1 / 2 : ℝ) ^ r * Real.exp z.re := by gcongr
      _ = _ := by rw [one_mul]
  linarith only [htri, herr]

private noncomputable abbrev rblkSq (k : ℝ) (l j : ℕ) (T Y : ℝ) (x : ℕ → Circle) : ℝ :=
  ‖truncExp (randBlockDegG l T) (randKirilaSum Y l j T x : ℂ) *
    randBlockPoly k l T x (k - 1)‖ ^ 2
private noncomputable abbrev rblkGood (k : ℝ) (l j : ℕ) (T Y : ℝ) (x : ℕ → Circle) : ℝ :=
  Real.exp (2 * randKirilaSum Y l j T x + 2 * (k - 1) * (randPrimePoly l T x).re)
private noncomputable abbrev rblkBessel (Y : ℝ) (l j : ℕ) (k T : ℝ) : ℝ :=
  ∏ p ∈ primeBlock l T, Real.besselI 0 (2 * (kirilaWeight Y j T p + (k - 1)) / Real.sqrt p)
private lemma int_rblkSq (k : ℝ) (l j : ℕ) (T Y : ℝ) : Integrable (rblkSq k l j T Y) μH :=
  have hc : Continuous (fun x : ℕ → Circle ↦
      truncExp (randBlockDegG l T : ℝ) (randKirilaSum Y l j T x : ℂ)) :=
    (continuous_finsetSum (range (⌈(randBlockDegG l T : ℝ)⌉₊ + 1)) fun r _ ↦
      ((Complex.continuous_ofReal.comp (continuous_randKirilaSum Y l j T)).pow r).div_const
        _).congr fun _ ↦ (truncExp_def _ _).symm
  haarIntN ((hc.mul (continuous_randBlockPoly k l T (k - 1))).norm.pow 2)
private lemma int_rblkGood (k : ℝ) (l j : ℕ) (T Y : ℝ) : Integrable (rblkGood k l j T Y) μH :=
  haarIntN (Real.continuous_exp.comp ((continuous_const.mul (continuous_randKirilaSum Y l j T)).add
    (continuous_const.mul (Complex.continuous_re.comp (continuous_randPrimePoly l T)))))
private lemma int_exp_abs_re_sum (P : Finset ℕ) (e : ℕ) (c : ℕ → ℝ) (a : ℝ) : Integrable
    (fun x ↦ Real.exp (a * |∑ p ∈ P, c p * (steinhausChar (p ^ e) x : ℂ).re|)) μH :=
  haarIntN (Real.continuous_exp.comp (continuous_const.mul (cont_re_primePowSum P e c).abs))
private lemma int_exp_norm_poly (k : ℝ) (l : ℕ) (T a : ℝ) :
    Integrable (fun x ↦ Real.exp (a * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l T x‖)) μH :=
  haarIntN (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.mul (continuous_randPrimePoly l T)).norm))
private lemma exp_max_two_le {c a b : ℝ} :
    Real.exp (c * max a b) ≤ Real.exp (c * a) + Real.exp (c * b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith only [Real.exp_pos (c * a)]
  · rw [max_eq_left h]; linarith only [Real.exp_pos (c * b)]
private lemma randPrimePoly_re (l : ℕ) (T : ℝ) (x : ℕ → Circle) : (randPrimePoly l T x).re =
    ∑ p ∈ primeBlock l T, (1 / sqrt p) * (steinhausChar p x : ℂ).re := by
  rw [randPrimePoly_def, Complex.re_sum]; exact sum_congr rfl fun _ _ ↦ Complex.re_ofReal_mul _ _
private lemma integral_rblkSq_le {k T Y α_c G_bd t_c C_tl : ℝ} {l j : ℕ} {Tl : (ℕ → Circle) → ℝ}
    (hTi : Integrable Tl μH) (hα : 0 ≤ α_c) (hC : 0 ≤ C_tl)
    (hpt : ∀ x, rblkSq k l j T Y x ≤ α_c * rblkGood k l j T Y x + t_c * Tl x)
    (hgm : (∫ x, rblkGood k l j T Y x ∂μH) ≤ G_bd * rblkBessel Y l j k T)
    (htl : t_c * (∫ x, Tl x ∂μH) ≤ C_tl) :
    (∫ x, rblkSq k l j T Y x ∂μH) ≤ (α_c * G_bd + C_tl) * rblkBessel Y l j k T := by
  have hm := integral_mono (int_rblkSq k l j T Y)
    (((int_rblkGood k l j T Y).const_mul α_c).add (hTi.const_mul t_c)) hpt
  dsimp only [Pi.add_apply] at hm
  rw [integral_add (f := fun x ↦ α_c * rblkGood k l j T Y x) (g := fun x ↦ t_c * Tl x)
    ((int_rblkGood k l j T Y).const_mul _) (hTi.const_mul _),
    integral_const_mul, integral_const_mul] at hm
  have h1 : 1 ≤ rblkBessel Y l j k T := prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
    (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ ↦ one_le_besselI_zero_left _
  exact (hm.trans (add_le_add (mul_le_mul_of_nonneg_left hgm hα)
    (htl.trans (le_mul_of_one_le_right hC h1)))).trans_eq (by ring)
private lemma integral_exp_k_sub_one_randPrimePoly_le {k T B a : ℝ} {l : ℕ} (hk0 : 0 < k)
    (hk2 : k ≤ 1 / 2) (ha : 0 ≤ a) (hB : ∑ p ∈ primeBlock l T, (1 : ℝ) / p ≤ B) :
    (∫ x, Real.exp (a * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l T x‖) ∂μH) ≤
      2 * Real.exp (a ^ 2 * B) := by
  simp_rw [show ∀ x, ((k - 1 : ℝ) : ℂ) * randPrimePoly l T x = ∑ p ∈ primeBlock l T,
      (((k - 1) / sqrt p : ℝ) : ℂ) * (steinhausChar p x : ℂ) from fun x ↦ by
    rw [randPrimePoly_def, mul_sum]; exact sum_congr rfl fun _ _ ↦ by push_cast; ring]
  refine (integral_exp_mul_norm_primeSum_le (fun _ hp ↦ prime_of_mem_primeBlock hp) _ ha).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((sum_le_sum
      fun p _ ↦ by
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          sq_sqrt (Nat.cast_nonneg p)]
        exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg p)).trans hB)
      (sq_nonneg a))) zero_le_two)
private lemma randBlock_sq_le_good_add_bad {k T Y α_c t a c : ℝ} {l j : ℕ} {x : ℕ → Circle}
    (hα : 1 + 15 * (1 / 2 : ℝ) ^ min (randBlockDegG l T) (blockDeg k l T) ≤ α_c)
    (hc : 0 ≤ c) (M : ℝ)
    (hbad_t : ¬(|randKirilaSum Y l j T x| ≤ (randBlockDegG l T : ℝ) / Real.exp 2 ∧
      ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l T x‖ ≤ (blockDeg k l T : ℝ) / Real.exp 2) → t < M)
    (hbad_bd : 2 * |randKirilaSum Y l j T x| + 2 * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l T x‖ ≤
      a * M) : rblkSq k l j T Y x ≤
      α_c * rblkGood k l j T Y x + Real.exp (-c * t) * Real.exp ((a + c) * M) := by
  by_cases hg : |randKirilaSum Y l j T x| ≤ (randBlockDegG l T : ℝ) / Real.exp 2 ∧
      ‖((k - 1 : ℝ) : ℂ) * randPrimePoly l T x‖ ≤ (blockDeg k l T : ℝ) / Real.exp 2
  · set R := randBlockDegG l T; set K := blockDeg k l T; set s := (1 / 2 : ℝ) ^ min R K
    have hbG := norm_truncExp_le_of_norm_le (ℓ := (R : ℝ)) (z := (randKirilaSum Y l j T x : ℂ))
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hg.1)
    simp only [Nat.ceil_natCast, Complex.ofReal_re] at hbG
    have hbP := norm_truncExp_le_of_norm_le
      (ℓ := Real.exp 2 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)))
      (by simpa only [← blockDeg_def] using hg.2)
    rw [← blockDeg_def, ← randBlockPoly_def, Complex.re_ofReal_mul] at hbP
    have hmul : ‖truncExp (R : ℝ) (randKirilaSum Y l j T x : ℂ) * randBlockPoly k l T x (k - 1)‖ ≤
        (1 + (1 / 2 : ℝ) ^ R) * (1 + (1 / 2 : ℝ) ^ K) *
          Real.exp (randKirilaSum Y l j T x + (k - 1) * (randPrimePoly l T x).re) :=
      (norm_mul_le _ _).trans ((mul_le_mul hbG hbP (norm_nonneg _) (by positivity)).trans_eq
        (by rw [Real.exp_add]; dsimp only [K]; ring))
    have hsq : rblkSq k l j T Y x ≤
        ((1 + (1 / 2 : ℝ) ^ R) * (1 + (1 / 2 : ℝ) ^ K)) ^ 2 * rblkGood k l j T Y x :=
      (pow_le_pow_left₀ (norm_nonneg _) hmul 2).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hR := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (min_le_left R K)
    have hK := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (min_le_right R K)
    have h3sq := pow_le_pow_left₀ (by positivity) (by nlinarith only [hs0, hs1, hR, hK,
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R), (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K)] :
      (1 + (1 / 2 : ℝ) ^ R) * (1 + (1 / 2 : ℝ) ^ K) ≤ 1 + 3 * s) 2
    have h15 : ((1 + (1 / 2 : ℝ) ^ R) * (1 + (1 / 2 : ℝ) ^ K)) ^ 2 ≤ 1 + 15 * s := by
      nlinarith only [hs0, hs1, h3sq]
    have hgood := hsq.trans (mul_le_mul_of_nonneg_right h15 (Real.exp_pos _).le)
    exact (hgood.trans (mul_le_mul_of_nonneg_right hα (Real.exp_pos _).le)).trans
      (le_add_of_nonneg_right (by positivity))
  · have h1 := (norm_truncExp_le_exp_norm (randBlockDegG l T : ℝ)
      (randKirilaSum Y l j T x : ℂ)).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
    have h2 := norm_truncExp_le_exp_norm (Real.exp 2 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)))
      (((k - 1 : ℝ) : ℂ) * randPrimePoly l T x); rw [← randBlockPoly_def] at h2
    have hsq := ((pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans ((mul_le_mul h1 h2
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)) 2).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)).trans (Real.exp_le_exp.mpr hbad_bd)
    have h1e : 1 ≤ Real.exp (-c * t) * Real.exp (c * M) := by
      rw [← Real.exp_add, one_le_exp_iff]; nlinarith only [hbad_t hg, hc]
    exact ((hsq.trans (le_mul_of_one_le_right (Real.exp_pos _).le h1e)).trans_eq (by
      rw [mul_left_comm, ← Real.exp_add, show a * M + c * M = (a + c) * M by ring])).trans
      (le_add_of_nonneg_left (mul_nonneg (le_trans (by positivity) hα) (Real.exp_pos _).le))
/-- Per-block Steinhaus expectation bound for `2 ≤ l ≤ j` with an absolute constant `C₁ > 0`. -/
theorem integral_randBlock_exp_two_le :
    ∃ C₁ > 0, ∀ {k T Y : ℝ} {l j : ℕ}, 0 < k → k ≤ 1 / 2 → 2 ≤ l → l ≤ j →
      Y ≤ Real.log T → Real.exp (Real.exp 25) ≤ T →
      (∫ x : ℕ → Circle,
          ‖truncExp (randBlockDegG l T) (randKirilaSum Y l j T x : ℂ) *
            randBlockPoly k l T x (k - 1)‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) ≤
        (1 + C₁ * (1 / 2 : ℝ) ^ min (randBlockDegG l T) (blockDeg k l T)) *
          ∏ p ∈ primeBlock l T,
            Real.besselI 0 (2 * (kirilaWeight Y j T p + (k - 1)) / Real.sqrt p) := by
  refine ⟨15 + 4 * Real.exp 2560, by positivity, fun {k T Y l j} hk0 hk2 hl hlj hY hT ↦ ?_⟩
  set P := primeBlock l T; set m := min (randBlockDegG l T) (blockDeg k l T)
  set G := randKirilaSum Y l j T; set Q := randPrimePoly l T
  obtain ⟨hT10, _, _, _⟩ := T_bounds_of_exp_exp_25 hT
  let T₁ x := Real.exp (16 * |G x|); let T₂ x := Real.exp (16 * ‖((k - 1 : ℝ) : ℂ) * Q x‖)
  have hT1i : Integrable T₁ μH := haarIntN
    (Real.continuous_exp.comp (continuous_const.mul (continuous_randKirilaSum Y l j T).abs))
  have hT2i : Integrable T₂ μH := int_exp_norm_poly k l T 16
  have hpt x : rblkSq k l j T Y x ≤ (1 + 15 * (1 / 2 : ℝ) ^ m) * rblkGood k l j T Y x +
      Real.exp (-12 * ((m : ℝ) / Real.exp 2)) * (T₁ x + T₂ x) :=
    ((randBlock_sq_le_good_add_bad le_rfl (by norm_num : (0 : ℝ) ≤ 12)
      (max |G x| ‖((k - 1 : ℝ) : ℂ) * Q x‖) (t := (m : ℝ) / Real.exp 2) (a := 4) (fun hg ↦ by
        rw [not_and_or, not_le, not_le] at hg; rcases hg with hG | hP
        · exact ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _))
            (Real.exp_pos _).le).trans_lt hG).trans_le (le_max_left _ _)
        · exact ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
            (Real.exp_pos _).le).trans_lt hP).trans_le (le_max_right _ _))
      (by linarith only [le_max_left |G x| ‖((k - 1 : ℝ) : ℂ) * Q x‖,
        le_max_right |G x| ‖((k - 1 : ℝ) : ℂ) * Q x‖])).trans_eq (by
      rw [show (4 + 12 : ℝ) = 16 by norm_num])).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left exp_max_two_le (Real.exp_pos _).le))
  have hG16 : (∫ x, T₁ x ∂μH) ≤ 2 * Real.exp 2560 := by
    rw [show T₁ = fun x ↦ Real.exp (16 * |∑ p ∈ P, (kirilaWeight Y j T p / sqrt p) *
        (steinhausChar (p ^ 1) x : ℂ).re|) from funext fun x ↦ (by
      dsimp only [T₁]; simp only [pow_one]
      exact congrArg (fun u ↦ Real.exp (16 * |u|)) (randKirilaSum_eq_sum_primeBlock hY hl hT x))]
    exact (integral_exp_mul_abs_re_primePowSum_le (fun _ hp ↦ prime_of_mem_primeBlock hp) le_rfl
      _ (sum_kirilaWeight_sq_div_le (Y := Y) (by omega) hlj hT
        (sum_primeBlock_one_div_le_ten hl hT10)) (by norm_num)).trans_eq (by norm_num)
  have hQ16 : (∫ x, T₂ x ∂μH) ≤ 2 * Real.exp 2560 := (integral_exp_k_sub_one_randPrimePoly_le
    hk0 hk2 (by norm_num) (sum_primeBlock_one_div_le_ten hl hT10)).trans_eq (by norm_num)
  have hgood : (∫ x, rblkGood k l j T Y x ∂μH) ≤ 1 * rblkBessel Y l j k T := by
    rw [one_mul, show rblkGood k l j T Y = fun x ↦ ∏ p ∈ P, Real.exp ((2 * (kirilaWeight Y j T p +
        (k - 1)) / sqrt p) * (x (Nat.primeCounting p - 1) : ℂ).re) from funext fun x ↦ (by
      dsimp only [rblkGood]; rw [← Real.exp_sum, randKirilaSum_eq_sum_primeBlock hY hl hT x,
        randPrimePoly_re, mul_sum, mul_sum, ← sum_add_distrib]
      exact congrArg Real.exp (sum_congr rfl fun p hp ↦ by
        rw [steinhausChar_prime_eq_apply (prime_of_mem_primeBlock hp) x]; ring)),
      integral_prod_primes_haarProb (fun _ hp ↦ prime_of_mem_primeBlock hp)
        (fun p w ↦ Real.exp ((2 * (kirilaWeight Y j T p + (k - 1)) / sqrt p) * (w : ℂ).re))
        (fun _ _ ↦ Real.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_re.comp cont_circle_coe)))]
    exact (prod_congr rfl fun _ _ ↦ circle_integral_exp_cos_eq_besselI _).le
  have htl : Real.exp (-12 * ((m : ℝ) / Real.exp 2)) * (∫ x, (T₁ x + T₂ x) ∂μH) ≤
      4 * Real.exp 2560 * (1 / 2 : ℝ) ^ m := by
    have he2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [exp_one_lt_d9, Real.exp_pos 1]
    have hlog2 : Real.log 2 ≤ 12 / Real.exp 2 := (le_div_iff₀ (Real.exp_pos 2)).mpr
      (by nlinarith only [he2, log_two_lt_d9, (Real.exp_pos 2).le])
    have hexp1 : Real.exp (-(12 / Real.exp 2)) ≤ 1 / 2 := (Real.exp_le_exp.mpr
      (neg_le_neg hlog2)).trans_eq (by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div])
    have hexp12 : Real.exp (-12 * ((m : ℝ) / Real.exp 2)) ≤ (1 / 2 : ℝ) ^ m := by
      rw [show (-12 : ℝ) * ((m : ℝ) / Real.exp 2) = (m : ℝ) * (-(12 / Real.exp 2)) by ring,
        Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 m
    rw [integral_add (f := T₁) (g := T₂) hT1i hT2i]
    exact (mul_le_mul hexp12 (add_le_add hG16 hQ16) (add_nonneg (integral_nonneg fun _ ↦
      (Real.exp_pos _).le) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) (by positivity)).trans_eq
      (by ring)
  exact (integral_rblkSq_le (hT1i.add hT2i) (by positivity) (by positivity) hpt hgood htl).trans_eq
    (by ring)
private lemma integral_randBlock_one_good_le {k T Y : ℝ} {j : ℕ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2)
    (hj : 1 ≤ j) (hT : Real.exp (Real.exp 25) ≤ T) :
    (∫ x, rblkGood k 1 j T Y x ∂μH) ≤ Real.exp 3 * rblkBessel Y 1 j k T := by
  obtain ⟨_, hT1, hTe, _⟩ := T_bounds_of_exp_exp_25 hT; set S1 := primeBlock 1 T
  let ap p := 2 * (kirilaWeight Y j T p + (k - 1)) / sqrt p
  let bp p := if ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha 1 T
    then 2 * kirilaWeight Y j T (p ^ 2) / (p : ℝ) else 0
  rw [show rblkGood k 1 j T Y = fun x ↦ ∏ p ∈ S1, Real.exp (ap p *
      (x (Nat.primeCounting p - 1) : ℂ).re + bp p * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re)
      from funext fun x ↦ (by
    dsimp only [rblkGood]; rw [← Real.exp_sum, randKirilaSum_one_eq_sum_primeBlock Y j hT1 x,
      randPrimePoly_re, mul_sum, mul_sum, ← sum_add_distrib]
    exact congrArg Real.exp (sum_congr rfl fun p hp ↦ by
      rw [steinhausChar_prime_eq_apply (prime_of_mem_primeBlock hp) x]; dsimp only [ap, bp]
      split_ifs <;> ring)),
    integral_prod_primes_haarProb (fun _ hp ↦ prime_of_mem_primeBlock hp)
      (fun p w ↦ Real.exp (ap p * (w : ℂ).re + bp p * ((w : ℂ) ^ 2).re)) (fun _ _ ↦
        Real.continuous_exp.comp ((continuous_const.mul (Complex.continuous_re.comp
          cont_circle_coe)).add (continuous_const.mul
            (Complex.continuous_re.comp (cont_circle_coe.pow 2)))))]
  have hterm p (hp : p ∈ S1) : (∫ w : Circle, Real.exp (ap p * (w : ℂ).re +
      bp p * ((w : ℂ) ^ 2).re) ∂TauCeti.haarProb Circle) ≤
        Real.exp (3 / (p : ℝ) ^ 2) * besselI 0 (ap p) := by
    have hm := (mem_primeBlock_iff le_rfl hT1).mp hp
    have hw0 := kirilaWeight_nonneg (Y := Y) hT1
      (hm.2.2.trans (rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hj T)))
    have ha_sq : ap p ^ 2 ≤ 4 / (p : ℝ) := by
      dsimp only [ap]; rw [div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg p)]
      exact div_le_div_of_nonneg_right (by
        nlinarith only [hw0, kirilaWeight_prime_le_one (Y := Y) hj hTe hm.1, hk0, hk2])
        (Nat.cast_nonneg p)
    have hb_bd : 0 ≤ bp p ∧ bp p ≤ 1 / (p : ℝ) := by
      dsimp only [bp]; split_ifs with hc
      · have hw20 := kirilaWeight_nonneg (Y := Y) hT1
          (hc.2.trans (rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hj T)))
        exact ⟨by positivity, div_le_div_of_nonneg_right
          (by linarith only [kirilaWeight_prime_sq_le_half (Y := Y) hj hTe hm.1])
          (Nat.cast_nonneg p)⟩
      · exact ⟨le_rfl, by positivity⟩
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hm.1.two_le
    have hb_abs : |bp p| ≤ 1 := by
      rw [abs_of_nonneg hb_bd.1]
      exact hb_bd.2.trans ((div_le_one (by linarith)).mpr (by linarith))
    have hb2 : bp p ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ hb_bd.1 hb_bd.2 2
    have hba := mul_le_mul hb_bd.2 (div_le_div_of_nonneg_right ha_sq (by norm_num : (0 : ℝ) ≤ 8))
      (by positivity) (by positivity)
    have hbr : 1 + |bp p| * (ap p ^ 2 / 8) + 2 * bp p ^ 2 ≤ Real.exp (3 / (p : ℝ) ^ 2) := by
      rw [abs_of_nonneg hb_bd.1]; linarith only [add_one_le_exp (3 / (p : ℝ) ^ 2), hb2, hba,
        show (1 / (p : ℝ)) * ((4 / (p : ℝ)) / 8) = 1 / 2 * (1 / (p : ℝ) ^ 2) by ring,
        (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2),
        show 3 / (p : ℝ) ^ 2 = 3 * (1 / (p : ℝ) ^ 2) by ring]
    exact (circle_integral_exp_cos_add_cos_two_le hb_abs).trans
      (mul_le_mul_of_nonneg_right hbr (besselI_zero_left_pos _).le)
  refine (prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) hterm).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (prod_nonneg fun _ _ ↦ (besselI_zero_left_pos _).le)
  rw [show ∑ p ∈ S1, 3 / (p : ℝ) ^ 2 = 3 * ∑ p ∈ S1, 1 / (p : ℝ) ^ 2 from by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
  linarith only [sum_inv_sq_le_one (S := S1) fun _ hp ↦ (prime_of_mem_primeBlock hp).two_le]
/-- First-block Steinhaus expectation bound (`l = 1`, `1 ≤ j`) with `C₀ > 0` depending on `k`. -/
theorem integral_randBlock_exp_one_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ C₀ > 0, ∀ {T Y : ℝ} {j : ℕ}, 1 ≤ j → Y ≤ Real.log T → Real.exp (Real.exp 25) ≤ T →
      (∫ x : ℕ → Circle,
          ‖truncExp (randBlockDegG 1 T) (randKirilaSum Y 1 j T x : ℂ) *
            randBlockPoly k 1 T x (k - 1)‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) ≤
        C₀ * ∏ p ∈ primeBlock 1 T,
          Real.besselI 0 (2 * (kirilaWeight Y j T p + (k - 1)) / Real.sqrt p) := by
  obtain ⟨CM, hCM_pos, hCM⟩ := sum_primeBlock_one_one_div_le
  refine ⟨16 * Real.exp 3 + 6 * Real.exp (49 * CM + 49 + 49 ^ 3 / k ^ 2), by positivity,
    fun {T Y j} hj _hY hT ↦ ?_⟩
  obtain ⟨hT10, hT1, _, hL⟩ := T_bounds_of_exp_exp_25 hT; set L := Real.log (Real.log T)
  set u := sqrt L; have hu0 : 0 ≤ u := sqrt_nonneg L; have hu2 : u ^ 2 = L := sq_sqrt (by linarith)
  have ha1 : kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) = u ^ 3 := by
    rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero]
    change (1 / L ^ 2) ^ (-(3 / 4 : ℝ)) = u ^ 3
    rw [← hu2, ← pow_mul, one_div, ← rpow_natCast u 4, ← rpow_neg hu0, ← rpow_mul hu0]; norm_num
  have hR_ge := ha1 ▸ kirilaAlpha_rpow_neg_le_randBlockDegG_div 1 T
  have hK_ge : k * u ^ 3 ≤ (blockDeg k 1 T : ℝ) / Real.exp 2 := by
    rw [le_div_iff₀ (Real.exp_pos 2), blockDeg_def, ha1]
    exact (le_of_eq (by ring)).trans (Nat.le_ceil _)
  let PG x := ∑ p ∈ primeBlock 1 T, (kirilaWeight Y j T p / sqrt p) * (steinhausChar p x : ℂ).re
  let QG x := ∑ p ∈ primeSqSet Y T,
    (kirilaWeight Y j T (p ^ 2) / (p : ℝ)) * (steinhausChar (p ^ 2) x : ℂ).re
  let T₁ x := Real.exp (7 * |PG x|); let T₂ x := Real.exp (7 * |QG x|)
  let T₃ x := Real.exp (7 * ‖((k - 1 : ℝ) : ℂ) * randPrimePoly 1 T x‖)
  have hT1i : Integrable T₁ μH := by
    simpa only [T₁, PG, pow_one] using int_exp_abs_re_sum (primeBlock 1 T) 1 _ 7
  have hT2i : Integrable T₂ μH := int_exp_abs_re_sum _ 2 _ 7
  have hT3i : Integrable T₃ μH := int_exp_norm_poly k 1 T 7
  have hpt x : rblkSq k 1 j T Y x ≤
      16 * rblkGood k 1 j T Y x + Real.exp (-k * u ^ 3) * (T₁ x + T₂ x + T₃ x) := by
    set a := |PG x|; set b := |QG x|
    set c := ‖((k - 1 : ℝ) : ℂ) * randPrimePoly 1 T x‖; set M := max a (max b c)
    have hp1 : (1 / 2 : ℝ) ^ min (randBlockDegG 1 T) (blockDeg k 1 T) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hsplit := randBlock_sq_le_good_add_bad (α_c := 16) (by linarith only [hp1])
      zero_le_one M (t := k * u ^ 3) (a := 6) (fun hg ↦ by
        have hhalf : k * u ^ 3 ≤ u ^ 3 / 2 := by nlinarith only [hk2, pow_nonneg hu0 3]
        rw [not_and_or, not_le, not_le] at hg; rcases hg with hG | hP
        · have hPQ : u ^ 3 < a + b := (hR_ge.trans_lt hG).trans_le
            (by rw [randKirilaSum_one_split Y j hT1 x]; exact abs_add_le _ _)
          exact hhalf.trans_lt ((by linarith only [hPQ, le_max_left a b, le_max_right a b] :
            u ^ 3 / 2 < max a b).trans_le (max_le (le_max_left _ _)
            ((le_max_left _ _).trans (le_max_right _ _))))
        · exact (hK_ge.trans_lt hP).trans_le ((le_max_right _ _).trans (le_max_right _ _)))
      (by rw [randKirilaSum_one_split Y j hT1 x]; linarith only [abs_add_le (PG x) (QG x),
        le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)),
        (le_max_right b c).trans (le_max_right a (max b c))])
    rw [neg_one_mul, show (6 + 1 : ℝ) = 7 by norm_num,
      show -(k * u ^ 3) = -k * u ^ 3 by ring] at hsplit
    have hexp7 : Real.exp (7 * M) ≤ T₁ x + T₂ x + T₃ x := by
      dsimp only [T₁, T₂, T₃]; linarith only [exp_max_two_le (c := 7) (a := a) (b := max b c),
        exp_max_two_le (c := 7) (a := b) (b := c)]
    exact hsplit.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp7 (Real.exp_pos _).le))
  have hPG7 : (∫ x, T₁ x ∂μH) ≤ 2 * Real.exp (49 * (L + CM)) := by
    simpa only [T₁, PG, pow_one] using (integral_exp_mul_abs_re_primePowSum_le
      (fun _ hp ↦ prime_of_mem_primeBlock hp) le_rfl _ (sum_kirilaWeight_sq_div_le (Y := Y)
        le_rfl hj hT (hCM hT10)) (by norm_num : (0 : ℝ) ≤ 7)).trans_eq (by dsimp only [L]; norm_num)
  have hQG7 : (∫ x, T₂ x ∂μH) ≤ 2 * Real.exp 49 := by
    simpa only [T₂, QG] using (integral_exp_mul_abs_re_primePowSum_le
      (fun _ hp ↦ prime_of_mem_primeBlock (mem_filter.mp hp).1) (by decide : 1 ≤ 2) _
      (sum_kirilaWeight_primeSq_le (Y := Y) hj hT) (by norm_num)).trans_eq (by norm_num)
  have hP17 : (∫ x, T₃ x ∂μH) ≤ 2 * Real.exp (49 * (L + CM)) :=
    (integral_exp_k_sub_one_randPrimePoly_le hk0 hk2 (by norm_num) (hCM hT10)).trans_eq
      (by dsimp only [L]; norm_num)
  have hcubic : 49 * L - k * u ^ 3 ≤ 49 ^ 3 / k ^ 2 := by
    rw [← hu2]; rcases le_or_gt (49 : ℝ) (k * u) with hku | hku
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by linarith : 49 - k * u ≤ 0),
        show 49 * u ^ 2 - k * u ^ 3 = u ^ 2 * (49 - k * u) by ring,
        (by positivity : (0 : ℝ) ≤ 49 ^ 3 / k ^ 2)]
    · have h1 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu0 ((lt_div_iff₀' hk0).mpr hku).le 2) (by norm_num : (0 : ℝ) ≤ 49)
      linarith only [h1, show 49 * (49 / k) ^ 2 = 49 ^ 3 / k ^ 2 by ring,
        (by positivity : 0 ≤ k * u ^ 3)]
  have htl : Real.exp (-k * u ^ 3) * (∫ x, (T₁ x + T₂ x + T₃ x) ∂μH) ≤
      6 * Real.exp (49 * CM + 49 + 49 ^ 3 / k ^ 2) := by
    rw [integral_add (f := fun x ↦ T₁ x + T₂ x) (g := T₃) (hT1i.add hT2i) hT3i,
      integral_add (f := T₁) (g := T₂) hT1i hT2i]
    have hsum : (∫ x, T₁ x ∂μH) + (∫ x, T₂ x ∂μH) + (∫ x, T₃ x ∂μH) ≤
        6 * Real.exp (49 * L + 49 * CM + 49) := by
      have h1 := Real.exp_le_exp.mpr (by linarith only : 49 * (L + CM) ≤ 49 * L + 49 * CM + 49)
      have h2 := Real.exp_le_exp.mpr (by linarith only [hL, hCM_pos] : 49 ≤ 49 * L + 49 * CM + 49)
      linarith only [hPG7, hQG7, hP17, h1, h2]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hcubic])) (by norm_num)
  exact integral_rblkSq_le ((hT1i.add hT2i).add hT3i) (by norm_num) (by positivity) hpt
    (integral_randBlock_one_good_le (Y := Y) hk0 hk2 hj hT) htl
/-- Unified per-block Steinhaus expectation bound for `1 ≤ l ≤ j`. -/
theorem integral_randBlock_exp_le {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ C₀ > 0, ∃ C₁ > 0, ∀ {T Y : ℝ} {l j : ℕ}, 1 ≤ l → l ≤ j →
      Y ≤ Real.log T → Real.exp (Real.exp 25) ≤ T →
      (∫ x : ℕ → Circle,
          ‖truncExp (randBlockDegG l T) (randKirilaSum Y l j T x : ℂ) *
            randBlockPoly k l T x (k - 1)‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) ≤
        (if l = 1 then C₀ else 1) *
          (1 + C₁ * (1 / 2 : ℝ) ^ min (randBlockDegG l T) (blockDeg k l T)) *
          ∏ p ∈ primeBlock l T,
            Real.besselI 0 (2 * (kirilaWeight Y j T p + (k - 1)) / Real.sqrt p) := by
  obtain ⟨C₀, hC₀, h1⟩ := integral_randBlock_exp_one_le hk0 hk2
  obtain ⟨C₁, hC₁, h2⟩ := integral_randBlock_exp_two_le
  refine ⟨C₀, hC₀, C₁, hC₁, fun {T Y l j} hl hlj hY hT ↦ ?_⟩
  rcases eq_or_lt_of_le hl with rfl | hl2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_assoc]
    exact (h1 hlj hY hT).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (prod_nonneg fun _ _ ↦ (besselI_zero_left_pos _).le)
      (le_add_of_nonneg_right (mul_nonneg hC₁.le (by positivity)))) hC₀.le)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), one_mul]
    exact h2 hk0 hk2 hl2 hlj hY hT
private lemma sum_prod_le_prod_sum (P : Finset ℕ) (K : ℕ) (D : Finset (ℕ → ℕ))
    (hDs : ∀ d ∈ D, ∀ p, d p ≠ 0 → p ∈ P) (hDl : ∀ d ∈ D, ∀ p ∈ P, d p ≤ K)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p m, 0 ≤ f p m) :
    ∑ d ∈ D, ∏ p ∈ P, f p (d p) ≤ ∏ p ∈ P, ∑ m ∈ range (K + 1), f p m := by
  classical
  let ι : (ℕ → ℕ) → ∀ p ∈ P, ℕ := fun d p _ ↦ d p
  have hinj : Set.InjOn ι (D : Set (ℕ → ℕ)) := fun d₁ h1 d₂ h2 heq ↦ funext fun p ↦ by
    by_cases hp : p ∈ P; · exact congrFun (congrFun heq p) hp
    · exact (by_contra fun h0 ↦ hp (hDs d₁ h1 p h0) : d₁ p = 0).trans
        (by_contra fun h0 ↦ hp (hDs d₂ h2 p h0) : d₂ p = 0).symm
  rw [prod_sum, show (∑ d ∈ D, ∏ p ∈ P, f p (d p)) =
      ∑ g ∈ D.image ι, ∏ x ∈ P.attach, f x.1 (g x.1 x.2) from by
    rw [sum_image hinj]; exact sum_congr rfl fun d _ ↦ (prod_attach P fun p ↦ f p (d p)).symm]
  exact sum_le_sum_of_subset_of_nonneg (fun g hg ↦ let ⟨d, hd, hdg⟩ := mem_image.mp hg
    hdg ▸ mem_pi.mpr fun p hp ↦ mem_range.mpr (Nat.lt_succ_of_le (hDl d hd p hp)))
    fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hf _ _
/-- Exact Parseval + Bessel upper bound for `∫ ‖randBlockPoly k l T x α‖^2` for any `α : ℝ`. -/
theorem integral_norm_sq_randBlockPoly_le (k : ℝ) (l : ℕ) (T α : ℝ) :
    (∫ x : ℕ → Circle, ‖randBlockPoly k l T x α‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) ≤
      ∏ p ∈ primeBlock l T, Real.besselI 0 (2 * α / Real.sqrt p) := by
  classical
  set P := primeBlock l T; set K := blockDeg k l T; set D := (range (K + 1)).biUnion P.piAntidiag
  let a : (ℕ → ℕ) → ℂ := fun d ↦ ∏ p ∈ P, (((α / sqrt p) ^ d p / ((d p).factorial : ℝ) : ℝ) : ℂ)
  have hPp : ∀ p ∈ P, p.Prime := fun _ hp ↦ prime_of_mem_primeBlock hp
  have hDs : ∀ d ∈ D, ∀ p, d p ≠ 0 → p ∈ P := fun d hd p hp ↦
    let ⟨_, _, hdr⟩ := mem_biUnion.mp hd; (mem_piAntidiag.mp hdr).2 p hp
  have hDl : ∀ d ∈ D, ∀ p ∈ P, d p ≤ K := fun d hd p hp ↦ let ⟨r, hr, hdr⟩ := mem_biUnion.mp hd
    ((single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) hp).trans_eq
      (mem_piAntidiag.mp hdr).1).trans (Nat.lt_succ_iff.mp (mem_range.mp hr))
  have hexp x : randBlockPoly k l T x α =
      ∑ d ∈ D, a d * (steinhausChar (∏ p ∈ P, p ^ (1 * d p)) x : ℂ) := by
    rw [randBlockPoly_def, truncExp_def, ← blockDeg_def]
    have hstep r (_ : r ∈ range (K + 1)) :
        ((α : ℂ) * randPrimePoly l T x) ^ r / (r.factorial : ℂ) =
          ∑ d ∈ P.piAntidiag r, a d * (steinhausChar (∏ p ∈ P, p ^ (1 * d p)) x : ℂ) := by
      rw [show (α : ℂ) * randPrimePoly l T x = ∑ p ∈ P,
          (((α / sqrt p : ℝ) : ℂ) * (steinhausChar p x : ℂ)) from by
        rw [randPrimePoly_def, mul_sum]; exact sum_congr rfl fun _ _ ↦ by push_cast; ring,
        sum_pow_eq_sum_piAntidiag, sum_div]
      refine sum_congr rfl fun d hd ↦ ?_
      have hsp : (r.factorial : ℂ) =
          (∏ p ∈ P, ((d p).factorial : ℂ)) * (Nat.multinomial P d : ℂ) := by
        exact_mod_cast ((Nat.multinomial_spec P d).trans (by rw [(mem_piAntidiag.mp hd).1])).symm
      rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), hsp]
      simp_rw [mul_pow, prod_mul_distrib, show (∏ p ∈ P, (steinhausChar p x : ℂ) ^ d p) =
          (steinhausChar (∏ p ∈ P, p ^ (1 * d p)) x : ℂ) from by
        simpa only [pow_one] using steinhausChar_prod_prime_pow hPp 1 d x]
      have hfa : a d * ∏ p ∈ P, ((d p).factorial : ℂ) = ∏ p ∈ P, ((α / sqrt p : ℝ) : ℂ) ^ d p := by
        dsimp only [a]; rw [← prod_mul_distrib]; refine prod_congr rfl fun p _ ↦ ?_
        push_cast; rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      rw [← hfa]; ring
    rw [sum_congr rfl hstep, ← sum_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
      hne ((mem_piAntidiag.mp h1).1.symm.trans (mem_piAntidiag.mp h2).1)]
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hexp x]),
    integral_norm_sq_sum_antidiag_primePow hPp le_rfl D hDs a,
    sum_congr rfl fun d _ ↦ show ‖a d‖ ^ 2 = ∏ p ∈ P, ((2 * α / sqrt p) / 2) ^ (2 * d p) /
      (((d p).factorial : ℝ) * (d p).factorial) from by
        dsimp only [a]; rw [norm_prod, ← prod_pow]; refine prod_congr rfl fun p _ ↦ ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, pow_mul,
          sq ((d p).factorial : ℝ)]; congr 1; ring]
  let f : ℕ → ℕ → ℝ :=
    fun p m ↦ ((2 * α / sqrt p) / 2) ^ (2 * m) / ((m.factorial : ℝ) * (m.factorial : ℝ))
  refine (sum_prod_le_prod_sum P K D hDs hDl f fun _ m ↦ by
    dsimp only [f]; rw [pow_mul]; positivity).trans (prod_le_prod₀
    (fun _ _ ↦ sum_nonneg fun m _ ↦ by dsimp only [f]; rw [pow_mul]; positivity) fun p _ ↦ ?_)
  have hI : HasSum (f p) (besselI 0 (2 * α / sqrt p)) := by
    simpa only [Nat.cast_zero, add_zero] using hasSum_besselI_natCast 0 (2 * α / sqrt p)
  exact (hI.summable.sum_le_tsum (range (K + 1)) fun m _ ↦ by
    dsimp only [f]; rw [pow_mul]; positivity).trans_eq hI.tsum_eq
/-- Tail-block expectation bound (`l > j + 1`):
`∫ ‖randBlockPoly k l T x (k - 1)‖^2 ≤ ∏_{p ∈ I_l} I_0(2 (k - 1) / √p)`. -/
theorem integral_randBlock_tail_only_le (k : ℝ) (l : ℕ) (T : ℝ) :
    (∫ x : ℕ → Circle, ‖randBlockPoly k l T x (k - 1)‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) ≤
      ∏ p ∈ primeBlock l T, Real.besselI 0 (2 * (k - 1) / Real.sqrt p) :=
  integral_norm_sq_randBlockPoly_le k l T (k - 1)
/-- Middle-block Steinhaus expectation bound (`l = j + 1 ≤ m`, `1 ≤ j`) for any `s : ℕ`. -/
theorem integral_randBlock_mid_le {k T Y : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2)
    (hY : Y ≤ Real.log T) (hT : Real.exp (Real.exp 25) ≤ T) {j m : ℕ} (_hj : 1 ≤ j)
    (hjm : j + 1 ≤ m) (s : ℕ) :
    (∫ x : ℕ → Circle,
        ‖(randKirilaSum Y (j + 1) m T x : ℂ) ^ s * randBlockPoly k (j + 1) T x (k - 1)‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) ≤
      Real.sqrt 2 * Real.exp 80 * (20 * (s : ℝ)) ^ s := by
  obtain ⟨hT10, _, _, _⟩ := T_bounds_of_exp_exp_25 hT
  set G := randKirilaSum Y (j + 1) m T; set N := fun x ↦ randBlockPoly k (j + 1) T x (k - 1)
  rw [show (fun x ↦ ‖(G x : ℂ) ^ s * N x‖ ^ 2) = fun x ↦ G x ^ (2 * s) * ‖N x‖ ^ 2 from
    funext fun x ↦ (by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      ← pow_mul, mul_comm s 2, pow_mul, sq_abs, ← pow_mul])]
  have hcs : (∫ x, G x ^ (2 * s) * ‖N x‖ ^ 2 ∂μH) ≤
      sqrt (∫ x, G x ^ (2 * (2 * s)) ∂μH) * sqrt (∫ x, ‖N x‖ ^ 4 ∂μH) := by
    have h1 := ((le_abs_self _).trans_eq (sqrt_sq_eq_abs _).symm).trans ((sqrt_le_sqrt
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := μH)
        (((continuous_randKirilaSum Y (j + 1) m T).pow (2 * s)).memLp_of_hasCompactSupport
          (μ := μH) (.of_compactSpace _))
        (((continuous_randBlockPoly k (j + 1) T (k - 1)).norm.pow 2).memLp_of_hasCompactSupport
          (μ := μH) (.of_compactSpace _)))).trans_eq
      (sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _))
    dsimp only [Pi.pow_apply] at h1
    simpa only [← pow_mul, show 2 * s * 2 = 2 * (2 * s) by ring] using h1
  have hG : sqrt (∫ x, G x ^ (2 * (2 * s)) ∂μH) ≤ (20 * (s : ℝ)) ^ s :=
    (sqrt_le_sqrt ((integral_randKirilaSum_pow_le hY (by omega : 2 ≤ j + 1) hjm hT (2 * s)).trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (2 * s) :
          ((2 * s).factorial : ℝ) ≤ (2 * (s : ℝ)) ^ (2 * s)) (by positivity)).trans_eq
        (by rw [← mul_pow, show 2 * (s : ℝ) * 10 = 20 * (s : ℝ) by ring, mul_comm 2 s,
          pow_mul])))).trans_eq (sqrt_sq (by positivity))
  have hm := integral_mono (haarIntN ((continuous_randBlockPoly k (j + 1) T (k - 1)).norm.pow 4))
    (int_exp_norm_poly k (j + 1) T 4) fun x ↦ by
    have h1 := norm_truncExp_le_exp_norm (Real.exp 2 * k * kirilaAlpha (j + 1) T ^ (-(3 / 4 : ℝ)))
      (((k - 1 : ℝ) : ℂ) * randPrimePoly (j + 1) T x); rw [← randBlockPoly_def] at h1
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hN : sqrt (∫ x, ‖N x‖ ^ 4 ∂μH) ≤ sqrt 2 * Real.exp 80 := (sqrt_le_sqrt (hm.trans
    ((integral_exp_k_sub_one_randPrimePoly_le hk0 hk2 (by norm_num)
      (sum_primeBlock_one_div_le_ten (by omega) hT10)).trans_eq (by
        rw [mul_pow, sq_sqrt zero_le_two, ← Real.exp_nat_mul]; norm_num)))).trans_eq
    (sqrt_sq (by positivity))
  exact hcs.trans ((mul_le_mul hG hN (sqrt_nonneg _) (by positivity)).trans_eq (mul_comm _ _))

end Papers.arxiv_2106_03057
