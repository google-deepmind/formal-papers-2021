module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "A note on some infinite sums of
   Hurwitz zeta functions", arXiv:2104.00957, https://arxiv.org/abs/2104.00957. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletEta.Series
public import Papers.arxiv_2104_00957.ClosedFormSums
public import Papers.arxiv_2104_00957.MomentSums

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Alternating Moments of Hurwitz Zeta Function Sums

Formalizes with standard Lean axioms $\tilde{\kappa}(s; m) = \sum_{k=1}^{\infty} (-1)^{k-1} k^m
\zeta(s, k)$ from `arXiv:2104.00957v2`: alternating Eulerian series, partial-sum convergence
($\mathrm{Re}(s) > m + 1$), summability ($\mathrm{Re}(s) > m + 2$), closed forms for $m = 1, 2$
with Erratum 3 counterexamples to the uncompensated $\tfrac{1}{2}$-prefactored sum (`main.tex`
line 231), and even-index sums.
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2104_00957

/-! ### Alternating Eulerian Polynomial Generating Function -/

/-- Alternating generating function for Eulerian polynomials: for $m \ge 1$ and $\|y\| < 1$,
$\sum_{k=1}^{\infty} (-1)^{k-1} k^m y^k = y P_m(-y) / (1 + y)^{m+1}$. -/
theorem tsum_neg_one_pow_mul_nat_pow_mul_pow_eq_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m)
    {y : ℂ} (hy : ‖y‖ < 1) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * y ^ (k + 1)) ∧
    ∑' k : ℕ, (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * y ^ (k + 1) =
      y * (Polynomial.hirzebruchEulerianPoly ℂ m).eval (-y) / (1 + y) ^ (m + 1) := by
  have h := tsum_nat_pow_mul_pow_eq_hirzebruchEulerianPoly hm (y := -y) (by simpa using hy)
  have heq : (fun k : ℕ ↦ (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * y ^ (k + 1)) =
      fun k : ℕ ↦ -(((k + 1 : ℕ) : ℂ) ^ m * (-y) ^ (k + 1)) :=
    funext fun k ↦ by rw [neg_pow, pow_succ]; ring
  exact ⟨heq ▸ h.1.neg, by rw [heq, tsum_neg, h.2, sub_neg_eq_add]; ring⟩

/-! ### General Alternating Moment Sums -/

/-- The $m$-th alternating Hurwitz zeta moment sum
$\tilde{\kappa}(s; m) = \sum_{k=1}^{\infty} (-1)^{k-1} k^m \zeta(s, k)$. -/
noncomputable def kappaMomentTilde (s : ℂ) (m : ℕ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ)

/-- Definitional unfolding of `kappaMomentTilde`. -/
theorem kappaMomentTilde_def (s : ℂ) (m : ℕ) :
    kappaMomentTilde s m =
      ∑' k : ℕ, (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ) := by rfl

private lemma one_sub_cexp_neg_eq (x : ℝ) :
    1 - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) := by push_cast; rfl

private lemma one_add_cexp_neg_eq (x : ℝ) :
    1 + Complex.exp (-(x : ℂ)) = ((1 + Real.exp (-x) : ℝ) : ℂ) := by push_cast; rfl

private lemma one_sub_cexp_neg_ne_zero {x : ℝ} (hx : 0 < x) : 1 - Complex.exp (-(x : ℂ)) ≠ 0 :=
  one_sub_cexp_neg_eq x ▸
    ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'

private lemma one_add_cexp_neg_ne_zero (x : ℝ) : 1 + Complex.exp (-(x : ℂ)) ≠ 0 :=
  one_add_cexp_neg_eq x ▸ ofReal_ne_zero.mpr (by positivity)

private lemma one_sub_cexp_neg_two_eq (x : ℝ) :
    1 - Complex.exp (-2 * (x : ℂ)) =
      (1 - Complex.exp (-(x : ℂ))) * (1 + Complex.exp (-(x : ℂ))) := by
  rw [show -2 * (x : ℂ) = -(x : ℂ) + -(x : ℂ) by ring, Complex.exp_add]; ring

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), f k = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc,
      sum_range_two_mul f n, Finset.sum_range_succ]

private lemma norm_cpow_mul_cexp_neg {s : ℂ} {a x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ))‖ =
      x ^ (s.re - 1) * Real.exp (-(a * x)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, Complex.norm_exp,
    show (-(a : ℂ) * (x : ℂ)).re = -(a * x) by simp]

private lemma integral_norm_cpow_mul_cexp_neg {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ))‖) =
      Real.Gamma s.re * a ^ (-s.re) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hx ↦ norm_cpow_mul_cexp_neg hx),
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs ha, one_div, Real.inv_rpow ha.le,
    ← Real.rpow_neg ha.le, mul_comm]

private lemma nat_succ_pow_sub_pow_le (b : ℕ) :
    ∀ m : ℕ, (b + 1) ^ m - b ^ m ≤ m * (b + 1) ^ (m - 1)
  | 0 | 1 => by simp
  | m + 2 => by
    have ih := nat_succ_pow_sub_pow_le b (m + 1); rw [show m + 1 - 1 = m by omega] at ih
    have hb := Nat.le_add_right b 1
    have hsub : (b + 1) ^ (m + 2) - b ^ (m + 2) =
        ((b + 1) ^ (m + 1) - b ^ (m + 1)) * b + (b + 1) ^ (m + 1) := by
      zify [Nat.pow_le_pow_left hb (m + 1), Nat.pow_le_pow_left hb (m + 2)]; ring
    rw [hsub, show m + 2 - 1 = m + 1 by omega]
    exact (Nat.add_le_add_right (Nat.mul_le_mul ih hb) _).trans_eq
      (by rw [pow_succ (b + 1) m]; ring)

private lemma integral_norm_hurwitzKernel_le {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 1 ≤ a) :
    (∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ)))‖) ≤
      (Real.Gamma s.re + Real.Gamma (s.re - 1)) * a ^ (1 - s.re) := by
  have hs0 := zero_lt_one.trans hs; have ha0 := zero_lt_one.trans_le ha
  have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 ha0
  have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hs) ha0
  refine (setIntegral_mono_on (integrableOn_hurwitzKernel hs (by simpa using ha0)).norm
      (h1.add h2) measurableSet_Ioi fun x hx ↦ ?_).trans ?_
  · have hx0 := mem_Ioi.mp hx
    have hexp : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have hinv : 1 / (1 - Real.exp (-x)) ≤ 1 + 1 / x := by
      rw [show 1 / (1 - Real.exp (-x)) = 1 + 1 / (Real.exp x - 1) by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos x).ne', (hx0.trans_le hexp).ne']; ring]
      exact add_le_add_right (one_div_le_one_div_of_le hx0 hexp) 1
    rw [norm_div, norm_cpow_mul_cexp_neg hx0, one_sub_cexp_neg_eq, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0))).le,
      div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq
      (by rw [Pi.add_apply, mul_add, mul_one, mul_one_div, mul_div_right_comm,
        ← Real.rpow_sub_one hx0.ne'])
  · dsimp only [Pi.add_apply]; rw [integral_add h1 h2,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 ha0,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hs) ha0]
    simp only [one_div, Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le, neg_sub]
    linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha (by linarith) :
      a ^ (-s.re) ≤ a ^ (1 - s.re)) (Real.Gamma_pos_of_pos hs0).le]

private noncomputable def pairedKernel (s : ℂ) (m j : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s - 1) / (1 - Complex.exp (-(x : ℂ))) *
    (((2 * j + 1 : ℕ) : ℂ) ^ m * Complex.exp (-((2 * j + 1 : ℕ) : ℂ) * (x : ℂ)) -
      ((2 * j + 2 : ℕ) : ℂ) ^ m * Complex.exp (-((2 * j + 2 : ℕ) : ℂ) * (x : ℂ)))

private lemma pairedKernel_eq_sub (s : ℂ) (m j : ℕ) : pairedKernel s m j = fun x : ℝ ↦
    ((2 * j + 1 : ℕ) : ℂ) ^ m * ((x : ℂ) ^ (s - 1) * Complex.exp (-((2 * j + 1 : ℕ) : ℂ) *
      (x : ℂ)) / (1 - Complex.exp (-(x : ℂ)))) - ((2 * j + 2 : ℕ) : ℂ) ^ m *
    ((x : ℂ) ^ (s - 1) * Complex.exp (-((2 * j + 2 : ℕ) : ℂ) * (x : ℂ)) /
      (1 - Complex.exp (-(x : ℂ)))) := funext fun _ ↦ by dsimp [pairedKernel]; ring

private lemma pairedKernel_integrable_and_summable {m : ℕ} (hm : 1 ≤ m) {s : ℂ}
    (hs : (m : ℝ) + 1 < s.re) :
    (∀ j : ℕ, Integrable (pairedKernel s m j) (volume.restrict (Ioi (0 : ℝ)))) ∧
      Summable (fun j : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖pairedKernel s m j x‖) := by
  have hs1 : 1 < s.re := by linarith
  have hs0 := zero_lt_one.trans hs1
  have hH (j : ℕ) : Integrable (pairedKernel s m j) (volume.restrict (Ioi 0)) := by
    have hT (n : ℕ) := (integrableOn_hurwitzKernel (α := ((n + 1 : ℕ) : ℂ)) hs1
      (by rw [natCast_re]; positivity)).const_mul (((n + 1 : ℕ) : ℂ) ^ m)
    exact ((hT (2 * j)).sub (hT (2 * j + 1))).congr (Filter.Eventually.of_forall fun x ↦ by
      rw [pairedKernel_eq_sub, show 2 * j + 1 + 1 = 2 * j + 2 by omega]; rfl)
  refine ⟨hH, ?_⟩
  let C : ℝ := Real.Gamma s.re + (m : ℝ) * (Real.Gamma s.re + Real.Gamma (s.re - 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (((summable_rpow_neg_shift one_pos (by linarith : 1 < s.re - m)).mul_left C).congr
      fun j ↦ by push_cast; ring_nf : Summable fun j ↦ C * ((j + 1 : ℕ) : ℝ) ^ (-(s.re - m)))
  let Q1 : ℝ → ℝ := fun x ↦ ((2 * j + 1 : ℕ) : ℝ) ^ m *
    ‖(x : ℂ) ^ (s - 1) * Complex.exp (-((2 * j + 1 : ℕ) : ℂ) * (x : ℂ))‖
  let Q2 : ℝ → ℝ := fun x ↦ (((2 * j + 2) ^ m - (2 * j + 1) ^ m : ℕ) : ℝ) *
    ‖(x : ℂ) ^ (s - 1) * Complex.exp (-((2 * j + 2 : ℕ) : ℂ) * (x : ℂ)) /
      (1 - Complex.exp (-(x : ℂ)))‖
  have hq1 : Integrable Q1 (volume.restrict (Ioi 0)) :=
    (integrableOn_cpow_mul_exp_neg_Ioi hs0 (by rw [natCast_re]; positivity)).norm.const_mul _
  have hq2 : Integrable Q2 (volume.restrict (Ioi 0)) :=
    (integrableOn_hurwitzKernel hs1 (by rw [natCast_re]; positivity)).norm.const_mul _
  have hmono : ∫ x in Ioi (0 : ℝ), ‖pairedKernel s m j x‖ ≤
      (∫ x in Ioi (0 : ℝ), Q1 x) + ∫ x in Ioi (0 : ℝ), Q2 x := by
    refine (setIntegral_mono_on (hH j).norm (hq1.add hq2) measurableSet_Ioi
      fun x hx ↦ ?_).trans_eq (integral_add hq1 hq2)
    have hsub : pairedKernel s m j x = ((2 * j + 1 : ℕ) : ℂ) ^ m *
          ((x : ℂ) ^ (s - 1) * Complex.exp (-((2 * j + 1 : ℕ) : ℂ) * (x : ℂ))) -
        (((2 * j + 2) ^ m - (2 * j + 1) ^ m : ℕ) : ℂ) * ((x : ℂ) ^ (s - 1) *
          Complex.exp (-((2 * j + 2 : ℕ) : ℂ) * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ)))) := by
      dsimp [pairedKernel]; rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) m), Nat.cast_pow,
        Nat.cast_pow, show -((2 * j + 2 : ℕ) : ℂ) * (x : ℂ) = -((2 * j + 1 : ℕ) : ℂ) * (x : ℂ) +
          -(x : ℂ) by push_cast; ring, Complex.exp_add]
      field_simp [one_sub_cexp_neg_ne_zero (mem_Ioi.mp hx)]; ring
    rw [hsub]; exact (norm_sub_le _ _).trans_eq
      (by simp only [Q1, Q2, Pi.add_apply, norm_mul, norm_pow, Complex.norm_natCast])
  have hrpow (k : ℕ) (hk : j + 1 ≤ k) :
      (k : ℝ) ^ ((m : ℝ) - s.re) ≤ ((j + 1 : ℕ) : ℝ) ^ (-(s.re - m)) := by
    rw [show (m : ℝ) - s.re = -(s.re - m) by ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hk) (by linarith)
  have hq1_le : ∫ x in Ioi (0 : ℝ), Q1 x ≤
      Real.Gamma s.re * ((j + 1 : ℕ) : ℝ) ^ (-(s.re - m)) := by
    dsimp only [Q1]; rw [integral_const_mul, ← ofReal_natCast (2 * j + 1),
      integral_norm_cpow_mul_cexp_neg hs0 (by positivity), ← Real.rpow_natCast, mul_left_comm,
      ← Real.rpow_add (by positivity), sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (hrpow (2 * j + 1) (by omega)) (Real.Gamma_pos_of_pos hs0).le
  have hq2_le : ∫ x in Ioi (0 : ℝ), Q2 x ≤ (m : ℝ) * (Real.Gamma s.re +
      Real.Gamma (s.re - 1)) * ((j + 1 : ℕ) : ℝ) ^ (-(s.re - m)) := by
    have hdiff : (((2 * j + 2) ^ m - (2 * j + 1) ^ m : ℕ) : ℝ) ≤
        (m : ℝ) * ((2 * j + 2 : ℕ) : ℝ) ^ ((m : ℝ) - 1) := by
      simpa only [Nat.add_assoc, Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_sub hm,
        Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (nat_succ_pow_sub_pow_le (2 * j + 1) m)
    dsimp only [Q2]; rw [integral_const_mul, ← ofReal_natCast (2 * j + 2)]
    refine ((mul_le_mul hdiff (integral_norm_hurwitzKernel_le hs1 (Nat.one_le_cast.mpr
      (Nat.succ_pos _))) (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)).trans_eq
        ?_).trans (mul_le_mul_of_nonneg_left (hrpow (2 * j + 2) (by omega)) (by positivity))
    rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity),
      show (m : ℝ) - 1 + (1 - s.re) = (m : ℝ) - s.re by ring]
  linarith

private lemma tsum_pairedKernel_eq {m : ℕ} (hm : 1 ≤ m) {s : ℂ} {x : ℝ} (hx : 0 < x) :
    ∑' j : ℕ, pairedKernel s m j x =
      (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) / (1 - Complex.exp (-2 * (x : ℂ))) *
        ((Polynomial.hirzebruchEulerianPoly ℂ m).eval (-Complex.exp (-(x : ℂ))) /
          (1 + Complex.exp (-(x : ℂ))) ^ m) := by
  have hexp_lt : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
    simpa [Complex.norm_exp, ofReal_re] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  obtain ⟨hf_sum, hf_eq⟩ :=
    tsum_neg_one_pow_mul_nat_pow_mul_pow_eq_hirzebruchEulerianPoly hm hexp_lt
  let f : ℕ → ℂ := fun k ↦
    (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * (Complex.exp (-(x : ℂ))) ^ (k + 1)
  let pref : ℂ := (x : ℂ) ^ (s - 1) / (1 - Complex.exp (-(x : ℂ)))
  have hH_eq (j : ℕ) : pairedKernel s m j x = pref * (f (2 * j) + f (2 * j + 1)) := by
    have hpow (k : ℕ) : Complex.exp (-(x : ℂ)) ^ k = Complex.exp (-(k : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_nat_mul, mul_neg, neg_mul]
    dsimp [pairedKernel, f, pref]; rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, hpow, hpow]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
  have ht1 := ((((hf_sum.comp_injective (fun _ _ h ↦ by omega)).add
      (hf_sum.comp_injective (fun _ _ h ↦ by omega))).mul_left pref).congr
      fun j ↦ (hH_eq j).symm).hasSum.tendsto_sum_nat
  have ht2 := ((hf_sum.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono
    (fun J ↦ Nat.le_mul_of_pos_left J two_pos) tendsto_id)).const_mul pref).congr
    (f₂ := fun J ↦ ∑ j ∈ Finset.range J, pairedKernel s m j x) fun J ↦ by
      dsimp only [Function.comp_def]; rw [sum_range_two_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hH_eq j).symm
  rw [hf_eq] at ht2; rw [tendsto_nhds_unique ht1 ht2, one_sub_cexp_neg_two_eq, pow_succ']
  dsimp [pref]; field_simp [one_sub_cexp_neg_ne_zero hx, one_add_cexp_neg_ne_zero x]

/-- Partial-sum convergence and integral representation of $\tilde{\kappa}(s; m)$ for $m \ge 1$
and $\mathrm{Re}(s) > m + 1$. -/
theorem tendsto_sum_range_kappaMomentTilde {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : (m : ℝ) + 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) /
        (1 - Complex.exp (-2 * (x : ℂ))) *
        ((Polynomial.hirzebruchEulerianPoly ℂ m).eval (-Complex.exp (-(x : ℂ))) /
          (1 + Complex.exp (-(x : ℂ))) ^ m)) (Ioi (0 : ℝ)) ∧
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ))
      atTop (𝓝 ((1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) / (1 - Complex.exp (-2 * (x : ℂ))) *
        ((Polynomial.hirzebruchEulerianPoly ℂ m).eval (-Complex.exp (-(x : ℂ))) /
          (1 + Complex.exp (-(x : ℂ))) ^ m))) := by
  have hs1 : 1 < s.re := by linarith
  obtain ⟨hH_int, hH_sum⟩ := pairedKernel_integrable_and_summable hm hs
  let F_lim : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) /
    (1 - Complex.exp (-2 * (x : ℂ))) * ((Polynomial.hirzebruchEulerianPoly ℂ m).eval
      (-Complex.exp (-(x : ℂ))) / (1 + Complex.exp (-(x : ℂ))) ^ m)
  have hpw : EqOn (fun x : ℝ ↦ ∑' j : ℕ, pairedKernel s m j x) F_lim (Ioi 0) :=
    fun _ hx ↦ tsum_pairedKernel_eq hm (mem_Ioi.mp hx)
  refine ⟨(integrable_tsum_of_summable_integral_norm _ hH_int hH_sum).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi hpw), ?_⟩
  have hint_tsum := (hasSum_integral_of_summable_integral_norm hH_int hH_sum).mul_left
    (1 / Complex.Gamma s); rw [setIntegral_congr_fun measurableSet_Ioi hpw] at hint_tsum
  let g : ℕ → ℂ := fun k ↦
    (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ)
  have hterm (j : ℕ) : (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), pairedKernel s m j x =
      g (2 * j) + g (2 * j + 1) := by
    have hT (n : ℕ) := (integrableOn_hurwitzKernel (α := ((n + 1 : ℕ) : ℂ)) hs1
      (by rw [natCast_re]; positivity)).const_mul (((n + 1 : ℕ) : ℂ) ^ m)
    rw [pairedKernel_eq_sub, integral_sub (hT (2 * j)) (hT (2 * j + 1)), integral_const_mul,
      integral_const_mul, mul_sub, mul_left_comm (1 / Complex.Gamma s),
      mul_left_comm (1 / Complex.Gamma s),
      ← hurwitzZeta_eq_integral hs1 (by rw [natCast_re]; positivity),
      ← hurwitzZeta_eq_integral hs1 (by rw [natCast_re]; positivity)]
    dsimp [g]; simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
  simp_rw [hterm] at hint_tsum
  have heven : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M), g k) atTop
      (𝓝 ((1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), F_lim x)) := by
    simpa [sum_range_two_mul] using hint_tsum.tendsto_sum_nat
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    have hbd (k : ℕ) :
        ‖g k‖ ≤ (1 + 1 / (s.re - 1)) * ((k + 1 : ℕ) : ℝ) ^ (-(s.re - m - 1)) := by
      have hzk := norm_hurwitzZeta_le_of_one_lt_re hs1 (Nat.one_le_cast.mpr (Nat.succ_pos k))
      rw [ofReal_natCast] at hzk; dsimp [g]; rw [norm_mul, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast, ← Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_left hzk (by positivity)).trans_eq (by
        rw [mul_left_comm, ← Real.rpow_add (by positivity)]; congr 2; ring)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using ((tendsto_rpow_neg_atTop
        (by linarith : 0 < s.re - m - 1)).comp (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).const_mul (1 + 1 / (s.re - 1))))
  have hodd : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M + 1), g k) atTop
      (𝓝 ((1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), F_lim x)) := by
    simpa [Finset.sum_range_succ] using heven.add (hg_zero.comp
      (tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_left M two_pos) tendsto_id))
  rw [Metric.tendsto_atTop] at heven hodd ⊢; intro ε hε; obtain ⟨M₁, hM₁⟩ := heven ε hε
  obtain ⟨M₂, hM₂⟩ := hodd ε hε; refine ⟨2 * max M₁ M₂, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩ <;> [exact hM₁ M (by omega); exact hM₂ M (by omega)]

/-- Absolute summability of $\tilde{\kappa}(s; m)$ for $\mathrm{Re}(s) > m + 2$. -/
theorem summable_kappaMomentTilde (m : ℕ) {s : ℂ} (hs : (m : ℝ) + 2 < s.re) :
    Summable (fun k : ℕ ↦
      (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ)) := by
  refine Summable.of_norm_bounded (summable_norm_iff.mpr (summable_kappaMoment hs)) fun k ↦ ?_
  rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Integral representation of $\tilde{\kappa}(s; m)$ from summability on
$\mathrm{Re}(s) > m + 1$. -/
theorem kappaMomentTilde_eq_integral_of_summable {m : ℕ} (hm : 1 ≤ m) {s : ℂ}
    (hs : (m : ℝ) + 1 < s.re)
    (hsum : Summable (fun k : ℕ ↦
      (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ))) :
    kappaMomentTilde s m = (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) / (1 - Complex.exp (-2 * (x : ℂ))) *
      ((Polynomial.hirzebruchEulerianPoly ℂ m).eval (-Complex.exp (-(x : ℂ))) /
        (1 + Complex.exp (-(x : ℂ))) ^ m) :=
  tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat (tendsto_sum_range_kappaMomentTilde hm hs).2

/-- Integral representation of $\tilde{\kappa}(s; m)$ for $m \ge 1$ and $\mathrm{Re}(s) > m + 2$. -/
theorem kappaMomentTilde_eq_integral {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : (m : ℝ) + 2 < s.re) :
    kappaMomentTilde s m = (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) / (1 - Complex.exp (-2 * (x : ℂ))) *
      ((Polynomial.hirzebruchEulerianPoly ℂ m).eval (-Complex.exp (-(x : ℂ))) /
        (1 + Complex.exp (-(x : ℂ))) ^ m) :=
  kappaMomentTilde_eq_integral_of_summable hm (by linarith) (summable_kappaMomentTilde m hs)

/-! ### Closed Form for m = 1 -/

/-- Integral evaluation for $m = 1$ and $\mathrm{Re}(s) > 2$:
$2^{-s}\{\zeta(s - 1, \tfrac{1}{2}) + \tfrac{1}{2}\zeta(s, \tfrac{1}{2}) - \zeta(s - 1)\}$. -/
theorem kappaMomentTilde_one_integral_eq {s : ℂ} (hs : 2 < s.re) :
    (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) / (1 - Complex.exp (-2 * (x : ℂ))) *
      ((Polynomial.hirzebruchEulerianPoly ℂ 1).eval (-Complex.exp (-(x : ℂ))) /
        (1 + Complex.exp (-(x : ℂ))) ^ 1) =
    (2 : ℂ) ^ (-s) * (hurwitzZeta (s - 1) (1 / 2) +
      (1 / 2 : ℂ) * hurwitzZeta s (1 / 2) - riemannZeta (s - 1)) := by
  have hs0 : 0 < s.re := by linarith
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (x : ℂ) ^ (s - 1) * Complex.exp (-(2 * (n : ℂ) + 1) * (x : ℂ)) / (1 + Complex.exp (-(x : ℂ)))
  have hF_int (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 0)) :=
    integrableOn_hurwitzAltKernel hs0 (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_rpow_neg_shift one_pos (by linarith : 1 < s.re)).mul_left (Real.Gamma s.re))
    have hn : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    refine ((setIntegral_mono_on (hF_int n).norm (integrableOn_cpow_mul_exp_neg_Ioi hs0
      (by simpa using hn)).norm measurableSet_Ioi fun x _ ↦ ?_).trans_eq
      (integral_norm_cpow_mul_cexp_neg hs0 hn)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)) (Real.Gamma_pos_of_pos hs0).le)
    dsimp [F]; rw [norm_div, show -(2 * (n : ℂ) + 1) * (x : ℂ) = -((2 * (n : ℝ) + 1 : ℝ) : ℂ) *
      (x : ℂ) by push_cast; ring, one_add_cexp_neg_eq, norm_real, Real.norm_of_nonneg
        (by positivity)]; exact div_le_self (norm_nonneg _) (by linarith [Real.exp_pos (-x)])
  have hpw : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) /
      (1 - Complex.exp (-2 * (x : ℂ))) * ((Polynomial.hirzebruchEulerianPoly ℂ 1).eval
        (-Complex.exp (-(x : ℂ))) / (1 + Complex.exp (-(x : ℂ))) ^ 1))
      (fun x : ℝ ↦ ∑' n : ℕ, F n x) (Ioi 0) := fun x hx ↦ by
    have hexp_lt : ‖Complex.exp (-2 * (x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (by simp; linarith [mem_Ioi.mp hx])
    have hsum : ∑' n : ℕ, F n x = ((x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) /
        (1 + Complex.exp (-(x : ℂ)))) * (1 - Complex.exp (-2 * (x : ℂ)))⁻¹ :=
      (((hasSum_geometric_of_norm_lt_one hexp_lt).mul_left _).congr_fun fun n ↦ by
        dsimp [F]; rw [← Complex.exp_nat_mul, show -(2 * (n : ℂ) + 1) * (x : ℂ) =
          -(x : ℂ) + (n : ℂ) * (-2 * (x : ℂ)) by ring, Complex.exp_add]; ring).tsum_eq
    dsimp only; rw [hsum, Polynomial.hirzebruchEulerianPoly_one, Polynomial.eval_one, pow_one]; ring
  have hterm (n : ℕ) : (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), F n x =
      (2 : ℂ) ^ (-s) * (hurwitzZeta s ((n : ℂ) + 1 / 2) - hurwitzZeta s ((n : ℂ) + 1)) := by
    simpa only [show (2 * (n : ℂ) + 1) / 2 = (n : ℂ) + 1 / 2 by ring,
      show (n : ℂ) + 1 / 2 + 1 / 2 = (n : ℂ) + 1 by ring] using hurwitzAltIntegral_eq hs0
        (show 0 < (2 * (n : ℂ) + 1).re by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [setIntegral_congr_fun measurableSet_Ioi hpw,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left, tsum_congr hterm,
    tsum_mul_left, (summable_hurwitzZeta_add_nat hs (by norm_num)).tsum_sub
      (summable_hurwitzZeta_add_nat hs one_pos), tsum_hurwitzZeta_add_nat hs (by norm_num),
    tsum_hurwitzZeta_add_nat hs one_pos, hurwitzZeta_one_right]; ring_nf

/-- Partial-sum convergence of $\tilde{\kappa}(s; 1)$ for $\mathrm{Re}(s) > 2$. -/
theorem tendsto_sum_range_kappaMomentTilde_one {s : ℂ} (hs : 2 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ 1 * hurwitzZeta s ((k + 1 : ℕ) : ℂ))
      atTop (𝓝 ((2 : ℂ) ^ (-s) * (hurwitzZeta (s - 1) (1 / 2) +
        (1 / 2 : ℂ) * hurwitzZeta s (1 / 2) - riemannZeta (s - 1)))) := by
  have ht := (tendsto_sum_range_kappaMomentTilde (m := 1) le_rfl (by norm_num; linarith)).2
  rwa [kappaMomentTilde_one_integral_eq hs] at ht

/-- Unconditional closed form for $m = 1$ and $\mathrm{Re}(s) > 3$. -/
theorem kappaMomentTilde_one_eq {s : ℂ} (hs : 3 < s.re) :
    kappaMomentTilde s 1 = (2 : ℂ) ^ (-s) *
      (hurwitzZeta (s - 1) (1 / 2) + (1 / 2 : ℂ) * hurwitzZeta s (1 / 2) - riemannZeta (s - 1)) :=
  (kappaMomentTilde_eq_integral (m := 1) le_rfl (by norm_num; linarith)).trans
    (kappaMomentTilde_one_integral_eq (by linarith))

/-! ### Closed Form for m = 2 and Counterexamples -/

open PaperLib.DirichletEta in
private lemma tsum_neg_one_pow_mul_ascPochhammer_three_eq {s : ℂ} (hs : 3 < s.re) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n *
      ((ascPochhammer ℂ n).eval 3 / (n.factorial : ℂ)) * ((n + 1 : ℕ) : ℂ) ^ (-s)) ∧
    ∑' n : ℕ, (-1 : ℂ) ^ n * ((ascPochhammer ℂ n).eval 3 / (n.factorial : ℂ)) *
        ((n + 1 : ℕ) : ℂ) ^ (-s) =
      (1 / 2 : ℂ) * ((1 - (2 : ℂ) ^ (2 - s)) * riemannZeta (s - 1) +
        (1 - (2 : ℂ) ^ (3 - s)) * riemannZeta (s - 2)) := by
  have heq : (fun n : ℕ ↦ (-1 : ℂ) ^ n * ((ascPochhammer ℂ n).eval 3 / (n.factorial : ℂ)) *
      ((n + 1 : ℕ) : ℂ) ^ (-s)) =
      fun n : ℕ ↦ (1 / 2 : ℂ) * (dirichletEtaTerm (s - 1) n + dirichletEtaTerm (s - 2) n) := by
    ext n; have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hid : (2 : ℂ) * (((n + 2).choose 2 : ℕ) : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) + 1) := by
      exact_mod_cast (show 2 * (n + 2).choose 2 = (n + 1) * (n + 2) from by
        rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm (n + 2)]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd)
    rw [show (3 : ℂ) = ((2 + 1 : ℕ) : ℂ) by norm_num, ascPochhammer_natCast_succ_div_factorial,
      show (((n + 2).choose 2 : ℕ) : ℂ) = (1 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) *
        (((n + 1 : ℕ) : ℂ) + 1)) by linear_combination (1 / 2 : ℂ) * hid, dirichletEtaTerm_def,
      dirichletEtaTerm_def, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, one_div]
    simp only [div_eq_mul_inv, ← cpow_neg, show -(s - 1) = (-s) + 1 by ring,
      show -(s - 2) = (-s) + 2 by ring, cpow_add _ _ hne, cpow_one,
      show ((n + 1 : ℕ) : ℂ) ^ (2 : ℂ) = ((n + 1 : ℕ) : ℂ) ^ 2 by norm_cast]; ring
  have hs1 := summable_dirichletEtaTerm_iff.mpr (by simp; linarith : 1 < (s - 1).re)
  have hs2 := summable_dirichletEtaTerm_iff.mpr (by simp; linarith : 1 < (s - 2).re)
  exact ⟨heq ▸ (hs1.add hs2).mul_left (1 / 2), by rw [heq, tsum_mul_left, hs1.tsum_add hs2,
    tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta (by simp; linarith),
    tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta (by simp; linarith),
    show 1 - (s - 1) = 2 - s by ring, show 1 - (s - 2) = 3 - s by ring]⟩

/-- Integral evaluation for $m = 2$ and $\mathrm{Re}(s) > 3$:
$\frac{1}{2}\{(1 - 2^{2-s})\zeta(s - 1) + (1 - 2^{3-s})\zeta(s - 2)\}$. -/
theorem kappaMomentTilde_two_integral_eq {s : ℂ} (hs : 3 < s.re) :
    (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) / (1 - Complex.exp (-2 * (x : ℂ))) *
      ((Polynomial.hirzebruchEulerianPoly ℂ 2).eval (-Complex.exp (-(x : ℂ))) /
        (1 + Complex.exp (-(x : ℂ))) ^ 2) =
    (1 / 2 : ℂ) * ((1 - (2 : ℂ) ^ (2 - s)) * riemannZeta (s - 1) +
      (1 - (2 : ℂ) ^ (3 - s)) * riemannZeta (s - 2)) := by
  have hs0 : 0 < s.re := by linarith
  let F : ℕ → ℝ → ℂ := fun n x ↦ (-1 : ℂ) ^ n *
    ((ascPochhammer ℂ n).eval 3 / (n.factorial : ℂ)) *
      ((x : ℂ) ^ (s - 1) * Complex.exp (-((n + 1 : ℕ) : ℂ) * (x : ℂ)))
  have hF_int (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 0)) :=
    (integrableOn_cpow_mul_exp_neg_Ioi hs0 (by rw [natCast_re]; positivity)).const_mul _
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    refine ((summable_norm_iff.mpr (summable_choose_mul_cpow_inv (d := 2) (j := 0) (s := s)
      (by norm_num; linarith))).mul_left (Real.Gamma s.re)).congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hc : EqOn (fun x : ℝ ↦ ‖F n x‖) (fun x : ℝ ↦ (Nat.choose (n + 2) 2 : ℝ) *
        ‖(x : ℂ) ^ (s - 1) * Complex.exp (-(((n + 1 : ℕ) : ℝ) : ℂ) * (x : ℂ))‖) (Ioi 0) :=
      fun _ _ ↦ by dsimp [F]; rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, show (3 : ℂ) = ((2 + 1 : ℕ) : ℂ) by norm_num,
        ascPochhammer_natCast_succ_div_factorial, Complex.norm_natCast]
    rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul,
      integral_norm_cpow_mul_cexp_neg hs0 hpos, norm_div, Complex.norm_natCast,
      show n + 0 + 1 = n + 1 by omega, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hpos,
      div_eq_mul_inv, ← Real.rpow_neg hpos.le]; ring
  have hpw : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) /
      (1 - Complex.exp (-2 * (x : ℂ))) * ((Polynomial.hirzebruchEulerianPoly ℂ 2).eval
        (-Complex.exp (-(x : ℂ))) / (1 + Complex.exp (-(x : ℂ))) ^ 2))
      (fun x : ℝ ↦ ∑' n : ℕ, F n x) (Ioi 0) := fun x hx ↦ by
    have hxpos : 0 < x := mem_Ioi.mp hx
    have hexp_lt : ‖-Complex.exp (-(x : ℂ))‖ < 1 := by
      simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos)
    have hbin : ∑' n : ℕ, F n x = ((x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ))) *
        (1 - -Complex.exp (-(x : ℂ))) ^ (-(3 : ℂ)) :=
      (((hasSum_one_sub_cpow_neg 3 hexp_lt).mul_left _).congr_fun fun n ↦ by
        dsimp [F]; rw [neg_pow (Complex.exp (-(x : ℂ))) n, ← Complex.exp_nat_mul,
          show -((n + 1 : ℕ) : ℂ) * (x : ℂ) = -(x : ℂ) + (n : ℂ) * -(x : ℂ) by push_cast; ring,
          Complex.exp_add]; ring).tsum_eq
    dsimp only; rw [hbin, sub_neg_eq_add, show (-(3 : ℂ)) = -((3 : ℕ) : ℂ) by norm_num,
      cpow_neg, cpow_natCast, Polynomial.hirzebruchEulerianPoly_two, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, one_sub_cexp_neg_two_eq]
    field_simp [one_sub_cexp_neg_ne_zero hxpos, one_add_cexp_neg_ne_zero x]; ring
  have hterm (n : ℕ) : (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), F n x = (-1 : ℂ) ^ n *
      ((ascPochhammer ℂ n).eval 3 / (n.factorial : ℂ)) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    dsimp [F]; rw [integral_const_mul, mul_left_comm,
      one_div_gamma_mul_integral_cpow_mul_exp_neg_Ioi hs0 (by rw [natCast_re]; positivity),
      one_div, ← cpow_neg]
  rw [setIntegral_congr_fun measurableSet_Ioi hpw,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left, tsum_congr hterm,
    (tsum_neg_one_pow_mul_ascPochhammer_three_eq hs).2]

/-- Partial-sum convergence of $\tilde{\kappa}(s; 2)$ for $\mathrm{Re}(s) > 3$. -/
theorem tendsto_sum_range_kappaMomentTilde_two {s : ℂ} (hs : 3 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * ((k + 1 : ℕ) : ℂ) ^ 2 * hurwitzZeta s ((k + 1 : ℕ) : ℂ))
      atTop (𝓝 ((1 / 2 : ℂ) * ((1 - (2 : ℂ) ^ (2 - s)) * riemannZeta (s - 1) +
        (1 - (2 : ℂ) ^ (3 - s)) * riemannZeta (s - 2)))) := by
  have ht := (tendsto_sum_range_kappaMomentTilde (m := 2) (by omega) (by norm_num; linarith)).2
  rwa [kappaMomentTilde_two_integral_eq hs] at ht

/-- Unconditional closed form for $m = 2$ and $\mathrm{Re}(s) > 4$. -/
theorem kappaMomentTilde_two_eq {s : ℂ} (hs : 4 < s.re) :
    kappaMomentTilde s 2 = (1 / 2 : ℂ) * ((1 - (2 : ℂ) ^ (2 - s)) * riemannZeta (s - 1) +
      (1 - (2 : ℂ) ^ (3 - s)) * riemannZeta (s - 2)) :=
  (kappaMomentTilde_eq_integral (m := 2) (by omega) (by norm_num; linarith)).trans
    (kappaMomentTilde_two_integral_eq (by linarith))

private lemma re_riemannZeta_pos_ofReal {σ : ℝ} (hσ : 1 < σ) : 0 < (riemannZeta (σ : ℂ)).re := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), (show (∑' n : ℕ, 1 /
      ((n : ℂ) + 1) ^ (σ : ℂ)) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) from by
    rw [ofReal_tsum]; exact tsum_congr fun n ↦ by rw [← ofReal_one, ← ofReal_natCast,
      ← ofReal_add, ← ofReal_cpow (by positivity), ← ofReal_div]), ofReal_re]
  exact (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hσ)).congr
    fun _ ↦ by push_cast; ring_nf).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

private lemma erratum3_rhs_ne_zero {σ : ℝ} (hσ : 3 < σ) :
    (1 / 2 : ℂ) * ((1 - (2 : ℂ) ^ (2 - (σ : ℂ))) * riemannZeta ((σ : ℂ) - 1) +
      (1 - (2 : ℂ) ^ (3 - (σ : ℂ))) * riemannZeta ((σ : ℂ) - 2)) ≠ 0 := by
  have ht {k j : ℝ} (hk : k < σ) (hj : 1 < σ - j) :
      0 < ((1 - (2 : ℂ) ^ ((k : ℂ) - (σ : ℂ))) * riemannZeta ((σ : ℂ) - (j : ℂ))).re := by
    rw [show (k : ℂ) - (σ : ℂ) = ((k - σ : ℝ) : ℂ) by push_cast; rfl,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by norm_num), ← ofReal_one,
      ← ofReal_sub, re_ofReal_mul, show (σ : ℂ) - (j : ℂ) = ((σ - j : ℝ) : ℂ) by push_cast; rfl]
    exact mul_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (sub_neg.mpr hk))) (re_riemannZeta_pos_ofReal hj)
  intro h0; apply_fun Complex.re at h0
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, re_ofReal_mul, add_re, zero_re] at h0
  have h1 := ht (k := 2) (j := 1) (by linarith) (by linarith)
  have h2 := ht (k := 3) (j := 2) (by linarith) (by linarith)
  rw [ofReal_one] at h1; simp only [ofReal_ofNat] at h1 h2; linarith

/-- Erratum 3 witness (`main.tex` line 231, $s = 4$): the spurious factor $\frac{1}{2}$ makes
the intermediate Pochhammer sum differ from the true $m = 2$ integral. -/
theorem unrepaired_kappaMomentTilde_two_four_ne :
    (1 / 2 : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n * ((ascPochhammer ℂ n).eval 3 / (n.factorial : ℂ)) *
        ((n + 1 : ℕ) : ℂ) ^ (-(4 : ℂ)) ≠
      (1 / Complex.Gamma 4) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((4 : ℂ) - 1) *
        Complex.exp (-(x : ℂ)) / (1 - Complex.exp (-2 * (x : ℂ))) *
        ((Polynomial.hirzebruchEulerianPoly ℂ 2).eval (-Complex.exp (-(x : ℂ))) /
          (1 + Complex.exp (-(x : ℂ))) ^ 2) := by
  rw [(tsum_neg_one_pow_mul_ascPochhammer_three_eq (by norm_num)).2,
    kappaMomentTilde_two_integral_eq (by norm_num)]
  intro h; exact erratum3_rhs_ne_zero (by norm_num : (3 : ℝ) < 4)
    (by simp only [ofReal_ofNat]; linear_combination -2 * h)

/-- Erratum 3 witness (`main.tex` line 231, $s = 5$): the spurious factor $\frac{1}{2}$ makes
the intermediate Pochhammer sum differ from `kappaMomentTilde 5 2`. -/
theorem unrepaired_kappaMomentTilde_two_five_ne :
    (1 / 2 : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n * ((ascPochhammer ℂ n).eval 3 / (n.factorial : ℂ)) *
        ((n + 1 : ℕ) : ℂ) ^ (-(5 : ℂ)) ≠
      kappaMomentTilde 5 2 := by
  rw [(tsum_neg_one_pow_mul_ascPochhammer_three_eq (by norm_num)).2,
    kappaMomentTilde_two_eq (by norm_num)]
  intro h; exact erratum3_rhs_ne_zero (by norm_num : (3 : ℝ) < 5)
    (by simp only [ofReal_ofNat]; linear_combination -2 * h)

/-! ### Even-Index Moment Sums -/

/-- Absolute summability of $\sum_{k=1}^{\infty} k^m \zeta(s, 2k)$ for $\mathrm{Re}(s) > m + 2$. -/
theorem summable_hurwitzZeta_two_mul_nat_succ (m : ℕ) {s : ℂ} (hs : (m : ℝ) + 2 < s.re) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((2 * (k + 1) : ℕ) : ℂ)) := by
  refine (((summable_kappaMoment hs).comp_injective (i := fun k : ℕ ↦ 2 * k + 1)
    fun _ _ h ↦ by dsimp only at h; omega).mul_left (((2 : ℂ) ^ m)⁻¹)).congr fun k ↦ ?_
  dsimp only [Function.comp_def]; rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.cast_mul,
    Nat.cast_ofNat, mul_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero m two_ne_zero)]

/-- Relation $\tilde{\kappa}(s; m) = \kappa(s; m) - 2 \sum_{k=1}^{\infty} (2k)^m \zeta(s, 2k)$
for $\mathrm{Re}(s) > m + 2$. -/
theorem kappaMomentTilde_eq_kappaMoment_sub_two_mul (m : ℕ) {s : ℂ} (hs : (m : ℝ) + 2 < s.re) :
    kappaMomentTilde s m = kappaMoment s m -
      2 * ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) ^ m * hurwitzZeta s ((2 * (k + 1) : ℕ) : ℂ) := by
  let f : ℕ → ℂ := fun j ↦ ((j + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((j + 1 : ℕ) : ℂ)
  have hf := summable_kappaMoment hs
  have hf_alt : Summable (fun j : ℕ ↦ (-1 : ℂ) ^ j * f j) :=
    (summable_kappaMomentTilde m hs).congr fun j ↦ by dsimp [f]; ring
  have h2 := ((summable_hurwitzZeta_two_mul_nat_succ m hs).mul_left ((2 : ℂ) ^ m)).congr fun k ↦
    by rw [← mul_assoc, ← mul_pow, ← Nat.cast_ofNat, ← Nat.cast_mul]
  have ht1 : Tendsto (fun K : ℕ ↦ 2 * ∑ k ∈ Finset.range K,
      ((2 * (k + 1) : ℕ) : ℂ) ^ m * hurwitzZeta s ((2 * (k + 1) : ℕ) : ℂ))
      atTop (𝓝 (∑' j : ℕ, (f j - (-1 : ℂ) ^ j * f j))) := by
    refine ((hf.sub hf_alt).hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono
      (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id)).congr fun K ↦ ?_
    dsimp only [Function.comp_def]; rw [sum_range_two_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; rw [show 2 * k + 1 + 1 = 2 * (k + 1)
      by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring
  have hsum := tendsto_nhds_unique ht1 (h2.hasSum.tendsto_sum_nat.const_mul 2)
  rw [hf.tsum_sub hf_alt, ← kappaMoment_def, (show ∑' j : ℕ, (-1 : ℂ) ^ j * f j =
    kappaMomentTilde s m from kappaMomentTilde_def s m ▸ tsum_congr fun j ↦ by dsimp [f]; ring)]
    at hsum; linear_combination -hsum

/-- General even-index moment sum $\sum_{k=1}^{\infty} k^m \zeta(s, 2k)$ for
$\mathrm{Re}(s) > m + 2$. -/
theorem tsum_pow_mul_hurwitzZeta_two_mul (m : ℕ) {s : ℂ} (hs : (m : ℝ) + 2 < s.re) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((2 * (k + 1) : ℕ) : ℂ) =
      ((2 : ℂ) ^ (m + 1))⁻¹ * (kappaMoment s m - kappaMomentTilde s m) := by
  have hrel := kappaMomentTilde_eq_kappaMoment_sub_two_mul m hs
  have heven : ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) ^ m * hurwitzZeta s ((2 * (k + 1) : ℕ) : ℂ) =
      (2 : ℂ) ^ m * ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ m *
        hurwitzZeta s ((2 * (k + 1) : ℕ) : ℂ) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by simp [Nat.cast_mul, mul_pow, mul_assoc]
  rw [heven] at hrel; exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero (m + 1) two_ne_zero)).mpr
    (by rw [pow_succ']; linear_combination hrel)

/-- Closed form for the $m = 1$ even-index Hurwitz zeta moment sum ($\mathrm{Re}(s) > 3$). -/
theorem tsum_nat_succ_mul_hurwitzZeta_two_mul {s : ℂ} (hs : 3 < s.re) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * hurwitzZeta s ((2 * (k + 1) : ℕ) : ℂ) =
      (1 / 8 : ℂ) * ((1 + (2 : ℂ) ^ (1 - s)) * riemannZeta (s - 1) + riemannZeta (s - 2) -
        (2 : ℂ) ^ (1 - s) *
          (hurwitzZeta (s - 1) (1 / 2) + (1 / 2 : ℂ) * hurwitzZeta s (1 / 2))) := by
  have h := tsum_pow_mul_hurwitzZeta_two_mul 1 (s := s) (by norm_num; linarith)
  simp only [pow_one] at h; rw [h, kappaMoment_one_eq hs, kappaMomentTilde_one_eq hs,
    show (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) by
      rw [show (1 : ℂ) - s = 1 + (-s) by ring, cpow_add _ _ two_ne_zero, cpow_one]]; ring

/-- Closed form for the $m = 2$ even-index Hurwitz zeta moment sum ($\mathrm{Re}(s) > 4$). -/
theorem tsum_nat_succ_sq_mul_hurwitzZeta_two_mul {s : ℂ} (hs : 4 < s.re) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 2 * hurwitzZeta s ((2 * (k + 1) : ℕ) : ℂ) =
      (1 / 24 : ℂ) * ((3 * (2 : ℂ) ^ (1 - s) - 1) * riemannZeta (s - 1) +
        6 * (2 : ℂ) ^ (1 - s) * riemannZeta (s - 2) + riemannZeta (s - 3)) := by
  rw [tsum_pow_mul_hurwitzZeta_two_mul 2 (s := s) (by norm_num; linarith), kappaMoment_two_eq hs,
    kappaMomentTilde_two_eq hs, show (2 : ℂ) ^ (2 - s) = 2 * (2 : ℂ) ^ (1 - s) by
      rw [show (2 : ℂ) - s = 1 + (1 - s) by ring, cpow_add _ _ two_ne_zero, cpow_one],
    show (2 : ℂ) ^ (3 - s) = 4 * (2 : ℂ) ^ (1 - s) by
      rw [show (3 : ℂ) - s = 2 + (1 - s) by ring, cpow_add _ _ two_ne_zero,
        show (2 : ℂ) ^ (2 : ℂ) = 4 by norm_cast]]; ring

end Papers.arxiv_2104_00957
