module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification and testing in a stochastic block model with two unequal communities",
   arXiv:2105.08478 (v2), https://arxiv.org/abs/2105.08478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bernoulli Hellinger Affinity and Analytic Bounds for Planted Bisection

Elementary exponential, radical, and binomial tail inequalities, Bernoulli Hellinger affinity
bounds (together with their canonical `InformationTheory.hellingerAffinity` bridge on
`ProbabilityTheory.bernoulliMeasure`), and Kesten–Stigum detectability equivalences for the
planted bisection model with two unequal communities (`arXiv:2105.08478v2`), proved under
standard Lean axioms.

## Main declarations

- **Elementary exponential, radical, and binomial bounds**:
  `Papers.arxiv_2105_08478.exp_neg_mul_div_one_sub_le`,
  `Papers.arxiv_2105_08478.sqrt_one_sub_le_one_sub_half`,
  `Papers.arxiv_2105_08478.one_add_div_pow_le_exp`,
  `Papers.arxiv_2105_08478.sum_choose_mul_pow_le_two_mul_pow_sub_one`,
  `Papers.arxiv_2105_08478.sum_choose_mul_pow_le_two_mul_exp`.
- **Bernoulli Hellinger affinity and canonical Hellinger bridge**:
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_def`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_eq_hellingerAffinity`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_symm`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_nonneg`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_pos`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_le_one`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_self`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_le_one_sub_half_sq`,
  `Papers.arxiv_2105_08478.neg_log_bernoulliHellingerAffinity_ge`,
  `Papers.arxiv_2105_08478.neg_log_bernoulliHellingerAffinity_ge_half_sq`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_rpow_half_le_chernoffHellinger`,
  `Papers.arxiv_2105_08478.bernoulliHellingerAffinity_rpow_half_le_kestenStigum`.
- **Kesten–Stigum detectability equivalences**:
  `Papers.arxiv_2105_08478.sq_sqrt_sub_le_sq_sub_div_add`,
  `Papers.arxiv_2105_08478.tendsto_sq_sub_div_add_iff_tendsto_sq_sqrt_sub`,
  `Papers.arxiv_2105_08478.tendsto_mul_sq_sub_div_add_iff_kestenStigum`,
  `Papers.arxiv_2105_08478.tendsto_mul_sq_sub_div_add_iff_sq_sqrt_sub`.

## Source correspondence

- Auxiliary analytic and binomial inequalities (Appendix D, Lemmas D.1–D.4).
- Bernoulli Hellinger affinity and scaling bounds (Section 2, Appendix C.3, Appendix C.5).
- Equivalence of Kesten–Stigum detectability criteria (Section 1, Eq. (1), and Appendix C.6).
-/

public section

namespace Papers.arxiv_2105_08478

/-! ### Elementary exponential, radical, and binomial bounds -/

/-- For `C ≥ 2` and `x ≥ √(2 / C)`, we have `exp (-C * x) / (1 - exp (-x)) ≤ exp (-C * x / 4)`. -/
theorem exp_neg_mul_div_one_sub_le {C x : ℝ} (hC : 2 ≤ C) (hx : Real.sqrt (2 / C) ≤ x) :
    Real.exp (-(C * x)) / (1 - Real.exp (-x)) ≤ Real.exp (-(C * x) / 4) := by
  have hC_pos : 0 < C := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hx
  have h_one_sub_ge : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hstep1 : Real.exp (-(C * x)) / (1 - Real.exp (-x)) ≤
      Real.exp (-(C * x)) / (x * Real.exp (-x)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h_one_sub_ge
  have hstep1_eq : Real.exp (-(C * x)) / (x * Real.exp (-x)) = Real.exp (-((C - 1) * x)) / x := by
    rw [show Real.exp (-(C * x)) / (x * Real.exp (-x)) =
      (Real.exp (-(C * x)) / Real.exp (-x)) / x by ring, ← Real.exp_sub]
    ring_nf
  have hstep2 : Real.exp (-((C - 1) * x)) / x ≤ Real.exp (-(C * x / 2)) / x := by
    gcongr; nlinarith
  have hx_sq : 2 / C ≤ x ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h_inv_le : 1 / (2 * x) ≤ C * x / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(div_le_iff₀' hC_pos).mp hx_sq]
  have hstep3 : Real.exp (-(C * x / 2)) / x =
      (x⁻¹ * Real.exp (-(C * x / 4))) * Real.exp (-(C * x) / 4) := by
    rw [mul_assoc, ← Real.exp_add, div_eq_inv_mul]; ring_nf
  have h_ye : x⁻¹ * Real.exp (-(1 / (2 * x))) ≤ 1 := by
    have h_e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hy2 : x⁻¹ ≤ 2 * Real.exp (x⁻¹ / 2 - 1) := by
      linarith [Real.add_one_le_exp (x⁻¹ / 2 - 1)]
    have hy3 : 2 * Real.exp (x⁻¹ / 2 - 1) ≤ Real.exp 1 * Real.exp (x⁻¹ / 2 - 1) :=
      mul_le_mul_of_nonneg_right h_e2 (Real.exp_pos _).le
    rw [← Real.exp_add, add_sub_cancel] at hy3
    have hy4 : x⁻¹ ≤ Real.exp (1 / (2 * x)) := by
      rw [show x⁻¹ / 2 = 1 / (2 * x) by ring] at hy2 hy3; linarith
    have hmul := mul_le_mul_of_nonneg_right hy4 (Real.exp_pos (-(1 / (2 * x)))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  calc
    Real.exp (-(C * x)) / (1 - Real.exp (-x))
        ≤ Real.exp (-(C * x)) / (x * Real.exp (-x)) := hstep1
    _ = Real.exp (-((C - 1) * x)) / x := hstep1_eq
    _ ≤ Real.exp (-(C * x / 2)) / x := hstep2
    _ = (x⁻¹ * Real.exp (-(C * x / 4))) * Real.exp (-(C * x) / 4) := hstep3
    _ ≤ (x⁻¹ * Real.exp (-(1 / (2 * x)))) * Real.exp (-(C * x) / 4) := by gcongr
    _ ≤ 1 * Real.exp (-(C * x) / 4) := by gcongr
    _ = Real.exp (-(C * x) / 4) := one_mul _

/-- For `x ∈ [0, 1]`, `√(1 - x) ≤ 1 - x / 2`. -/
theorem sqrt_one_sub_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  let f : ℝ → ℝ := fun u ↦ 1 - u / 2 - Real.sqrt (1 - u)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := Continuous.continuousOn (by fun_prop)
  have hf_deriv : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt f (-1 / 2 + (2 * Real.sqrt (1 - u))⁻¹) (interior (Set.Icc 0 1)) u := by
    intro u hu
    rw [interior_Icc] at hu
    have h_lin : HasDerivAt (fun v : ℝ ↦ 1 - v / 2) (-1 / 2) u :=
      (((hasDerivAt_id' u).div_const 2).const_sub 1).congr_deriv (by norm_num)
    have h_sub : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u :=
      ((hasDerivAt_id' u).const_sub 1).congr_deriv (by norm_num)
    have h_sqrt : HasDerivAt (fun v : ℝ ↦ Real.sqrt (1 - v))
        (1 / (2 * Real.sqrt (1 - u)) * (-1)) u :=
      (Real.hasDerivAt_sqrt (sub_pos.mpr hu.2).ne').comp u h_sub
    exact (h_lin.fun_sub h_sqrt).hasDerivWithinAt.congr_deriv (by ring)
  have hf_nonneg : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1),
      0 ≤ -1 / 2 + (2 * Real.sqrt (1 - u))⁻¹ := by
    intro u hu
    rw [interior_Icc] at hu
    have hsqrt_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (sub_pos.mpr hu.2)
    have hsqrt_le : Real.sqrt (1 - u) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hu.1])
    have h_inv : (1 / 2 : ℝ) ≤ (2 * Real.sqrt (1 - u))⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hf_cont hf_deriv hf_nonneg
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  norm_num [f] at hle
  linarith

/-- For every positive natural number `r` and real `x > -r`, `(1 + x / r) ^ r ≤ exp x`. -/
theorem one_add_div_pow_le_exp {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : -(r : ℝ) < x) :
    (1 + x / r) ^ r ≤ Real.exp x := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hbase_nonneg : 0 ≤ 1 + x / r := by
    have hpos : 0 < ((r : ℝ) + x) / r := div_pos (by linarith) hr_pos
    have heq : 1 + x / r = ((r : ℝ) + x) / r := by field_simp
    linarith
  have hexp : 1 + x / r ≤ Real.exp (x / r) := by linarith [Real.add_one_le_exp (x / r)]
  calc
    (1 + x / r) ^ r ≤ (Real.exp (x / r)) ^ r := pow_le_pow_left₀ hbase_nonneg hexp r
    _ = Real.exp ((r : ℝ) * (x / r)) := (Real.exp_nat_mul (x / r) r).symm
    _ = Real.exp x := by field_simp

/-- Symmetrized binomial tail bound: for `x ∈ [0, 1]`,
`∑ k ∈ [1, n), C(n, k) x^{k(n - k)} ≤ 2 ((1 + x^{n / 2}) ^ n - 1)`. -/
theorem sum_choose_mul_pow_le_two_mul_pow_sub_one (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * x ^ (k * (n - k)) ≤
      2 * ((1 + x ^ ((n : ℝ) / 2)) ^ n - 1) := by
  let f : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * x ^ (k * (n - k))
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hsum1 : ∑ k ∈ Finset.Ico 1 n, f k ≤ 2 * ∑ k ∈ Finset.Ico 1 (n / 2 + 1), f k := by
    rcases le_or_gt n 1 with hn1 | hn2
    · rw [Finset.Ico_eq_empty_of_le hn1, Finset.sum_empty]
      linarith [Finset.sum_nonneg (s := Finset.Ico 1 (n / 2 + 1)) fun k _ ↦ hf_nonneg k]
    · have h_split := Finset.sum_Ico_consecutive f (by omega : 1 ≤ n / 2 + 1)
        (by omega : n / 2 + 1 ≤ n)
      have h_img_sub : (Finset.Ico (n / 2 + 1) n).image (fun k ↦ n - k) ⊆
          Finset.Ico 1 (n / 2 + 1) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        rw [Finset.mem_Ico] at hk ⊢; omega
      have h_inj : Set.InjOn (fun k ↦ n - k) (Finset.Ico (n / 2 + 1) n : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at heq; omega
      have h_symm_sum : ∑ k ∈ Finset.Ico (n / 2 + 1) n, f k =
          ∑ k ∈ Finset.Ico (n / 2 + 1) n, f (n - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := (Finset.mem_Ico.mp hk).2.le
        simp only [f, Nat.choose_symm hkn, Nat.sub_sub_self hkn, mul_comm (n - k) k]
      have h_tail : ∑ k ∈ Finset.Ico (n / 2 + 1) n, f k ≤
          ∑ k ∈ Finset.Ico 1 (n / 2 + 1), f k := by
        rw [h_symm_sum, ← Finset.sum_image h_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg h_img_sub fun k _ _ ↦ hf_nonneg k
      linarith
  have hterm : ∀ k ∈ Finset.Ico 1 (n / 2 + 1),
      f k ≤ (n.choose k : ℝ) * (x ^ ((n : ℝ) / 2)) ^ k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkn : k ≤ n := by omega
    have hn_pos : 0 < n := by omega
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · have hk_pos : 0 < k := hk.1
      have hexp_pos : 0 < k * (n - k) := Nat.mul_pos hk_pos (by omega)
      rw [zero_pow hexp_pos.ne', Real.zero_rpow (by positivity), zero_pow hk_pos.ne']
    · rw [← Real.rpow_natCast x (k * (n - k)), ← Real.rpow_natCast (x ^ ((n : ℝ) / 2)) k,
        ← Real.rpow_mul hx0]
      refine Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 ?_
      have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 := by
        have h2k : (2 : ℝ) * k ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
        linarith
      have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkn]; linarith
      calc
        ((n : ℝ) / 2) * (k : ℝ) ≤ ((n - k : ℕ) : ℝ) * (k : ℝ) := by gcongr
        _ = ((k * (n - k) : ℕ) : ℝ) := by push_cast; ring
  have hsum2 : ∑ k ∈ Finset.Ico 1 (n / 2 + 1), f k ≤
      ∑ k ∈ Finset.Ico 1 (n + 1), (n.choose k : ℝ) * (x ^ ((n : ℝ) / 2)) ^ k :=
    (Finset.sum_le_sum hterm).trans <| Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hk).1, by have := (Finset.mem_Ico.mp hk).2; omega⟩)
      fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg hx0 _) _)
  have hbinom : ∑ k ∈ Finset.Ico 1 (n + 1), (n.choose k : ℝ) * (x ^ ((n : ℝ) / 2)) ^ k =
      (1 + x ^ ((n : ℝ) / 2)) ^ n - 1 := by
    have hadd := add_pow (x ^ ((n : ℝ) / 2)) (1 : ℝ) n
    simp only [one_pow, mul_one] at hadd
    rw [add_comm, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at hadd
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hadd
    have h_eq : ∑ k ∈ Finset.Ico 1 (n + 1), (n.choose k : ℝ) * (x ^ ((n : ℝ) / 2)) ^ k =
        ∑ k ∈ Finset.Ico 1 (n + 1), (x ^ ((n : ℝ) / 2)) ^ k * (n.choose k : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    linarith
  linarith

/-- Exponential binomial tail bound: for `x ∈ [0, 1]`,
`∑ k ∈ [1, n), C(n, k) x^{k(n - k)} ≤ 2 n x^{n / 2} exp (n x^{n / 2})`. -/
theorem sum_choose_mul_pow_le_two_mul_exp (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * x ^ (k * (n - k)) ≤
      2 * n * x ^ ((n : ℝ) / 2) * Real.exp (n * x ^ ((n : ℝ) / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  have h1 := sum_choose_mul_pow_le_two_mul_pow_sub_one n hx0 hx1
  set y : ℝ := x ^ ((n : ℝ) / 2)
  have hy_nonneg : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hpow : (1 + y) ^ n ≤ Real.exp (n * y) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [show 1 + y = 1 + (n * y) / n by field_simp]
    refine one_add_div_pow_le_exp hn_pos ?_
    have hn_cast_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    linarith [mul_nonneg hn_cast_pos.le hy_nonneg]
  have hexp_sub : Real.exp (n * y) - 1 ≤ (n * y) * Real.exp (n * y) := by
    have h3 := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(n * y))) (Real.exp_pos (n * y)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    linarith
  calc
    ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * x ^ (k * (n - k))
        ≤ 2 * ((1 + y) ^ n - 1) := h1
    _ ≤ 2 * (Real.exp (n * y) - 1) := by linarith
    _ ≤ 2 * ((n * y) * Real.exp (n * y)) := by linarith
    _ = 2 * n * y * Real.exp (n * y) := by ring

/-! ### Bernoulli Hellinger affinity and canonical Hellinger bridge -/

/-- The Hellinger affinity between `Bernoulli(p)` and `Bernoulli(q)`:
`√(p q) + √((1 - p)(1 - q))`. -/
noncomputable def bernoulliHellingerAffinity (p q : ℝ) : ℝ :=
  Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q))

/-- Definitional expansion of `bernoulliHellingerAffinity`. -/
theorem bernoulliHellingerAffinity_def (p q : ℝ) :
    bernoulliHellingerAffinity p q = Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q)) := by rfl

/-- On `unitInterval`, `bernoulliHellingerAffinity` agrees with the measure-theoretic Hellinger
affinity `InformationTheory.hellingerAffinity` between the canonical Bernoulli measures on
`Bool`. -/
theorem bernoulliHellingerAffinity_eq_hellingerAffinity (p q : unitInterval) :
    bernoulliHellingerAffinity (p : ℝ) (q : ℝ) =
      InformationTheory.hellingerAffinity
        (ProbabilityTheory.bernoulliMeasure true false p)
        (ProbabilityTheory.bernoulliMeasure true false q) := by
  rw [InformationTheory.hellingerAffinity_eq_sum_sqrt, Fintype.sum_bool]
  have ht (r : unitInterval) :
      (ProbabilityTheory.bernoulliMeasure true false r).real {true} = (r : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem r
      (measurableSet_singleton true) rfl (by simp)
  have hf (r : unitInterval) :
      (ProbabilityTheory.bernoulliMeasure true false r).real {false} = 1 - (r : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem r
      (measurableSet_singleton false) (by simp) rfl
  rw [ht p, ht q, hf p, hf q, bernoulliHellingerAffinity_def]

/-- Symmetry of the Bernoulli Hellinger affinity. -/
theorem bernoulliHellingerAffinity_symm (p q : ℝ) :
    bernoulliHellingerAffinity p q = bernoulliHellingerAffinity q p := by
  simp only [bernoulliHellingerAffinity_def, mul_comm]

/-- The Bernoulli Hellinger affinity is everywhere nonnegative. -/
theorem bernoulliHellingerAffinity_nonneg (p q : ℝ) :
    0 ≤ bernoulliHellingerAffinity p q := by
  rw [bernoulliHellingerAffinity_def]; positivity

/-- For `p, q ∈ (0, 1)`, the Bernoulli Hellinger affinity is strictly positive. -/
theorem bernoulliHellingerAffinity_pos {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 < bernoulliHellingerAffinity p q := by
  rw [bernoulliHellingerAffinity_def]
  linarith [Real.sqrt_pos.mpr (mul_pos hp.1 hq.1), Real.sqrt_nonneg ((1 - p) * (1 - q))]

/-- For `p, q ∈ [0, 1]`, the Bernoulli Hellinger affinity is at most `1`. -/
theorem bernoulliHellingerAffinity_le_one {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    bernoulliHellingerAffinity p q ≤ 1 := by
  rw [bernoulliHellingerAffinity_def, Real.sqrt_mul hp.1, Real.sqrt_mul (sub_nonneg.mpr hp.2)]
  have h1 : Real.sqrt p * Real.sqrt q ≤ (p + q) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q), Real.sq_sqrt hp.1, Real.sq_sqrt hq.1]
  have h2 : Real.sqrt (1 - p) * Real.sqrt (1 - q) ≤ ((1 - p) + (1 - q)) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (1 - p) - Real.sqrt (1 - q)),
      Real.sq_sqrt (sub_nonneg.mpr hp.2), Real.sq_sqrt (sub_nonneg.mpr hq.2)]
  linarith

/-- For `p ∈ [0, 1]`, the Bernoulli Hellinger affinity of `p` with itself equals `1`. -/
@[simp]
theorem bernoulliHellingerAffinity_self {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bernoulliHellingerAffinity p p = 1 := by
  rw [bernoulliHellingerAffinity_def, ← sq, ← sq, Real.sqrt_sq hp.1,
    Real.sqrt_sq (sub_nonneg.mpr hp.2), add_sub_cancel]

/-- For `p, q ∈ [0, 1]`, `ρ(p, q) ≤ 1 - (1 / 2) (√p - √q)^2 + p q / 4`. -/
theorem bernoulliHellingerAffinity_le_one_sub_half_sq {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    bernoulliHellingerAffinity p q ≤
      1 - (1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 + p * q / 4 := by
  rw [bernoulliHellingerAffinity_def, Real.sqrt_mul hp.1, Real.sqrt_mul (sub_nonneg.mpr hp.2)]
  have hmul : Real.sqrt (1 - p) * Real.sqrt (1 - q) ≤ (1 - p / 2) * (1 - q / 2) :=
    mul_le_mul (sqrt_one_sub_le_one_sub_half hp.1 hp.2) (sqrt_one_sub_le_one_sub_half hq.1 hq.2)
      (Real.sqrt_nonneg _) (by linarith [hp.2])
  nlinarith [Real.sq_sqrt hp.1, Real.sq_sqrt hq.1]

/-- For `p, q ∈ (0, 1)`, `(1 / 2) (√p - √q)^2 - p q / 4 ≤ -log ρ(p, q)`. -/
theorem neg_log_bernoulliHellingerAffinity_ge {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    (1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 - p * q / 4 ≤
      -Real.log (bernoulliHellingerAffinity p q) := by
  linarith [Real.log_le_sub_one_of_pos (bernoulliHellingerAffinity_pos hp hq),
    bernoulliHellingerAffinity_le_one_sub_half_sq
      (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq)]

/-- Exact Hellinger identity lower bound: for `p, q ∈ (0, 1)`,
`(1 / 2) (√p - √q)^2 ≤ -log ρ(p, q)`. -/
theorem neg_log_bernoulliHellingerAffinity_ge_half_sq {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    (1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 ≤
      -Real.log (bernoulliHellingerAffinity p q) := by
  have hp0 := hp.1.le
  have hq0 := hq.1.le
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2.le
  have h_id : 2 - 2 * bernoulliHellingerAffinity p q =
      (Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 := by
    rw [bernoulliHellingerAffinity_def, Real.sqrt_mul hp0, Real.sqrt_mul hp1]
    nlinarith [Real.sq_sqrt hp0, Real.sq_sqrt hq0, Real.sq_sqrt hp1, Real.sq_sqrt hq1,
      sq_nonneg (Real.sqrt p - Real.sqrt q), sq_nonneg (Real.sqrt (1 - p) - Real.sqrt (1 - q))]
  have hρ_le :
      bernoulliHellingerAffinity p q ≤ 1 - (1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 := by
    linarith [sq_nonneg (Real.sqrt (1 - p) - Real.sqrt (1 - q))]
  linarith [Real.log_le_sub_one_of_pos (bernoulliHellingerAffinity_pos hp hq)]

private theorem bernoulliHellingerAffinity_rpow_half_le_exp (n : ℕ) {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2) ≤
      Real.exp (-((n : ℝ) / 2 * ((1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 - p * q / 4))) := by
  rw [Real.rpow_def_of_pos (bernoulliHellingerAffinity_pos hp hq)]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log (bernoulliHellingerAffinity p q) ≤
      -((1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 - p * q / 4) := by
    linarith [neg_log_bernoulliHellingerAffinity_ge hp hq]
  calc
    Real.log (bernoulliHellingerAffinity p q) * ((n : ℝ) / 2)
        ≤ -((1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 - p * q / 4) * ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = -((n : ℝ) / 2 * ((1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 - p * q / 4)) := by ring

/-- Chernoff–Hellinger scaling bound: when `2 ≤ n` and `p = a log n / n`, `q = b log n / n`
lie in `(0, 1)`, `ρ(p, q)^{n / 2} ≤ exp (-(1/4)(√a - √b)^2 log n + (1/(8n)) a b (log n)^2)`. -/
theorem bernoulliHellingerAffinity_rpow_half_le_chernoffHellinger {n : ℕ} (hn : 2 ≤ n)
    {p q a b : ℝ} (hp_mem : p ∈ Set.Ioo 0 1) (hq_mem : q ∈ Set.Ioo 0 1)
    (hp : p = a * Real.log n / n) (hq : q = b * Real.log n / n) :
    bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2) ≤
      Real.exp (-(1 / 4) * (Real.sqrt a - Real.sqrt b) ^ 2 * Real.log n +
        (1 / (8 * n)) * a * b * (Real.log n) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ha_nonneg : 0 ≤ a :=
    ((mul_pos_iff_of_pos_right hlog_pos).mp
      ((div_pos_iff_of_pos_right hn_pos).mp (hp ▸ hp_mem.1))).le
  have hb_nonneg : 0 ≤ b :=
    ((mul_pos_iff_of_pos_right hlog_pos).mp
      ((div_pos_iff_of_pos_right hn_pos).mp (hq ▸ hq_mem.1))).le
  refine (bernoulliHellingerAffinity_rpow_half_le_exp n hp_mem hq_mem).trans
    (Real.exp_le_exp.mpr ?_)
  have h_eq : -((n : ℝ) / 2 * ((1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 - p * q / 4)) =
      -(1 / 4) * (Real.sqrt a - Real.sqrt b) ^ 2 * Real.log n +
        (1 / (8 * n)) * a * b * (Real.log n) ^ 2 := by
    rw [show p = a * (Real.log n / n) by rw [hp]; ring,
      show q = b * (Real.log n / n) by rw [hq]; ring,
      Real.sqrt_mul ha_nonneg, Real.sqrt_mul hb_nonneg, ← sub_mul, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp; ring
  linarith

/-- Kesten–Stigum scaling bound: when `1 ≤ n` and `p = c / n`, `q = d / n` lie in `(0, 1)`,
`ρ(p, q)^{n / 2} ≤ exp (-((1/4)(√c - √d)^2 - (1/(8n)) c d))`. -/
theorem bernoulliHellingerAffinity_rpow_half_le_kestenStigum {n : ℕ} (hn : 1 ≤ n)
    {p q c d : ℝ} (hp_mem : p ∈ Set.Ioo 0 1) (hq_mem : q ∈ Set.Ioo 0 1)
    (hp : p = c / n) (hq : q = d / n) :
    bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2) ≤
      Real.exp (-((1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 - (1 / (8 * n)) * c * d)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc_nonneg : 0 ≤ c := ((div_pos_iff_of_pos_right hn_pos).mp (hp ▸ hp_mem.1)).le
  have hd_nonneg : 0 ≤ d := ((div_pos_iff_of_pos_right hn_pos).mp (hq ▸ hq_mem.1)).le
  refine (bernoulliHellingerAffinity_rpow_half_le_exp n hp_mem hq_mem).trans
    (Real.exp_le_exp.mpr ?_)
  have h_eq : -((n : ℝ) / 2 * ((1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 - p * q / 4)) =
      -((1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 - (1 / (8 * n)) * c * d) := by
    rw [show p = c * (1 / n) by rw [hp]; ring, show q = d * (1 / n) by rw [hq]; ring,
      Real.sqrt_mul hc_nonneg, Real.sqrt_mul hd_nonneg, ← sub_mul, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp; ring
  linarith

/-! ### Kesten–Stigum detectability equivalences -/

/-- Two-sided factor-`2` equivalence between `(√c - √d)^2` and `(c - d)^2 / (c + d)` for
nonnegative `c, d` with `0 < c + d`. -/
theorem sq_sqrt_sub_le_sq_sub_div_add {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d) :
    (Real.sqrt c - Real.sqrt d) ^ 2 ≤ (c - d) ^ 2 / (c + d) ∧
      (c - d) ^ 2 / (c + d) ≤ 2 * (Real.sqrt c - Real.sqrt d) ^ 2 := by
  set u : ℝ := Real.sqrt c
  set v : ℝ := Real.sqrt d
  have hu : 0 ≤ u := Real.sqrt_nonneg c
  have hv : 0 ≤ v := Real.sqrt_nonneg d
  have huc : u ^ 2 = c := Real.sq_sqrt hc
  have hvd : v ^ 2 = d := Real.sq_sqrt hd
  have hdiff : c - d = (u - v) * (u + v) := by rw [← huc, ← hvd]; ring
  have hsum : c + d = u ^ 2 + v ^ 2 := by rw [← huc, ← hvd]
  refine ⟨(le_div_iff₀ hcd).mpr ?_, (div_le_iff₀ hcd).mpr ?_⟩
  · rw [hdiff, hsum, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  · rw [hdiff, hsum, mul_pow]
    calc
      (u - v) ^ 2 * (u + v) ^ 2 ≤ (u - v) ^ 2 * (2 * (u ^ 2 + v ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - v)]) (sq_nonneg _)
      _ = 2 * (u - v) ^ 2 * (u ^ 2 + v ^ 2) := by ring

private theorem tendsto_sq_sub_div_add_iff_tendsto_sq_sqrt_sub_of_eventually {c d : ℕ → ℝ}
    (hc : ∀ᶠ n in Filter.atTop, 0 ≤ c n) (hd : ∀ᶠ n in Filter.atTop, 0 ≤ d n)
    (hcd : ∀ᶠ n in Filter.atTop, 0 < c n + d n) :
    Filter.Tendsto (fun n ↦ (c n - d n) ^ 2 / (c n + d n)) Filter.atTop Filter.atTop ↔
      Filter.Tendsto (fun n ↦ (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2)
        Filter.atTop Filter.atTop := by
  constructor
  · intro h
    have h2 : Filter.Tendsto (fun n ↦ 2 * (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2)
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h
      filter_upwards [hc, hd, hcd] with n hcn hdn hcdn
      exact (sq_sqrt_sub_le_sq_sub_div_add hcn hdn hcdn).2
    rw [Filter.tendsto_atTop] at h2 ⊢
    intro b
    filter_upwards [h2 (2 * b)] with n hn; linarith
  · intro h
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h
    filter_upwards [hc, hd, hcd] with n hcn hdn hcdn
    exact (sq_sqrt_sub_le_sq_sub_div_add hcn hdn hcdn).1

/-- Equivalence of the Kesten–Stigum divergence conditions for nonnegative degree parameters:
`(c n - d n)^2 / (c n + d n) → ∞` if and only if `(√(c n) - √(d n))^2 → ∞`. -/
theorem tendsto_sq_sub_div_add_iff_tendsto_sq_sqrt_sub {c d : ℕ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hd : ∀ n, 0 ≤ d n) (hcd : ∀ n, 0 < c n + d n) :
    Filter.Tendsto (fun n ↦ (c n - d n) ^ 2 / (c n + d n)) Filter.atTop Filter.atTop ↔
      Filter.Tendsto (fun n ↦ (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2)
        Filter.atTop Filter.atTop := by
  exact tendsto_sq_sub_div_add_iff_tendsto_sq_sqrt_sub_of_eventually
    (Filter.Eventually.of_forall hc) (Filter.Eventually.of_forall hd)
    (Filter.Eventually.of_forall hcd)

/-- Equivalence between the edge-probability detectability divergence
`n (p n - q n)^2 / (p n + q n) → ∞` and the Kesten–Stigum ratio `(c n - d n)^2 / (c n + d n) → ∞`
when `p n = c n / n` and `q n = d n / n` eventually for `p n, q n ∈ (0, 1)`. -/
theorem tendsto_mul_sq_sub_div_add_iff_kestenStigum {p q c d : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (hpc : ∀ᶠ n in Filter.atTop, p n = c n / n)
    (hqd : ∀ᶠ n in Filter.atTop, q n = d n / n) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n - q n) ^ 2 / (p n + q n))
        Filter.atTop Filter.atTop ↔
      Filter.Tendsto (fun n ↦ (c n - d n) ^ 2 / (c n + d n))
        Filter.atTop Filter.atTop := by
  refine Filter.tendsto_congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hpc, hqd] with n hn hpn hqn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc_pos : 0 < c n := (div_pos_iff_of_pos_right hn_pos).mp (hpn ▸ (hp n).1)
  have hd_pos : 0 < d n := (div_pos_iff_of_pos_right hn_pos).mp (hqn ▸ (hq n).1)
  have hcd_ne : c n + d n ≠ 0 := (add_pos hc_pos hd_pos).ne'
  rw [hpn, hqn]; field_simp

/-- Equivalence between the edge-probability detectability divergence
`n (p n - q n)^2 / (p n + q n) → ∞` and the Hellinger square-root divergence
`(√(c n) - √(d n))^2 → ∞` when `p n = c n / n` and `q n = d n / n` eventually for
`p n, q n ∈ (0, 1)`. -/
theorem tendsto_mul_sq_sub_div_add_iff_sq_sqrt_sub {p q c d : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (hpc : ∀ᶠ n in Filter.atTop, p n = c n / n)
    (hqd : ∀ᶠ n in Filter.atTop, q n = d n / n) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n - q n) ^ 2 / (p n + q n))
        Filter.atTop Filter.atTop ↔
      Filter.Tendsto (fun n ↦ (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2)
        Filter.atTop Filter.atTop := by
  rw [tendsto_mul_sq_sub_div_add_iff_kestenStigum hp hq hpc hqd]
  refine tendsto_sq_sub_div_add_iff_tendsto_sq_sqrt_sub_of_eventually ?_ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hpc] with n hn hpn
    exact ((div_pos_iff_of_pos_right (by exact_mod_cast hn)).mp (hpn ▸ (hp n).1)).le
  · filter_upwards [Filter.eventually_ge_atTop 1, hqd] with n hn hqn
    exact ((div_pos_iff_of_pos_right (by exact_mod_cast hn)).mp (hqn ▸ (hq n).1)).le
  · filter_upwards [Filter.eventually_ge_atTop 1, hpc, hqd] with n hn hpn hqn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact add_pos ((div_pos_iff_of_pos_right hn_pos).mp (hpn ▸ (hp n).1))
      ((div_pos_iff_of_pos_right hn_pos).mp (hqn ▸ (hq n).1))

end Papers.arxiv_2105_08478
