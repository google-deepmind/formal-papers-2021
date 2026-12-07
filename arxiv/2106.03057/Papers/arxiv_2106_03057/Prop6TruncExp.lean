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
public import Papers.arxiv_2106_03057.Prop6Steinhaus

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncated-Exponential, Block-Degree, and Prime-Sum Preliminaries for Proposition 3.6

This module establishes the sharp quadratic truncated-exponential comparison bound
`exp_two_mul_le_one_add_truncExpReal_sq`, block-degree growth bounds, prime-reciprocal sum bounds
across the three dyadic comparison regions, and the Steinhaus cross-product exponent factorization
needed for Proposition 3.6 in Peng Gao's paper *Sharp lower bounds for moments of $\zeta'(\rho)$*
(`arXiv:2106.03057v1`, Subsection 3.10).
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology
open RiemannZeta.DerivativeMoments SteinhausMultiplicative

/-- Haar probability measure on the infinite polytorus `ℕ → Circle`. -/
noncomputable abbrev μH : Measure (ℕ → Circle) := TauCeti.haarProb (ℕ → Circle)

/-- Any continuous function on `ℕ → Circle` is integrable with respect to `μH`. -/
theorem haarInt {E : Type*} [NormedAddCommGroup E] {f : (ℕ → Circle) → E}
    (hf : Continuous f) : Integrable f μH :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)

/-- Continuity of the canonical coercion `Circle → ℂ`. -/
theorem cont_circle_coe : Continuous fun w : Circle ↦ (w : ℂ) := continuous_subtype_val

/-- Continuity of `x ↦ (steinhausChar n x : ℂ)` on `ℕ → Circle`. -/
theorem cont_steinhaus (n : ℕ) :
    Continuous (fun x : ℕ → Circle ↦ (steinhausChar n x : ℂ)) :=
  (PontryaginDual.toContinuousMap (steinhausChar n)).continuous.congr
    (PontryaginDual.toContinuousMap_apply (steinhausChar n))

/-- Every element of `primeBlock j T` is prime. -/
theorem prime_of_mem_primeBlock {j : ℕ} {T : ℝ} {p : ℕ} (hp : p ∈ primeBlock j T) :
    p.Prime :=
  (Finset.mem_filter.mp (primeBlock_def j T ▸ hp)).2

/-- Basic threshold bounds implied by `exp (exp 25) ≤ T`. -/
theorem T_bounds_25 {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T) :
    Real.exp (Real.exp 10) ≤ T ∧ 1 < T ∧ Real.exp 1 < T ∧ 25 ≤ Real.log (Real.log T) := by
  have h25 : (26 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
  have hlT : Real.exp 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  exact ⟨(Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))).trans hT,
    (Real.one_lt_exp_iff.mpr (by linarith only [h25])).trans_le hT,
    (Real.exp_lt_exp.mpr (by linarith only [h25])).trans_le hT,
    by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlT⟩

/-! ## Section 1: Sharp Truncated-Exponential Comparison and Block Degree Bounds -/

private lemma pow_le_exp_mul_fac (k : ℕ) : (k : ℝ) ^ k ≤ Real.exp k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Real.exp_add]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hstep : ((k : ℝ) + 1) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k := by
        have h2 : (1 + (k : ℝ)⁻¹) * (k : ℝ) = (k : ℝ) + 1 := by field_simp [hk_pos.ne']
        rw [← h2, mul_pow]
        exact mul_le_mul_of_nonneg_right Real.one_add_inv_pow_le_exp (by positivity)
      calc
        ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by ring
        _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (Real.exp k * (k.factorial : ℝ))) := by gcongr
        _ = Real.exp k * Real.exp 1 * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by ring

/-- Sharp quadratic truncated-exponential comparison bound for `8 ≤ r` and `|x| ≤ r / exp 2`:
`exp (2 * x) ≤ (1 + 4 * (1 / 2) ^ r) * (truncExpReal r x) ^ 2`. -/
theorem exp_two_mul_le_one_add_truncExpReal_sq {r : ℕ} (hr : 8 ≤ r) {x : ℝ}
    (hx : |x| ≤ (r : ℝ) / Real.exp 2) :
    Real.exp (2 * x) ≤ (1 + 4 * (1 / 2 : ℝ) ^ r) * (truncExpReal r x) ^ 2 := by
  set A : ℝ := Real.exp (-2 : ℝ)
  have hxA : |x| ≤ (r : ℝ) * A := by
    simpa only [A, Real.exp_neg, div_eq_mul_inv] using hx
  have hdiv : |x| / (((r + 1).succ : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _)) two_pos]
    have hA : 2 * A ≤ 1 := by
      dsimp only [A]; rw [Real.exp_neg]
      nlinarith only [Real.add_one_le_exp (2 : ℝ), mul_inv_cancel₀ (Real.exp_pos 2).ne']
    have hr1 : (r : ℝ) ≤ (((r + 1).succ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r ≤ (r + 1).succ)
    nlinarith only [hxA, hA, hr1, abs_nonneg x]
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := r + 1)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hdiv)
  have hcast : ((Real.exp x - truncExpReal r x : ℝ) : ℂ) =
      Complex.exp (x : ℂ) - ∑ m ∈ Finset.range (r + 1), (x : ℂ) ^ m / m.factorial := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, truncExpReal_def]
    simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hb
  have hpow_bd : |x| ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ Real.exp (r + 1) * A ^ (r + 1) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    calc |x| ^ (r + 1) ≤ ((r : ℝ) * A) ^ (r + 1) := pow_le_pow_left₀ (abs_nonneg x) hxA _
      _ = (r : ℝ) ^ (r + 1) * A ^ (r + 1) := mul_pow _ _ _
      _ ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1) * A ^ (r + 1) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg r) (Nat.cast_le.mpr (by omega)) _) (by positivity)
      _ ≤ (Real.exp ((r + 1 : ℕ) : ℝ) * ((r + 1).factorial : ℝ)) * A ^ (r + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_exp_mul_fac (r + 1)) (by positivity)
      _ = Real.exp (r + 1) * A ^ (r + 1) * ((r + 1).factorial : ℝ) := by
          rw [Nat.cast_add_one]; ring
  have hstep : Real.exp (1 + A) * A ≤ 1 / 2 := by
    have hn2 : A < 1 / 7 := by
      dsimp only [A]; rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
      nlinarith only [Real.exp_neg_one_lt_d9, (Real.exp_pos (-1 : ℝ)).le]
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hn2, Real.log_two_lt_d9] :
      1 + A + -2 ≤ -Real.log 2)).trans_eq (by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div])
  have h2e : 2 * Real.exp 1 * A ≤ 1 := by
    dsimp only [A]; rw [mul_assoc, ← Real.exp_add, show (1 : ℝ) + -2 = -1 by norm_num]
    linarith only [Real.exp_neg_one_lt_half]
  have hid : 1 - Real.exp (-x) * truncExpReal r x =
      Real.exp (-x) * (Real.exp x - truncExpReal r x) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_pow : Real.exp ((r : ℝ) * A) * Real.exp (r : ℝ) = (Real.exp (1 + A)) ^ r := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have herr : |1 - Real.exp (-x) * truncExpReal r x| ≤ (1 / 2 : ℝ) ^ r := by
    rw [hid, abs_mul, abs_of_pos (Real.exp_pos (-x))]
    calc Real.exp (-x) * |Real.exp x - truncExpReal r x|
        ≤ Real.exp ((r : ℝ) * A) * (Real.exp (r + 1) * A ^ (r + 1) * 2) :=
          mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs x).trans hxA))
            (hb.trans (mul_le_mul_of_nonneg_right hpow_bd zero_le_two))
            (abs_nonneg _) (Real.exp_nonneg _)
      _ = (2 * Real.exp 1 * A) * ((Real.exp ((r : ℝ) * A) * Real.exp (r : ℝ)) * A ^ r) := by
          rw [Real.exp_add (r : ℝ) 1, pow_succ A r]; ring
      _ = (2 * Real.exp 1 * A) * (Real.exp (1 + A) * A) ^ r := by rw [hexp_pow, mul_pow]
      _ ≤ 1 * (1 / 2 : ℝ) ^ r := mul_le_mul h2e
          (pow_le_pow_left₀ (by positivity) hstep r) (by positivity) zero_le_one
      _ = (1 / 2 : ℝ) ^ r := one_mul _
  set v : ℝ := (1 / 2 : ℝ) ^ r
  have hv0 : 0 ≤ v := by positivity
  have hv4 : v ≤ 1 / 4 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr).trans (by norm_num)
  have h1 : 1 - v ≤ Real.exp (-x) * truncExpReal r x := by linarith only [(abs_le.mp herr).2]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
  rw [mul_assoc, mul_comm (truncExpReal r x) (Real.exp x), ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul] at h2
  have hsq : (1 - v) ^ 2 * Real.exp (2 * x) ≤ (truncExpReal r x) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by linarith only [hv4]) (Real.exp_nonneg x)) h2 2
    rwa [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * x = 2 * x by norm_num] at h
  have hpoly : 1 ≤ (1 - v) ^ 2 * (1 + 4 * v) := by
    nlinarith only [hv0, hv4, sq_nonneg v,
      show (1 - v) ^ 2 * (1 + 4 * v) - 1 = v * (2 - 7 * v + 4 * v ^ 2) by ring]
  calc Real.exp (2 * x) ≤ ((1 - v) ^ 2 * (1 + 4 * v)) * Real.exp (2 * x) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) hpoly
    _ = (1 + 4 * v) * ((1 - v) ^ 2 * Real.exp (2 * x)) := by ring
    _ ≤ (1 + 4 * v) * (truncExpReal r x) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Lower bound `5 ^ (kirilaJ M T - l) ≤ blockDeg k l T` for `1 ≤ l ≤ kirilaJ M T`. -/
theorem deg_ge_five_pow {M l : ℕ} {k T : ℝ} (hk : 0 < k)
    (hM : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hl1 : 1 ≤ l) (hlJ : l ≤ kirilaJ M T) :
    (5 : ℝ) ^ (kirilaJ M T - l) ≤ (blockDeg k l T : ℝ) := by
  set J := kirilaJ M T
  have h2e : (1 : ℝ) < Real.exp 1 := by
    linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hT_e : Real.exp 1 < T :=
    (Real.exp_lt_exp.mpr (h2e.trans_le
      (Real.exp_le_exp.mpr (Real.one_le_rpow (by norm_num) (by positivity))))).trans_le hT
  have hJ_pos := kirilaAlpha_pos (by omega : 1 ≤ J) hT_e
  have ha_eq : kirilaAlpha l T = kirilaAlpha J T * (1 / 20 : ℝ) ^ (J - l) := by
    rw [kirilaAlpha_of_pos hl1 T, kirilaAlpha_of_pos (by omega : 1 ≤ J) T,
      show (20 : ℝ) ^ (J - 1) = (20 : ℝ) ^ (l - 1) * (20 : ℝ) ^ (J - l) by
        rw [← pow_add]; congr 1; omega, one_div, inv_pow]
    field_simp [(by positivity : (20 : ℝ) ^ (J - l) ≠ 0)]
  have h20_inv :
      ((1 / 20 : ℝ) ^ (J - l)) ^ (-(3 / 4 : ℝ)) = ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (J - l) := by
    rw [one_div, inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast (20 : ℝ) (J - l), ← Real.rpow_mul (by norm_num),
      mul_comm ((J - l : ℕ) : ℝ) _, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have h20_gt : (5 : ℝ) ≤ (20 : ℝ) ^ (3 / 4 : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      (by rw [← Real.rpow_natCast ((20 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num)
  have hJ_ge : 1 ≤ Real.exp 2 * k * kirilaAlpha J T ^ (-(3 / 4 : ℝ)) := hM.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hJ_pos
      (kirilaAlpha_le_twenty_mul hT le_rfl) (by norm_num)) (by positivity))
  have ha_rpow : Real.exp 2 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)) =
      (Real.exp 2 * k * kirilaAlpha J T ^ (-(3 / 4 : ℝ))) * ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (J - l) := by
    rw [ha_eq, Real.mul_rpow hJ_pos.le (by positivity), h20_inv]; ring
  rw [blockDeg_def]
  calc (5 : ℝ) ^ (J - l) = 1 * (5 : ℝ) ^ (J - l) := (one_mul _).symm
    _ ≤ (Real.exp 2 * k * kirilaAlpha J T ^ (-(3 / 4 : ℝ))) * ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (J - l) :=
        mul_le_mul hJ_ge (pow_le_pow_left₀ (by norm_num) h20_gt _) (by positivity) (by positivity)
    _ = Real.exp 2 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)) := ha_rpow.symm
    _ ≤ (⌈Real.exp 2 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))⌉₊ : ℝ) := Nat.le_ceil _

/-- Lower bound `5 ^ (kirilaJ M U - l) ≤ randBlockDegG l U` for `1 ≤ M` and
`1 ≤ l ≤ kirilaJ M U`. -/
theorem randBlockDegG_ge_five_pow {M l : ℕ} {U : ℝ} (hM : 1 ≤ M)
    (hU : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U) (hl1 : 1 ≤ l) (hlJ : l ≤ kirilaJ M U) :
    (5 : ℝ) ^ (kirilaJ M U - l) ≤ (randBlockDegG l U : ℝ) := by
  have hM1 : 1 ≤ Real.exp 2 * (1 : ℝ) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by
    have h20 : 20 * (10 : ℝ) ^ (-(M : ℤ)) ≤ 2 := by
      have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 10 := by
        rw [zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
      linarith only [h10]
    have h2_le : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, one_div,
        inv_le_inv₀ two_pos (Real.rpow_pos_of_pos zero_lt_two _)]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one 2)
    have hpow := h2_le.trans (Real.rpow_le_rpow_of_nonpos (by positivity) h20 (by norm_num))
    have he2 : 2 ≤ Real.exp 2 := by
      linarith only [Real.add_one_le_exp (2 : ℝ)]
    nlinarith only [he2, hpow]
  have h5 := deg_ge_five_pow one_pos hM1 hU hl1 hlJ
  rw [blockDeg_def, mul_one] at h5
  refine h5.trans (Nat.cast_le.mpr ?_)
  rw [randBlockDegG_def]
  exact le_max_right _ _

/-! ## Section 2: Prime-Reciprocal Weights and Region Sum Bounds -/

/-- Bound `∑_{p ≤ U^{α_j(U)}} (1 - w_U(p)) / p ≤ 4`. -/
theorem sum_prime_one_sub_kirilaWeight_div_le {U Y : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hU25 : Real.exp (Real.exp 25) ≤ U) :
    ∑ p ∈ (Finset.Iic ⌊U ^ kirilaAlpha j U⌋₊).filter Nat.Prime,
        (1 - kirilaWeight Y j U p) / (p : ℝ) ≤ 4 := by
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  set x : ℝ := U ^ kirilaAlpha j U
  have hlogU_lt : Real.log U < U ^ kirilaAlpha 1 U := log_lt_rpow_kirilaAlpha_one hU25
  have hx_gt : Real.log U < x :=
    hlogU_lt.trans_le (Real.rpow_le_rpow_of_exponent_le hU1.le (kirilaAlpha_mono hj U))
  have hexp25_le_logU : Real.exp 25 ≤ Real.log U := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hU25
  have h25_lt_x : (25 : ℝ) < x :=
    (by linarith only [hexp25_le_logU, Real.add_one_le_exp (25 : ℝ)] :
      (25 : ℝ) ≤ Real.log U).trans_lt hx_gt
  have hx2 : 2 ≤ x := by linarith only [h25_lt_x]
  have hx0 : 0 < x := by linarith only [hx2]
  have hlogx_ge : 25 ≤ Real.log x := by
    simpa [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos 25) (hexp25_le_logU.trans_lt hx_gt)).le
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge]
  have hlogx_eq : Real.log (U ^ kirilaAlpha j U) = kirilaAlpha j U * Real.log U :=
    Real.log_rpow (by linarith only [hU1] : (0 : ℝ) < U) (kirilaAlpha j U)
  have hpt : ∀ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
      (1 - kirilaWeight Y j U p) / (p : ℝ) ≤ (2 / Real.log x) * (Real.log p / (p : ℝ)) := by
    intro p hp
    obtain ⟨hp_le, hpp⟩ := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have hp_le_x : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp hp_le)).trans (Nat.floor_le hx0.le)
    have hlogp_pos : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hpp.one_lt)
    set r : ℝ := Real.log p / Real.log x
    have hr_nn : 0 ≤ r := div_nonneg hlogp_pos.le hlogx_pos.le
    have hr_le1 : r ≤ 1 := (div_le_one hlogx_pos).mpr (Real.log_le_log hp_pos hp_le_x)
    have hp_rpow : ((p : ℝ) ^ (1 / Real.log (U ^ kirilaAlpha j U)))⁻¹ = Real.exp (-r) := by
      rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_neg]; congr 1; dsimp only [r, x]; ring
    have hlog_div : Real.log (U ^ kirilaAlpha j U / p) / Real.log (U ^ kirilaAlpha j U) =
        1 - r := by
      rw [Real.log_div hx0.ne' hp_pos.ne']
      dsimp only [r, x]
      have hne : Real.log (U ^ kirilaAlpha j U) ≠ 0 := hlogx_pos.ne'
      field_simp [hne]
    have hw_eq : kirilaWeight Y j U p = Real.exp (-r) * (1 - r) := by
      rw [kirilaWeight_def, kirilaLambda_prime hpp, ← hlogx_eq, ← hp_rpow, ← hlog_div]
      field_simp [hlogp_pos.ne']
    have hw_ge : 1 - 2 * r ≤ kirilaWeight Y j U p := by
      rw [hw_eq]
      have hexp : 1 - r ≤ Real.exp (-r) := by linarith only [Real.add_one_le_exp (-r)]
      nlinarith only [hexp, hr_nn, hr_le1, sq_nonneg r]
    calc (1 - kirilaWeight Y j U p) / (p : ℝ)
        ≤ (2 * r) / (p : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hw_ge] : 1 - kirilaWeight Y j U p ≤ 2 * r)
            hp_pos.le
      _ = (2 / Real.log x) * (Real.log p / (p : ℝ)) := by dsimp only [r]; ring
  have hIic_eq : (Finset.Iic ⌊x⌋₊).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_primesLE, and_comm]
  have hmert1 := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx2)).2
  calc ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 - kirilaWeight Y j U p) / (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (2 / Real.log x) * (Real.log p / (p : ℝ)) := by
        rw [← hIic_eq]; exact Finset.sum_le_sum hpt
    _ = (2 / Real.log x) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 / Real.log x) * (Real.log x + 7) :=
        mul_le_mul_of_nonneg_left (by linarith only [hmert1]) (by positivity)
    _ = 2 + 14 / Real.log x := by field_simp [hlogx_pos.ne']; ring
    _ ≤ 4 := by
        have h14 : 14 / Real.log x ≤ 2 := by
          rw [div_le_iff₀ hlogx_pos]; linarith only [hlogx_ge]
        linarith only [h14]

/-- Mertens bound for primes up to `T ^ kirilaAlpha (kirilaJ M T) T`. -/
theorem sum_primesLE_one_div_le_log_log_add {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T)
    {M : ℕ} (hM : 2 ≤ M) (hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    ∑ p ∈ (Finset.Iic ⌊T ^ kirilaAlpha (kirilaJ M T) T⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (Real.log T) + (|EulerProduct.meisselMertensConstant| + 16) := by
  obtain ⟨_, hT1, _, _⟩ := T_bounds_25 hT
  have hT2 : 2 ≤ T :=
    (by linarith only [Real.add_one_le_exp (Real.exp 25), Real.add_one_le_exp (25 : ℝ)] :
      (2 : ℝ) ≤ Real.exp (Real.exp 25)).trans hT
  have hlogT : Real.exp 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT1 : 1 ≤ Real.log T := by linarith only [Real.add_one_le_exp (25 : ℝ), hlogT]
  have halpha_le : kirilaAlpha (kirilaJ M T) T ≤ 1 := by
    have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 100 := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
    linarith only [kirilaAlpha_le_twenty_mul hTM (le_refl (kirilaJ M T)), h10]
  have hsub : (Finset.Iic ⌊T ^ kirilaAlpha (kirilaJ M T) T⌋₊).filter Nat.Prime ⊆
      Nat.primesLE ⌊T⌋₊ := fun p hp ↦ by
    obtain ⟨hp_le, hpp⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Iic.mp hp_le).trans
      (Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le hT1.le halpha_le).trans_eq
        (Real.rpow_one T))), hpp⟩
  have hmert := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hT2)).2
  rw [EulerProduct.mertensSecondSum_eq] at hmert
  calc ∑ p ∈ (Finset.Iic ⌊T ^ kirilaAlpha (kirilaJ M T) T⌋₊).filter Nat.Prime, (1 / (p : ℝ))
      ≤ ∑ p ∈ Nat.primesLE ⌊T⌋₊, (1 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ Real.log (Real.log T) + EulerProduct.meisselMertensConstant + 15 / Real.log T := by
        linarith only [hmert]
    _ ≤ Real.log (Real.log T) + (|EulerProduct.meisselMertensConstant| + 16) := by
        have h15 : 15 / Real.log T ≤ 16 := div_le_self (by norm_num) hlogT1 |>.trans (by norm_num)
        linarith only [le_abs_self EulerProduct.meisselMertensConstant, h15]

/-- Exponential prime-reciprocal sum bound in Region 2 (`U^{α_j(U)} < p ≤ T^{α_{J_T}(T)}`). -/
theorem sum_region2_one_div_le {M j : ℕ} {T U : ℝ} (hM : 2 ≤ M)
    (hU25 : Real.exp (Real.exp 25) ≤ U) (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U)
    (hTU : T ^ (3 / 4 : ℝ) ≤ U) (hUT : U ≤ T) (hj1 : 1 ≤ j) (hjJ : j ≤ kirilaJ M U) :
    Real.exp (∑ p ∈ (Finset.Ioc ⌊U ^ kirilaAlpha j U⌋₊
        ⌊T ^ kirilaAlpha (kirilaJ M T) T⌋₊).filter Nat.Prime, (1 / (p : ℝ))) ≤
      if j = kirilaJ M U then Real.exp 2 * (80 / 3)
      else Real.exp 2 * (16 / 3) * (1 / kirilaAlpha (j + 1) U) := by
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  have hT25 : Real.exp (Real.exp 25) ≤ T := hU25.trans hUT
  have hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := hUM.trans hUT
  obtain ⟨_, hT1, _, _⟩ := T_bounds_25 hT25
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hlogU_pos : 0 < Real.log U := Real.log_pos hU1
  have hlogT_le : Real.log T ≤ (4 / 3 : ℝ) * Real.log U := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hT1) _) hTU
    rw [Real.log_rpow (zero_lt_one.trans hT1)] at h; linarith only [h]
  set y : ℝ := U ^ kirilaAlpha j U; set z : ℝ := T ^ kirilaAlpha (kirilaJ M T) T
  rcases lt_or_ge z y with hzy | hyz
  · have hEmpty : (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp ↦ by
        have := (Finset.mem_Ioc.mp hp).1; have := (Finset.mem_Ioc.mp hp).2
        have := Nat.floor_mono hzy.le; omega
    rw [hEmpty, Finset.sum_empty, Real.exp_zero]
    split_ifs with heq
    · linarith only [he2]
    · have ha_le : kirilaAlpha (j + 1) U ≤ 2 := by
        have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 100 := by
          rw [zpow_neg, zpow_natCast, one_div]
          exact inv_anti₀ (by norm_num)
            (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
        have hlt : j + 1 ≤ kirilaJ M U := by omega
        linarith only [kirilaAlpha_le_twenty_mul hUM hlt, h10]
      have h1div : (1 / 2 : ℝ) ≤ 1 / kirilaAlpha (j + 1) U :=
        one_div_le_one_div_of_le (kirilaAlpha_pos (by omega) hUe) ha_le
      nlinarith only [he2, h1div]
  · have hy_gt_logU : Real.log U < y := (log_lt_rpow_kirilaAlpha_one hU25).trans_le
      (Real.rpow_le_rpow_of_exponent_le hU1.le (kirilaAlpha_mono hj1 U))
    have hexp25_le_logU : Real.exp 25 ≤ Real.log U := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hU25
    have h25_le_logy : 25 ≤ Real.log y := by
      simpa [Real.log_exp] using
        (Real.log_lt_log (Real.exp_pos 25) (hexp25_le_logU.trans_lt hy_gt_logU)).le
    have hy2 : 2 ≤ y := by
      linarith only [Real.add_one_le_exp (25 : ℝ), hexp25_le_logU, hy_gt_logU]
    have hlog_y_eq : Real.log y = kirilaAlpha j U * Real.log U :=
      Real.log_rpow (by linarith only [hU1] : (0 : ℝ) < U) (kirilaAlpha j U)
    have hlog_z_eq : Real.log z = kirilaAlpha (kirilaJ M T) T * Real.log T :=
      Real.log_rpow (by linarith only [hT1] : (0 : ℝ) < T) (kirilaAlpha (kirilaJ M T) T)
    have hmert := (abs_le.mp (abs_sum_Ioc_prime_one_div_sub_log_div_le hy2 hyz)).2
    have h30 : 30 / Real.log y ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [h25_le_logy])]; linarith only [h25_le_logy]
    have hexp_sum : Real.exp (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ))) ≤
        Real.exp 2 * (Real.log z / Real.log y) := by
      have hlog_pos : 0 < Real.log z / Real.log y :=
        div_pos (by linarith only [h25_le_logy, Real.log_le_log (by linarith) hyz])
          (by linarith only [h25_le_logy])
      calc Real.exp (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ)))
          ≤ Real.exp (Real.log (Real.log z / Real.log y) + 2) :=
            Real.exp_le_exp.mpr (by linarith only [hmert, h30])
        _ = Real.exp 2 * (Real.log z / Real.log y) := by
            rw [Real.exp_add, Real.exp_log hlog_pos]; ring
    refine hexp_sum.trans ?_
    have hlogy_pos : 0 < Real.log y := by linarith only [h25_le_logy]
    rw [hlog_z_eq, hlog_y_eq]
    split_ifs with heq
    · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      subst heq
      have haT := kirilaAlpha_le_twenty_mul hTM (le_refl (kirilaJ M T))
      have haU := lt_kirilaAlpha_kirilaJ hUM
      have hnum : kirilaAlpha (kirilaJ M T) T * Real.log T ≤
          (20 * (10 : ℝ) ^ (-(M : ℤ))) * ((4 / 3 : ℝ) * Real.log U) :=
        mul_le_mul haT hlogT_le (Real.log_pos hT1).le (by positivity)
      have hden : (10 : ℝ) ^ (-(M : ℤ)) * Real.log U ≤
          kirilaAlpha (kirilaJ M U) U * Real.log U :=
        mul_le_mul_of_nonneg_right haU.le hlogU_pos.le
      rw [div_le_iff₀ (hlog_y_eq ▸ hlogy_pos)]
      calc kirilaAlpha (kirilaJ M T) T * Real.log T
          ≤ (80 / 3 : ℝ) * ((10 : ℝ) ^ (-(M : ℤ)) * Real.log U) := by linarith only [hnum]
        _ ≤ (80 / 3 : ℝ) * (kirilaAlpha (kirilaJ M U) U * Real.log U) :=
            mul_le_mul_of_nonneg_left hden (by norm_num)
    · rw [mul_assoc (Real.exp 2) (16 / 3)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 100 := by
        rw [zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
      have haT : kirilaAlpha (kirilaJ M T) T ≤ 1 / 5 := by
        linarith only [kirilaAlpha_le_twenty_mul hTM (le_refl (kirilaJ M T)), h10]
      have ha_succ : kirilaAlpha (j + 1) U = 20 * kirilaAlpha j U := kirilaAlpha_succ hj1 U
      have hnum : kirilaAlpha (kirilaJ M T) T * Real.log T ≤
          (1 / 5 : ℝ) * ((4 / 3 : ℝ) * Real.log U) :=
        mul_le_mul haT hlogT_le (Real.log_pos hT1).le (by norm_num)
      have haj_pos : 0 < kirilaAlpha j U := kirilaAlpha_pos hj1 hUe
      calc kirilaAlpha (kirilaJ M T) T * Real.log T / (kirilaAlpha j U * Real.log U)
          ≤ ((4 / 15 : ℝ) * Real.log U) / (kirilaAlpha j U * Real.log U) :=
            div_le_div_of_nonneg_right (by linarith only [hnum]) (by positivity)
        _ = (16 / 3 : ℝ) * (1 / kirilaAlpha (j + 1) U) := by
            rw [ha_succ]; field_simp [hlogU_pos.ne', haj_pos.ne']; ring

/-- Constant bound for Region 3 primes (`T^{α_{J_T}(T)} < p ≤ U^{α_j(U)}`). -/
theorem sum_region3_one_div_le_ten {M j : ℕ} {T U : ℝ}
    (hU25 : Real.exp (Real.exp 25) ≤ U) (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U)
    (hUT : U ≤ T) (hjJ : j ≤ kirilaJ M U) :
    ∑ p ∈ (Finset.Ioc ⌊T ^ kirilaAlpha (kirilaJ M T) T⌋₊
        ⌊U ^ kirilaAlpha j U⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤ 10 := by
  have hT25 : Real.exp (Real.exp 25) ≤ T := hU25.trans hUT
  have hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := hUM.trans hUT
  obtain ⟨_, hT1, _, _⟩ := T_bounds_25 hT25
  obtain ⟨_, hU1, _, _⟩ := T_bounds_25 hU25
  set y : ℝ := T ^ kirilaAlpha (kirilaJ M T) T; set z : ℝ := U ^ kirilaAlpha j U
  rcases lt_or_ge z y with hzy | hyz
  · rw [Finset.filter_eq_empty_iff.mpr fun p hp ↦ by
      have := (Finset.mem_Ioc.mp hp).1; have := (Finset.mem_Ioc.mp hp).2
      have := Nat.floor_mono hzy.le; omega, Finset.sum_empty]; norm_num
  · have hy2 : 2 ≤ y := by
      have h2_logT : 2 ≤ Real.log T := by
        have : Real.exp 25 ≤ Real.log T := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT25
        linarith only [this, Real.add_one_le_exp (25 : ℝ)]
      have hJ1 : 1 ≤ kirilaJ M T := (two_le_kirilaJ hTM).trans' (by decide)
      exact h2_logT.trans (log_lt_rpow_kirilaAlpha_one hT25).le |>.trans
        (Real.rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hJ1 T))
    have hlog_le : Real.log z ≤ 20 * Real.log y := by
      rw [Real.log_rpow (by linarith only [hU1]), Real.log_rpow (by linarith only [hT1])]
      have haU := kirilaAlpha_le_twenty_mul hUM hjJ
      have haT := lt_kirilaAlpha_kirilaJ hTM
      have hlogUT : Real.log U ≤ Real.log T := Real.log_le_log (by linarith) hUT
      have h1 : kirilaAlpha j U * Real.log U ≤ (20 * (10 : ℝ) ^ (-(M : ℤ))) * Real.log T :=
        mul_le_mul haU hlogUT (Real.log_pos hU1).le (by positivity)
      have h2 : 20 * ((10 : ℝ) ^ (-(M : ℤ)) * Real.log T) ≤
          20 * (kirilaAlpha (kirilaJ M T) T * Real.log T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haT.le (Real.log_pos hT1).le)
          (by norm_num)
      linarith only [h1, h2]
    exact sum_Ioc_prime_one_div_le_ten hy2 hyz hlog_le

/-! ## Section 3: Cross-Product Prime-Factorization Helpers -/

/-- Sum of `1 / p ^ 2` over any finite set `S` of integers `≥ 2` is at most `1`. -/
theorem sum_inv_sq_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 := by
  set N := S.sup id
  have htel (m : ℕ) : ∑ n ∈ Finset.Icc 2 (m + 2), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
      1 - 1 / ((m + 2 : ℕ) : ℝ) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 3), ih]; push_cast; ring
  refine ((Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_Icc.mpr ⟨hS p hp,
    (Finset.le_sup (f := id) hp).trans (Nat.le_add_right _ 2)⟩)
    fun _ _ _ ↦ by positivity).trans (Finset.sum_le_sum fun n hn ↦ ?_)).trans
    (by rw [htel N]; exact sub_le_self _ (by positivity))
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
  rw [div_sub_div _ _ (by linarith) (by linarith), one_mul, mul_one,
    div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith

/-- Membership of a prime in `⋃_{l=1}^j primeBlock l U` iff `p ≤ U ^ kirilaAlpha j U`. -/
theorem mem_biUnion_primeBlock_le_iff {j : ℕ} {U : ℝ} (hU : 1 < U) {p : ℕ}
    (hp : p.Prime) :
    p ∈ (Finset.Icc 1 j).biUnion (primeBlock · U) ↔ (p : ℝ) ≤ U ^ kirilaAlpha j U := by
  rw [biUnion_primeBlock_eq j hU, Finset.mem_filter, Finset.mem_Iic,
    Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans hU.le) _)]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp⟩⟩

/-- For any prime `p ∈ ⋃_{l=1}^j primeBlock l U`, `kirilaWeight Y j U p ∈ [0, 1]`. -/
theorem kirilaWeight_mem_Icc_of_mem_biUnion {j : ℕ} (hj : 1 ≤ j) {U Y : ℝ}
    (hU25 : Real.exp (Real.exp 25) ≤ U) {p : ℕ}
    (hp : p ∈ (Finset.Icc 1 j).biUnion (primeBlock · U)) :
    kirilaWeight Y j U p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  obtain ⟨_, _, hpl⟩ := Finset.mem_biUnion.mp hp
  have hpp := prime_of_mem_primeBlock hpl
  exact ⟨kirilaWeight_nonneg hU1 ((mem_biUnion_primeBlock_le_iff hU1 hpp).mp hp),
    kirilaWeight_prime_le_one hj hUe hpp⟩

/-- Joint `(U, T)` cross-product exponential factor over primes in `D_S`. -/
noncomputable def crossProdExpr (k : ℝ) (M j : ℕ) (T U Y : ℝ)
    (S_U S_T D_S : Finset ℕ) (x : ℕ → Circle) : ℝ :=
  (∏ l ∈ Finset.Icc 1 j \ S_U,
    ∏ p ∈ primeBlock l U ∩ D_S,
      Real.exp ((2 * kirilaWeight Y j U p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
        (if l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
         then (2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
         else 0))) *
  (∏ l' ∈ Finset.Icc 1 (kirilaJ M T) \ S_T,
    ∏ p ∈ primeBlock l' T ∩ D_S,
      Real.exp ((2 * (k - 1) / Real.sqrt p) * (steinhausChar p x : ℂ).re))

/-- Definitional unfolding of `crossProdExpr`. -/
theorem crossProdExpr_def (k : ℝ) (M j : ℕ) (T U Y : ℝ)
    (S_U S_T D_S : Finset ℕ) (x : ℕ → Circle) :
    crossProdExpr k M j T U Y S_U S_T D_S x =
      (∏ l ∈ Finset.Icc 1 j \ S_U,
        ∏ p ∈ primeBlock l U ∩ D_S,
          Real.exp ((2 * kirilaWeight Y j U p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
            (if l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
             then (2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
             else 0))) *
      (∏ l' ∈ Finset.Icc 1 (kirilaJ M T) \ S_T,
        ∏ p ∈ primeBlock l' T ∩ D_S,
          Real.exp ((2 * (k - 1) / Real.sqrt p) * (steinhausChar p x : ℂ).re)) := by rfl

/-- Continuity of `crossProdExpr k M j T U Y S_U S_T D_S` on `ℕ → Circle`. -/
theorem continuous_crossProdExpr (k : ℝ) (M j : ℕ) (T U Y : ℝ)
    (S_U S_T D_S : Finset ℕ) :
    Continuous (crossProdExpr k M j T U Y S_U S_T D_S) := by
  have hcU : Continuous (fun x : ℕ → Circle ↦ ∏ l ∈ Finset.Icc 1 j \ S_U,
      ∏ p ∈ primeBlock l U ∩ D_S,
        Real.exp ((2 * kirilaWeight Y j U p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
          (if l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
           then (2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
           else 0))) :=
    continuous_finsetProd (Finset.Icc 1 j \ S_U) fun l _ ↦
      continuous_finsetProd (primeBlock l U ∩ D_S) fun p _ ↦ by
        by_cases hcond : l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
        · simp only [hcond, and_self, ↓reduceIte]
          exact Real.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_re.comp (cont_steinhaus p))).add
              (continuous_const.mul (Complex.continuous_re.comp ((cont_steinhaus p).pow 2))))
        · simp only [hcond, ↓reduceIte, add_zero]
          exact Real.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_re.comp (cont_steinhaus p)))
  have hcT : Continuous (fun x : ℕ → Circle ↦ ∏ l' ∈ Finset.Icc 1 (kirilaJ M T) \ S_T,
      ∏ p ∈ primeBlock l' T ∩ D_S,
        Real.exp ((2 * (k - 1) / Real.sqrt p) * (steinhausChar p x : ℂ).re)) :=
    continuous_finsetProd (Finset.Icc 1 (kirilaJ M T) \ S_T) fun l' _ ↦
      continuous_finsetProd (primeBlock l' T ∩ D_S) fun p _ ↦
        Real.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_re.comp (cont_steinhaus p)))
  exact (hcU.mul hcT).congr fun x ↦ (crossProdExpr_def k M j T U Y S_U S_T D_S x).symm

/-- Linear Steinhaus-cosine coefficient in `crossProdExpr`. -/
noncomputable def crossProdLinCoeff (k : ℝ) (M j : ℕ) (T U Y : ℝ)
    (S_U S_T : Finset ℕ) (p : ℕ) : ℝ :=
  (if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
    2 * kirilaWeight Y j U p / Real.sqrt p else 0) +
  (if p ∈ (Finset.Icc 1 (kirilaJ M T) \ S_T).biUnion (primeBlock · T) then
    2 * (k - 1) / Real.sqrt p else 0)

/-- Definitional unfolding of `crossProdLinCoeff`. -/
theorem crossProdLinCoeff_def (k : ℝ) (M j : ℕ) (T U Y : ℝ)
    (S_U S_T : Finset ℕ) (p : ℕ) :
    crossProdLinCoeff k M j T U Y S_U S_T p =
      (if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
        2 * kirilaWeight Y j U p / Real.sqrt p else 0) +
      (if p ∈ (Finset.Icc 1 (kirilaJ M T) \ S_T).biUnion (primeBlock · T) then
        2 * (k - 1) / Real.sqrt p else 0) := by rfl

/-- Quadratic Steinhaus-cosine coefficient in `crossProdExpr`. -/
noncomputable def crossProdQuadCoeff (j : ℕ) (U Y : ℝ) (S_U : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) ∧ p ∈ primeBlock 1 U ∧
      ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U then
    2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)
  else 0

/-- Definitional unfolding of `crossProdQuadCoeff`. -/
theorem crossProdQuadCoeff_def (j : ℕ) (U Y : ℝ) (S_U : Finset ℕ) (p : ℕ) :
    crossProdQuadCoeff j U Y S_U p =
      if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) ∧ p ∈ primeBlock 1 U ∧
          ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U then
        2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)
      else 0 := by rfl

/-- Prime-by-prime factorization of `crossProdExpr` over `D_S` for any set of primes `D_S`. -/
theorem crossProdExpr_eq_prod (k : ℝ) (M j : ℕ) {T U : ℝ} (hU1 : 1 < U) (hT1 : 1 < T)
    (Y : ℝ) (S_U S_T D_S : Finset ℕ) (hD_prime : ∀ p ∈ D_S, p.Prime) (x : ℕ → Circle) :
    crossProdExpr k M j T U Y S_U S_T D_S x =
      ∏ p ∈ D_S, Real.exp
        (crossProdLinCoeff k M j T U Y S_U S_T p * (x (Nat.primeCounting p - 1) : ℂ).re +
          crossProdQuadCoeff j U Y S_U p * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re) := by
  let J_T := kirilaJ M T
  let a_pt := crossProdLinCoeff k M j T U Y S_U S_T
  let b_pt := crossProdQuadCoeff j U Y S_U
  have hdisjU :
      ((Finset.Icc 1 j \ S_U : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun l ↦ primeBlock l U ∩ D_S) := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    have h1 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hl₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hl₂).1).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Finset.disjoint_left.mp (primeBlock_disjoint h1 hlt hU1)
        (Finset.mem_inter.mp hp₁).1 (Finset.mem_inter.mp hp₂).1
    · exact Finset.disjoint_left.mp (primeBlock_disjoint h2 hlt hU1)
        (Finset.mem_inter.mp hp₂).1 (Finset.mem_inter.mp hp₁).1
  have hdisjT :
      ((Finset.Icc 1 J_T \ S_T : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun l' ↦ primeBlock l' T ∩ D_S) := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    have h1 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hl₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hl₂).1).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Finset.disjoint_left.mp (primeBlock_disjoint h1 hlt hT1)
        (Finset.mem_inter.mp hp₁).1 (Finset.mem_inter.mp hp₂).1
    · exact Finset.disjoint_left.mp (primeBlock_disjoint h2 hlt hT1)
        (Finset.mem_inter.mp hp₂).1 (Finset.mem_inter.mp hp₁).1
  have hsplit : (∏ p ∈ D_S, Real.exp (a_pt p * (x (Nat.primeCounting p - 1) : ℂ).re +
        b_pt p * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re)) =
      (∏ p ∈ D_S, Real.exp ((if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
          2 * kirilaWeight Y j U p / Real.sqrt p else 0) * (x (Nat.primeCounting p - 1) : ℂ).re +
          b_pt p * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re)) *
        (∏ p ∈ D_S, Real.exp ((if p ∈ (Finset.Icc 1 J_T \ S_T).biUnion (primeBlock · T) then
          2 * (k - 1) / Real.sqrt p else 0) * (x (Nat.primeCounting p - 1) : ℂ).re)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Real.exp_add]; congr 1; dsimp only [a_pt, crossProdLinCoeff]; ring
  have hU_sub : (Finset.Icc 1 j \ S_U).biUnion (fun l ↦ primeBlock l U ∩ D_S) ⊆ D_S :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
  have hT_sub : (Finset.Icc 1 J_T \ S_T).biUnion (fun l' ↦ primeBlock l' T ∩ D_S) ⊆ D_S :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
  have hU_eq : (∏ l ∈ Finset.Icc 1 j \ S_U, ∏ p ∈ primeBlock l U ∩ D_S,
      Real.exp ((2 * kirilaWeight Y j U p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
        (if l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
         then (2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
         else 0))) =
      ∏ p ∈ D_S, Real.exp ((if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
        2 * kirilaWeight Y j U p / Real.sqrt p else 0) * (x (Nat.primeCounting p - 1) : ℂ).re +
        b_pt p * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re) := by
    have hterm_U : ∀ l ∈ Finset.Icc 1 j \ S_U, ∀ p ∈ primeBlock l U ∩ D_S,
        Real.exp ((2 * kirilaWeight Y j U p / Real.sqrt p) * (steinhausChar p x : ℂ).re +
          (if l = 1 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y ∧ ((p ^ 2 : ℕ) : ℝ) ≤ U ^ kirilaAlpha 1 U
           then (2 * kirilaWeight Y j U (p ^ 2) / (p : ℝ)) * ((steinhausChar p x : ℂ) ^ 2).re
           else 0)) =
        Real.exp ((if p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) then
          2 * kirilaWeight Y j U p / Real.sqrt p else 0) * (x (Nat.primeCounting p - 1) : ℂ).re +
          b_pt p * ((x (Nat.primeCounting p - 1) : ℂ) ^ 2).re) := fun l hl p hp ↦ by
      obtain ⟨hpU, hpD⟩ := Finset.mem_inter.mp hp
      have hp_bi : p ∈ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) :=
        Finset.mem_biUnion.mpr ⟨l, hl, hpU⟩
      have hch := steinhausChar_prime_eq_apply (hD_prime p hpD) x
      dsimp only [b_pt, crossProdQuadCoeff]; rw [ite_eq_left hp_bi, hch]
      by_cases hl1 : l = 1
      · subst hl1; simp [hp_bi, hpU]
      · have hnp1 : p ∉ primeBlock 1 U := fun hp1 ↦
          Finset.disjoint_left.mp (primeBlock_disjoint le_rfl
            (Nat.lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hl).1).1 (Ne.symm hl1))
            hU1) hp1 hpU
        simp [hl1, hnp1]
    rw [Finset.prod_congr rfl fun l hl ↦ Finset.prod_congr rfl fun p hp ↦ hterm_U l hl p hp,
      ← Finset.prod_biUnion hdisjU]
    refine Finset.prod_subset hU_sub fun p hpD hp_not ↦ ?_
    have hp_not_bi : p ∉ (Finset.Icc 1 j \ S_U).biUnion (primeBlock · U) := fun h ↦ by
      obtain ⟨l, hl, hpl⟩ := Finset.mem_biUnion.mp h
      exact hp_not (Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_inter.mpr ⟨hpl, hpD⟩⟩)
    dsimp only [b_pt, crossProdQuadCoeff]; simp [hp_not_bi]
  have hT_eq : (∏ l' ∈ Finset.Icc 1 J_T \ S_T, ∏ p ∈ primeBlock l' T ∩ D_S,
      Real.exp ((2 * (k - 1) / Real.sqrt p) * (steinhausChar p x : ℂ).re)) =
      ∏ p ∈ D_S, Real.exp ((if p ∈ (Finset.Icc 1 J_T \ S_T).biUnion (primeBlock · T) then
        2 * (k - 1) / Real.sqrt p else 0) * (x (Nat.primeCounting p - 1) : ℂ).re) := by
    have hterm_T : ∀ l' ∈ Finset.Icc 1 J_T \ S_T, ∀ p ∈ primeBlock l' T ∩ D_S,
        Real.exp ((2 * (k - 1) / Real.sqrt p) * (steinhausChar p x : ℂ).re) =
        Real.exp ((if p ∈ (Finset.Icc 1 J_T \ S_T).biUnion (primeBlock · T) then
          2 * (k - 1) / Real.sqrt p else 0) * (x (Nat.primeCounting p - 1) : ℂ).re) :=
      fun l' hl' p hp ↦ by
        obtain ⟨hpT, hpD⟩ := Finset.mem_inter.mp hp
        rw [ite_eq_left (Finset.mem_biUnion.mpr ⟨l', hl', hpT⟩),
          steinhausChar_prime_eq_apply (hD_prime p hpD) x]
    rw [Finset.prod_congr rfl fun l' hl' ↦ Finset.prod_congr rfl fun p hp ↦ hterm_T l' hl' p hp,
      ← Finset.prod_biUnion hdisjT]
    refine Finset.prod_subset hT_sub fun p hpD hp_not ↦ ?_
    have hp_not_bi : p ∉ (Finset.Icc 1 J_T \ S_T).biUnion (primeBlock · T) := fun h ↦ by
      obtain ⟨l', hl', hpl'⟩ := Finset.mem_biUnion.mp h
      exact hp_not (Finset.mem_biUnion.mpr ⟨l', hl', Finset.mem_inter.mpr ⟨hpl', hpD⟩⟩)
    simp [hp_not_bi]
  rw [crossProdExpr_def, hU_eq, hT_eq, ← hsplit]

end Papers.arxiv_2106_03057
