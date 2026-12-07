module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, "Lower bounds for corner-free
   sets", arXiv:2102.11702, https://arxiv.org/abs/2102.11702. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_11702.CornerFree
public import Papers.arxiv_2102_11702.Counting
public import Papers.arxiv_2102_11702.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Lower Bound for Corner-Free Sets

This module completes the formalization of Ben Green's lower bound for corner-free subsets of
`[N]^2` (`arXiv:2102.11702v2`):

- **Optimal parameters and constant**: `paramQ d = ⌊(2 / √3)^d⌋₊`, `paramN d = (paramQ d)^d`,
  `greenConst = 2 * √(2 * log_2 (4 / 3))`, and `greenError d`, with `_def` unfolding theorems,
  growth estimates (`eight_le_paramQ`, `paramN_ge_two_pow`, `tendsto_paramN_atTop`), the
  parameter asymptotics `paramQ_asymptotic` (`q = (2 / √3 + o(1))^d`) and `dim_asymptotic`
  (`d = (1 + o(1)) * √(log_2 N / log_2 (2 / √3))`), and numerical comparisons
  (`greenConst_approx`, `greenConst_lt_linialShraibman_lt_behrend`).
- **Intermediate and explicit logarithmic bounds**: `exists_cornerFreeSet_paramN_bound` gives
  `#A_r ≥ N^2 * (d * q^2)⁻¹ * (3 / 4 - 5 / q)^d` for all `d ≥ 16`, and
  `exists_cornerFreeSet_explicit_log_bound` gives
  `#A ≥ N^2 * 2^(-(greenConst * √(log_2 N) + log_2 d + 5))` for all `d ≥ 48`.
- **Main asymptotic theorems**: `exists_cornerFree_seq_o_one` establishes the `o(1)` sequence
  form `#A_d ≥ N_d^2 * 2^(-(greenConst + o(d)) * √(log_2 N_d))` with `N_d → ∞` and `o(d) → 0`;
  `infinitely_many_cornerFree_sets`, `exists_ge_cornerFree_set`,
  `infinitely_many_cornerFree_sets_range`, and `infinitely_many_zCornerFree_sets` establish
  existence for infinitely many `N` across `[1, N]^2`, `[0, N)^2`, and `ℤ^2`.
- **Concrete non-degenerate witness**: `cornerFreeSet_witness_four_two_one` verifies at
  `(q, d, r) = (4, 2, 1)` (`N = 16`) that `cornerFreeSet 4 2 1 ⊆ [1, 16]^2` is corner-free and
  contains the non-collinear points `(5, 6)`, `(5, 9)`, and `(6, 10)`.

## Main declarations

* `Papers.arxiv_2102_11702.paramQ`, `Papers.arxiv_2102_11702.paramQ_def`,
  `Papers.arxiv_2102_11702.paramN`, `Papers.arxiv_2102_11702.paramN_def`,
  `Papers.arxiv_2102_11702.greenConst`, `Papers.arxiv_2102_11702.greenConst_def`,
  `Papers.arxiv_2102_11702.greenError`, `Papers.arxiv_2102_11702.greenError_def`,
  `Papers.arxiv_2102_11702.tendsto_greenError_atTop`
* `Papers.arxiv_2102_11702.eight_le_paramQ`, `Papers.arxiv_2102_11702.paramN_ge_two_pow`,
  `Papers.arxiv_2102_11702.tendsto_paramN_atTop`,
  `Papers.arxiv_2102_11702.paramQ_asymptotic`, `Papers.arxiv_2102_11702.dim_asymptotic`
* `Papers.arxiv_2102_11702.greenConst_pos`, `Papers.arxiv_2102_11702.greenConst_approx`,
  `Papers.arxiv_2102_11702.greenConst_lt_linialShraibman_lt_behrend`
* `Papers.arxiv_2102_11702.exists_cornerFreeSet_paramN_bound`,
  `Papers.arxiv_2102_11702.exists_cornerFreeSet_explicit_log_bound`
* `Papers.arxiv_2102_11702.exists_cornerFree_seq_o_one`,
  `Papers.arxiv_2102_11702.exists_ge_cornerFree_set`,
  `Papers.arxiv_2102_11702.infinitely_many_cornerFree_sets`,
  `Papers.arxiv_2102_11702.infinitely_many_cornerFree_sets_range`,
  `Papers.arxiv_2102_11702.infinitely_many_zCornerFree_sets`,
  `Papers.arxiv_2102_11702.cornerFreeSet_witness_four_two_one`

## Source correspondence

Corresponds to `main.tex`, Abstract, parameter choice
`q := ⌊(2/√3)^d⌋`, `N := q^d`, main asymptotic bound, and concluding Remark (`arXiv:2102.11702v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_11702

open Filter Finset Real
open scoped Topology

/-! ### 1. Parameter definitions `q(d)`, `N(d)`, and Green's constant `c` -/

/-- Base parameter `q(d) = ⌊(2 / √3)^d⌋₊` for dimension `d`. -/
noncomputable def paramQ (d : ℕ) : ℕ :=
  ⌊(2 / Real.sqrt 3) ^ d⌋₊

/-- Definitional unfolding of `paramQ`. -/
lemma paramQ_def (d : ℕ) : paramQ d = ⌊(2 / Real.sqrt 3) ^ d⌋₊ :=
  rfl

/-- Ambient grid side length `N(d) = q(d)^d`. -/
noncomputable def paramN (d : ℕ) : ℕ :=
  (paramQ d) ^ d

/-- Definitional unfolding of `paramN`. -/
lemma paramN_def (d : ℕ) : paramN d = (paramQ d) ^ d :=
  rfl

/-- Green's exponent constant `c = 2 * √(2 * log_2 (4 / 3)) ≈ 1.822...`. -/
noncomputable def greenConst : ℝ :=
  2 * Real.sqrt (2 * Real.logb 2 (4 / 3))

/-- Definitional unfolding of `greenConst`. -/
lemma greenConst_def : greenConst = 2 * Real.sqrt (2 * Real.logb 2 (4 / 3)) :=
  rfl

/-- Explicit `o(1)` error term `(log_2 d + 5) / √(log_2 (paramN d))` in the exponent. -/
noncomputable def greenError (d : ℕ) : ℝ :=
  (Real.logb 2 (d : ℝ) + 5) / Real.sqrt (Real.logb 2 (paramN d : ℝ))

/-- Definitional unfolding of `greenError`. -/
lemma greenError_def (d : ℕ) :
    greenError d = (Real.logb 2 (d : ℝ) + 5) / Real.sqrt (Real.logb 2 (paramN d : ℝ)) :=
  rfl

private lemma alpha_sq : (2 / Real.sqrt 3) ^ 2 = (4 / 3 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma one_lt_alpha : (1 : ℝ) < 2 / Real.sqrt 3 := by
  have hlt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact (one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr hlt

private lemma eight_sevenths_le_alpha : (8 / 7 : ℝ) ≤ 2 / Real.sqrt 3 := by
  have hle : Real.sqrt 3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
  linarith

private lemma alpha_pow_even (k : ℕ) : (2 / Real.sqrt 3) ^ (2 * k) = (4 / 3 : ℝ) ^ k := by
  rw [pow_mul, alpha_sq]

private lemma alpha_pow_ge_linear (k : ℕ) : 1 + (k : ℝ) / 7 ≤ (2 / Real.sqrt 3) ^ k := by
  have hbern : 1 + (k : ℝ) * (1 / 7 : ℝ) ≤ (1 + (1 / 7 : ℝ)) ^ k :=
    one_add_mul_le_pow (by norm_num) k
  have h17 : (1 + (1 / 7 : ℝ)) = 8 / 7 := by norm_num
  have hbase : (8 / 7 : ℝ) ^ k ≤ (2 / Real.sqrt 3) ^ k :=
    pow_le_pow_left₀ (by norm_num) eight_sevenths_le_alpha k
  rw [h17] at hbern
  linarith

private lemma alpha_pow_ge_twenty_mul {d : ℕ} (hd : 48 ≤ d) :
    20 * (d : ℝ) ≤ (2 / Real.sqrt 3) ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h48 : (996 : ℝ) ≤ (2 / Real.sqrt 3) ^ 48 := by
    rw [show (48 : ℕ) = 2 * 24 by norm_num, alpha_pow_even]
    norm_num
  have hk := alpha_pow_ge_linear k
  have h48_nonneg : (0 : ℝ) ≤ (2 / Real.sqrt 3) ^ 48 := by positivity
  have hk_nonneg : (0 : ℝ) ≤ 1 + (k : ℝ) / 7 := by positivity
  calc
    20 * ((k + 48 : ℕ) : ℝ) = 20 * (k : ℝ) + 960 := by push_cast; ring
    _ ≤ 996 * (1 + (k : ℝ) / 7) := by linarith
    _ ≤ (2 / Real.sqrt 3) ^ 48 * (2 / Real.sqrt 3) ^ k :=
      mul_le_mul h48 hk hk_nonneg h48_nonneg
    _ = (2 / Real.sqrt 3) ^ (k + 48) := by rw [← pow_add, add_comm]

/-- For `16 ≤ d`, the base parameter satisfies `8 ≤ paramQ d`. -/
theorem eight_le_paramQ {d : ℕ} (hd : 16 ≤ d) : 8 ≤ paramQ d := by
  rw [paramQ_def, Nat.le_floor_iff (by positivity)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h16 : (9 : ℝ) ≤ (2 / Real.sqrt 3) ^ 16 := by
    rw [show (16 : ℕ) = 2 * 8 by norm_num, alpha_pow_even]
    norm_num
  have hk : (1 : ℝ) ≤ (2 / Real.sqrt 3) ^ k := one_le_pow₀ one_lt_alpha.le
  calc
    (8 : ℝ) ≤ 9 * 1 := by norm_num
    _ ≤ (2 / Real.sqrt 3) ^ 16 * (2 / Real.sqrt 3) ^ k :=
      mul_le_mul h16 hk zero_le_one (by positivity)
    _ = (2 / Real.sqrt 3) ^ (k + 16) := by rw [← pow_add, add_comm]

/-- For `6 ≤ d`, `2 ^ d ≤ paramN d`. -/
theorem paramN_ge_two_pow {d : ℕ} (hd : 6 ≤ d) : 2 ^ d ≤ paramN d := by
  rw [paramN_def]
  refine Nat.pow_le_pow_left ?_ d
  rw [paramQ_def, Nat.le_floor_iff (by positivity)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h6 : (2 : ℝ) ≤ (2 / Real.sqrt 3) ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, alpha_pow_even]
    norm_num
  have hk : (1 : ℝ) ≤ (2 / Real.sqrt 3) ^ k := one_le_pow₀ one_lt_alpha.le
  calc
    (2 : ℝ) = 2 * 1 := by ring
    _ ≤ (2 / Real.sqrt 3) ^ 6 * (2 / Real.sqrt 3) ^ k :=
      mul_le_mul h6 hk zero_le_one (by positivity)
    _ = (2 / Real.sqrt 3) ^ (k + 6) := by rw [← pow_add, add_comm]

private lemma paramN_pos_real {d : ℕ} (hd : 6 ≤ d) : (0 : ℝ) < (paramN d : ℝ) := by
  have hN : 2 ^ d ≤ paramN d := paramN_ge_two_pow hd
  have hpos : 0 < paramN d := lt_of_lt_of_le (by positivity) hN
  exact_mod_cast hpos

/-- `paramN d` tends to `∞` as `d → ∞`. -/
theorem tendsto_paramN_atTop : Tendsto paramN atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 6 b, fun d hd ↦ ?_⟩
  have hd6 : 6 ≤ d := le_trans (le_max_left _ _) hd
  have hdb : b ≤ d := le_trans (le_max_right _ _) hd
  have hlt : d < 2 ^ d := Nat.lt_pow_self (by norm_num)
  exact hdb.trans (hlt.le.trans (paramN_ge_two_pow hd6))

/-- Asymptotic formula `q = (2 / √3 + o(1))^d`, i.e., `q(d)^(1/d) → 2 / √3` as `d → ∞`. -/
theorem paramQ_asymptotic :
    Tendsto (fun d : ℕ ↦ (paramQ d : ℝ) ^ (1 / (d : ℝ))) atTop (nhds (2 / Real.sqrt 3)) := by
  set α : ℝ := 2 / Real.sqrt 3
  have hα_pos : 0 < α := by positivity
  have hα_gt : 1 < α := one_lt_alpha
  have hinv_lt : 0 < α⁻¹ ∧ α⁻¹ < 1 := ⟨inv_pos.mpr hα_pos, inv_lt_one_of_one_lt₀ hα_gt⟩
  have h_inv_tendsto : Tendsto (fun d : ℕ ↦ α⁻¹ ^ d) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt.1.le hinv_lt.2
  have h_lower_tendsto : Tendsto (fun d : ℕ ↦ α * (1 - α⁻¹ ^ d)) atTop (nhds α) := by
    simpa only [mul_one, sub_zero] using
      (tendsto_const_nhds (x := α)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h_inv_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_tendsto tendsto_const_nhds ?_ ?_
  · rw [eventually_atTop]
    refine ⟨6, fun d hd ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h2q : 2 ≤ paramQ d := by
      have h6 : (2 : ℝ) ^ d ≤ (paramQ d : ℝ) ^ d := by
        simpa [paramN_def] using (by exact_mod_cast paramN_ge_two_pow hd : (2 ^ d : ℝ) ≤ paramN d)
      by_contra! hlt
      have hle1 : (paramQ d : ℝ) ≤ 1 := by exact_mod_cast (by omega : paramQ d ≤ 1)
      have hpow1 : (paramQ d : ℝ) ^ d ≤ (1 : ℝ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle1 d
      have h2pow : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ d := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hd
      linarith [show (1 : ℝ) ^ d = 1 by ring, show (2 : ℝ) ^ 6 = 64 by norm_num]
    have hq_pos : (0 : ℝ) < (paramQ d : ℝ) := by exact_mod_cast (by omega : 0 < paramQ d)
    have hsub_lt : α ^ d - 1 < (paramQ d : ℝ) := by
      rw [paramQ_def]
      exact Nat.sub_one_lt_floor _
    have hinv_le : α⁻¹ ^ d ≤ 1 := pow_le_one₀ hinv_lt.1.le hinv_lt.2.le
    have hone_sub_nonneg : 0 ≤ 1 - α⁻¹ ^ d := sub_nonneg.mpr hinv_le
    have hone_sub_le : 1 - α⁻¹ ^ d ≤ 1 := by linarith [pow_nonneg hinv_lt.1.le d]
    have hmul_eq : α ^ d * (1 - α⁻¹ ^ d) = α ^ d - 1 := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hα_pos.ne', one_pow]
    have hbase_le : (α * (1 - α⁻¹ ^ d)) ^ d ≤ (paramQ d : ℝ) := by
      have hpow_le : (1 - α⁻¹ ^ d) ^ d ≤ 1 - α⁻¹ ^ d := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_right
          (pow_le_one₀ hone_sub_nonneg hone_sub_le) hone_sub_nonneg
      calc
        (α * (1 - α⁻¹ ^ d)) ^ d = α ^ d * (1 - α⁻¹ ^ d) ^ d := mul_pow _ _ _
        _ ≤ α ^ d * (1 - α⁻¹ ^ d) := by gcongr
        _ = α ^ d - 1 := hmul_eq
        _ ≤ (paramQ d : ℝ) := hsub_lt.le
    calc
      α * (1 - α⁻¹ ^ d)
          = ((α * (1 - α⁻¹ ^ d)) ^ d : ℝ) ^ (1 / (d : ℝ)) := by
            rw [← Real.rpow_natCast (α * (1 - α⁻¹ ^ d)) d, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      _ ≤ (paramQ d : ℝ) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  · rw [eventually_atTop]
    refine ⟨1, fun d hd ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hq_le : (paramQ d : ℝ) ≤ α ^ d := by
      rw [paramQ_def]
      exact Nat.floor_le (by positivity)
    calc
      (paramQ d : ℝ) ^ (1 / (d : ℝ))
          ≤ (α ^ d) ^ (1 / (d : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le (by positivity)
      _ = α := by
          rw [← Real.rpow_natCast α d, ← Real.rpow_mul hα_pos.le,
            mul_one_div_cancel hd_pos.ne', Real.rpow_one]

/-- Asymptotic dimension relation `d = (1 + o(1)) * √(log_2 N / log_2 (2 / √3))`, formalized as
`d / √(log_2 (paramN d) / log_2 (2 / √3)) → 1` as `d → ∞`. -/
theorem dim_asymptotic :
    Tendsto
      (fun d : ℕ ↦
        (d : ℝ) / Real.sqrt (Real.logb 2 (paramN d : ℝ) / Real.logb 2 (2 / Real.sqrt 3)))
      atTop (nhds 1) := by
  set α : ℝ := 2 / Real.sqrt 3
  have hα_gt : 1 < α := one_lt_alpha
  have hlog_α_pos : 0 < Real.logb 2 α := Real.logb_pos (by norm_num) hα_gt
  have hcont_log : ContinuousAt (Real.logb 2) α := by
    change ContinuousAt (fun x ↦ Real.log x / Real.log 2) α
    exact (Real.continuousAt_log (by positivity)).div_const _
  have h_log_tendsto :
      Tendsto (fun d : ℕ ↦ Real.logb 2 ((paramQ d : ℝ) ^ (1 / (d : ℝ))))
        atTop (nhds (Real.logb 2 α)) :=
    hcont_log.tendsto.comp paramQ_asymptotic
  have h_ratio_tendsto :
      Tendsto (fun d : ℕ ↦ Real.logb 2 ((paramQ d : ℝ) ^ (1 / (d : ℝ))) / Real.logb 2 α)
        atTop (nhds 1) := by
    simpa [div_self hlog_α_pos.ne'] using h_log_tendsto.div_const (Real.logb 2 α)
  have h_sqrt_inv :
      Tendsto
        (fun d : ℕ ↦
          (Real.sqrt (Real.logb 2 ((paramQ d : ℝ) ^ (1 / (d : ℝ))) / Real.logb 2 α))⁻¹)
        atTop (nhds 1) := by
    simpa using (h_ratio_tendsto.sqrt.inv₀ (by norm_num))
  refine h_sqrt_inv.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]
  refine ⟨6, fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hq_pos : (0 : ℝ) < (paramQ d : ℝ) := by
    have hN : 0 < (paramQ d) ^ d := lt_of_lt_of_le (by positivity : 0 < 2 ^ d) (by
      rw [← paramN_def]
      exact paramN_ge_two_pow hd)
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0, show d ≠ 0 by omega] at hN)
  have hlogN : Real.logb 2 (paramN d : ℝ) = (d : ℝ) * Real.logb 2 (paramQ d : ℝ) := by
    rw [paramN_def, Nat.cast_pow, Real.logb_pow]
  have hlogq :
      Real.logb 2 (paramQ d : ℝ) =
        (d : ℝ) * Real.logb 2 ((paramQ d : ℝ) ^ (1 / (d : ℝ))) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos hq_pos, ← mul_assoc, mul_one_div_cancel hd_pos.ne',
      one_mul]
  have hinner :
      Real.logb 2 (paramN d : ℝ) / Real.logb 2 α =
        (d : ℝ) ^ 2 * (Real.logb 2 ((paramQ d : ℝ) ^ (1 / (d : ℝ))) / Real.logb 2 α) := by
    rw [hlogN, hlogq]
    ring
  rw [hinner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd_pos.le,
    div_mul_cancel_left₀ hd_pos.ne', one_div]

/-! ### 2. Numerical bounds on Green's constant `c` -/

private lemma logb_four_thirds_bounds :
    (17 / 41 : ℝ) < Real.logb 2 (4 / 3) ∧ Real.logb 2 (4 / 3) < 5 / 12 := by
  constructor
  · have h41 : (17 : ℝ) < ((41 : ℕ) : ℝ) * Real.logb 2 (4 / 3) := by
      rw [← Real.logb_pow, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      norm_num
    linarith
  · have h12 : ((12 : ℕ) : ℝ) * Real.logb 2 (4 / 3) < 5 := by
      rw [← Real.logb_pow, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
      norm_num
    linarith

/-- Positivity of Green's constant `c = 2 * √(2 * log_2 (4 / 3))`. -/
theorem greenConst_pos : 0 < greenConst := by
  rw [greenConst_def]
  have hlb := logb_four_thirds_bounds.1
  positivity

/-- Numerical enclosure `1.82 < greenConst < 1.83` (`c ≈ 1.822...`). -/
theorem greenConst_approx : 1.82 < greenConst ∧ greenConst < 1.83 := by
  rw [greenConst_def]
  obtain ⟨hlb, hub⟩ := logb_four_thirds_bounds
  constructor
  · have hsq : (0.91 : ℝ) ^ 2 < 2 * Real.logb 2 (4 / 3) := by linarith
    have hsqrt : (0.91 : ℝ) < Real.sqrt (2 * Real.logb 2 (4 / 3)) :=
      Real.lt_sqrt_of_sq_lt hsq
    linarith
  · have hsq : 2 * Real.logb 2 (4 / 3) < (0.915 : ℝ) ^ 2 := by linarith
    have hsqrt : Real.sqrt (2 * Real.logb 2 (4 / 3)) < 0.915 := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact hsq
    linarith

/-- Comparison from the paper's Remark: Green's constant `2 * √(2 * log_2 (4 / 3))` is strictly
smaller than Linial–Shraibman's `2 * √(log_2 e)`, which is strictly smaller than Behrend's
`2 * √2`. -/
theorem greenConst_lt_linialShraibman_lt_behrend :
    greenConst < 2 * Real.sqrt (Real.logb 2 (Real.exp 1)) ∧
      2 * Real.sqrt (Real.logb 2 (Real.exp 1)) < 2 * Real.sqrt 2 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_gt : (2 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (5 : ℕ) := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have hpow : (2.7 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    linarith [show (2 : ℝ) ^ (7 : ℕ) < (2.7 : ℝ) ^ (5 : ℕ) by norm_num]
  have hlog_e_gt : (7 / 5 : ℝ) < Real.logb 2 (Real.exp 1) := by
    have h5 : (7 : ℝ) < ((5 : ℕ) : ℝ) * Real.logb 2 (Real.exp 1) := by
      rw [← Real.logb_pow, Real.lt_logb_iff_rpow_lt (by norm_num) (pow_pos hexp_pos 5)]
      simpa using hexp_gt
    norm_num at h5
    linarith
  have hlog_e_lt : Real.logb 2 (Real.exp 1) < 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hexp_pos]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  constructor
  · rw [greenConst_def]
    have hlb := logb_four_thirds_bounds.1
    have hub := logb_four_thirds_bounds.2
    have hlt : 2 * Real.logb 2 (4 / 3) < Real.logb 2 (Real.exp 1) := by linarith
    have hsqrt : Real.sqrt (2 * Real.logb 2 (4 / 3)) < Real.sqrt (Real.logb 2 (Real.exp 1)) :=
      Real.sqrt_lt_sqrt (by linarith) hlt
    linarith
  · have hsqrt : Real.sqrt (Real.logb 2 (Real.exp 1)) < Real.sqrt 2 :=
      Real.sqrt_lt_sqrt (Real.logb_nonneg (by norm_num) (Real.one_le_exp zero_le_one)) hlog_e_lt
    linarith

/-! ### 3. Main asymptotic lower bounds for corner-free sets -/

/-- Intermediate lower bound at `q = paramQ d` and `N = paramN d`: for all `16 ≤ d`, there exists
`r ≥ 1` such that `cornerFreeSet q d r ⊆ [1, N]^2` is corner-free and has size at least
`N^2 * (d * q^2)⁻¹ * (3 / 4 - 5 / q)^d`. -/
theorem exists_cornerFreeSet_paramN_bound {d : ℕ} (hd : 16 ≤ d) :
    let q := paramQ d
    let N := paramN d
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ d * (q - 1) ^ 2 ∧
      cornerFreeSet q d r ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ∧
      IsCornerFree (cornerFreeSet q d r : Set (ℕ × ℕ)) ∧
      (N : ℝ) ^ 2 * ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ * (3 / 4 - 5 / (q : ℝ)) ^ d ≤
        ((cornerFreeSet q d r).card : ℝ) := by
  intro q N
  have hd1 : 1 ≤ d := by omega
  have hq8 : 8 ≤ q := eight_le_paramQ hd
  obtain ⟨r, hr1, hr2, hcard⟩ := exists_pos_card_cornerFreeSet_ge hd1 hq8
  refine ⟨r, hr1, hr2, ?_, isCornerFree_cornerFreeSet q d r, ?_⟩
  · refine (cornerFreeSet_subset_Icc q d r).trans ?_
    refine Finset.product_subset_product ?_ ?_ <;>
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1, hx.2.trans (Nat.sub_le (q ^ d) 1)⟩
  · simpa [N, paramN_def] using hcard

private lemma two_mul_dim_logb_le {d : ℕ} (hd : 6 ≤ d) :
    2 * (d : ℝ) * Real.logb 2 (4 / 3) ≤
      greenConst * Real.sqrt (Real.logb 2 (paramN d : ℝ)) + 4 := by
  set α : ℝ := 2 / Real.sqrt 3
  set lam : ℝ := Real.logb 2 (4 / 3)
  set L : ℝ := Real.logb 2 (paramN d : ℝ)
  have hN_pos : (0 : ℝ) < (paramN d : ℝ) := paramN_pos_real hd
  have hlam_pos : 0 < lam := by linarith [logb_four_thirds_bounds.1]
  have hN_ge : (2 : ℝ) ^ d ≤ (paramN d : ℝ) := by exact_mod_cast paramN_ge_two_pow hd
  have hL_nonneg : 0 ≤ L := by
    rw [Real.logb_nonneg_iff (by norm_num) hN_pos]
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hα_pos : 0 < α := by positivity
  have hq_ge_half : (1 / 2 : ℝ) * α ^ d ≤ (paramQ d : ℝ) := by
    have h6 : (2 : ℝ) ≤ α ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, alpha_pow_even]
      norm_num
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have hk : (1 : ℝ) ≤ α ^ k := one_le_pow₀ one_lt_alpha.le
    have hαd_ge2 : 2 ≤ α ^ (k + 6) := by
      calc
        (2 : ℝ) = 2 * 1 := by ring
        _ ≤ α ^ 6 * α ^ k := mul_le_mul h6 hk zero_le_one (by positivity)
        _ = α ^ (k + 6) := by rw [← pow_add, add_comm]
    have hsub : α ^ (k + 6) - 1 < (paramQ (k + 6) : ℝ) := by
      rw [paramQ_def]
      exact Nat.sub_one_lt_floor _
    linarith
  have hN_lb : (2 : ℝ) ^ ((lam / 2) * (d : ℝ) ^ 2 - (d : ℝ)) ≤ (paramN d : ℝ) := by
    have hpow43 : (4 / 3 : ℝ) = (2 : ℝ) ^ lam :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    have hα_rpow : α = (2 : ℝ) ^ (lam / 2) := by
      have hsq : α ^ 2 = ((2 : ℝ) ^ (lam / 2)) ^ 2 := by
        rw [alpha_sq, hpow43, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hrhs_pos : 0 < (2 : ℝ) ^ (lam / 2) := by positivity
      exact (sq_eq_sq₀ hα_pos.le hrhs_pos.le).mp hsq
    have hhalf_eq : (1 / 2 : ℝ) * α ^ d = (2 : ℝ) ^ ((lam / 2) * (d : ℝ) - 1) := by
      rw [hα_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.rpow_sub (by norm_num), Real.rpow_one]
      ring
    have hNd_lb : ((1 / 2 : ℝ) * α ^ d) ^ d ≤ (paramN d : ℝ) := by
      rw [paramN_def, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hq_ge_half d
    calc
      (2 : ℝ) ^ ((lam / 2) * (d : ℝ) ^ 2 - (d : ℝ))
          = ((2 : ℝ) ^ ((lam / 2) * (d : ℝ) - 1)) ^ (d : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]
            ring_nf
      _ = ((1 / 2 : ℝ) * α ^ d) ^ d := by rw [hhalf_eq, Real.rpow_natCast]
      _ ≤ (paramN d : ℝ) := hNd_lb
  have hL_ineq : (lam / 2) * (d : ℝ) ^ 2 - (d : ℝ) ≤ L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hN_pos]
    exact hN_lb
  have hsq_ineq : (lam * (d : ℝ) - 1) ^ 2 ≤ (Real.sqrt (2 * lam * L) + 1) ^ 2 := by
    have h2lamL : lam ^ 2 * (d : ℝ) ^ 2 - 2 * lam * (d : ℝ) ≤ 2 * lam * L := by
      nlinarith
    have hsqrt_sq : Real.sqrt (2 * lam * L) ^ 2 = 2 * lam * L :=
      Real.sq_sqrt (by positivity)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * lam * L) := Real.sqrt_nonneg _
    nlinarith
  have hlin_ineq : lam * (d : ℝ) - 1 ≤ Real.sqrt (2 * lam * L) + 1 := by
    by_contra! hgt
    have hlt_sq : (Real.sqrt (2 * lam * L) + 1) ^ 2 < (lam * (d : ℝ) - 1) ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
  have hgreen : 2 * Real.sqrt (2 * lam * L) = greenConst * Real.sqrt L := by
    rw [greenConst_def, Real.sqrt_mul (by positivity), mul_assoc]
  linarith

/-- Explicit logarithmic lower bound: for all `48 ≤ d`, setting `N = paramN d`, there exists a
corner-free subset `A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N` with
`(N : ℝ)^2 * (2 : ℝ)^(-(greenConst * √(log_2 N) + log_2 d + 5)) ≤ (A.card : ℝ)`. -/
theorem exists_cornerFreeSet_explicit_log_bound {d : ℕ} (hd : 48 ≤ d) :
    let N := paramN d
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧
      (N : ℝ) ^ 2 *
          (2 : ℝ) ^ (-(greenConst * Real.sqrt (Real.logb 2 (N : ℝ)) +
            Real.logb 2 (d : ℝ) + 5)) ≤
        (A.card : ℝ) := by
  intro N
  have hd16 : 16 ≤ d := by omega
  obtain ⟨r, -, -, hsub, hfree, hcard⟩ := exists_cornerFreeSet_paramN_bound hd16
  refine ⟨cornerFreeSet (paramQ d) d r, hsub, hfree, ?_⟩
  set q : ℕ := paramQ d
  set α : ℝ := 2 / Real.sqrt 3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hN_pos : (0 : ℝ) < (N : ℝ) := paramN_pos_real (by omega : 6 ≤ d)
  have hq_nat20d : 20 * d ≤ q := by
    dsimp only [q]
    rw [paramQ_def, Nat.le_floor_iff (by positivity)]
    push_cast
    exact alpha_pow_ge_twenty_mul hd
  have hq_ge20d : 20 * (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_nat20d
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have h20_le_q : (20 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ q)
  have hbern_arg : (d : ℝ) * (20 / (3 * (q : ℝ))) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - 20 / (3 * (q : ℝ))) ^ d := by
    have ha : (-2 : ℝ) ≤ -(20 / (3 * (q : ℝ))) := by
      rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
      linarith
    have hb := one_add_mul_le_pow ha d
    have h12 : (1 / 2 : ℝ) ≤ 1 + (d : ℝ) * -(20 / (3 * (q : ℝ))) := by linarith
    simpa [sub_eq_add_neg] using h12.trans hb
  have hfactor : (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ d ≤ (3 / 4 - 5 / (q : ℝ)) ^ d := by
    have hsplit : (3 / 4 - 5 / (q : ℝ)) = (3 / 4 : ℝ) * (1 - 20 / (3 * (q : ℝ))) := by
      field_simp
      ring
    rw [hsplit, mul_pow, mul_comm ((3 / 4 : ℝ) ^ d) _]
    exact mul_le_mul_of_nonneg_right hbern (by positivity)
  have hq2_le : (q : ℝ) ^ 2 ≤ (4 / 3 : ℝ) ^ d := by
    have hq_le : (q : ℝ) ≤ α ^ d := by
      dsimp only [q, α]
      rw [paramQ_def]
      exact Nat.floor_le (by positivity)
    calc
      (q : ℝ) ^ 2 ≤ (α ^ d) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le 2
      _ = (α ^ 2) ^ d := by rw [← pow_mul, mul_comm d 2, pow_mul]
      _ = (4 / 3 : ℝ) ^ d := by rw [alpha_sq]
  have hq2_inv : (3 / 4 : ℝ) ^ d ≤ ((q : ℝ) ^ 2)⁻¹ := by
    have hinv_eq : (3 / 4 : ℝ) ^ d = ((4 / 3 : ℝ) ^ d)⁻¹ := by
      rw [← inv_pow]
      norm_num
    rw [hinv_eq]
    exact inv_anti₀ (by positivity) hq2_le
  have hdens_lb : (2 * (d : ℝ))⁻¹ * (3 / 4 : ℝ) ^ (2 * d) ≤
      ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ * (3 / 4 - 5 / (q : ℝ)) ^ d := by
    have hpow2 : (3 / 4 : ℝ) ^ (2 * d) = (3 / 4 : ℝ) ^ d * (3 / 4 : ℝ) ^ d := by
      rw [two_mul, pow_add]
    calc
      (2 * (d : ℝ))⁻¹ * (3 / 4 : ℝ) ^ (2 * d)
          = (d : ℝ)⁻¹ * (3 / 4 : ℝ) ^ d * ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ d) := by
            rw [hpow2]
            ring
      _ ≤ (d : ℝ)⁻¹ * ((q : ℝ) ^ 2)⁻¹ * (3 / 4 - 5 / (q : ℝ)) ^ d := by
            gcongr
      _ = ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ * (3 / 4 - 5 / (q : ℝ)) ^ d := by
            rw [mul_inv]
  have hexp_eq :
      (2 * (d : ℝ))⁻¹ * (3 / 4 : ℝ) ^ (2 * d) =
        (2 : ℝ) ^ (-(2 * (d : ℝ) * Real.logb 2 (4 / 3) + Real.logb 2 (d : ℝ) + 1)) := by
    have h2d : (2 * (d : ℝ))⁻¹ = (2 : ℝ) ^ (-(Real.logb 2 (d : ℝ) + 1)) := by
      rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_neg (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) hd_pos]
      ring
    have h34 : (3 / 4 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (-(2 * (d : ℝ) * Real.logb 2 (4 / 3))) := by
      have h34_eq : (3 / 4 : ℝ) ^ (2 * d) = ((4 / 3 : ℝ) ^ (2 * d))⁻¹ := by
        rw [← inv_pow]
        norm_num
      rw [h34_eq, ← Real.rpow_natCast, Real.rpow_neg (by positivity)]
      congr 1
      have h43 : (4 / 3 : ℝ) = (2 : ℝ) ^ Real.logb 2 (4 / 3) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
      conv_lhs => rw [h43, ← Real.rpow_mul (by norm_num)]
      push_cast
      ring_nf
    rw [h2d, h34, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hdim_bound := two_mul_dim_logb_le (by omega : 6 ≤ d)
  have hexp_cmp :
      -(greenConst * Real.sqrt (Real.logb 2 (N : ℝ)) + Real.logb 2 (d : ℝ) + 5) ≤
        -(2 * (d : ℝ) * Real.logb 2 (4 / 3) + Real.logb 2 (d : ℝ) + 1) := by
    linarith
  have hrpow_cmp :
      (2 : ℝ) ^ (-(greenConst * Real.sqrt (Real.logb 2 (N : ℝ)) +
          Real.logb 2 (d : ℝ) + 5)) ≤
        (2 * (d : ℝ))⁻¹ * (3 / 4 : ℝ) ^ (2 * d) := by
    rw [hexp_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_cmp
  calc
    (N : ℝ) ^ 2 *
        (2 : ℝ) ^ (-(greenConst * Real.sqrt (Real.logb 2 (N : ℝ)) +
          Real.logb 2 (d : ℝ) + 5))
        ≤ (N : ℝ) ^ 2 * ((2 * (d : ℝ))⁻¹ * (3 / 4 : ℝ) ^ (2 * d)) := by
          gcongr
    _ ≤ (N : ℝ) ^ 2 * (((d : ℝ) * (q : ℝ) ^ 2)⁻¹ * (3 / 4 - 5 / (q : ℝ)) ^ d) := by
          gcongr
    _ = (N : ℝ) ^ 2 * ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ * (3 / 4 - 5 / (q : ℝ)) ^ d := by
          ring
    _ ≤ ((cornerFreeSet q d r).card : ℝ) := hcard

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hq : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos (1 / 4)
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hq
  rw [Real.log_rpow hx_pos] at h1
  linarith

/-- `greenError d` tends to `0` as `d → ∞`. -/
theorem tendsto_greenError_atTop : Tendsto greenError atTop (nhds 0) := by
  have h_pow14 : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(1 / 4) : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop
  have h_pow12 : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(1 / 2) : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_upper :
      Tendsto (fun d : ℕ ↦ (4 / Real.log 2) * (d : ℝ) ^ (-(1 / 4) : ℝ) +
          5 * (d : ℝ) ^ (-(1 / 2) : ℝ))
        atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul h_pow14).add (tendsto_const_nhds.mul h_pow12)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · rw [eventually_atTop]
    refine ⟨6, fun d hd ↦ ?_⟩
    rw [greenError_def]
    have hN_pos : (0 : ℝ) < (paramN d : ℝ) := paramN_pos_real hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hlogd : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
    have hN_ge : (2 : ℝ) ^ d ≤ (paramN d : ℝ) := by exact_mod_cast paramN_ge_two_pow hd
    have hlogN : 0 ≤ Real.logb 2 (paramN d : ℝ) := by
      rw [Real.logb_nonneg_iff (by norm_num) hN_pos]
      exact le_trans (one_le_pow₀ (by norm_num)) hN_ge
    positivity
  · rw [eventually_atTop]
    refine ⟨6, fun d hd ↦ ?_⟩
    rw [greenError_def]
    have hN_pos : (0 : ℝ) < (paramN d : ℝ) := paramN_pos_real hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hN_ge : (2 : ℝ) ^ d ≤ (paramN d : ℝ) := by exact_mod_cast paramN_ge_two_pow hd
    have hd_le_logN : (d : ℝ) ≤ Real.logb 2 (paramN d : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hN_pos, Real.rpow_natCast]
      exact hN_ge
    have hsqrt_ge : Real.sqrt (d : ℝ) ≤ Real.sqrt (Real.logb 2 (paramN d : ℝ)) :=
      Real.sqrt_le_sqrt hd_le_logN
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hlogd_ub : Real.logb 2 (d : ℝ) ≤ (4 / Real.log 2) * (d : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.logb, div_eq_inv_mul]
      have hlog := log_le_four_rpow_quarter hd1
      have h1 : (Real.log 2)⁻¹ * Real.log (d : ℝ) ≤
          (Real.log 2)⁻¹ * (4 * (d : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlog2_pos.le)
      ring_nf at h1 ⊢
      exact h1
    have hnum_nonneg : 0 ≤ Real.logb 2 (d : ℝ) + 5 := by
      have hlogd : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
      linarith
    calc
      (Real.logb 2 (d : ℝ) + 5) / Real.sqrt (Real.logb 2 (paramN d : ℝ))
          ≤ (Real.logb 2 (d : ℝ) + 5) / Real.sqrt (d : ℝ) :=
            div_le_div_of_nonneg_left hnum_nonneg hsqrt_pos hsqrt_ge
      _ ≤ ((4 / Real.log 2) * (d : ℝ) ^ (1 / 4 : ℝ) + 5) / Real.sqrt (d : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
      _ = (4 / Real.log 2) * (d : ℝ) ^ (-(1 / 4) : ℝ) + 5 * (d : ℝ) ^ (-(1 / 2) : ℝ) := by
            rw [Real.sqrt_eq_rpow, add_div, mul_div_assoc, ← Real.rpow_sub hd_pos,
              div_eq_mul_inv (5 : ℝ), ← Real.rpow_neg hd_pos.le]
            norm_num

/-- **Main Theorem (Asymptotic `o(1)` sequence form)**: there exists a sequence `N : ℕ → ℕ`
tending to `∞`, a family of corner-free sets `A d ⊆ Finset.Icc 1 (N d) ×ˢ Finset.Icc 1 (N d)`,
and a sequence `o : ℕ → ℝ` tending to `0` such that for all `48 ≤ d`,
`(N d : ℝ)^2 * 2^(-(greenConst + o d) * √(log_2 (N d))) ≤ ((A d).card : ℝ)`. -/
theorem exists_cornerFree_seq_o_one :
    ∃ (N : ℕ → ℕ) (A : ℕ → Finset (ℕ × ℕ)) (o : ℕ → ℝ),
      Tendsto N atTop atTop ∧
      Tendsto o atTop (nhds 0) ∧
      (∀ d, A d ⊆ Finset.Icc 1 (N d) ×ˢ Finset.Icc 1 (N d)) ∧
      (∀ d, IsCornerFree ((A d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) ∧
      (∀ d, 48 ≤ d →
        (N d : ℝ) ^ 2 *
            (2 : ℝ) ^ (-(greenConst + o d) * Real.sqrt (Real.logb 2 (N d : ℝ))) ≤
          ((A d).card : ℝ)) := by
  classical
  have hchoice :
      ∀ d : ℕ, ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.Icc 1 (paramN d) ×ˢ Finset.Icc 1 (paramN d) ∧
        IsCornerFree (A : Set (ℕ × ℕ)) ∧
        (48 ≤ d →
          (paramN d : ℝ) ^ 2 *
              (2 : ℝ) ^ (-(greenConst * Real.sqrt (Real.logb 2 (paramN d : ℝ)) +
                Real.logb 2 (d : ℝ) + 5)) ≤
            (A.card : ℝ)) := by
    intro d
    by_cases hd : 48 ≤ d
    · obtain ⟨A, hsub, hfree, hcard⟩ := exists_cornerFreeSet_explicit_log_bound hd
      exact ⟨A, hsub, hfree, fun _ ↦ hcard⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, fun h ↦ absurd h hd⟩
  choose A hA_sub hA_free hA_card using hchoice
  refine ⟨paramN, A, greenError, tendsto_paramN_atTop, tendsto_greenError_atTop,
    hA_sub, hA_free, fun d hd ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (paramN d : ℝ) := paramN_pos_real (by omega : 6 ≤ d)
  have hN_ge : (2 : ℝ) ^ d ≤ (paramN d : ℝ) := by
    exact_mod_cast paramN_ge_two_pow (by omega : 6 ≤ d)
  have hlogN_pos : 0 < Real.logb 2 (paramN d : ℝ) := by
    rw [Real.logb_pos_iff (by norm_num) hN_pos]
    have h2d : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hsqrt_ne : Real.sqrt (Real.logb 2 (paramN d : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr hlogN_pos).ne'
  have hexp_eq :
      -(greenConst + greenError d) * Real.sqrt (Real.logb 2 (paramN d : ℝ)) =
        -(greenConst * Real.sqrt (Real.logb 2 (paramN d : ℝ)) + Real.logb 2 (d : ℝ) + 5) := by
    rw [greenError_def]
    field_simp
    ring
  rw [hexp_eq]
  exact hA_card d hd

/-- For every `ε > 0` and every `N₀ : ℕ`, there exists `N ≥ N₀` and a corner-free subset
`A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N` with
`N^2 * 2^(-(greenConst + ε) * √(log_2 N)) ≤ (A.card : ℝ)`. -/
theorem exists_ge_cornerFree_set {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧
      ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        IsCornerFree (A : Set (ℕ × ℕ)) ∧
        (N : ℝ) ^ 2 *
            (2 : ℝ) ^ (-(greenConst + ε) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
          (A.card : ℝ) := by
  obtain ⟨N, A, o, hN_tend, ho_tend, hA_sub, hA_free, hA_card⟩ := exists_cornerFree_seq_o_one
  have hev_o : ∀ᶠ d in atTop, o d ≤ ε :=
    ((tendsto_order.mp ho_tend).2 ε hε).mono fun _ h ↦ h.le
  have hev_N : ∀ᶠ d in atTop, N₀ ≤ N d :=
    tendsto_atTop.mp hN_tend N₀
  have hev_d : ∀ᶠ d in atTop, 48 ≤ d :=
    eventually_ge_atTop 48
  obtain ⟨d, ho_le, hN_ge, hd48⟩ := (hev_o.and (hev_N.and hev_d)).exists
  refine ⟨N d, hN_ge, A d, hA_sub d, hA_free d, ?_⟩
  have hexp_le :
      -(greenConst + ε) * Real.sqrt (Real.logb 2 (N d : ℝ)) ≤
        -(greenConst + o d) * Real.sqrt (Real.logb 2 (N d : ℝ)) := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.logb 2 (N d : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have hrpow_le :
      (2 : ℝ) ^ (-(greenConst + ε) * Real.sqrt (Real.logb 2 (N d : ℝ))) ≤
        (2 : ℝ) ^ (-(greenConst + o d) * Real.sqrt (Real.logb 2 (N d : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  calc
    (N d : ℝ) ^ 2 * (2 : ℝ) ^ (-(greenConst + ε) * Real.sqrt (Real.logb 2 (N d : ℝ)))
        ≤ (N d : ℝ) ^ 2 *
            (2 : ℝ) ^ (-(greenConst + o d) * Real.sqrt (Real.logb 2 (N d : ℝ))) := by
          gcongr
    _ ≤ ((A d).card : ℝ) := hA_card d hd48

/-- **Main Theorem (Infinitely many `N`, `[1, N]^2` form)**: for every `ε > 0`, there are
infinitely many `N : ℕ` for which there exists a corner-free subset
`A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N` of size at least
`N^2 * 2^(-(greenConst + ε) * √(log_2 N))`. -/
theorem infinitely_many_cornerFree_sets {ε : ℝ} (hε : 0 < ε) :
    {N : ℕ | ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧
      (N : ℝ) ^ 2 *
          (2 : ℝ) ^ (-(greenConst + ε) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        (A.card : ℝ)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N₀
  obtain ⟨N, hN, hrest⟩ := exists_ge_cornerFree_set hε (N₀ + 1)
  exact ⟨N, hrest, by omega⟩

/-- **Main Theorem (Infinitely many `N`, `[0, N)^2` form)**: for every `ε > 0`, there are
infinitely many `N : ℕ` for which there exists a corner-free subset
`A ⊆ Finset.range N ×ˢ Finset.range N` of size at least
`N^2 * 2^(-(greenConst + ε) * √(log_2 N))`. -/
theorem infinitely_many_cornerFree_sets_range {ε : ℝ} (hε : 0 < ε) :
    {N : ℕ | ∃ A ⊆ Finset.range N ×ˢ Finset.range N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧
      (N : ℝ) ^ 2 *
          (2 : ℝ) ^ (-(greenConst + ε) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        (A.card : ℝ)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N₀
  obtain ⟨N, hN, hrest⟩ := exists_ge_cornerFree_set hε (N₀ + 1)
  rcases hrest with ⟨A, hA_sub, hA_free, hA_card⟩
  let A₀ : Finset (ℕ × ℕ) := A.image (fun p ↦ (p.1 - 1, p.2 - 1))
  refine ⟨N, ⟨A₀, ?_, ?_, ?_⟩, by omega⟩
  · intro ⟨a, b⟩ hab
    rcases Finset.mem_image.mp hab with ⟨⟨x, y⟩, hxy, hEq⟩
    have hxyIcc := hA_sub hxy
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hxyIcc
    rw [Prod.mk.injEq] at hEq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · intro x₁ y₁ x₂ y₂ hC
    rcases Finset.mem_image.mp hC.fst_fst_mem with ⟨⟨a₁, b₁⟩, h₁, hEq₁⟩
    rcases Finset.mem_image.mp hC.fst_snd_mem with ⟨⟨a₂, b₂⟩, h₂, hEq₂⟩
    rcases Finset.mem_image.mp hC.snd_fst_mem with ⟨⟨a₃, b₃⟩, h₃, hEq₃⟩
    have h₁Icc := hA_sub h₁
    have h₂Icc := hA_sub h₂
    have h₃Icc := hA_sub h₃
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h₁Icc h₂Icc h₃Icc
    rw [Prod.mk.injEq] at hEq₁ hEq₂ hEq₃
    have ha₁₂ : a₁ = a₂ := by omega
    have hb₁₃ : b₁ = b₃ := by omega
    subst ha₁₂ hb₁₃
    have hadd : a₁ + b₂ = a₃ + b₁ := by
      have haddC := hC.add_eq_add
      omega
    have ha₁₃ : a₁ = a₃ := hA_free ⟨h₁, h₂, h₃, hadd⟩
    omega
  · have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1 - 1, p.2 - 1)) (A : Set (ℕ × ℕ)) := by
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
      have h₁Icc := hA_sub h₁
      have h₂Icc := hA_sub h₂
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h₁Icc h₂Icc
      rw [Prod.mk.injEq] at hEq ⊢
      omega
    have hcard_eq : A₀.card = A.card := Finset.card_image_of_injOn hinj
    rw [hcard_eq]
    exact hA_card

/-- **Main Theorem (Infinitely many `N`, `ℤ²` form)**: for every `ε > 0`, there are infinitely
many `N : ℕ` for which there exists a subset `A ⊆ (Finset.Icc (1 : ℤ) N) ×ˢ (Finset.Icc (1 : ℤ) N)`
satisfying `IsZCornerFree (A : Set (ℤ × ℤ))` (containing no `(x, y), (x + d, y), (x, y + d)` with
`d ≠ 0`) and `(N : ℝ)^2 * 2^(-(greenConst + ε) * √(log_2 N)) ≤ (A.card : ℝ)`. -/
theorem infinitely_many_zCornerFree_sets {ε : ℝ} (hε : 0 < ε) :
    {N : ℕ | ∃ A ⊆ Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N,
      IsZCornerFree (A : Set (ℤ × ℤ)) ∧
      (N : ℝ) ^ 2 *
          (2 : ℝ) ^ (-(greenConst + ε) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        (A.card : ℝ)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N₀
  obtain ⟨N, hN, A, hA_sub, hA_free, hA_card⟩ := exists_ge_cornerFree_set hε (N₀ + 1)
  let f : ℕ × ℕ → ℤ × ℤ := Prod.map Nat.cast Nat.cast
  refine ⟨N, ⟨A.image f, ?_, ?_, ?_⟩, by omega⟩
  · intro ⟨x, y⟩ hxy
    rcases Finset.mem_image.mp hxy with ⟨⟨a, b⟩, hab, hEq⟩
    have habIcc := hA_sub hab
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at habIcc
    simp only [f, Prod.map_apply, Prod.mk.injEq] at hEq
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    omega
  · rw [Finset.coe_image]
    exact (isCornerFree_nat_iff_isZCornerFree A).mp hA_free
  · have hinj : Function.Injective f := Nat.cast_injective.prodMap Nat.cast_injective
    rw [Finset.card_image_of_injective A hinj]
    exact hA_card

/-! ### 4. Concrete non-degenerate witness at `(q, d, r) = (4, 2, 1)` -/

private lemma mem_cornerFreeSet_four_two_one_of {x y : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 15) (hy1 : 1 ≤ y) (hy2 : y ≤ 15)
    (hs0 : 4 ≤ 2 * (digitsVec 4 2 x 0 + digitsVec 4 2 y 0) ∧
      2 * (digitsVec 4 2 x 0 + digitsVec 4 2 y 0) < 12)
    (hs1 : 4 ≤ 2 * (digitsVec 4 2 x 1 + digitsVec 4 2 y 1) ∧
      2 * (digitsVec 4 2 x 1 + digitsVec 4 2 y 1) < 12)
    (hdist : piDistSq 4 2 x y = 1) :
    (x, y) ∈ cornerFreeSet 4 2 1 := by
  rw [mem_cornerFreeSet_iff_piDistSq, mem_sliceBox]
  refine ⟨⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Icc.mpr ⟨hy1, hy2⟩, fun i ↦ ?_⟩, hdist⟩
  fin_cases i <;> dsimp only
  · have h1 : (4 : ℝ) ≤ 2 * ((digitsVec 4 2 x 0 : ℝ) + (digitsVec 4 2 y 0 : ℝ)) := by
      exact_mod_cast hs0.1
    have h2 : 2 * ((digitsVec 4 2 x 0 : ℝ) + (digitsVec 4 2 y 0 : ℝ)) < 12 := by
      exact_mod_cast hs0.2
    norm_num at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  · have h1 : (4 : ℝ) ≤ 2 * ((digitsVec 4 2 x 1 : ℝ) + (digitsVec 4 2 y 1 : ℝ)) := by
      exact_mod_cast hs1.1
    have h2 : 2 * ((digitsVec 4 2 x 1 : ℝ) + (digitsVec 4 2 y 1 : ℝ)) < 12 := by
      exact_mod_cast hs1.2
    norm_num at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩

/-- Concrete non-degenerate witness: for `(q, d, r) = (4, 2, 1)` (`N = 16`),
`cornerFreeSet 4 2 1` is a corner-free subset of `Finset.Icc 1 16 ×ˢ Finset.Icc 1 16`
containing the three non-collinear points `(5, 6)`, `(5, 9)`, and `(6, 10)`, hence of
cardinality at least `3`. -/
theorem cornerFreeSet_witness_four_two_one :
    cornerFreeSet 4 2 1 ⊆ Finset.Icc 1 16 ×ˢ Finset.Icc 1 16 ∧
      IsCornerFree (cornerFreeSet 4 2 1 : Set (ℕ × ℕ)) ∧
      (5, 6) ∈ cornerFreeSet 4 2 1 ∧
      (5, 9) ∈ cornerFreeSet 4 2 1 ∧
      (6, 10) ∈ cornerFreeSet 4 2 1 ∧
      3 ≤ (cornerFreeSet 4 2 1).card := by
  have h56 : (5, 6) ∈ cornerFreeSet 4 2 1 := by
    refine mem_cornerFreeSet_four_two_one_of (by omega) (by omega) (by omega) (by omega)
      ?_ ?_ ?_ <;> decide
  have h59 : (5, 9) ∈ cornerFreeSet 4 2 1 := by
    refine mem_cornerFreeSet_four_two_one_of (by omega) (by omega) (by omega) (by omega)
      ?_ ?_ ?_ <;> decide
  have h610 : (6, 10) ∈ cornerFreeSet 4 2 1 := by
    refine mem_cornerFreeSet_four_two_one_of (by omega) (by omega) (by omega) (by omega)
      ?_ ?_ ?_ <;> decide
  refine ⟨?_, isCornerFree_cornerFreeSet 4 2 1, h56, h59, h610, ?_⟩
  · refine (cornerFreeSet_subset_Icc 4 2 1).trans ?_
    refine Finset.product_subset_product ?_ ?_ <;>
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
  · have hsub3 : ({(5, 6), (5, 9), (6, 10)} : Finset (ℕ × ℕ)) ⊆ cornerFreeSet 4 2 1 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have h3 : ({(5, 6), (5, 9), (6, 10)} : Finset (ℕ × ℕ)).card = 3 := by decide
    exact h3 ▸ Finset.card_le_card hsub3

end Papers.arxiv_2102_11702
