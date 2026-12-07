module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.Defs
public import Papers.arxiv_2112_14197.Boosting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Numerical Comparisons, Errata Disproofs, and Word Examples

Formalization of the numerical comparison tables, Case-1 source-errata disproofs and sharp
repairs, and explicit word examples of Dudek–Grytczuk–Ruciński, *Long twins in random words*
(`arXiv:2112.14197v3`), under standard Lean axioms.

## Main declarations

- `bukhZhouR2Bound`, `paperR2Bound`, `paperR2Bound_gt_bukhZhouR2Bound_iff`:
  two-twin comparison bounds and the exact `k ≤ 354` crossover threshold.
- `table1_bukhZhou_enclosures`, `table1_paper_enclosures`:
  numerical enclosures for the $r = 2$ comparison table.
- `piProd`, `bukhZhouGeneralBound`, `erratum_table_r_k_3_100`:
  general $r$-twin comparison products $\prod_{j=r+1}^k j^r / (j^r - 1)$, Bukh–Zhou bounds,
  numerical enclosures up to $k = 10^{40}$, and the Case-1 disproof at $(r, k) = (3, 100)$.
- `erratum_main_702_counterexample`, `eq_3_3_count_shift_repaired`,
  `erratum_eq_3_3_counterexample`:
  concrete counterexamples to the two algebraic typos in the proof of Lemma 3.4, together with the
  repaired count-shifting identity.
- `simpler_iter_prod_eq_and_gt`:
  exact rational value and $1.337$ lower bound for $\prod_{j=3}^{10} (1 + 1/j^2)$.
- `IsShuffleSquare`, `IsSquare`, `sec5ShuffleWord`, `sec5SquareWord`:
  shuffle-square and square definitions, implications to `HasRTwins 2 len`, and the two
  12-letter ternary examples.

## Source correspondence

- `main.tex` (`arXiv:2112.14197v3`):
  - Table 1 (`\label{table:r=2}`, `main.tex:399-411`): `bukhZhouR2Bound`, `paperR2Bound`,
    `paperR2Bound_gt_bukhZhouR2Bound_iff`, `table1_bukhZhou_enclosures`, `table1_paper_enclosures`.
  - Table 2 (`\label{table:r,k}`, `main.tex:425-443`): `piProd`, `bukhZhouGeneralBound`,
    `erratum_table_r_k_3_100`, general `(r, k)` enclosures.
  - Section 3.3 proof (`main.tex:702`, `main.tex:737-741`): `erratum_main_702_counterexample`,
    `eq_3_3_count_shift_repaired`, `erratum_eq_3_3_counterexample`.
  - Remark 3.6 / Example 3.7 (`main.tex:757`): `simpler_iter_prod_eq_and_gt`.
  - Section 5 (`main.tex:796`, `main.tex:808`): `IsShuffleSquare`, `IsSquare`,
    `IsSquare.isShuffleSquare`, `IsShuffleSquare.hasRTwins`, `sec5ShuffleWord`, `sec5SquareWord`.

## Formalization Notes

- `main.tex:438`: at $(r, k) = (3, 100)$, the Bukh–Zhou bound evaluates to
  $\approx 0.2699 < 0.27$, not `1.036` (`erratum_table_r_k_3_100`).
- `main.tex:702`: the numerator factor `(1 + (1 - k) p)` in the partial geometric sum should be
  `(1 + (1 - κ) p)` (`erratum_main_702_counterexample`, repaired in `Boosting.sum_mul_pow_eq`).
- `main.tex:737`: in the count-shifting display, `n_j / k` should be `n_j / j`
  (`eq_3_3_count_shift_repaired`, `erratum_eq_3_3_counterexample`).
-/

public section

namespace Papers.arxiv_2112_14197

open Finset

/-! ### 1. Two-Twin Comparison Table and Crossover Threshold -/

section Table1

/-- The Bukh–Zhou two-twin asymptotic coefficient `(k / 81) ^ (1 / 3)`. -/
noncomputable def bukhZhouR2Bound (k : ℕ) : ℝ := ((k : ℝ) / 81) ^ (1 / 3 : ℝ)

@[simp]
theorem bukhZhouR2Bound_apply (k : ℕ) :
    bukhZhouR2Bound k = ((k : ℝ) / 81) ^ (1 / 3 : ℝ) := by
  simp only [bukhZhouR2Bound]

theorem bukhZhouR2Bound_def :
    bukhZhouR2Bound = fun k : ℕ ↦ ((k : ℝ) / 81) ^ (1 / 3 : ℝ) := by
  ext k
  exact bukhZhouR2Bound_apply k

/-- The two-twin random-word lower bound coefficient `1.64 * k / (k + 1)`. -/
noncomputable def paperR2Bound (k : ℕ) : ℝ := 1.64 * (k : ℝ) / ((k : ℝ) + 1)

@[simp]
theorem paperR2Bound_apply (k : ℕ) :
    paperR2Bound k = 1.64 * (k : ℝ) / ((k : ℝ) + 1) := by
  simp only [paperR2Bound]

theorem paperR2Bound_def :
    paperR2Bound = fun k : ℕ ↦ 1.64 * (k : ℝ) / ((k : ℝ) + 1) := by
  ext k
  exact paperR2Bound_apply k

private lemma lt_rpow_inv_natCast_iff {a x : ℝ} {n : ℕ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hn : 0 < n) : a < x ^ ((n : ℝ)⁻¹) ↔ a ^ n < x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hpow : a = (a ^ n) ^ ((n : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_inv_cancel₀ hn', Real.rpow_one]
  conv_lhs => rw [hpow]
  exact Real.rpow_lt_rpow_iff (pow_nonneg ha n) hx hinv

private lemma rpow_inv_natCast_lt_iff {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hn : 0 < n) : x ^ ((n : ℝ)⁻¹) < b ↔ x < b ^ n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hpow : (b ^ n) ^ ((n : ℝ)⁻¹) = b := by
    rw [← Real.rpow_natCast b n, ← Real.rpow_mul hb, mul_inv_cancel₀ hn', Real.rpow_one]
  have h1 : x ^ ((n : ℝ)⁻¹) < (b ^ n) ^ ((n : ℝ)⁻¹) ↔ x < b ^ n :=
    Real.rpow_lt_rpow_iff hx (pow_nonneg hb n) hinv
  rwa [hpow] at h1

private lemma rpow_one_third_abs_sub_lt {x t ε : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t - ε)
    (ht2 : 0 ≤ t + ε) (hlo : (t - ε) ^ 3 < x) (hhi : x < (t + ε) ^ 3) :
    |x ^ (1 / 3 : ℝ) - t| < ε := by
  have h13 : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [h13, abs_sub_lt_iff]
  constructor
  · linarith [(rpow_inv_natCast_lt_iff hx ht2 (by decide)).mpr hhi]
  · linarith [(lt_rpow_inv_natCast_iff ht hx (by decide)).mpr hlo]

private lemma cubic_ratio_mono_real {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (a + 1) ^ 3 * b ^ 2 ≤ (b + 1) ^ 3 * a ^ 2 := by
  have hb : 3 ≤ b := le_trans ha hab
  have hpoly : (b + 1) ^ 3 * a ^ 2 - (a + 1) ^ 3 * b ^ 2 =
      (b - a) * (a ^ 2 * b ^ 2 - 3 * a * b - a - b) := by ring
  have hab9 : 9 ≤ a * b := by nlinarith
  have h3a : 3 * a ≤ a * b := by nlinarith
  have h3b : 3 * b ≤ a * b := by nlinarith
  have hab_sq : 9 * (a * b) ≤ a ^ 2 * b ^ 2 := by
    have h0 : 0 ≤ (a * b - 9) * (a * b) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hnonneg : 0 ≤ a ^ 2 * b ^ 2 - 3 * a * b - a - b := by linarith
  have hdiff : 0 ≤ (b + 1) ^ 3 * a ^ 2 - (a + 1) ^ 3 * b ^ 2 := by
    rw [hpoly]
    exact mul_nonneg (sub_nonneg.mpr hab) hnonneg
  linarith

/-- For `k ≥ 3`, the bound `1.64 * k / (k + 1)` strictly exceeds `(k / 81) ^ (1 / 3)` if and
only if `k ≤ 354`. -/
theorem paperR2Bound_gt_bukhZhouR2Bound_iff {k : ℕ} (hk : 3 ≤ k) :
    bukhZhouR2Bound k < paperR2Bound k ↔ k ≤ 354 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h13 : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have hrhs_pos : 0 ≤ paperR2Bound k := by rw [paperR2Bound_apply]; positivity
  have hcube : bukhZhouR2Bound k < paperR2Bound k ↔
      (k : ℝ) / 81 < (paperR2Bound k) ^ 3 := by
    rw [bukhZhouR2Bound_apply, h13]
    exact rpow_inv_natCast_lt_iff (by positivity) hrhs_pos (by decide)
  have halg : (k : ℝ) / 81 < (paperR2Bound k) ^ 3 ↔
      15625 * ((k : ℝ) + 1) ^ 3 < 5582601 * (k : ℝ) ^ 2 := by
    rw [paperR2Bound_apply]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h164 : (1.64 : ℝ) = 41 / 25 := by norm_num
    have hpow : (1.64 * (k : ℝ) / ((k : ℝ) + 1)) ^ 3 =
        (41 : ℝ) ^ 3 * (k : ℝ) ^ 3 / (15625 * ((k : ℝ) + 1) ^ 3) := by
      rw [h164]; field_simp [hk1]; ring
    rw [hpow]
    constructor
    · intro h
      have h' : (k : ℝ) * (15625 * ((k : ℝ) + 1) ^ 3) <
          81 * ((41 : ℝ) ^ 3 * (k : ℝ) ^ 3) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at h
        linarith
      nlinarith [sq_nonneg (k : ℝ)]
    · intro h
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have : (k : ℝ) * (15625 * ((k : ℝ) + 1) ^ 3) <
          (k : ℝ) * (5582601 * (k : ℝ) ^ 2) := mul_lt_mul_of_pos_left h hk_pos
      linarith
  rw [hcube, halg]
  constructor
  · intro hlt
    by_contra hkgt
    have hk355 : (355 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 355 ≤ k)
    have hmono := cubic_ratio_mono_real (by norm_num : (3 : ℝ) ≤ 355) hk355
    have hnum : (5582601 : ℝ) * 355 ^ 2 < 15625 * (355 + 1) ^ 3 := by norm_num
    have h1 : 5582601 * (355 : ℝ) ^ 2 * (k : ℝ) ^ 2 <
        15625 * (355 + 1 : ℝ) ^ 3 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : 15625 * (355 + 1 : ℝ) ^ 3 * (k : ℝ) ^ 2 ≤
        15625 * ((k : ℝ) + 1) ^ 3 * (355 : ℝ) ^ 2 := by nlinarith
    have h3 : 5582601 * (k : ℝ) ^ 2 * (355 : ℝ) ^ 2 <
        15625 * ((k : ℝ) + 1) ^ 3 * (355 : ℝ) ^ 2 := by linarith
    nlinarith
  · intro hkle
    have hk354 : (k : ℝ) ≤ 354 := by exact_mod_cast hkle
    have hmono := cubic_ratio_mono_real hk_real hk354
    have hnum : (15625 : ℝ) * (354 + 1) ^ 3 < 5582601 * 354 ^ 2 := by norm_num
    have h1 : 15625 * ((k : ℝ) + 1) ^ 3 * (354 : ℝ) ^ 2 ≤
        15625 * (354 + 1 : ℝ) ^ 3 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : 15625 * (354 + 1 : ℝ) ^ 3 * (k : ℝ) ^ 2 <
        5582601 * (354 : ℝ) ^ 2 * (k : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- Numerical enclosures for `bukhZhouR2Bound k` at `k ∈ {3, 4, 5, 10, 50, 100, 200, 400}`. -/
theorem table1_bukhZhou_enclosures :
    |bukhZhouR2Bound 3 - 0.333| < 0.0005 ∧
    |bukhZhouR2Bound 4 - 0.367| < 0.0005 ∧
    |bukhZhouR2Bound 5 - 0.395| < 0.0005 ∧
    |bukhZhouR2Bound 10 - 0.498| < 0.0005 ∧
    |bukhZhouR2Bound 50 - 0.851| < 0.0005 ∧
    |bukhZhouR2Bound 100 - 1.073| < 0.0005 ∧
    |bukhZhouR2Bound 200 - 1.352| < 0.0005 ∧
    |bukhZhouR2Bound 400 - 1.703| < 0.0005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact rpow_one_third_abs_sub_lt (by positivity) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Numerical enclosures and exact small values for `paperR2Bound k` at
`k ∈ {3, 4, 5, 10, 50, 100, 200, 400}`. -/
theorem table1_paper_enclosures :
    paperR2Bound 3 = 1.230 ∧
    paperR2Bound 4 = 1.312 ∧
    |paperR2Bound 5 - 1.367| < 0.0005 ∧
    |paperR2Bound 10 - 1.491| < 0.0005 ∧
    |paperR2Bound 50 - 1.608| < 0.0005 ∧
    |paperR2Bound 100 - 1.624| < 0.0005 ∧
    |paperR2Bound 200 - 1.632| < 0.0005 ∧
    |paperR2Bound 400 - 1.636| < 0.0005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [paperR2Bound_apply]; norm_num
  · rw [paperR2Bound_apply]; norm_num
  all_goals
    rw [paperR2Bound_apply, abs_lt]
    constructor <;> norm_num

end Table1

/-! ### 2. General `r`-Twin Comparison Table and `(3, 100)` Disproof -/

section Table2

/-- The cumulative boosting factor `∏_{j=r+1}^k j^r / (j^r - 1)`. -/
noncomputable def piProd (r k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc (r + 1) k, (j : ℝ) ^ r / ((j : ℝ) ^ r - 1)

@[simp]
theorem piProd_apply (r k : ℕ) :
    piProd r k = ∏ j ∈ Finset.Icc (r + 1) k, (j : ℝ) ^ r / ((j : ℝ) ^ r - 1) := by
  simp only [piProd]

theorem piProd_def :
    piProd = fun r k : ℕ ↦ ∏ j ∈ Finset.Icc (r + 1) k, (j : ℝ) ^ r / ((j : ℝ) ^ r - 1) := by
  ext r k
  exact piProd_apply r k

/-- The Bukh–Zhou general `r`-twin asymptotic lower bound coefficient
`((2r - 1)⁻¹) ^ (1 + C(2r - 1, r)⁻¹) * k ^ C(2r - 1, r)⁻¹`. -/
noncomputable def bukhZhouGeneralBound (r k : ℕ) : ℝ :=
  ((2 * (r : ℝ) - 1)⁻¹) ^ (1 + ((Nat.choose (2 * r - 1) r : ℝ)⁻¹)) *
    (k : ℝ) ^ ((Nat.choose (2 * r - 1) r : ℝ)⁻¹)

@[simp]
theorem bukhZhouGeneralBound_apply (r k : ℕ) :
    bukhZhouGeneralBound r k =
      ((2 * (r : ℝ) - 1)⁻¹) ^ (1 + ((Nat.choose (2 * r - 1) r : ℝ)⁻¹)) *
        (k : ℝ) ^ ((Nat.choose (2 * r - 1) r : ℝ)⁻¹) := by
  simp only [bukhZhouGeneralBound]

theorem bukhZhouGeneralBound_def :
    bukhZhouGeneralBound = fun r k : ℕ ↦
      ((2 * (r : ℝ) - 1)⁻¹) ^ (1 + ((Nat.choose (2 * r - 1) r : ℝ)⁻¹)) *
        (k : ℝ) ^ ((Nat.choose (2 * r - 1) r : ℝ)⁻¹) := by
  ext r k
  exact bukhZhouGeneralBound_apply r k

private lemma bukhZhouGeneralBound_eq {r k : ℕ} (hr : 1 ≤ r) :
    bukhZhouGeneralBound r k =
      (2 * (r : ℝ) - 1)⁻¹ *
        ((k : ℝ) / (2 * (r : ℝ) - 1)) ^ ((Nat.choose (2 * r - 1) r : ℝ)⁻¹) := by
  have hb : 0 < 2 * (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [bukhZhouGeneralBound_apply, Real.rpow_add (inv_pos.mpr hb), Real.rpow_one, mul_assoc,
    ← Real.mul_rpow (inv_nonneg.mpr hb.le) (Nat.cast_nonneg k), div_eq_inv_mul]

private lemma bukhZhouGeneralBound_interval {r k c : ℕ} (hr : 1 ≤ r)
    (hc : Nat.choose (2 * r - 1) r = c) (hc_pos : 0 < c) (lo hi : ℝ)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : ((2 * (r : ℝ) - 1) * lo) ^ c < (k : ℝ) / (2 * (r : ℝ) - 1))
    (hhi : (k : ℝ) / (2 * (r : ℝ) - 1) < ((2 * (r : ℝ) - 1) * hi) ^ c) :
    lo < bukhZhouGeneralBound r k ∧ bukhZhouGeneralBound r k < hi := by
  have hb : 0 < 2 * (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [bukhZhouGeneralBound_eq hr, hc]
  have hquot : 0 ≤ (k : ℝ) / (2 * (r : ℝ) - 1) := by positivity
  have h1 : (2 * (r : ℝ) - 1) * lo <
      ((k : ℝ) / (2 * (r : ℝ) - 1)) ^ ((c : ℝ)⁻¹) :=
    (lt_rpow_inv_natCast_iff (mul_nonneg hb.le hlo0) hquot hc_pos).mpr hlo
  have h2 : ((k : ℝ) / (2 * (r : ℝ) - 1)) ^ ((c : ℝ)⁻¹) <
      (2 * (r : ℝ) - 1) * hi :=
    (rpow_inv_natCast_lt_iff hquot (mul_nonneg hb.le hhi0) hc_pos).mpr hhi
  constructor
  · exact (lt_inv_mul_iff₀ hb).mpr h1
  · exact (inv_mul_lt_iff₀ hb).mpr h2

private lemma choose_5_3 : Nat.choose (2 * 3 - 1) 3 = 10 := by decide
private lemma choose_7_4 : Nat.choose (2 * 4 - 1) 4 = 35 := by decide

/-- Enclosure for `bukhZhouGeneralBound 3 4` near `0.196`. -/
theorem bukhZhouGeneralBound_3_4_bounds :
    0.195 < bukhZhouGeneralBound 3 4 ∧ bukhZhouGeneralBound 3 4 < 0.196 := by
  refine bukhZhouGeneralBound_interval (by decide) choose_5_3 (by decide) 0.195 0.196
    (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

/-- Enclosure for `bukhZhouGeneralBound 3 10` near `0.214`. -/
theorem bukhZhouGeneralBound_3_10_bounds :
    0.214 < bukhZhouGeneralBound 3 10 ∧ bukhZhouGeneralBound 3 10 < 0.215 := by
  refine bukhZhouGeneralBound_interval (by decide) choose_5_3 (by decide) 0.214 0.215
    (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

/-- Case-1 erratum disproof at `(r, k) = (3, 100)`: the Bukh–Zhou bound lies in
`(0.2695, 0.2705)` (in particular `< 0.27`), refuting the printed `1.036`. -/
theorem erratum_table_r_k_3_100 :
    0.2695 < bukhZhouGeneralBound 3 100 ∧ bukhZhouGeneralBound 3 100 < 0.2705 := by
  refine bukhZhouGeneralBound_interval (by decide) choose_5_3 (by decide) 0.2695 0.2705
    (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

/-- Sharp upper bound `bukhZhouGeneralBound 3 100 < 0.27` for the `(3, 100)` disproof. -/
theorem bukhZhouGeneralBound_3_100_lt : bukhZhouGeneralBound 3 100 < 0.27 :=
  (bukhZhouGeneralBound_interval (by decide) choose_5_3 (by decide) 0.2695 0.27
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

/-- Enclosure for `bukhZhouGeneralBound 3 1000` near `0.340`. -/
theorem bukhZhouGeneralBound_3_1000_bounds :
    0.3395 < bukhZhouGeneralBound 3 1000 ∧ bukhZhouGeneralBound 3 1000 < 0.3405 := by
  refine bukhZhouGeneralBound_interval (by decide) choose_5_3 (by decide) 0.3395 0.3405
    (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

/-- Enclosure for `bukhZhouGeneralBound 3 (10 ^ 10)` near `1.703`. -/
theorem bukhZhouGeneralBound_3_10p10_bounds :
    1.7025 < bukhZhouGeneralBound 3 (10 ^ 10) ∧
    bukhZhouGeneralBound 3 (10 ^ 10) < 1.7035 := by
  refine bukhZhouGeneralBound_interval (by decide) choose_5_3 (by decide) 1.7025 1.7035
    (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

/-- Enclosure for `bukhZhouGeneralBound 4 (10 ^ 10)` near `0.261`. -/
theorem bukhZhouGeneralBound_4_10p10_bounds :
    0.2605 < bukhZhouGeneralBound 4 (10 ^ 10) ∧
    bukhZhouGeneralBound 4 (10 ^ 10) < 0.2615 := by
  refine bukhZhouGeneralBound_interval (by decide) choose_7_4 (by decide) 0.2605 0.2615
    (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

/-- Enclosure for `bukhZhouGeneralBound 4 (10 ^ 40)` near `1.878`. -/
theorem bukhZhouGeneralBound_4_10p40_bounds :
    1.8775 < bukhZhouGeneralBound 4 (10 ^ 40) ∧
    bukhZhouGeneralBound 4 (10 ^ 40) < 1.8785 := by
  refine bukhZhouGeneralBound_interval (by decide) choose_7_4 (by decide) 1.8775 1.8785
    (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

private lemma ico_succ_right_eq_icc (a b : ℕ) :
    Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x
  simp

private lemma piProd_split {r M K : ℕ} (hr : r ≤ M) (hMK : M ≤ K) :
    piProd r K =
      piProd r M * ∏ j ∈ Finset.Icc (M + 1) K, (j : ℝ) ^ r / ((j : ℝ) ^ r - 1) := by
  simp only [piProd_apply, ← ico_succ_right_eq_icc]
  exact (Finset.prod_Ico_consecutive (fun j ↦ (j : ℝ) ^ r / ((j : ℝ) ^ r - 1))
    (by omega) (by omega)).symm

private lemma piProd_factor_ge_one {r j : ℕ} (hr : 1 ≤ r) (hj : 2 ≤ j) :
    1 ≤ (j : ℝ) ^ r / ((j : ℝ) ^ r - 1) := by
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjr : (2 : ℝ) ≤ (j : ℝ) ^ r := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (j : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hj2 1
      _ ≤ (j : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hr
  have hden : 0 < (j : ℝ) ^ r - 1 := by linarith
  rw [le_div_iff₀ hden]
  linarith

private lemma prod_Icc_ge_one (a b : ℕ) (f : ℕ → ℝ) (hf : ∀ j ∈ Finset.Icc a b, 1 ≤ f j) :
    1 ≤ ∏ j ∈ Finset.Icc a b, f j := by
  induction b with
  | zero =>
    rcases a with _ | a
    · simp only [Finset.Icc_self, Finset.prod_singleton]
      exact hf 0 (by simp)
    · simp
  | succ b ih =>
    rcases lt_or_ge (b + 1) a with h | h
    · simp [Finset.Icc_eq_empty_of_lt h]
    · rw [Finset.prod_Icc_succ_top h]
      exact one_le_mul_of_one_le_of_one_le
        (ih fun j hj ↦ hf j (Finset.Icc_subset_Icc_right (Nat.le_succ b) hj))
        (hf (b + 1) (Finset.mem_Icc.mpr ⟨h, le_rfl⟩))

private lemma piProd_mono_ge {r M K : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) (hMK : M ≤ K) :
    piProd r M ≤ piProd r K := by
  rw [piProd_split hrM hMK]
  have hpre : 0 ≤ piProd r M := by
    rw [piProd_apply]
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have hj2 : 2 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    linarith [piProd_factor_ge_one hr hj2]
  have htail : 1 ≤ ∏ j ∈ Finset.Icc (M + 1) K, (j : ℝ) ^ r / ((j : ℝ) ^ r - 1) := by
    refine prod_Icc_ge_one (M + 1) K _ fun j hj ↦ ?_
    have hj2 : 2 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    exact piProd_factor_ge_one hr hj2
  exact le_mul_of_one_le_right hpre htail

private lemma sum_Ico_sub_succ (g : ℕ → ℝ) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → ∑ j ∈ Finset.Ico a b, (g j - g (j + 1)) = g a - g b
  | 0, h => by
    have ha : a = 0 := by omega
    subst ha
    simp
  | b + 1, h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), sum_Ico_sub_succ g a b (by omega)]
      ring

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h2
  exact (le_inv_comm₀ h1 (Real.exp_pos x)).mp h2

private lemma prod_Ico_le_prod (a : ℕ) (f g : ℕ → ℝ) :
    ∀ b : ℕ, (∀ j ∈ Finset.Ico a b, 0 ≤ f j ∧ f j ≤ g j) →
      ∏ j ∈ Finset.Ico a b, f j ≤ ∏ j ∈ Finset.Ico a b, g j
  | 0, _ => by simp
  | b + 1, h => by
    rcases le_or_gt (b + 1) a with hab | hab
    · simp [Finset.Ico_eq_empty_of_le hab]
    · have hab' : a ≤ b := by omega
      rw [Finset.prod_Ico_succ_top hab', Finset.prod_Ico_succ_top hab']
      have hb := h b (Finset.mem_Ico.mpr ⟨hab', Nat.lt_succ_self b⟩)
      have hpre_nonneg : 0 ≤ ∏ j ∈ Finset.Ico a b, f j :=
        Finset.prod_nonneg fun j hj ↦ (h j (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩)).1
      have ih := prod_Ico_le_prod a f g b fun j hj ↦ h j (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩)
      exact mul_le_mul ih hb.2 hb.1 (le_trans hpre_nonneg ih)

private lemma piProd_tail_le_exp {r M K : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) :
    ∏ j ∈ Finset.Icc (M + 1) K, (j : ℝ) ^ r / ((j : ℝ) ^ r - 1) ≤
      Real.exp (∑ j ∈ Finset.Ico (M + 1) (K + 1), 1 / ((j : ℝ) ^ r - 1)) := by
  rw [← ico_succ_right_eq_icc, Real.exp_sum]
  refine prod_Ico_le_prod (M + 1) _ _ (K + 1) fun j hj ↦ ?_
  have hj2 : 2 ≤ j := by
    have := (Finset.mem_Ico.mp hj).1
    omega
  have hjr : (2 : ℝ) ≤ (j : ℝ) ^ r := by
    have hjr2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (j : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hjr2 1
      _ ≤ (j : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hr
  have hden : ((j : ℝ) ^ r - 1) ≠ 0 := by linarith
  have hge1 : 1 ≤ (j : ℝ) ^ r / ((j : ℝ) ^ r - 1) := piProd_factor_ge_one hr hj2
  have heq : (j : ℝ) ^ r / ((j : ℝ) ^ r - 1) = 1 / ((j : ℝ) ^ r - 1) + 1 := by
    field_simp [hden]; ring
  refine ⟨by linarith, ?_⟩
  rw [heq]
  exact Real.add_one_le_exp _

private def piProdNumDen (r a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let p := piProdNumDen r a n
    (p.1 * (a + n) ^ r, p.2 * ((a + n) ^ r - 1))

private lemma piProdNumDen_den_pos {r a : ℕ} (hr : 1 ≤ r) (ha : 2 ≤ a) :
    ∀ n : ℕ, 0 < (piProdNumDen r a n).2
  | 0 => by simp [piProdNumDen]
  | n + 1 => by
    have ih := piProdNumDen_den_pos hr ha n
    have h2 : 2 ≤ a + n := by omega
    have hpow : 2 ≤ (a + n) ^ r :=
      le_trans h2 (Nat.le_self_pow (by omega) (a + n))
    simp only [piProdNumDen]
    exact Nat.mul_pos ih (by omega)

private lemma piProd_eq_num_div_den {r : ℕ} (hr : 1 ≤ r) :
    ∀ n : ℕ, piProd r (r + n) =
      ((piProdNumDen r (r + 1) n).1 : ℝ) / ((piProdNumDen r (r + 1) n).2 : ℝ)
  | 0 => by simp [piProd_apply, piProdNumDen]
  | n + 1 => by
    have hle : r + 1 ≤ r + n + 1 := by omega
    rw [piProd_apply, ← Nat.add_assoc, Finset.prod_Icc_succ_top hle]
    have ih := piProd_eq_num_div_den hr n
    rw [piProd_apply] at ih
    rw [ih]
    simp only [piProdNumDen]
    have hge : 1 ≤ (r + 1 + n) ^ r := Nat.one_le_pow r (r + 1 + n) (by omega)
    have hadd : r + n + 1 = r + 1 + n := by omega
    rw [hadd]
    push_cast [hge]
    rw [div_mul_div_comm]

/-- Exact rational identity and enclosure for `piProd 3 4`. -/
theorem piProd_3_4_bounds :
    piProd 3 4 = 64 / 63 ∧ 1.0155 < piProd 3 4 ∧ piProd 3 4 < 1.0165 := by
  have heq : piProd 3 4 = 64 / 63 := by
    rw [piProd_apply]
    norm_num
  refine ⟨heq, ?_, ?_⟩ <;> linarith

/-- Enclosure for `piProd 3 10`. -/
theorem piProd_3_10_bounds : 1.036 < piProd 3 10 ∧ piProd 3 10 < 1.0365 := by
  have heq := piProd_eq_num_div_den (r := 3) (by decide) 7
  have hden : 0 < (piProdNumDen 3 4 7).2 := piProdNumDen_den_pos (by decide) (by decide) 7
  have hdenR : (0 : ℝ) < ((piProdNumDen 3 4 7).2 : ℝ) := by exact_mod_cast hden
  have hloN : 1036 * (piProdNumDen 3 4 7).2 < 1000 * (piProdNumDen 3 4 7).1 := by decide
  have hhiN : 10000 * (piProdNumDen 3 4 7).1 < 10365 * (piProdNumDen 3 4 7).2 := by decide
  have hloR : (1036 : ℝ) * ((piProdNumDen 3 4 7).2 : ℝ) <
      (1000 : ℝ) * ((piProdNumDen 3 4 7).1 : ℝ) := by exact_mod_cast hloN
  have hhiR : (10000 : ℝ) * ((piProdNumDen 3 4 7).1 : ℝ) <
      (10365 : ℝ) * ((piProdNumDen 3 4 7).2 : ℝ) := by exact_mod_cast hhiN
  change piProd 3 (3 + 7) = _ at heq
  rw [heq]
  constructor
  · rw [lt_div_iff₀ hdenR]; linarith
  · rw [div_lt_iff₀ hdenR]; linarith

/-- Uniform enclosure for `piProd 3 K` whenever `32 ≤ K`. -/
theorem piProd_3_ge_32_bounds {K : ℕ} (hK : 32 ≤ K) :
    1.0405 < piProd 3 K ∧ piProd 3 K < 1.0415 := by
  have heq := piProd_eq_num_div_den (r := 3) (by decide) 29
  have hden : 0 < (piProdNumDen 3 4 29).2 := piProdNumDen_den_pos (by decide) (by decide) 29
  have hdenR : (0 : ℝ) < ((piProdNumDen 3 4 29).2 : ℝ) := by exact_mod_cast hden
  have hloN : 10405 * (piProdNumDen 3 4 29).2 < 10000 * (piProdNumDen 3 4 29).1 := by decide
  have hhiN : 10000 * 1984 * (piProdNumDen 3 4 29).1 <
      10415 * 1983 * (piProdNumDen 3 4 29).2 := by decide
  have hloR : (10405 : ℝ) * ((piProdNumDen 3 4 29).2 : ℝ) <
      (10000 : ℝ) * ((piProdNumDen 3 4 29).1 : ℝ) := by exact_mod_cast hloN
  have hhiR : (10000 : ℝ) * 1984 * ((piProdNumDen 3 4 29).1 : ℝ) <
      (10415 : ℝ) * 1983 * ((piProdNumDen 3 4 29).2 : ℝ) := by exact_mod_cast hhiN
  change piProd 3 32 = _ at heq
  have hlo : 1.0405 < piProd 3 K := by
    have h1 : (1.0405 : ℝ) < piProd 3 32 := by
      rw [heq, lt_div_iff₀ hdenR]; linarith
    exact lt_of_lt_of_le h1 (piProd_mono_ge (by decide) (by decide) hK)
  have htail_sum :
      ∑ j ∈ Finset.Ico 33 (K + 1), 1 / ((j : ℝ) ^ 3 - 1) ≤ (1 : ℝ) / 1984 := by
    let g : ℕ → ℝ := fun j ↦ 1 / (2 * ((j : ℝ) - 2) * ((j : ℝ) - 1))
    have hterm : ∀ j ∈ Finset.Ico 33 (K + 1),
        1 / ((j : ℝ) ^ 3 - 1) ≤ g j - g (j + 1) := by
      intro j hj
      have hj33 : 33 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjr : (33 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj33
      have hjm2 : (j : ℝ) - 2 ≠ 0 := by linarith
      have hjm1 : (j : ℝ) - 1 ≠ 0 := by linarith
      have hjne : (j : ℝ) ≠ 0 := by linarith
      have hdiff : g j - g (j + 1) =
          1 / (((j : ℝ) - 2) * ((j : ℝ) - 1) * (j : ℝ)) := by
        dsimp [g]
        push_cast
        have hsub : ((j : ℝ) + 1 - 2) = (j : ℝ) - 1 := by ring
        have hsub2 : ((j : ℝ) + 1 - 1) = (j : ℝ) := by ring
        rw [hsub, hsub2]
        field_simp
        ring
      rw [hdiff]
      have hden_pos : 0 < ((j : ℝ) - 2) * ((j : ℝ) - 1) * (j : ℝ) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      refine one_div_le_one_div_of_le hden_pos ?_
      nlinarith
    have hsum1 : ∑ j ∈ Finset.Ico 33 (K + 1), 1 / ((j : ℝ) ^ 3 - 1) ≤
        ∑ j ∈ Finset.Ico 33 (K + 1), (g j - g (j + 1)) := Finset.sum_le_sum hterm
    rw [sum_Ico_sub_succ g 33 (K + 1) (by omega)] at hsum1
    have hgK : 0 ≤ g (K + 1) := by
      dsimp [g]
      have hK32 : (32 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have h1 : 0 < ((K : ℝ) + 1) - 2 := by linarith
      have h2 : 0 < ((K : ℝ) + 1) - 1 := by linarith
      push_cast
      positivity
    have hg33 : g 33 = (1 : ℝ) / 1984 := by dsimp [g]; norm_num
    linarith
  have hhi : piProd 3 K < 1.0415 := by
    rw [piProd_split (by decide) hK]
    have hpre : 0 ≤ piProd 3 32 := by rw [heq]; positivity
    have htail_exp :
        ∏ j ∈ Finset.Icc 33 K, (j : ℝ) ^ 3 / ((j : ℝ) ^ 3 - 1) ≤
          (1984 : ℝ) / 1983 := by
      have h1 := piProd_tail_le_exp (r := 3) (M := 32) (K := K) (by decide) (by decide)
      have h2 : Real.exp (∑ j ∈ Finset.Ico 33 (K + 1), 1 / ((j : ℝ) ^ 3 - 1)) ≤
          Real.exp ((1 : ℝ) / 1984) := Real.exp_le_exp.mpr htail_sum
      have h3 : Real.exp ((1 : ℝ) / 1984) ≤ (1 - (1 : ℝ) / 1984)⁻¹ :=
        exp_le_inv_one_sub (by norm_num)
      have h4 : (1 - (1 : ℝ) / 1984)⁻¹ = (1984 : ℝ) / 1983 := by norm_num
      linarith
    have hmul : piProd 3 32 * ((1984 : ℝ) / 1983) < 1.0415 := by
      rw [heq]
      rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htail_exp hpre) hmul
  exact ⟨hlo, hhi⟩

/-- Uniform enclosure for `piProd 4 K` whenever `20 ≤ K`. -/
theorem piProd_4_ge_20_bounds {K : ℕ} (hK : 20 ≤ K) :
    1.0035 < piProd 4 K ∧ piProd 4 K < 1.0036 := by
  have heq := piProd_eq_num_div_den (r := 4) (by decide) 16
  have hden : 0 < (piProdNumDen 4 5 16).2 := piProdNumDen_den_pos (by decide) (by decide) 16
  have hdenR : (0 : ℝ) < ((piProdNumDen 4 5 16).2 : ℝ) := by exact_mod_cast hden
  have hloN : 10035 * (piProdNumDen 4 5 16).2 < 10000 * (piProdNumDen 4 5 16).1 := by decide
  have hhiN : 10000 * 20520 * (piProdNumDen 4 5 16).1 <
      10036 * 20519 * (piProdNumDen 4 5 16).2 := by decide
  have hloR : (10035 : ℝ) * ((piProdNumDen 4 5 16).2 : ℝ) <
      (10000 : ℝ) * ((piProdNumDen 4 5 16).1 : ℝ) := by exact_mod_cast hloN
  have hhiR : (10000 : ℝ) * 20520 * ((piProdNumDen 4 5 16).1 : ℝ) <
      (10036 : ℝ) * 20519 * ((piProdNumDen 4 5 16).2 : ℝ) := by exact_mod_cast hhiN
  change piProd 4 20 = _ at heq
  have hlo : 1.0035 < piProd 4 K := by
    have h1 : (1.0035 : ℝ) < piProd 4 20 := by
      rw [heq, lt_div_iff₀ hdenR]; linarith
    exact lt_of_lt_of_le h1 (piProd_mono_ge (by decide) (by decide) hK)
  have htail_sum :
      ∑ j ∈ Finset.Ico 21 (K + 1), 1 / ((j : ℝ) ^ 4 - 1) ≤ (1 : ℝ) / 20520 := by
    let g : ℕ → ℝ := fun j ↦
      1 / (3 * ((j : ℝ) - 3) * ((j : ℝ) - 2) * ((j : ℝ) - 1))
    have hterm : ∀ j ∈ Finset.Ico 21 (K + 1),
        1 / ((j : ℝ) ^ 4 - 1) ≤ g j - g (j + 1) := by
      intro j hj
      have hj21 : 21 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjr : (21 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj21
      have h3 : (j : ℝ) - 3 ≠ 0 := by linarith
      have h2 : (j : ℝ) - 2 ≠ 0 := by linarith
      have h1 : (j : ℝ) - 1 ≠ 0 := by linarith
      have h0 : (j : ℝ) ≠ 0 := by linarith
      have hdiff : g j - g (j + 1) =
          1 / (((j : ℝ) - 3) * ((j : ℝ) - 2) * ((j : ℝ) - 1) * (j : ℝ)) := by
        dsimp [g]
        push_cast
        have ha : ((j : ℝ) + 1 - 3) = (j : ℝ) - 2 := by ring
        have hb : ((j : ℝ) + 1 - 2) = (j : ℝ) - 1 := by ring
        have hc : ((j : ℝ) + 1 - 1) = (j : ℝ) := by ring
        rw [ha, hb, hc]
        field_simp
        ring
      rw [hdiff]
      have hden_pos :
          0 < ((j : ℝ) - 3) * ((j : ℝ) - 2) * ((j : ℝ) - 1) * (j : ℝ) :=
        mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
      refine one_div_le_one_div_of_le hden_pos ?_
      have hquad : 0 ≤ 6 * (j : ℝ) ^ 2 - 11 * (j : ℝ) + 6 := by nlinarith
      have hcub : 0 ≤ (6 * (j : ℝ) ^ 2 - 11 * (j : ℝ) + 6) * (j : ℝ) - 1 := by
        nlinarith
      nlinarith
    have hsum1 : ∑ j ∈ Finset.Ico 21 (K + 1), 1 / ((j : ℝ) ^ 4 - 1) ≤
        ∑ j ∈ Finset.Ico 21 (K + 1), (g j - g (j + 1)) := Finset.sum_le_sum hterm
    rw [sum_Ico_sub_succ g 21 (K + 1) (by omega)] at hsum1
    have hgK : 0 ≤ g (K + 1) := by
      dsimp [g]
      have hK20 : (20 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have h1 : 0 < ((K : ℝ) + 1) - 3 := by linarith
      have h2 : 0 < ((K : ℝ) + 1) - 2 := by linarith
      have h3 : 0 < ((K : ℝ) + 1) - 1 := by linarith
      push_cast
      positivity
    have hg21 : g 21 = (1 : ℝ) / 20520 := by dsimp [g]; norm_num
    linarith
  have hhi : piProd 4 K < 1.0036 := by
    rw [piProd_split (by decide) hK]
    have hpre : 0 ≤ piProd 4 20 := by rw [heq]; positivity
    have htail_exp :
        ∏ j ∈ Finset.Icc 21 K, (j : ℝ) ^ 4 / ((j : ℝ) ^ 4 - 1) ≤
          (20520 : ℝ) / 20519 := by
      have h1 := piProd_tail_le_exp (r := 4) (M := 20) (K := K) (by decide) (by decide)
      have h2 : Real.exp (∑ j ∈ Finset.Ico 21 (K + 1), 1 / ((j : ℝ) ^ 4 - 1)) ≤
          Real.exp ((1 : ℝ) / 20520) := Real.exp_le_exp.mpr htail_sum
      have h3 : Real.exp ((1 : ℝ) / 20520) ≤ (1 - (1 : ℝ) / 20520)⁻¹ :=
        exp_le_inv_one_sub (by norm_num)
      have h4 : (1 - (1 : ℝ) / 20520)⁻¹ = (20520 : ℝ) / 20519 := by norm_num
      linarith
    have hmul : piProd 4 20 * ((20520 : ℝ) / 20519) < 1.0036 := by
      rw [heq]
      rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htail_exp hpre) hmul
  exact ⟨hlo, hhi⟩

/-- Enclosure for `piProd 3 100`. -/
theorem piProd_3_100_bounds : 1.0405 < piProd 3 100 ∧ piProd 3 100 < 1.0415 :=
  piProd_3_ge_32_bounds (by decide)

/-- Enclosure for `piProd 3 1000`. -/
theorem piProd_3_1000_bounds : 1.0405 < piProd 3 1000 ∧ piProd 3 1000 < 1.0415 :=
  piProd_3_ge_32_bounds (by decide)

/-- Enclosure for `piProd 3 (10 ^ 10)`. -/
theorem piProd_3_10p10_bounds :
    1.0405 < piProd 3 (10 ^ 10) ∧ piProd 3 (10 ^ 10) < 1.0415 :=
  piProd_3_ge_32_bounds (by norm_num)

/-- Enclosure for `piProd 4 (10 ^ 10)`. -/
theorem piProd_4_10p10_bounds :
    1.0035 < piProd 4 (10 ^ 10) ∧ piProd 4 (10 ^ 10) < 1.0036 :=
  piProd_4_ge_20_bounds (by norm_num)

/-- Enclosure for `piProd 4 (10 ^ 40)`. -/
theorem piProd_4_10p40_bounds :
    1.0035 < piProd 4 (10 ^ 40) ∧ piProd 4 (10 ^ 40) < 1.0036 :=
  piProd_4_ge_20_bounds (by norm_num)

end Table2

/-! ### 3. Case-1 Errata Counterexamples and Repaired Count-Shifting Identity -/

section Errata

/-- Concrete counterexample at `k = 2`, `κ = 1 / 4`, `p = 2` refuting the literal factor
`(1 + (1 - k) * p)` in the partial geometric sum formula; the sharp formula with `(1 - κ)`
is proved in `sum_mul_pow_eq`. -/
theorem erratum_main_702_counterexample :
    ∑ s ∈ Finset.Icc (1 : ℕ) 2, (s : ℝ) * (1 / 4 : ℝ) ^ s ≠
      (1 / 4 : ℝ) / (1 - 1 / 4) ^ 2 -
        (1 + (1 - 2) * (2 : ℝ)) * (1 / 4) ^ 3 / (1 - 1 / 4) ^ 2 := by
  norm_num [Finset.sum_Icc_succ_top]

/-- Verification of the sharp partial geometric sum `sum_mul_pow_eq` at `κ = 1 / 4`, `p = 2`. -/
theorem main_702_repaired_at_quarter :
    ∑ s ∈ Finset.Icc (1 : ℕ) 2, (s : ℝ) * (1 / 4 : ℝ) ^ s =
      (1 / 4 : ℝ) / (1 - 1 / 4) ^ 2 -
        (1 + (1 - (1 / 4 : ℝ)) * (2 : ℝ)) * (1 / 4) ^ 3 / (1 - 1 / 4) ^ 2 :=
  sum_mul_pow_eq (by norm_num) 2

/-- Sharp count-shifting identity for `1 ≤ j ≤ k`: defining `n_j = ∑ i : Fin j, M i` and
`w^(j)_i = w i + (1 / j) * ∑ q ∈ [j, k), w q`, we have `M i = n_j / j + w^(j)_i` and
`∑ i : Fin j, w^(j)_i = 0`. -/
theorem eq_3_3_count_shift_repaired {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (M : Fin k → ℕ) (w : Fin k → ℝ) (n : ℝ)
    (hM : ∀ i : Fin k, (M i : ℝ) = n / k + w i)
    (hw : ∑ i : Fin k, w i = 0) :
    let n_j : ℝ := ∑ i : Fin j, (M ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩ : ℝ)
    let w_j : Fin j → ℝ := fun i ↦
      w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩ +
        (1 / (j : ℝ)) *
          ∑ q ∈ (Finset.Ico j k).attach, w ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩
    (∀ i : Fin j, (M ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩ : ℝ) = n_j / j + w_j i) ∧
    (∑ i : Fin j, w_j i = 0) := by
  intro n_j w_j
  let wExt : ℕ → ℝ := fun q ↦ if hq : q < k then w ⟨q, hq⟩ else 0
  have hsum_k : ∑ q ∈ Finset.Ico 0 k, wExt q = ∑ i : Fin k, w i := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range wExt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [wExt, i.isLt]
  have hsum_j : ∑ q ∈ Finset.Ico 0 j, wExt q =
      ∑ i : Fin j, w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩ := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range wExt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hik : i.val < k := lt_of_lt_of_le i.isLt hjk
    simp [wExt, hik]
  have hsum_tail : ∑ q ∈ Finset.Ico j k, wExt q =
      ∑ q ∈ (Finset.Ico j k).attach, w ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩ := by
    rw [← Finset.sum_attach (Finset.Ico j k) wExt]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hqk : q.1 < k := (Finset.mem_Ico.mp q.2).2
    simp [wExt, hqk]
  have hsplit : ∑ q ∈ Finset.Ico 0 j, wExt q + ∑ q ∈ Finset.Ico j k, wExt q =
      ∑ q ∈ Finset.Ico 0 k, wExt q :=
    Finset.sum_Ico_consecutive wExt (Nat.zero_le j) hjk
  have hzero : (∑ i : Fin j, w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩) +
      (∑ q ∈ (Finset.Ico j k).attach, w ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩) = 0 := by
    linarith [hsum_k, hsum_j, hsum_tail, hsplit, hw]
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnj : n_j = (j : ℝ) * (n / k) +
      ∑ i : Fin j, w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩ := by
    dsimp [n_j]
    simp_rw [hM, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  constructor
  · intro i
    dsimp [w_j]
    rw [hM, hnj]
    have htail : ∑ q ∈ (Finset.Ico j k).attach, w ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩ =
        -(∑ i : Fin j, w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩) := by linarith
    rw [htail]
    field_simp [hj_ne]
    ring
  · dsimp [w_j]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hj_ne]
    linarith

/-- Concrete counterexample (`k = 4`, `j = 3`, `M = ![100, 100, 100, 100]`) refuting the
literal unadjusted denominator `k` in `n_j / k + w^(j)_i`: `n_3 / 4 + w^(3)_0 = 75 ≠ 100`. -/
theorem erratum_eq_3_3_counterexample :
    let M : Fin 4 → ℕ := ![100, 100, 100, 100]
    let w : Fin 4 → ℝ := 0
    let n_3 : ℝ := ∑ i : Fin 3, (M ⟨i.val, by omega⟩ : ℝ)
    let w_3 : Fin 3 → ℝ := fun i ↦
      w ⟨i.val, by omega⟩ +
        (1 / (3 : ℝ)) *
          ∑ q ∈ (Finset.Ico 3 4).attach, w ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩
    (∀ i : Fin 4, (M i : ℝ) = (400 : ℝ) / 4 + w i) ∧
    (∑ i : Fin 4, w i = 0) ∧
    n_3 / (4 : ℝ) + w_3 0 ≠ (M 0 : ℝ) := by
  intro M w n_3 w_3
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [M, w]
  · simp [w]
  · have hn3 : n_3 = 300 := by
      dsimp [n_3]
      rw [Fin.sum_univ_three]
      norm_num [M]
    have hw3 : w_3 0 = 0 := by
      dsimp [w_3]
      simp [w]
    rw [hn3, hw3]
    norm_num [M]

end Errata

/-! ### 4. Iterated Boosting Product Evaluation -/

section SimplerProd

/-- Exact rational evaluation and `(1.337, 1.338)` enclosure of `∏_{j=3}^{10} (1 + 1 / j^2)`. -/
theorem simpler_iter_prod_eq_and_gt :
    ∏ j ∈ Finset.Icc (3 : ℕ) 10, (1 + 1 / (j : ℝ) ^ 2) = (440192441 : ℝ) / 329204736 ∧
    1.337 < ∏ j ∈ Finset.Icc (3 : ℕ) 10, (1 + 1 / (j : ℝ) ^ 2) ∧
    ∏ j ∈ Finset.Icc (3 : ℕ) 10, (1 + 1 / (j : ℝ) ^ 2) < 1.338 := by
  have heq : ∏ j ∈ Finset.Icc (3 : ℕ) 10, (1 + 1 / (j : ℝ) ^ 2) =
      (440192441 : ℝ) / 329204736 := by
    have hset : Finset.Icc (3 : ℕ) 10 = {3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hset]
    norm_num
  refine ⟨heq, ?_, ?_⟩ <;> rw [heq] <;> norm_num

end SimplerProd

/-! ### 5. Shuffle Squares, Squares, and Explicit Words -/

section WordExamples

/-- A word `w : Fin n → α` contains a shuffle square of half-length `len` if there is a
contiguous segment `[start, start + 2 * len)` inside `Fin n` partitioned into two disjoint
order-preserving twins `e₁, e₂ : Fin len ↪o Fin n` with `w ∘ e₁ = w ∘ e₂`. -/
def IsShuffleSquare {α : Type*} {n : ℕ} (w : Fin n → α) (len : ℕ) : Prop :=
  ∃ (start : ℕ) (e₁ e₂ : Fin len ↪o Fin n),
    start + 2 * len ≤ n ∧
    Disjoint (Set.range e₁) (Set.range e₂) ∧
    Set.range e₁ ∪ Set.range e₂ =
      {x : Fin n | start ≤ x.val ∧ x.val < start + 2 * len} ∧
    (∀ i : Fin len, w (e₁ i) = w (e₂ i))

theorem isShuffleSquare_def {α : Type*} {n : ℕ} (w : Fin n → α) (len : ℕ) :
    IsShuffleSquare w len ↔
      ∃ (start : ℕ) (e₁ e₂ : Fin len ↪o Fin n),
        start + 2 * len ≤ n ∧
        Disjoint (Set.range e₁) (Set.range e₂) ∧
        Set.range e₁ ∪ Set.range e₂ =
          {x : Fin n | start ≤ x.val ∧ x.val < start + 2 * len} ∧
        (∀ i : Fin len, w (e₁ i) = w (e₂ i)) :=
  Iff.rfl

/-- A word `w : Fin n → α` contains a square of half-length `len` if there is a starting index
`start` with `start + 2 * len ≤ n` such that `w (start + i) = w (start + len + i)` for all
`i : Fin len`. -/
def IsSquare {α : Type*} {n : ℕ} (w : Fin n → α) (len : ℕ) : Prop :=
  ∃ (start : ℕ) (h : start + 2 * len ≤ n),
    ∀ i : Fin len,
      w ⟨start + i.val, by have := i.isLt; omega⟩ =
        w ⟨start + len + i.val, by have := i.isLt; omega⟩

theorem isSquare_def {α : Type*} {n : ℕ} (w : Fin n → α) (len : ℕ) :
    IsSquare w len ↔
      ∃ (start : ℕ) (h : start + 2 * len ≤ n),
        ∀ i : Fin len,
          w ⟨start + i.val, by have := i.isLt; omega⟩ =
            w ⟨start + len + i.val, by have := i.isLt; omega⟩ :=
  Iff.rfl

/-- Every square of half-length `len` is in particular a shuffle square of half-length `len`. -/
theorem IsSquare.isShuffleSquare {α : Type*} {n len : ℕ} {w : Fin n → α}
    (h : IsSquare w len) : IsShuffleSquare w len := by
  obtain ⟨start, hbound, hagree⟩ := h
  let f₁ : Fin len → Fin n := fun i ↦ ⟨start + i.val, by have := i.isLt; omega⟩
  let f₂ : Fin len → Fin n := fun i ↦ ⟨start + len + i.val, by have := i.isLt; omega⟩
  let e₁ : Fin len ↪o Fin n := OrderEmbedding.ofStrictMono f₁ (fun i j hij ↦ by
    change start + i.val < start + j.val
    exact Nat.add_lt_add_left hij start)
  let e₂ : Fin len ↪o Fin n := OrderEmbedding.ofStrictMono f₂ (fun i j hij ↦ by
    change start + len + i.val < start + len + j.val
    exact Nat.add_lt_add_left hij (start + len))
  refine ⟨start, e₁, e₂, hbound, ?_, ?_, hagree⟩
  · rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    have hv : start + j.val + len = start + i.val := by
      have hval : (e₂ j).val = (e₁ i).val := congrArg Fin.val hj
      have h2 : (e₂ j).val = start + len + j.val := rfl
      have h1 : (e₁ i).val = start + i.val := rfl
      omega
    have hi := i.isLt
    omega
  · ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · have hi' : (e₁ i).val = start + i.val := rfl
        have hxi : x.val = start + i.val := (congrArg Fin.val hi).symm.trans hi'
        have hlt := i.isLt
        omega
      · have hj' : (e₂ j).val = start + len + j.val := rfl
        have hxj : x.val = start + len + j.val := (congrArg Fin.val hj).symm.trans hj'
        have hlt := j.isLt
        omega
    · rintro ⟨hx1, hx2⟩
      by_cases hlt : x.val < start + len
      · left
        refine ⟨⟨x.val - start, by omega⟩, Fin.ext ?_⟩
        change start + (x.val - start) = x.val
        omega
      · right
        refine ⟨⟨x.val - (start + len), by omega⟩, Fin.ext ?_⟩
        change start + len + (x.val - (start + len)) = x.val
        omega

/-- Every shuffle square of half-length `len` yields `2`-twins of length `len`. -/
theorem IsShuffleSquare.hasRTwins {α : Type*} {n len : ℕ} {w : Fin n → α}
    (h : IsShuffleSquare w len) : HasRTwins 2 len w := by
  obtain ⟨_, e₁, e₂, _, hdisj, _, hagree⟩ := h
  rw [hasRTwins_def]
  refine ⟨{
    emb := ![e₁, e₂]
    disjoint := fun a b hab ↦ ?_
    agree := fun a b i ↦ ?_
  }⟩
  · fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hab
  · fin_cases a <;> fin_cases b
    · rfl
    · exact hagree i
    · exact (hagree i).symm
    · rfl

/-- The 12-letter ternary word `a b c a c b a b c b a c` containing the shuffle square
`c a c b a b` (intertwining two copies of `c a b`) on positions `2..7`. -/
def sec5ShuffleWord : Fin 12 → Fin 3 :=
  ![0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2]

/-- `sec5ShuffleWord` contains a shuffle square of half-length `3` on indices `2..7`. -/
theorem sec5ShuffleWord_isShuffleSquare : IsShuffleSquare sec5ShuffleWord 3 := by
  let p₁ : Fin 3 → Fin 12 := ![2, 3, 5]
  let p₂ : Fin 3 → Fin 12 := ![4, 6, 7]
  have hm₁ : StrictMono p₁ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p₁]
  have hm₂ : StrictMono p₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p₂]
  let e₁ : Fin 3 ↪o Fin 12 := OrderEmbedding.ofStrictMono p₁ hm₁
  let e₂ : Fin 3 ↪o Fin 12 := OrderEmbedding.ofStrictMono p₂ hm₂
  refine ⟨2, e₁, e₂, by decide, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> simp_all [e₁, e₂, p₁, p₂]
  · ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, hj⟩)
      · fin_cases i <;> simp [e₁, p₁]
      · subst hj
        fin_cases j <;> simp [e₂, p₂]
    · rintro ⟨hx1, hx2⟩
      fin_cases x <;>
        first
        | (exfalso; revert hx1 hx2; decide)
        | (left; exact ⟨0, rfl⟩)
        | (left; exact ⟨1, rfl⟩)
        | (left; exact ⟨2, rfl⟩)
        | (right; exact ⟨0, rfl⟩)
        | (right; exact ⟨1, rfl⟩)
        | (right; exact ⟨2, rfl⟩)
  · intro i
    fin_cases i <;> simp [e₁, e₂, p₁, p₂, sec5ShuffleWord]

/-- `sec5ShuffleWord` has `2`-twins of length `3`. -/
theorem sec5ShuffleWord_hasRTwins : HasRTwins 2 3 sec5ShuffleWord :=
  sec5ShuffleWord_isShuffleSquare.hasRTwins

/-- The 12-letter ternary word `a b c a b c a b c b a c` containing the square `c a b c a b` on
positions `2..7`. -/
def sec5SquareWord : Fin 12 → Fin 3 :=
  ![0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 0, 2]

/-- `sec5SquareWord` contains a square of half-length `3` starting at position `2`. -/
theorem sec5SquareWord_isSquare : IsSquare sec5SquareWord 3 := by
  refine ⟨2, by decide, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- `sec5SquareWord` contains a shuffle square of half-length `3` and hence `2`-twins of
length `3`. -/
theorem sec5SquareWord_hasRTwins : HasRTwins 2 3 sec5SquareWord :=
  sec5SquareWord_isSquare.isShuffleSquare.hasRTwins

end WordExamples

end Papers.arxiv_2112_14197
