module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2105_03706.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Sym.Card

/-!
# Pairing Lower Bounds on Disjoint Multiset Pairs for `B_k[1]` Sets

This module formalizes both pairing lower bounds on `disjointMultisetPairs A ⌈k/2⌉ ⌊k/2⌋` for
`arXiv:2105.03706v2`: the `k^(5/3) ≤ |A|` bound and the sharper `k^(4/3) ≤ |A|` bound proved via
discrete convexity of falling factorials and elementary exponential-logarithmic inequalities.

## Main declarations

All declarations below live in `Papers.arxiv_2105_03706`:

* `rpow_five_thirds_sub_mul_le_card_disjointMultisetPairs`: pairing lower bound
  `(1 - k ^ (-(1 / 3))) * |A|^k / (⌈k/2⌉! ⌊k/2⌋!) ≤ (disjointMultisetPairs A ⌈k/2⌉ ⌊k/2⌋).card`
  when `10^12 ≤ k` and `k ^ (5 / 3) ≤ |A|`.
* `rpow_four_thirds_sub_mul_le_card_disjointMultisetPairs`: pairing lower bound
  `(1 - 150 * k ^ (-(1 / 3))) * |A|^k / (⌈k/2⌉! ⌊k/2⌋!) ≤
    (disjointMultisetPairs A ⌈k/2⌉ ⌊k/2⌋).card`
  when `10^12 ≤ k` and `k ^ (4 / 3) ≤ |A|`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_03706

/-! ### Pairing Lower Bound in the `k^(5/3) ≤ |A|` Regime -/

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hdx : 0 ≤ (d : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg x)
    calc 1 - ((d + 1 : ℕ) : ℝ) * x
        = (1 - (d : ℝ) * x) * (1 - x) - (d : ℝ) * x ^ 2 := by push_cast; ring
      _ ≤ (1 - (d : ℝ) * x) * (1 - x) := sub_le_self _ hdx
      _ ≤ (1 - x) ^ d * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (d + 1) := (pow_succ (1 - x) d).symm

private lemma descFactorial_add_sub_one_eq_prod (m p : ℕ) :
    ((m + p - 1).descFactorial p : ℝ) = ∏ j ∈ Finset.range p, ((m : ℝ) + (j : ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rw [← Finset.prod_range_reflect (fun j : ℕ ↦ (m : ℝ) + (j : ℝ)) p]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < p := Finset.mem_range.mp hj
  have heq : m + p - 1 - j = m + (p - 1 - j) := by omega
  rw [heq]; push_cast; rfl

private lemma pow_sub_mul_prod_range_le {m : ℝ} (hm : 0 ≤ m) {p q : ℕ} (hqp : q ≤ p) :
    m ^ (p - q) * ∏ j ∈ Finset.range q, (m + (j : ℝ)) ≤
      ∏ j ∈ Finset.range p, (m + (j : ℝ)) := by
  have hsplit : Finset.range p = Finset.range q ∪ Finset.Ico q p := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range q) (Finset.Ico q p) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
  rw [hsplit, Finset.prod_union hdisj, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have htail : m ^ (p - q) = ∏ _j ∈ Finset.Ico q p, m := by
    rw [Finset.prod_const, Nat.card_Ico]
  rw [htail]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hm) (fun _ _ ↦ by linarith)

/-- Pairing lower bound on `disjointMultisetPairs`: when `10^12 ≤ k` and `k^(5/3) ≤ |A|`,
`(1 - k^(-(1/3))) * (|A|^k / (((k + 1) / 2)! * (k / 2)!)) ≤
  (disjointMultisetPairs A ⌈k/2⌉ ⌊k/2⌋).card`. -/
theorem rpow_five_thirds_sub_mul_le_card_disjointMultisetPairs {k : ℕ} (hk : 10 ^ 12 ≤ k)
    {A : Finset ℤ} (hcard : (k : ℝ) ^ (5 / 3 : ℝ) ≤ (A.card : ℝ)) :
    (1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) *
        ((A.card : ℝ) ^ k / ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ)) ≤
      ((disjointMultisetPairs A ((k + 1) / 2) (k / 2)).card : ℝ) := by
  set p := (k + 1) / 2
  set q := k / 2
  set m := A.card
  have hpq_sum : p + q = k := ceil_half_add_floor_half k
  have hqp : q ≤ p := by omega
  have hp_sub_q : p - q ≤ 1 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge_k : k ≤ m := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ (5 / 3 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ) ≤ 5 / 3)
    exact_mod_cast h1.trans hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge := card_disjointMultisetPairs_ge_choose_mul_choose A p q
  have hmul_nat : p.factorial * q.factorial *
        ((m + p - 1).choose p * (m - p + q - 1).choose q) =
      (m + p - 1).descFactorial p * (m - p + q - 1).descFactorial q := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  have hdesc₁ := descFactorial_add_sub_one_eq_prod m p
  have hdesc₂ : ((m - p + q - 1).descFactorial q : ℝ) =
      ∏ j ∈ Finset.range q, ((m : ℝ) - (p : ℝ) + (q : ℝ) - 1 - (j : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j < q := Finset.mem_range.mp hj
    have : m - p + q - 1 - j + p + 1 + j = m + q := by omega
    have hcast : ((m - p + q - 1 - j : ℕ) : ℝ) + (p : ℝ) + 1 + (j : ℝ) = (m : ℝ) + (q : ℝ) := by
      exact_mod_cast this
    linarith
  have hprod_split := pow_sub_mul_prod_range_le hm_pos.le hqp
  set α : ℝ := 2 / (m : ℝ) + (k : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    have hk_le_m : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_k
    have h1 : 2 / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm_pos]
      linarith [show (4 : ℝ) ≤ m by exact_mod_cast (by omega : 4 ≤ m)]
    have h2 : (k : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ) ^ 2)]
      nlinarith
    linarith
  have hpair_prod : (m : ℝ) ^ (2 * q) * (1 - α) ^ q ≤
      (∏ j ∈ Finset.range q, ((m : ℝ) + (j : ℝ))) *
        (∏ j ∈ Finset.range q, ((m : ℝ) - (p : ℝ) + (q : ℝ) - 1 - (j : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    have hconst : (m : ℝ) ^ (2 * q) * (1 - α) ^ q =
        ∏ _j ∈ Finset.range q, ((m : ℝ) ^ 2 * (1 - α)) := by
      rw [Finset.prod_const, Finset.card_range, mul_pow, ← pow_mul, mul_comm 2 q]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hj_lt : j < q := Finset.mem_range.mp hj
    have hj_r : (j : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 : ℝ) * (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ k)
      linarith
    have hj2_r : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ k)
    have hpq_r : (p : ℝ) - (q : ℝ) ≤ 1 := by exact_mod_cast hp_sub_q
    have hfactor : (m : ℝ) - 2 - (j : ℝ) ≤ (m : ℝ) - (p : ℝ) + (q : ℝ) - 1 - (j : ℝ) := by
      linarith
    have hterm1 : (m : ℝ) ^ 2 * (1 - α) = (m : ℝ) ^ 2 - 2 * (m : ℝ) - (k : ℝ) ^ 2 / 2 := by
      dsimp only [α]; field_simp [hm_pos.ne']; ring
    have hjj2 : (j : ℝ) * ((j : ℝ) + 2) ≤ (k : ℝ) ^ 2 / 2 := by
      calc (j : ℝ) * ((j : ℝ) + 2) ≤ ((k : ℝ) / 2) * (k : ℝ) :=
            mul_le_mul hj_r hj2_r (by positivity) (by positivity)
        _ = (k : ℝ) ^ 2 / 2 := by ring
    have hterm2 : (m : ℝ) ^ 2 - 2 * (m : ℝ) - (k : ℝ) ^ 2 / 2 ≤
        ((m : ℝ) + (j : ℝ)) * ((m : ℝ) - 2 - (j : ℝ)) := by
      have hid : ((m : ℝ) + (j : ℝ)) * ((m : ℝ) - 2 - (j : ℝ)) =
          (m : ℝ) ^ 2 - 2 * (m : ℝ) - (j : ℝ) * ((j : ℝ) + 2) := by ring
      linarith
    exact hterm1.symm ▸ hterm2.trans (mul_le_mul_of_nonneg_left hfactor (by positivity))
  have hqα_le : (q : ℝ) * α ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hq_le : (q : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 : ℝ) * (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * q ≤ k)
      linarith
    have hqα1 : (q : ℝ) * α ≤ (k : ℝ) / (m : ℝ) + (k : ℝ) ^ 3 / (4 * (m : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hq_le hα0
      have heq : (k : ℝ) / 2 * α = (k : ℝ) / (m : ℝ) + (k : ℝ) ^ 3 / (4 * (m : ℝ) ^ 2) := by
        dsimp only [α]; ring
      exact hmul.trans_eq heq
    have hk13_ge : 2 ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
      have hk12 : (10 : ℝ) ^ 12 ≤ (k : ℝ) := by exact_mod_cast hk
      have h104 : (10 : ℝ) ^ 4 ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
        have h8 : (10 : ℝ) ^ 4 = ((10 : ℝ) ^ 12) ^ (1 / 3 : ℝ) := by
          have : (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 4) ^ (3 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast ((10 : ℝ) ^ 4) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact h8 ▸ Real.rpow_le_rpow (by positivity) hk12 (by positivity)
      linarith
    have h1 : (k : ℝ) / (m : ℝ) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) / 2 := by
      have hkm : (k : ℝ) / (m : ℝ) ≤ (k : ℝ) / (k : ℝ) ^ (5 / 3 : ℝ) :=
        div_le_div_of_nonneg_left hk_pos.le (by positivity) hcard
      have hpow1 : (k : ℝ) / (k : ℝ) ^ (5 / 3 : ℝ) = (k : ℝ) ^ (-(2 / 3 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_sub hk_pos]; congr 1; norm_num
      have hpow2 : (k : ℝ) ^ (-(2 / 3 : ℝ)) =
          ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]; congr 1; norm_num
      have hinv : ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      rw [hpow1, hpow2] at hkm
      calc (k : ℝ) / (m : ℝ) ≤ ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (k : ℝ) ^ (-(1 / 3 : ℝ)) := hkm
        _ ≤ (1 / 2) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (k : ℝ) ^ (-(1 / 3 : ℝ)) / 2 := by ring
    have h2 : (k : ℝ) ^ 3 / (4 * (m : ℝ) ^ 2) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) / 2 := by
      have hm2 : ((k : ℝ) ^ (5 / 3 : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcard 2
      have hk103 : ((k : ℝ) ^ (5 / 3 : ℝ)) ^ 2 = (k : ℝ) ^ (10 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (5 / 3 : ℝ)) 2, ← Real.rpow_mul hk_pos.le]
        congr 1; norm_num
      rw [hk103] at hm2
      have hdiv : (k : ℝ) ^ 3 / (4 * (m : ℝ) ^ 2) ≤
          (k : ℝ) ^ 3 / (4 * (k : ℝ) ^ (10 / 3 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hpow : (k : ℝ) ^ 3 / (4 * (k : ℝ) ^ (10 / 3 : ℝ)) = (k : ℝ) ^ (-(1 / 3 : ℝ)) / 4 := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_neg hk_pos.le]
        have hadd : (k : ℝ) ^ ((3 : ℕ) : ℝ) * (k : ℝ) ^ (-(10 / 3 : ℝ)) =
            (k : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add hk_pos]; congr 1; norm_num
        rw [show (k : ℝ) ^ ((3 : ℕ) : ℝ) * (4⁻¹ * (k : ℝ) ^ (-(10 / 3 : ℝ))) =
            4⁻¹ * ((k : ℝ) ^ ((3 : ℕ) : ℝ) * (k : ℝ) ^ (-(10 / 3 : ℝ))) by ring, hadd]
        ring
      linarith [show 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) by positivity]
    linarith
  have hbern : 1 - (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (1 - α) ^ q :=
    (by linarith : 1 - (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 - (q : ℝ) * α).trans
      (one_sub_mul_le_pow_real hα1 q)
  have hmain_prod : (1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) * (m : ℝ) ^ k ≤
      ((p.factorial * q.factorial : ℕ) : ℝ) * ((disjointMultisetPairs A p q).card : ℝ) := by
    have hge_r : ((p.factorial * q.factorial : ℕ) : ℝ) *
          (((m + p - 1).choose p * (m - p + q - 1).choose q : ℕ) : ℝ) ≤
        ((p.factorial * q.factorial : ℕ) : ℝ) * ((disjointMultisetPairs A p q).card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hge) (by positivity)
    have heq_r : ((p.factorial * q.factorial : ℕ) : ℝ) *
          (((m + p - 1).choose p * (m - p + q - 1).choose q : ℕ) : ℝ) =
        ((m + p - 1).descFactorial p : ℝ) * ((m - p + q - 1).descFactorial q : ℝ) := by
      exact_mod_cast hmul_nat
    have hprod2_nn : 0 ≤ ∏ j ∈ Finset.range q, ((m : ℝ) - (p : ℝ) + (q : ℝ) - 1 - (j : ℝ)) :=
      Finset.prod_nonneg fun j hj ↦ by
        have hj_lt : j < q := Finset.mem_range.mp hj
        have : (p : ℝ) + 1 + (j : ℝ) ≤ (m : ℝ) + (q : ℝ) := by
          exact_mod_cast (by omega : p + 1 + j ≤ m + q)
        linarith
    have hlb_prod : (m : ℝ) ^ k * (1 - α) ^ q ≤
        ((m + p - 1).descFactorial p : ℝ) * ((m - p + q - 1).descFactorial q : ℝ) := by
      have hpow_k : (m : ℝ) ^ (p - q) * ((m : ℝ) ^ (2 * q) * (1 - α) ^ q) =
          (m : ℝ) ^ k * (1 - α) ^ q := by
        rw [← mul_assoc, ← pow_add, show p - q + 2 * q = k by omega]
      rw [hdesc₁, hdesc₂, ← hpow_k]
      calc (m : ℝ) ^ (p - q) * ((m : ℝ) ^ (2 * q) * (1 - α) ^ q)
          ≤ (m : ℝ) ^ (p - q) * ((∏ j ∈ Finset.range q, ((m : ℝ) + (j : ℝ))) *
              (∏ j ∈ Finset.range q, ((m : ℝ) - (p : ℝ) + (q : ℝ) - 1 - (j : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpair_prod (by positivity)
        _ = ((m : ℝ) ^ (p - q) * ∏ j ∈ Finset.range q, ((m : ℝ) + (j : ℝ))) *
              (∏ j ∈ Finset.range q, ((m : ℝ) - (p : ℝ) + (q : ℝ) - 1 - (j : ℝ))) := by ring
        _ ≤ (∏ j ∈ Finset.range p, ((m : ℝ) + (j : ℝ))) *
              (∏ j ∈ Finset.range q, ((m : ℝ) - (p : ℝ) + (q : ℝ) - 1 - (j : ℝ))) :=
            mul_le_mul_of_nonneg_right hprod_split hprod2_nn
    have hcomb1 : (1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) * (m : ℝ) ^ k ≤ (m : ℝ) ^ k * (1 - α) ^ q := by
      rw [mul_comm (1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) ((m : ℝ) ^ k)]
      exact mul_le_mul_of_nonneg_left hbern (by positivity)
    exact hcomb1.trans (hlb_prod.trans (heq_r ▸ hge_r))
  have hfac_pos : (0 : ℝ) < ((p.factorial * q.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)
  rw [show (1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) *
        ((m : ℝ) ^ k / ((p.factorial * q.factorial : ℕ) : ℝ)) =
      ((1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) * (m : ℝ) ^ k) /
        ((p.factorial * q.factorial : ℕ) : ℝ) by ring,
    div_le_iff₀ hfac_pos, mul_comm ((disjointMultisetPairs A p q).card : ℝ)]
  exact hmain_prod

/-! ### Pairing Lower Bound in the `k^(4/3) ≤ |A|` Regime -/

private lemma one_add_ge_exp_sub_sq {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    Real.exp (u - u ^ 2) ≤ 1 + u := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2)
  have hf_deriv : ∀ x : ℝ, -(1 : ℝ) < x →
      HasDerivAt f (x * (1 + 2 * x) / (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x := by
      refine HasDerivAt.comp x (Real.hasDerivAt_log h1x) ?_
      exact (hasDerivAt_id x).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact (hasDerivAt_id x).sub hpow
    have hsub := hd1.sub hd2
    convert hsub using 1
    field_simp [h1x]
    ring
  have hf_val : 0 ≤ f u := by
    have hf0 : f 0 = 0 := by simp [f]
    rcases le_total u 0 with hu0 | hu0
    · have hanti : AntitoneOn f (Set.Icc (-(1 / 2 : ℝ)) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · intro x hx
          have hx1 : -(1 : ℝ) < x := by linarith [hx.1]
          exact (hf_deriv x hx1).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx1 : -(1 : ℝ) < x := by linarith [hx.1]
          exact (hf_deriv x hx1).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx1 : -(1 : ℝ) < x := by linarith [hx.1]
          rw [(hf_deriv x hx1).deriv]
          have hnum : x * (1 + 2 * x) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])
          exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hx.1])
      rw [← hf0]
      exact hanti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    · have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · intro x hx
          have hx1 : -(1 : ℝ) < x := by linarith [Set.mem_Ici.mp hx]
          exact (hf_deriv x hx1).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hx1 : -(1 : ℝ) < x := by linarith [Set.mem_Ioi.mp hx]
          exact (hf_deriv x hx1).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hx0 : 0 < x := Set.mem_Ioi.mp hx
          have hx1 : -(1 : ℝ) < x := by linarith
          rw [(hf_deriv x hx1).deriv]
          exact div_nonneg (mul_nonneg hx0.le (by linarith)) (by linarith)
      rw [← hf0]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0) hu0
  have hlog : u - u ^ 2 ≤ Real.log (1 + u) := by
    dsimp only [f] at hf_val; linarith
  calc Real.exp (u - u ^ 2)
      ≤ Real.exp (Real.log (1 + u)) := Real.exp_le_exp.mpr hlog
    _ = 1 + u := Real.exp_log (by linarith)

private def fallShift (m q r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range q, ((m : ℝ) + (j : ℝ) - (r : ℝ))

private lemma fallShift_nonneg {m q r : ℕ} (hr : r ≤ m) : 0 ≤ fallShift m q r := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma fallShift_sub_succ (m q r : ℕ) (hq : 1 ≤ q) :
    fallShift m q r - fallShift m q (r + 1) = (q : ℝ) * fallShift m (q - 1) r := by
  have hq_eq : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
  have h1 : fallShift m q r =
      fallShift m (q - 1) r * ((m : ℝ) + ((q - 1 : ℕ) : ℝ) - (r : ℝ)) := by
    dsimp only [fallShift]
    nth_rw 1 [hq_eq]
    rw [Finset.prod_range_succ]
  have h2 : fallShift m q (r + 1) =
      ((m : ℝ) + ((0 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) * fallShift m (q - 1) r := by
    dsimp only [fallShift]
    nth_rw 1 [hq_eq]
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; ring
  rw [h1, h2]
  have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    have : (q - 1 : ℕ) + 1 = q := Nat.sub_add_cancel hq
    have h' : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast this
    linarith
  rw [hq_cast]
  push_cast
  ring

private lemma fallShift_diff_mono {m p q : ℕ} (hq : 2 ≤ q) (hm : p ≤ m) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ p →
      fallShift m q (a + 1) - fallShift m q a ≤
        fallShift m q (b + 1) - fallShift m q b := by
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have hb_le : b ≤ p := Nat.le_of_succ_le hb
    have ih' := ih hb_le
    have hstep :
        (fallShift m q b - fallShift m q (b + 1)) -
          (fallShift m q (b + 1) - fallShift m q (b + 2)) =
        (q : ℝ) * ((q - 1 : ℕ) : ℝ) * fallShift m (q - 2) b := by
      have h1 := fallShift_sub_succ m q b (by omega)
      have h2 := fallShift_sub_succ m q (b + 1) (by omega)
      have h3 := fallShift_sub_succ m (q - 1) b (by omega)
      rw [show q - 1 - 1 = q - 2 by omega] at h3
      rw [h1, h2, ← mul_sub, h3]
      ring
    have hnn : 0 ≤ (q : ℝ) * ((q - 1 : ℕ) : ℝ) * fallShift m (q - 2) b := by
      refine mul_nonneg (by positivity) (fallShift_nonneg (hb_le.trans hm))
    linarith

private lemma fallShift_linear_support {m p q r₀ r : ℕ}
    (hq : 2 ≤ q) (hm : p ≤ m) (hr₀ : r₀ < p) (hr : r ≤ p) :
    fallShift m q r₀ + ((r : ℝ) - (r₀ : ℝ)) * (fallShift m q (r₀ + 1) - fallShift m q r₀) ≤
      fallShift m q r := by
  rcases le_total r₀ r with hle | hlt
  · induction r, hle using Nat.le_induction with
    | base => simp
    | succ r hle ih =>
      have hr_le : r ≤ p := Nat.le_of_succ_le hr
      have ih' := ih hr_le
      have hdm := fallShift_diff_mono hq hm hle hr_le
      push_cast
      linarith
  · have hdiff_le : r ≤ r₀ := hlt
    have hstep : ∀ s : ℕ, r₀ - s ≤ r₀ →
        fallShift m q r₀ + (((r₀ - s : ℕ) : ℝ) - (r₀ : ℝ)) *
            (fallShift m q (r₀ + 1) - fallShift m q r₀) ≤
          fallShift m q (r₀ - s) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ihs =>
        intro _
        rcases le_or_gt (s + 1) r₀ with hs | hs
        · have ihs' := ihs (by omega)
          have hsub : r₀ - s = (r₀ - (s + 1)) + 1 := by omega
          have hdm := fallShift_diff_mono hq hm (by omega : r₀ - (s + 1) ≤ r₀) hr₀.le
          rw [hsub] at ihs'
          push_cast at ihs'
          linarith
        · have h0 : r₀ - (s + 1) = 0 := by omega
          have h0' : r₀ - s = 0 := by omega
          rw [h0]
          rw [h0'] at ihs
          exact ihs (Nat.zero_le _)
    have hr_eq : r₀ - (r₀ - r) = r := by omega
    simpa [hr_eq] using hstep (r₀ - r) (by omega)

private lemma card_disjointMultisetPairs_ge_sum_fallShift (A : Finset ℤ) (p q : ℕ)
    (hp : p ≤ A.card) :
    ∑ M₁ : Sym ↥A p, fallShift A.card q (M₁ : Multiset ↥A).toFinset.card ≤
      (q.factorial : ℝ) * ((disjointMultisetPairs A p q).card : ℝ) := by
  classical
  let complFin : Sym ↥A p → Finset ↥A := fun M₁ ↦ Finset.univ \ (M₁ : Multiset ↥A).toFinset
  let S : Finset (Σ M₁ : Sym ↥A p, Sym ↥(complFin M₁) q) :=
    (Finset.univ : Finset (Sym ↥A p)).sigma fun _ ↦ Finset.univ
  have hinj : (S : Set (Σ M₁ : Sym ↥A p, Sym ↥(complFin M₁) q)).InjOn
      (fun x ↦ (x.1, Sym.map Subtype.val x.2)) := by
    rintro ⟨M₁, M₂⟩ _ ⟨M₁', M₂'⟩ _ h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
    exact Sigma.ext rfl (heq_of_eq (Sym.map_injective Subtype.val_injective q h2))
  have hmap : ∀ x ∈ S, (x.1, Sym.map Subtype.val x.2) ∈ disjointMultisetPairs A p q := by
    rintro ⟨M₁, M₂⟩ _
    rw [mem_disjointMultisetPairs, Finset.disjoint_left]
    intro a ha ha2
    obtain ⟨b, _, rfl⟩ := Sym.mem_map.mp (Multiset.mem_toFinset.mp ha2)
    exact (Finset.mem_sdiff.mp b.2).2 ha
  have hS_le : S.card ≤ (disjointMultisetPairs A p q).card :=
    Finset.card_le_card_of_injOn _ (fun x hx ↦ hmap x hx) hinj
  have hS_card : S.card =
      ∑ M₁ : Sym ↥A p, (A.card - (M₁ : Multiset ↥A).toFinset.card + q - 1).choose q := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun M₁ _ ↦ ?_
    rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]
    have h2 : (complFin M₁).card = A.card - (M₁ : Multiset ↥A).toFinset.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
    rw [h2]
  have hterm : ∀ M₁ : Sym ↥A p,
      fallShift A.card q (M₁ : Multiset ↥A).toFinset.card =
        (q.factorial : ℝ) *
          (((A.card - (M₁ : Multiset ↥A).toFinset.card + q - 1).choose q : ℕ) : ℝ) := by
    intro M₁
    set r := (M₁ : Multiset ↥A).toFinset.card
    have hr_le : r ≤ A.card :=
      ((Multiset.toFinset_card_le _).trans (by rw [Sym.card_coe])).trans hp
    have hdesc : (q.factorial * (A.card - r + q - 1).choose q : ℕ) =
        (A.card - r + q - 1).descFactorial q :=
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    have hcast : (q.factorial : ℝ) * (((A.card - r + q - 1).choose q : ℕ) : ℝ) =
        ((A.card - r + q - 1).descFactorial q : ℝ) := by exact_mod_cast hdesc
    rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    dsimp only [fallShift]
    rw [← Finset.prod_range_reflect (fun j : ℕ ↦ (A.card : ℝ) + (j : ℝ) - (r : ℝ)) q]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j < q := Finset.mem_range.mp hj
    have heq : A.card - r + q - 1 - j + r = A.card + (q - 1 - j) := by omega
    have heq_r : ((A.card - r + q - 1 - j : ℕ) : ℝ) + (r : ℝ) =
        (A.card : ℝ) + ((q - 1 - j : ℕ) : ℝ) := by exact_mod_cast heq
    linarith
  calc ∑ M₁ : Sym ↥A p, fallShift A.card q (M₁ : Multiset ↥A).toFinset.card
      = ∑ M₁ : Sym ↥A p, (q.factorial : ℝ) *
          (((A.card - (M₁ : Multiset ↥A).toFinset.card + q - 1).choose q : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun M₁ _ ↦ hterm M₁
    _ = (q.factorial : ℝ) * (S.card : ℝ) := by
        rw [← Finset.mul_sum, hS_card]; push_cast; rfl
    _ ≤ (q.factorial : ℝ) * ((disjointMultisetPairs A p q).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hS_le) (Nat.cast_nonneg _)

private lemma sum_toFinset_card_sym {A : Finset ℤ} {p : ℕ} (hp : 1 ≤ p) (hA : 1 ≤ A.card) :
    ∑ M₁ : Sym ↥A p, ((M₁ : Multiset ↥A).toFinset.card : ℝ) =
      ((A.card : ℝ) * (p : ℝ) / ((A.card : ℝ) + (p : ℝ) - 1)) *
        (((A.card + p - 1).choose p : ℕ) : ℝ) := by
  classical
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hfiber : ∀ a : ↥A,
      (Finset.univ.filter (fun M₁ : Sym ↥A (p' + 1) ↦ a ∈ M₁)).card =
        (A.card + p' - 1).choose p' := by
    intro a
    let e : {M₁ : Sym ↥A (p' + 1) // a ∈ M₁} ≃ Sym ↥A p' :=
      { toFun := fun ⟨M₁, hM₁⟩ ↦ M₁.erase a hM₁
        invFun := fun M' ↦ ⟨a ::ₛ M', Sym.mem_cons_self a M'⟩
        left_inv := fun ⟨M₁, hM₁⟩ ↦ Subtype.ext (Sym.cons_erase hM₁)
        right_inv := fun M' ↦ Sym.erase_cons_head M' a (Sym.mem_cons_self a M') }
    have hcard_sub :
        (Finset.univ.filter (fun M₁ : Sym ↥A (p' + 1) ↦ a ∈ M₁)).card =
          Fintype.card {M₁ : Sym ↥A (p' + 1) // a ∈ M₁} := by
      rw [Fintype.card_subtype]
    rw [hcard_sub, Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_coe]
  have hsum_nat :
      ∑ M₁ : Sym ↥A (p' + 1), (M₁ : Multiset ↥A).toFinset.card =
        A.card * (A.card + p' - 1).choose p' := by
    have h1 : ∀ M₁ : Sym ↥A (p' + 1),
        (M₁ : Multiset ↥A).toFinset.card =
          ∑ a : ↥A, if a ∈ M₁ then (1 : ℕ) else 0 := by
      intro M₁
      have hfilt : (M₁ : Multiset ↥A).toFinset = Finset.univ.filter (fun a : ↥A ↦ a ∈ M₁) := by
        ext a; simp [Multiset.mem_toFinset]
      rw [hfilt, Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ a : ↥A, (∑ M₁ : Sym ↥A (p' + 1), if a ∈ M₁ then (1 : ℕ) else 0) =
        (A.card + p' - 1).choose p' := by
      intro a
      rw [← Finset.card_filter]
      exact hfiber a
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hchoose_nat :
      (A.card + p') * (A.card + p' - 1).choose p' =
        (p' + 1) * (A.card + p').choose (p' + 1) := by
    have heq : A.card + p' = (A.card + p' - 1) + 1 := by omega
    nth_rw 1 [heq]
    nth_rw 3 [heq]
    exact (Nat.add_one_mul_choose_eq (A.card + p' - 1) p').trans (mul_comm _ _)
  have hmul_nat :
      (A.card + p') * (∑ M₁ : Sym ↥A (p' + 1), (M₁ : Multiset ↥A).toFinset.card) =
        A.card * (p' + 1) * (A.card + p').choose (p' + 1) := by
    rw [hsum_nat]
    calc (A.card + p') * (A.card * (A.card + p' - 1).choose p')
        = A.card * ((A.card + p') * (A.card + p' - 1).choose p') := by ring
      _ = A.card * ((p' + 1) * (A.card + p').choose (p' + 1)) := by rw [hchoose_nat]
      _ = A.card * (p' + 1) * (A.card + p').choose (p' + 1) := by ring
  have hmul_r :
      ((A.card : ℝ) + ((p' + 1 : ℕ) : ℝ) - 1) *
          (∑ M₁ : Sym ↥A (p' + 1), ((M₁ : Multiset ↥A).toFinset.card : ℝ)) =
        ((A.card : ℝ) * ((p' + 1 : ℕ) : ℝ)) * (((A.card + (p' + 1) - 1).choose (p' +
          1) : ℕ) : ℝ) := by
    have h' : ((A.card + p' : ℕ) : ℝ) *
          ((∑ M₁ : Sym ↥A (p' + 1), (M₁ : Multiset ↥A).toFinset.card : ℕ) : ℝ) =
        ((A.card * (p' + 1) * (A.card + p').choose (p' + 1) : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    push_cast at h' ⊢
    rw [show A.card + (p' + 1) - 1 = A.card + p' by omega]
    convert h' using 2; ring
  have hden : (A.card : ℝ) + ((p' + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
    have hp0 : (0 : ℝ) ≤ (p' : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [show ((A.card : ℝ) * ((p' + 1 : ℕ) : ℝ) / ((A.card : ℝ) + ((p' + 1 : ℕ) : ℝ) - 1)) *
        (((A.card + (p' + 1) - 1).choose (p' + 1) : ℕ) : ℝ) =
      ((A.card : ℝ) * ((p' + 1 : ℕ) : ℝ) *
        (((A.card + (p' + 1) - 1).choose (p' + 1) : ℕ) : ℝ)) /
        ((A.card : ℝ) + ((p' + 1 : ℕ) : ℝ) - 1) by ring,
    eq_div_iff hden, mul_comm]
  exact hmul_r

private lemma sum_range_cast (q : ℕ) :
    ∑ j ∈ Finset.range q, (j : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_le (q : ℕ) :
    ∑ j ∈ Finset.range q, (j : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 / 3 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hstep : (q : ℝ) ^ 3 / 3 + (q : ℝ) ^ 2 ≤ ((q + 1 : ℕ) : ℝ) ^ 3 / 3 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    linarith

private lemma sum_range_sub_sq_le {q : ℕ} (hq : 3 ≤ q) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ (q : ℝ) + 2) :
    ∑ j ∈ Finset.range q, ((j : ℝ) - c) ^ 2 ≤ (q : ℝ) ^ 3 / 3 + 5 * (q : ℝ) ^ 2 := by
  set t : ℝ := c / ((q : ℝ) + 2)
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  have ht0 : 0 ≤ t := div_nonneg hc0 hq2_pos.le
  have ht1 : t ≤ 1 := (div_le_one hq2_pos).mpr hc1
  have hc_eq : c = t * ((q : ℝ) + 2) := by
    dsimp only [t]; field_simp [hq2_pos.ne']
  have hpt : ∀ j ∈ Finset.range q,
      ((j : ℝ) - c) ^ 2 ≤ (1 - t) * (j : ℝ) ^ 2 + t * ((q : ℝ) + 2 - (j : ℝ)) ^ 2 := by
    intro j _
    have hid : (1 - t) * (j : ℝ) ^ 2 + t * ((q : ℝ) + 2 - (j : ℝ)) ^ 2 -
        ((j : ℝ) - t * ((q : ℝ) + 2)) ^ 2 =
        t * (1 - t) * ((q : ℝ) + 2) ^ 2 := by ring
    have hnn : 0 ≤ t * (1 - t) * ((q : ℝ) + 2) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
    rw [hc_eq]; linarith
  have hsum_le : ∑ j ∈ Finset.range q, ((j : ℝ) - c) ^ 2 ≤
      (1 - t) * (∑ j ∈ Finset.range q, (j : ℝ) ^ 2) +
        t * (∑ j ∈ Finset.range q, ((q : ℝ) + 2 - (j : ℝ)) ^ 2) := by
    calc ∑ j ∈ Finset.range q, ((j : ℝ) - c) ^ 2
        ≤ ∑ j ∈ Finset.range q,
            ((1 - t) * (j : ℝ) ^ 2 + t * ((q : ℝ) + 2 - (j : ℝ)) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = (1 - t) * (∑ j ∈ Finset.range q, (j : ℝ) ^ 2) +
            t * (∑ j ∈ Finset.range q, ((q : ℝ) + 2 - (j : ℝ)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum1 : ∑ j ∈ Finset.range q, (j : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 / 3 + 5 * (q : ℝ) ^ 2 := by
    linarith [sum_range_sq_le q, show (0 : ℝ) ≤ 5 * (q : ℝ) ^ 2 by positivity]
  have hsum2 : ∑ j ∈ Finset.range q, ((q : ℝ) + 2 - (j : ℝ)) ^ 2 ≤
      (q : ℝ) ^ 3 / 3 + 5 * (q : ℝ) ^ 2 := by
    have href : ∑ j ∈ Finset.range q, ((q : ℝ) + 2 - (j : ℝ)) ^ 2 =
        ∑ i ∈ Finset.range q, ((i : ℝ) + 3) ^ 2 := by
      rw [← Finset.sum_range_reflect (fun i : ℕ ↦ ((i : ℝ) + 3) ^ 2) q]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < q := Finset.mem_range.mp hj
      have hcast : ((q - 1 - j : ℕ) : ℝ) = (q : ℝ) - 1 - (j : ℝ) := by
        have h1 : (q - 1 - j : ℕ) + 1 + j = q := by omega
        have h2 : ((q - 1 - j : ℕ) : ℝ) + 1 + (j : ℝ) = (q : ℝ) := by exact_mod_cast h1
        linarith
      rw [hcast]
      ring
    rw [href]
    have hexp : ∑ i ∈ Finset.range q, ((i : ℝ) + 3) ^ 2 =
        (∑ i ∈ Finset.range q, (i : ℝ) ^ 2) +
          6 * (∑ i ∈ Finset.range q, (i : ℝ)) + 9 * (q : ℝ) := by
      have hpt' : ∀ i ∈ Finset.range q, ((i : ℝ) + 3) ^ 2 = (i : ℝ) ^ 2 + 6 * (i : ℝ) + 9 := by
        intro i _; ring
      rw [Finset.sum_congr rfl hpt', Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hexp, sum_range_cast q]
    have hsq := sum_range_sq_le q
    have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  calc ∑ j ∈ Finset.range q, ((j : ℝ) - c) ^ 2
      ≤ (1 - t) * (∑ j ∈ Finset.range q, (j : ℝ) ^ 2) +
          t * (∑ j ∈ Finset.range q, ((q : ℝ) + 2 - (j : ℝ)) ^ 2) := hsum_le
    _ ≤ (1 - t) * ((q : ℝ) ^ 3 / 3 + 5 * (q : ℝ) ^ 2) +
          t * ((q : ℝ) ^ 3 / 3 + 5 * (q : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum1 (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hsum2 ht0)
    _ = (q : ℝ) ^ 3 / 3 + 5 * (q : ℝ) ^ 2 := by ring

/-- Pairing lower bound on `disjointMultisetPairs`: when `10^12 ≤ k` and `k^(4/3) ≤ |A|`,
`(1 - 150 * k^(-(1/3))) * (|A|^k / (((k + 1) / 2)! * (k / 2)!)) ≤
  (disjointMultisetPairs A ⌈k/2⌉ ⌊k/2⌋).card`. -/
theorem rpow_four_thirds_sub_mul_le_card_disjointMultisetPairs {k : ℕ} (hk : 10 ^ 12 ≤ k)
    {A : Finset ℤ} (hcard : (k : ℝ) ^ (4 / 3 : ℝ) ≤ (A.card : ℝ)) :
    (1 - 150 * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
        ((A.card : ℝ) ^ k / ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ)) ≤
      ((disjointMultisetPairs A ((k + 1) / 2) (k / 2)).card : ℝ) := by
  set p := (k + 1) / 2
  set q := k / 2
  set m := A.card
  have hpq_sum : p + q = k := ceil_half_add_floor_half k
  have hqp : q ≤ p := by omega
  have hp_ge : 3 ≤ p := by omega
  have hq_ge : 3 ≤ q := by omega
  have hp_le_q1 : p ≤ q + 1 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk13_ge : (10 : ℝ) ^ 4 ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
    have hk12 : (10 : ℝ) ^ 12 ≤ (k : ℝ) := by exact_mod_cast hk
    have h8 : (10 : ℝ) ^ 4 = ((10 : ℝ) ^ 12) ^ (1 / 3 : ℝ) := by
      have : (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 4) ^ (3 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast ((10 : ℝ) ^ 4) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h8 ▸ Real.rpow_le_rpow (by positivity) hk12 (by positivity)
  have hm_ge_2k : 2 * k ≤ m := by
    have hk43 : (10 : ℝ) ^ 4 * (k : ℝ) ≤ (k : ℝ) ^ (4 / 3 : ℝ) := by
      have hsplit : (k : ℝ) ^ (4 / 3 : ℝ) = (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) := by
        conv_rhs => rhs; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]
        congr 1; norm_num
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hk13_ge hk_pos.le
    have h2km : (2 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h2km
  have hp_le_m : p ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set r₀ : ℕ := (m * p) / (m + p - 1)
  have hr₀_lt_p : r₀ < p := by
    refine Nat.div_lt_of_lt_mul ?_
    have hmp : m * p < (m + p - 1) * p := by
      have h1 : m < m + p - 1 := by omega
      exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
    exact hmp
  have hr₀_le_q : r₀ ≤ q := by omega
  have hsum_fall := card_disjointMultisetPairs_ge_sum_fallShift A p q hp_le_m
  have hsum_supp := sum_toFinset_card_sym (A := A) (p := p) (by omega) (by omega)
  have hlin_sum :
      (((m + p - 1).choose p : ℕ) : ℝ) * fallShift m q (r₀ + 1) ≤
        ∑ M₁ : Sym ↥A p, fallShift m q (M₁ : Multiset ↥A).toFinset.card := by
    have hpt : ∀ M₁ : Sym ↥A p,
        fallShift m q r₀ +
            (((M₁ : Multiset ↥A).toFinset.card : ℝ) - (r₀ : ℝ)) *
              (fallShift m q (r₀ + 1) - fallShift m q r₀) ≤
          fallShift m q (M₁ : Multiset ↥A).toFinset.card := by
      intro M₁
      have hr_le : (M₁ : Multiset ↥A).toFinset.card ≤ p :=
        (Multiset.toFinset_card_le _).trans (by rw [Sym.card_coe])
      exact fallShift_linear_support (by omega) hp_le_m hr₀_lt_p hr_le
    have hN : (Finset.univ : Finset (Sym ↥A p)).card = (m + p - 1).choose p := by
      rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]
    have hsum_pt := Finset.sum_le_sum fun M₁ (_ : M₁ ∈ Finset.univ) ↦ hpt M₁
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hN,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hN] at hsum_pt
    have hdiff_nonpos : fallShift m q (r₀ + 1) - fallShift m q r₀ ≤ 0 := by
      have hsub := fallShift_sub_succ m q r₀ (by omega)
      have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (fallShift_nonneg (m := m) (q := q - 1)
        (r := r₀) (by omega))
      linarith
    set rbar : ℝ := (m : ℝ) * (p : ℝ) / ((m : ℝ) + (p : ℝ) - 1)
    have hrbar_le : rbar ≤ (r₀ : ℝ) + 1 := by
      have hden_pos : (0 : ℝ) < (m : ℝ) + (p : ℝ) - 1 := by
        have h1 : (1 : ℝ) < ((m + p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + p)
        rw [Nat.cast_add] at h1
        exact sub_pos.mpr h1
      rw [div_le_iff₀ hden_pos]
      have hnat : m * p < (r₀ + 1) * (m + p - 1) :=
        Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
      have hnat_r : (m : ℝ) * (p : ℝ) < ((r₀ : ℝ) + 1) * ((m : ℝ) + (p : ℝ) - 1) := by
        have h' : ((m * p : ℕ) : ℝ) < (((r₀ + 1) * (m + p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at h' ⊢
        have hmp1 : ((m + p - 1 : ℕ) : ℝ) = (m : ℝ) + (p : ℝ) - 1 := by
          have : (m + p - 1 : ℕ) + 1 = m + p := by omega
          have h'' : ((m + p - 1 : ℕ) : ℝ) + 1 = (m : ℝ) + (p : ℝ) := by exact_mod_cast this
          linarith
        rwa [hmp1] at h'
      exact hnat_r.le
    have hchoose_nn : (0 : ℝ) ≤ (((m + p - 1).choose p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlin_interp :
        fallShift m q (r₀ + 1) ≤
          fallShift m q r₀ + (rbar - (r₀ : ℝ)) * (fallShift m q (r₀ + 1) - fallShift m q r₀) := by
      have hmul : 1 * (fallShift m q (r₀ + 1) - fallShift m q r₀) ≤
          (rbar - (r₀ : ℝ)) * (fallShift m q (r₀ + 1) - fallShift m q r₀) :=
        mul_le_mul_of_nonpos_right (by linarith) hdiff_nonpos
      linarith
    have hcomb : (((m + p - 1).choose p : ℕ) : ℝ) * fallShift m q (r₀ + 1) ≤
        (((m + p - 1).choose p : ℕ) : ℝ) * fallShift m q r₀ +
          (∑ M₁ : Sym ↥A p, ((M₁ : Multiset ↥A).toFinset.card : ℝ) -
            (((m + p - 1).choose p : ℕ) : ℝ) * (r₀ : ℝ)) *
          (fallShift m q (r₀ + 1) - fallShift m q r₀) := by
      have heq_rhs :
          (((m + p - 1).choose p : ℕ) : ℝ) * fallShift m q r₀ +
            (rbar * (((m + p - 1).choose p : ℕ) : ℝ) -
              (((m + p - 1).choose p : ℕ) : ℝ) * (r₀ : ℝ)) *
            (fallShift m q (r₀ + 1) - fallShift m q r₀) =
          (((m + p - 1).choose p : ℕ) : ℝ) *
            (fallShift m q r₀ + (rbar - (r₀ : ℝ)) *
              (fallShift m q (r₀ + 1) - fallShift m q r₀)) := by ring
      rw [hsum_supp, heq_rhs]
      exact mul_le_mul_of_nonneg_left hlin_interp hchoose_nn
    exact hcomb.trans hsum_pt
  have hprod_ge :
      ((m + p - 1).descFactorial p : ℝ) * fallShift m q (r₀ + 1) ≤
        ((p.factorial * q.factorial : ℕ) : ℝ) * ((disjointMultisetPairs A p q).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (hlin_sum.trans hsum_fall)
      (Nat.cast_nonneg (α := ℝ) p.factorial)
    have hdesc_eq : (p.factorial : ℝ) * (((m + p - 1).choose p : ℕ) : ℝ) =
        ((m + p - 1).descFactorial p : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    have hfac_eq :
        (p.factorial : ℝ) * ((q.factorial : ℝ) * ((disjointMultisetPairs A p q).card : ℝ)) =
        ((p.factorial * q.factorial : ℕ) : ℝ) * ((disjointMultisetPairs A p q).card : ℝ) := by
      push_cast; ring
    rw [← mul_assoc, hdesc_eq, hfac_eq] at hmul
    exact hmul
  -- Convert `fallShift m q (r₀ + 1)` and `descFactorial` into `(m)^k * ∏ (1 + u)`
  have hnorm1 : (m : ℝ) ^ q * ∏ j ∈ Finset.range q, (1 + (j : ℝ) / (m : ℝ)) =
      ∏ j ∈ Finset.range q, ((m : ℝ) + (j : ℝ)) := by
    have hconst : (m : ℝ) ^ q = ∏ _j ∈ Finset.range q, (m : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hm_pos.ne']
  have hnorm2 : (m : ℝ) ^ q *
        ∏ j ∈ Finset.range q, (1 + ((j : ℝ) - ((r₀ : ℝ) + 1)) / (m : ℝ)) =
      fallShift m q (r₀ + 1) := by
    have hconst : (m : ℝ) ^ q = ∏ _j ∈ Finset.range q, (m : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst, ← Finset.prod_mul_distrib]
    dsimp only [fallShift]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    field_simp [hm_pos.ne']
    ring
  have hexp_ge : Real.exp (-(150 * (k : ℝ) ^ (-(1 / 3 : ℝ)))) ≤
      (∏ j ∈ Finset.range q, (1 + (j : ℝ) / (m : ℝ))) *
        (∏ j ∈ Finset.range q, (1 + ((j : ℝ) - ((r₀ : ℝ) + 1)) / (m : ℝ))) := by
    let u₁ : ℕ → ℝ := fun j ↦ (j : ℝ) / (m : ℝ)
    let u₂ : ℕ → ℝ := fun j ↦ ((j : ℝ) - ((r₀ : ℝ) + 1)) / (m : ℝ)
    have hu₁_ge : ∀ j ∈ Finset.range q, Real.exp (u₁ j - u₁ j ^ 2) ≤ 1 + u₁ j := by
      intro j _
      have hu1 : 0 ≤ u₁ j := by positivity
      exact one_add_ge_exp_sub_sq ((by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hu1)
    have hu₂_ge : ∀ j ∈ Finset.range q, Real.exp (u₂ j - u₂ j ^ 2) ≤ 1 + u₂ j := by
      intro j _
      have hu2 : -(1 / 2 : ℝ) ≤ u₂ j := by
        dsimp only [u₂]
        rw [le_div_iff₀ hm_pos]
        have hr01 : (r₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : r₀ + 1 ≤ k)
        have h2km : (2 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_2k
        linarith [Nat.cast_nonneg (α := ℝ) j]
      exact one_add_ge_exp_sub_sq hu2
    have hprod1 : Real.exp (∑ j ∈ Finset.range q, (u₁ j - u₁ j ^ 2)) ≤
        ∏ j ∈ Finset.range q, (1 + u₁ j) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hu₁_ge
    have hprod2 : Real.exp (∑ j ∈ Finset.range q, (u₂ j - u₂ j ^ 2)) ≤
        ∏ j ∈ Finset.range q, (1 + u₂ j) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hu₂_ge
    have hmul_exp : Real.exp ((∑ j ∈ Finset.range q, (u₁ j - u₁ j ^ 2)) +
          (∑ j ∈ Finset.range q, (u₂ j - u₂ j ^ 2))) ≤
        (∏ j ∈ Finset.range q, (1 + u₁ j)) * (∏ j ∈ Finset.range q, (1 + u₂ j)) := by
      rw [Real.exp_add]
      exact mul_le_mul hprod1 hprod2 (Real.exp_pos _).le (Finset.prod_nonneg fun j hj ↦
        (Real.exp_pos _).le.trans (hu₁_ge j hj))
    -- Lower bound the exponent
    have hq_sub_r₀ : ((q : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) + (q : ℝ)) ≤ (q : ℝ) - (r₀ : ℝ) := by
      have hden_pos : (0 : ℝ) < (m : ℝ) + (p : ℝ) - 1 := by
        have h1 : (1 : ℝ) < ((m + p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + p)
        rw [Nat.cast_add] at h1
        exact sub_pos.mpr h1
      have hr0_le_div : (r₀ : ℝ) ≤ (m : ℝ) * (p : ℝ) / ((m : ℝ) + (p : ℝ) - 1) := by
        rw [le_div_iff₀ hden_pos]
        have hnat : r₀ * (m + p - 1) ≤ m * p := Nat.div_mul_le_self (m * p) (m + p - 1)
        have hnat_r : (r₀ : ℝ) * ((m : ℝ) + (p : ℝ) - 1) ≤ (m : ℝ) * (p : ℝ) := by
          have h' : ((r₀ * (m + p - 1) : ℕ) : ℝ) ≤ ((m * p : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at h' ⊢
          have hmp1 : ((m + p - 1 : ℕ) : ℝ) = (m : ℝ) + (p : ℝ) - 1 := by
            have : (m + p - 1 : ℕ) + 1 = m + p := by omega
            have h'' : ((m + p - 1 : ℕ) : ℝ) + 1 = (m : ℝ) + (p : ℝ) := by exact_mod_cast this
            linarith
          rwa [hmp1] at h'
        exact hnat_r
      have hmq_pos : (0 : ℝ) < (m : ℝ) + (q : ℝ) := by positivity
      have hmq1_pos : (0 : ℝ) < (m : ℝ) + (q : ℝ) - 1 := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        linarith
      rcases Nat.eq_or_lt_of_le hqp with hpq | hpq
      · have hp_eq : p = q := hpq.symm
        have hq2_ge_q : (0 : ℝ) ≤ (q : ℝ) ^ 2 - (q : ℝ) := by
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
          nlinarith
        have hdiff_eq : (q : ℝ) - (m : ℝ) * (p : ℝ) / ((m : ℝ) + (p : ℝ) - 1) =
            ((q : ℝ) ^ 2 - (q : ℝ)) / ((m : ℝ) + (q : ℝ) - 1) := by
          have hmq1_ne : (m : ℝ) + (q : ℝ) - 1 ≠ 0 := hmq1_pos.ne'
          rw [hp_eq]
          field_simp
          ring
        have h1 : ((q : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) + (q : ℝ)) ≤
            ((q : ℝ) ^ 2 - (q : ℝ)) / ((m : ℝ) + (q : ℝ) - 1) := by
          rcases le_total ((m : ℝ)) ((q : ℝ) ^ 2) with hmq2 | hmq2
          · have hqm : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : q ≤ m)
            calc ((q : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) + (q : ℝ))
                ≤ ((q : ℝ) ^ 2 - (q : ℝ)) / ((m : ℝ) + (q : ℝ)) :=
                  div_le_div_of_nonneg_right (by linarith) hmq_pos.le
              _ ≤ ((q : ℝ) ^ 2 - (q : ℝ)) / ((m : ℝ) + (q : ℝ) - 1) :=
                  div_le_div_of_nonneg_left hq2_ge_q hmq1_pos (by linarith)
          · have hle0 : ((q : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) + (q : ℝ)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hmq_pos.le
            have hge0 : 0 ≤ ((q : ℝ) ^ 2 - (q : ℝ)) / ((m : ℝ) + (q : ℝ) - 1) :=
              div_nonneg hq2_ge_q hmq1_pos.le
            exact hle0.trans hge0
        linarith
      · have hp_eq : p = q + 1 := by omega
        have hdiff_eq : (q : ℝ) - (m : ℝ) * (p : ℝ) / ((m : ℝ) + (p : ℝ) - 1) =
            ((q : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) + (q : ℝ)) := by
          rw [hp_eq]; push_cast
          rw [show (m : ℝ) + ((q : ℝ) + 1) - 1 = (m : ℝ) + (q : ℝ) by ring]
          have hmq_ne : (m : ℝ) + (q : ℝ) ≠ 0 := hmq_pos.ne'
          field_simp
          ring
        linarith
    have hlin_lb :
        (q : ℝ) ^ 3 / ((m : ℝ) * ((m : ℝ) + (q : ℝ))) - 3 * (q : ℝ) / (m : ℝ) ≤
          (∑ j ∈ Finset.range q, u₁ j) + (∑ j ∈ Finset.range q, u₂ j) := by
      have hsum_eq :
          (∑ j ∈ Finset.range q, u₁ j) + (∑ j ∈ Finset.range q, u₂ j) =
            ((q : ℝ) * ((q : ℝ) - (r₀ : ℝ) - 2)) / (m : ℝ) := by
        dsimp only [u₁, u₂]
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ j ∈ Finset.range q,
            (j : ℝ) / (m : ℝ) + ((j : ℝ) - ((r₀ : ℝ) + 1)) / (m : ℝ) =
              (2 * (j : ℝ) - ((r₀ : ℝ) + 1)) / (m : ℝ) := by
          intro j _; ring
        rw [Finset.sum_congr rfl hpt]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_range_cast q, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [hsum_eq]
      have hmul_lb : ((q : ℝ) * (((q : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) + (q : ℝ)) - 2)) / (m : ℝ) ≤
          ((q : ℝ) * ((q : ℝ) - (r₀ : ℝ) - 2)) / (m : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have hmq_pos : (0 : ℝ) < (m : ℝ) + (q : ℝ) := by positivity
      have halg : ((q : ℝ) * (((q : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) + (q : ℝ)) - 2)) / (m : ℝ) =
          (q : ℝ) ^ 3 / ((m : ℝ) * ((m : ℝ) + (q : ℝ))) -
            (q : ℝ) / ((m : ℝ) + (q : ℝ)) - 2 * (q : ℝ) / (m : ℝ) := by
        field_simp [hm_pos.ne', hmq_pos.ne']
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
      have hqm_le : (q : ℝ) / ((m : ℝ) + (q : ℝ)) ≤ (q : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_left hq_nn hm_pos (by linarith)
      calc (q : ℝ) ^ 3 / ((m : ℝ) * ((m : ℝ) + (q : ℝ))) - 3 * (q : ℝ) / (m : ℝ)
          = (q : ℝ) ^ 3 / ((m : ℝ) * ((m : ℝ) + (q : ℝ))) -
              (q : ℝ) / (m : ℝ) - 2 * (q : ℝ) / (m : ℝ) := by ring
        _ ≤ (q : ℝ) ^ 3 / ((m : ℝ) * ((m : ℝ) + (q : ℝ))) -
              (q : ℝ) / ((m : ℝ) + (q : ℝ)) - 2 * (q : ℝ) / (m : ℝ) := by linarith
        _ = ((q : ℝ) * (((q : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) + (q : ℝ)) - 2)) / (m : ℝ) := halg.symm
        _ ≤ ((q : ℝ) * ((q : ℝ) - (r₀ : ℝ) - 2)) / (m : ℝ) := hmul_lb
    have hsq1_ub : ∑ j ∈ Finset.range q, u₁ j ^ 2 ≤ ((q : ℝ) ^ 3 / 3) / (m : ℝ) ^ 2 := by
      have heq : ∑ j ∈ Finset.range q, u₁ j ^ 2 =
        (∑ j ∈ Finset.range q, (j : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
        dsimp only [u₁]
        simp_rw [div_pow, div_eq_mul_inv]
        rw [← Finset.sum_mul]
      rw [heq]
      exact div_le_div_of_nonneg_right (sum_range_sq_le q) (by positivity)
    have hsq2_ub : ∑ j ∈ Finset.range q, u₂ j ^ 2 ≤
        ((q : ℝ) ^ 3 / 3 + 5 * (q : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
      have heq : ∑ j ∈ Finset.range q, u₂ j ^ 2 =
          (∑ j ∈ Finset.range q, ((j : ℝ) - ((r₀ : ℝ) + 1)) ^ 2) / (m : ℝ) ^ 2 := by
        dsimp only [u₂]
        simp_rw [div_pow, div_eq_mul_inv]
        rw [← Finset.sum_mul]
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine sum_range_sub_sq_le hq_ge (by positivity) ?_
      have : (r₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr₀_le_q
      linarith
    have hcub_nonneg : 0 ≤
        (q : ℝ) ^ 3 / ((m : ℝ) * ((m : ℝ) + (q : ℝ))) - 2 * (q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) := by
      have hmq_pos : (0 : ℝ) < (m : ℝ) + (q : ℝ) := by positivity
      have heq :
          (q : ℝ) ^ 3 / ((m : ℝ) * ((m : ℝ) + (q : ℝ))) - 2 * (q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) =
            (q : ℝ) ^ 3 * ((m : ℝ) - 2 * (q : ℝ)) /
              (3 * (m : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ))) := by
        field_simp [hm_pos.ne', hmq_pos.ne']
        ring
      rw [heq]
      have hm2q : (2 : ℝ) * (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * q ≤ m)
      exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm2q)) (by positivity)
    have herr_ub : 3 * (q : ℝ) / (m : ℝ) + 5 * (q : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
        150 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hq_le : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : q ≤ k)
      have hkm13 : (k : ℝ) / (m : ℝ) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have hkm : (k : ℝ) / (m : ℝ) ≤ (k : ℝ) / (k : ℝ) ^ (4 / 3 : ℝ) :=
          div_le_div_of_nonneg_left hk_pos.le (by positivity) hcard
        have hpow : (k : ℝ) / (k : ℝ) ^ (4 / 3 : ℝ) = (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
          nth_rw 1 [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_sub hk_pos]
          congr 1; norm_num
        exact hkm.trans_eq hpow
      have hqm_le1 : (q : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_one hm_pos]
        exact_mod_cast (by omega : q ≤ m)
      have hqm_lb : (q : ℝ) / (m : ℝ) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
        (div_le_div_of_nonneg_right hq_le hm_pos.le).trans hkm13
      have hq2m2_lb : (q : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
        calc (q : ℝ) ^ 2 / (m : ℝ) ^ 2 = ((q : ℝ) / (m : ℝ)) * ((q : ℝ) / (m : ℝ)) := by ring
          _ ≤ 1 * (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul hqm_le1 hqm_lb (by positivity) zero_le_one
          _ = (k : ℝ) ^ (-(1 / 3 : ℝ)) := one_mul _
      have hpos : (0 : ℝ) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      calc 3 * (q : ℝ) / (m : ℝ) + 5 * (q : ℝ) ^ 2 / (m : ℝ) ^ 2
          = 3 * ((q : ℝ) / (m : ℝ)) + 5 * ((q : ℝ) ^ 2 / (m : ℝ) ^ 2) := by ring
        _ ≤ 3 * (k : ℝ) ^ (-(1 / 3 : ℝ)) + 5 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by linarith
        _ ≤ 150 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by linarith
    have hexp_arith :
        -(150 * (k : ℝ) ^ (-(1 / 3 : ℝ))) ≤
          (∑ j ∈ Finset.range q, (u₁ j - u₁ j ^ 2)) +
            (∑ j ∈ Finset.range q, (u₂ j - u₂ j ^ 2)) := by
      have hsq1' : ∑ j ∈ Finset.range q, u₁ j ^ 2 ≤ (q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) := by
        linarith [hsq1_ub, show ((q : ℝ) ^ 3 / 3) / (m : ℝ) ^ 2 =
          (q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) by ring]
      have hsq2' : ∑ j ∈ Finset.range q, u₂ j ^ 2 ≤
          (q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) + 5 * (q : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
        linarith [hsq2_ub, show ((q : ℝ) ^ 3 / 3 + 5 * (q : ℝ) ^ 2) / (m : ℝ) ^ 2 =
          (q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) + 5 * (q : ℝ) ^ 2 / (m : ℝ) ^ 2 by ring]
      have hcub' : 2 * ((q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2)) ≤
          (q : ℝ) ^ 3 / ((m : ℝ) * ((m : ℝ) + (q : ℝ))) := by
        linarith [hcub_nonneg, show 2 * (q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) =
          2 * ((q : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2)) by ring]
      simp_rw [Finset.sum_sub_distrib]
      linarith
    exact (Real.exp_le_exp.mpr hexp_arith).trans hmul_exp
  have hcomb : (1 - 150 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (m : ℝ) ^ k ≤
      ((p.factorial * q.factorial : ℕ) : ℝ) * ((disjointMultisetPairs A p q).card : ℝ) := by
    have h1 : 1 - 150 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        Real.exp (-(150 * (k : ℝ) ^ (-(1 / 3 : ℝ)))) :=
      Real.one_sub_le_exp_neg _
    have h2 : (m : ℝ) ^ k * Real.exp (-(150 * (k : ℝ) ^ (-(1 / 3 : ℝ)))) ≤
        ((m + p - 1).descFactorial p : ℝ) * fallShift m q (r₀ + 1) := by
      have hpow_k : (m : ℝ) ^ k = (m : ℝ) ^ (p - q) * ((m : ℝ) ^ q * (m : ℝ) ^ q) := by
        rw [← pow_add, ← pow_add, show p - q + (q + q) = k by omega]
      rw [hpow_k, descFactorial_add_sub_one_eq_prod]
      have hprod_split := pow_sub_mul_prod_range_le hm_pos.le hqp
      have hprod2_nn : 0 ≤ fallShift m q (r₀ + 1) := fallShift_nonneg (by omega)
      calc (m : ℝ) ^ (p - q) * ((m : ℝ) ^ q * (m : ℝ) ^ q) *
            Real.exp (-(150 * (k : ℝ) ^ (-(1 / 3 : ℝ))))
          ≤ (m : ℝ) ^ (p - q) * ((m : ℝ) ^ q * (m : ℝ) ^ q) *
              ((∏ j ∈ Finset.range q, (1 + (j : ℝ) / (m : ℝ))) *
                (∏ j ∈ Finset.range q, (1 + ((j : ℝ) - ((r₀ : ℝ) + 1)) / (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        _ = ((m : ℝ) ^ (p - q) * ((m : ℝ) ^ q * ∏ j ∈ Finset.range q, (1 + (j : ℝ) / (m : ℝ)))) *
              ((m : ℝ) ^ q * ∏ j ∈ Finset.range q, (1 + ((j : ℝ) - ((r₀ : ℝ) + 1)) / (m : ℝ))) := by
            ring
        _ = ((m : ℝ) ^ (p - q) * ∏ j ∈ Finset.range q, ((m : ℝ) + (j : ℝ))) *
              fallShift m q (r₀ + 1) := by rw [hnorm1, hnorm2]
        _ ≤ (∏ j ∈ Finset.range p, ((m : ℝ) + (j : ℝ))) * fallShift m q (r₀ + 1) :=
            mul_le_mul_of_nonneg_right hprod_split hprod2_nn
    calc (1 - 150 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (m : ℝ) ^ k
        ≤ Real.exp (-(150 * (k : ℝ) ^ (-(1 / 3 : ℝ)))) * (m : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (m : ℝ) ^ k * Real.exp (-(150 * (k : ℝ) ^ (-(1 / 3 : ℝ)))) := mul_comm _ _
      _ ≤ ((m + p - 1).descFactorial p : ℝ) * fallShift m q (r₀ + 1) := h2
      _ ≤ ((p.factorial * q.factorial : ℕ) : ℝ) * ((disjointMultisetPairs A p q).card : ℝ) :=
          hprod_ge
  have hfac_pos : (0 : ℝ) < ((p.factorial * q.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)
  rw [show (1 - 150 * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
        ((m : ℝ) ^ k / ((p.factorial * q.factorial : ℕ) : ℝ)) =
      ((1 - 150 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (m : ℝ) ^ k) /
        ((p.factorial * q.factorial : ℕ) : ℝ) by ring,
    div_le_iff₀ hfac_pos, mul_comm ((disjointMultisetPairs A p q).card : ℝ)]
  exact hcomb

end Papers.arxiv_2105_03706
