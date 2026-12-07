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

public import Papers.arxiv_2105_03706.UpperBoundStats
import Papers.arxiv_2105_03706.GaussianCdf
import Papers.arxiv_2105_03706.SmallCardSplitCommon

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Balanced Coin-Flip Split Upper Bound for Lower-Mid $B_k[1]$ Sets

This module formalizes the random balanced-partition (coin-flip) Berry–Esseen upper bound for
$B_k[1]$ subsets $A \subseteq \{1, \dots, n\}$ in the lower-intermediate regime
$k^{4/3} (\log k)^2 \le |A| < k^{5/3}$ with $\delta = \mathrm{Var}(A) / n^2 \ge \pi / 24$ from
Section 2 (Theorem 1.6) of Johnston, Tait, and Timmons (`arXiv:2105.03706v2`),
replacing second-moment Chebyshev concentration with Hoeffding's Rademacher concentration bound.

## Main declarations

* `Papers.arxiv_2105_03706.card_pow_le_normal_upper_bound_one_of_mid_delta_ge_log_sq`:
  establishes
  `|A|^k ≤ ⌈k/2⌉! * ⌊k/2⌋! * √(π * k / 2) * (1 + 600 * k^(-1/3)) * n` for `10^40 ≤ k`, `1 ≤ n`,
  `k^(4/3) * (log k)^2 ≤ |A| < k^(5/3)`, and `π / 24 ≤ intVariance A / n^2` under standard Lean
  axioms.
-/

public section

namespace Papers.arxiv_2105_03706

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Hoeffding Concentration Bound for Rademacher Sums -/

private lemma exp_add_exp_neg_le (u : ℝ) :
    Real.exp u + Real.exp (-u) ≤ 2 * Real.exp (u ^ 2 / 2) := by
  let h : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp (2 * x) - (1 + x)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h ((1 - 2 * x) * Real.exp (2 * x) - 1) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id x).neg).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (Real.exp (2 * x) * 2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
    have hd3 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    convert (hd1.mul hd2).sub hd3 using 1
    ring
  have hh_nonpos : ∀ x : ℝ, 0 ≤ x → h x ≤ 0 := by
    intro x hx
    have hanti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
        (fun y _ ↦ (hh_deriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hh_deriv y).differentiableAt.differentiableWithinAt) ?_
      intro y _
      rw [(hh_deriv y).deriv]
      have h1 : 1 - 2 * y ≤ Real.exp (-2 * y) := by
        linarith [Real.add_one_le_exp (-2 * y)]
      have h2 : (1 - 2 * y) * Real.exp (2 * y) ≤ Real.exp (-2 * y) * Real.exp (2 * y) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * y)).le
      have h3 : Real.exp (-2 * y) * Real.exp (2 * y) = 1 := by
        rw [← Real.exp_add, show -2 * y + 2 * y = 0 by ring, Real.exp_zero]
      linarith
    have h0 : h 0 = 0 := by simp [h]
    exact (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx).trans_eq h0
  let g : ℝ → ℝ := fun x ↦ Real.exp (x - x ^ 2 / 2) + Real.exp (-x - x ^ 2 / 2)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.exp (-x - x ^ 2 / 2) * h x) x := fun x ↦ by
    have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (t - t ^ 2 / 2))
        (Real.exp (x - x ^ 2 / 2) * (1 - x)) x := ((hasDerivAt_id x).sub hd_sq).exp
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t - t ^ 2 / 2))
        (Real.exp (-x - x ^ 2 / 2) * (-1 - x)) x := (((hasDerivAt_id x).neg).sub hd_sq).exp
    convert hd1.add hd2 using 1
    have hexp : Real.exp (x - x ^ 2 / 2) = Real.exp (-x - x ^ 2 / 2) * Real.exp (2 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; dsimp only [h]; ring
  have hg_nonneg : ∀ x : ℝ, 0 ≤ x → g x ≤ 2 := by
    intro x hx
    have hanti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
        (fun y _ ↦ (hg_deriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [(hg_deriv y).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hh_nonpos y (interior_subset hy))
    have h0 : g 0 = 2 := by norm_num [g]
    exact (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx).trans_eq h0
  have hmain : ∀ x : ℝ, 0 ≤ x → Real.exp x + Real.exp (-x) ≤ 2 * Real.exp (x ^ 2 / 2) := by
    intro x hx
    have hmul := mul_le_mul_of_nonneg_right (hg_nonneg x hx) (Real.exp_pos (x ^ 2 / 2)).le
    dsimp only [g] at hmul
    rw [add_mul, ← Real.exp_add, ← Real.exp_add] at hmul
    simpa [sub_add_cancel] using hmul
  rcases le_total 0 u with hu | hu
  · exact hmain u hu
  · simpa [neg_sq, add_comm] using hmain (-u) (neg_nonneg.mpr hu)

private lemma sum_boolFun_exp_eq {α : Type*} [Fintype α] [DecidableEq α] (t : ℝ) (f : α → ℝ) :
    ∑ η : α → Bool, Real.exp (t * ∑ x : α, (if η x then (1 : ℝ) else -1) * f x) =
      ∏ x : α, (Real.exp (t * f x) + Real.exp (-(t * f x))) := by
  let g : α → Bool → ℝ := fun x b ↦ Real.exp ((if b then (1 : ℝ) else -1) * (t * f x))
  have hprod := Fintype.prod_sum g
  have hsum_b : ∀ x : α, ∑ b : Bool, g x b = Real.exp (t * f x) + Real.exp (-(t * f x)) :=
    fun x ↦ by simp [g]
  have hprod_η : ∀ η : α → Bool,
      ∏ x : α, g x (η x) = Real.exp (t * ∑ x : α, (if η x then (1 : ℝ) else -1) * f x) :=
    fun η ↦ by
      dsimp only [g]
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hsum_b, hprod_η] at hprod
  exact hprod.symm

private lemma sum_boolFun_exp_le {α : Type*} [Fintype α] [DecidableEq α] (t : ℝ) (f : α → ℝ)
    {C : ℝ} (hsum : ∑ x : α, f x ^ 2 ≤ C) :
    ∑ η : α → Bool, Real.exp (t * ∑ x : α, (if η x then (1 : ℝ) else -1) * f x) ≤
      (2 : ℝ) ^ Fintype.card α * Real.exp (t ^ 2 / 2 * C) := by
  rw [sum_boolFun_exp_eq]
  calc ∏ x : α, (Real.exp (t * f x) + Real.exp (-(t * f x)))
      ≤ ∏ x : α, (2 * Real.exp ((t * f x) ^ 2 / 2)) := by
        refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦
          exp_add_exp_neg_le (t * f x)
    _ = (2 : ℝ) ^ Fintype.card α * Real.exp (∑ x : α, (t * f x) ^ 2 / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]
    _ ≤ (2 : ℝ) ^ Fintype.card α * Real.exp (t ^ 2 / 2 * C) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have heq : ∑ x : α, (t * f x) ^ 2 / 2 = (t ^ 2 / 2) * ∑ x : α, f x ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma card_filter_sum_boolFun_gt_le_hoeffding {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hsum : ∑ x : α, f x ^ 2 ≤ C)
    [DecidablePred fun η : α → Bool ↦ r * √C < ∑ x : α, (if η x then (1 : ℝ) else -1) * f x] :
    ((Finset.univ.filter fun η : α → Bool ↦
        r * √C < ∑ x : α, (if η x then (1 : ℝ) else -1) * f x).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card α * Real.exp (-(r ^ 2 / 2)) := by
  let t : ℝ := r / √C
  let S := Finset.univ.filter fun η : α → Bool ↦
    r * √C < ∑ x : α, (if η x then (1 : ℝ) else -1) * f x
  have ht_pos : 0 < t := div_pos hr (Real.sqrt_pos.mpr hC)
  have htr : t * (r * √C) = r ^ 2 := by
    dsimp only [t]; field_simp [(Real.sqrt_pos.mpr hC).ne']
  have ht2C : t ^ 2 / 2 * C = r ^ 2 / 2 := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt hC.le]
    field_simp [hC.ne']
  have hmarkov : (S.card : ℝ) * Real.exp (r ^ 2) ≤
    (2 : ℝ) ^ Fintype.card α * Real.exp (r ^ 2 / 2) :=
    calc (S.card : ℝ) * Real.exp (r ^ 2)
        = ∑ _η ∈ S, Real.exp (r ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ η ∈ S, Real.exp (t * ∑ x : α, (if η x then (1 : ℝ) else -1) * f x) := by
          refine Finset.sum_le_sum fun η hη ↦ Real.exp_le_exp.mpr ?_
          rw [← htr]
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hη).2.le ht_pos.le
      _ ≤ ∑ η : α → Bool, Real.exp (t * ∑ x : α, (if η x then (1 : ℝ) else -1) * f x) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
      _ ≤ (2 : ℝ) ^ Fintype.card α * Real.exp (t ^ 2 / 2 * C) := sum_boolFun_exp_le t f hsum
      _ = (2 : ℝ) ^ Fintype.card α * Real.exp (r ^ 2 / 2) := by rw [ht2C]
  have hexp_pos : 0 < Real.exp (r ^ 2) := Real.exp_pos _
  calc (S.card : ℝ) ≤ ((2 : ℝ) ^ Fintype.card α * Real.exp (r ^ 2 / 2)) / Real.exp (r ^ 2) :=
        (le_div_iff₀ hexp_pos).mpr hmarkov
    _ = (2 : ℝ) ^ Fintype.card α * Real.exp (-(r ^ 2 / 2)) := by
        rw [mul_div_assoc, ← Real.exp_sub]
        congr 2; ring

private lemma card_filter_abs_sum_boolFun_gt_le_hoeffding {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hsum : ∑ x : α, f x ^ 2 ≤ C)
    [DecidablePred fun η : α → Bool ↦
      r * √C < |∑ x : α, (if η x then (1 : ℝ) else -1) * f x|] :
    ((Finset.univ.filter fun η : α → Bool ↦
        r * √C < |∑ x : α, (if η x then (1 : ℝ) else -1) * f x|).card : ℝ) ≤
      2 * (2 : ℝ) ^ Fintype.card α * Real.exp (-(r ^ 2 / 2)) := by
  classical
  let S := Finset.univ.filter fun η : α → Bool ↦
    r * √C < |∑ x : α, (if η x then (1 : ℝ) else -1) * f x|
  let Sp := Finset.univ.filter fun η : α → Bool ↦
    r * √C < ∑ x : α, (if η x then (1 : ℝ) else -1) * f x
  let Sn := Finset.univ.filter fun η : α → Bool ↦
    r * √C < ∑ x : α, (if η x then (1 : ℝ) else -1) * (-f x)
  have hsub : S ⊆ Sp ∪ Sn := by
    intro η hη
    have hlt := (Finset.mem_filter.mp hη).2
    rw [lt_abs] at hlt
    rcases hlt with hp | hn
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · have hneg : ∑ x : α, (if η x then (1 : ℝ) else -1) * (-f x) =
          -(∑ x : α, (if η x then (1 : ℝ) else -1) * f x) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hsum_neg : ∑ x : α, (-f x) ^ 2 ≤ C := by simpa [neg_sq] using hsum
  have h1 := card_filter_sum_boolFun_gt_le_hoeffding f hC hr hsum
  have h2 := card_filter_sum_boolFun_gt_le_hoeffding (-f) hC hr hsum_neg
  have hcard_le : (S.card : ℝ) ≤ (Sp.card : ℝ) + (Sn.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hSp_eq : Sp.card =
      (Finset.univ.filter fun η : α → Bool ↦
        r * √C < ∑ x : α, (if η x then (1 : ℝ) else -1) * f x).card := by
    congr 1
  have hSn_eq : Sn.card =
      (Finset.univ.filter fun η : α → Bool ↦
        r * √C < ∑ x : α, (if η x then (1 : ℝ) else -1) * (-f) x).card := by
    congr 1
  have hS_eq : S.card =
      (Finset.univ.filter fun η : α → Bool ↦
        r * √C < |∑ x : α, (if η x then (1 : ℝ) else -1) * f x|).card := by
    congr 1
  rw [← hS_eq]
  rw [← hSp_eq] at h1
  rw [← hSn_eq] at h2
  linarith

/-! ### 2. Balanced Coin-Flip Subsets and Moment Deviations -/

private noncomputable def splitRad (k : ℕ) : ℝ :=
  √((2 / 3 : ℝ) * Real.log (k : ℝ) + 4)

private lemma twenty_le_log_of_le {k : ℕ} (hk : 10 ^ 40 ≤ k) :
    (20 : ℝ) ≤ Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (Real.le_log_iff_exp_le hk_pos).mpr ?_
  have hexp3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexp20 : Real.exp (20 : ℝ) ≤ (3 : ℝ) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp3 20
  have hpow : (3 : ℝ) ^ 20 ≤ (10 : ℝ) ^ 40 := by norm_num
  have h10k : (10 : ℝ) ^ 40 ≤ (k : ℝ) := by exact_mod_cast hk
  exact hexp20.trans (hpow.trans h10k)

private lemma splitRad_pos {k : ℕ} (hk : 10 ^ 40 ≤ k) : 0 < splitRad k := by
  have hlog : 0 ≤ Real.log (k : ℝ) := (by norm_num : (0 : ℝ) ≤ 20).trans (twenty_le_log_of_le hk)
  exact Real.sqrt_pos.mpr (by linarith)

private lemma splitRad_le_log {k : ℕ} (hk : 10 ^ 40 ≤ k) :
    splitRad k ≤ Real.log (k : ℝ) := by
  have hlog : (20 : ℝ) ≤ Real.log (k : ℝ) := twenty_le_log_of_le hk
  have hsq_le : (2 / 3 : ℝ) * Real.log (k : ℝ) + 4 ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
  calc splitRad k = √((2 / 3 : ℝ) * Real.log (k : ℝ) + 4) := rfl
    _ ≤ √((Real.log (k : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.log (k : ℝ) := Real.sqrt_sq (by linarith)

private lemma splitRad_div_sqrt_card_le {k : ℕ} (hk : 10 ^ 40 ≤ k) {A : Finset ℤ}
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ)) :
    splitRad k / √(A.card : ℝ) ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (20 : ℝ) ≤ Real.log (k : ℝ) := twenty_le_log_of_le hk
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hden : (k : ℝ) ^ (2 / 3 : ℝ) * Real.log (k : ℝ) ≤ √(A.card : ℝ) := by
    have h := Real.sqrt_le_sqrt hm_lo
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlog_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hk_pos.le, show (4 / 3 : ℝ) * (1 / 2 : ℝ) = 2 / 3 by norm_num] at h
    exact h
  have hrad := splitRad_le_log hk
  calc splitRad k / √(A.card : ℝ)
      ≤ Real.log (k : ℝ) / ((k : ℝ) ^ (2 / 3 : ℝ) * Real.log (k : ℝ)) :=
        div_le_div₀ (by positivity) hrad (by positivity) hden
    _ = ((k : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by field_simp [hlog_pos.ne']
    _ = (k : ℝ) ^ (-(2 / 3 : ℝ)) := (Real.rpow_neg hk_pos.le (2 / 3)).symm

private lemma splitRad_sq_div_card_le {k : ℕ} (hk : 10 ^ 40 ≤ k) {A : Finset ℤ}
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ)) :
    splitRad k ^ 2 / (A.card : ℝ) ≤ (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (20 : ℝ) ≤ Real.log (k : ℝ) := twenty_le_log_of_le hk
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hrad_sq : splitRad k ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (splitRad_pos hk).le (splitRad_le_log hk) 2
  calc splitRad k ^ 2 / (A.card : ℝ)
      ≤ (Real.log (k : ℝ)) ^ 2 / ((k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2) :=
        div_le_div₀ (sq_nonneg _) hrad_sq (by positivity) hm_lo
    _ = ((k : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by field_simp [hlog_pos.ne']
    _ = (k : ℝ) ^ (-(4 / 3 : ℝ)) := (Real.rpow_neg hk_pos.le (4 / 3)).symm

private lemma two_mul_exp_neg_half_splitRad_sq_le {k : ℕ} (hk : 10 ^ 40 ≤ k) :
    2 * Real.exp (-(splitRad k ^ 2 / 2)) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 ≤ Real.log (k : ℝ) := (by norm_num : (0 : ℝ) ≤ 20).trans (twenty_le_log_of_le hk)
  have hsq : splitRad k ^ 2 = (2 / 3 : ℝ) * Real.log (k : ℝ) + 4 :=
    Real.sq_sqrt (by linarith)
  have hexp_eq : Real.exp (-(splitRad k ^ 2 / 2)) =
      (k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-2) := by
    rw [hsq, show -(((2 / 3 : ℝ) * Real.log (k : ℝ) + 4) / 2) =
        Real.log (k : ℝ) * (-(1 / 3 : ℝ)) + (-2) by ring, Real.exp_add,
      ← Real.rpow_def_of_pos hk_pos]
  have hexp1 : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : 4 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hexp_neg2 : 2 * Real.exp (-2) ≤ 1 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 2)⁻¹ ≤ 1 / 4 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp2.le
    linarith
  rw [hexp_eq]
  calc 2 * ((k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-2))
      = (k : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * Real.exp (-2)) := by ring
    _ ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp_neg2 (by positivity)
    _ = (k : ℝ) ^ (-(1 / 3 : ℝ)) := mul_one _

private def isGoodSplitMid (k n : ℕ) (A : Finset ℤ) (η : ↥A → Bool) : Prop :=
  |signedBoolSum η fun _ ↦ 1| ≤ splitRad k * √(A.card : ℝ) ∧
  |signedBoolSum η fun x ↦ (x : ℝ) - intMean A| ≤
    splitRad k * √((A.card : ℝ) * intVariance A) ∧
  |signedBoolSum η fun x ↦ ((x : ℝ) - intMean A) ^ 2| ≤
    splitRad k * (n : ℝ) * √((A.card : ℝ) * intVariance A)

private lemma isGoodSplitMid_boolFlip {k n : ℕ} {A : Finset ℤ} {η : ↥A → Bool} :
    isGoodSplitMid k n A (boolFlip η) ↔ isGoodSplitMid k n A η := by
  simp [isGoodSplitMid, signedBoolSum_boolFlip, abs_neg]

private lemma card_bad_boolFun_le_mid {k : ℕ} (hk : 10 ^ 40 ≤ k) {A : Finset ℤ} (f : ↥A → ℝ)
    {C : ℝ} (hC : 0 < C) (hsum : ∑ x : ↥A, f x ^ 2 ≤ C)
    [DecidablePred fun η : ↥A → Bool ↦ splitRad k * √C < |signedBoolSum η f|] :
    ((Finset.univ.filter fun η : ↥A → Bool ↦
        splitRad k * √C < |signedBoolSum η f|).card : ℝ) ≤
      (2 : ℝ) ^ A.card * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have h := card_filter_abs_sum_boolFun_gt_le_hoeffding f hC (splitRad_pos hk) hsum
  rw [Fintype.card_coe] at h
  have hfilt : (Finset.univ.filter fun η : ↥A → Bool ↦ splitRad k * √C < |signedBoolSum η f|) =
      Finset.univ.filter fun η : ↥A → Bool ↦
        splitRad k * √C < |∑ x : ↥A, (if η x then (1 : ℝ) else -1) * f x| :=
    Finset.filter_congr fun η _ ↦ by rw [signedBoolSum_def]
  rw [hfilt]
  refine h.trans ?_
  calc 2 * (2 : ℝ) ^ A.card * Real.exp (-(splitRad k ^ 2 / 2))
      = (2 : ℝ) ^ A.card * (2 * Real.exp (-(splitRad k ^ 2 / 2))) := by ring
    _ ≤ (2 : ℝ) ^ A.card * (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (two_mul_exp_neg_half_splitRad_sq_le hk) (by positivity)

private lemma card_goodSplitMid_ge {k n : ℕ} (hk : 10 ^ 40 ≤ k) (hn : 1 ≤ n) {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (hAne : A.Nonempty) (hvar : 0 < intVariance A)
    [DecidablePred (isGoodSplitMid k n A)] :
    (2 : ℝ) ^ A.card * (1 - 3 * (k : ℝ) ^ (-(1 / 3 : ℝ))) ≤
      ((Finset.univ.filter (isGoodSplitMid k n A)).card : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hbad1 := card_bad_boolFun_le_mid hk (fun _ : ↥A ↦ (1 : ℝ)) hm_pos (le_of_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, one_pow,
      mul_one]))
  have hbad2 := card_bad_boolFun_le_mid hk (fun x : ↥A ↦ (x : ℝ) - intMean A) (by positivity)
    (le_of_eq (sum_sq_sub_intMean_coe_eq A))
  have hsum3 : ∑ x : ↥A, (((x : ℝ) - intMean A) ^ 2) ^ 2 ≤
      (n : ℝ) ^ 2 * ((A.card : ℝ) * intVariance A) := by
    rw [← sum_sq_sub_intMean_coe_eq A, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hsq : ((x : ℝ) - intMean A) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_intMean_le_natCast hA x.2) 2
    rw [sq (((x : ℝ) - intMean A) ^ 2)]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hbad3 := card_bad_boolFun_le_mid hk (fun x : ↥A ↦ ((x : ℝ) - intMean A) ^ 2)
    (by positivity : 0 < (n : ℝ) ^ 2 * ((A.card : ℝ) * intVariance A)) hsum3
  simp_rw [show √((n : ℝ) ^ 2 * ((A.card : ℝ) * intVariance A)) =
      (n : ℝ) * √((A.card : ℝ) * intVariance A) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le], ← mul_assoc] at hbad3
  let Good := Finset.univ.filter (isGoodSplitMid k n A)
  let Bad1 := Finset.univ.filter fun η : ↥A → Bool ↦
    splitRad k * √(A.card : ℝ) < |signedBoolSum η fun _ ↦ 1|
  let Bad2 := Finset.univ.filter fun η : ↥A → Bool ↦
    splitRad k * √((A.card : ℝ) * intVariance A) < |signedBoolSum η fun x ↦ (x : ℝ) - intMean A|
  let Bad3 := Finset.univ.filter fun η : ↥A → Bool ↦
    splitRad k * (n : ℝ) * √((A.card : ℝ) * intVariance A) <
      |signedBoolSum η fun x ↦ ((x : ℝ) - intMean A) ^ 2|
  have hcompl_sub : Goodᶜ ⊆ Bad1 ∪ (Bad2 ∪ Bad3) := fun η hη ↦ by
    simp only [Good, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      isGoodSplitMid, not_and_or, not_le] at hη
    rcases hη with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
  have hcompl_le : (Goodᶜ.card : ℝ) ≤ (Bad1.card : ℝ) + ((Bad2.card : ℝ) + (Bad3.card : ℝ)) := by
    exact_mod_cast (Finset.card_le_card hcompl_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have htot : (Good.card : ℝ) + (Goodᶜ.card : ℝ) = (2 : ℝ) ^ A.card := by
    exact_mod_cast (by rw [Finset.card_add_card_compl, Fintype.card_eq_nat_card,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] :
      Good.card + Goodᶜ.card = 2 ^ A.card)
  change _ ≤ (Good.card : ℝ); linarith

/-! ### 3. Quantitative Bounds on Good Splits -/

private lemma card_pos_of_mid_lo {k : ℕ} (hk : 10 ^ 40 ≤ k) {A : Finset ℤ}
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ)) :
    (0 : ℝ) < (A.card : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (20 : ℝ) ≤ Real.log (k : ℝ) := twenty_le_log_of_le hk
  exact lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_pos (by linarith))) hm_lo

private lemma goodSplitMid_posSub_card_bounds {k n : ℕ} (hk : 10 ^ 40 ≤ k) {A : Finset ℤ}
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ)) {η : ↥A → Bool}
    (hη : isGoodSplitMid k n A η) :
    (1 - (k : ℝ) ^ (-(2 / 3 : ℝ))) * ((A.card : ℝ) / 2) ≤ ((posSub A η).card : ℝ) ∧
    ((posSub A η).card : ℝ) ≤ (1 + (k : ℝ) ^ (-(2 / 3 : ℝ))) * ((A.card : ℝ) / 2) ∧
    (A.card : ℝ) / 4 ≤ ((posSub A η).card : ℝ) ∧ (posSub A η).Nonempty := by
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := card_pos_of_mid_lo hk hm_lo
  have hs : 0 < √(A.card : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hS1_bd : |signedBoolSum η fun _ ↦ 1| ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) * (A.card : ℝ) := by
    calc |signedBoolSum η fun _ ↦ 1| ≤ splitRad k * √(A.card : ℝ) := hη.1
      _ = (splitRad k / √(A.card : ℝ)) * (√(A.card : ℝ) * √(A.card : ℝ)) := by
          field_simp [hs.ne']
      _ = (splitRad k / √(A.card : ℝ)) * (A.card : ℝ) := by
          rw [Real.mul_self_sqrt hm_pos.le]
      _ ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right (splitRad_div_sqrt_card_le hk hm_lo) hm_pos.le
  obtain ⟨hS1_lo, hS1_hi⟩ := abs_le.mp hS1_bd
  have hcard := card_posSub_eq A η
  have hk12 : 10 ^ 12 ≤ k := by omega
  have hu2 : (k : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / 2 := by
    have h1 := rpow_neg_two_thirds_le hk12
    have h2 := rpow_neg_third_le_ten_neg_four hk12
    linarith
  have hq : (A.card : ℝ) / 4 ≤ ((posSub A η).card : ℝ) := by nlinarith
  refine ⟨by linarith, by linarith, hq, Finset.card_pos.mp ?_⟩
  exact_mod_cast (show (0 : ℝ) < ((posSub A η).card : ℝ) by linarith)

private lemma goodSplitMid_card_pow_mul_ge {k n : ℕ} (hk : 10 ^ 40 ≤ k) {A : Finset ℤ}
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ)) {η : ↥A → Bool}
    (hη : isGoodSplitMid k n A η) :
    ((A.card : ℝ) / 2) ^ k * (1 - (k : ℝ) ^ (-(1 / 3 : ℝ))) ≤
      ((posSub A η).card : ℝ) ^ ((k + 1) / 2) * ((negSub A η).card : ℝ) ^ (k / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := card_pos_of_mid_lo hk hm_lo
  set p := (k + 1) / 2; set q := k / 2; set r := k % 2
  have hp_eq : p = q + r := by omega
  have hk_eq : 2 * q + r = k := by omega
  set m : ℝ := (A.card : ℝ); set S₁ : ℝ := signedBoolSum η fun _ ↦ 1
  have hm₁ : ((posSub A η).card : ℝ) = (m + S₁) / 2 := card_posSub_eq A η
  have hm₂ : ((negSub A η).card : ℝ) = (m - S₁) / 2 := by
    rw [negSub_eq_posSub_boolFlip, card_posSub_eq, signedBoolSum_boolFlip, sub_eq_add_neg]
  have hx_le : (S₁ / m) ^ 2 ≤ (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
    have hS1_sq : S₁ ^ 2 ≤ splitRad k ^ 2 * m := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hη.1 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hm_pos.le] at hsq
    calc (S₁ / m) ^ 2 = S₁ ^ 2 / m ^ 2 := by ring
      _ ≤ (splitRad k ^ 2 * m) / m ^ 2 := div_le_div_of_nonneg_right hS1_sq (sq_nonneg _)
      _ = splitRad k ^ 2 / m := by field_simp [hm_pos.ne']
      _ ≤ (k : ℝ) ^ (-(4 / 3 : ℝ)) := splitRad_sq_div_card_le hk hm_lo
  have hx1 : (S₁ / m) ^ 2 ≤ 1 := hx_le.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num))
  have hprod_eq : ((posSub A η).card : ℝ) * ((negSub A η).card : ℝ) =
      (m / 2) ^ 2 * (1 - (S₁ / m) ^ 2) := by
    rw [hm₁, hm₂]; field_simp; ring
  have hk12 : 10 ^ 12 ≤ k := by omega
  have hu := rpow_neg_third_le_ten_neg_four hk12
  have hq_nn : 0 ≤ (m / 2) ^ (2 * q) * (1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))) :=
    mul_nonneg (by positivity) (by linarith)
  have hq_pow : (m / 2) ^ (2 * q) * (1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))) ≤
      (((posSub A η).card : ℝ) * ((negSub A η).card : ℝ)) ^ q := by
    have hbern := one_sub_mul_le_pow hx1 q
    have hq_le : (q : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 : ℝ) * (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * q ≤ k)
      linarith
    have hk43_eq : (k : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) = (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; congr 1; norm_num
    have hqx : (q : ℝ) * (S₁ / m) ^ 2 ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
      (mul_le_mul hq_le hx_le (sq_nonneg _) (by positivity)).trans_eq
        (by rw [div_mul_eq_mul_div, hk43_eq]; ring)
    rw [hprod_eq, mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hr_pow : (m / 2) ^ r * (1 - (k : ℝ) ^ (-(2 / 3 : ℝ))) ≤ ((posSub A η).card : ℝ) ^ r := by
    obtain ⟨hp_lo, _, _, _⟩ := goodSplitMid_posSub_card_bounds hk hm_lo hη
    rcases Nat.mod_two_eq_zero_or_one k with hr0 | hr1
    · dsimp only [r]; rw [hr0, pow_zero, pow_zero, one_mul]
      linarith [show 0 ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) by positivity]
    · dsimp only [r]; rw [hr1, pow_one, pow_one, mul_comm]; exact hp_lo
  have hcombine : 1 - (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (1 - (k : ℝ) ^ (-(2 / 3 : ℝ))) * (1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have h2 := rpow_neg_two_thirds_le hk12
    nlinarith [show 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) by positivity,
      show 0 ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) by positivity]
  have hmul := mul_le_mul hr_pow hq_pow hq_nn (by positivity)
  rw [show ((posSub A η).card : ℝ) ^ r *
      (((posSub A η).card : ℝ) * ((negSub A η).card : ℝ)) ^ q =
      ((posSub A η).card : ℝ) ^ p * ((negSub A η).card : ℝ) ^ q by
        rw [mul_pow, hp_eq, pow_add]; ring,
    show ((m / 2) ^ r * (1 - (k : ℝ) ^ (-(2 / 3 : ℝ)))) *
      ((m / 2) ^ (2 * q) * (1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)))) =
      (m / 2) ^ k * ((1 - (k : ℝ) ^ (-(2 / 3 : ℝ))) *
        (1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)))) by
        rw [← hk_eq, add_comm (2 * q) r, pow_add]; ring] at hmul
  exact (mul_le_mul_of_nonneg_left hcombine (by positivity)).trans hmul

private lemma goodSplitMid_mean_shift_le {k n : ℕ} (hk : 10 ^ 40 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ)) {η : ↥A → Bool}
    (hη : isGoodSplitMid k n A η) :
    |((((k + 1) / 2 : ℕ) : ℝ) * intMean (posSub A η) -
        ((k / 2 : ℕ) : ℝ) * intMean (negSub A η)) -
      ((((k + 1) / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) * intMean A| ≤
      (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := card_pos_of_mid_lo hk hm_lo
  have hAne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hm_pos)
  obtain ⟨_, _, hm₁4, hpos_ne⟩ := goodSplitMid_posSub_card_bounds hk hm_lo hη
  obtain ⟨_, _, hm₂4, hneg_ne⟩ :=
    goodSplitMid_posSub_card_bounds hk hm_lo (isGoodSplitMid_boolFlip.mpr hη)
  rw [← negSub_eq_posSub_boolFlip] at hm₂4 hneg_ne
  set p := (k + 1) / 2; set q := k / 2
  set S₂ := signedBoolSum η fun x ↦ (x : ℝ) - intMean A
  have hmean₁ : intMean (posSub A η) - intMean A = S₂ / (2 * ((posSub A η).card : ℝ)) := by
    have hsum := sum_sub_const_eq_card_mul_intMean_sub hpos_ne (intMean A)
    rw [sum_sub_intMean_posSub hAne η] at hsum; exact (eq_div_iff (by linarith)).mpr (by linarith)
  have hmean₂ : intMean (negSub A η) - intMean A = -S₂ / (2 * ((negSub A η).card : ℝ)) := by
    have hsum := sum_sub_const_eq_card_mul_intMean_sub hneg_ne (intMean A)
    rw [negSub_eq_posSub_boolFlip, sum_sub_intMean_posSub hAne (boolFlip η),
      signedBoolSum_boolFlip, ← negSub_eq_posSub_boolFlip] at hsum
    exact (eq_div_iff (by linarith)).mpr (by linarith)
  have hdelta_eq : ((p : ℝ) * intMean (posSub A η) - (q : ℝ) * intMean (negSub A η)) -
      ((p : ℝ) - (q : ℝ)) * intMean A = ((p : ℝ) / (2 * ((posSub A η).card : ℝ)) +
        (q : ℝ) / (2 * ((negSub A η).card : ℝ))) * S₂ := by
    rw [show ((p : ℝ) * intMean (posSub A η) - (q : ℝ) * intMean (negSub A η)) -
          ((p : ℝ) - (q : ℝ)) * intMean A =
        (p : ℝ) * (intMean (posSub A η) - intMean A) -
          (q : ℝ) * (intMean (negSub A η) - intMean A) by ring, hmean₁, hmean₂]; ring
  have hcoeff_le : (p : ℝ) / (2 * ((posSub A η).card : ℝ)) +
      (q : ℝ) / (2 * ((negSub A η).card : ℝ)) ≤ 2 * (k : ℝ) / (A.card : ℝ) := by
    have hpq : (p : ℝ) + (q : ℝ) = (k : ℝ) := by exact_mod_cast ceil_half_add_floor_half k
    calc (p : ℝ) / (2 * ((posSub A η).card : ℝ)) + (q : ℝ) / (2 * ((negSub A η).card : ℝ))
        ≤ (p : ℝ) / ((A.card : ℝ) / 2) + (q : ℝ) / ((A.card : ℝ) / 2) :=
          add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
      _ = 2 * (k : ℝ) / (A.card : ℝ) := by rw [← hpq]; ring
  have hvar_quarter : intVariance A ≤ (n : ℝ) ^ 2 / 4 := by
    have hq := intVariance_div_sq_le_quarter hA
    rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hn))] at hq; linarith
  have hsqrt_le : √((A.card : ℝ) * intVariance A) ≤ √(A.card : ℝ) * (n : ℝ) / 2 :=
    (Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hvar_quarter hm_pos.le]) :
      √((A.card : ℝ) * intVariance A) ≤ √((A.card : ℝ) * ((n : ℝ) / 2) ^ 2)).trans_eq
      (by rw [Real.sqrt_mul hm_pos.le, Real.sqrt_sq (by positivity), mul_div_assoc])
  have hk_ratio : (k : ℝ) * splitRad k / √(A.card : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
    calc (k : ℝ) * splitRad k / √(A.card : ℝ)
        = (k : ℝ) * (splitRad k / √(A.card : ℝ)) := by ring
      _ ≤ (k : ℝ) * (k : ℝ) ^ (-(2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (splitRad_div_sqrt_card_le hk hm_lo) hk_pos.le
      _ = (k : ℝ) ^ (1 / 3 : ℝ) := by
          nth_rw 1 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; congr 1; norm_num
  have hS2_le := hη.2.1.trans (mul_le_mul_of_nonneg_left hsqrt_le (splitRad_pos hk).le)
  have hm_sqrt : √(A.card : ℝ) * (A.card : ℝ)⁻¹ = (√(A.card : ℝ))⁻¹ := by
    have hs_pos : 0 < √(A.card : ℝ) := Real.sqrt_pos.mpr hm_pos
    nth_rw 2 [← Real.mul_self_sqrt hm_pos.le]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  have hcoeff_nn : 0 ≤ (p : ℝ) / (2 * ((posSub A η).card : ℝ)) +
      (q : ℝ) / (2 * ((negSub A η).card : ℝ)) := by positivity
  rw [hdelta_eq, abs_mul, abs_of_nonneg hcoeff_nn]
  calc ((p : ℝ) / (2 * ((posSub A η).card : ℝ)) +
          (q : ℝ) / (2 * ((negSub A η).card : ℝ))) * |S₂|
      ≤ (2 * (k : ℝ) / (A.card : ℝ)) * (splitRad k * (√(A.card : ℝ) * (n : ℝ) / 2)) :=
        mul_le_mul hcoeff_le hS2_le (abs_nonneg _) (by positivity)
    _ = (k : ℝ) * splitRad k * (√(A.card : ℝ) * (A.card : ℝ)⁻¹) * (n : ℝ) := by ring
    _ = ((k : ℝ) * splitRad k / √(A.card : ℝ)) * (n : ℝ) := by
        rw [hm_sqrt, ← div_eq_mul_inv]
    _ ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hk_ratio (Nat.cast_nonneg n)

private lemma goodSplitMid_posSub_intVariance_bounds {k n : ℕ} (hk : 10 ^ 40 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ))
    (hδ : Real.pi / 24 ≤ intVariance A / (n : ℝ) ^ 2) {η : ↥A → Bool}
    (hη : isGoodSplitMid k n A η) :
    (1 - 6 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * intVariance A ≤ intVariance (posSub A η) ∧
    intVariance (posSub A η) ≤ (1 + 5 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * intVariance A := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := card_pos_of_mid_lo hk hm_lo
  have hAne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hm_pos)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hvar_pos : 0 < intVariance A :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hn_pos)).mp (by linarith)
  have hn_le_3v : (n : ℝ) ≤ 3 * √(intVariance A) := by
    have hn2_le : (n : ℝ) ^ 2 ≤ 8 * intVariance A := by
      have h1 : (1 / 8 : ℝ) ≤ intVariance A / (n : ℝ) ^ 2 := by linarith
      rw [le_div_iff₀ (sq_pos_of_pos hn_pos)] at h1; linarith
    have hsq := Real.sqrt_le_sqrt hn2_le
    rw [Real.sqrt_sq hn_pos.le, Real.sqrt_mul (by norm_num)] at hsq
    have h8 : √8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith [mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg (intVariance A))]
  have hS3_bd : |signedBoolSum η fun x ↦ ((x : ℝ) - intMean A) ^ 2| ≤
      3 * (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((A.card : ℝ) * intVariance A) := by
    have hs_pos : 0 < √(A.card : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hdm : (splitRad k / √(A.card : ℝ)) * (A.card : ℝ) = splitRad k * √(A.card : ℝ) := by
      calc (splitRad k / √(A.card : ℝ)) * (A.card : ℝ)
          = (splitRad k / √(A.card : ℝ)) * (√(A.card : ℝ) * √(A.card : ℝ)) := by
            rw [Real.mul_self_sqrt hm_pos.le]
        _ = splitRad k * √(A.card : ℝ) := by field_simp [hs_pos.ne']
    have hsqV : √(intVariance A) * √(intVariance A) = intVariance A :=
      Real.mul_self_sqrt hvar_pos.le
    calc |signedBoolSum η fun x ↦ ((x : ℝ) - intMean A) ^ 2|
        ≤ splitRad k * (n : ℝ) * √((A.card : ℝ) * intVariance A) := hη.2.2
      _ ≤ splitRad k * (3 * √(intVariance A)) * √((A.card : ℝ) * intVariance A) := by
          gcongr; exact (splitRad_pos hk).le
      _ = 3 * (splitRad k / √(A.card : ℝ)) * ((A.card : ℝ) * intVariance A) := by
          rw [Real.sqrt_mul hm_pos.le]
          linear_combination 3 * splitRad k * √(A.card : ℝ) * hsqV - 3 * intVariance A * hdm
      _ ≤ 3 * (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((A.card : ℝ) * intVariance A) := by
          gcongr; exact splitRad_div_sqrt_card_le hk hm_lo
  obtain ⟨hp_lo, hp_hi, hm₁4, hpos_ne⟩ := goodSplitMid_posSub_card_bounds hk hm_lo hη
  have hm₁_pos : (0 : ℝ) < ((posSub A η).card : ℝ) := by linarith
  set S₂ := signedBoolSum η fun x ↦ (x : ℝ) - intMean A
  set S₃ := signedBoolSum η fun x ↦ ((x : ℝ) - intMean A) ^ 2
  have hS2_bd : S₂ ^ 2 / (4 * ((posSub A η).card : ℝ)) ≤
      (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((A.card : ℝ) * intVariance A) := by
    have hS2_sq : S₂ ^ 2 ≤ splitRad k ^ 2 * ((A.card : ℝ) * intVariance A) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hη.2.1 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hrad_le : splitRad k ^ 2 / (A.card : ℝ) ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) :=
      (splitRad_sq_div_card_le hk hm_lo).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num))
    calc S₂ ^ 2 / (4 * ((posSub A η).card : ℝ)) ≤ S₂ ^ 2 / (4 * ((A.card : ℝ) / 4)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ ≤ (splitRad k ^ 2 * ((A.card : ℝ) * intVariance A)) / (A.card : ℝ) :=
          (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hS2_sq hm_pos.le)
      _ = (splitRad k ^ 2 / (A.card : ℝ)) * ((A.card : ℝ) * intVariance A) :=
          (div_mul_eq_mul_div _ _ _).symm
      _ ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((A.card : ℝ) * intVariance A) :=
          mul_le_mul_of_nonneg_right hrad_le (by positivity)
  have hpos_id : ((posSub A η).card : ℝ) * intVariance (posSub A η) =
      ((A.card : ℝ) * intVariance A + S₃) / 2 - S₂ ^ 2 / (4 * ((posSub A η).card : ℝ)) := by
    have hpar := sum_sq_sub_eq_card_mul_intVariance_add hpos_ne (intMean A)
    have hsum1 := sum_sq_sub_intMean_posSub A η
    have hmean1 : ((posSub A η).card : ℝ) * (intMean (posSub A η) - intMean A) = S₂ / 2 := by
      rw [← sum_sub_const_eq_card_mul_intMean_sub hpos_ne (intMean A)]
      exact sum_sub_intMean_posSub hAne η
    have hsq1 : ((posSub A η).card : ℝ) * (intMean (posSub A η) - intMean A) ^ 2 =
        S₂ ^ 2 / (4 * ((posSub A η).card : ℝ)) :=
      (eq_div_iff (by positivity)).mpr (by linarith [show (((posSub A η).card : ℝ) *
        (intMean (posSub A η) - intMean A)) ^ 2 = (S₂ / 2) ^ 2 by rw [hmean1]])
    linarith
  obtain ⟨hS3_lo, hS3_hi⟩ := abs_le.mp hS3_bd
  have hk12 : 10 ^ 12 ≤ k := by omega
  have hu2_le : (k : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / 100 := by
    have h1 := rpow_neg_two_thirds_le hk12
    have h2 := rpow_neg_third_le_ten_neg_four hk12
    linarith
  have hu2_nn : 0 ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  have h16 : (1 - 6 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * (1 + (k : ℝ) ^ (-(2 / 3 : ℝ))) ≤
      1 - 5 * (k : ℝ) ^ (-(2 / 3 : ℝ)) := by nlinarith
  have h35 : 1 + 3 * (k : ℝ) ^ (-(2 / 3 : ℝ)) ≤
      (1 + 5 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * (1 - (k : ℝ) ^ (-(2 / 3 : ℝ))) := by nlinarith
  have hmv_nn : 0 ≤ (A.card : ℝ) * intVariance A / 2 := by positivity
  constructor
  · rw [← mul_le_mul_iff_right₀ hm₁_pos]
    have hmul_hi : (1 - 6 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * intVariance A * ((posSub A η).card : ℝ) ≤
        ((1 - 6 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * (1 + (k : ℝ) ^ (-(2 / 3 : ℝ)))) *
          ((A.card : ℝ) * intVariance A / 2) :=
      (mul_le_mul_of_nonneg_left hp_hi (mul_nonneg (by linarith) hvar_pos.le)).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_right h16 hmv_nn]
  · rw [← mul_le_mul_iff_right₀ hm₁_pos]
    have hS2_nn : 0 ≤ S₂ ^ 2 / (4 * ((posSub A η).card : ℝ)) := by positivity
    have hmul_lo : ((1 + 5 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * (1 - (k : ℝ) ^ (-(2 / 3 : ℝ)))) *
          ((A.card : ℝ) * intVariance A / 2) ≤
        (1 + 5 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * intVariance A * ((posSub A η).card : ℝ) :=
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hp_lo (by positivity))
    linarith [mul_le_mul_of_nonneg_right h35 hmv_nn]

/-! ### 4. Product Berry–Esseen Approximation and Shifted Gaussian Window -/

private lemma goodSplitMid_prod_kolmogorov_le {k n : ℕ} (hk : 10 ^ 40 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ))
    (hδ : Real.pi / 24 ≤ intVariance A / (n : ℝ) ^ 2)
    {η : ↥A → Bool} (hη : isGoodSplitMid k n A η) :
    let p := (k + 1) / 2; let q := k / 2
    let P := (sidonSampleMeasure p (posSub A η)).prod (sidonSampleMeasure q (negSub A η))
    let σ := √((p : ℝ) * intVariance (posSub A η) + (q : ℝ) * intVariance (negSub A η))
    sSup (Set.range fun x : ℝ ↦
        |P.real {ab | sumRV p (posSub A η) ab.1 - sumRV q (negSub A η) ab.2 ≤ x} -
          cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) x|) ≤
      (540 / 7 : ℝ) / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ∧
    (999 / 1000 : ℝ) * (k : ℝ) * intVariance A ≤ σ ^ 2 ∧
    σ ^ 2 ≤ (1 + 5 * (k : ℝ) ^ (-(2 / 3 : ℝ))) * (k : ℝ) * intVariance A := by
  intro p q P σ
  have hp1 : 1 ≤ p := by dsimp only [p]; omega
  have hq1 : 1 ≤ q := by dsimp only [q]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar_pos : 0 < intVariance A :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hn_pos)).mp (by linarith [Real.pi_gt_three])
  obtain ⟨_, _, _, hpos_ne⟩ := goodSplitMid_posSub_card_bounds hk hm_lo hη
  have hneg_ne : (negSub A η).Nonempty := by
    rw [negSub_eq_posSub_boolFlip]
    exact (goodSplitMid_posSub_card_bounds hk hm_lo (isGoodSplitMid_boolFlip.mpr hη)).2.2.2
  have hne1 : Nonempty ↥(posSub A η) := hpos_ne.to_subtype
  have hne2 : Nonempty ↥(negSub A η) := hneg_ne.to_subtype
  obtain ⟨hv1_lo, hv1_hi⟩ := goodSplitMid_posSub_intVariance_bounds hk hn hm_lo hδ hη
  obtain ⟨hv2_lo, hv2_hi⟩ :=
    goodSplitMid_posSub_intVariance_bounds hk hn hm_lo hδ (isGoodSplitMid_boolFlip.mpr hη)
  rw [← negSub_eq_posSub_boolFlip] at hv2_lo hv2_hi
  have hk12 : 10 ^ 12 ≤ k := by omega
  have hu := rpow_neg_third_le_ten_neg_four hk12; have hu2 := rpow_neg_two_thirds_le hk12
  have hv1_999 : (999 / 1000 : ℝ) * intVariance A ≤ intVariance (posSub A η) :=
    (mul_le_mul_of_nonneg_right (by linarith) hvar_pos.le).trans hv1_lo
  have hv2_999 : (999 / 1000 : ℝ) * intVariance A ≤ intVariance (negSub A η) :=
    (mul_le_mul_of_nonneg_right (by linarith) hvar_pos.le).trans hv2_lo
  have hv1_pos : 0 < intVariance (posSub A η) := by linarith
  have hv2_pos : 0 < intVariance (negSub A η) := by linarith
  let P₁ := sidonSampleMeasure p (posSub A η); let P₂ := sidonSampleMeasure q (negSub A η)
  let Y₁ : (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η)) → ℝ :=
    fun ab ↦ sumRV p (posSub A η) ab.1
  let Y₂ : (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η)) → ℝ :=
    fun ab ↦ sumRV q (negSub A η) ab.2
  let v₁ : ℝ≥0 := ⟨(p : ℝ) * intVariance (posSub A η), by positivity⟩
  let v₂ : ℝ≥0 := ⟨(q : ℝ) * intVariance (negSub A η), by positivity⟩
  have hv_sum_pos : 0 < (v₁ : ℝ) + (v₂ : ℝ) := by
    change 0 < (p : ℝ) * intVariance (posSub A η) + (q : ℝ) * intVariance (negSub A η); positivity
  have hv_eq : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = v₁ + v₂ := Subtype.ext (Real.sq_sqrt hv_sum_pos.le)
  have hY1_eq : ∀ u : ℝ, P.real {ab | Y₁ ab ≤ u} = P₁.real {a | sumRV p (posSub A η) a ≤ u} :=
    fun u ↦ by
    have hpre : {ab : (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η)) | Y₁ ab ≤ u} =
        {a : Fin p → ↥(posSub A η) | sumRV p (posSub A η) a ≤ u} ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp [Y₁]
    rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
  have hY2_eq : ∀ u : ℝ, P.real {ab | -Y₂ ab ≤ u} = P₂.real {b | -sumRV q (negSub A η) b ≤ u} :=
    fun u ↦ by
    have hpre : {ab : (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η)) | -Y₂ ab ≤ u} =
        Set.univ ×ˢ {b : Fin q → ↥(negSub A η) | -sumRV q (negSub A η) b ≤ u} := by
      ext ⟨a, b⟩; simp [Y₂]
    rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  have hconv := sSup_abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le
    (measurable_of_finite Y₁).aemeasurable (measurable_of_finite Y₂).aemeasurable
    (indepFun_prod_fst_snd_comp P₁ P₂ (sumRV p (posSub A η)) (sumRV q (negSub A η))) v₁ v₂
  change sSup (Set.range fun x : ℝ ↦
      |P.real {ab | Y₁ ab - Y₂ ab ≤ x} - cdf (gaussianReal 0 (v₁ + v₂)) x|) ≤
    sSup (Set.range fun x : ℝ ↦ |P.real {ab | Y₁ ab ≤ x} - cdf (gaussianReal 0 v₁) x|) +
    sSup (Set.range fun x : ℝ ↦ |P.real {ab | -Y₂ ab ≤ x} - cdf (gaussianReal 0 v₂) x|) at hconv
  simp_rw [hY1_eq, hY2_eq] at hconv
  have hp_ge : (499 / 1000 : ℝ) * (k : ℝ) ≤ (p : ℝ) := by
    have : (k : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (by dsimp only [p]; omega : k ≤ 2 * p)
    linarith
  have hq_ge : (499 / 1000 : ℝ) * (k : ℝ) ≤ (q : ℝ) := by
    have : (499 : ℝ) * (k : ℝ) ≤ 1000 * (q : ℝ) := by
      exact_mod_cast (by dsimp only [q]; omega : 499 * k ≤ 1000 * q)
    linarith
  have hv1_rw : (⟨(p : ℝ) * (intVariance (posSub A η) / (n : ℝ) ^ 2) * (n : ℝ) ^ 2,
      by positivity⟩ : ℝ≥0) = v₁ := by
    ext; dsimp only [v₁]; rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hn_pos.ne')]
  have hb1_raw :=
    sSup_abs_sumRV_sub_cdf_gaussianReal_le hp1 hn ((posSub_subset A η).trans hA) hv1_pos
  rw [hv1_rw] at hb1_raw
  have hb1 := hb1_raw.trans (goodSplit_kolmogorov_part (by omega : 1 ≤ k) hn hp_ge hvar_pos hv1_999)
  have hb2 := (sSup_abs_neg_sumRV_sub_cdf_gaussianReal_le hq1 hn hneg_ne
    ((negSub_subset A η).trans hA) hv2_pos).trans
    (goodSplit_kolmogorov_part (by omega : 1 ≤ k) hn hq_ge hvar_pos hv2_999)
  have hpq : (p : ℝ) + (q : ℝ) = (k : ℝ) := by exact_mod_cast ceil_half_add_floor_half k
  have hσ_sq : σ ^ 2 = (p : ℝ) * intVariance (posSub A η) + (q : ℝ) * intVariance (negSub A η) :=
    Real.sq_sqrt (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hv1_pos.le)
      (mul_nonneg (Nat.cast_nonneg _) hv2_pos.le))
  refine ⟨?_, ?_, ?_⟩
  · rw [hv_eq]; exact hconv.trans ((add_le_add hb1 hb2).trans_eq (by ring))
  · rw [hσ_sq, show (999 / 1000 : ℝ) * (k : ℝ) * intVariance A =
      (p : ℝ) * ((999 / 1000 : ℝ) * intVariance A) + (q : ℝ) * ((999 / 1000 : ℝ) * intVariance A) by
        rw [← hpq]; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hv1_999 (Nat.cast_nonneg p))
      (mul_le_mul_of_nonneg_left hv2_999 (Nat.cast_nonneg q))
  · rw [hσ_sq]
    exact (add_le_add (mul_le_mul_of_nonneg_left hv1_hi (Nat.cast_nonneg p))
      (mul_le_mul_of_nonneg_left hv2_hi (Nat.cast_nonneg q))).trans_eq (by rw [← hpq]; ring)

private lemma goodSplitMid_window_card_ge {k n : ℕ} (hk : 10 ^ 40 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ))
    (hδ : Real.pi / 24 ≤ intVariance A / (n : ℝ) ^ 2)
    {η : ↥A → Bool} (hη : isGoodSplitMid k n A η) :
    let p := (k + 1) / 2; let q := k / 2
    let t := ⌈3 * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)⌉₊
    let μ_diff := ((p : ℝ) - (q : ℝ)) * intMean A
    ((A.card : ℝ) ^ k / (2 : ℝ) ^ k) * (1 - 250 * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
        (2 * (t : ℝ) / ((n : ℝ) * √(Real.pi * (k : ℝ) / 2))) ≤
      ((Finset.univ.filter fun ab : (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η)) ↦
          -((t : ℕ) : ℝ) < (((∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) : ℤ) : ℝ) - μ_diff ∧
            (((∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) : ℤ) : ℝ) - μ_diff ≤
              ((t : ℕ) : ℝ)).card : ℝ) := by
  classical
  intro p q t μ_diff
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar_pos : 0 < intVariance A :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hn_pos)).mp (by linarith [Real.pi_gt_three])
  obtain ⟨_, _, _, hpos_ne⟩ := goodSplitMid_posSub_card_bounds hk hm_lo hη
  have hneg_ne : (negSub A η).Nonempty := by
    rw [negSub_eq_posSub_boolFlip]
    exact (goodSplitMid_posSub_card_bounds hk hm_lo (isGoodSplitMid_boolFlip.mpr hη)).2.2.2
  have hne1 : Nonempty ↥(posSub A η) := hpos_ne.to_subtype
  have hne2 : Nonempty ↥(negSub A η) := hneg_ne.to_subtype
  obtain ⟨hkol, hσ_lo, hσ_hi⟩ := goodSplitMid_prod_kolmogorov_le hk hn hA hm_lo hδ hη
  let P := (sidonSampleMeasure p (posSub A η)).prod (sidonSampleMeasure q (negSub A η))
  let σ := √((p : ℝ) * intVariance (posSub A η) + (q : ℝ) * intVariance (negSub A η))
  let W : (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η)) → ℝ :=
    fun ab ↦ sumRV p (posSub A η) ab.1 - sumRV q (negSub A η) ab.2
  have hσ_pos : 0 < σ := by
    nlinarith [Real.sqrt_nonneg ((p : ℝ) * intVariance (posSub A η) +
      (q : ℝ) * intVariance (negSub A η)),
      mul_pos (by norm_num : (0 : ℝ) < 999 / 1000) (mul_pos hk_pos hvar_pos)]
  have ht_ge : 3 * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_ge
  have hk12 : 10 ^ 12 ≤ k := by omega
  have hu := rpow_neg_third_le_ten_neg_four hk12
  have hk13 : (10000 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← inv_le_inv₀ (by positivity) (by positivity), ← Real.rpow_neg hk_pos.le]
    exact hu.trans_eq (by norm_num)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht_le : (t : ℝ) ≤ (31 / 10 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)),
      show (1 : ℝ) ≤ (1 / 10 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) by nlinarith]
  let Δ : ℝ := ((p : ℝ) * intMean (posSub A η) - (q : ℝ) * intMean (negSub A η)) - μ_diff
  have hΔ_bd : |Δ| ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) := goodSplitMid_mean_shift_le hk hn hA hm_lo hη
  let D : ℝ := (n : ℝ) * √(Real.pi * (k : ℝ) / 2)
  let u : ℝ := (k : ℝ) ^ (-(1 / 3 : ℝ))
  let M : ℝ := ((posSub A η).card : ℝ) ^ p * ((negSub A η).card : ℝ) ^ q
  let Q : (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η)) → Prop := fun ab ↦
    -((t : ℕ) : ℝ) < (((∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) : ℤ) : ℝ) - μ_diff ∧
      (((∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) : ℤ) : ℝ) - μ_diff ≤ ((t : ℕ) : ℝ)
  have hpert := mul_exp_div_sub_two_mul_sSup_le_measureReal_shifted_Ioc (P := P)
    (measurable_of_finite W).aemeasurable (Δ := Δ) hσ_pos ht_pos.le
  have hD_pos : 0 < D := by positivity
  have hprob_lb : 1 - 249 * u ≤
      P.real {ab | -((t : ℕ) : ℝ) - Δ < W ab ∧ W ab ≤ ((t : ℕ) : ℝ) - Δ} * D / (2 * (t : ℝ)) :=
    (goodSplit_gaussian_ratio_lb hk12 hn hA hδ hσ_pos ht_pos hσ_lo hσ_hi ht_ge ht_le hΔ_bd
      hkol).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpert hD_pos.le)
        (by positivity))
  have hset_eq : {ab : (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η)) |
        -((t : ℕ) : ℝ) - Δ < W ab ∧ W ab ≤ ((t : ℕ) : ℝ) - Δ} = {ab | Q ab} := by
    ext ⟨a, b⟩
    have hW_eq : W (a, b) + Δ = (((∑ i, (a i : ℤ)) - (∑ j, (b j : ℤ)) : ℤ) : ℝ) - μ_diff := by
      dsimp only [W, Δ]; rw [sumRV_eq_sub_intMean, sumRV_eq_sub_intMean]; push_cast; ring
    simp only [Q, Set.mem_ofPred_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset_eq, measureReal_prod_sidonSampleMeasure Q] at hprob_lb
  have hm_pow_pos : 0 < M :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hpos_ne.card_pos) p)
      (pow_pos (Nat.cast_pos.mpr hneg_ne.card_pos) q)
  have hcard_ge : M * (1 - 249 * u) * (2 * (t : ℝ) / D) ≤ ((Finset.univ.filter Q).card : ℝ) := by
    have h4 : (1 - 249 * u) * (2 * (t : ℝ) / D) ≤ ((Finset.univ.filter Q).card : ℝ) / M := by
      refine (mul_le_mul_of_nonneg_right hprob_lb
        (div_nonneg (by positivity) hD_pos.le)).trans_eq ?_
      rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity : 2 * (t : ℝ) ≠ 0),
        mul_div_cancel_right₀ _ hD_pos.ne']
    rw [le_div_iff₀ hm_pow_pos] at h4; linarith
  have hcard_mul := goodSplitMid_card_pow_mul_ge hk hm_lo hη
  have h1249 : 0 ≤ 1 - 249 * u := by linarith
  have hcomb250 : 1 - 250 * u ≤ (1 - u) * (1 - 249 * u) := by nlinarith [sq_nonneg u]
  calc ((A.card : ℝ) ^ k / (2 : ℝ) ^ k) * (1 - 250 * u) * (2 * (t : ℝ) / D)
      ≤ (((A.card : ℝ) / 2) ^ k * ((1 - u) * (1 - 249 * u))) * (2 * (t : ℝ) / D) := by
        rw [div_pow]; gcongr
    _ ≤ M * (1 - 249 * u) * (2 * (t : ℝ) / D) := by
        rw [show (((A.card : ℝ) / 2) ^ k * ((1 - u) * (1 - 249 * u))) * (2 * (t : ℝ) / D) =
          (((A.card : ℝ) / 2) ^ k * (1 - u)) * (1 - 249 * u) * (2 * (t : ℝ) / D) by ring]; gcongr
    _ ≤ ((Finset.univ.filter Q).card : ℝ) := hcard_ge
    _ = _ := by congr 1

/-! ### 5. Exact Fiber Counting and Double-Counting Assembly -/

/-- Balanced-split normal upper bound for $B_k[1]$ subsets in the lower-intermediate cardinality
regime `k^(4/3) * (log k)^2 ≤ |A| < k^(5/3)` when `π / 24 ≤ intVariance A / n^2`. -/
theorem card_pow_le_normal_upper_bound_one_of_mid_delta_ge_log_sq {k n : ℕ} (hk : 10 ^ 40 ≤ k)
    (hn : 1 ≤ n) {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1)
    (hm_lo : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ))
    (_hm_hi : (A.card : ℝ) < (k : ℝ) ^ (5 / 3 : ℝ))
    (hδ : Real.pi / 24 ≤ intVariance A / (n : ℝ) ^ 2) :
    (A.card : ℝ) ^ k ≤
      (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) * (1 + 600 * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := card_pos_of_mid_lo hk hm_lo
  have hAne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hm_pos)
  have hvar_pos : 0 < intVariance A :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hn_pos)).mp (by linarith [Real.pi_gt_three])
  have hkA : k ≤ A.card := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ (4 / 3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
    have hlog1 : (1 : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by
      have h20 := twenty_le_log_of_le hk
      nlinarith
    have hle : (k : ℝ) ≤ (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
      calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 :=
            mul_le_mul hk_le hlog1 (by positivity) (by positivity)
    exact_mod_cast hle.trans hm_lo
  set p := (k + 1) / 2; set q := k / 2
  have hpq : p + q = k := ceil_half_add_floor_half k
  set t := ⌈3 * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)⌉₊
  have ht_pos : (0 : ℝ) < (t : ℝ) :=
    Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
  set μ_diff : ℝ := ((p : ℝ) - (q : ℝ)) * intMean A
  let Good := Finset.univ.filter (isGoodSplitMid k n A)
  let T_all : Finset ((↥A → Bool) × (Fin p → ↥A) × (Fin q → ↥A)) :=
    Finset.univ.filter fun x ↦ isGoodSplitMid k n A x.1 ∧
      (∀ i : Fin p, x.1 (x.2.1 i) = true) ∧ (∀ j : Fin q, x.1 (x.2.2 j) = false) ∧
      (-((t : ℕ) : ℝ) < (((∑ i, (x.2.1 i : ℤ)) - (∑ j, (x.2.2 j : ℤ)) : ℤ) : ℝ) - μ_diff ∧
        (((∑ i, (x.2.1 i : ℤ)) - (∑ j, (x.2.2 j : ℤ)) : ℤ) : ℝ) - μ_diff ≤ ((t : ℕ) : ℝ))
  let S_slice (η : ↥A → Bool) : Finset ((Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η))) :=
    Finset.univ.filter fun ab ↦
      -((t : ℕ) : ℝ) < (((∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) : ℤ) : ℝ) - μ_diff ∧
        (((∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) : ℤ) : ℝ) - μ_diff ≤ ((t : ℕ) : ℝ)
  have hT_lb_sum : ∑ η ∈ Good, (S_slice η).card ≤ T_all.card := by
    let f_embed : (Σ η : ↥A → Bool, (Fin p → ↥(posSub A η)) × (Fin q → ↥(negSub A η))) →
        (↥A → Bool) × (Fin p → ↥A) × (Fin q → ↥A) := fun ⟨η, a, b⟩ ↦
      (η, (fun i ↦ ⟨(a i).1, posSub_subset A η (a i).2⟩),
        (fun j ↦ ⟨(b j).1, negSub_subset A η (b j).2⟩))
    have hinj : Function.Injective f_embed := by
      rintro ⟨η₁, a₁, b₁⟩ ⟨η₂, a₂, b₂⟩ h
      have hη : η₁ = η₂ := congrArg Prod.fst h; subst hη; dsimp only [f_embed] at h
      have ha : a₁ = a₂ := funext fun i ↦ Subtype.ext (congrArg (fun z ↦ (z.2.1 i).1) h)
      have hb : b₁ = b₂ := funext fun j ↦ Subtype.ext (congrArg (fun z ↦ (z.2.2 j).1) h)
      subst ha hb; rfl
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn f_embed (fun z hz ↦ ?_) (fun x _ y _ h ↦ hinj h)
    rcases z with ⟨η, a, b⟩; rw [Finset.mem_coe, Finset.mem_sigma] at hz
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp
      hz.1).2, fun i ↦ (mem_posSub_iff.mp (a i).2).2, fun j ↦ (mem_negSub_iff.mp (b j).2).2,
      (Finset.mem_filter.mp hz.2).2⟩)
  let D : ℝ := (n : ℝ) * √(Real.pi * (k : ℝ) / 2)
  let u : ℝ := (k : ℝ) ^ (-(1 / 3 : ℝ))
  have hk12 : 10 ^ 12 ≤ k := by omega
  have hu := rpow_neg_third_le_ten_neg_four hk12
  have hT_lb_real : (2 : ℝ) ^ (A.card - k) * (A.card : ℝ) ^ k * (1 - 253 * u) *
      (2 * (t : ℝ) / D) ≤ (T_all.card : ℝ) := by
    have hsum_ge : ∑ _η ∈ Good, ((A.card : ℝ) ^ k / (2 : ℝ) ^ k) * (1 - 250 * u) *
          (2 * (t : ℝ) / D) ≤ ∑ η ∈ Good, ((S_slice η).card : ℝ) :=
      Finset.sum_le_sum fun η hη ↦
        goodSplitMid_window_card_ge hk hn hA hm_lo hδ (Finset.mem_filter.mp hη).2
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
    have h2pow_eq : (2 : ℝ) ^ A.card / (2 : ℝ) ^ k = (2 : ℝ) ^ (A.card - k) := by
      rw [← show (2 : ℝ) ^ (A.card - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ A.card by
        rw [← pow_add, Nat.sub_add_cancel hkA], mul_div_cancel_right₀ _ (by positivity)]
    have h1250 : 0 ≤ 1 - 250 * u := by linarith
    have h13 : 0 ≤ 1 - 3 * u := by linarith
    have hcomb253 : 1 - 253 * u ≤ (1 - 3 * u) * (1 - 250 * u) := by nlinarith [sq_nonneg u]
    calc (2 : ℝ) ^ (A.card - k) * (A.card : ℝ) ^ k * (1 - 253 * u) * (2 * (t : ℝ) / D)
        ≤ (2 : ℝ) ^ (A.card - k) * (A.card : ℝ) ^ k * ((1 - 3 * u) * (1 - 250 * u)) *
            (2 * (t : ℝ) / D) := by gcongr
      _ = ((2 : ℝ) ^ A.card * (1 - 3 * u)) * (((A.card : ℝ) ^ k / (2 : ℝ) ^ k) *
            (1 - 250 * u) * (2 * (t : ℝ) / D)) := by rw [← h2pow_eq]; ring
      _ ≤ (Good.card : ℝ) * (((A.card : ℝ) ^ k / (2 : ℝ) ^ k) * (1 - 250 * u) *
            (2 * (t : ℝ) / D)) := by
          gcongr; exact card_goodSplitMid_ge hk hn hA hAne hvar_pos
      _ ≤ ∑ η ∈ Good, ((S_slice η).card : ℝ) := hsum_ge
      _ ≤ (T_all.card : ℝ) := by exact_mod_cast hT_lb_sum
  let Φ : (↥A → Bool) × (Fin p → ↥A) × (Fin q → ↥A) → Sym ↥A p × Sym ↥A q :=
    fun x ↦ (⟨Multiset.ofList (List.ofFn x.2.1), by simp⟩,
      ⟨Multiset.ofList (List.ofFn x.2.2), by simp⟩)
  let M_win : Finset (Sym ↥A p × Sym ↥A q) := (disjointMultisetPairs A p q).filter fun M ↦
    -((t : ℕ) : ℝ) < (disjointMultisetPairDiff M : ℝ) - μ_diff ∧
      (disjointMultisetPairDiff M : ℝ) - μ_diff ≤ ((t : ℕ) : ℝ)
  have hΦ_maps : ∀ x ∈ T_all, Φ x ∈ M_win := by
    rintro ⟨η, a, b⟩ hx; obtain ⟨_, _, ha, hb, hwin⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem_disjointMultisetPairs.mpr ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨i, rfl⟩ :=
        (mem_list_ofFn_iff p a z).mp (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hz1))
      obtain ⟨j, hji⟩ :=
        (mem_list_ofFn_iff q b (a i)).mp (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hz2))
      have ht := ha i
      have hf := hb j
      change η (a i) = true at ht
      change η (b j) = false at hf
      rw [hji, ht] at hf
      exact Bool.noConfusion hf
    · have hdiff_eq : disjointMultisetPairDiff (Φ (η, a, b)) =
          (∑ i, (a i : ℤ)) - (∑ j, (b j : ℤ)) := by
        rw [disjointMultisetPairDiff_def]; dsimp only [Φ]
        exact congrArg₂ (· - ·)
          (sum_map_coe_ofFn Subtype.val p a) (sum_map_coe_ofFn Subtype.val q b)
      rwa [hdiff_eq]
  have hT_ub_nat : T_all.card ≤ 2 * t * (2 ^ (A.card - k) * p.factorial * q.factorial) := by
    rw [Finset.card_eq_sum_card_fiberwise hΦ_maps]
    refine (Finset.sum_le_sum (g := fun _ ↦ 2 ^ (A.card - k) * p.factorial * q.factorial)
      fun M hM ↦ ?_).trans ?_
    · let F_η := Finset.univ.filter fun η : ↥A → Bool ↦
        (∀ x ∈ (M.1 : Multiset ↥A).toFinset, η x = true) ∧
          (∀ y ∈ (M.2 : Multiset ↥A).toFinset, η y = false)
      let F_a :=
        Finset.univ.filter fun a : Fin p → ↥A ↦ (List.ofFn a : Multiset ↥A) = (M.1 : Multiset ↥A)
      let F_b :=
        Finset.univ.filter fun b : Fin q → ↥A ↦ (List.ofFn b : Multiset ↥A) = (M.2 : Multiset ↥A)
      have hsub : T_all.filter (fun x ↦ Φ x = M) ⊆ F_η ×ˢ (F_a ×ˢ F_b) := by
        rintro ⟨η, a, b⟩ hx; obtain ⟨hxT, hΦM⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, _, ha, hb, _⟩ := Finset.mem_filter.mp hxT
        have hM1 : (List.ofFn a : Multiset ↥A) = (M.1 : Multiset ↥A) :=
          congrArg Sym.toMultiset (congrArg Prod.fst hΦM)
        have hM2 : (List.ofFn b : Multiset ↥A) = (M.2 : Multiset ↥A) :=
          congrArg Sym.toMultiset (congrArg Prod.snd hΦM)
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM2⟩⟩⟩
        · intro z hz
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp
            (Multiset.mem_coe.mp (hM1.symm ▸ Multiset.mem_toFinset.mp hz))
          exact ha i
        · intro z hz
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp
            (Multiset.mem_coe.mp (hM2.symm ▸ Multiset.mem_toFinset.mp hz))
          exact hb j
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_product, ← mul_assoc] at h1
      exact h1.trans (card_triple_fiber_le hpq hkA (Finset.mem_filter.mp hM).1)
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_pairDiff_in_Ioc_le hpq hSidon μ_diff t)
  have hT_ub_real : (T_all.card : ℝ) ≤
      2 * (t : ℝ) * (2 : ℝ) ^ (A.card - k) * (p.factorial : ℝ) * (q.factorial : ℝ) :=
    (Nat.cast_le.mpr hT_ub_nat).trans_eq (by push_cast; ring)
  have hcomb : (A.card : ℝ) ^ k * (1 - 253 * u) ≤ (p.factorial : ℝ) * (q.factorial : ℝ) * D := by
    have hD_pos : 0 < D := by positivity
    have hle := mul_le_mul_of_nonneg_right (hT_lb_real.trans hT_ub_real) hD_pos.le
    rw [show (2 : ℝ) ^ (A.card - k) * (A.card : ℝ) ^ k * (1 - 253 * u) * (2 * (t : ℝ) / D) * D =
        ((2 : ℝ) ^ (A.card - k) * (2 * (t : ℝ))) * ((A.card : ℝ) ^ k * (1 - 253 * u)) by
        rw [mul_assoc _ (2 * (t : ℝ) / D) D, div_mul_cancel₀ _ hD_pos.ne']; ring,
      show 2 * (t : ℝ) * (2 : ℝ) ^ (A.card - k) * (p.factorial : ℝ) * (q.factorial : ℝ) * D =
        ((2 : ℝ) ^ (A.card - k) * (2 * (t : ℝ))) *
          ((p.factorial : ℝ) * (q.factorial : ℝ) * D) by ring] at hle
    exact (mul_le_mul_iff_right₀ (by positivity)).mp hle
  have h1u_pos : 0 < 1 - 253 * u := by linarith
  have hinv : 1 / (1 - 253 * u) ≤ 1 + 600 * u := by
    rw [div_le_iff₀ h1u_pos]; nlinarith [show 0 ≤ u by positivity]
  have hAk : (A.card : ℝ) ^ k ≤ (1 + 600 * u) * ((p.factorial : ℝ) * (q.factorial : ℝ) * D) :=
    (by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1u_pos]; linarith :
      (A.card : ℝ) ^ k ≤ (1 / (1 - 253 * u)) * ((p.factorial : ℝ) * (q.factorial : ℝ) * D)).trans
      (mul_le_mul_of_nonneg_right hinv (by positivity))
  exact hAk.trans_eq (by dsimp only [D, u]; rw [ceil_half_natCast, floor_half_natCast]; ring)

end Papers.arxiv_2105_03706
