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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2105_03706.GaussianCdf
import Papers.arxiv_2105_03706.SmallCardDisjoint
import Papers.arxiv_2105_03706.SmallCardDisjointPairs
import Papers.arxiv_2105_03706.SmallCardSplit
import Papers.arxiv_2105_03706.SmallCardSplitMid
import Papers.arxiv_2105_03706.SmallCardVariance

/-!
# Normal-Approximation Upper Bounds on $B_k[g]$ Sets

This module proves Theorem 1.6 of Johnston, Tait, and Timmons
(`arXiv:2105.03706v2`), building on `Papers/arxiv_2105_03706/UpperBoundStats.lean` and the
small-cardinality $B_k[1]$ modules (`SmallCardDisjoint`, `SmallCardDisjointPairs`,
`SmallCardSplit`, `SmallCardSplitMid`, `SmallCardVariance`) to establish the unconditional
$O(k^{-1/3})$ normal-approximation upper bounds on $B_k[g]$ subsets of $\{1, \dots, n\}$ and on
the extremal function $F_{k,g}(n)$ (`Papers.arxiv_2105_03706.maxAddSidonCard`) for all
`1 ≤ k`, `1 ≤ g`, and `1 ≤ n`:

* **Case `g = 1` (unconditional)**:
  `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one` and
  `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_one` (together with
  the intermediate large-cardinality, large-`n`, and additive forms
  `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one_of_card_ge`,
  `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one_of_large_n`,
  `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_one_of_large_n`,
  `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one_add`, and
  `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_one_add`).
* **Case `g > 1` (unconditional)**:
  `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_gt_one` and
  `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_gt_one`.

## Main declarations

All declarations below live in `Papers.arxiv_2105_03706`:

* `exists_const_card_le_normal_upper_bound_one`,
  `exists_const_maxAddSidonCard_le_normal_upper_bound_one`.
* `exists_const_card_le_normal_upper_bound_gt_one`,
  `exists_const_maxAddSidonCard_le_normal_upper_bound_gt_one`.
* `exists_const_card_le_normal_upper_bound_one_of_card_ge`,
  `exists_const_card_le_normal_upper_bound_one_of_large_n`,
  `exists_const_maxAddSidonCard_le_normal_upper_bound_one_of_large_n`,
  `exists_const_card_le_normal_upper_bound_one_add`,
  `exists_const_maxAddSidonCard_le_normal_upper_bound_one_add`.

## Source correspondence

* Theorem 1.6 (`main.tex:97-114, 283-343`):
  `exists_const_card_le_normal_upper_bound_one`,
  `exists_const_maxAddSidonCard_le_normal_upper_bound_one`,
  `exists_const_card_le_normal_upper_bound_gt_one`,
  `exists_const_maxAddSidonCard_le_normal_upper_bound_gt_one`,
  `exists_const_card_le_normal_upper_bound_one_of_card_ge`,
  `exists_const_card_le_normal_upper_bound_one_of_large_n`,
  `exists_const_maxAddSidonCard_le_normal_upper_bound_one_of_large_n`,
  `exists_const_card_le_normal_upper_bound_one_add`,
  `exists_const_maxAddSidonCard_le_normal_upper_bound_one_add`.

## Formalization notes

* In Theorem 1.6 (`main.tex:100-106, 312-321`), overlapping positive and
  negative summands ($a_i = b_j$) in $\sum_{i=1}^{\lceil k/2 \rceil} a_i - \sum_{j=1}^{\lfloor
  k/2 \rfloor} b_j = c$ contribute up to $\lceil k/2 \rceil \lfloor k/2 \rfloor |A|^{k-1}$ tuples,
  directly yielding the $O(k^{-1/3})$ remainder when $|A| \ge k^{5/2}$
  (`exists_const_card_le_normal_upper_bound_one_of_card_ge`). For smaller cardinalities $|A| <
  k^{5/2}$ (with $k > 10^{72}$), combining disjoint-support multiset counting
  (`SmallCardDisjoint`, `SmallCardDisjointPairs`), the discrete uniformization variance bound
  (`SmallCardVariance`), and balanced Rademacher coin-flip partitions (`SmallCardSplit`,
  `SmallCardSplitMid`) establishes the unconditional $g = 1$ bound for all $1 \le k$ and $1 \le n$
  (`exists_const_card_le_normal_upper_bound_one` and
  `exists_const_maxAddSidonCard_le_normal_upper_bound_one`).
* In Theorem 1.6 (`main.tex:333`), the parameter `t = k^(1/3) n` is chosen as
  an integer; we take `t = ⌈k^(1/3) n⌉₊`, so `k^(1/3) n ≤ t ≤ 2 k^(1/3) n`, which yields the
  identical $O(k^{-1/3})$ rate.
-/

public section

namespace Papers.arxiv_2105_03706

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal

private def smallKMaxGtOne : ℕ := 15625000

private def smallKMaxOne : ℕ := 10 ^ 72

private noncomputable def smallKConstGtOne : ℝ := 248 + (15625000 : ℝ) ^ 2

private noncomputable def smallKConstOne : ℝ := 1762 + (4 : ℝ) ^ smallKMaxOne

private lemma smallKConstGtOne_ge : (248 : ℝ) ≤ smallKConstGtOne := by
  have hsq : (0 : ℝ) ≤ (15625000 : ℝ) ^ 2 := sq_nonneg _
  rw [smallKConstGtOne]; linarith

private lemma smallKConstOne_ge : (1762 : ℝ) ≤ smallKConstOne := by
  have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ smallKMaxOne := pow_nonneg (by norm_num) _
  rw [smallKConstOne]; linarith

private lemma smallKConstOne_ge_pow : (4 : ℝ) ^ smallKMaxOne ≤ smallKConstOne := by
  rw [smallKConstOne]; linarith

private lemma intVariance_pos_of_two_le_card {A : Finset ℤ} (hA2 : 2 ≤ A.card) :
    0 < intVariance A := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hnot_sub : ¬ (A : Set ℤ).Subsingleton := fun hsub ↦ by
    have := Finset.card_le_one.mpr fun a ha b hb ↦
      hsub (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
    omega
  exact (intVariance_nonneg A).lt_of_ne'
    ((intVariance_eq_zero_iff hAne).not.mpr hnot_sub)

private lemma card_Ioc_floor_sub_add (μ : ℝ) (t : ℕ) :
    (Finset.Ioc (⌊μ⌋ - (t : ℤ)) (⌊μ⌋ + (t : ℤ))).card = 2 * t := by
  rw [Int.card_Ioc]; omega

private lemma mem_Ioc_floor_iff (μ : ℝ) (t : ℕ) (c : ℤ) :
    -((t : ℕ) : ℝ) < (c : ℝ) - μ ∧ (c : ℝ) - μ ≤ ((t : ℕ) : ℝ) ↔
      c ∈ Finset.Ioc (⌊μ⌋ - (t : ℤ)) (⌊μ⌋ + (t : ℤ)) := by
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : μ - ((t : ℤ) : ℝ) < (c : ℝ) := by push_cast; linarith
    have h2 : (c : ℝ) ≤ μ + ((t : ℤ) : ℝ) := by push_cast; linarith
    rw [← Int.floor_lt, Int.floor_sub_intCast] at h1
    rw [← Int.le_floor, Int.floor_add_intCast] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [← Int.floor_sub_intCast μ (t : ℤ), Int.floor_lt] at h1
    rw [← Int.floor_add_intCast μ (t : ℤ), Int.le_floor] at h2
    push_cast at h1 h2
    constructor <;> linarith

private lemma card_filter_sub_mean_in_Ioc_le {ι : Type*}
    (S : Finset ι) (z : ι → ℤ) (μ : ℝ) (t : ℕ)
    (M : ℕ) (hfiber : ∀ c : ℤ, (S.filter fun ω ↦ z ω = c).card ≤ M)
    [DecidablePred fun ω ↦
      -((t : ℕ) : ℝ) < (z ω : ℝ) - μ ∧ (z ω : ℝ) - μ ≤ ((t : ℕ) : ℝ)] :
    (S.filter fun ω ↦
      -((t : ℕ) : ℝ) < (z ω : ℝ) - μ ∧ (z ω : ℝ) - μ ≤ ((t : ℕ) : ℝ)).card ≤
      2 * t * M := by
  classical
  let I := Finset.Ioc (⌊μ⌋ - (t : ℤ)) (⌊μ⌋ + (t : ℤ))
  have hsub :
      (S.filter fun ω ↦ -((t : ℕ) : ℝ) < (z ω : ℝ) - μ ∧ (z ω : ℝ) - μ ≤ ((t : ℕ) : ℝ)) ⊆
        I.biUnion fun c ↦ S.filter fun ω ↦ z ω = c := fun ω hω ↦ by
    obtain ⟨hωS, hwin⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_biUnion.mpr
      ⟨z ω, (mem_Ioc_floor_iff μ t (z ω)).mp hwin, Finset.mem_filter.mpr ⟨hωS, rfl⟩⟩
  calc (S.filter fun ω ↦ -((t : ℕ) : ℝ) < (z ω : ℝ) - μ ∧ (z ω : ℝ) - μ ≤ ((t : ℕ) : ℝ)).card
      ≤ (I.biUnion fun c ↦ S.filter fun ω ↦ z ω = c).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ I, (S.filter fun ω ↦ z ω = c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ I, M := Finset.sum_le_sum fun c _ ↦ hfiber c
    _ = 2 * t * M := by rw [Finset.sum_const, smul_eq_mul, card_Ioc_floor_sub_add μ t]

private lemma rpow_one_div_le_of_pow_le {a b : ℝ} {k : ℕ} (ha : 0 ≤ a)
    (hk : 1 ≤ k) (h : a ^ k ≤ b) : a ≤ b ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  calc a = (a ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [← Real.rpow_mul ha, mul_one_div_cancel hk_ne, Real.rpow_one]
    _ = (a ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ b ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_le_rpow (by positivity) h (by positivity)

private lemma rpow_neg_third_le_inv_of_cube_le {k : ℕ} {M : ℝ} (hM : 0 < M)
    (hk : M ^ 3 ≤ (k : ℝ)) : (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ M⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (pow_pos hM 3) hk
  have h13 : M ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg hM.le 3) hk (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hl : (M ^ 3) ^ (1 / 3 : ℝ) = M := by
      rw [← Real.rpow_natCast M 3, ← Real.rpow_mul hM.le]; norm_num
    rwa [hl] at h
  rw [Real.rpow_neg hk_pos.le]
  exact inv_anti₀ hM h13

private lemma card_pow_le_of_var_bound_delta_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} {M_fac s C : ℝ} (hM : 0 < M_fac) (hs : 0 < s) (hC : 0 ≤ C)
    (hδ : intVariance A / (n : ℝ) ^ 2 < Real.pi / 24)
    (hvar_bd : s * ((A.card : ℝ) ^ (2 * k) / (12 * M_fac ^ 2)) ≤ (k : ℝ) * intVariance A + 1 / 12)
    (h_ratio : (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) / s ≤ (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) :
    (A.card : ℝ) ^ k ≤
      M_fac * √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar_lt : intVariance A < (Real.pi / 24) * (n : ℝ) ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hn_pos)).mp hδ
  have hk_var_le : 12 * ((k : ℝ) * intVariance A + 1 / 12) ≤
      (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 + 1 := by
    have := mul_le_mul_of_nonneg_left hvar_lt.le hk_pos.le; linarith
  have h1_le_err : 1 ≤ (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hk13_le_k : (k : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
        (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hn2 : 1 ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hk23 : 1 ≤ (k : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le]
      exact (le_mul_inv_iff₀ (by positivity : 0 < (k : ℝ) ^ (1 / 3 : ℝ))).mpr (by linarith)
    calc (1 : ℝ) ≤ (Real.pi / 2) * (n : ℝ) ^ 2 * ((k : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpi hn2) hk23
      _ = (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  have h_err_add : (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 + 1 ≤
      (Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) := by linarith
  have hmul12 := mul_le_mul_of_nonneg_left hvar_bd (by norm_num : (0 : ℝ) ≤ 12)
  have hdiv : (A.card : ℝ) ^ (2 * k) / M_fac ^ 2 ≤
      ((Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + (k : ℝ) ^ (-(1 / 3 : ℝ)))) / s := by
    rw [le_div_iff₀ hs]
    have h12lhs : (A.card : ℝ) ^ (2 * k) / M_fac ^ 2 * s =
        12 * (s * ((A.card : ℝ) ^ (2 * k) / (12 * M_fac ^ 2))) := by ring
    rw [h12lhs]; linarith
  have h_sq_le : (A.card : ℝ) ^ (2 * k) ≤
      (M_fac * √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ)) ^ 2 := by
    have h1 : (A.card : ℝ) ^ (2 * k) ≤
        M_fac ^ 2 * ((Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 *
          ((1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) / s)) := by
      rw [div_le_iff₀ (sq_pos_of_pos hM)] at hdiv
      have hrw : ((Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 * (1 + (k : ℝ) ^ (-(1 / 3 : ℝ)))) / s *
            M_fac ^ 2 =
          M_fac ^ 2 * ((Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 *
            ((1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) / s)) := by ring
      linarith
    have h2 : M_fac ^ 2 * ((Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 *
          ((1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) / s)) ≤
        M_fac ^ 2 * ((Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 *
          (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_ratio (by positivity)) (sq_nonneg _)
    have heq : M_fac ^ 2 * ((Real.pi * (k : ℝ) / 2) * (n : ℝ) ^ 2 *
          (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) =
        (M_fac * √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact h1.trans (h2.trans_eq heq)
  rw [show 2 * k = k * 2 by ring, pow_mul] at h_sq_le
  exact le_of_sq_le_sq h_sq_le (by positivity)

private lemma small_k_bound_from_scale {k n K₀ : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K₀)
    {A : Finset ℤ} {M_fac C_err : ℝ} (hM_nn : 0 ≤ M_fac) (hn_nn : 0 ≤ (n : ℝ))
    (h_triv : (A.card : ℝ) ^ k ≤ M_fac * (k : ℝ) * (n : ℝ))
    (hC_ge : (K₀ : ℝ) ^ 2 ≤ C_err) :
    (A.card : ℝ) ^ k ≤
      M_fac * √(Real.pi * (k : ℝ) / 2) * (1 + C_err * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt1 : 1 ≤ √(Real.pi * (k : ℝ) / 2) :=
    Real.one_le_sqrt.mpr (by nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hk43_le : (k : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (K₀ : ℝ) ^ 2 := by
    have hk_le : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hkK
    have hk13_le_k : (k : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
        (by norm_num : (1 / 3 : ℝ) ≤ 1)
    nlinarith [show 0 ≤ (k : ℝ) ^ (1 / 3 : ℝ) by positivity]
  have hk_le_err : (k : ℝ) ≤ 1 + C_err * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hk_pos.le]
    have hk_le_K2 := (le_mul_inv_iff₀ (by positivity : 0 < (k : ℝ) ^ (1 / 3 : ℝ))).mpr hk43_le
    have hk13_inv_nn : 0 ≤ ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hC_ge hk13_inv_nn]
  have hmain : (k : ℝ) ≤ √(Real.pi * (k : ℝ) / 2) * (1 + C_err * (k : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hC_nn : 0 ≤ C_err := le_trans (sq_nonneg _) hC_ge
    exact hk_le_err.trans (le_mul_of_one_le_left (by positivity) hsqrt1)
  calc (A.card : ℝ) ^ k ≤ (k : ℝ) * (M_fac * (n : ℝ)) := by linarith
    _ ≤ (√(Real.pi * (k : ℝ) / 2) * (1 + C_err * (k : ℝ) ^ (-(1 / 3 : ℝ)))) *
          (M_fac * (n : ℝ)) := mul_le_mul_of_nonneg_right hmain (mul_nonneg hM_nn hn_nn)
    _ = M_fac * √(Real.pi * (k : ℝ) / 2) * (1 + C_err * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
        ring

private lemma card_pow_le_of_one_sub_le_div {A : Finset ℤ} {k : ℕ} (hAne : A.Nonempty)
    {B C M n_scale : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hn_scale : 0 ≤ n_scale)
    (h2B : 2 * B ≤ C) (hk13 : B * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 2)
    (hcomb : 1 - B * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ M * n_scale / (A.card : ℝ) ^ k) :
    (A.card : ℝ) ^ k ≤ M * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * n_scale := by
  set u : ℝ := B * (k : ℝ) ^ (-(1 / 3 : ℝ))
  have hu0 : 0 ≤ u := mul_nonneg hB (by positivity)
  have h1u_pos : 0 < 1 - u := by linarith
  have hAk_pos : (0 : ℝ) < (A.card : ℝ) ^ k := pow_pos (by exact_mod_cast hAne.card_pos) k
  have hAk_le : (A.card : ℝ) ^ k ≤ (1 - u)⁻¹ * (M * n_scale) := by
    rw [le_div_iff₀ hAk_pos] at hcomb; rw [← div_eq_inv_mul, le_div_iff₀ h1u_pos]; linarith
  have hinv : (1 - u)⁻¹ ≤ 1 + 2 * u := by rw [inv_le_iff_one_le_mul₀ h1u_pos]; nlinarith
  have h2u_le : 1 + 2 * u ≤ 1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have : 2 * u = (2 * B) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by dsimp only [u]; ring
    linarith [mul_le_mul_of_nonneg_right h2B (by positivity : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)))]
  calc (A.card : ℝ) ^ k ≤ (1 - u)⁻¹ * (M * n_scale) := hAk_le
    _ ≤ (1 + 2 * u) * (M * n_scale) := mul_le_mul_of_nonneg_right hinv (mul_nonneg hM hn_scale)
    _ ≤ (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (M * n_scale) :=
        mul_le_mul_of_nonneg_right h2u_le (mul_nonneg hM hn_scale)
    _ = M * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * n_scale := by ring

private lemma large_k_normal_prob_lower {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (hvar : 0 < intVariance A)
    (hδ : Real.pi / 24 ≤ intVariance A / (n : ℝ) ^ 2)
    {W : (Fin k → ↥A) → ℝ} (hW_meas : AEMeasurable W (sidonSampleMeasure k A))
    {E : ℝ} (hE_nn : 0 ≤ E)
    (hKol : sSup (Set.range fun x : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | W ω ≤ x} -
          cdf (gaussianReal 0 ⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2,
            by positivity⟩) x|) ≤
      E / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2))) :
    let t := ⌈(k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)⌉₊
    1 - (16 + 4 * E) * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (sidonSampleMeasure k A).real
          {ω | -((t : ℕ) : ℝ) < W ω ∧ W ω ≤ ((t : ℕ) : ℝ)} *
        ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) := by
  intro t
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp at hvar
    · exact hne
  have hne : Nonempty ↥A := hAne.to_subtype
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set δ : ℝ := intVariance A / (n : ℝ) ^ 2
  have hδ_quarter : δ ≤ 1 / 4 := intVariance_div_sq_le_quarter hA
  set σ : ℝ := √((k : ℝ) * intVariance A)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hk_pos hvar)
  have hσ_sq_δ : σ ^ 2 = (k : ℝ) * δ * (n : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [δ]; field_simp [hn_pos.ne']
  have hv_eq : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) =
      ⟨(k : ℝ) * δ * (n : ℝ) ^ 2, by positivity⟩ := Subtype.ext hσ_sq_δ
  have ht_ge : (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have h1x : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast hk) (by norm_num))
      (by exact_mod_cast hn)
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by norm_num) (h1x.trans ht_ge)
  have ht_le : (t : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ))
    change (t : ℝ) < (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) + 1 at hlt; linarith
  have hpert := mul_exp_div_sub_two_mul_sSup_le_measureReal_neg_lt_and_le
    hW_meas hσ_pos ht_pos.le
  rw [hv_eq] at hpert
  have hσ_le : σ * √(2 * Real.pi) ≤ (n : ℝ) * √(Real.pi * (k : ℝ) / 2) := by
    have hσ_ub : σ ≤ √(k : ℝ) * (n : ℝ) / 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hσ_sq_δ, div_pow, mul_pow, Real.sq_sqrt hk_pos.le]
      nlinarith [mul_le_mul_of_nonneg_left hδ_quarter hk_pos.le, sq_nonneg (n : ℝ)]
    have hsq : ((√(k : ℝ) / 2) * √(2 * Real.pi)) ^ 2 = (√(Real.pi * (k : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; ring
    have hid := (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    calc σ * √(2 * Real.pi) ≤ (√(k : ℝ) * (n : ℝ) / 2) * √(2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hσ_ub (Real.sqrt_nonneg _)
      _ = (n : ℝ) * ((√(k : ℝ) / 2) * √(2 * Real.pi)) := by ring
      _ = (n : ℝ) * √(Real.pi * (k : ℝ) / 2) := by rw [hid]
  have hsqrt_nk_pos : 0 < (n : ℝ) * √(Real.pi * (k : ℝ) / 2) := by positivity
  have hexp_lb : 1 - 16 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      Real.exp (-((t : ℝ) ^ 2 / (2 * σ ^ 2))) := by
    have h1 := Real.one_sub_le_exp_neg ((t : ℝ) ^ 2 / (2 * σ ^ 2))
    have hk_cube : ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (k : ℝ) = (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hk_pos.le]
      nth_rw 2 [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_sub hk_pos]
      congr 1; norm_num
    have ht_sq : (t : ℝ) ^ 2 ≤ 4 * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (n : ℝ) ^ 2 := by
      have hpow2 := pow_le_pow_left₀ ht_pos.le ht_le 2; linarith
    have hσ_lb : (Real.pi / 12) * (k : ℝ) * (n : ℝ) ^ 2 ≤ 2 * σ ^ 2 := by
      rw [hσ_sq_δ]; nlinarith [mul_le_mul_of_nonneg_left hδ hk_pos.le, sq_nonneg (n : ℝ)]
    have h2 : (t : ℝ) ^ 2 / (2 * σ ^ 2) ≤ 16 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      calc (t : ℝ) ^ 2 / (2 * σ ^ 2)
          ≤ (4 * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (n : ℝ) ^ 2) /
              ((Real.pi / 12) * (k : ℝ) * (n : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) ht_sq (by positivity) hσ_lb
        _ = (48 / Real.pi) * (((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (k : ℝ)) := by
            field_simp [hn_pos.ne', hk_pos.ne', hpi3.ne']; ring
        _ ≤ 16 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
            rw [hk_cube]; exact mul_le_mul_of_nonneg_right
              ((div_le_iff₀ (by linarith)).mpr (by linarith)) (by positivity)
    linarith
  have hmain_term :
      1 - 16 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        (2 * (t : ℝ) * Real.exp (-((t : ℝ) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi))) *
          ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) := by
    have heq : (2 * (t : ℝ) * Real.exp (-((t : ℝ) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi))) *
          ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) =
        Real.exp (-((t : ℝ) ^ 2 / (2 * σ ^ 2))) *
          (((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (σ * √(2 * Real.pi))) := by
      field_simp [ht_pos.ne', hσ_pos.ne']
    rw [heq]; exact hexp_lb.trans (le_mul_of_one_le_right (Real.exp_pos _).le
      ((one_le_div (by positivity)).mpr hσ_le))
  have hkol_term :
      (2 * sSup (Set.range fun x : ℝ ↦
            |(sidonSampleMeasure k A).real {ω | W ω ≤ x} -
              cdf (gaussianReal 0 ⟨(k : ℝ) * δ * (n : ℝ) ^ 2, by positivity⟩) x|)) *
          ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) ≤
        4 * E * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hratio_sqrt : √(Real.pi * (k : ℝ) / 2) / √((k : ℝ) * δ) ≤ 4 := by
      have hden_lb : √((k : ℝ) * (Real.pi / 24)) ≤ √((k : ℝ) * δ) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hδ hk_pos.le)
      have hsq : (√(Real.pi * (k : ℝ) / 2) / √((k : ℝ) * (Real.pi / 24))) ^ 2 ≤ 4 ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have heq : (Real.pi * (k : ℝ) / 2) / ((k : ℝ) * (Real.pi / 24)) = 12 := by
          field_simp [hk_pos.ne', hpi3.ne']; ring
        rw [heq]; norm_num
      exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_lb).trans
        (le_of_sq_le_sq hsq (by norm_num))
    have hnt_le : (n : ℝ) / (t : ℝ) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le, div_le_iff₀ ht_pos]
      have hk13_pos : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (n : ℝ) = ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ * ((k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)) := by
            field_simp [hk13_pos.ne']
        _ ≤ ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge (by positivity)
    calc (2 * sSup (Set.range fun x : ℝ ↦
            |(sidonSampleMeasure k A).real {ω | W ω ≤ x} -
              cdf (gaussianReal 0 ⟨(k : ℝ) * δ * (n : ℝ) ^ 2, by positivity⟩) x|)) *
          ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ))
        ≤ (2 * (E / √((k : ℝ) * δ))) * ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKol (by norm_num)) hsqrt_nk_pos.le) (by positivity)
      _ = E * ((n : ℝ) / (t : ℝ)) * (√(Real.pi * (k : ℝ) / 2) / √((k : ℝ) * δ)) := by
          field_simp [ht_pos.ne']
      _ ≤ E * (k : ℝ) ^ (-(1 / 3 : ℝ)) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnt_le hE_nn) hratio_sqrt
            (by positivity) (by positivity)
      _ = 4 * E * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  have hdiv_pert := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpert hsqrt_nk_pos.le) (by positivity : 0 ≤ 2 * (t : ℝ))
  have hsplit : (2 * (t : ℝ) * Real.exp (-((t : ℝ) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi)) -
        2 * sSup (Set.range fun x : ℝ ↦
          |(sidonSampleMeasure k A).real {ω | W ω ≤ x} -
            cdf (gaussianReal 0 ⟨(k : ℝ) * δ * (n : ℝ) ^ 2, by positivity⟩) x|)) *
        ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) =
      (2 * (t : ℝ) * Real.exp (-((t : ℝ) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * Real.pi))) *
        ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) -
      (2 * sSup (Set.range fun x : ℝ ↦
          |(sidonSampleMeasure k A).real {ω | W ω ≤ x} -
            cdf (gaussianReal 0 ⟨(k : ℝ) * δ * (n : ℝ) ^ 2, by positivity⟩) x|)) *
        ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) := by ring
  rw [hsplit] at hdiv_pert
  linarith

/-- Main upper bound for `g > 1`: there exists an absolute constant `C > 0` such that for all
`1 ≤ k`, `1 < g`, `1 ≤ n`, and every $B_k[g]$ subset `A ⊆ {1, ..., n}`,
`|A| ≤ (√(π k / 2) * k! * g * (1 + C k^(-1/3)) * n)^(1/k)`. -/
theorem exists_const_card_le_normal_upper_bound_gt_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {k g n : ℕ}, 1 ≤ k → 1 < g → 1 ≤ n →
      ∀ {A : Finset ℤ}, A ⊆ Finset.Icc 1 (n : ℤ) →
        Set.IsAddSidonOfOrder (A : Set ℤ) k g →
        (A.card : ℝ) ≤
          (√(Real.pi * (k : ℝ) / 2) * (k.factorial : ℝ) * (g : ℝ) *
            (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  refine ⟨smallKConstGtOne, lt_of_lt_of_le (by norm_num) smallKConstGtOne_ge,
    fun {k g n} hk hg hn {A} hA hSidon ↦ ?_⟩
  have hg1 : 1 ≤ g := hg.le
  refine rpow_one_div_le_of_pow_le (Nat.cast_nonneg _) hk ?_
  by_cases hk_small : k ≤ smallKMaxGtOne
  · have htriv : (A.card : ℝ) ^ k ≤ ((g * k.factorial : ℕ) : ℝ) * (k : ℝ) * (n : ℝ) := by
      have hnat : (A.card : ℝ) ^ k ≤ ((g * k.factorial * k * n : ℕ) : ℝ) := by
        exact_mod_cast card_pow_le_of_isAddSidonOfOrder hk hA hSidon
      push_cast at hnat ⊢; linarith
    have hC_ge : (smallKMaxGtOne : ℝ) ^ 2 ≤ smallKConstGtOne := by
      rw [smallKConstGtOne, smallKMaxGtOne]; norm_num
    have hbd := small_k_bound_from_scale hk hk_small (by positivity) (Nat.cast_nonneg n) htriv hC_ge
    push_cast at hbd; linarith
  · have hk_big : smallKMaxGtOne < k := lt_of_not_ge hk_small
    by_cases hA_card : A.card ≤ 1
    · have hA1 : (A.card : ℝ) ^ k ≤ 1 := pow_le_one₀ (Nat.cast_nonneg _) (by exact_mod_cast hA_card)
      have h1 : (1 : ℝ) ≤ √(Real.pi * (k : ℝ) / 2) := Real.one_le_sqrt.mpr (by
        have := Real.pi_gt_three; nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])
      have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h3 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
      have hC_nn : 0 ≤ smallKConstGtOne := (by norm_num : (0 : ℝ) ≤ 248).trans smallKConstGtOne_ge
      have hk13_nn : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      have h4 : (1 : ℝ) ≤ 1 + smallKConstGtOne * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
        linarith [mul_nonneg hC_nn hk13_nn]
      have h5 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hprod := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3)
        (one_le_mul_of_one_le_of_one_le h4 h5)
      exact hA1.trans (by linarith)
    · have hA2 : 2 ≤ A.card := by omega
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hvar_pos := intVariance_pos_of_two_le_card hA2
      by_cases hδ : intVariance A / (n : ℝ) ^ 2 < Real.pi / 24
      · have hC1 : 1 ≤ smallKConstGtOne := (by norm_num : (1 : ℝ) ≤ 248).trans smallKConstGtOne_ge
        have hM_pos : (0 : ℝ) < ((g * k.factorial : ℕ) : ℝ) := by
          have : 0 < g * k.factorial := Nat.mul_pos hg1 (Nat.factorial_pos k); exact_mod_cast this
        have hratio : (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) / 1 ≤
            (1 + smallKConstGtOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
          have hk13_nn : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
          have h1le : 1 + (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
              1 + smallKConstGtOne * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by nlinarith
          nlinarith
        have hbd := card_pow_le_of_var_bound_delta_lt hk hn hM_pos zero_lt_one
          ((by norm_num : (0 : ℝ) ≤ 248).trans smallKConstGtOne_ge) hδ
          (by simpa using card_pow_two_mul_div_le_intVariance hg1 hAne hSidon) hratio
        push_cast at hbd; linarith
      · push Not at hδ
        have hkol := sSup_abs_sumRV_sub_cdf_gaussianReal_le hk hn hA hvar_pos
        have hprob_lb := large_k_normal_prob_lower hk hn hA hvar_pos hδ
          (measurable_of_finite (sumRV k A)).aemeasurable (by norm_num) hkol
        dsimp only at hprob_lb
        set t : ℕ := ⌈(k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)⌉₊
        have ht_pos : (0 : ℝ) < (t : ℝ) :=
          Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
        have hprob_ub :
            (sidonSampleMeasure k A).real
                {ω | -((t : ℕ) : ℝ) < sumRV k A ω ∧
                  sumRV k A ω ≤ ((t : ℕ) : ℝ)} ≤
              2 * (t : ℝ) * ((g * k.factorial : ℕ) : ℝ) / (A.card : ℝ) ^ k := by
          classical
          rw [measureReal_sidonSampleMeasure]
          have hrew : (Finset.univ.filter fun ω : Fin k → ↥A ↦
                -((t : ℕ) : ℝ) < sumRV k A ω ∧
                  sumRV k A ω ≤ ((t : ℕ) : ℝ)) =
              Finset.univ.filter fun ω : Fin k → ↥A ↦
                -((t : ℕ) : ℝ) < ((∑ i, (ω i : ℤ) : ℤ) : ℝ) - (k : ℝ) * intMean A ∧
                  ((∑ i, (ω i : ℤ) : ℤ) : ℝ) - (k : ℝ) * intMean A ≤ ((t : ℕ) : ℝ) := by
            ext ω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, sumRV_eq_sub_intMean]
          rw [hrew]
          have hcnt_real :
              ((Finset.univ.filter fun ω : Fin k → ↥A ↦
                  -((t : ℕ) : ℝ) < ((∑ i, (ω i : ℤ) : ℤ) : ℝ) - (k : ℝ) * intMean A ∧
                    ((∑ i, (ω i : ℤ) : ℤ) : ℝ) - (k : ℝ) * intMean A ≤ ((t : ℕ) : ℝ)).card :
                ℝ) ≤ 2 * (t : ℝ) * ((g * k.factorial : ℕ) : ℝ) := by
            exact_mod_cast card_filter_sub_mean_in_Ioc_le (Finset.univ : Finset (Fin k → ↥A))
              (fun ω ↦ ∑ i, (ω i : ℤ)) ((k : ℝ) * intMean A) t (g * k.factorial)
              (card_sum_fiber_le_of_isAddSidonOfOrder hSidon)
          exact div_le_div_of_nonneg_right hcnt_real (by positivity)
        have hcombine : 1 - 124 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
            ((g * k.factorial : ℕ) : ℝ) * ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) /
              (A.card : ℝ) ^ k := by
          have hmul_ub := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hprob_ub
              (by positivity : 0 ≤ (n : ℝ) * √(Real.pi * (k : ℝ) / 2)))
            (by positivity : 0 ≤ 2 * (t : ℝ))
          have heq : (2 * (t : ℝ) * ((g * k.factorial : ℕ) : ℝ) / (A.card : ℝ) ^ k) *
                ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) =
              ((g * k.factorial : ℕ) : ℝ) * ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) /
                (A.card : ℝ) ^ k := by field_simp [ht_pos.ne']
          rw [heq] at hmul_ub; linarith [show (16 : ℝ) + 4 * 27 = 124 by norm_num]
        have hk13_le : (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 250 := by
          have h250 : (250 : ℝ) ^ 3 ≤ (k : ℝ) := by
            have : 250 ^ 3 ≤ smallKMaxGtOne := by rw [smallKMaxGtOne]; norm_num
            exact_mod_cast this.trans hk_big.le
          simpa using rpow_neg_third_le_inv_of_cube_le (by norm_num) h250
        have h248 : 2 * (124 : ℝ) ≤ smallKConstGtOne := by
          have h248_ge := smallKConstGtOne_ge; linarith
        have hinv_bd := card_pow_le_of_one_sub_le_div hAne (by norm_num : (0 : ℝ) ≤ 124)
          (by positivity) (by positivity) h248
          (by linarith [mul_le_mul_of_nonneg_left hk13_le (by norm_num : (0 : ℝ) ≤ 124)])
          hcombine
        calc (A.card : ℝ) ^ k ≤ ((g * k.factorial : ℕ) : ℝ) *
              (1 + smallKConstGtOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
              ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) := hinv_bd
          _ = √(Real.pi * (k : ℝ) / 2) * (k.factorial : ℝ) * (g : ℝ) *
                (1 + smallKConstGtOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
              push_cast; ring

/-- Main upper bound for `maxAddSidonCard` when `g > 1`: there exists an absolute constant
`C > 0` such that for all `1 ≤ k`, `1 < g`, `1 ≤ n`,
`F_{k,g}(n) ≤ (√(π k / 2) * k! * g * (1 + C k^(-1/3)) * n)^(1/k)`. -/
theorem exists_const_maxAddSidonCard_le_normal_upper_bound_gt_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {k g n : ℕ}, 1 ≤ k → 1 < g → 1 ≤ n →
      (maxAddSidonCard k g n : ℝ) ≤
        (√(Real.pi * (k : ℝ) / 2) * (k.factorial : ℝ) * (g : ℝ) *
          (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_card_le_normal_upper_bound_gt_one
  refine ⟨C, hC, fun {k g n} hk hg hn ↦ ?_⟩
  obtain ⟨A, hA, hSidon, hcard⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_card_eq (g := g) (n := n) (Or.inl hk)
  rw [← hcard]; exact hbound hk hg hn hA hSidon

private lemma factorial_eq_choose_mul_ceil_floor_factorial (k : ℕ) :
    k.factorial = k.choose (k / 2) * ((k + 1) / 2).factorial * (k / 2).factorial := by
  have hk_sub : k - k / 2 = (k + 1) / 2 := by omega
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self k 2)
  rw [hk_sub] at h; linarith [h]

private lemma choose_le_two_pow (k m : ℕ) : k.choose m ≤ 2 ^ k := by
  by_cases hm : m ≤ k
  · calc k.choose m ≤ ∑ j ∈ Finset.range (k + 1), k.choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ k := Nat.sum_range_choose k
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]; exact Nat.zero_le _

private lemma diffRV_neg_lt_and_le_prob_le {k : ℕ} (hk : 1 ≤ k) {A : Finset ℤ}
    (hAne : A.Nonempty) (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1) (t : ℕ) :
    (sidonSampleMeasure k A).real
        {ω | -((t : ℕ) : ℝ) < diffRV k A ω ∧
          diffRV k A ω ≤ ((t : ℕ) : ℝ)} ≤
      2 * (t : ℝ) * ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ) /
          (A.card : ℝ) ^ k +
        ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) := by
  classical
  set p := (k + 1) / 2
  set q := k / 2
  have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  rw [measureReal_sidonSampleMeasure]
  let f_split := splitHalfEquiv k A
  let S_win : Finset (Fin k → ↥A) := Finset.univ.filter fun ω ↦
    -((t : ℕ) : ℝ) < diffRV k A ω ∧
      diffRV k A ω ≤ ((t : ℕ) : ℝ)
  let S_disj : Finset ((Fin p → ↥A) × (Fin q → ↥A)) :=
    Finset.univ.filter fun ab ↦ ∀ i j, ab.1 i ≠ ab.2 j
  let S_ovlp : Finset ((Fin p → ↥A) × (Fin q → ↥A)) :=
    Finset.univ.filter fun ab ↦ ∃ i j, ab.1 i = ab.2 j
  let z : (Fin p → ↥A) × (Fin q → ↥A) → ℤ :=
    fun ab ↦ (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ))
  let μ : ℝ := ((p : ℝ) - (q : ℝ)) * intMean A
  have hdisj_fiber : ∀ c : ℤ, (S_disj.filter fun ab ↦ z ab = c).card ≤
      p.factorial * q.factorial := fun c ↦ by
    have hfilt : S_disj.filter (fun ab ↦ z ab = c) =
        Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦
          (∀ i j, ab.1 i ≠ ab.2 j) ∧ z ab = c := by ext ab; simp [S_disj, z]
    rw [hfilt]; exact card_disjoint_diff_fiber_le_of_isAddSidonOfOrder hSidon c
  have hcard_disj := card_filter_sub_mean_in_Ioc_le S_disj z μ t
    (p.factorial * q.factorial) hdisj_fiber
  have hcard_ovlp := card_overlap_pairs_le hk A
  have hwin_sub : S_win.image f_split ⊆
      (S_disj.filter fun ab ↦
        -((t : ℕ) : ℝ) < (z ab : ℝ) - μ ∧ (z ab : ℝ) - μ ≤ ((t : ℕ) : ℝ)) ∪ S_ovlp := by
    intro ab hab
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hab
    have hdiff_eq : (z (f_split ω) : ℝ) - μ = diffRV k A ω := by
      dsimp only [z, μ, p, q, f_split]
      rw [diffRV_eq_sub_intMean]
      simp only [splitHalfEquiv_fst, splitHalfEquiv_snd]
    by_cases hdisj : ∀ i j, (f_split ω).1 i ≠ (f_split ω).2 j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩,
          hdiff_eq ▸ (Finset.mem_filter.mp hω).2⟩)
    · push Not at hdisj
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩)
  have hwin_card_le : S_win.card ≤
      2 * t * (p.factorial * q.factorial) + p * q * A.card ^ (k - 1) := by
    calc S_win.card = (S_win.image f_split).card :=
          (Finset.card_image_of_injective S_win f_split.injective).symm
      _ ≤ ((S_disj.filter fun ab ↦
            -((t : ℕ) : ℝ) < (z ab : ℝ) - μ ∧ (z ab : ℝ) - μ ≤ ((t : ℕ) : ℝ)) ∪ S_ovlp).card :=
          Finset.card_le_card hwin_sub
      _ ≤ (S_disj.filter fun ab ↦
            -((t : ℕ) : ℝ) < (z ab : ℝ) - μ ∧ (z ab : ℝ) - μ ≤ ((t : ℕ) : ℝ)).card +
          S_ovlp.card := Finset.card_union_le _ _
      _ ≤ 2 * t * (p.factorial * q.factorial) + p * q * A.card ^ (k - 1) :=
          Nat.add_le_add hcard_disj hcard_ovlp
  have hpow_k : (A.card : ℝ) ^ k = (A.card : ℝ) * (A.card : ℝ) ^ (k - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨m, rfl⟩
    simp [pow_succ']
  have hwin_real : (S_win.card : ℝ) ≤
      2 * (t : ℝ) * ((p.factorial * q.factorial : ℕ) : ℝ) +
        ((p * q : ℕ) : ℝ) * (A.card : ℝ) ^ (k - 1) := by exact_mod_cast hwin_card_le
  have hterm_eq : ((p * q : ℕ) : ℝ) * (A.card : ℝ) ^ (k - 1) / (A.card : ℝ) ^ k =
      ((p * q : ℕ) : ℝ) / (A.card : ℝ) := by
    rw [hpow_k]
    have hpow_ne : (A.card : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hA_real_pos.ne'
    field_simp [hA_real_pos.ne', hpow_ne]
  calc (S_win.card : ℝ) / (A.card : ℝ) ^ k
      ≤ (2 * (t : ℝ) * ((p.factorial * q.factorial : ℕ) : ℝ) +
          ((p * q : ℕ) : ℝ) * (A.card : ℝ) ^ (k - 1)) / (A.card : ℝ) ^ k :=
        div_le_div_of_nonneg_right hwin_real (by positivity)
    _ = 2 * (t : ℝ) * ((p.factorial * q.factorial : ℕ) : ℝ) / (A.card : ℝ) ^ k +
          ((p * q : ℕ) : ℝ) * (A.card : ℝ) ^ (k - 1) / (A.card : ℝ) ^ k := add_div _ _ _
    _ = 2 * (t : ℝ) * ((p.factorial * q.factorial : ℕ) : ℝ) / (A.card : ℝ) ^ k +
          ((p * q : ℕ) : ℝ) / (A.card : ℝ) := by rw [hterm_eq]

private lemma card_pow_one_small_k {k n : ℕ} (hk : 1 ≤ k) (hkK : k ≤ smallKMaxOne)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1) :
    (A.card : ℝ) ^ k ≤
      (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) *
        (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
  have h2pow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ smallKMaxOne := pow_le_pow_right₀ (by norm_num) hkK
  have htriv : (A.card : ℝ) ^ k ≤
      ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ)) *
        ((2 : ℝ) ^ smallKMaxOne * (k : ℝ)) * (n : ℝ) := by
    have h0 : (A.card : ℝ) ^ k ≤ (k.factorial : ℝ) * (k : ℝ) * (n : ℝ) := by
      have hnat : (A.card : ℝ) ^ k ≤ ((1 * k.factorial * k * n : ℕ) : ℝ) := by
        exact_mod_cast card_pow_le_of_isAddSidonOfOrder hk hA hSidon
      simpa [Nat.cast_mul, one_mul] using hnat
    have hfac : (k.factorial : ℝ) ≤
        (2 : ℝ) ^ smallKMaxOne *
          ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ)) := by
      rw [ceil_half_natCast, floor_half_natCast]
      have hch : (k.choose (k / 2) : ℝ) ≤ (2 : ℝ) ^ smallKMaxOne := by
        have hch0 : (k.choose (k / 2) : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast choose_le_two_pow k (k / 2)
        exact hch0.trans h2pow_le
      have heq_fac : (k.factorial : ℝ) = (k.choose (k / 2) : ℝ) *
          ((((k + 1) / 2).factorial : ℝ) * ((k / 2).factorial : ℝ)) := by
        have hnat_fac := factorial_eq_choose_mul_ceil_floor_factorial k
        rw [hnat_fac, mul_assoc]; push_cast; rfl
      rw [heq_fac]; exact mul_le_mul_of_nonneg_right hch (by positivity)
    have h1 : (k.factorial : ℝ) * (k : ℝ) * (n : ℝ) ≤
        ((2 : ℝ) ^ smallKMaxOne *
          ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ))) *
          (k : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg k)) (Nat.cast_nonneg n)
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsqrt1 : 1 ≤ √(Real.pi * (k : ℝ) / 2) := Real.one_le_sqrt.mpr (by
    have := Real.pi_gt_three; nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hk43_le_pow : (k : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ smallKMaxOne := by
    have hk13_le_k : (k : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
        (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (smallKMaxOne / 2) := by
      have hk_r : (k : ℝ) ≤ (smallKMaxOne : ℝ) := by exact_mod_cast hkK
      have hs_le : (smallKMaxOne : ℝ) ≤ (2 : ℝ) ^ 240 := by rw [smallKMaxOne]; norm_num
      have h240 : (2 : ℝ) ^ 240 ≤ (2 : ℝ) ^ (smallKMaxOne / 2) :=
        pow_le_pow_right₀ (by norm_num) (by rw [smallKMaxOne]; norm_num)
      exact hk_r.trans (hs_le.trans h240)
    have h2_sq : ((2 : ℝ) ^ (smallKMaxOne / 2)) ^ 2 = (2 : ℝ) ^ smallKMaxOne := by
      rw [← pow_mul, show smallKMaxOne / 2 * 2 = smallKMaxOne by rw [smallKMaxOne]; norm_num]
    nlinarith [show 0 ≤ (k : ℝ) ^ (1 / 3 : ℝ) by positivity]
  have h_k2_le : (2 : ℝ) ^ smallKMaxOne * (k : ℝ) ≤
      1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hk_pos.le]
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ smallKMaxOne * ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
      (le_mul_inv_iff₀ (by positivity : 0 < (k : ℝ) ^ (1 / 3 : ℝ))).mpr hk43_le_pow
    have h2 : (2 : ℝ) ^ smallKMaxOne * (k : ℝ) ≤
        ((2 : ℝ) ^ smallKMaxOne * (2 : ℝ) ^ smallKMaxOne) * ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
      nlinarith [show 0 ≤ (2 : ℝ) ^ smallKMaxOne by positivity]
    have h4eq : (2 : ℝ) ^ smallKMaxOne * (2 : ℝ) ^ smallKMaxOne = (4 : ℝ) ^ smallKMaxOne := by
      rw [← mul_pow]; norm_num
    have h3 : (4 : ℝ) ^ smallKMaxOne * ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤
        smallKConstOne * ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right smallKConstOne_ge_pow (by positivity)
    rw [h4eq] at h2; linarith
  have hmain : (2 : ℝ) ^ smallKMaxOne * (k : ℝ) ≤
      √(Real.pi * (k : ℝ) / 2) * (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hC_nn : 0 ≤ smallKConstOne := (by norm_num : (0 : ℝ) ≤ 1762).trans smallKConstOne_ge
    exact h_k2_le.trans (le_mul_of_one_le_left (by positivity) hsqrt1)
  calc (A.card : ℝ) ^ k
      ≤ ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ)) *
          ((2 : ℝ) ^ smallKMaxOne * (k : ℝ)) * (n : ℝ) := htriv
    _ ≤ ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ)) *
          (√(Real.pi * (k : ℝ) / 2) * (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ)))) *
          (n : ℝ) := by gcongr
    _ = (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
          √(Real.pi * (k : ℝ) / 2) *
          (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by ring

private lemma card_pow_one_large_k_of_card_ge {k n : ℕ} (hk_big : smallKMaxOne < k)
    (hn : 1 ≤ n) {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1)
    (hcard_ge : (k : ℝ) ^ (5 / 2 : ℝ) ≤ (A.card : ℝ)) :
    (A.card : ℝ) ^ k ≤
      (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) *
        (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
  have hk : 1 ≤ k := by
    have : 1 ≤ smallKMaxOne := by rw [smallKMaxOne]; norm_num
    omega
  have hk2 : 2 ≤ k := by
    have : 2 ≤ smallKMaxOne := by rw [smallKMaxOne]; norm_num
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hA_gt_k2 : (k : ℝ) ^ 2 < (A.card : ℝ) := by
    have h52 : (k : ℝ) ^ (5 / 2 : ℝ) = (k : ℝ) ^ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hk_pos]; norm_num
    have hk_half_gt1 : 1 < (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast hk2
    nlinarith [sq_pos_of_pos hk_pos]
  have hpq_le_k2 : (((k + 1) / 2) * (k / 2) : ℕ) ≤ k ^ 2 := by
    calc ((k + 1) / 2) * (k / 2) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
      _ = k ^ 2 := (sq k).symm
  have hpq_lt_A : ((k + 1) / 2) * (k / 2) < A.card := by
    have hle : ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hpq_le_k2
    exact_mod_cast hle.trans_lt hA_gt_k2
  have hA2 : 2 ≤ A.card := by
    have : (2 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
    exact_mod_cast (this.trans_lt hA_gt_k2).le
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hvar_pos := intVariance_pos_of_two_le_card hA2
  have hpq_div_le : ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) ≤
      (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hdiv1 : ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) ≤
        (k : ℝ) ^ 2 / (k : ℝ) ^ (5 / 2 : ℝ) :=
      div_le_div₀ (by positivity) (by exact_mod_cast hpq_le_k2) (by positivity) hcard_ge
    have hpow_eq : (k : ℝ) ^ 2 / (k : ℝ) ^ (5 / 2 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_sub hk_pos]; norm_num
    exact hdiv1.trans (hpow_eq ▸ Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num))
  have hk13_le : (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 1800 := by
    have h1800 : (1800 : ℝ) ^ 3 ≤ (k : ℝ) := by
      have : 1800 ^ 3 ≤ smallKMaxOne := by rw [smallKMaxOne]; norm_num
      exact_mod_cast this.trans hk_big.le
    simpa using rpow_neg_third_le_inv_of_cube_le (by norm_num) h1800
  by_cases hδ : intVariance A / (n : ℝ) ^ 2 < Real.pi / 24
  · set α : ℝ := ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ)
    have h3α_le : 3 * α ≤ 1 / 2 := by linarith [hpq_div_le.trans hk13_le]
    have hbern : 1 - 3 * α ≤ (1 - α) ^ 3 := by
      have hα_le3 : α ≤ 3 := by linarith [show 0 ≤ α by positivity]
      have hid : (1 - α) ^ 3 - (1 - 3 * α) = α ^ 2 * (3 - α) := by ring
      nlinarith [sq_nonneg α]
    have h13α_pos : 0 < 1 - 3 * α := by linarith
    set fac : ℝ := (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ)
    have hvar_bd : (1 - 3 * α) * ((A.card : ℝ) ^ (2 * k) / (12 * fac ^ 2)) ≤
        (k : ℝ) * intVariance A + 1 / 12 := by
      have h1 := mul_le_mul_of_nonneg_right hbern
        (by positivity : 0 ≤ (A.card : ℝ) ^ (2 * k) / (12 * fac ^ 2))
      have h2 := card_pow_two_mul_div_le_intVariance_one hk hpq_lt_A hSidon
      have h2' : (1 - α) ^ 3 * ((A.card : ℝ) ^ (2 * k) / (12 * fac ^ 2)) ≤
          (k : ℝ) * intVariance A + 1 / 12 := by simpa [fac, α, Nat.cast_mul] using h2
      exact h1.trans h2'
    have hratio : (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) / (1 - 3 * α) ≤
        (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
      have hnum_le : 1 + (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
          (1 - 3 * α) * (1 + 8 * (k : ℝ) ^ (-(1 / 3 : ℝ))) := by
        have hk13_nn : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
        have h3le : 3 * α ≤ 3 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by linarith
        have h16 : 0 ≤ 1 - 6 * α := by linarith
        have hdiff : (1 - 3 * α) * (1 + 8 * (k : ℝ) ^ (-(1 / 3 : ℝ))) -
            (1 + (k : ℝ) ^ (-(1 / 3 : ℝ))) =
            (7 - 24 * α) * (k : ℝ) ^ (-(1 / 3 : ℝ)) - 3 * α := by ring
        have h724 : (4 : ℝ) ≤ 7 - 24 * α := by linarith
        have h1 : 4 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (7 - 24 * α) * (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right h724 hk13_nn
        linarith
      have h8C : (8 : ℝ) ≤ smallKConstOne :=
        (by norm_num : (8 : ℝ) ≤ 1762).trans smallKConstOne_ge
      have h18 : 1 + 8 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
          (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
        have : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
        have : 1 + 8 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
            1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by nlinarith
        nlinarith
      exact ((div_le_iff₀ h13α_pos).mpr (by linarith)).trans h18
    exact card_pow_le_of_var_bound_delta_lt hk hn (by positivity) h13α_pos
      ((by norm_num : (0 : ℝ) ≤ 1762).trans smallKConstOne_ge) hδ hvar_bd hratio
  · push Not at hδ
    have hkol0 := sSup_abs_diffRV_sub_cdf_gaussianReal_le hk2 hn hA hvar_pos
    have hkol : sSup (Set.range fun x : ℝ ↦
          |(sidonSampleMeasure k A).real
              {ω | diffRV k A ω ≤ x} -
            cdf (gaussianReal 0 ⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2,
              by positivity⟩) x|) ≤
        216 / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
      have hq_lb : (k : ℝ) / 3 ≤ (⌊(k : ℝ) / 2⌋₊ : ℝ) := by
        rw [floor_half_natCast]
        have : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 3 * (k / 2))
        linarith
      have hδ_pos : 0 < intVariance A / (n : ℝ) ^ 2 := by positivity
      have hsqrt_le : √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
          √3 * √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hsqrt3 : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hden_pos : 0 < √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
        have hq1 : 1 ≤ ⌊(k : ℝ) / 2⌋₊ := by rw [floor_half_natCast]; omega
        have hq1_r : (0 : ℝ) < (⌊(k : ℝ) / 2⌋₊ : ℝ) := Nat.cast_pos.mpr hq1
        positivity
      refine hkol0.trans ?_
      rw [show (4 : ℝ) * (27 / √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2))) =
        (4 * 27) / √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2)) by ring]
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      calc 4 * 27 * √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2))
          ≤ 108 * (√3 * √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2))) := by
            nlinarith
        _ ≤ 108 * (2 * √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2))) := by
            nlinarith [mul_le_mul_of_nonneg_right hsqrt3 hden_pos.le]
        _ = 216 * √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by ring
    have hprob_lb := large_k_normal_prob_lower hk hn hA hvar_pos hδ
      (measurable_of_finite (diffRV k A)).aemeasurable (by norm_num) hkol
    dsimp only at hprob_lb
    set t : ℕ := ⌈(k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)⌉₊
    have ht_ge : (k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have ht_pos : (0 : ℝ) < (t : ℝ) :=
      Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
    have hprob_ub := diffRV_neg_lt_and_le_prob_le hk hAne hSidon t
    have hovlp_err :
        ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) *
            ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) ≤
          (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hnt_le : (n : ℝ) / (t : ℝ) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hk_pos.le, div_le_iff₀ ht_pos]
        have hk13_pos : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := by positivity
        calc (n : ℝ) = ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ * ((k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)) := by
              field_simp [hk13_pos.ne']
          _ ≤ ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (t : ℝ) :=
              mul_le_mul_of_nonneg_left ht_ge (by positivity)
      have hsqrt_le_k12 : √(Real.pi * (k : ℝ) / 2) / 2 ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hsq : (√(Real.pi * (k : ℝ) / 2) / 2) ^ 2 ≤ (√(k : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le]; nlinarith
        rw [← Real.sqrt_eq_rpow]; exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
      have hpq_le_k2_real :
          ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 : ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) ≤
            (k : ℝ) ^ 2 / (k : ℝ) ^ (5 / 2 : ℝ) :=
          div_le_div₀ (by positivity) (by exact_mod_cast hpq_le_k2) (by positivity) hcard_ge
        have h2 : (k : ℝ) ^ 2 / (k : ℝ) ^ (5 / 2 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_sub hk_pos]; norm_num
        exact h1.trans_eq h2
      calc ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) *
              ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ))
          = ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) *
              (√(Real.pi * (k : ℝ) / 2) / 2) * ((n : ℝ) / (t : ℝ)) := by ring
        _ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul (mul_le_mul hpq_le_k2_real hsqrt_le_k12 (by positivity) (by positivity))
              hnt_le (by positivity) (by positivity)
        _ = (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
            rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hcombine : 1 - 881 * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ) *
          ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (A.card : ℝ) ^ k := by
      have hmul_ub := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprob_ub
          (by positivity : 0 ≤ (n : ℝ) * √(Real.pi * (k : ℝ) / 2)))
        (by positivity : 0 ≤ 2 * (t : ℝ))
      have heq : (2 * (t : ℝ) * ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ) /
            (A.card : ℝ) ^ k +
            ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ)) *
            ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) =
          ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ) *
              ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (A.card : ℝ) ^ k +
            ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ) *
              ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) / (2 * (t : ℝ)) := by
        field_simp [ht_pos.ne']
      rw [heq] at hmul_ub; linarith [show (16 : ℝ) + 4 * 216 = 880 by norm_num]
    have h2_881 : 2 * (881 : ℝ) ≤ smallKConstOne := by
      have : (1762 : ℝ) ≤ smallKConstOne := smallKConstOne_ge; linarith
    have hinv_bd := card_pow_le_of_one_sub_le_div hAne (by norm_num : (0 : ℝ) ≤ 881)
      (by positivity) (by positivity) h2_881
      (by linarith [mul_le_mul_of_nonneg_left hk13_le (by norm_num : (0 : ℝ) ≤ 881)])
      hcombine
    calc (A.card : ℝ) ^ k ≤
          ((((k + 1) / 2).factorial * (k / 2).factorial : ℕ) : ℝ) *
            (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
            ((n : ℝ) * √(Real.pi * (k : ℝ) / 2)) := hinv_bd
      _ = (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
            √(Real.pi * (k : ℝ) / 2) *
            (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
          rw [ceil_half_natCast, floor_half_natCast]; push_cast; ring

private lemma normal_upper_bound_one_mono_const {k n : ℕ} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    {A : Finset ℤ}
    (h : (A.card : ℝ) ^ k ≤
      (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) * (1 + C₁ * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ)) :
    (A.card : ℝ) ^ k ≤
      (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) * (1 + C₂ * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
  have hk13_nn : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have h1C : 1 + C₁ * (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 + C₂ * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_right hC hk13_nn]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1C (by positivity)) (Nat.cast_nonneg n))

/-- Unconditional main upper bound for `g = 1`: there exists an absolute constant `C > 0` such
that for all `1 ≤ k`, `1 ≤ n`, and every $B_k[1]$ subset `A ⊆ {1, ..., n}`,
`|A| ≤ (⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + C k^(-1/3)) * n)^(1/k)`. -/
theorem exists_const_card_le_normal_upper_bound_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ}, 1 ≤ k → 1 ≤ n →
      ∀ {A : Finset ℤ}, A ⊆ Finset.Icc 1 (n : ℤ) →
        Set.IsAddSidonOfOrder (A : Set ℤ) k 1 →
        (A.card : ℝ) ≤
          ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
            √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
            (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  refine ⟨smallKConstOne, lt_of_lt_of_le (by norm_num) smallKConstOne_ge,
    fun {k n} hk hn {A} hA hSidon ↦ ?_⟩
  refine rpow_one_div_le_of_pow_le (Nat.cast_nonneg _) hk ?_
  by_cases hk_small : k ≤ smallKMaxOne
  · exact card_pow_one_small_k hk hk_small hA hSidon
  · have hk_big : smallKMaxOne < k := lt_of_not_ge hk_small
    have hk72 : 10 ^ 72 ≤ k := by rw [smallKMaxOne] at hk_big; omega
    have hk40 : 10 ^ 40 ≤ k := by omega
    have hk12 : 10 ^ 12 ≤ k := by omega
    have hC25 : (25 : ℝ) ≤ smallKConstOne :=
      (by norm_num : (25 : ℝ) ≤ 1762).trans smallKConstOne_ge
    have hC200 : (200 : ℝ) ≤ smallKConstOne :=
      (by norm_num : (200 : ℝ) ≤ 1762).trans smallKConstOne_ge
    have hC600 : (600 : ℝ) ≤ smallKConstOne :=
      (by norm_num : (600 : ℝ) ≤ 1762).trans smallKConstOne_ge
    by_cases hcard_ge : (k : ℝ) ^ (5 / 2 : ℝ) ≤ (A.card : ℝ)
    · exact card_pow_one_large_k_of_card_ge hk_big hn hA hSidon hcard_ge
    · push Not at hcard_ge
      by_cases hcard_le13 : (A.card : ℝ) ≤ (k : ℝ) ^ (13 / 9 : ℝ)
      · have h0 := card_pow_le_normal_upper_bound_one_of_le_rpow hk72 hn hA hSidon hcard_le13
        have hC_nn : 0 ≤ smallKConstOne :=
          (by norm_num : (0 : ℝ) ≤ 1762).trans smallKConstOne_ge
        have h1C : (1 : ℝ) ≤ 1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
          linarith [mul_nonneg hC_nn (by positivity : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)))]
        calc (A.card : ℝ) ^ k
            ≤ (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
                √(Real.pi * (k : ℝ) / 2) * (n : ℝ) := h0
          _ = (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
                √(Real.pi * (k : ℝ) / 2) * 1 * (n : ℝ) := by ring
          _ ≤ (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
                √(Real.pi * (k : ℝ) / 2) *
                (1 + smallKConstOne * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) := by
              gcongr
      · push Not at hcard_le13
        by_cases hcard_lt53 : (A.card : ℝ) < (k : ℝ) ^ (5 / 3 : ℝ)
        · have hlog_le : (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (A.card : ℝ) :=
            (rpow_four_thirds_mul_log_sq_le_rpow hk72).trans hcard_le13.le
          have h43_le : (k : ℝ) ^ (4 / 3 : ℝ) ≤ (A.card : ℝ) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hle : (k : ℝ) ^ (4 / 3 : ℝ) ≤ (k : ℝ) ^ (13 / 9 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
            exact hle.trans hcard_le13.le
          by_cases hδ : intVariance A / (n : ℝ) ^ 2 < Real.pi / 24
          · have hD_lb := rpow_four_thirds_sub_mul_le_card_disjointMultisetPairs hk12 h43_le
            have hbd := card_pow_le_normal_upper_bound_one_of_rpow_four_thirds_delta_lt
              hk12 hn hA hSidon hD_lb h43_le hδ
            exact normal_upper_bound_one_mono_const hC200 hbd
          · push Not at hδ
            have hbd := card_pow_le_normal_upper_bound_one_of_mid_delta_ge_log_sq
              hk40 hn hA hSidon hlog_le hcard_lt53 hδ
            exact normal_upper_bound_one_mono_const hC600 hbd
        · push Not at hcard_lt53
          by_cases hδ : intVariance A / (n : ℝ) ^ 2 < Real.pi / 24
          · have hD_lb := rpow_five_thirds_sub_mul_le_card_disjointMultisetPairs hk12 hcard_lt53
            have hbd := card_pow_le_normal_upper_bound_one_of_mid_delta_lt
              hk12 hn hA hSidon hD_lb hcard_lt53 hδ
            exact normal_upper_bound_one_mono_const hC25 hbd
          · push Not at hδ
            have hbd := card_pow_le_normal_upper_bound_one_of_mid_delta_ge
              hk12 hn hA hSidon hcard_lt53 hcard_ge hδ
            exact normal_upper_bound_one_mono_const hC600 hbd

/-- Unconditional main upper bound for `maxAddSidonCard` when `g = 1`: there exists an absolute
constant `C > 0` such that for all `1 ≤ k` and `1 ≤ n`,
`F_{k,1}(n) ≤ (⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + C k^(-1/3)) * n)^(1/k)`. -/
theorem exists_const_maxAddSidonCard_le_normal_upper_bound_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ}, 1 ≤ k → 1 ≤ n →
      (maxAddSidonCard k 1 n : ℝ) ≤
        ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
          √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
          (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_card_le_normal_upper_bound_one
  refine ⟨C, hC, fun {k n} hk hn ↦ ?_⟩
  obtain ⟨A, hA, hSidon, hcard⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_card_eq (g := 1) (n := n) (Or.inl hk)
  rw [← hcard]; exact hbound hk hn hA hSidon

/-- Main upper bound for `g = 1` with `k^(5/2) ≤ |A|`: there exists an absolute constant `C > 0`
such that for all `1 ≤ k`, `1 ≤ n`, and every $B_k[1]$ subset `A ⊆ {1, ..., n}` with
`k^(5/2) ≤ |A|`, `|A| ≤ (⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + C k^(-1/3)) * n)^(1/k)`. -/
theorem exists_const_card_le_normal_upper_bound_one_of_card_ge :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ}, 1 ≤ k → 1 ≤ n →
      ∀ {A : Finset ℤ}, A ⊆ Finset.Icc 1 (n : ℤ) →
        Set.IsAddSidonOfOrder (A : Set ℤ) k 1 →
        (k : ℝ) ^ (5 / 2 : ℝ) ≤ (A.card : ℝ) →
        (A.card : ℝ) ≤
          ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
            √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
            (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  refine ⟨smallKConstOne, lt_of_lt_of_le (by norm_num) smallKConstOne_ge,
    fun {k n} hk hn {A} hA hSidon hcard_ge ↦ ?_⟩
  refine rpow_one_div_le_of_pow_le (Nat.cast_nonneg _) hk ?_
  by_cases hk_small : k ≤ smallKMaxOne
  · exact card_pow_one_small_k hk hk_small hA hSidon
  · exact card_pow_one_large_k_of_card_ge (lt_of_not_ge hk_small) hn hA hSidon hcard_ge

/-- Main upper bound for `g = 1` when `k^(3k) ≤ n`: there exists an absolute constant `C > 0`
such that for all `1 ≤ k`, `k^(3k) ≤ n`, and every $B_k[1]$ subset `A ⊆ {1, ..., n}`,
`|A| ≤ (⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + C k^(-1/3)) * n)^(1/k)`. -/
theorem exists_const_card_le_normal_upper_bound_one_of_large_n :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ}, 1 ≤ k → k ^ (3 * k) ≤ n →
      ∀ {A : Finset ℤ}, A ⊆ Finset.Icc 1 (n : ℤ) →
        Set.IsAddSidonOfOrder (A : Set ℤ) k 1 →
        (A.card : ℝ) ≤
          ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
            √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
            (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_card_le_normal_upper_bound_one_of_card_ge
  refine ⟨C, hC, fun {k n} hk hn {A} hA hSidon ↦ ?_⟩
  have hn1 : 1 ≤ n := (Nat.one_le_pow (3 * k) k hk).trans hn
  by_cases hcard : (k : ℝ) ^ (5 / 2 : ℝ) ≤ (A.card : ℝ)
  · exact hbound hk hn1 hA hSidon hcard
  · push Not at hcard
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_52_le_3 : (k : ℝ) ^ (5 / 2 : ℝ) ≤ (k : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (k : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have h1 : (1 : ℝ) ≤ (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : (1 : ℝ) ≤ (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h3 : (1 : ℝ) ≤ √(Real.pi * (k : ℝ) / 2) := Real.one_le_sqrt.mpr (by
      linarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ Real.pi / 2)])
    have h4 : (1 : ℝ) ≤ 1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      linarith [show 0 ≤ C * (k : ℝ) ^ (-(1 / 3 : ℝ)) by positivity]
    have h1234 : 1 ≤ (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
    have hbase_ge : (k : ℝ) ^ (3 * k) ≤
        (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
          √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) * (n : ℝ) :=
      (by exact_mod_cast hn : (k : ℝ) ^ (3 * k) ≤ (n : ℝ)).trans
        (le_mul_of_one_le_left (by positivity) h1234)
    have hrpow_k3 : (k : ℝ) ^ 3 = ((k : ℝ) ^ (3 * k)) ^ ((1 : ℝ) / (k : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      rw [← Real.rpow_natCast (k : ℝ) (3 * k), ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (k : ℝ) 3]
      congr 1; push_cast; field_simp [hk_ne]
    calc (A.card : ℝ) ≤ (k : ℝ) ^ (5 / 2 : ℝ) := hcard.le
      _ ≤ (k : ℝ) ^ 3 := hk_52_le_3
      _ = ((k : ℝ) ^ (3 * k)) ^ ((1 : ℝ) / (k : ℝ)) := hrpow_k3
      _ ≤ ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
            √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
            (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbase_ge (by positivity)

/-- Unconditional additive upper bound for `g = 1`: there exists an absolute constant `C > 0`
such that for all `1 ≤ k`, `1 ≤ n`, and every $B_k[1]$ subset `A ⊆ {1, ..., n}`,
`|A| ≤ (⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + C k^(-1/3)) * n)^(1/k) + k^(5/2)`. -/
theorem exists_const_card_le_normal_upper_bound_one_add :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ}, 1 ≤ k → 1 ≤ n →
      ∀ {A : Finset ℤ}, A ⊆ Finset.Icc 1 (n : ℤ) →
        Set.IsAddSidonOfOrder (A : Set ℤ) k 1 →
        (A.card : ℝ) ≤
          ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
            √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
            (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) + (k : ℝ) ^ (5 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_card_le_normal_upper_bound_one_of_card_ge
  refine ⟨C, hC, fun {k n} hk hn {A} hA hSidon ↦ ?_⟩
  by_cases hcard : (k : ℝ) ^ (5 / 2 : ℝ) ≤ (A.card : ℝ)
  · linarith [hbound hk hn hA hSidon hcard, show 0 ≤ (k : ℝ) ^ (5 / 2 : ℝ) by positivity]
  · push Not at hcard
    have hnn : 0 ≤ ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
        (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by positivity
    linarith

/-- Main upper bound for `maxAddSidonCard` when `g = 1` and `k^(3k) ≤ n`: there exists an
absolute constant `C > 0` such that for all `1 ≤ k` and `k^(3k) ≤ n`,
`F_{k,1}(n) ≤ (⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + C k^(-1/3)) * n)^(1/k)`. -/
theorem exists_const_maxAddSidonCard_le_normal_upper_bound_one_of_large_n :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ}, 1 ≤ k → k ^ (3 * k) ≤ n →
      (maxAddSidonCard k 1 n : ℝ) ≤
        ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
          √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
          (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_card_le_normal_upper_bound_one_of_large_n
  refine ⟨C, hC, fun {k n} hk hn ↦ ?_⟩
  obtain ⟨A, hA, hSidon, hcard⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_card_eq (g := 1) (n := n) (Or.inl hk)
  rw [← hcard]; exact hbound hk hn hA hSidon

/-- Unconditional additive upper bound for `maxAddSidonCard` when `g = 1`: there exists an
absolute constant `C > 0` such that for all `1 ≤ k` and `1 ≤ n`,
`F_{k,1}(n) ≤ (⌈k/2⌉! * ⌊k/2⌋! * √(π k / 2) * (1 + C k^(-1/3)) * n)^(1/k) + k^(5/2)`. -/
theorem exists_const_maxAddSidonCard_le_normal_upper_bound_one_add :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ}, 1 ≤ k → 1 ≤ n →
      (maxAddSidonCard k 1 n : ℝ) ≤
        ((⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
          √(Real.pi * (k : ℝ) / 2) * (1 + C * (k : ℝ) ^ (-(1 / 3 : ℝ))) *
          (n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) + (k : ℝ) ^ (5 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_card_le_normal_upper_bound_one_add
  refine ⟨C, hC, fun {k n} hk hn ↦ ?_⟩
  obtain ⟨A, hA, hSidon, hcard⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_card_eq (g := 1) (n := n) (Or.inl hk)
  rw [← hcard]; exact hbound hk hn hA hSidon

end Papers.arxiv_2105_03706
