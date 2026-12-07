module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Ghosh, Ezequiel Rela, "Weighted
   Inequalities for Fractional maximal functions on the infinite rooted $k$-ary tree",
   arXiv:2112.05494v1, https://arxiv.org/abs/2112.05494v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05494.FractionalMaximal

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Distribution Estimate for $A_{r,\alpha}$ and $r = 0$ Embedding on $\mathcal{T}^k$

This module proves that any nonzero weight `w ∈ \mathcal{Z}_{p,q}^{\epsilon,\alpha}` (`1 ≤ r`)
automatically satisfies the `r = 0` two-weight condition `InTwoWeightClass k p q ε α w w` (by
testing `r = 1` along adjacent vertices when `p < q` to derive a uniform positive lower bound on
`w`), and establishes the level-set distribution estimate for `A_{r,\alpha}` (Lemma 2.1,
`main-lemma`) in both one-weight and two-weight forms.

## Main declarations

* `Papers.arxiv_2112_05494.inTwoWeightClass_self_of_inWeightClass`: every nonzero weight in
  `InWeightClass` (`r ≥ 1`) belongs to `InTwoWeightClass k p q ε α w w` (`r ≥ 0`).
* `Papers.arxiv_2112_05494.twoWeight_sphericalFracAvg_distribution_le` and
  `Papers.arxiv_2112_05494.sphericalFracAvg_distribution_le`: Lemma 2.1 (`main-lemma`,
  `main.tex:231-235`) and its two-weight extension (`main.tex:482`).

## Source correspondence

* `main.tex`:
  - Definition 1.2 (`main.tex:191-197`) vs Section 3 Remark (`main.tex:479`): `r ≥ 1` to `r ≥ 0`.
  - Lemma 2.1 (`main-lemma`, `main.tex:229-236`): distribution estimate for `A_{r,\alpha}`.
  - Section 3 Remark (`main.tex:482`): two-weight distribution estimate.
-/

public section

namespace Papers.arxiv_2112_05494

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Positive Lower Bound and `r = 0` Embedding for `InWeightClass` -/

private lemma exists_adj_of_ne_root {k : ℕ} (hk : 1 ≤ k) (x : KaryTreeVertex k) :
    ∃ y : KaryTreeVertex k, (karyTree k).Adj x y := by
  let y : KaryTreeVertex k :=
    ⟨x.1 ++ [0], fun i hi ↦ by
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [List.getElem_append_left hi']
        exact x.2 i hi'
      · simpa using Nat.pos_of_ne_zero (by omega)⟩
  refine ⟨y, ?_⟩
  change (SimpleGraph.sphericallySymmetricTree (fun _ ↦ k)).Adj x y
  rw [SimpleGraph.sphericallySymmetricTree_adj]
  exact Or.inl ⟨0, hk, Subtype.ext rfl⟩

private lemma twoWeight_zero_self_of_eq {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] {p C : ℝ} (hp : 1 < p) (hC : 1 ≤ C)
    (w : KaryTreeVertex k → ℝ≥0) (E F : Set (KaryTreeVertex k)) :
    ∑' x : E, weightedMeasure k w (F ∩ karySphere k x 0) ≤
      ENNReal.ofReal C * (1 : ℝ≥0∞) *
        weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / p) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_inv_nonneg : 0 ≤ 1 / p := by positivity
  have hp_inv_le_one : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp.le
  have h1p_nonneg : 0 ≤ 1 - 1 / p := sub_nonneg.mpr hp_inv_le_one
  have hsum_eq : ∑' x : E, weightedMeasure k w (F ∩ karySphere k x 0) =
      weightedMeasure k w (E ∩ F) := by
    have hterm : ∀ x : E, weightedMeasure k w (F ∩ karySphere k x 0) =
        E.indicator (fun z ↦ if z ∈ F then (w z : ℝ≥0∞) else 0) x := by
      intro x
      rw [karySphere_zero]
      by_cases hxF : (x : KaryTreeVertex k) ∈ F
      · have hinter : F ∩ {(x : KaryTreeVertex k)} = {x.1} :=
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxF)
        rw [hinter, weightedMeasure_singleton]
        simp [hxF]
      · have hinter : F ∩ {(x : KaryTreeVertex k)} = ∅ := Set.inter_singleton_eq_empty.mpr hxF
        simp [hinter, hxF]
    calc ∑' x : E, weightedMeasure k w (F ∩ karySphere k x 0)
        = ∑' x : E, E.indicator (fun z ↦ if z ∈ F then (w z : ℝ≥0∞) else 0) x := by
          refine tsum_congr fun x ↦ ?_
          rw [hterm x]
      _ = ∑' x : KaryTreeVertex k,
            E.indicator (fun z ↦ if z ∈ F then (w z : ℝ≥0∞) else 0) x := by
          rw [← tsum_subtype E (fun z ↦ if z ∈ F then (w z : ℝ≥0∞) else 0)]
          refine tsum_congr fun x ↦ ?_
          simp [x.2]
      _ = ∑' x : KaryTreeVertex k, (E ∩ F).indicator (fun z ↦ (w z : ℝ≥0∞)) x := by
          refine tsum_congr fun z ↦ ?_
          by_cases hzE : z ∈ E <;> by_cases hzF : z ∈ F <;> simp [Set.indicator, hzE, hzF]
      _ = weightedMeasure k w (E ∩ F) := (weightedMeasure_eq_tsum_indicator w (E ∩ F)).symm
  calc ∑' x : E, weightedMeasure k w (F ∩ karySphere k x 0)
      = weightedMeasure k w (E ∩ F) := hsum_eq
    _ = weightedMeasure k w (E ∩ F) ^ ((1 / p) + (1 - 1 / p)) := by
        rw [add_sub_cancel, ENNReal.rpow_one]
    _ = weightedMeasure k w (E ∩ F) ^ (1 / p) *
          weightedMeasure k w (E ∩ F) ^ (1 - 1 / p) :=
        ENNReal.rpow_add_of_nonneg _ _ hp_inv_nonneg h1p_nonneg
    _ ≤ weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / p) := by
        have hEF_E : weightedMeasure k w (E ∩ F) ≤ weightedMeasure k w E :=
          measure_mono Set.inter_subset_left
        have hEF_F : weightedMeasure k w (E ∩ F) ≤ weightedMeasure k w F :=
          measure_mono Set.inter_subset_right
        gcongr
    _ = 1 * (1 : ℝ≥0∞) * weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / p) := by
        ring
    _ ≤ ENNReal.ofReal C * (1 : ℝ≥0∞) *
          weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / p) := by
        gcongr
        exact ENNReal.one_le_ofReal.mpr hC

private lemma twoWeight_zero_self_of_lt {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 1 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p < q) (hα1 : α ≤ 1) {w : KaryTreeVertex k → ℝ≥0}
    (hw_ne : ∃ z₀ : KaryTreeVertex k, w z₀ ≠ 0) (hw : InWeightClass k p q ε α w) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (E F : Set (KaryTreeVertex k)),
      ∑' x : E, weightedMeasure k w (F ∩ karySphere k x 0) ≤
        ENNReal.ofReal C' *
          weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / q) := by
  classical
  rcases hw with ⟨hε0, hε1, C, hC, hW⟩
  rcases hw_ne with ⟨z₀, hz₀⟩
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := hp_pos.trans hpq
  have hq1 : 1 < q := hp.trans hpq
  have h1q_le : 1 / q ≤ 1 := (div_le_one hq_pos).mpr hq1.le
  have h1q_nn : 0 ≤ 1 - 1 / q := sub_nonneg.mpr h1q_le
  set K : ℝ := max 1 (C * (k : ℝ) ^ (ε * (1 - α))) with hK_def
  have hK_ge_one : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge_one
  have hK_enn : ENNReal.ofReal C * (k : ℝ≥0∞) ^ (ε * ((1 : ℕ) : ℝ) * (1 - α)) ≤
      ENNReal.ofReal K := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk_eq : (k : ℝ≥0∞) ^ (ε * ((1 : ℕ) : ℝ) * (1 - α)) =
        ENNReal.ofReal ((k : ℝ) ^ (ε * (1 - α))) := by
      rw [Nat.cast_one, mul_one, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hk_pos]
    rw [hk_eq, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hadj_le : ∀ {x y : KaryTreeVertex k}, (karyTree k).Adj x y →
      (w y : ℝ) ^ (1 / q) ≤ K * (w x : ℝ) ^ (1 / p) := by
    intro x y hxy
    have hy_sph : y ∈ karySphere k x 1 := by
      rw [mem_karySphere_iff]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hxy
    have htest := hW 1 (Nat.le_refl 1) {x} {y}
    have hL : ∑' a : ({x} : Set (KaryTreeVertex k)), weightedMeasure k w ({y} ∩ karySphere k a 1) =
        (w y : ℝ≥0∞) := by
      have : Unique ({x} : Set (KaryTreeVertex k)) := Set.uniqueSingleton x
      rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      have hdef : (default : ({x} : Set (KaryTreeVertex k))).1 = x :=
        Set.mem_singleton_iff.mp (default : ({x} : Set (KaryTreeVertex k))).2
      have hinter : ({y} : Set (KaryTreeVertex k)) ∩ karySphere k x 1 = {y} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hy_sph)
      rw [hdef, hinter, weightedMeasure_singleton]
    rw [hL, weightedMeasure_singleton, weightedMeasure_singleton] at htest
    have htestK : (w y : ℝ≥0∞) ≤
        ENNReal.ofReal K * (w x : ℝ≥0∞) ^ (1 / p) * (w y : ℝ≥0∞) ^ (1 - 1 / q) :=
      htest.trans (by gcongr)
    by_cases hy0 : w y = 0
    · simp only [hy0, NNReal.coe_zero]
      rw [Real.zero_rpow (one_div_pos.mpr hq_pos).ne']
      exact mul_nonneg hK_pos.le (Real.rpow_nonneg (w x).coe_nonneg _)
    · have hy_enn_pos : (w y : ℝ≥0∞) ≠ 0 := by simp [hy0]
      have hy_enn_top : (w y : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have hy_eq : (w y : ℝ≥0∞) =
          (w y : ℝ≥0∞) ^ (1 / q) * (w y : ℝ≥0∞) ^ (1 - 1 / q) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) h1q_nn,
          add_sub_cancel, ENNReal.rpow_one]
      have hyq_ne0 : (w y : ℝ≥0∞) ^ (1 - 1 / q) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hy_enn_pos) hy_enn_top).ne'
      have hyq_netop : (w y : ℝ≥0∞) ^ (1 - 1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg h1q_nn hy_enn_top
      conv_lhs at htestK => rw [hy_eq]
      rw [ENNReal.mul_le_mul_iff_left hyq_ne0 hyq_netop] at htestK
      have hreal : ENNReal.ofReal ((w y : ℝ) ^ (1 / q)) ≤
          ENNReal.ofReal (K * (w x : ℝ) ^ (1 / p)) := by
        have hx_nn : (0 : ℝ) ≤ w x := (w x).coe_nonneg
        have hL' : (w y : ℝ≥0∞) ^ (1 / q) = ENNReal.ofReal ((w y : ℝ) ^ (1 / q)) := by
          rw [← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg (w y).coe_nonneg (by positivity)]
        have hR' : ENNReal.ofReal K * (w x : ℝ≥0∞) ^ (1 / p) =
            ENNReal.ofReal (K * (w x : ℝ) ^ (1 / p)) := by
          rw [ENNReal.ofReal_mul hK_pos.le, ← ENNReal.ofReal_coe_nnreal (p := w x),
            ENNReal.ofReal_rpow_of_nonneg hx_nn (by positivity)]
        rwa [← hL', ← hR']
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hreal
  have hpos_all : ∀ z : KaryTreeVertex k, w z ≠ 0 := by
    have hwalk : ∀ {a b : KaryTreeVertex k}, (karyTree k).Walk a b → w a ≠ 0 → w b ≠ 0 := by
      intro a b path
      induction path with
      | nil => exact id
      | @cons u v dst huv _ ih =>
        intro hu_ne0
        have hv_ne0 : w v ≠ 0 := by
          intro hv0
          have hle := hadj_le huv.symm
          rw [hv0, NNReal.coe_zero, Real.zero_rpow (one_div_pos.mpr hp_pos).ne', mul_zero] at hle
          have hu_pos : 0 < (w u : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hu_ne0
          have : (0 : ℝ) < (w u : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hu_pos _
          linarith
        exact ih hv_ne0
    intro z
    obtain ⟨path⟩ := (SimpleGraph.isTree_homogeneousTree k).connected z₀ z
    exact hwalk path hz₀
  have hstep : ∀ x : KaryTreeVertex k,
      (w x : ℝ) ^ (1 / q) ≤ K ^ (1 + q / p) * (w x : ℝ) ^ (q / p ^ 2) := by
    intro x
    rcases exists_adj_of_ne_root hk x with ⟨y, hxy⟩
    have h1 : (w x : ℝ) ^ (1 / q) ≤ K * (w y : ℝ) ^ (1 / p) := hadj_le hxy.symm
    have h2 : (w y : ℝ) ^ (1 / q) ≤ K * (w x : ℝ) ^ (1 / p) := hadj_le hxy
    have hwy_nn : (0 : ℝ) ≤ w y := (w y).coe_nonneg
    have hwx_nn : (0 : ℝ) ≤ w x := (w x).coe_nonneg
    have h2' : (w y : ℝ) ^ (1 / p) ≤ (K * (w x : ℝ) ^ (1 / p)) ^ (q / p) := by
      have hq_p_nn : 0 ≤ q / p := by positivity
      calc (w y : ℝ) ^ (1 / p)
          = ((w y : ℝ) ^ (1 / q)) ^ (q / p) := by
            rw [← Real.rpow_mul hwy_nn]
            congr 1
            field_simp [hp_pos.ne', hq_pos.ne']
        _ ≤ (K * (w x : ℝ) ^ (1 / p)) ^ (q / p) :=
            Real.rpow_le_rpow (by positivity) h2 hq_p_nn
    have hpow_split : (K * (w x : ℝ) ^ (1 / p)) ^ (q / p) =
        K ^ (q / p) * (w x : ℝ) ^ (q / p ^ 2) := by
      rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hwx_nn _), ← Real.rpow_mul hwx_nn]
      congr 2
      ring
    calc (w x : ℝ) ^ (1 / q)
        ≤ K * (w y : ℝ) ^ (1 / p) := h1
      _ ≤ K * (K ^ (q / p) * (w x : ℝ) ^ (q / p ^ 2)) := by
          gcongr
          simpa only [hpow_split] using h2'
      _ = K ^ (1 + q / p) * (w x : ℝ) ^ (q / p ^ 2) := by
          rw [Real.rpow_add hK_pos, Real.rpow_one, mul_assoc]
  have hexp_pos : 0 < q / p ^ 2 - 1 / q := by
    have h1 : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp_pos hpq
    have h2 : 1 / p < q / p ^ 2 := by
      rw [div_lt_div_iff₀ hp_pos (sq_pos_of_pos hp_pos)]
      nlinarith
    linarith
  have hc0_pos : 0 < K ^ (-(1 + q / p) / (q / p ^ 2 - 1 / q)) :=
    Real.rpow_pos_of_pos hK_pos _
  set c0 : ℝ := K ^ (-(1 + q / p) / (q / p ^ 2 - 1 / q))
  have hc0_le : ∀ x : KaryTreeVertex k, c0 ≤ (w x : ℝ) := by
    intro x
    have hwx_pos : (0 : ℝ) < w x := by exact_mod_cast pos_iff_ne_zero.mpr (hpos_all x)
    have hst := hstep x
    have hst1 : K ^ (-(1 + q / p)) ≤ (w x : ℝ) ^ (q / p ^ 2 - 1 / q) := by
      have hKp : 0 < K ^ (1 + q / p) := Real.rpow_pos_of_pos hK_pos _
      have hwxq : 0 < (w x : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hwx_pos _
      have hdiv : (K ^ (1 + q / p))⁻¹ ≤ (w x : ℝ) ^ (q / p ^ 2) / (w x : ℝ) ^ (1 / q) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hKp hwxq, one_mul]
        exact hst.trans_eq (mul_comm _ _)
      rw [Real.rpow_neg hK_pos.le, Real.rpow_sub hwx_pos]
      exact hdiv
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg hK_pos.le _) hst1 (inv_nonneg.mpr hexp_pos.le)
    rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hwx_pos.le, mul_inv_cancel₀ hexp_pos.ne',
      Real.rpow_one] at hpow
    rwa [← div_eq_mul_inv] at hpow
  have hcoeff_pos : 0 < c0 ^ (1 / q - 1 / p) := Real.rpow_pos_of_pos hc0_pos _
  refine ⟨c0 ^ (1 / q - 1 / p), hcoeff_pos, fun E F ↦ ?_⟩
  have hsum_eq : ∑' x : E, weightedMeasure k w (F ∩ karySphere k x 0) =
      weightedMeasure k w (E ∩ F) := by
    have hterm : ∀ x : E, weightedMeasure k w (F ∩ karySphere k x 0) =
        E.indicator (fun z ↦ if z ∈ F then (w z : ℝ≥0∞) else 0) x := by
      intro x
      rw [karySphere_zero]
      by_cases hxF : (x : KaryTreeVertex k) ∈ F
      · have hinter : F ∩ {(x : KaryTreeVertex k)} = {x.1} :=
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxF)
        rw [hinter, weightedMeasure_singleton]
        simp [hxF]
      · have hinter : F ∩ {(x : KaryTreeVertex k)} = ∅ := Set.inter_singleton_eq_empty.mpr hxF
        simp [hinter, hxF]
    calc ∑' x : E, weightedMeasure k w (F ∩ karySphere k x 0)
        = ∑' x : E, E.indicator (fun z ↦ if z ∈ F then (w z : ℝ≥0∞) else 0) x := by
          refine tsum_congr fun x ↦ ?_
          rw [hterm x]
      _ = ∑' x : KaryTreeVertex k,
            E.indicator (fun z ↦ if z ∈ F then (w z : ℝ≥0∞) else 0) x := by
          rw [← tsum_subtype E (fun z ↦ if z ∈ F then (w z : ℝ≥0∞) else 0)]
          refine tsum_congr fun x ↦ ?_
          simp [x.2]
      _ = ∑' x : KaryTreeVertex k, (E ∩ F).indicator (fun z ↦ (w z : ℝ≥0∞)) x := by
          refine tsum_congr fun z ↦ ?_
          by_cases hzE : z ∈ E <;> by_cases hzF : z ∈ F <;> simp [Set.indicator, hzE, hzF]
      _ = weightedMeasure k w (E ∩ F) := (weightedMeasure_eq_tsum_indicator w (E ∩ F)).symm
  rw [hsum_eq]
  rcases eq_or_ne (weightedMeasure k w (E ∩ F)) 0 with h0 | hne0
  · simp [h0]
  have hne : (E ∩ F).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hne0
  by_cases htop : weightedMeasure k w (E ∩ F) = ⊤
  · have hE_top : weightedMeasure k w E = ⊤ :=
      top_le_iff.mp (htop ▸ measure_mono Set.inter_subset_left)
    have hF_top : weightedMeasure k w F = ⊤ :=
      top_le_iff.mp (htop ▸ measure_mono Set.inter_subset_right)
    have hc_ne0 : ENNReal.ofReal (c0 ^ (1 / q - 1 / p)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hcoeff_pos).ne'
    have hp_top : weightedMeasure k w E ^ (1 / p) = ⊤ := by
      rw [hE_top, ENNReal.top_rpow_of_pos (by positivity)]
    have h1q_top : weightedMeasure k w F ^ (1 - 1 / q) = ⊤ := by
      rw [hF_top, ENNReal.top_rpow_of_pos (sub_pos.mpr ((div_lt_one hq_pos).mpr hq1))]
    rw [htop, hp_top, h1q_top, ENNReal.mul_top hc_ne0, ENNReal.top_mul ENNReal.top_ne_zero]
  · have hc0_le_EF : ENNReal.ofReal c0 ≤ weightedMeasure k w (E ∩ F) := by
      rcases hne with ⟨z, hz⟩
      have hsz : weightedMeasure k w {z} ≤ weightedMeasure k w (E ∩ F) :=
        measure_mono (Set.singleton_subset_iff.mpr hz)
      rw [weightedMeasure_singleton] at hsz
      exact (ENNReal.ofReal_le_ofReal (hc0_le z)).trans (by simpa using hsz)
    have hc0_pow : (weightedMeasure k w (E ∩ F)) ^ (1 / q - 1 / p) ≤
        ENNReal.ofReal (c0 ^ (1 / q - 1 / p)) := by
      have hexp_neg : 1 / q - 1 / p < 0 := by
        have h1 : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp_pos hpq
        linarith
      have hle_real : ((weightedMeasure k w (E ∩ F)).toReal) ^ (1 / q - 1 / p) ≤
          c0 ^ (1 / q - 1 / p) :=
        Real.rpow_le_rpow_of_nonpos hc0_pos
          ((ENNReal.ofReal_le_iff_le_toReal htop).mp hc0_le_EF) hexp_neg.le
      calc (weightedMeasure k w (E ∩ F)) ^ (1 / q - 1 / p)
          = ENNReal.ofReal ((weightedMeasure k w (E ∩ F)).toReal ^ (1 / q - 1 / p)) := by
            rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hne0 htop),
              ENNReal.ofReal_toReal htop]
        _ ≤ ENNReal.ofReal (c0 ^ (1 / q - 1 / p)) := ENNReal.ofReal_le_ofReal hle_real
    have h1q_le_EF : weightedMeasure k w (E ∩ F) ^ (1 - 1 / q) ≤
        weightedMeasure k w F ^ (1 - 1 / q) :=
      ENNReal.rpow_le_rpow (measure_mono Set.inter_subset_right) h1q_nn
    have h1p_le_EF : weightedMeasure k w (E ∩ F) ^ (1 / p) ≤ weightedMeasure k w E ^ (1 / p) :=
      ENNReal.rpow_le_rpow (measure_mono Set.inter_subset_left) (by positivity)
    have hexp_sum : (1 / q - 1 / p) + (1 / p) + (1 - 1 / q) = 1 := by ring
    have hdecomp : weightedMeasure k w (E ∩ F) =
        weightedMeasure k w (E ∩ F) ^ (1 / q - 1 / p) *
          weightedMeasure k w (E ∩ F) ^ (1 / p) *
          weightedMeasure k w (E ∩ F) ^ (1 - 1 / q) := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hne0 htop, ← ENNReal.rpow_add _ _ hne0 htop,
        ← add_assoc, hexp_sum, ENNReal.rpow_one]
    calc weightedMeasure k w (E ∩ F)
        = weightedMeasure k w (E ∩ F) ^ (1 / q - 1 / p) *
            weightedMeasure k w (E ∩ F) ^ (1 / p) *
            weightedMeasure k w (E ∩ F) ^ (1 - 1 / q) := hdecomp
      _ ≤ ENNReal.ofReal (c0 ^ (1 / q - 1 / p)) *
            weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / q) := by
          gcongr

theorem inTwoWeightClass_self_of_inWeightClass {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 1 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hα1 : α ≤ 1) {w : KaryTreeVertex k → ℝ≥0}
    (hw_ne : ∃ z₀ : KaryTreeVertex k, w z₀ ≠ 0) (hw : InWeightClass k p q ε α w) :
    InTwoWeightClass k p q ε α w w := by
  rcases hw with ⟨hε0, hε1, C, hC, hW⟩
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · refine ⟨hε0, hε1, max C 1, by positivity, fun r E F ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [Nat.cast_zero, mul_zero, zero_mul, ENNReal.rpow_zero]
      exact twoWeight_zero_self_of_eq hp (le_max_right C 1) w E F
    · refine (hW r hr E F).trans ?_
      gcongr
      exact le_max_left C 1
  · rcases twoWeight_zero_self_of_lt hk hp hpq_lt hα1 hw_ne ⟨hε0, hε1, C, hC, hW⟩ with
      ⟨C', hC', h0⟩
    refine ⟨hε0, hε1, max C C', by positivity, fun r E F ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [Nat.cast_zero, mul_zero, zero_mul, ENNReal.rpow_zero, mul_one]
      refine (h0 E F).trans ?_
      gcongr
      exact le_max_right C C'
    · refine (hW r hr E F).trans ?_
      gcongr
      exact le_max_left C C'

/-! ### 2. Distribution Estimate for $A_{r,\alpha}$ (`main-lemma`, Lemma 2.1) -/

private lemma geom_tail_threshold_sum {N : ℕ} {β c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) {a : ℕ → ℝ} (hsum : c ≤ ∑ n ∈ Finset.range (N + 1), a n) :
    ∃ n ∈ Finset.range (N + 1),
      c * (((2 : ℝ) ^ β - 1) / 2) * ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β ≤ a n := by
  by_contra hnone
  push Not at hnone
  have hpow_ge : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ0
  have h2β_pos : (0 : ℝ) < (2 : ℝ) ^ β - 1 := sub_pos.mpr hpow_ge
  have h2β_lt : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : ∑ n ∈ Finset.range (N + 1), ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β ≤
      2 / ((2 : ℝ) ^ β - 1) := by
    have hterm : ∀ n ∈ Finset.range (N + 1),
        ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β = ((2 : ℝ) ^ (-β)) ^ (N - n) := by
      intro n hn
      have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast (2 : ℝ) N,
        ← Real.rpow_sub (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-β)), ← Real.rpow_mul (by norm_num),
        Nat.cast_sub hn_le]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm]
    have hrev : ∑ n ∈ Finset.range (N + 1), ((2 : ℝ) ^ (-β)) ^ (N - n) =
        ∑ t ∈ Finset.range (N + 1), ((2 : ℝ) ^ (-β)) ^ t := by
      refine Finset.sum_bij (fun n _ ↦ N - n) (fun n hn ↦ ?_) (fun a ha b hb h ↦ ?_)
        (fun t ht ↦ ⟨N - t, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_range] at hn ⊢; omega
      · simp only [Finset.mem_range] at ha hb; omega
      · simp only [Finset.mem_range] at ht ⊢; omega
      · simp only [Finset.mem_range] at ht; omega
    rw [hrev, geom_sum_eq h2β_lt.ne]
    have hneg_div : (((2 : ℝ) ^ (-β)) ^ (N + 1) - 1) / ((2 : ℝ) ^ (-β) - 1) =
        (1 - ((2 : ℝ) ^ (-β)) ^ (N + 1)) / (1 - (2 : ℝ) ^ (-β)) := by
      have hne1 : (2 : ℝ) ^ (-β) - 1 ≠ 0 := sub_ne_zero.mpr h2β_lt.ne
      have hne2 : 1 - (2 : ℝ) ^ (-β) ≠ 0 := sub_ne_zero.mpr h2β_lt.ne'
      field_simp [hne1, hne2]
      ring
    rw [hneg_div]
    have hpow_nn : 0 ≤ ((2 : ℝ) ^ (-β)) ^ (N + 1) := by positivity
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (-β) := sub_pos.mpr h2β_lt
    have hnum_le : (1 - ((2 : ℝ) ^ (-β)) ^ (N + 1)) / (1 - (2 : ℝ) ^ (-β)) ≤
        1 / (1 - (2 : ℝ) ^ (-β)) := by
      gcongr; linarith
    have hratio_le : 1 / (1 - (2 : ℝ) ^ (-β)) ≤ 2 / ((2 : ℝ) ^ β - 1) := by
      have h2β_neg : (2 : ℝ) ^ (-β) = ((2 : ℝ) ^ β)⁻¹ := Real.rpow_neg (by norm_num) β
      have h2β_le2 : (2 : ℝ) ^ β ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1.le
        simpa using h
      have h2β_pos' : 0 < (2 : ℝ) ^ β := by positivity
      rw [div_le_div_iff₀ hden_pos h2β_pos]
      have hmul : (1 - (2 : ℝ) ^ (-β)) * (2 : ℝ) ^ β = (2 : ℝ) ^ β - 1 := by
        rw [h2β_neg]
        field_simp [h2β_pos'.ne']
      nlinarith [mul_comm (1 - (2 : ℝ) ^ (-β)) 2]
    exact hnum_le.trans hratio_le
  have hstrict : ∑ n ∈ Finset.range (N + 1), a n <
      ∑ n ∈ Finset.range (N + 1),
        (c * (((2 : ℝ) ^ β - 1) / 2) * ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β) :=
    Finset.sum_lt_sum (fun n hn ↦ (hnone n hn).le)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), hnone 0 (Finset.mem_range.mpr (Nat.succ_pos N))⟩
  rw [← Finset.mul_sum] at hstrict
  have hrhs : c * (((2 : ℝ) ^ β - 1) / 2) *
        ∑ n ∈ Finset.range (N + 1), ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β ≤
      c * (((2 : ℝ) ^ β - 1) / 2) * (2 / ((2 : ℝ) ^ β - 1)) :=
    mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hsimp : c * (((2 : ℝ) ^ β - 1) / 2) * (2 / ((2 : ℝ) ^ β - 1)) = c := by
    field_simp [h2β_pos.ne']
  linarith

private lemma tsum_rpow_le_rpow_tsum {α : Type*} {r : ℝ} (hr : 1 ≤ r) (f : α → ℝ≥0∞) :
    ∑' x : α, (f x) ^ r ≤ (∑' x : α, f x) ^ r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hfin : ∀ s : Finset α, ∑ x ∈ s, (f x) ^ r ≤ (∑ x ∈ s, f x) ^ r := by
    intro s
    by_cases hsum0 : ∑ x ∈ s, f x = 0
    · have hf0 : ∀ x ∈ s, f x = 0 := by
        intro x hx
        have hle : f x ≤ ∑ y ∈ s, f y := Finset.single_le_sum (fun _ _ ↦ _root_.zero_le) hx
        rw [hsum0] at hle
        exact le_antisymm hle _root_.zero_le
      rw [hsum0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
      exact le_of_eq (Finset.sum_eq_zero fun x hx ↦ by
        rw [hf0 x hx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)])
    by_cases hsum_top : ∑ x ∈ s, f x = ⊤
    · rw [hsum_top, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hr)]
      exact le_top
    have hsum_pos : 0 < ∑ x ∈ s, f x := pos_iff_ne_zero.mpr hsum0
    have hle1 : ∀ x ∈ s, f x / (∑ y ∈ s, f y) ≤ 1 := fun x hx ↦
      ENNReal.div_le_of_le_mul (by
        rw [one_mul]
        exact Finset.single_le_sum (fun _ _ ↦ _root_.zero_le) hx)
    have hpow_le : ∀ x ∈ s, (f x / (∑ y ∈ s, f y)) ^ r ≤ f x / (∑ y ∈ s, f y) := fun x hx ↦
      ENNReal.rpow_le_self_of_le_one (hle1 x hx) hr
    have hsum_div : ∑ x ∈ s, (f x / (∑ y ∈ s, f y)) ^ r ≤
        ∑ x ∈ s, f x / (∑ y ∈ s, f y) := Finset.sum_le_sum hpow_le
    have hsum_eq_one : ∑ x ∈ s, f x / (∑ y ∈ s, f y) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ENNReal.mul_inv_cancel hsum0 hsum_top]
    rw [hsum_eq_one] at hsum_div
    have hpow_eq : ∑ x ∈ s, (f x / (∑ y ∈ s, f y)) ^ r =
        (∑ x ∈ s, (f x) ^ r) / (∑ y ∈ s, f y) ^ r := by
      simp_rw [ENNReal.div_rpow_of_nonneg _ _ hr0, div_eq_mul_inv, Finset.sum_mul]
    rw [hpow_eq, ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.rpow_pos hsum_pos hsum_top).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hr0 hsum_top)), one_mul] at hsum_div
    exact hsum_div
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (hfin s).trans (ENNReal.rpow_le_rpow (sum_le_tsum s) hr0)

private lemma twoWeight_sphericalFracAvg_distribution_unit {k : ℕ}
    [MeasurableSpace (KaryTreeVertex k)] [DiscreteMeasurableSpace (KaryTreeVertex k)]
    (hk : 2 ≤ k) {p q ε α β C_w : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC_w : 0 < C_w)
    {u v : KaryTreeVertex k → ℝ≥0}
    (huv : ∀ (r : ℕ) (E F : Set (KaryTreeVertex k)),
      ∑' x : E, weightedMeasure k u (F ∩ karySphere k x r) ≤
        ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
          weightedMeasure k v E ^ (1 / p) * weightedMeasure k u F ^ (1 - 1 / q))
    (f : KaryTreeVertex k → ℝ) (r : ℕ) :
    weightedMeasure k u {x : KaryTreeVertex k | (k : ℝ) ^ ((r : ℝ) * α) <
        sphericalFracAvg k α f x r} ≤
      ENNReal.ofReal (2 * ((8 * C_w / ((1 - (2 : ℝ) ^ (α - 1)) * ((2 : ℝ) ^ β - 1))) ^ q *
          2 ^ (q * (1 - α)))) *
        ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
            ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
            weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq1 : 1 < q := hp.trans_le hpq
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have h1q_nn : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq_pos).mpr hq1.le)
  have hqp : 1 ≤ q / p := (one_le_div hp_pos).mpr hpq
  have hkr_pos_nat : 0 < k ^ r := Nat.pow_pos hk1
  have hkr_pos : (0 : ℝ) < (k : ℝ) ^ r := pow_pos hk_pos r
  have hkrα_pos : 0 < (k : ℝ) ^ ((r : ℝ) * α) := Real.rpow_pos_of_pos hk_pos _
  let N : ℕ := Nat.log 2 (k ^ r)
  have h2N_le : (2 : ℕ) ^ N ≤ k ^ r := Nat.pow_log_le_self 2 hkr_pos_nat.ne'
  have hkr_lt_2N1 : k ^ r < (2 : ℕ) ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k ^ r)
  have h2N_le_real : (2 : ℝ) ^ N ≤ (k : ℝ) ^ r := by exact_mod_cast h2N_le
  have hkr_lt_2N1_real : (k : ℝ) ^ r < (2 : ℝ) ^ (N + 1) := by exact_mod_cast hkr_lt_2N1
  have hhalf_kr_lt_2N : (1 / 2 : ℝ) * (k : ℝ) ^ r < (2 : ℝ) ^ N := by
    rw [pow_succ] at hkr_lt_2N1_real
    linarith
  let E_n : ℕ → Set (KaryTreeVertex k) := fun n ↦
    {y | (2 : ℝ) ^ n / 2 ≤ |f y| ∧ |f y| < (2 : ℝ) ^ n}
  let E_hi : Set (KaryTreeVertex k) := {y | (1 / 2 : ℝ) * (k : ℝ) ^ r ≤ |f y|}
  have hf_decomp : ∀ y : KaryTreeVertex k,
      |f y| ≤ 1 / 2 + (∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n * (E_n n).indicator 1 y) +
        E_hi.indicator (fun z ↦ |f z|) y := by
    intro y
    by_cases hlow : |f y| < 1 / 2
    · have h0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n * (E_n n).indicator 1 y :=
        Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity)
          (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)
      have h1 : 0 ≤ E_hi.indicator (fun z ↦ |f z|) y :=
        Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
      linarith
    · push Not at hlow
      by_cases hhi : (1 / 2 : ℝ) * (k : ℝ) ^ r ≤ |f y|
      · have hEhi : E_hi.indicator (fun z ↦ |f z|) y = |f y| := Set.indicator_of_mem hhi _
        have h0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n * (E_n n).indicator 1 y :=
          Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)
        linarith
      · push Not at hhi
        have hlt2N : |f y| < (2 : ℝ) ^ N := hhi.trans hhalf_kr_lt_2N
        have hexists : ∃ n ∈ Finset.range (N + 1),
            (2 : ℝ) ^ n / 2 ≤ |f y| ∧ |f y| < (2 : ℝ) ^ n := by
          have hset : ((Finset.range (N + 1)).filter (fun n ↦ |f y| < (2 : ℝ) ^ n)).Nonempty :=
            ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), hlt2N⟩⟩
          let m := ((Finset.range (N + 1)).filter (fun n ↦ |f y| < (2 : ℝ) ^ n)).min' hset
          have hm_mem := Finset.min'_mem _ hset
          rw [Finset.mem_filter] at hm_mem
          refine ⟨m, hm_mem.1, ?_, hm_mem.2⟩
          rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
          · simpa [hm0] using hlow
          · have hm1_mem : m - 1 ∈ Finset.range (N + 1) := by
              rw [Finset.mem_range] at hm_mem ⊢; omega
            by_contra hlt_m1
            push Not at hlt_m1
            have hpow_half : (2 : ℝ) ^ m / 2 = (2 : ℝ) ^ (m - 1) := by
              have h1 : m = (m - 1) + 1 := by omega
              conv_lhs => rw [h1, pow_succ]
              ring
            rw [hpow_half] at hlt_m1
            have hm1_filt : m - 1 ∈
                (Finset.range (N + 1)).filter (fun n ↦ |f y| < (2 : ℝ) ^ n) :=
              Finset.mem_filter.mpr ⟨hm1_mem, hlt_m1⟩
            have := Finset.min'_le _ _ hm1_filt
            omega
        rcases hexists with ⟨n, hn, hyn⟩
        have hmem_n : (2 : ℝ) ^ n * (E_n n).indicator 1 y = (2 : ℝ) ^ n := by
          simp [E_n, hyn]
        have hle_sum : (2 : ℝ) ^ n ≤
            ∑ m ∈ Finset.range (N + 1), (2 : ℝ) ^ m * (E_n m).indicator 1 y := by
          rw [← hmem_n]
          refine Finset.single_le_sum (f := fun m ↦ (2 : ℝ) ^ m * (E_n m).indicator 1 y)
            (fun m _ ↦ mul_nonneg (by positivity)
              (Set.indicator_nonneg (fun _ _ ↦ by norm_num) y)) hn
        have h0 : 0 ≤ E_hi.indicator (fun z ↦ |f z|) y :=
          Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
        linarith
  have hA_one : ∀ x : KaryTreeVertex k,
      sphericalFracAvg k α (fun _ ↦ (1 / 2 : ℝ)) x r ≤
        (2 : ℝ) ^ (α - 1) * (k : ℝ) ^ ((r : ℝ) * α) := by
    intro x
    rw [sphericalFracAvg_def]
    simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Finset.sum_const, nsmul_eq_mul]
    set c : ℝ := (((finite_karySphere k x r).toFinset).card : ℝ)
    have hc_eq : c = ((karySphere k x r).ncard : ℝ) := by
      dsimp [c]
      rw [Set.ncard_eq_toFinset_card _ (finite_karySphere k x r)]
    have hc_pos : 0 < c := by
      have : 0 < (karySphere k x r).ncard :=
        lt_of_lt_of_le (Nat.pow_pos hk1) (pow_le_ncard_karySphere hk1 x r)
      rw [hc_eq]
      exact_mod_cast this
    have hc_le : c ≤ 2 * (k : ℝ) ^ r := by
      rw [hc_eq]
      exact_mod_cast ncard_karySphere_le hk1 x r
    rw [← hc_eq]
    have hdiv_rpow : (c * (1 / 2 : ℝ)) / c ^ (1 - α) = (1 / 2 : ℝ) * c ^ α := by
      have hsub : c / c ^ (1 - α) = c ^ α := by
        calc c / c ^ (1 - α) = c ^ (1 : ℝ) / c ^ (1 - α) := by rw [Real.rpow_one]
          _ = c ^ (1 - (1 - α)) := (Real.rpow_sub hc_pos 1 (1 - α)).symm
          _ = c ^ α := by congr 1; ring
      rw [mul_comm c (1 / 2 : ℝ), mul_div_assoc, hsub]
    rw [hdiv_rpow]
    calc (1 / 2 : ℝ) * c ^ α
        ≤ (1 / 2 : ℝ) * (2 * (k : ℝ) ^ r) ^ α := by
          gcongr
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ α * ((k : ℝ) ^ r) ^ α) := by
          rw [Real.mul_rpow (by norm_num) hkr_pos.le]
      _ = (2 : ℝ) ^ (α - 1) * (k : ℝ) ^ ((r : ℝ) * α) := by
          have h2eq : (1 / 2 : ℝ) * (2 : ℝ) ^ α = (2 : ℝ) ^ (α - 1) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_one]
            ring
          have hkeq : ((k : ℝ) ^ r) ^ α = (k : ℝ) ^ ((r : ℝ) * α) := by
            rw [← Real.rpow_natCast (k : ℝ) r, ← Real.rpow_mul hk_pos.le]
          rw [← mul_assoc, h2eq, hkeq]
  let c_α : ℝ := 1 - (2 : ℝ) ^ (α - 1)
  have hcα_pos : 0 < c_α := by
    have hlt : (2 : ℝ) ^ (α - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith [c_α]
  have hsum_avg : ∀ x : KaryTreeVertex k,
      sphericalFracAvg k α f x r ≤
        (2 : ℝ) ^ (α - 1) * (k : ℝ) ^ ((r : ℝ) * α) +
          (∑ n ∈ Finset.range (N + 1),
            (2 : ℝ) ^ n * sphericalFracAvg k α ((E_n n).indicator 1) x r) +
          sphericalFracAvg k α (E_hi.indicator (fun z ↦ |f z|)) x r := by
    intro x
    have hm := sphericalFracAvg_mono k α (f := f) (g := fun y ↦
      1 / 2 + (∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n * (E_n n).indicator 1 y) +
        E_hi.indicator (fun z ↦ |f z|) y) (fun y ↦ by
      have hpos_r : 0 ≤ 1 / 2 +
          (∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n * (E_n n).indicator 1 y) +
          E_hi.indicator (fun z ↦ |f z|) y := by
        have h1 : 0 ≤ ∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n * (E_n n).indicator 1 y :=
          Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)
        have h2 : 0 ≤ E_hi.indicator (fun z ↦ |f z|) y :=
          Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
        linarith
      rw [abs_of_nonneg hpos_r]
      exact hf_decomp y) x r
    have hadd1 := sphericalFracAvg_add_le k α
      (fun y ↦ 1 / 2 + ∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n * (E_n n).indicator 1 y)
      (fun y ↦ E_hi.indicator (fun z ↦ |f z|) y) x r
    have hadd2 := sphericalFracAvg_add_le k α (fun _ ↦ (1 / 2 : ℝ))
      (fun y ↦ ∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n * (E_n n).indicator 1 y) x r
    have hsum_terms := sphericalFracAvg_sum_le (Finset.range (N + 1)) k α
      (fun n y ↦ (2 : ℝ) ^ n * (E_n n).indicator 1 y) x r
    have hsum_smul : ∑ n ∈ Finset.range (N + 1),
        sphericalFracAvg k α (fun y ↦ (2 : ℝ) ^ n * (E_n n).indicator 1 y) x r =
        ∑ n ∈ Finset.range (N + 1),
          (2 : ℝ) ^ n * sphericalFracAvg k α ((E_n n).indicator 1) x r := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact sphericalFracAvg_smul k α ((2 : ℝ) ^ n) (by positivity) _ x r
    linarith [hm, hadd1, hadd2, hsum_terms, hA_one x]
  let F_n : ℕ → Set (KaryTreeVertex k) := fun n ↦
    {x : KaryTreeVertex k |
      (c_α / 2) * (((2 : ℝ) ^ β - 1) / 2) * (k : ℝ) ^ ((r : ℝ) * α) *
          ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β ≤
        (2 : ℝ) ^ n * sphericalFracAvg k α ((E_n n).indicator 1) x r}
  let I : Set (KaryTreeVertex k) := ⋃ n ∈ Finset.range (N + 1), F_n n
  let II : Set (KaryTreeVertex k) :=
    {x : KaryTreeVertex k | 0 < sphericalFracAvg k α (E_hi.indicator (fun z ↦ |f z|)) x r}
  have hE_sub : {x : KaryTreeVertex k | (k : ℝ) ^ ((r : ℝ) * α) < sphericalFracAvg k α f x r} ⊆
      I ∪ II := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    have hcomb := hsum_avg x
    have hpos : c_α * (k : ℝ) ^ ((r : ℝ) * α) <
        (∑ n ∈ Finset.range (N + 1),
          (2 : ℝ) ^ n * sphericalFracAvg k α ((E_n n).indicator 1) x r) +
          sphericalFracAvg k α (E_hi.indicator (fun z ↦ |f z|)) x r := by
      have : c_α * (k : ℝ) ^ ((r : ℝ) * α) =
          (k : ℝ) ^ ((r : ℝ) * α) - (2 : ℝ) ^ (α - 1) * (k : ℝ) ^ ((r : ℝ) * α) := by
        dsimp [c_α]; ring
      linarith
    by_cases hII : x ∈ II
    · exact Or.inr hII
    · left
      have hII0 : sphericalFracAvg k α (E_hi.indicator (fun z ↦ |f z|)) x r = 0 := by
        have hle := not_lt.mp (by simpa [II] using hII)
        exact le_antisymm hle (sphericalFracAvg_nonneg k α _ x r)
      rw [hII0, add_zero] at hpos
      have hsum_half : (c_α / 2) * (k : ℝ) ^ ((r : ℝ) * α) ≤
          ∑ n ∈ Finset.range (N + 1),
            (2 : ℝ) ^ n * sphericalFracAvg k α ((E_n n).indicator 1) x r := by
        have hpos_prod : 0 < c_α * (k : ℝ) ^ ((r : ℝ) * α) := mul_pos hcα_pos hkrα_pos
        linarith
      have hnorm : c_α / 2 ≤ ∑ n ∈ Finset.range (N + 1),
          ((2 : ℝ) ^ n * sphericalFracAvg k α ((E_n n).indicator 1) x r) /
            (k : ℝ) ^ ((r : ℝ) * α) := by
        rw [← Finset.sum_div, le_div_iff₀ hkrα_pos]
        exact hsum_half
      obtain ⟨n, hn, hthresh⟩ :=
        geom_tail_threshold_sum hβ0 hβ1 (by positivity : 0 < c_α / 2) hnorm
      rw [le_div_iff₀ hkrα_pos] at hthresh
      refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, ?_⟩⟩
      change (c_α / 2) * (((2 : ℝ) ^ β - 1) / 2) * (k : ℝ) ^ ((r : ℝ) * α) *
          ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β ≤
        (2 : ℝ) ^ n * sphericalFracAvg k α ((E_n n).indicator 1) x r
      linarith
  have hFn_est : ∀ n ∈ Finset.range (N + 1),
      weightedMeasure k u (F_n n) ≤
        ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
          ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
            ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
            weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) := by
    intro n hn
    have hpow_ge : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ0
    have h2β_pos : (0 : ℝ) < (2 : ℝ) ^ β - 1 := sub_pos.mpr hpow_ge
    let thresh : ℝ := (c_α / 2) * (((2 : ℝ) ^ β - 1) / 2) * (k : ℝ) ^ ((r : ℝ) * α) *
        ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β / (2 : ℝ) ^ n
    have hthresh_pos : 0 < thresh := by
      dsimp [thresh]
      positivity
    have hfin_est : ∀ F₀ : Finset (KaryTreeVertex k), (F₀ : Set (KaryTreeVertex k)) ⊆ F_n n →
        weightedMeasure k u (F₀ : Set (KaryTreeVertex k)) ≤
          ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) := by
      intro F₀ hF₀
      let F₀S : Set (KaryTreeVertex k) := (F₀ : Set (KaryTreeVertex k))
      have hF₀_fin_meas : weightedMeasure k u F₀S ≠ ⊤ :=
        (weightedMeasure_finite_lt_top u F₀.finite_toSet).ne
      have hpair_lb : ENNReal.ofReal thresh * weightedMeasure k u F₀S ≤
          ∑' y : F₀S, ENNReal.ofReal (sphericalFracAvg k α ((E_n n).indicator 1) y r) *
            (u y : ℝ≥0∞) := by
        have hLHS : ENNReal.ofReal thresh * weightedMeasure k u F₀S =
            ∑' y : F₀S, ENNReal.ofReal thresh * (u y : ℝ≥0∞) := by
          rw [weightedMeasure_eq_tsum u F₀S, ENNReal.tsum_mul_left]
        rw [hLHS]
        refine tsum_le_tsum fun y ↦ ?_
        have hyF : y.1 ∈ F_n n := hF₀ y.2
        have havg : thresh ≤ sphericalFracAvg k α ((E_n n).indicator 1) y.1 r := by
          dsimp [thresh, F_n] at hyF ⊢
          rw [div_le_iff₀ (by positivity)]
          linarith
        gcongr
      have hE_n_ind_eq : ∀ x : KaryTreeVertex k,
          weightedMeasure k u (F₀S ∩ karySphere k x r) =
            ∑' y : F₀S, if y.1 ∈ karySphere k x r then (u y.1 : ℝ≥0∞) else 0 := by
        intro x
        rw [weightedMeasure_eq_tsum]
        let g : KaryTreeVertex k → ℝ≥0∞ := fun y ↦ (u y : ℝ≥0∞)
        calc ∑' z : ↑(F₀S ∩ karySphere k x r), g z
            = ∑' y : KaryTreeVertex k, (F₀S ∩ karySphere k x r).indicator g y := by
              rw [← tsum_subtype (F₀S ∩ karySphere k x r) g]
          _ = ∑' y : KaryTreeVertex k,
                F₀S.indicator (fun z ↦ if z ∈ karySphere k x r then g z else 0) y := by
              refine tsum_congr fun y ↦ ?_
              by_cases hyF : y ∈ F₀S <;> by_cases hyS : y ∈ karySphere k x r <;>
                simp [Set.indicator, hyF, hyS]
          _ = ∑' y : F₀S, if y.1 ∈ karySphere k x r then (u y.1 : ℝ≥0∞) else 0 :=
              (tsum_subtype F₀S _).symm
      have hS_y_eq : ∀ y : F₀S,
          ENNReal.ofReal (sphericalFracAvg k α ((E_n n).indicator 1) y.1 r) * (u y.1 : ℝ≥0∞) =
            ∑' x : E_n n,
              if y.1 ∈ karySphere k x.1 r then
                (u y.1 : ℝ≥0∞) / ((karySphere k y.1 r).ncard : ℝ≥0∞) ^ (1 - α)
              else 0 := by
        intro y
        rw [sphericalFracAvg_eq_lintegral_div hk1]
        have hint : ∫⁻ x in karySphere k y.1 r,
              ‖(E_n n).indicator (1 : KaryTreeVertex k → ℝ) x‖ₑ ∂Measure.count =
            ∑' x : E_n n, if y.1 ∈ karySphere k x.1 r then (1 : ℝ≥0∞) else 0 := by
          rw [lintegral_countable _ (karySphere k y.1 r).to_countable]
          simp only [Measure.count_singleton, mul_one]
          calc ∑' x : ↑(karySphere k y.1 r),
                ‖(E_n n).indicator (1 : KaryTreeVertex k → ℝ) x‖ₑ
              = ∑' x : KaryTreeVertex k,
                  (karySphere k y.1 r).indicator
                    (fun z ↦ ‖(E_n n).indicator (1 : KaryTreeVertex k → ℝ) z‖ₑ) x := by
                rw [← tsum_subtype (karySphere k y.1 r) _]
            _ = ∑' x : KaryTreeVertex k, (E_n n).indicator
                  (fun z ↦ if y.1 ∈ karySphere k z r then 1 else 0) x := by
                refine tsum_congr fun z ↦ ?_
                by_cases hzE : z ∈ E_n n <;> by_cases hzS : z ∈ karySphere k y.1 r
                · have hzS' : y.1 ∈ karySphere k z r := mem_karySphere_comm.mp hzS
                  simp [Set.indicator, hzE, hzS, hzS']
                · have hzS' : ¬(y.1 ∈ karySphere k z r) := fun h ↦ hzS (mem_karySphere_comm.mp h)
                  simp [Set.indicator, hzE, hzS, hzS']
                · simp [Set.indicator, hzE, hzS]
                · simp [Set.indicator, hzE, hzS]
            _ = ∑' x : E_n n, if y.1 ∈ karySphere k x.1 r then (1 : ℝ≥0∞) else 0 :=
                (tsum_subtype (E_n n) _).symm
        rw [hint, div_eq_mul_inv, mul_assoc, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun x ↦ ?_
        by_cases h : y.1 ∈ karySphere k x.1 r <;> simp [h, div_eq_mul_inv, mul_comm]
      have hcard_inv : ∀ y : KaryTreeVertex k,
          (((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹ ≤ ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) := by
        intro y
        have hk_ge : (k : ℝ≥0∞) ^ r ≤ ((karySphere k y r).ncard : ℝ≥0∞) := by
          exact_mod_cast pow_le_ncard_karySphere hk1 y r
        have hpow_ge' : ((k : ℝ≥0∞) ^ r) ^ (1 - α) ≤ ((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α) :=
          ENNReal.rpow_le_rpow hk_ge h1α
        have h1 : (((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹ ≤
            (((k : ℝ≥0∞) ^ r) ^ (1 - α))⁻¹ := ENNReal.inv_le_inv.mpr hpow_ge'
        have h2 : (((k : ℝ≥0∞) ^ r) ^ (1 - α))⁻¹ = ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) :=
          (ENNReal.inv_rpow _ _).symm
        rwa [h2] at h1
      have hRHS_ub : ∑' y : F₀S,
            ENNReal.ofReal (sphericalFracAvg k α ((E_n n).indicator 1) y.1 r) * (u y.1 : ℝ≥0∞) ≤
          ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) *
            ∑' x : E_n n, weightedMeasure k u (F₀S ∩ karySphere k x.1 r) := by
        simp_rw [hS_y_eq]
        rw [tsum_comm]
        simp_rw [hE_n_ind_eq]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun x ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun y ↦ ?_
        by_cases h : y.1 ∈ karySphere k x.1 r
        · simp only [h, ↓reduceIte, div_eq_mul_inv]
          rw [mul_comm (u y.1 : ℝ≥0∞)]
          exact mul_le_mul_left (hcard_inv y.1) _
        · simp [h]
      have hpair_chain := hpair_lb.trans hRHS_ub
      have huv_EF := huv r (E_n n) F₀S
      have hmain_ineq : ENNReal.ofReal thresh * weightedMeasure k u F₀S ≤
          ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) *
            (ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
              weightedMeasure k v (E_n n) ^ (1 / p) * weightedMeasure k u F₀S ^ (1 - 1 / q)) :=
        hpair_chain.trans (by gcongr)
      by_cases hF0 : weightedMeasure k u F₀S = 0
      · change weightedMeasure k u F₀S ≤ _
        rw [hF0]
        exact zero_le
      have hF0_pos : 0 < weightedMeasure k u F₀S := pos_iff_ne_zero.mpr hF0
      have hF0_eq : weightedMeasure k u F₀S =
          weightedMeasure k u F₀S ^ (1 / q) * weightedMeasure k u F₀S ^ (1 - 1 / q) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) h1q_nn,
          add_sub_cancel, ENNReal.rpow_one]
      have hF0_1q_ne0 : weightedMeasure k u F₀S ^ (1 - 1 / q) ≠ 0 :=
        (ENNReal.rpow_pos hF0_pos hF₀_fin_meas).ne'
      have hF0_1q_netop : weightedMeasure k u F₀S ^ (1 - 1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg h1q_nn hF₀_fin_meas
      have hmain_cancel : ENNReal.ofReal thresh * weightedMeasure k u F₀S ^ (1 / q) ≤
          ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) * ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
            weightedMeasure k v (E_n n) ^ (1 / p) := by
        have h1 : (ENNReal.ofReal thresh * weightedMeasure k u F₀S ^ (1 / q)) *
              weightedMeasure k u F₀S ^ (1 - 1 / q) ≤
            (((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) * ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
              weightedMeasure k v (E_n n) ^ (1 / p)) *
              weightedMeasure k u F₀S ^ (1 - 1 / q) := by
          calc (ENNReal.ofReal thresh * weightedMeasure k u F₀S ^ (1 / q)) *
                weightedMeasure k u F₀S ^ (1 - 1 / q)
              = ENNReal.ofReal thresh *
                  (weightedMeasure k u F₀S ^ (1 / q) *
                    weightedMeasure k u F₀S ^ (1 - 1 / q)) := by ring
            _ = ENNReal.ofReal thresh * weightedMeasure k u F₀S := by rw [← hF0_eq]
            _ ≤ ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) *
                  (ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
                    weightedMeasure k v (E_n n) ^ (1 / p) *
                    weightedMeasure k u F₀S ^ (1 - 1 / q)) := hmain_ineq
            _ = _ := by ring
        exact (ENNReal.mul_le_mul_iff_left hF0_1q_ne0 hF0_1q_netop).mp h1
      have hthresh_ne0 : ENNReal.ofReal thresh ≠ 0 := (ENNReal.ofReal_pos.mpr hthresh_pos).ne'
      have hthresh_netop : ENNReal.ofReal thresh ≠ ⊤ := ENNReal.ofReal_ne_top
      have h1q_solve : weightedMeasure k u F₀S ^ (1 / q) ≤
          ((ENNReal.ofReal thresh)⁻¹ * ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) *
            ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α))) *
            weightedMeasure k v (E_n n) ^ (1 / p) := by
        rw [← ENNReal.mul_le_mul_iff_right hthresh_ne0 hthresh_netop]
        calc ENNReal.ofReal thresh * weightedMeasure k u F₀S ^ (1 / q)
            ≤ ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) * ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
                weightedMeasure k v (E_n n) ^ (1 / p) := hmain_cancel
          _ = (ENNReal.ofReal thresh * (ENNReal.ofReal thresh)⁻¹) *
                (((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) * ENNReal.ofReal C_w *
                  (k : ℝ≥0∞) ^ (ε * r * (1 - α)) * weightedMeasure k v (E_n n) ^ (1 / p)) := by
              rw [ENNReal.mul_inv_cancel hthresh_ne0 hthresh_netop, one_mul]
          _ = ENNReal.ofReal thresh *
                (((ENNReal.ofReal thresh)⁻¹ * ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) *
                  ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α))) *
                  weightedMeasure k v (E_n n) ^ (1 / p)) := by ring
      have hrpow_q := ENNReal.rpow_le_rpow h1q_solve hq_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_eq_div] at hrpow_q
      have hcoeff_real :
          ((ENNReal.ofReal thresh)⁻¹ * ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) *
              ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α))) ^ q ≤
            ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
              ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) := by
        have hk_enn : (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
        have hkr_enn : ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) =
            ENNReal.ofReal (((k : ℝ) ^ r)⁻¹ ^ (1 - α)) := by
          rw [hk_enn, ← ENNReal.ofReal_pow hk_pos.le, ← ENNReal.ofReal_inv_of_pos hkr_pos,
            ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hkr_pos)]
        have hkeps_enn : (k : ℝ≥0∞) ^ (ε * r * (1 - α)) =
            ENNReal.ofReal ((k : ℝ) ^ (ε * r * (1 - α))) := by
          rw [hk_enn, ENNReal.ofReal_rpow_of_pos hk_pos]
        have hthresh_inv_enn : (ENNReal.ofReal thresh)⁻¹ = ENNReal.ofReal thresh⁻¹ :=
          (ENNReal.ofReal_inv_of_pos hthresh_pos).symm
        rw [hthresh_inv_enn, hkr_enn, hkeps_enn,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hkr_pow_N : (1 : ℝ) / (2 : ℝ) ^ N ≤ 2 / (k : ℝ) ^ r := by
          rw [div_le_div_iff₀ (by positivity) hkr_pos, one_mul]
          rw [pow_succ'] at hkr_lt_2N1_real
          linarith
        have h2N_rpow_le : ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β) ≤
            (2 : ℝ) ^ β * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β := by
          have hpos_div : 0 < (2 : ℝ) ^ n / (2 : ℝ) ^ N := by positivity
          have hinv_eq : ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β) =
              ((2 : ℝ) ^ N / (2 : ℝ) ^ n) ^ β := by
            rw [Real.rpow_neg hpos_div.le, ← Real.inv_rpow hpos_div.le, inv_div]
          have hnum_le : (2 : ℝ) ^ N / (2 : ℝ) ^ n ≤ 2 * ((k : ℝ) ^ r / (2 : ℝ) ^ n) := by
            rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            linarith [h2N_le_real, hkr_lt_2N1_real]
          calc ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β)
              = ((2 : ℝ) ^ N / (2 : ℝ) ^ n) ^ β := hinv_eq
            _ ≤ (2 * ((k : ℝ) ^ r / (2 : ℝ) ^ n)) ^ β :=
                Real.rpow_le_rpow (by positivity) hnum_le hβ0.le
            _ = (2 : ℝ) ^ β * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β :=
                Real.mul_rpow (by positivity) (by positivity)
        have h2β_lt2 : (2 : ℝ) ^ β ≤ 2 := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1.le
          simpa using h
        have hbase_le : thresh⁻¹ * ((k : ℝ) ^ r)⁻¹ ^ (1 - α) * C_w * (k : ℝ) ^ (ε * r * (1 - α)) ≤
            (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) *
              ((2 : ℝ) ^ n * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β *
                ((k : ℝ) ^ (r * ε * (1 - α)) / (k : ℝ) ^ r)) := by
          have hkrα_split : ((k : ℝ) ^ ((r : ℝ) * α))⁻¹ * ((k : ℝ) ^ r)⁻¹ ^ (1 - α) =
              ((k : ℝ) ^ r)⁻¹ := by
            rw [← Real.rpow_natCast (k : ℝ) r, ← Real.rpow_neg hk_pos.le,
              ← Real.rpow_neg hk_pos.le, ← Real.rpow_mul hk_pos.le,
              ← Real.rpow_add hk_pos]
            congr 1; ring
          have hthresh_inv_eq : thresh⁻¹ =
              (4 / (c_α * ((2 : ℝ) ^ β - 1))) * (2 : ℝ) ^ n *
                ((k : ℝ) ^ ((r : ℝ) * α))⁻¹ * ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β) := by
            dsimp [thresh]
            rw [Real.rpow_neg (by positivity)]
            have hne_c : c_α ≠ 0 := hcα_pos.ne'
            have hne_2b : (2 : ℝ) ^ β - 1 ≠ 0 := h2β_pos.ne'
            have hne_k : (k : ℝ) ^ ((r : ℝ) * α) ≠ 0 := hkrα_pos.ne'
            have hne_2n : (2 : ℝ) ^ n ≠ 0 := by positivity
            have hne_r : ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ β ≠ 0 := by positivity
            field_simp [hne_c, hne_2b, hne_k, hne_2n, hne_r]
            ring
          have hprod_le : thresh⁻¹ * ((k : ℝ) ^ r)⁻¹ ^ (1 - α) * C_w *
                (k : ℝ) ^ (ε * r * (1 - α)) =
              (4 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) *
                (((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β)) *
                ((2 : ℝ) ^ n * ((k : ℝ) ^ (ε * r * (1 - α)) / (k : ℝ) ^ r)) := by
            rw [hthresh_inv_eq]
            calc ((4 / (c_α * ((2 : ℝ) ^ β - 1))) * (2 : ℝ) ^ n *
                    ((k : ℝ) ^ ((r : ℝ) * α))⁻¹ * ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β)) *
                    ((k : ℝ) ^ r)⁻¹ ^ (1 - α) * C_w * (k : ℝ) ^ (ε * r * (1 - α))
                = (4 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) *
                    ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β) *
                    ((2 : ℝ) ^ n * ((((k : ℝ) ^ ((r : ℝ) * α))⁻¹ * ((k : ℝ) ^ r)⁻¹ ^ (1 - α)) *
                      (k : ℝ) ^ (ε * r * (1 - α)))) := by ring
              _ = (4 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) *
                    (((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β)) *
                    ((2 : ℝ) ^ n * (((k : ℝ) ^ r)⁻¹ * (k : ℝ) ^ (ε * r * (1 - α)))) := by
                  rw [hkrα_split]
              _ = _ := by
                  rw [mul_comm ((k : ℝ) ^ r)⁻¹ ((k : ℝ) ^ (ε * r * (1 - α))), ← div_eq_mul_inv]
          rw [hprod_le]
          have heps_eq : (k : ℝ) ^ (ε * (r : ℝ) * (1 - α)) =
              (k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) := by congr 1; ring
          rw [heps_eq]
          calc (4 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) * ((2 : ℝ) ^ n / (2 : ℝ) ^ N) ^ (-β) *
                  ((2 : ℝ) ^ n * ((k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) / (k : ℝ) ^ r))
              ≤ (4 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) *
                  ((2 : ℝ) ^ β * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β) *
                  ((2 : ℝ) ^ n * ((k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) / (k : ℝ) ^ r)) := by
                gcongr
            _ ≤ (4 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) *
                  (2 * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β) *
                  ((2 : ℝ) ^ n * ((k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) / (k : ℝ) ^ r)) := by
                gcongr
            _ = (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) *
                  ((2 : ℝ) ^ n * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β *
                    ((k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) / (k : ℝ) ^ r)) := by ring
        calc (thresh⁻¹ * ((k : ℝ) ^ r)⁻¹ ^ (1 - α) * C_w * (k : ℝ) ^ (ε * r * (1 - α))) ^ q
            ≤ ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) *
                ((2 : ℝ) ^ n * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β *
                  ((k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) / (k : ℝ) ^ r))) ^ q :=
              Real.rpow_le_rpow (by positivity) hbase_le hq_pos.le
          _ = (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q *
                ((2 : ℝ) ^ n * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β *
                  ((k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) / (k : ℝ) ^ r)) ^ q :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
                ((2 : ℝ) ^ ((n : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                  ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q))) := by
              have h2q_ge : 1 ≤ (2 : ℝ) ^ (q * (1 - α)) :=
                Real.one_le_rpow (by norm_num) (mul_nonneg hq_pos.le h1α)
              have hrhs_expand :
                  ((2 : ℝ) ^ n * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β *
                    ((k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) / (k : ℝ) ^ r)) ^ q =
                  (2 : ℝ) ^ ((n : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                    ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q)) := by
                have ht1 : ((2 : ℝ) ^ n) ^ q = (2 : ℝ) ^ ((n : ℝ) * q) := by
                  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
                have ht2 : (((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ β) ^ q =
                    ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) := by
                  rw [← Real.rpow_mul (by positivity), mul_comm β q]
                have ht3 : ((k : ℝ) ^ ((r : ℝ) * ε * (1 - α)) / (k : ℝ) ^ r) ^ q =
                    (k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q) := by
                  rw [Real.div_rpow (by positivity) (by positivity),
                    ← Real.rpow_mul hk_pos.le,
                    ← Real.rpow_natCast (k : ℝ) r, ← Real.rpow_mul hk_pos.le]
                  congr 1
                  congr 1
                  ring
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity), ht1, ht2, ht3]
              rw [hrhs_expand]
              calc (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q *
                      ((2 : ℝ) ^ ((n : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                        ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q)))
                  = ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 1) *
                      ((2 : ℝ) ^ ((n : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                        ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) /
                          (k : ℝ) ^ ((r : ℝ) * q))) := by ring
                _ ≤ ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * (2 : ℝ) ^ (q * (1 - α))) *
                      ((2 : ℝ) ^ ((n : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                        ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q))) := by
                    gcongr
      have hE_sub_v : weightedMeasure k v (E_n n) ≤
          weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} :=
        measure_mono fun y hy ↦ hy.1
      calc weightedMeasure k u F₀S
          ≤ ((ENNReal.ofReal thresh)⁻¹ * ((k : ℝ≥0∞) ^ r)⁻¹ ^ (1 - α) *
              ENNReal.ofReal C_w * (k : ℝ≥0∞) ^ (ε * r * (1 - α))) ^ q *
              weightedMeasure k v (E_n n) ^ (q / p) := hrpow_q
        _ ≤ ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
              ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
                weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) := by
            gcongr
    have hu_sup : weightedMeasure k u (F_n n) =
        ⨆ (F₀ : Finset (KaryTreeVertex k)) (_ : (F₀ : Set (KaryTreeVertex k)) ⊆ F_n n),
          weightedMeasure k u (F₀ : Set (KaryTreeVertex k)) := by
      rw [weightedMeasure_eq_tsum u (F_n n), tsum_eq_iSup_sum]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun s ↦ ?_
        let F₀ : Finset (KaryTreeVertex k) := s.image Subtype.val
        have hF₀ : (F₀ : Set (KaryTreeVertex k)) ⊆ F_n n := by
          intro y hy
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨z, _, rfl⟩
          exact z.2
        refine le_trans ?_ (le_iSup₂ F₀ hF₀)
        rw [weightedMeasure_apply]
        simp only [lintegral_finset, Measure.count_singleton, mul_one]
        have hsum_eq : ∑ z ∈ s, (u z.1 : ℝ≥0∞) = ∑ y ∈ F₀, (u y : ℝ≥0∞) := by
          dsimp [F₀]
          exact (Finset.sum_image (f := fun y : KaryTreeVertex k ↦ (u y : ℝ≥0∞))
            (fun a _ b _ h ↦ Subtype.ext h)).symm
        exact le_of_eq hsum_eq
      · refine iSup₂_le fun F₀ hF₀ ↦ ?_
        rw [← tsum_eq_iSup_sum, ← weightedMeasure_eq_tsum u (F_n n)]
        exact measure_mono hF₀
    rw [hu_sup]
    exact iSup₂_le hfin_est
  have hI_est : weightedMeasure k u I ≤
      ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
        ∑ n ∈ Finset.range (N + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
            ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
            weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) := by
    have hu_bi : weightedMeasure k u I ≤
        ∑ n ∈ Finset.range (N + 1), weightedMeasure k u (F_n n) :=
      measure_biUnion_finset_le _ _
    calc weightedMeasure k u I
        ≤ ∑ n ∈ Finset.range (N + 1), weightedMeasure k u (F_n n) := hu_bi
      _ ≤ ∑ n ∈ Finset.range (N + 1),
            ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
              (ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
                weightedMeasure k v
                  {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          simpa only [mul_assoc] using hFn_est n hn
      _ = _ := by rw [← Finset.mul_sum]
  have hII_est : weightedMeasure k u II ≤
      ENNReal.ofReal (C_w ^ q * ((k : ℝ) ^ (r * q * ε * (1 - α)))) *
        weightedMeasure k v E_hi ^ (q / p) := by
    have hII_sub : II ⊆ ⋃ y ∈ E_hi, karySphere k y r := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx
      have hsum_pos : 0 < ∑ z ∈ (finite_karySphere k x r).toFinset,
          |E_hi.indicator (fun t ↦ |f t|) z| := by
        by_contra h0
        push Not at h0
        have hle0 : sphericalFracAvg k α (E_hi.indicator (fun t ↦ |f t|)) x r ≤ 0 := by
          rw [sphericalFracAvg_def]
          exact div_nonpos_of_nonpos_of_nonneg h0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      obtain ⟨y, hyS, hy_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
      have hyE : y ∈ E_hi := by
        by_contra hy_nE
        simp [Set.indicator, hy_nE] at hy_nz
      have hySx : y ∈ karySphere k x r := (finite_karySphere k x r).mem_toFinset.mp hyS
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hyE, mem_karySphere_comm.mp hySx⟩⟩
    have hsingle : ∀ y : KaryTreeVertex k,
        weightedMeasure k u (karySphere k y r) ≤
          ENNReal.ofReal (C_w ^ q * (k : ℝ) ^ (r * q * ε * (1 - α))) *
            (v y : ℝ≥0∞) ^ (q / p) := by
      intro y
      have htest := huv r {y} (karySphere k y r)
      have hL : ∑' a : ({y} : Set (KaryTreeVertex k)),
            weightedMeasure k u (karySphere k y r ∩ karySphere k a r) =
          weightedMeasure k u (karySphere k y r) := by
        have : Unique ({y} : Set (KaryTreeVertex k)) := Set.uniqueSingleton y
        rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
        have hdef : (default : ({y} : Set (KaryTreeVertex k))).1 = y :=
          Set.mem_singleton_iff.mp (default : ({y} : Set (KaryTreeVertex k))).2
        rw [hdef, Set.inter_self]
      rw [hL, weightedMeasure_singleton] at htest
      by_cases hS0 : weightedMeasure k u (karySphere k y r) = 0
      · simp [hS0]
      have hS_pos : 0 < weightedMeasure k u (karySphere k y r) := pos_iff_ne_zero.mpr hS0
      have hS_fin : weightedMeasure k u (karySphere k y r) ≠ ⊤ :=
        (weightedMeasure_finite_lt_top u (finite_karySphere k y r)).ne
      have hS_eq : weightedMeasure k u (karySphere k y r) =
          weightedMeasure k u (karySphere k y r) ^ (1 / q) *
            weightedMeasure k u (karySphere k y r) ^ (1 - 1 / q) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) h1q_nn,
          add_sub_cancel, ENNReal.rpow_one]
      have hS1q_ne0 : weightedMeasure k u (karySphere k y r) ^ (1 - 1 / q) ≠ 0 :=
        (ENNReal.rpow_pos hS_pos hS_fin).ne'
      have hS1q_netop : weightedMeasure k u (karySphere k y r) ^ (1 - 1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg h1q_nn hS_fin
      conv_lhs at htest => rw [hS_eq]
      rw [ENNReal.mul_le_mul_iff_left hS1q_ne0 hS1q_netop] at htest
      have hrpow := ENNReal.rpow_le_rpow htest hq_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hrpow
      refine hrpow.trans ?_
      gcongr
      have hk_enn : (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
      rw [hk_enn, ENNReal.ofReal_rpow_of_pos hk_pos, ENNReal.ofReal_rpow_of_pos hC_w,
        ← ENNReal.ofReal_mul (by positivity)]
      have hexp : ε * (r : ℝ) * (1 - α) * q = (r : ℝ) * q * ε * (1 - α) := by ring
      rw [hexp]
    have hII_union : weightedMeasure k u II ≤
        ∑' y : E_hi, weightedMeasure k u (karySphere k y r) := by
      have hsub : weightedMeasure k u II ≤ weightedMeasure k u (⋃ y ∈ E_hi, karySphere k y r) :=
        measure_mono hII_sub
      have hbi : weightedMeasure k u (⋃ y ∈ E_hi, karySphere k y r) ≤
          ∑' y : E_hi, weightedMeasure k u (karySphere k y r) := by
        have h1 : (⋃ y ∈ E_hi, karySphere k y r) = ⋃ y : E_hi, karySphere k y.1 r := by
          ext z; simp
        rw [h1]
        exact measure_iUnion_le (fun y : E_hi ↦ karySphere k y.1 r)
      exact hsub.trans hbi
    calc weightedMeasure k u II
        ≤ ∑' y : E_hi, weightedMeasure k u (karySphere k y r) := hII_union
      _ ≤ ∑' y : E_hi, ENNReal.ofReal (C_w ^ q * (k : ℝ) ^ (r * q * ε * (1 - α))) *
            (v y.1 : ℝ≥0∞) ^ (q / p) := tsum_le_tsum fun y ↦ hsingle y.1
      _ = ENNReal.ofReal (C_w ^ q * (k : ℝ) ^ (r * q * ε * (1 - α))) *
            ∑' y : E_hi, (v y.1 : ℝ≥0∞) ^ (q / p) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (C_w ^ q * (k : ℝ) ^ (r * q * ε * (1 - α))) *
            (∑' y : E_hi, (v y.1 : ℝ≥0∞)) ^ (q / p) := by
          gcongr
          exact tsum_rpow_le_rpow_tsum hqp (fun y : E_hi ↦ (v y.1 : ℝ≥0∞))
      _ = ENNReal.ofReal (C_w ^ q * (k : ℝ) ^ (r * q * ε * (1 - α))) *
            weightedMeasure k v E_hi ^ (q / p) := by rw [weightedMeasure_eq_tsum]
  have hpow_ge : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ0
  have h2β_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr hpow_ge
  have hII_to_N : weightedMeasure k u II ≤
      ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
        (ENNReal.ofReal ((2 : ℝ) ^ (N * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ N) ^ (q * β) *
          ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
          weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ N / 2 ≤ |f x|} ^ (q / p)) := by
    have hEhi_sub : E_hi ⊆ {x : KaryTreeVertex k | (2 : ℝ) ^ N / 2 ≤ |f x|} := by
      intro x hx
      dsimp [E_hi] at hx ⊢
      have : (2 : ℝ) ^ N ≤ (k : ℝ) ^ r := h2N_le_real
      linarith
    have hN_coeff : C_w ^ q * (k : ℝ) ^ (r * q * ε * (1 - α)) ≤
        (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α)) *
          ((2 : ℝ) ^ (N * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ N) ^ (q * β) *
            ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) := by
      have h2β_le2 : (2 : ℝ) ^ β ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1.le
        simpa using h
      have hcα_le1 : c_α ≤ 1 := by
        dsimp [c_α]
        have : 0 ≤ (2 : ℝ) ^ (α - 1) := by positivity
        linarith
      have hconst_ge : 2 ≤ 8 / (c_α * ((2 : ℝ) ^ β - 1)) := by
        rw [le_div_iff₀ (mul_pos hcα_pos h2β_pos)]
        nlinarith
      have hconst_q : (2 * C_w) ^ q ≤ (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q := by
        have hle : 2 * C_w ≤ 8 * C_w / (c_α * ((2 : ℝ) ^ β - 1)) := by
          calc 2 * C_w ≤ (8 / (c_α * ((2 : ℝ) ^ β - 1))) * C_w := by gcongr
            _ = 8 * C_w / (c_α * ((2 : ℝ) ^ β - 1)) := by ring
        exact Real.rpow_le_rpow (by positivity) hle hq_pos.le
      have h2q_ge : 1 ≤ (2 : ℝ) ^ (q * (1 - α)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg hq_pos.le h1α)
      have hkr_2N_ge1 : 1 ≤ ((k : ℝ) ^ r / (2 : ℝ) ^ N) ^ (q * β) :=
        Real.one_le_rpow ((one_le_div (by positivity)).mpr h2N_le_real) (by positivity)
      have h2N_kr_ge :
          (1 : ℝ) ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ ((N : ℝ) * q) / (k : ℝ) ^ ((r : ℝ) * q)) := by
        have hpow_N : (2 : ℝ) ^ ((N : ℝ) * q) / (k : ℝ) ^ ((r : ℝ) * q) =
            ((2 : ℝ) ^ N / (k : ℝ) ^ r) ^ q := by
          rw [Real.div_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (k : ℝ) r, ← Real.rpow_mul hk_pos.le]
        rw [hpow_N, ← Real.mul_rpow (by norm_num) (by positivity)]
        refine Real.one_le_rpow ?_ hq_pos.le
        have hgt : (k : ℝ) ^ r ≤ 2 * (2 : ℝ) ^ N := by
          rw [pow_succ'] at hkr_lt_2N1_real
          linarith
        calc (1 : ℝ) ≤ (2 * (2 : ℝ) ^ N) / (k : ℝ) ^ r := (one_le_div hkr_pos).mpr hgt
          _ = 2 * ((2 : ℝ) ^ N / (k : ℝ) ^ r) := by ring
      have h2Cw_split : (2 * C_w) ^ q = (2 : ℝ) ^ q * C_w ^ q :=
        Real.mul_rpow (by norm_num) hC_w.le
      have hkr_eps_split : (2 : ℝ) ^ ((N : ℝ) * q) *
            ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q)) =
          ((2 : ℝ) ^ ((N : ℝ) * q) / (k : ℝ) ^ ((r : ℝ) * q)) *
            (k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) := by ring
      calc C_w ^ q * (k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α))
          ≤ ((2 : ℝ) ^ q * ((2 : ℝ) ^ ((N : ℝ) * q) / (k : ℝ) ^ ((r : ℝ) * q))) *
              (C_w ^ q * (k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α))) := by
            nth_rw 1 [← one_mul (C_w ^ q * (k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)))]
            exact mul_le_mul_of_nonneg_right h2N_kr_ge (by positivity)
        _ = (2 * C_w) ^ q * ((2 : ℝ) ^ ((N : ℝ) * q) *
              ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q))) := by
            rw [h2Cw_split]; ring
        _ ≤ ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * (2 : ℝ) ^ (q * (1 - α))) *
              ((2 : ℝ) ^ ((N : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ N) ^ (q * β) *
                ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q))) := by
            have h1 : (2 * C_w) ^ q ≤
                (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * (2 : ℝ) ^ (q * (1 - α)) := by
              calc (2 * C_w) ^ q = (2 * C_w) ^ q * 1 := (mul_one _).symm
                _ ≤ (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * (2 : ℝ) ^ (q * (1 - α)) := by
                    gcongr
            have h2 : (2 : ℝ) ^ ((N : ℝ) * q) *
                  ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q)) ≤
                (2 : ℝ) ^ ((N : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ N) ^ (q * β) *
                  ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q)) := by
              calc (2 : ℝ) ^ ((N : ℝ) * q) *
                    ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q))
                  = (2 : ℝ) ^ ((N : ℝ) * q) * 1 *
                      ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q)) := by ring
                _ ≤ (2 : ℝ) ^ ((N : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ N) ^ (q * β) *
                      ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q)) := by
                    gcongr
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc weightedMeasure k u II
        ≤ ENNReal.ofReal (C_w ^ q * (k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α))) *
            weightedMeasure k v E_hi ^ (q / p) := hII_est
      _ ≤ ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α)) *
              ((2 : ℝ) ^ ((N : ℝ) * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ N) ^ (q * β) *
                ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q)))) *
            weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ N / 2 ≤ |f x|} ^ (q / p) := by
          gcongr
      _ = _ := by
          have hposL : 0 ≤ (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * (2 : ℝ) ^ (q * (1 - α)) :=
            mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity)
              (mul_pos hcα_pos h2β_pos).le) _) (Real.rpow_nonneg (by norm_num) _)
          rw [ENNReal.ofReal_mul hposL, mul_assoc]
  have hN_le_sum :
      ENNReal.ofReal ((2 : ℝ) ^ (N * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ N) ^ (q * β) *
          ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
        weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ N / 2 ≤ |f x|} ^ (q / p) ≤
      ∑ n ∈ Finset.range (N + 1),
        ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
          ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
          weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) := by
    let term : ℕ → ℝ≥0∞ := fun n ↦
      ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
        ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
        weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p)
    exact Finset.single_le_sum (f := term) (fun _ _ ↦ zero_le)
      (Finset.mem_range.mpr (Nat.lt_succ_self N))
  calc weightedMeasure k u {x : KaryTreeVertex k | (k : ℝ) ^ ((r : ℝ) * α) <
          sphericalFracAvg k α f x r}
      ≤ weightedMeasure k u (I ∪ II) := measure_mono hE_sub
    _ ≤ weightedMeasure k u I + weightedMeasure k u II := measure_union_le I II
    _ ≤ ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
          ∑ n ∈ Finset.range (N + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) +
        ENNReal.ofReal ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α))) *
          ∑ n ∈ Finset.range (N + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) := by
        refine add_le_add hI_est (hII_to_N.trans ?_)
        gcongr
    _ = ENNReal.ofReal (2 * ((8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * 2 ^ (q * (1 - α)))) *
          ∑ n ∈ Finset.range (N + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              weightedMeasure k v {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x|} ^ (q / p) := by
        have hposL1 : 0 ≤ (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q :=
          Real.rpow_nonneg (div_nonneg (by positivity) (mul_pos hcα_pos h2β_pos).le) _
        have hposL2 : 0 ≤ (2 : ℝ) ^ (q * (1 - α)) := Real.rpow_nonneg (by norm_num) _
        have hposL : 0 ≤ (8 * C_w / (c_α * ((2 : ℝ) ^ β - 1))) ^ q * (2 : ℝ) ^ (q * (1 - α)) :=
          mul_nonneg hposL1 hposL2
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
        rw [← two_mul, ← mul_assoc]
        conv_lhs => lhs; rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Two-weight level-set distribution estimate for `A_{r,\alpha}` when `2 ≤ k`, `1 < p ≤ q`,
`0 ≤ α < 1`, and `InTwoWeightClass k p q ε α u v`, uniformly in `0 < β < 1`. -/
theorem twoWeight_sphericalFracAvg_distribution_le {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u v : KaryTreeVertex k → ℝ≥0} (huv : InTwoWeightClass k p q ε α u v) :
    ∃ C > 0, ∀ (f : KaryTreeVertex k → ℝ) (r : ℕ) {t β : ℝ},
      0 < t → 0 < β → β < 1 →
      weightedMeasure k u {x : KaryTreeVertex k | t < sphericalFracAvg k α f x r} ≤
        ENNReal.ofReal (C / ((2 : ℝ) ^ β - 1) ^ q) *
          ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              weightedMeasure k v {x : KaryTreeVertex k |
                (2 : ℝ) ^ n / 2 ≤ |f x| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p) := by
  rcases huv with ⟨_, _, C_w, hC_w, hW⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hq1 : 1 < q := hp.trans_le hpq
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hcα_pos : 0 < 1 - (2 : ℝ) ^ (α - 1) := by
    have hlt : (2 : ℝ) ^ (α - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  let C0 : ℝ := 2 * ((8 * C_w / (1 - (2 : ℝ) ^ (α - 1))) ^ q * 2 ^ (q * (1 - α)))
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨C0, hC0_pos, fun f r t β ht hβ0 hβ1 ↦ ?_⟩
  have hunit := twoWeight_sphericalFracAvg_distribution_unit hk hp hpq hα0 hα1 hβ0 hβ1 hC_w hW
    (fun y ↦ ((k : ℝ) ^ ((r : ℝ) * α) / t) * f y) r
  have hLHS_eq : {x : KaryTreeVertex k | t < sphericalFracAvg k α f x r} =
      {x : KaryTreeVertex k | (k : ℝ) ^ ((r : ℝ) * α) <
        sphericalFracAvg k α (fun y ↦ ((k : ℝ) ^ ((r : ℝ) * α) / t) * f y) x r} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [sphericalFracAvg_smul k α ((k : ℝ) ^ ((r : ℝ) * α) / t) (by positivity)]
    have hkrα_pos : 0 < (k : ℝ) ^ ((r : ℝ) * α) := Real.rpow_pos_of_pos hk_pos _
    rw [div_mul_eq_mul_div, lt_div_iff₀ ht]
    exact (mul_lt_mul_iff_right₀ hkrα_pos).symm
  have hRHS_eq : ∀ n : ℕ, {x : KaryTreeVertex k |
        (2 : ℝ) ^ n / 2 ≤ |((k : ℝ) ^ ((r : ℝ) * α) / t) * f x|} =
      {x : KaryTreeVertex k | (2 : ℝ) ^ n / 2 ≤ |f x| * (k : ℝ) ^ ((r : ℝ) * α) / t} := by
    intro n
    ext x
    simp only [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (k : ℝ) ^ ((r : ℝ) * α) / t)]
    ring_nf
  have hC0_eq : 2 * ((8 * C_w / ((1 - (2 : ℝ) ^ (α - 1)) * ((2 : ℝ) ^ β - 1))) ^ q *
        2 ^ (q * (1 - α))) = C0 / ((2 : ℝ) ^ β - 1) ^ q := by
    dsimp [C0]
    have hpow_ge : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ0
    have h2β_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr hpow_ge
    rw [div_mul_eq_div_div, Real.div_rpow (by positivity) h2β_pos.le]
    ring
  rw [hLHS_eq, ← hC0_eq]
  simpa only [hRHS_eq] using hunit

/-- One-weight level-set distribution estimate for `A_{r,\alpha}` when `2 ≤ k`, `1 < p ≤ q`,
`0 ≤ α < 1`, and `w ∈ \mathcal{Z}_{p,q}^{\epsilon,\alpha}` (`1 ≤ r`), uniformly in `0 < β < 1`. -/
theorem sphericalFracAvg_distribution_le {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {w : KaryTreeVertex k → ℝ≥0} (hw : InWeightClass k p q ε α w) :
    ∃ C > 0, ∀ (f : KaryTreeVertex k → ℝ) {r : ℕ}, 1 ≤ r → ∀ {t β : ℝ},
      0 < t → 0 < β → β < 1 →
      weightedMeasure k w {x : KaryTreeVertex k | t < sphericalFracAvg k α f x r} ≤
        ENNReal.ofReal (C / ((2 : ℝ) ^ β - 1) ^ q) *
          ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              weightedMeasure k w {x : KaryTreeVertex k |
                (2 : ℝ) ^ n / 2 ≤ |f x| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p) := by
  by_cases hw0 : ∃ z₀ : KaryTreeVertex k, w z₀ ≠ 0
  · obtain ⟨C, hC, hdist⟩ := twoWeight_sphericalFracAvg_distribution_le hk hp hpq hα0 hα1
      (inTwoWeightClass_self_of_inWeightClass (by omega) hp hpq hα1.le hw0 hw)
    exact ⟨C, hC, fun f r _ t β ht hβ0 hβ1 ↦ hdist f r ht hβ0 hβ1⟩
  · push Not at hw0
    refine ⟨1, one_pos, fun f r _ t β ht hβ0 hβ1 ↦ ?_⟩
    have hw_zero : ∀ E : Set (KaryTreeVertex k), weightedMeasure k w E = 0 := fun E ↦ by
      rw [weightedMeasure_eq_tsum]
      exact tsum_eq_zero_iff.mpr fun x ↦ by simp [hw0 x.1]
    rw [hw_zero]
    exact zero_le

end Papers.arxiv_2112_05494
