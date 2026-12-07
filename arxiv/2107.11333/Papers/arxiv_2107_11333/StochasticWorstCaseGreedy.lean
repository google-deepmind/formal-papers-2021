module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Robust Adaptive Submodular
   Maximization", arXiv:2107.11333 (v4), https://arxiv.org/abs/2107.11333. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11333.Adversarial
public import PaperLib.Optimization.AdaptiveSubmodular.GreedyCore
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Stochastic Worst-Case Greedy Policy for Cardinality Constraints

This module formalizes Section 4.2 (Algorithm 3 and Theorem 3) and Appendix A.1 of Shaojie Tang,
"Robust Adaptive Submodular Maximization" (`arXiv:2107.11333v4`):

* **Sample size and uniform $s$-subset sampling (`stochSampleSize`, `uniformCardSubsetFinset`,
  `uniformCardSubsetPMF`)**: uniform random subset draws over `Finset.powersetCard s Finset.univ`,
  together with the disjointness upper bound (`card_disjoint_powersetCard_le`), the `1 - ε`
  hitting-probability bound (`hitting_prob_ge_one_sub_eps`), and the symmetry lower bound on the
  expected sample maximum (`avg_max_powersetCard_ge`, `avg_max_powersetCard_gt_card_ge`).
* **Algorithm 3 (`wcStochTree`, `wcStochDet`, `wcStochPrefixPolicy`, `wcStochGreedyPolicy`)**:
  the $k$-round randomized adaptive policy drawing independent uniform subsets via
  `ProbabilityTheory.prodPMF`, greedily maximizing `worstCaseMarginal` over each sampled subset,
  and pruning into `DetPolicy E O`, together with cardinality feasibility
  (`isFeasiblePolicy_wcStochGreedyPolicy`), prefix telescoping
  (`sum_prefix_step_wcStochGreedyPolicy`), the one-step expected gain recurrence
  (`wcStochPrefixPolicy_step_ge`), and the `1 - e⁻¹ - ε` approximation guarantee of Theorem 3
  (`worstCaseUtility_wcStochGreedyPolicy_ge`).
* **Oracle-evaluation complexity (`stochOracleCalls`, `stochOracleCalls_le`)**: total marginal
  oracle evaluations across all $k$ rounds bounded linearly in `Fintype.card E` and independently
  of $k$.

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section SampleSizeAndUniformSubsets

variable {E : Type*}

/-! ### Sample size, uniform $s$-subset distribution, hitting probability, and symmetry -/

/-- Sample size `s = min(n, max(1, ⌈(n / k) log(1 / ε)⌉))` drawn per round by the stochastic
worst-case greedy policy (and `0` when `k = 0` or `n = 0`). -/
noncomputable def stochSampleSize (n k : ℕ) (ε : ℝ) : ℕ :=
  if k = 0 ∨ n = 0 then 0
  else min n (max 1 ⌈((n : ℝ) / (k : ℝ)) * Real.log (1 / ε)⌉₊)

/-- Definitional formula for `stochSampleSize`. -/
theorem stochSampleSize_def (n k : ℕ) (ε : ℝ) :
    stochSampleSize n k ε =
      if k = 0 ∨ n = 0 then 0
      else min n (max 1 ⌈((n : ℝ) / (k : ℝ)) * Real.log (1 / ε)⌉₊) := by
  unfold stochSampleSize
  rfl

/-- `stochSampleSize n k ε` never exceeds the ground-set size `n`. -/
theorem stochSampleSize_le (n k : ℕ) (ε : ℝ) : stochSampleSize n k ε ≤ n := by
  rw [stochSampleSize_def]
  split_ifs
  · exact Nat.zero_le n
  · exact min_le_left _ _

/-- Whenever `1 ≤ n` and `1 ≤ k`, `stochSampleSize n k ε` is at least `1`. -/
theorem one_le_stochSampleSize {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ε : ℝ) :
    1 ≤ stochSampleSize n k ε := by
  rw [stochSampleSize_def]
  have hnot : ¬ (k = 0 ∨ n = 0) := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
  exact le_min hn (le_max_left _ _)

/-- Finite family of all subsets of `E` of cardinality `s`. -/
def uniformCardSubsetFinset (E : Type*) [Fintype E] (s : ℕ) : Finset (Finset E) :=
  (Finset.univ : Finset E).powersetCard s

/-- Definitional formula for `uniformCardSubsetFinset`. -/
theorem uniformCardSubsetFinset_def (E : Type*) [Fintype E] (s : ℕ) :
    uniformCardSubsetFinset E s = (Finset.univ : Finset E).powersetCard s := by
  unfold uniformCardSubsetFinset
  rfl

/-- Membership characterization for `uniformCardSubsetFinset`. -/
@[simp]
theorem mem_uniformCardSubsetFinset_iff [Fintype E] {s : ℕ} {H : Finset E} :
    H ∈ uniformCardSubsetFinset E s ↔ H.card = s := by
  rw [uniformCardSubsetFinset_def, Finset.mem_powersetCard]
  simp

/-- The cardinality of `uniformCardSubsetFinset E s` is `(Fintype.card E).choose s`. -/
@[simp]
theorem card_uniformCardSubsetFinset [Fintype E] (s : ℕ) :
    (uniformCardSubsetFinset E s).card = (Fintype.card E).choose s := by
  rw [uniformCardSubsetFinset_def, Finset.card_powersetCard, Finset.card_univ]

/-- Whenever `s ≤ Fintype.card E`, `uniformCardSubsetFinset E s` is nonempty. -/
theorem uniformCardSubsetFinset_nonempty [Fintype E] {s : ℕ} (hs : s ≤ Fintype.card E) :
    (uniformCardSubsetFinset E s).Nonempty := by
  rw [← Finset.card_pos, card_uniformCardSubsetFinset]
  exact Nat.choose_pos hs

/-- Uniform probability mass function over all subsets of `E` of cardinality `s` when
`s ≤ Fintype.card E`. -/
noncomputable def uniformCardSubsetPMF (E : Type*) [Fintype E] {s : ℕ}
    (hs : s ≤ Fintype.card E) : PMF (Finset E) := by
  classical
  let U := uniformCardSubsetFinset E s
  have hpos : 0 < U.card := Finset.card_pos.mpr (uniformCardSubsetFinset_nonempty hs)
  have hne0 : (U.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hnetop : (U.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top U.card
  refine PMF.ofFinset (fun H ↦ if H ∈ U then (U.card : ℝ≥0∞)⁻¹ else 0) U ?_ ?_
  · calc
      (∑ H ∈ U, if H ∈ U then (U.card : ℝ≥0∞)⁻¹ else 0)
          = ∑ _ ∈ U, (U.card : ℝ≥0∞)⁻¹ :=
            Finset.sum_congr rfl fun H hH ↦ ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hH)
      _ = (U.card : ℝ≥0∞) * (U.card : ℝ≥0∞)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := ENNReal.mul_inv_cancel hne0 hnetop
  · intro H hH
    exact ite_eq_right_iff.mpr fun hm ↦ False.elim (hH hm)

/-- Real-valued point mass of `uniformCardSubsetPMF E hs` at subset `H`. -/
theorem toReal_uniformCardSubsetPMF [Fintype E] [DecidableEq E] {s : ℕ}
    (hs : s ≤ Fintype.card E) (H : Finset E) :
    (uniformCardSubsetPMF E hs H).toReal =
      if H ∈ (Finset.univ : Finset E).powersetCard s then
        (((Finset.univ : Finset E).powersetCard s).card : ℝ)⁻¹
      else 0 := by
  unfold uniformCardSubsetPMF
  rw [PMF.ofFinset_apply]
  simp only [uniformCardSubsetFinset_def]
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · exact ENNReal.toReal_zero

/-- Support characterization for `uniformCardSubsetPMF E hs`. -/
theorem mem_support_uniformCardSubsetPMF_iff [Fintype E] {s : ℕ} (hs : s ≤ Fintype.card E)
    {H : Finset E} :
    H ∈ (uniformCardSubsetPMF E hs).support ↔ H ∈ (Finset.univ : Finset E).powersetCard s := by
  classical
  unfold uniformCardSubsetPMF
  rw [PMF.mem_support_iff, PMF.ofFinset_apply, uniformCardSubsetFinset_def]
  have hinv_ne : (((Finset.univ : Finset E).powersetCard s).card : ℝ≥0∞)⁻¹ ≠ 0 := by
    rw [ENNReal.inv_ne_zero]
    exact ENNReal.natCast_ne_top _
  by_cases hH : H ∈ (Finset.univ : Finset E).powersetCard s
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hH)]
    exact iff_of_true hinv_ne hH
  · rw [ite_eq_right_iff.mpr fun hm ↦ False.elim (hH hm)]
    exact iff_of_false (not_not.mpr rfl) hH

private lemma choose_succ_mul_eq : ∀ (m r : ℕ),
    m.choose (r + 1) * (r + 1) = (m - r) * m.choose r
  | 0, _ => by simp
  | m + 1, 0 => by simp
  | m + 1, r + 1 => by
    by_cases h : r < m
    · have ih1 := choose_succ_mul_eq m r
      have ih2 := choose_succ_mul_eq m (r + 1)
      have hsub1 : m + 1 - (r + 1) = m - r := Nat.succ_sub_succ_eq_sub m r
      have hsub2 : m - (r + 1) + 1 = m - r := by omega
      calc
        (m + 1).choose (r + 2) * (r + 2)
            = m.choose (r + 1) * (r + 1) + m.choose (r + 1) + m.choose (r + 2) * (r + 2) := by
              rw [Nat.choose_succ_succ m (r + 1)]; ring
        _ = (m - r) * m.choose r + (m - (r + 1) + 1) * m.choose (r + 1) := by
              rw [ih1, ih2]; ring
        _ = (m - r) * (m.choose r + m.choose (r + 1)) := by rw [hsub2]; ring
        _ = (m + 1 - (r + 1)) * (m + 1).choose (r + 1) := by rw [hsub1, Nat.choose_succ_succ]
    · have hlt1 : m + 1 < r + 2 := by omega
      have hsub0 : m + 1 - (r + 1) = 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, hsub0, zero_mul, zero_mul]

private lemma choose_sub_div_choose_le_pow {n k s : ℕ} (hk : k ≤ n) (hs : s ≤ n) :
    (((n - k).choose s : ℝ) / (n.choose s : ℝ)) ≤ (1 - (k : ℝ) / (n : ℝ)) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsn : s ≤ n := Nat.le_of_succ_le hs
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ s) hs)
    have hbase_nonneg : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]
      exact_mod_cast hk
    by_cases hsk : s + 1 ≤ n - k
    · have hih := ih hsn
      have hnum_id :
          (((n - k).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) =
            (((n - k - s : ℕ) : ℝ) * ((n - k).choose s : ℝ)) := by
        exact_mod_cast choose_succ_mul_eq (n - k) s
      have hden_id :
          ((n.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) =
            (((n - s : ℕ) : ℝ) * (n.choose s : ℝ)) := by
        exact_mod_cast choose_succ_mul_eq n s
      have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
      have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by rw [Nat.cast_pos]; omega
      have hcs_pos : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
      have hcs1_pos : (0 : ℝ) < (n.choose (s + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
      have hratio_eq :
          (((n - k).choose (s + 1) : ℝ) / (n.choose (s + 1) : ℝ)) =
            (((n - k).choose s : ℝ) / (n.choose s : ℝ)) *
              (((n - k - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) := by
        rw [div_eq_iff hcs1_pos.ne']
        apply mul_right_cancel₀ hs1_ne
        rw [hnum_id, mul_assoc _ (n.choose (s + 1) : ℝ), hden_id]
        field_simp [hcs_pos.ne', hns_pos.ne']
      have hstep_le :
          (((n - k - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) ≤ 1 - (k : ℝ) / (n : ℝ) := by
        have hk1 : k + s ≤ n := by omega
        have hcast1 : ((n - k - s : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - (s : ℝ) := by
          rw [Nat.sub_sub, Nat.cast_sub hk1, Nat.cast_add]; ring
        have hcast2 : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn
        rw [hcast1, hcast2, one_sub_div hn_pos.ne', div_le_div_iff₀ (hcast2 ▸ hns_pos) hn_pos]
        have hks : 0 ≤ (k : ℝ) * (s : ℝ) := by positivity
        nlinarith
      rw [hratio_eq, pow_succ]
      exact mul_le_mul hih hstep_le (div_nonneg (Nat.cast_nonneg _) hns_pos.le)
        (pow_nonneg hbase_nonneg s)
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsk), Nat.cast_zero, zero_div]
      exact pow_nonneg hbase_nonneg (s + 1)

/-- Upper bound on the probability that a uniformly sampled subset `H` of cardinality `s` misses
a target subset `W` of cardinality `k`: the disjoint fraction is at most `(1 - k / n) ^ s`. -/
theorem card_disjoint_powersetCard_le [Fintype E] [DecidableEq E] {s k : ℕ}
    (hs : s ≤ Fintype.card E) {W : Finset E} (hW : W.card = k) :
    ((((Finset.univ : Finset E).powersetCard s).filter (fun H ↦ Disjoint H W)).card : ℝ) /
        (((Finset.univ : Finset E).powersetCard s).card : ℝ) ≤
      (1 - (k : ℝ) / (Fintype.card E : ℝ)) ^ s := by
  have hfilter :
      ((Finset.univ : Finset E).powersetCard s).filter (fun H ↦ Disjoint H W) =
        (Finset.univ \ W).powersetCard s := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_sdiff]
    tauto
  have hk_le : k ≤ Fintype.card E := hW ▸ Finset.card_le_univ W
  have hsdiff : (Finset.univ \ W).card = Fintype.card E - k := by
    rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, hW]
  rw [hfilter, Finset.card_powersetCard, hsdiff, Finset.card_powersetCard, Finset.card_univ]
  exact choose_sub_div_choose_le_pow hk_le hs

/-- Lower bound on the hitting probability for a uniformly sampled subset of size
`stochSampleSize (Fintype.card E) k ε`: for `1 ≤ k ≤ Fintype.card E` and `0 < ε`, a random
subset `H` intersects any subset `W` of cardinality `k` with probability at least `1 - ε`. -/
theorem hitting_prob_ge_one_sub_eps [Fintype E] [DecidableEq E] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card E) {ε : ℝ} (hε0 : 0 < ε) {W : Finset E}
    (hW : W.card = k) :
    1 - ε ≤
      ((((Finset.univ : Finset E).powersetCard
          (stochSampleSize (Fintype.card E) k ε)).filter (fun H ↦ (H ∩ W).Nonempty)).card : ℝ) /
        (((Finset.univ : Finset E).powersetCard
          (stochSampleSize (Fintype.card E) k ε)).card : ℝ) := by
  set n := Fintype.card E
  set s := stochSampleSize n k ε
  set U := (Finset.univ : Finset E).powersetCard s
  have hn1 : 1 ≤ n := hk.trans hkn
  have hsn : s ≤ n := stochSampleSize_le n k ε
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hsn
  have hpart :
      (U.filter (fun H ↦ (H ∩ W).Nonempty)).card + (U.filter (fun H ↦ Disjoint H W)).card =
        U.card := by
    have hunion :
        U.filter (fun H ↦ (H ∩ W).Nonempty) ∪ U.filter (fun H ↦ Disjoint H W) = U := by
      ext H
      simp only [Finset.mem_union, Finset.mem_filter, Finset.disjoint_iff_inter_eq_empty,
        ← Finset.not_nonempty_iff_eq_empty]
      tauto
    have hdisjU :
        Disjoint (U.filter (fun H ↦ (H ∩ W).Nonempty)) (U.filter (fun H ↦ Disjoint H W)) := by
      rw [Finset.disjoint_left]
      intro H h1 h2
      have hne := (Finset.mem_filter.mp h1).2
      have hemp := Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp h2).2
      exact Finset.not_nonempty_empty (hemp ▸ hne)
    rw [← Finset.card_union_of_disjoint hdisjU, hunion]
  have hcomp :
      ((U.filter (fun H ↦ (H ∩ W).Nonempty)).card : ℝ) / (U.card : ℝ) =
        1 - ((U.filter (fun H ↦ Disjoint H W)).card : ℝ) / (U.card : ℝ) := by
    have hcast :
        ((U.filter (fun H ↦ (H ∩ W).Nonempty)).card : ℝ) +
          ((U.filter (fun H ↦ Disjoint H W)).card : ℝ) = (U.card : ℝ) := by
      exact_mod_cast hpart
    rw [one_sub_div hU_pos.ne']
    exact congrArg (· / (U.card : ℝ)) (by linarith)
  rw [hcomp]
  suffices hdisj : ((U.filter (fun H ↦ Disjoint H W)).card : ℝ) / (U.card : ℝ) ≤ ε by linarith
  have hnot0 : ¬ (k = 0 ∨ n = 0) := by omega
  have hs_eq : s = min n (max 1 ⌈((n : ℝ) / (k : ℝ)) * Real.log (1 / ε)⌉₊) := by
    dsimp only [s]
    rw [stochSampleSize_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot0 h)]
  set c := max 1 ⌈((n : ℝ) / (k : ℝ)) * Real.log (1 / ε)⌉₊
  by_cases hnc : n ≤ c
  · have hs_n : s = n := by rw [hs_eq]; exact min_eq_left hnc
    have hfilter_empty : U.filter (fun H ↦ Disjoint H W) = ∅ := by
      ext H
      simp only [U, hs_n, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.notMem_empty, iff_false, not_and]
      intro hH hdisj
      have hHuniv : H = Finset.univ := Finset.eq_univ_of_card H hH
      have hWemp : W = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        Finset.disjoint_left.mp hdisj (hHuniv ▸ Finset.mem_univ w) hw
      rw [hWemp, Finset.card_empty] at hW
      omega
    rw [hfilter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hε0.le
  · have hcn : c < n := lt_of_not_ge hnc
    have hs_c : s = c := by rw [hs_eq]; exact min_eq_right hcn.le
    have hceil_le : ((n : ℝ) / (k : ℝ)) * Real.log (1 / ε) ≤ (s : ℝ) := by
      rw [hs_c]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hbase_nonneg : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]
      exact_mod_cast hkn
    have hexp1 : 1 - (k : ℝ) / (n : ℝ) ≤ Real.exp (-(k : ℝ) / (n : ℝ)) := by
      have h := Real.add_one_le_exp (-(k : ℝ) / (n : ℝ))
      rw [neg_div] at h ⊢
      linarith
    have hlog_le : Real.log (1 / ε) ≤ (s : ℝ) * ((k : ℝ) / (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hceil_le (div_nonneg hk_pos.le hn_pos.le)
      have hcancel :
          (((n : ℝ) / (k : ℝ)) * Real.log (1 / ε)) * ((k : ℝ) / (n : ℝ)) = Real.log (1 / ε) := by
        field_simp [hn_pos.ne', hk_pos.ne']
      rwa [hcancel] at hmul
    calc
      ((U.filter (fun H ↦ Disjoint H W)).card : ℝ) / (U.card : ℝ)
          ≤ (1 - (k : ℝ) / (n : ℝ)) ^ s := card_disjoint_powersetCard_le hsn hW
      _ ≤ (Real.exp (-(k : ℝ) / (n : ℝ))) ^ s := pow_le_pow_left₀ hbase_nonneg hexp1 s
      _ = Real.exp ((s : ℝ) * (-(k : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ s).symm
      _ = Real.exp (-((s : ℝ) * ((k : ℝ) / (n : ℝ)))) := by congr 1; ring
      _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε0]

private lemma card_fiber_mem_eq_of_mem [Fintype E] [DecidableEq E] {s m : ℕ} {W : Finset E}
    {w₁ w₂ : E} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    ((((Finset.univ : Finset E).powersetCard s).filter
        (fun H ↦ (H ∩ W).card = m ∧ w₁ ∈ H)).card) =
      ((((Finset.univ : Finset E).powersetCard s).filter
        (fun H ↦ (H ∩ W).card = m ∧ w₂ ∈ H)).card) := by
  let τ : E ≃ E := Equiv.swap w₁ w₂
  have hW_mem : ∀ y : E, τ.symm y ∈ W ↔ y ∈ W := fun y ↦ by
    dsimp only [τ]
    by_cases hy1 : y = w₁
    · subst hy1; simp [hw₁, hw₂]
    · by_cases hy2 : y = w₂
      · subst hy2; simp [hw₁, hw₂]
      · rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
  have hinter_map : ∀ H : Finset E, (H.map τ.toEmbedding) ∩ W = (H ∩ W).map τ.toEmbedding := by
    intro H; ext y
    simp only [Finset.mem_inter, Finset.mem_map_equiv, hW_mem y]
  refine Finset.card_bij (fun H _ ↦ H.map τ.toEmbedding) ?_ ?_ ?_
  · intro H hH
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hH ⊢
    rcases hH with ⟨hcard, hinter, hw₁H⟩
    refine ⟨(Finset.card_map _).trans hcard, ?_, ?_⟩
    · rw [hinter_map H, Finset.card_map]; exact hinter
    · rw [Finset.mem_map_equiv]; simpa [τ] using hw₁H
  · intro H₁ _ H₂ _ heq
    exact Finset.map_injective τ.toEmbedding heq
  · intro H hH
    refine ⟨H.map τ.toEmbedding, ?_, by ext x; simp [τ]⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hH ⊢
    rcases hH with ⟨hcard, hinter, hw₂H⟩
    refine ⟨(Finset.card_map _).trans hcard, ?_, ?_⟩
    · rw [hinter_map H, Finset.card_map]; exact hinter
    · rw [Finset.mem_map_equiv]; simpa [τ] using hw₂H

private lemma k_mul_card_fiber_mem_eq [Fintype E] [DecidableEq E] {s k m : ℕ} {W : Finset E}
    (hW : W.card = k) {w₀ : E} (hw₀ : w₀ ∈ W) :
    k * ((((Finset.univ : Finset E).powersetCard s).filter
        (fun H ↦ (H ∩ W).card = m ∧ w₀ ∈ H)).card) =
      m * ((((Finset.univ : Finset E).powersetCard s).filter
        (fun H ↦ (H ∩ W).card = m)).card) := by
  set Sm := ((Finset.univ : Finset E).powersetCard s).filter (fun H ↦ (H ∩ W).card = m)
  have hfilter_eq : ∀ w : E,
      ((Finset.univ : Finset E).powersetCard s).filter (fun H ↦ (H ∩ W).card = m ∧ w ∈ H) =
        Sm.filter (fun H ↦ w ∈ H) := fun w ↦ by ext H; simp [Sm, and_assoc]
  rw [hfilter_eq w₀]
  have hsum_W :
      (∑ w ∈ W, (Sm.filter (fun H ↦ w ∈ H)).card) = k * (Sm.filter (fun H ↦ w₀ ∈ H)).card := by
    calc
      (∑ w ∈ W, (Sm.filter (fun H ↦ w ∈ H)).card)
          = ∑ _ ∈ W, (Sm.filter (fun H ↦ w₀ ∈ H)).card := Finset.sum_congr rfl fun w hw ↦ by
            rw [← hfilter_eq w, ← hfilter_eq w₀]; exact card_fiber_mem_eq_of_mem hw hw₀
      _ = k * (Sm.filter (fun H ↦ w₀ ∈ H)).card := by simp [Finset.sum_const, hW]
  have hsum_Sm :
      (∑ w ∈ W, (Sm.filter (fun H ↦ w ∈ H)).card) = m * Sm.card := by
    calc
      (∑ w ∈ W, (Sm.filter (fun H ↦ w ∈ H)).card)
          = ∑ w ∈ W, ∑ H ∈ Sm, if w ∈ H then 1 else 0 :=
            Finset.sum_congr rfl fun w _ ↦ Finset.card_filter _ _
      _ = ∑ H ∈ Sm, ∑ w ∈ W, if w ∈ H then 1 else 0 := Finset.sum_comm
      _ = ∑ H ∈ Sm, (H ∩ W).card := Finset.sum_congr rfl fun H _ ↦ by
            rw [← Finset.card_filter]; congr 1; ext w; simp [Finset.mem_inter, and_comm]
      _ = ∑ _ ∈ Sm, m := Finset.sum_congr rfl fun H hH ↦ (Finset.mem_filter.mp hH).2
      _ = m * Sm.card := by simp [Finset.sum_const, Nat.mul_comm]
  exact hsum_W.symm.trans hsum_Sm

/-- Symmetry lower bound on the expected maximum of a nonnegative function `g` over a uniformly
sampled `s`-subset `H`: conditioning on `(H ∩ W).Nonempty` for any `k`-subset `W`, the expected
maximum is at least the hitting probability times the average `(∑ e ∈ W, g e) / k`. -/
theorem avg_max_powersetCard_ge [Fintype E] [DecidableEq E] {s k : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ Fintype.card E) (hk1 : 1 ≤ k)
    {W : Finset E} (hW : W.card = k) {g : E → ℝ} (hg : ∀ e, 0 ≤ g e) :
    ((((Finset.univ : Finset E).powersetCard s).filter (fun H ↦ (H ∩ W).Nonempty)).card /
        (((Finset.univ : Finset E).powersetCard s).card : ℝ)) *
      ((∑ e ∈ W, g e) / (k : ℝ)) ≤
    (∑ H ∈ ((Finset.univ : Finset E).powersetCard s).attach,
        H.1.sup'
          (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp H.2).2]; exact hs1)) g) /
      (((Finset.univ : Finset E).powersetCard s).card : ℝ) := by
  set U := (Finset.univ : Finset E).powersetCard s
  set Uhit := U.filter (fun H ↦ (H ∩ W).Nonempty)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hsn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let maxG : Finset E → ℝ := fun H ↦ if hH : H.Nonempty then H.sup' hH g else 0
  have hattach_eq :
      (∑ H ∈ U.attach,
          H.1.sup'
            (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp H.2).2]; exact hs1)) g) =
        ∑ H ∈ U, maxG H := by
    rw [← Finset.sum_attach U maxG]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    have hne : H.1.Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp H.2).2]; exact hs1)
    simp only [maxG, hne, ↓reduceDIte]
  rw [hattach_eq, mul_comm, ← mul_div_assoc, div_le_div_iff_of_pos_right hU_pos, mul_comm]
  have hmaxG_nonneg : ∀ H : Finset E, 0 ≤ maxG H := fun H ↦ by
    dsimp only [maxG]
    split_ifs with hne
    · obtain ⟨x, hx⟩ := hne; exact (hg x).trans (Finset.le_sup' g hx)
    · exact le_rfl
  refine le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun H ↦ (H ∩ W).Nonempty) U) fun H _ _ ↦ hmaxG_nonneg H)
  have hmaps : ∀ H ∈ Uhit, (H ∩ W).card ∈ Finset.Icc 1 k := fun H hH ↦
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hH).2,
      (Finset.card_le_card Finset.inter_subset_right).trans hW.le⟩
  have hcongr : ∀ m ∈ Finset.Icc 1 k,
      Uhit.filter (fun H ↦ (H ∩ W).card = m) = U.filter (fun H ↦ (H ∩ W).card = m) := by
    intro m hm; ext H
    simp only [Uhit, Finset.mem_filter, and_assoc]
    exact ⟨fun ⟨hU, _, hc⟩ ↦ ⟨hU, hc⟩,
      fun ⟨hU, hc⟩ ↦ ⟨hU, Finset.card_pos.mp (hc.symm ▸ (Finset.mem_Icc.mp hm).1), hc⟩⟩
  have hfiber_card :
      (Uhit.card : ℝ) =
        ∑ m ∈ Finset.Icc 1 k, ((U.filter (fun H ↦ (H ∩ W).card = m)).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hcongr m hm]] at hnat
    exact_mod_cast hnat
  have hfiber_sum :
      ∑ H ∈ Uhit, maxG H =
        ∑ m ∈ Finset.Icc 1 k, ∑ H ∈ U.filter (fun H ↦ (H ∩ W).card = m), maxG H := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr (hcongr m hm) fun _ _ ↦ rfl
  rw [hfiber_card, Finset.sum_mul, hfiber_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
  set Sm := U.filter (fun H ↦ (H ∩ W).card = m)
  have hpointwise : ∀ H ∈ Sm, ((∑ w ∈ H ∩ W, g w) / (m : ℝ)) ≤ maxG H := fun H hH ↦ by
    rcases Finset.mem_filter.mp hH with ⟨hHU, hcardm⟩
    have hne : H.Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hHU).2]; exact hs1)
    simp only [maxG, hne, ↓reduceDIte]
    rw [div_le_iff₀ hm_pos]
    calc
      ∑ w ∈ H ∩ W, g w
          ≤ ∑ _ ∈ H ∩ W, H.sup' hne g :=
            Finset.sum_le_sum fun w hw ↦ Finset.le_sup' g (Finset.mem_inter.mp hw).1
      _ = H.sup' hne g * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, hcardm, mul_comm]
  have hdouble :
      (∑ H ∈ Sm, (∑ w ∈ H ∩ W, g w) / (m : ℝ)) =
        (Sm.card : ℝ) * ((∑ e ∈ W, g e) / (k : ℝ)) := by
    rw [← Finset.sum_div]
    have hswap :
        (∑ H ∈ Sm, ∑ w ∈ H ∩ W, g w) =
          ∑ w ∈ W, ((Sm.filter (fun H ↦ w ∈ H)).card : ℝ) * g w := by
      calc
        (∑ H ∈ Sm, ∑ w ∈ H ∩ W, g w)
            = ∑ H ∈ Sm, ∑ w ∈ W, if w ∈ H then g w else 0 := Finset.sum_congr rfl fun H _ ↦ by
              rw [← Finset.sum_filter]; congr 1; ext w; simp [Finset.mem_inter, and_comm]
        _ = ∑ w ∈ W, ∑ H ∈ Sm, if w ∈ H then g w else 0 := Finset.sum_comm
        _ = ∑ w ∈ W, ((Sm.filter (fun H ↦ w ∈ H)).card : ℝ) * g w :=
              Finset.sum_congr rfl fun w _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, Finset.sum_div]
    calc
      (∑ w ∈ W, (((Sm.filter (fun H ↦ w ∈ H)).card : ℝ) * g w) / (m : ℝ))
          = ∑ w ∈ W, ((Sm.card : ℝ) / (k : ℝ)) * g w := Finset.sum_congr rfl fun w hw ↦ by
            have hnat := k_mul_card_fiber_mem_eq (s := s) (m := m) hW hw
            have hfeq :
                ((Finset.univ : Finset E).powersetCard s).filter
                    (fun H ↦ (H ∩ W).card = m ∧ w ∈ H) = Sm.filter (fun H ↦ w ∈ H) := by
              ext H; simp [Sm, U, and_assoc]
            rw [hfeq] at hnat
            have hident :
                (k : ℝ) * ((Sm.filter (fun H ↦ w ∈ H)).card : ℝ) = (m : ℝ) * (Sm.card : ℝ) := by
              exact_mod_cast hnat
            have hdiv_eq :
                ((Sm.filter (fun H ↦ w ∈ H)).card : ℝ) / (m : ℝ) = (Sm.card : ℝ) / (k : ℝ) := by
              rw [div_eq_div_iff hm_pos.ne' hk_pos.ne']; linarith
            rw [mul_div_right_comm, hdiv_eq]
      _ = ((Sm.card : ℝ) / (k : ℝ)) * ∑ e ∈ W, g e := (Finset.mul_sum W g _).symm
      _ = (Sm.card : ℝ) * ((∑ e ∈ W, g e) / (k : ℝ)) := by ring
  exact hdouble ▸ Finset.sum_le_sum hpointwise

/-- When `1 ≤ s ≤ Fintype.card E < k` and `0 < ε`, the average maximum of a nonnegative function
`g` over `Finset.powersetCard s Finset.univ` is at least `(1 - ε) * (∑ e : E, g e) / k`. -/
theorem avg_max_powersetCard_gt_card_ge [Fintype E] {s k : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ Fintype.card E) (hnk : Fintype.card E < k) {ε : ℝ} (hε0 : 0 < ε)
    {g : E → ℝ} (hg : ∀ e, 0 ≤ g e) :
    (1 - ε) * ((∑ e : E, g e) / (k : ℝ)) ≤
      (∑ H ∈ ((Finset.univ : Finset E).powersetCard s).attach,
          H.1.sup'
            (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp H.2).2]; exact hs1)) g) /
        (((Finset.univ : Finset E).powersetCard s).card : ℝ) := by
  classical
  set n := Fintype.card E
  set U := (Finset.univ : Finset E).powersetCard s
  have hn1 : 1 ≤ n := hs1.trans hsn
  have hbase := avg_max_powersetCard_ge hs1 hsn hn1 (Finset.card_univ (α := E)) hg
  have hfilter_all : U.filter (fun H ↦ (H ∩ Finset.univ).Nonempty) = U := by
    ext H
    simp only [U, Finset.mem_filter, Finset.inter_univ, and_iff_left_iff_imp]
    exact fun hH ↦ Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hH).2]; exact hs1)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hsn
  rw [hfilter_all, div_self hU_pos.ne', one_mul] at hbase
  have hsum_nonneg : 0 ≤ ∑ e : E, g e := Finset.sum_nonneg fun e _ ↦ hg e
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hn1.trans hnk.le)
  calc
    (1 - ε) * ((∑ e : E, g e) / (k : ℝ))
        ≤ 1 * ((∑ e : E, g e) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hsum_nonneg hk_pos.le)
    _ = (∑ e : E, g e) / (k : ℝ) := one_mul _
    _ ≤ (∑ e : E, g e) / (n : ℝ) :=
          div_le_div_of_nonneg_left hsum_nonneg hn_pos (by exact_mod_cast hnk.le)
    _ ≤ _ := hbase

end SampleSizeAndUniformSubsets

section StochasticGreedyPolicy

variable {E O : Type*}

/-! ### Algorithm 3: Adaptive stochastic worst-case greedy policy and Theorem 3 -/

/-- Unpruned deterministic decision tree executing `m` rounds of stochastic worst-case greedy
selection along a tuple `H : Fin m → Finset E` of sampled candidate subsets. -/
noncomputable def wcStochTree [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    (m : ℕ) → (Fin m → Finset E) → PartialRealization E O → DetTree E O
  | 0, _, _ => .done
  | m + 1, H, ψ =>
    if hne : (H 0).Nonempty then
      let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (H 0) hne
      .pick e (fun o ↦ wcStochTree f p m (Fin.tail H) (ψ.extend e o))
    else .done

/-- Zero-round base equation for `wcStochTree`. -/
@[simp]
theorem wcStochTree_zero [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (H : Fin 0 → Finset E)
    (ψ : PartialRealization E O) :
    wcStochTree f p 0 H ψ = .done := by
  unfold wcStochTree
  rfl

/-- Successor-round unfolding equation for `wcStochTree`. -/
theorem wcStochTree_succ [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (m : ℕ) (H : Fin (m + 1) → Finset E)
    (ψ : PartialRealization E O) :
    wcStochTree f p (m + 1) H ψ =
      if hne : (H 0).Nonempty then
        let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (H 0) hne
        .pick e (fun o ↦ wcStochTree f p m (Fin.tail H) (ψ.extend e o))
      else .done := by
  apply wcStochTree.eq_2

/-- Reduced deterministic policy formed by pruning `wcStochTree f p m H ⊥` from `⊥`. -/
noncomputable def wcStochDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (m : ℕ) (H : Fin m → Finset E) :
    DetPolicy E O :=
  ⟨(wcStochTree f p m H ⊥).prune ⊥, DetTree.isReduced_prune ⊥ (wcStochTree f p m H ⊥)⟩

/-- Definitional formula for `wcStochDet`. -/
theorem wcStochDet_def [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (m : ℕ) (H : Fin m → Finset E) :
    wcStochDet f p m H =
      ⟨(wcStochTree f p m H ⊥).prune ⊥, DetTree.isReduced_prune ⊥ (wcStochTree f p m H ⊥)⟩ := by
  unfold wcStochDet
  rfl

/-- Pruning from `⊥` preserves the set of selected items along every realization `φ`. -/
@[simp]
theorem selectedSet_wcStochDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (m : ℕ) (H : Fin m → Finset E) (φ : E → O) :
    (wcStochDet f p m H).selectedSet φ = (wcStochTree f p m H ⊥).selectedSet φ := by
  rw [wcStochDet_def, DetPolicy.selectedSet_def, DetTree.selectedSet_prune_bot]

private lemma card_selectedSet_wcStochTree_le [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (φ : E → O) :
    ∀ (m : ℕ) (H : Fin m → Finset E) (ψ : PartialRealization E O),
      ((wcStochTree f p m H ψ).selectedSet φ).card ≤ m
  | 0, _, _ => by simp
  | m + 1, H, ψ => by
    rw [wcStochTree_succ]
    by_cases hne : (H 0).Nonempty
    · simp only [hne, ↓reduceDIte, DetTree.selectedSet_pick]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (card_selectedSet_wcStochTree_le f p φ m (Fin.tail H) _) 1)
    · simp [hne]

/-- `wcStochDet f p m H` selects at most `m` items along every realization `φ`. -/
theorem card_selectedSet_wcStochDet_le [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (m : ℕ) (H : Fin m → Finset E) (φ : E → O) :
    ((wcStochDet f p m H).selectedSet φ).card ≤ m := by
  rw [selectedSet_wcStochDet]
  exact card_selectedSet_wcStochTree_le f p φ m H ⊥

/-- Prefix policy executing `t` rounds of stochastic worst-case greedy selection with sample size
`stochSampleSize (Fintype.card E) k ε` (and `AdaptivePolicy.done` when `k = 0` or
`Fintype.card E = 0`). -/
noncomputable def wcStochPrefixPolicy [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (ε : ℝ) (t : ℕ) :
    AdaptivePolicy E O :=
  if k = 0 ∨ Fintype.card E = 0 then
    AdaptivePolicy.done
  else
    ⟨(ProbabilityTheory.prodPMF
      (fun _ : Fin t ↦ uniformCardSubsetPMF E (stochSampleSize_le (Fintype.card E) k ε))).map
      (wcStochDet f p t)⟩

/-- Definitional formula for `wcStochPrefixPolicy`. -/
theorem wcStochPrefixPolicy_def [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (ε : ℝ) (t : ℕ) :
    wcStochPrefixPolicy f p k ε t =
      if k = 0 ∨ Fintype.card E = 0 then
        AdaptivePolicy.done
      else
        ⟨(ProbabilityTheory.prodPMF
          (fun _ : Fin t ↦ uniformCardSubsetPMF E (stochSampleSize_le (Fintype.card E) k ε))).map
          (wcStochDet f p t)⟩ := by
  unfold wcStochPrefixPolicy
  rfl

/-- Adaptive Stochastic Worst-case Greedy Policy: executes `k` rounds of independent uniform
subset sampling of size `stochSampleSize (Fintype.card E) k ε` via `ProbabilityTheory.prodPMF`
(and returns `AdaptivePolicy.done` when `k = 0` or `Fintype.card E = 0`). -/
noncomputable def wcStochGreedyPolicy [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (ε : ℝ) : AdaptivePolicy E O :=
  wcStochPrefixPolicy f p k ε k

/-- Definitional formula for `wcStochGreedyPolicy`. -/
theorem wcStochGreedyPolicy_def [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (ε : ℝ) :
    wcStochGreedyPolicy f p k ε =
      if k = 0 ∨ Fintype.card E = 0 then
        AdaptivePolicy.done
      else
        ⟨(ProbabilityTheory.prodPMF
          (fun _ : Fin k ↦ uniformCardSubsetPMF E (stochSampleSize_le (Fintype.card E) k ε))).map
          (wcStochDet f p k)⟩ := by
  unfold wcStochGreedyPolicy
  exact wcStochPrefixPolicy_def f p k ε k

private lemma adaptivePolicy_done_eq :
    (AdaptivePolicy.done : AdaptivePolicy E O) = AdaptivePolicy.ofDet DetPolicy.done := rfl

/-- Every `t`-round prefix policy `wcStochPrefixPolicy f p k ε t` is feasible for the cardinality
constraint `{S : Finset E | S.card ≤ t}`. -/
theorem isFeasiblePolicy_wcStochPrefixPolicy [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (ε : ℝ) (t : ℕ) :
    (wcStochPrefixPolicy f p k ε t).IsFeasiblePolicy {S : Finset E | S.card ≤ t} p := by
  rw [AdaptivePolicy.isFeasiblePolicy_iff, wcStochPrefixPolicy_def]
  split_ifs
  · intro d hd φ _
    rw [adaptivePolicy_done_eq, AdaptivePolicy.law_ofDet, PMF.mem_support_pure_iff] at hd
    subst hd
    simp
  · intro d hd φ _
    rw [PMF.mem_support_map_iff] at hd
    rcases hd with ⟨H, _, rfl⟩
    exact card_selectedSet_wcStochDet_le f p t H φ

/-- `wcStochGreedyPolicy f p k ε` is feasible for the cardinality constraint
`{S : Finset E | S.card ≤ k}`. -/
theorem isFeasiblePolicy_wcStochGreedyPolicy [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (ε : ℝ) :
    (wcStochGreedyPolicy f p k ε).IsFeasiblePolicy {S : Finset E | S.card ≤ k} p :=
  isFeasiblePolicy_wcStochPrefixPolicy f p k ε k

private lemma sum_map_toReal_mul {Ω β : Type*} [Fintype Ω] [Fintype β] (ν : PMF Ω)
    (build : Ω → β) (G : β → ℝ) :
    (∑ b : β, ((ν.map build) b).toReal * G b) = ∑ ω : Ω, (ν ω).toReal * G (build ω) := by
  classical
  have hmap : ∀ b : β,
      ((ν.map build) b).toReal = ∑ ω : Ω, if b = build ω then (ν ω).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) fun _ h ↦ False.elim (h (Finset.mem_univ _))]
    rw [ENNReal.toReal_sum fun ω _ ↦ ?_]
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      split_ifs <;> simp
    · split_ifs
      · exact ν.apply_ne_top ω
      · exact ENNReal.zero_ne_top
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp

private lemma sum_pmf_toReal_eq_one {Ω : Type*} [Fintype Ω] (ν : PMF Ω) :
    (∑ ω : Ω, (ν ω).toReal) = 1 := by
  have h1 := ν.tsum_coe
  rw [tsum_eq_sum (s := Finset.univ) fun _ h ↦ False.elim (h (Finset.mem_univ _))] at h1
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_sum fun ω _ ↦ ν.apply_ne_top ω, ENNReal.toReal_one] at h2

private lemma sum_prodPMF_snoc {α : Type*} [Fintype α] (t : ℕ) (μ : PMF α)
    (Φ : (Fin (t + 1) → α) → ℝ) :
    (∑ H : Fin (t + 1) → α,
        (ProbabilityTheory.prodPMF (fun _ : Fin (t + 1) ↦ μ) H).toReal * Φ H) =
      ∑ H_init : Fin t → α, (ProbabilityTheory.prodPMF (fun _ : Fin t ↦ μ) H_init).toReal *
        ∑ H_last : α, (μ H_last).toReal * Φ (@Fin.snoc t (fun _ ↦ α) H_init H_last) := by
  let e : (α × (Fin t → α)) ≃ (Fin (t + 1) → α) :=
    Fin.snocEquiv (fun _ : Fin (t + 1) ↦ α)
  rw [← Fintype.sum_equiv e _
    (fun H ↦ (ProbabilityTheory.prodPMF (fun _ : Fin (t + 1) ↦ μ) H).toReal * Φ H) fun _ ↦ rfl]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun H_init _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun H_last _ ↦ ?_
  have hsnoc_eq : e (H_last, H_init) = @Fin.snoc t (fun _ ↦ α) H_init H_last := rfl
  rw [hsnoc_eq]
  have hpmf :
      (ProbabilityTheory.prodPMF (fun _ : Fin (t + 1) ↦ μ)
          (@Fin.snoc t (fun _ ↦ α) H_init H_last)).toReal =
        (ProbabilityTheory.prodPMF (fun _ : Fin t ↦ μ) H_init).toReal * (μ H_last).toReal := by
    rw [ProbabilityTheory.toReal_prodPMF_apply, ProbabilityTheory.toReal_prodPMF_apply,
      Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hpmf, mul_assoc]

private lemma tail_snoc_eq {α : Type*} {t : ℕ} (H_init : Fin (t + 1) → α) (H_last : α) :
    Fin.tail (@Fin.snoc (t + 1) (fun _ ↦ α) H_init H_last) =
      @Fin.snoc t (fun _ ↦ α) (Fin.tail H_init) H_last := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [Fin.tail, Fin.succ_last]
  · simp [Fin.tail, ← Fin.castSucc_succ]

private lemma wcStochTree_snoc_selectedSet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (φ : E → O) :
    ∀ (t : ℕ) (H_init : Fin t → Finset E), (∀ i, (H_init i).Nonempty) →
      ∀ (H_last : Finset E) (hlast : H_last.Nonempty) (S : Finset E),
        let ψ := PartialRealization.ofRestrict S φ
        let S0 := S ∪ (wcStochTree f p t H_init ψ).selectedSet φ
        S ∪ (wcStochTree f p (t + 1) (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ψ).selectedSet
            φ =
          insert (argmaxScore
            (fun x ↦ worstCaseMarginal f p x (PartialRealization.ofRestrict S0 φ))
            H_last hlast) S0
  | 0, H_init, _, H_last, hlast, S => by
    dsimp only
    have h0 : (@Fin.snoc 0 (fun _ ↦ Finset E) H_init H_last) 0 = H_last :=
      @Fin.snoc_last 0 (fun _ ↦ Finset E) H_last H_init
    rw [wcStochTree_zero, DetTree.selectedSet_done, Finset.union_empty, wcStochTree_succ]
    simp only [h0, hlast, ↓reduceDIte, DetTree.selectedSet_pick, wcStochTree_zero,
      DetTree.selectedSet_done, Finset.insert_empty]
    rw [Finset.union_comm, Finset.singleton_union]
  | t + 1, H_init, hinit, H_last, hlast, S => by
    dsimp only
    have h0_eq : (@Fin.snoc (t + 1) (fun _ ↦ Finset E) H_init H_last) 0 = H_init 0 :=
      @Fin.snoc_castSucc (t + 1) (fun _ ↦ Finset E) H_last H_init 0
    have h0_ne : (H_init 0).Nonempty := hinit 0
    rw [wcStochTree_succ f p t H_init,
      wcStochTree_succ f p (t + 1) (@Fin.snoc (t + 1) (fun _ ↦ Finset E) H_init H_last)]
    simp only [h0_eq, h0_ne, ↓reduceDIte, DetTree.selectedSet_pick]
    let ψ := PartialRealization.ofRestrict S φ
    let e₀ := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (H_init 0) h0_ne
    have hext : ψ.extend e₀ (φ e₀) = PartialRealization.ofRestrict (insert e₀ S) φ :=
      PartialRealization.extend_eq_ofRestrict S φ e₀
    have htail := tail_snoc_eq H_init H_last
    have hinit' : ∀ i : Fin t, (Fin.tail H_init i).Nonempty := fun i ↦ hinit i.succ
    have hunion1 :
        S ∪ insert e₀ ((wcStochTree f p t (Fin.tail H_init) (ψ.extend e₀ (φ e₀))).selectedSet φ) =
          insert e₀ S ∪
            (wcStochTree f p t (Fin.tail H_init)
              (PartialRealization.ofRestrict (insert e₀ S) φ)).selectedSet φ := by
      rw [hext, Finset.union_insert, Finset.insert_union]
    have hunion2 :
        S ∪ insert e₀
            ((wcStochTree f p (t + 1)
              (Fin.tail (@Fin.snoc (t + 1) (fun _ ↦ Finset E) H_init H_last))
              (ψ.extend e₀ (φ e₀))).selectedSet φ) =
          insert e₀ S ∪
            (wcStochTree f p (t + 1) (@Fin.snoc t (fun _ ↦ Finset E) (Fin.tail H_init) H_last)
              (PartialRealization.ofRestrict (insert e₀ S) φ)).selectedSet φ := by
      rw [htail, hext, Finset.union_insert, Finset.insert_union]
    rw [hunion1, hunion2]
    exact wcStochTree_snoc_selectedSet f p φ t (Fin.tail H_init) hinit' H_last hlast (insert e₀ S)

private lemma sup'_eq_argmaxScore {α : Type*} (score : α → ℝ) (F : Finset α) (hF : F.Nonempty) :
    F.sup' hF score = score (argmaxScore score F hF) := by
  refine le_antisymm ?_ (Finset.le_sup' score (argmaxScore_mem score F hF))
  exact Finset.sup'_le hF score fun x hx ↦ score_le_argmaxScore score F hF hx

/-- At `t = 0`, the expected utility of `wcStochPrefixPolicy f p k ε 0` along any realization `φ`
equals `f ∅ φ`. -/
@[simp]
theorem sum_wcStochPrefixPolicy_zero [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (ε : ℝ) (φ : E → O) :
    (∑ d : DetPolicy E O,
        ((wcStochPrefixPolicy f p k ε 0).law d).toReal * f (d.selectedSet φ) φ) = f ∅ φ := by
  classical
  rw [wcStochPrefixPolicy_def]
  split_ifs
  · rw [adaptivePolicy_done_eq, AdaptivePolicy.law_ofDet]
    have hterm : ∀ d : DetPolicy E O,
        ((PMF.pure DetPolicy.done d).toReal * f (d.selectedSet φ) φ) =
          if d = DetPolicy.done then f ∅ φ else 0 := fun d ↦ by
      by_cases hd : d = DetPolicy.done
      · subst hd; simp
      · simp [PMF.pure_apply, hd]
    simp_rw [hterm]
    simp
  · rw [sum_map_toReal_mul]
    simp only [selectedSet_wcStochDet, wcStochTree_zero, DetTree.selectedSet_done,
      ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- Telescoping decomposition of the policy-averaged utility of `wcStochGreedyPolicy` into `k`
round-by-round expected increments. -/
theorem sum_prefix_step_wcStochGreedyPolicy [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (ε : ℝ) (φ : E → O) :
    (∑ d : DetPolicy E O,
        ((wcStochGreedyPolicy f p k ε).law d).toReal * f (d.selectedSet φ) φ) - f ∅ φ =
      ∑ t ∈ Finset.range k,
        ((∑ d : DetPolicy E O,
            ((wcStochPrefixPolicy f p k ε (t + 1)).law d).toReal * f (d.selectedSet φ) φ) -
          ∑ d : DetPolicy E O,
            ((wcStochPrefixPolicy f p k ε t).law d).toReal * f (d.selectedSet φ) φ) := by
  have h := Finset.sum_range_sub
    (fun t ↦ ∑ d : DetPolicy E O,
      ((wcStochPrefixPolicy f p k ε t).law d).toReal * f (d.selectedSet φ) φ) k
  rw [h, sum_wcStochPrefixPolicy_zero]
  rfl

/-- One-step expected utility gain recurrence for `wcStochPrefixPolicy`: for `1 ≤ k`,
`1 ≤ Fintype.card E`, `0 < ε < 1`, and `φ ∈ p.support`, the expected gain in round `t` is at
least `((1 - ε) / k)` times the residual gap to `worstCaseOpt`. -/
theorem wcStochPrefixPolicy_step_ge [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card E)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℕ) {φ : E → O} (hφ : φ ∈ p.support) :
    ((1 - ε) / (k : ℝ)) *
        (worstCaseOpt {S : Finset E | S.card ≤ k} f p -
          ∑ d : DetPolicy E O,
            ((wcStochPrefixPolicy f p k ε t).law d).toReal * f (d.selectedSet φ) φ) ≤
      (∑ d : DetPolicy E O,
          ((wcStochPrefixPolicy f p k ε (t + 1)).law d).toReal * f (d.selectedSet φ) φ) -
        ∑ d : DetPolicy E O,
          ((wcStochPrefixPolicy f p k ε t).law d).toReal * f (d.selectedSet φ) φ := by
  set n := Fintype.card E
  have hnot0 : ¬ (k = 0 ∨ n = 0) := by omega
  have hs1 : 1 ≤ stochSampleSize n k ε := one_le_stochSampleSize hn hk ε
  have hsn : stochSampleSize n k ε ≤ n := stochSampleSize_le n k ε
  set s := stochSampleSize n k ε
  let μ := uniformCardSubsetPMF E hsn
  let νt := ProbabilityTheory.prodPMF (fun _ : Fin t ↦ μ)
  have hlaw_t :
      (∑ d : DetPolicy E O,
          ((wcStochPrefixPolicy f p k ε t).law d).toReal * f (d.selectedSet φ) φ) =
        ∑ H_init : Fin t → Finset E,
          (νt H_init).toReal * f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ := by
    rw [wcStochPrefixPolicy_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot0 h)]
    rw [sum_map_toReal_mul]
    refine Finset.sum_congr rfl fun H_init _ ↦ ?_
    rw [selectedSet_wcStochDet]
  have hlaw_succ :
      (∑ d : DetPolicy E O,
          ((wcStochPrefixPolicy f p k ε (t + 1)).law d).toReal * f (d.selectedSet φ) φ) =
        ∑ H_init : Fin t → Finset E, (νt H_init).toReal *
          ∑ H_last : Finset E, (μ H_last).toReal *
            f ((wcStochTree f p (t + 1)
              (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ := by
    rw [wcStochPrefixPolicy_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot0 h)]
    rw [sum_map_toReal_mul]
    simp_rw [selectedSet_wcStochDet]
    exact sum_prodPMF_snoc t μ
      (fun H ↦ f ((wcStochTree f p (t + 1) H ⊥).selectedSet φ) φ)
  rw [hlaw_t, hlaw_succ]
  set opt := worstCaseOpt {S : Finset E | S.card ≤ k} f p
  have h0_mem : (∅ : Finset E) ∈ {S : Finset E | S.card ≤ k} := by simp
  obtain ⟨d_star, hfeas, hopt_eq⟩ := exists_isFeasibleDetPolicy_worstCaseOpt_eq h0_mem f p
  have hlhs_eq :
      ((1 - ε) / (k : ℝ)) *
          (opt - ∑ H_init : Fin t → Finset E,
            (νt H_init).toReal * f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ) =
        ∑ H_init : Fin t → Finset E, (νt H_init).toReal *
          (((1 - ε) / (k : ℝ)) * (opt - f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ)) := by
    have hsum1 : (∑ H_init : Fin t → Finset E, (νt H_init).toReal) = 1 :=
      sum_pmf_toReal_eq_one νt
    calc
      ((1 - ε) / (k : ℝ)) *
          (opt - ∑ H_init : Fin t → Finset E,
            (νt H_init).toReal * f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ)
          = ((1 - ε) / (k : ℝ)) *
              ((∑ H_init : Fin t → Finset E, (νt H_init).toReal) * opt -
                ∑ H_init : Fin t → Finset E, (νt H_init).toReal *
                  f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ) := by rw [hsum1, one_mul]
      _ = ((1 - ε) / (k : ℝ)) *
            ∑ H_init : Fin t → Finset E, (νt H_init).toReal *
              (opt - f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ H_init : Fin t → Finset E, (νt H_init).toReal *
            (((1 - ε) / (k : ℝ)) * (opt - f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs_eq :
      (∑ H_init : Fin t → Finset E, (νt H_init).toReal *
          ∑ H_last : Finset E, (μ H_last).toReal *
            f ((wcStochTree f p (t + 1)
              (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ) -
        (∑ H_init : Fin t → Finset E,
          (νt H_init).toReal * f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ) =
      ∑ H_init : Fin t → Finset E, (νt H_init).toReal *
        ∑ H_last : Finset E, (μ H_last).toReal *
          (f ((wcStochTree f p (t + 1)
              (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ -
            f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ) := by
    have hsum_μ : (∑ H_last : Finset E, (μ H_last).toReal) = 1 := sum_pmf_toReal_eq_one μ
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H_init _ ↦ ?_
    calc
      (νt H_init).toReal *
          (∑ H_last : Finset E, (μ H_last).toReal *
            f ((wcStochTree f p (t + 1)
              (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ) -
        (νt H_init).toReal * f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ
          = (νt H_init).toReal *
              ((∑ H_last : Finset E, (μ H_last).toReal *
                  f ((wcStochTree f p (t + 1)
                    (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ) -
                (∑ H_last : Finset E, (μ H_last).toReal) *
                  f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ) := by
            rw [hsum_μ, one_mul]; ring
      _ = (νt H_init).toReal *
            ∑ H_last : Finset E, (μ H_last).toReal *
              (f ((wcStochTree f p (t + 1)
                  (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ -
                f ((wcStochTree f p t H_init ⊥).selectedSet φ) φ) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs_eq, hrhs_eq]
  refine Finset.sum_le_sum fun H_init _ ↦ ?_
  by_cases hsupp : H_init ∈ νt.support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hinit_ne : ∀ i : Fin t, (H_init i).Nonempty := fun i ↦ by
      rw [PMF.mem_support_iff, ProbabilityTheory.prodPMF_apply] at hsupp
      have hi_ne : μ (H_init i) ≠ 0 := fun hz ↦
        hsupp (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      have hmem : H_init i ∈ (Finset.univ : Finset E).powersetCard s :=
        (mem_support_uniformCardSubsetPMF_iff hsn).mp ((PMF.mem_support_iff _ _).mpr hi_ne)
      exact Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hmem).2]; exact hs1)
    let S0 := (wcStochTree f p t H_init ⊥).selectedSet φ
    let ψ0 := PartialRealization.ofRestrict S0 φ
    have hc0 : ψ0.ConsistentWith φ := PartialRealization.ofRestrict_consistentWith_self S0 φ
    have hpos0 : 0 < probConsistent p ψ0 := probConsistent_pos_iff.mpr ⟨φ, hφ, hc0⟩
    let g : E → ℝ := fun x ↦ worstCaseMarginal f p x ψ0
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ hwm.worstCaseMarginal_nonneg hpos0 x
    set U := (Finset.univ : Finset E).powersetCard s
    have havg_le :
        (∑ H ∈ U.attach,
            H.1.sup' (Finset.card_pos.mp
              (by rw [(Finset.mem_powersetCard.mp H.2).2]; exact hs1)) g) /
          (U.card : ℝ) ≤
        ∑ H_last : Finset E, (μ H_last).toReal *
          (f ((wcStochTree f p (t + 1)
              (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ -
            f S0 φ) := by
      have hsum_U :
          (∑ H_last : Finset E, (μ H_last).toReal *
              (f ((wcStochTree f p (t + 1)
                  (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ -
                f S0 φ)) =
            (∑ H ∈ U.attach,
              (f ((wcStochTree f p (t + 1)
                  (@Fin.snoc t (fun _ ↦ Finset E) H_init H.1) ⊥).selectedSet φ) φ -
                f S0 φ)) / (U.card : ℝ) := by
        simp_rw [μ, toReal_uniformCardSubsetPMF hsn]
        have hite : ∀ H_last : Finset E,
            (if H_last ∈ U then (U.card : ℝ)⁻¹ else 0) *
                (f ((wcStochTree f p (t + 1)
                    (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ -
                  f S0 φ) =
              if H_last ∈ U then
                (U.card : ℝ)⁻¹ *
                  (f ((wcStochTree f p (t + 1)
                      (@Fin.snoc t (fun _ ↦ Finset E) H_init H_last) ⊥).selectedSet φ) φ -
                    f S0 φ)
              else 0 := fun _ ↦ by split_ifs <;> ring
        rw [Finset.sum_congr rfl fun H_last _ ↦ hite H_last, ← Finset.sum_filter]
        have hfu : Finset.univ.filter (fun H_last ↦ H_last ∈ U) = U := by
          ext x
          rw [Finset.mem_filter]
          exact and_iff_right (Finset.mem_univ x)
        rw [hfu, ← Finset.mul_sum, ← Finset.sum_attach]
        ring
      rw [hsum_U]
      have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
        rw [Nat.cast_pos, Finset.card_powersetCard, Finset.card_univ]
        exact Nat.choose_pos hsn
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ ↦ ?_) hU_pos.le
      have hne_H : H.1.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp H.2).2]; exact hs1)
      have hbot : (⊥ : PartialRealization E O) = PartialRealization.ofRestrict ∅ φ :=
        (PartialRealization.ofRestrict_empty φ).symm
      have hsnoc_sel :=
        wcStochTree_snoc_selectedSet f p φ t H_init hinit_ne H.1 hne_H ∅
      dsimp only at hsnoc_sel
      rw [← hbot, Finset.empty_union, Finset.empty_union] at hsnoc_sel
      change (wcStochTree f p (t + 1)
          (@Fin.snoc t (fun _ ↦ Finset E) H_init H.1) ⊥).selectedSet φ =
        insert (argmaxScore g H.1 hne_H) S0 at hsnoc_sel
      rw [hsnoc_sel, sup'_eq_argmaxScore g H.1 hne_H]
      let eH := argmaxScore g H.1 hne_H
      have ho : φ eH ∈ condOutcomes p eH ψ0 := mem_condOutcomes_iff.mpr ⟨φ, hφ, hc0, rfl⟩
      have hle := worstCaseMarginal_le_of_mem_condOutcomes f ho
      have hext : ψ0.extend eH (φ eH) = PartialRealization.ofRestrict (insert eH S0) φ :=
        PartialRealization.extend_eq_ofRestrict S0 φ eH
      rw [PartialRealization.dom_ofRestrict, hext, hmd.condUtility_ofRestrict (insert eH S0) hφ,
        hmd.condUtility_ofRestrict S0 hφ] at hle
      exact hle
    obtain ⟨φ_star, hφs, _, hbound⟩ :=
      exists_selectedSet_detWorstCaseUtility_sub_le hwm hws hmd hφ hc0 d_star
    rw [PartialRealization.dom_ofRestrict, hopt_eq] at hbound
    have hcard_star : (d_star.selectedSet φ_star).card ≤ k :=
      (isFeasibleDetPolicy_iff.mp hfeas) φ_star hφs
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1sub_nonneg : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
    by_cases hkn : k ≤ n
    · obtain ⟨W, hsubW, hWcard⟩ := Finset.exists_superset_card_eq hcard_star hkn
      have hsum_W : ∑ x ∈ d_star.selectedSet φ_star, g x ≤ ∑ x ∈ W, g x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubW fun x _ _ ↦ hg_nonneg x
      have hW_nonneg : 0 ≤ (∑ x ∈ W, g x) / (k : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun x _ ↦ hg_nonneg x) hk_pos.le
      have hhit := hitting_prob_ge_one_sub_eps hk hkn hε0 hWcard
      have hsym := avg_max_powersetCard_ge hs1 hsn hk hWcard hg_nonneg
      calc
        ((1 - ε) / (k : ℝ)) * (opt - f S0 φ)
            ≤ ((1 - ε) / (k : ℝ)) * ∑ x ∈ W, g x :=
              mul_le_mul_of_nonneg_left (hbound.trans hsum_W) (div_nonneg h1sub_nonneg hk_pos.le)
        _ = (1 - ε) * ((∑ x ∈ W, g x) / (k : ℝ)) := by ring
        _ ≤ (((U.filter (fun H ↦ (H ∩ W).Nonempty)).card : ℝ) / (U.card : ℝ)) *
              ((∑ x ∈ W, g x) / (k : ℝ)) := mul_le_mul_of_nonneg_right hhit hW_nonneg
        _ ≤ (∑ H ∈ U.attach,
              H.1.sup' (Finset.card_pos.mp
                (by rw [(Finset.mem_powersetCard.mp H.2).2]; exact hs1)) g) /
              (U.card : ℝ) := hsym
        _ ≤ _ := havg_le
    · have hnk : n < k := lt_of_not_ge hkn
      have hsum_univ : ∑ x ∈ d_star.selectedSet φ_star, g x ≤ ∑ x : E, g x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hg_nonneg x
      have hgt := avg_max_powersetCard_gt_card_ge hs1 hsn hnk hε0 hg_nonneg
      calc
        ((1 - ε) / (k : ℝ)) * (opt - f S0 φ)
            ≤ ((1 - ε) / (k : ℝ)) * ∑ x : E, g x :=
              mul_le_mul_of_nonneg_left (hbound.trans hsum_univ)
                (div_nonneg h1sub_nonneg hk_pos.le)
        _ = (1 - ε) * ((∑ x : E, g x) / (k : ℝ)) := by ring
        _ ≤ (∑ H ∈ U.attach,
              H.1.sup' (Finset.card_pos.mp
                (by rw [(Finset.mem_powersetCard.mp H.2).2]; exact hs1)) g) /
              (U.card : ℝ) := hgt
        _ ≤ _ := havg_le
  · have hz : (νt H_init).toReal = 0 := by
      have h0 : νt H_init = 0 := not_not.mp fun hne ↦ hsupp ((PMF.mem_support_iff _ _).mpr hne)
      simp [h0]
    simp [hz]

/-- Exponential approximation bound (`1 - exp (-(1 - ε))`) for `wcStochGreedyPolicy` when `1 ≤ k`,
`1 ≤ Fintype.card E`, and `0 < ε < 1`. -/
theorem one_sub_exp_mul_worstCaseOpt_le_wcStochGreedyPolicy [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card E) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - Real.exp (-(1 - ε))) * worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      worstCaseUtility f p (wcStochGreedyPolicy f p k ε) := by
  let opt := worstCaseOpt {S : Finset E | S.card ≤ k} f p
  have h0_mem : (∅ : Finset E) ∈ {S : Finset E | S.card ≤ k} := by simp
  have hopt_nonneg : 0 ≤ opt := worstCaseOpt_nonneg h0_mem hf0 p
  let α : ℝ := (1 - ε) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1_sub_α_nonneg : 0 ≤ 1 - α := by
    dsimp only [α]
    rw [sub_nonneg, div_le_one hk_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  refine le_worstCaseUtility_iff.mpr fun φ hφ ↦ ?_
  let E_round : ℕ → ℝ := fun t ↦
    ∑ d : DetPolicy E O,
      ((wcStochPrefixPolicy f p k ε t).law d).toReal * f (d.selectedSet φ) φ
  have hrec : ∀ t : ℕ, opt - E_round t ≤ (1 - α) ^ t * opt := by
    intro t
    induction t with
    | zero =>
      dsimp only [E_round]
      rw [sum_wcStochPrefixPolicy_zero, pow_zero, one_mul]
      exact sub_le_self opt (hf0 ∅ φ)
    | succ t ih =>
      have hstep := wcStochPrefixPolicy_step_ge hwm hws hmd hk hn hε0 hε1 t hφ
      have hlin : opt - E_round (t + 1) ≤ (1 - α) * (opt - E_round t) := by
        dsimp only [opt, α, E_round] at hstep ⊢
        linarith
      calc
        opt - E_round (t + 1) ≤ (1 - α) * (opt - E_round t) := hlin
        _ ≤ (1 - α) * ((1 - α) ^ t * opt) := mul_le_mul_of_nonneg_left ih h1_sub_α_nonneg
        _ = (1 - α) ^ (t + 1) * opt := by rw [pow_succ']; ring
  have hexp_one : 1 - α ≤ Real.exp (-α) := by
    have h := Real.add_one_le_exp (-α)
    linarith
  have hexp_pow : (1 - α) ^ k ≤ Real.exp (-(1 - ε)) := by
    calc
      (1 - α) ^ k ≤ (Real.exp (-α)) ^ k := pow_le_pow_left₀ h1_sub_α_nonneg hexp_one k
      _ = Real.exp ((k : ℝ) * (-α)) := (Real.exp_nat_mul (-α) k).symm
      _ = Real.exp (-(1 - ε)) := by
        congr 1
        dsimp only [α]
        field_simp [hk_pos.ne']
  have hgap : opt - E_round k ≤ Real.exp (-(1 - ε)) * opt :=
    (hrec k).trans (mul_le_mul_of_nonneg_right hexp_pow hopt_nonneg)
  change (1 - Real.exp (-(1 - ε))) * opt ≤ E_round k
  linarith

/-- Under worst-case monotonicity, worst-case submodularity, and minimal dependency,
`wcStochGreedyPolicy f p k ε` achieves expected worst-case utility at least
`(1 - e⁻¹ - ε) * worstCaseOpt {S | S.card ≤ k} f p` for every `k : ℕ` and `0 < ε`. -/
theorem worstCaseUtility_wcStochGreedyPolicy_ge [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (1 - (Real.exp 1)⁻¹ - ε) * worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      worstCaseUtility f p (wcStochGreedyPolicy f p k ε) := by
  let opt := worstCaseOpt {S : Finset E | S.card ≤ k} f p
  have h0_mem : (∅ : Finset E) ∈ {S : Finset E | S.card ≤ k} := by simp
  have hopt_nonneg : 0 ≤ opt := worstCaseOpt_nonneg h0_mem hf0 p
  by_cases hε1 : ε < 1
  · by_cases hdeg : k = 0 ∨ Fintype.card E = 0
    · have hpol : wcStochGreedyPolicy f p k ε = AdaptivePolicy.ofDet DetPolicy.done := by
        rw [wcStochGreedyPolicy_def, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hdeg),
          adaptivePolicy_done_eq]
      have hopt_le : opt ≤ worstCaseUtility f p (wcStochGreedyPolicy f p k ε) := by
        rw [hpol, worstCaseUtility_ofDet]
        refine worstCaseOpt_le_of_forall h0_mem fun d hfeas ↦ ?_
        refine le_detWorstCaseUtility_iff.mpr fun φ hφ ↦ ?_
        have hcard0 : (d.selectedSet φ).card ≤ 0 := by
          rcases hdeg with rfl | hn0
          · exact (isFeasibleDetPolicy_iff.mp hfeas) φ hφ
          · exact hn0 ▸ Finset.card_le_univ (d.selectedSet φ)
        have hsel : d.selectedSet φ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
        rw [DetPolicy.selectedSet_done, ← hsel]
        exact detWorstCaseUtility_le f d hφ
      have hcoeff : 1 - (Real.exp 1)⁻¹ - ε ≤ 1 := by
        have hexp_nn : 0 ≤ (Real.exp 1)⁻¹ := by positivity
        linarith
      exact (mul_le_mul_of_nonneg_right hcoeff hopt_nonneg).trans ((one_mul opt).trans_le hopt_le)
    · have hk1 : 1 ≤ k := by omega
      have hn1 : 1 ≤ Fintype.card E := by omega
      have hexp_bound :=
        one_sub_exp_mul_worstCaseOpt_le_wcStochGreedyPolicy hf0 hwm hws hmd hk1 hn1 hε hε1
      have hconv : Real.exp (-(1 - ε)) ≤ (Real.exp 1)⁻¹ + ε := by
        have hc := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
          (sub_nonneg.mpr hε1.le) hε.le (sub_add_cancel 1 ε)
        simp only [smul_eq_mul, mul_neg_one, mul_zero, add_zero, Real.exp_neg 1, Real.exp_zero,
          mul_one] at hc
        have hε_inv : 0 ≤ ε * (Real.exp 1)⁻¹ := by positivity
        linarith
      have hcoeff : 1 - (Real.exp 1)⁻¹ - ε ≤ 1 - Real.exp (-(1 - ε)) := by linarith
      exact (mul_le_mul_of_nonneg_right hcoeff hopt_nonneg).trans hexp_bound
  · have hε_ge1 : 1 ≤ ε := le_of_not_gt hε1
    have hcoeff_nonpos : 1 - (Real.exp 1)⁻¹ - ε ≤ 0 := by
      have hexp_nn : 0 ≤ (Real.exp 1)⁻¹ := by positivity
      linarith
    have hlhs_nonpos : (1 - (Real.exp 1)⁻¹ - ε) * opt ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hopt_nonneg
    exact hlhs_nonpos.trans (worstCaseUtility_nonneg hf0 p (wcStochGreedyPolicy f p k ε))

end StochasticGreedyPolicy

section OracleComplexity

variable {E : Type*}

/-! ### Marginal-oracle evaluation complexity bound -/

/-- Total number of worst-case marginal utility evaluations `k * stochSampleSize n k ε` performed
across all `k` rounds of `wcStochGreedyPolicy`. -/
noncomputable def stochOracleCalls (n k : ℕ) (ε : ℝ) : ℕ :=
  k * stochSampleSize n k ε

/-- Definitional formula for `stochOracleCalls`. -/
theorem stochOracleCalls_def (n k : ℕ) (ε : ℝ) :
    stochOracleCalls n k ε = k * stochSampleSize n k ε := by
  unfold stochOracleCalls
  rfl

/-- Every sample trajectory `H` in the support of the `k`-round uniform sample distribution
evaluates `worstCaseMarginal` on subsets totaling `stochOracleCalls (Fintype.card E) k ε`
elements. -/
theorem sum_card_samples_eq_stochOracleCalls [Fintype E] (k : ℕ) (ε : ℝ) {H : Fin k → Finset E}
    (hH : H ∈ (ProbabilityTheory.prodPMF (fun _ : Fin k ↦
      uniformCardSubsetPMF E (stochSampleSize_le (Fintype.card E) k ε))).support) :
    (∑ i : Fin k, (H i).card) = stochOracleCalls (Fintype.card E) k ε := by
  rw [stochOracleCalls_def]
  have hcard : ∀ i : Fin k, (H i).card = stochSampleSize (Fintype.card E) k ε := fun i ↦ by
    rw [PMF.mem_support_iff, ProbabilityTheory.prodPMF_apply] at hH
    have hi_ne :
        uniformCardSubsetPMF E (stochSampleSize_le (Fintype.card E) k ε) (H i) ≠ 0 :=
      fun hz ↦ hH (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    have hmem := (mem_support_uniformCardSubsetPMF_iff
      (stochSampleSize_le (Fintype.card E) k ε)).mp ((PMF.mem_support_iff _ _).mpr hi_ne)
    exact (Finset.mem_powersetCard.mp hmem).2
  simp [hcard, Finset.sum_const]

/-- Linear-in-`n` and `k`-independent upper bound on `stochOracleCalls`: for `1 ≤ k ≤ n` and
`0 < ε < 1`, the total number of marginal evaluations is at most `n * log(1 / ε) + n`. -/
theorem stochOracleCalls_le [Fintype E] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card E)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (stochOracleCalls (Fintype.card E) k ε : ℝ) ≤
      (Fintype.card E : ℝ) * Real.log (1 / ε) + (Fintype.card E : ℝ) := by
  set n := Fintype.card E
  have hn1 : 1 ≤ n := hk.trans hkn
  have hnot0 : ¬ (k = 0 ∨ n = 0) := by omega
  rw [stochOracleCalls_def, Nat.cast_mul, stochSampleSize_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hnot0 h)]
  set x : ℝ := ((n : ℝ) / (k : ℝ)) * Real.log (1 / ε)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiv_gt1 : 1 < 1 / ε := one_lt_one_div hε0 hε1
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos hdiv_gt1
  have hx_pos : 0 < x := mul_pos (div_pos hn_pos hk_pos) hlog_pos
  have hceil_ge1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx_pos)
  have hsample_le : min n (max 1 ⌈x⌉₊) ≤ ⌈x⌉₊ := by
    rw [max_eq_right hceil_ge1]
    exact min_le_right n ⌈x⌉₊
  have hceil_le : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  calc
    (k : ℝ) * ((min n (max 1 ⌈x⌉₊) : ℕ) : ℝ)
        ≤ (k : ℝ) * (⌈x⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hsample_le) hk_pos.le
    _ ≤ (k : ℝ) * (x + 1) := mul_le_mul_of_nonneg_left hceil_le hk_pos.le
    _ = (n : ℝ) * Real.log (1 / ε) + (k : ℝ) := by
          dsimp only [x]
          field_simp [hk_pos.ne']
    _ ≤ (n : ℝ) * Real.log (1 / ε) + (n : ℝ) := by linarith

end OracleComplexity

end Papers.arxiv_2107_11333
