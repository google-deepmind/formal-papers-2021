module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haewon Jeong, Hao Wang, Flavio P. Calmon,
   "Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing
   Values", arXiv:2109.10431 (v2), https://arxiv.org/abs/2109.10431. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10431.MIPCorrectness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completeness and Exact Objective Representability of the Repaired MILP

This module proves completeness and exact objective representability of the repaired Mixed Integer
Linear Program in `MIPFormulation.lean` across all four group fairness metrics in `FairnessMetric`,
complementing the soundness theorems in `MIPCorrectness.lean` and corresponding to Section 4.1
(`\eqref{eq:objective}`) and Appendix B (`optimization.tex`) of Jeong, Wang, and Calmon
(`arXiv:2109.10431v2`), verified under standard Lean axioms:

- **Canonical MILP assignment synthesis** (`mipAssignmentOfMIATree`,
  `toMIATree_mipAssignmentOfMIATree`): constructs the explicit `MIPAssignment` encoding any
  `MIATree d` on a dataset `D : Dataset n d` and proves that `MIPAssignment.toMIATree` recovers the
  original tree.
- **Core and fairness constraint feasibility** (`branch_constraints_mipAssignmentOfMIATree`,
  `majority_and_loss_mipAssignmentOfMIATree`, `exactFairness_mipAssignmentOfMIATree`,
  `AccuracyFairnessConstraints.mono_eps`): verifies all repaired core constraints and exact fairness
  constraints for sufficiently large big-M and sufficiently small $\varepsilon > 0$.
- **MILP completeness and exact objective theorem** (`exists_mipAssignment_of_miaTree`,
  `exists_nondegenerate_mia_completeness_witness`): every majority-labeled `MIATree` admits
  thresholds $M_0 > 0$ and $\varepsilon_0 > 0$ such that for all $M \ge M_0$ and
  $\varepsilon \in (0, \varepsilon_0]$, `mipAssignmentOfMIATree` is feasible and attains exact
  equality with `fairMIPObjective`, witnessed jointly across all four fairness metrics on a
  4-sample incomplete dataset with genuine missing features.

## Main declarations

- `Papers.arxiv_2109_10431.AccuracyFairnessConstraints.mono_eps`: monotonicity of accuracy
  fairness constraints in the upper-bound tolerance $\varepsilon$.
- `Papers.arxiv_2109_10431.mipAssignmentOfMIATree`,
  `Papers.arxiv_2109_10431.toMIATree_mipAssignmentOfMIATree`: canonical MILP encoding of an
  `MIATree`.
- `Papers.arxiv_2109_10431.exists_mipAssignment_of_miaTree`: MILP completeness and exact
  objective representability across all four metrics in `FairnessMetric`.
- `Papers.arxiv_2109_10431.exists_nondegenerate_mia_completeness_witness`: concrete
  non-degenerate incomplete-dataset witness jointly inhabiting `HasPosMetricDenoms`,
  `MIATree.IsMajorityLabeled`, and repaired MILP feasibility across all four metrics.

## Source correspondence

Corresponds to `main.tex` (`\eqref{eq:objective}`, lines 587–601)
and `optimization.tex` (Appendix B, Program 1, lines 9–127).

## Formalization Notes

See `MIPFormulation.lean` and `README.md#formalization-notes` for the two statement repairs in
Program 1.
-/

public section

namespace Papers.arxiv_2109_10431

open BinaryDecisionTree

section RepairedCompleteness

variable {n d treeDepth : ℕ}

/-- Monotonicity of `AccuracyFairnessConstraints` with respect to the upper-bound tolerance
$\varepsilon$: exact leaf fairness bounds ($\varepsilon_1 \le \varepsilon_2$) imply the relaxed
bounds. -/
theorem AccuracyFairnessConstraints.mono_eps {M ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hAcc : AccuracyFairnessConstraints M ε₁ D A) :
    AccuracyFairnessConstraints M ε₂ D A := by
  obtain ⟨hleaf, hge1, hge2⟩ := hAcc
  refine ⟨fun l hl ↦ ?_, hge1, hge2⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hleaf l hl
  exact ⟨h1, by linarith, h3, by linarith, h5, by linarith, h7, by linarith⟩

private lemma exists_pos_upper_bound {α : Type*} (s : Finset α) (g : α → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a ∈ s, |g a| ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s _ ih =>
    obtain ⟨B, hB, hbound⟩ := ih
    refine ⟨max B (|g a| + 1), lt_of_lt_of_le hB (le_max_left _ _), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact (lt_add_one |g x|).le.trans (le_max_right _ _)
    · exact (hbound x hxs).trans (le_max_left _ _)

private lemma exists_pos_gap_lower_bound {α : Type*} (s : Finset α) (g : α → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a ∈ s, 0 < g a → ε₀ ≤ g a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ε₁, hε₁, hbound⟩ := ih
    by_cases hga : 0 < g a
    · refine ⟨min ε₁ (g a), lt_min hε₁ hga, fun x hx hgx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound x hxs hgx)
    · refine ⟨ε₁, hε₁, fun x hx hgx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact absurd hgx hga
      · exact hbound x hxs hgx

private lemma sum_weighted_z_bounds {w : Fin n → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1) (z : Fin n → Fin 2) :
    0 ≤ ∑ i : Fin n, w i * ((z i : ℕ) : ℝ) ∧
      ∑ i : Fin n, w i * ((z i : ℕ) : ℝ) ≤ (n : ℝ) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).1 (Nat.cast_nonneg _), ?_⟩
  calc ∑ i : Fin n, w i * ((z i : ℕ) : ℝ)
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hz : ((z i : ℕ) : ℝ) ≤ 1 := by
          rcases fin_two_eq_zero_or_one (z i) with hz0 | hz1
          · simp [hz0]
          · simp [hz1]
        nlinarith [(hw i).1, (hw i).2, Nat.cast_nonneg (α := ℝ) (z i : ℕ)]
    _ = (n : ℝ) := by simp

private lemma leaf_bigM_exact_satisfies {S_pos S_neg M : ℝ} (u : Fin 2)
    (hpos : 0 ≤ S_pos ∧ S_pos ≤ M) (hneg : 0 ≤ S_neg ∧ S_neg ≤ M) :
    let f := if u = 1 then S_pos else S_neg
    (S_pos - M * (1 - ((u : ℕ) : ℝ)) ≤ f) ∧
      (f ≤ S_pos + M * (1 - ((u : ℕ) : ℝ)) + 0) ∧
      (S_neg - M * ((u : ℕ) : ℝ) ≤ f) ∧
      (f ≤ S_neg + M * ((u : ℕ) : ℝ) + 0) := by
  dsimp only
  rcases fin_two_eq_zero_or_one u with rfl | rfl
  · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, Fin.val_zero, Nat.cast_zero, sub_zero,
      mul_one, mul_zero, add_zero]
    exact ⟨by linarith, by linarith, le_rfl, le_rfl⟩
  · simp only [Fin.isValue, ↓reduceIte, Fin.val_one, Nat.cast_one, sub_self, mul_zero, sub_zero,
      add_zero, mul_one]
    exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩

private lemma fin2_factor_bounds (b : Fin 2) :
    (0 ≤ ((b : ℕ) : ℝ) ∧ ((b : ℕ) : ℝ) ≤ 1) ∧
      (0 ≤ 1 - ((b : ℕ) : ℝ) ∧ 1 - ((b : ℕ) : ℝ) ≤ 1) := by
  rcases fin_two_eq_zero_or_one b with rfl | rfl <;> norm_num

private lemma w1_and_bounds (m b : Fin 2) [Decidable (m = 0 ∧ b = 1)] :
    let w1 : Fin 2 := if m = 0 ∧ b = 1 then 1 else 0
    ((1 - ((m : ℕ) : ℝ)) + ((b : ℕ) : ℝ) ≤ ((w1 : ℕ) : ℝ) + 1) ∧
      (((w1 : ℕ) : ℝ) ≤ 1 - ((m : ℕ) : ℝ) ∧ ((w1 : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ)) := by
  dsimp only
  rcases fin_two_eq_zero_or_one m with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one b with rfl | rfl <;> norm_num

private lemma w2_and_bounds (m b : Fin 2) [Decidable (m = 1 ∧ b = 1)] :
    let w2 : Fin 2 := if m = 1 ∧ b = 1 then 1 else 0
    (((m : ℕ) : ℝ) + ((b : ℕ) : ℝ) ≤ ((w2 : ℕ) : ℝ) + 1) ∧
      (((w2 : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) ∧ ((w2 : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ)) := by
  dsimp only
  rcases fin_two_eq_zero_or_one m with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one b with rfl | rfl <;> norm_num

private noncomputable def leafFairChoice (metric : FairnessMetric) (g : Fin 2)
    (D : Dataset n d) (T : MIATree d) (l : ℕ) : ℝ :=
  let zVal : Fin n → ℝ := fun i ↦
    if T.routedLeaf (D.toIncompleteSample i) = l then 1 else 0
  let sFac : Fin n → ℝ := fun i ↦
    if g = 0 then 1 - ((D.s i : ℕ) : ℝ) else ((D.s i : ℕ) : ℝ)
  match metric with
  | .accuracyDiff =>
      if T.leafLabel l = 1 then
        ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * sFac i * zVal i
      else
        ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * sFac i * zVal i
  | .fprDiff | .equalizedOdds =>
      if T.leafLabel l = 1 then
        ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * sFac i * zVal i
      else 0
  | .fnrDiff =>
      if T.leafLabel l = 1 then 0
      else ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * sFac i * zVal i

private noncomputable def wnmOfMIATree (D : Dataset n d) (T : MIATree d)
    (i : Fin n) (v : ℕ) : Fin 2 := by
  classical
  exact if (1 - ((D.m i (T.feature v) : ℕ) : ℝ)) * D.x i (T.feature v) ≤ T.threshold v
    then 1 else 0

private lemma wnmOfMIATree_eq_one_iff (D : Dataset n d) (T : MIATree d) (i : Fin n) (v : ℕ) :
    wnmOfMIATree D T i v = 1 ↔
      (1 - ((D.m i (T.feature v) : ℕ) : ℝ)) * D.x i (T.feature v) ≤ T.threshold v := by
  classical
  simp [wnmOfMIATree]

/-- Canonical MILP variable assignment encoding `T : MIATree d` on dataset `D : Dataset n d` for a
chosen `FairnessMetric`. -/
noncomputable def mipAssignmentOfMIATree (metric : FairnessMetric)
    (D : Dataset n d) (T : MIATree d) : MIPAssignment n d T.depth where
  p v := oneHotVec (T.feature v)
  q := T.threshold
  c v := if T.missingLeft v then 1 else 0
  u := T.leafLabel
  w i v := if T.branchLeft v (D.toIncompleteSample i) then 1 else 0
  w1 i v := if D.m i (T.feature v) = 0 ∧ wnmOfMIATree D T i v = 1 then 1 else 0
  w2 i v := if D.m i (T.feature v) = 1 ∧ (if T.missingLeft v then (1 : Fin 2) else 0) = 1
    then 1 else 0
  wnm := wnmOfMIATree D T
  z i l := if T.routedLeaf (D.toIncompleteSample i) = l then 1 else 0
  loss l := ∑ i : Fin n, zeroOneLoss (T.leafLabel l) (D.y i) *
    (((if T.routedLeaf (D.toIncompleteSample i) = l then (1 : Fin 2) else 0 : Fin 2) : ℕ) : ℝ)
  f0 := leafFairChoice metric 0 D T
  f1 := leafFairChoice metric 1 D T
  lFair := empFairnessReg metric D.toIncompleteDataset T.predict

@[simp]
lemma mipAssignmentOfMIATree_lFair (metric : FairnessMetric) (D : Dataset n d) (T : MIATree d) :
    (mipAssignmentOfMIATree metric D T).lFair =
      empFairnessReg metric D.toIncompleteDataset T.predict := by
  rfl

/-- Extracting the `MIATree` from `mipAssignmentOfMIATree` recovers `T` identically when $d > 0$. -/
theorem toMIATree_mipAssignmentOfMIATree (hd : 0 < d) (metric : FairnessMetric)
    (D : Dataset n d) (T : MIATree d) :
    (mipAssignmentOfMIATree metric D T).toMIATree hd = T := by
  refine MIATree.ext
    (by simp)
    (funext fun v ↦ by
      rw [MIPAssignment.toMIATree_feature]
      exact oneHotFeature_eq_of_eq_one hd (isOneHotVec_oneHotVec (T.feature v)) (by simp))
    (by simp [mipAssignmentOfMIATree])
    (funext fun v ↦ by
      rw [MIPAssignment.toMIATree_missingLeft]
      dsimp only [mipAssignmentOfMIATree]
      by_cases hb : T.missingLeft v = true <;> simp [hb])
    (by simp [mipAssignmentOfMIATree])

private lemma z_real_mipAssignmentOfMIATree (metric : FairnessMetric)
    (D : Dataset n d) (T : MIATree d) (i : Fin n) (l : ℕ) :
    (((mipAssignmentOfMIATree metric D T).z i l : ℕ) : ℝ) =
      if T.routedLeaf (D.toIncompleteSample i) = l then 1 else 0 := by
  simp only [mipAssignmentOfMIATree]
  split_ifs <;> simp

private lemma branch_constraints_mipAssignmentOfMIATree (hd : 0 < d) (metric : FairnessMetric)
    (D : Dataset n d) (T : MIATree d) {M ε : ℝ}
    (hB : ∀ i : Fin n, ∀ v ∈ branchNodes T.depth,
      |T.threshold v - (1 - ((D.m i (T.feature v) : ℕ) : ℝ)) * D.x i (T.feature v)| ≤ M)
    (hGap : ∀ i : Fin n, ∀ v ∈ branchNodes T.depth,
      0 < (1 - ((D.m i (T.feature v) : ℕ) : ℝ)) * D.x i (T.feature v) - T.threshold v →
        ε ≤ (1 - ((D.m i (T.feature v) : ℕ) : ℝ)) * D.x i (T.feature v) - T.threshold v) :
    let A := mipAssignmentOfMIATree metric D T
    OneHotConstraints A ∧
      BranchAuxConstraints M ε D A ∧
      RepairedBranchOrConstraint A ∧
      LeafRoutingConstraints A := by
  classical
  dsimp only
  let A := mipAssignmentOfMIATree metric D T
  have hp_oneHot : ∀ v : ℕ, IsOneHotVec (A.p v) := fun v ↦ isOneHotVec_oneHotVec (T.feature v)
  have hfeat_eq : ∀ v : ℕ, oneHotFeature hd (A.p v) = T.feature v := fun v ↦
    oneHotFeature_eq_of_eq_one hd (hp_oneHot v) (by dsimp [A, mipAssignmentOfMIATree]; simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun v _ ↦ hp_oneHot v, fun i ↦ ?_⟩
    rw [Finset.sum_eq_single (T.routedLeaf (D.toIncompleteSample i))]
    · simp [z_real_mipAssignmentOfMIATree]
    · intro l _ hne
      rw [z_real_mipAssignmentOfMIATree]
      split_ifs with heq
      · exact absurd heq.symm hne
      · rfl
    · intro habs
      exact absurd (T.routedLeaf_mem_leafNodes (D.toIncompleteSample i)) habs
  · intro i v hv
    have hmask : maskedFeatureVal D A i v =
        (1 - ((D.m i (T.feature v) : ℕ) : ℝ)) * D.x i (T.feature v) := by
      rw [maskedFeatureVal_def, sum_mul_of_isOneHotVec hd (hp_oneHot v), hfeat_eq]
    have hmiss : selectedMissing D A i v = ((D.m i (T.feature v) : ℕ) : ℝ) := by
      rw [selectedMissing_def, sum_mul_of_isOneHotVec hd (hp_oneHot v), hfeat_eq]
    obtain ⟨hdiff_lb, hdiff_ub⟩ := abs_le.mp (hB i v hv)
    rw [hmask, hmiss]
    refine ⟨?_, ?_, (w1_and_bounds (D.m i (T.feature v)) (A.wnm i v)).1,
      (w1_and_bounds (D.m i (T.feature v)) (A.wnm i v)).2,
      w2_and_bounds (D.m i (T.feature v)) (A.c v)⟩
    · simp only [mipAssignmentOfMIATree, wnmOfMIATree]
      split_ifs with hle
      · simp only [Fin.val_one, Nat.cast_one, mul_one, sub_self, mul_zero, sub_zero]
        exact hdiff_ub
      · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, mul_one, zero_sub]
        have hgap := hGap i v hv (sub_pos.mpr (not_le.mp hle))
        linarith
    · simp only [mipAssignmentOfMIATree, wnmOfMIATree]
      split_ifs with hle
      · simp only [Fin.val_one, Nat.cast_one, sub_self, mul_zero]
        linarith
      · simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one]
        linarith
  · intro i v _
    simp only [mipAssignmentOfMIATree]
    rcases fin_two_eq_zero_or_one (D.m i (T.feature v)) with hm0 | hm1
    · have hx : D.toIncompleteSample i (T.feature v) = some (D.x i (T.feature v)) := by
        simp [Dataset.toIncompleteSample_apply, hm0]
      have hwnm_iff : wnmOfMIATree D T i v = 1 ↔ D.x i (T.feature v) ≤ T.threshold v := by
        rw [wnmOfMIATree_eq_one_iff, hm0]
        simp
      rw [T.branchLeft_of_some v _ _ hx]
      by_cases hle : D.x i (T.feature v) ≤ T.threshold v
      · have hw1 : wnmOfMIATree D T i v = 1 := hwnm_iff.mpr hle
        simp [hm0, hle, hw1]
      · have hw0 : wnmOfMIATree D T i v ≠ 1 := mt hwnm_iff.mp hle
        simp [hm0, hle, hw0]
    · have hx : D.toIncompleteSample i (T.feature v) = none := by
        simp [Dataset.toIncompleteSample_apply, hm1]
      rw [T.branchLeft_of_none v _ hx]
      by_cases hb : T.missingLeft v = true <;> simp [hm1, hb]
  · intro i v hv
    simp only [mipAssignmentOfMIATree]
    refine ⟨fun l hlL ↦ ?_, fun l hlR ↦ ?_⟩
    · split_ifs with hrouted hb
      · simp
      · have hl_leaf : l ∈ leafNodes T.depth :=
          hrouted ▸ T.routedLeaf_mem_leafNodes (D.toIncompleteSample i)
        have hb' := ((T.routedLeaf_eq_iff_subLeaves (D.toIncompleteSample i) hl_leaf).mp
          hrouted v hv).1 hlL
        exact absurd hb' hb
      · simp
      · simp
    · split_ifs with hrouted hb
      · have hl_leaf : l ∈ leafNodes T.depth :=
          hrouted ▸ T.routedLeaf_mem_leafNodes (D.toIncompleteSample i)
        have hb' := ((T.routedLeaf_eq_iff_subLeaves (D.toIncompleteSample i) hl_leaf).mp
          hrouted v hv).2 hlR
        simp [hb'] at hb
      · simp
      · simp
      · simp

private lemma majority_and_loss_mipAssignmentOfMIATree (metric : FairnessMetric)
    (D : Dataset n d) (T : MIATree d) (hMajT : T.IsMajorityLabeled D)
    {M ε : ℝ} (hM_n : (n : ℝ) ≤ M) (hε_pos : 0 < ε) (hε_one : ε ≤ 1) :
    let A := mipAssignmentOfMIATree metric D T
    RepairedMajorityConstraints M ε D A ∧ LeafLossConstraints M D A := by
  classical
  dsimp only
  set A := mipAssignmentOfMIATree metric D T
  have hMaj : RepairedMajorityConstraints M ε D A := by
    intro l hl
    let posNat : ℕ := ∑ i : Fin n, (D.y i : ℕ) * (A.z i l : ℕ)
    let negNat : ℕ := ∑ i : Fin n, (1 - (D.y i : ℕ)) * (A.z i l : ℕ)
    have hpos_real : (posNat : ℝ) =
        ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) := by simp [posNat]
    have hneg_real : (negNat : ℝ) =
        ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases fin_two_eq_zero_or_one (D.y i) with hy | hy <;> simp [hy]
    have hdiff : ∑ i : Fin n, (2 * ((D.y i : ℕ) : ℝ) - 1) * ((A.z i l : ℕ) : ℝ) =
        (posNat : ℝ) - (negNat : ℝ) := by
      rw [hpos_real, hneg_real, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hpos_bdd := sum_weighted_z_bounds (fun i ↦ (fin2_factor_bounds (D.y i)).1)
      (fun i ↦ A.z i l)
    have hneg_bdd := sum_weighted_z_bounds (fun i ↦ (fin2_factor_bounds (D.y i)).2)
      (fun i ↦ A.z i l)
    rw [← hpos_real] at hpos_bdd
    rw [← hneg_real] at hneg_bdd
    have hmaj_l : A.u l = 1 ↔ (negNat : ℝ) ≤ (posNat : ℝ) := by
      have h1 := ((MIATree.isMajorityLabeled_def T D).mp hMajT) l hl
      have hz : ∀ i : Fin n,
          (if T.routedLeaf (D.toIncompleteSample i) = l then (1 : ℝ) else 0) =
            ((A.z i l : ℕ) : ℝ) :=
        fun i ↦ (z_real_mipAssignmentOfMIATree metric D T i l).symm
      simp only [hz] at h1
      change T.leafLabel l = 1 ↔ _
      rwa [← hneg_real, ← hpos_real] at h1
    rw [hdiff]
    rcases fin_two_eq_zero_or_one (A.u l) with hu0 | hu1
    · have hlt_real : (posNat : ℝ) < (negNat : ℝ) := by
        by_contra hnot
        have h1 := hmaj_l.mpr (not_lt.mp hnot)
        simp [hu0] at h1
      have hlt_nat : posNat < negNat := by exact_mod_cast hlt_real
      have hle_succ : (posNat : ℝ) + 1 ≤ (negNat : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt_nat
      simp only [hu0, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, mul_one, zero_sub]
      exact ⟨by linarith, by linarith⟩
    · have hle_real : (negNat : ℝ) ≤ (posNat : ℝ) := hmaj_l.mp hu1
      simp only [hu1, Fin.val_one, Nat.cast_one, mul_one, sub_self, mul_zero, sub_zero]
      exact ⟨by linarith, by linarith⟩
  refine ⟨hMaj, fun l hl ↦ ?_⟩
  have hpos_bdd := sum_weighted_z_bounds (fun i ↦ (fin2_factor_bounds (D.y i)).1)
    (fun i ↦ A.z i l)
  have hneg_bdd := sum_weighted_z_bounds (fun i ↦ (fin2_factor_bounds (D.y i)).2)
    (fun i ↦ A.z i l)
  have hmaj_iff := repaired_mip_majority_rule hε_pos hMaj hl
  have hu_eq : A.u l = T.leafLabel l := rfl
  rcases fin_two_eq_zero_or_one (A.u l) with hu0 | hu1
  · have hlt : ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) <
        ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) := by
      by_contra hnot
      have h1 := hmaj_iff.mpr (not_lt.mp hnot)
      simp [hu0] at h1
    have hloss_eq : A.loss l = ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) := by
      change ∑ i : Fin n, zeroOneLoss (T.leafLabel l) (D.y i) * ((A.z i l : ℕ) : ℝ) = _
      rw [← hu_eq, hu0]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [zeroOneLoss_zero_fin_two]
    rw [hloss_eq]
    simp only [hu0, Fin.val_zero, Nat.cast_zero, sub_zero, mul_one, mul_zero]
    exact ⟨⟨hlt.le, le_rfl⟩, ⟨by linarith [hneg_bdd.2, hpos_bdd.1], le_rfl⟩⟩
  · have hle := hmaj_iff.mp hu1
    have hloss_eq : A.loss l =
        ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) := by
      change ∑ i : Fin n, zeroOneLoss (T.leafLabel l) (D.y i) * ((A.z i l : ℕ) : ℝ) = _
      rw [← hu_eq, hu1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [zeroOneLoss_one_fin_two]
    rw [hloss_eq]
    simp only [hu1, Fin.val_one, Nat.cast_one, sub_self, mul_zero, sub_zero, mul_one]
    exact ⟨⟨le_rfl, hle⟩, ⟨le_rfl, by linarith [hpos_bdd.2, hneg_bdd.1]⟩⟩

private lemma exactFairness_mipAssignmentOfMIATree (hd : 0 < d) (metric : FairnessMetric)
    (D : Dataset n d) (T : MIATree d) {M ε : ℝ} (hM_n : (n : ℝ) ≤ M) (hε_pos : 0 < ε)
    (hCore : RepairedCoreConstraints M ε D (mipAssignmentOfMIATree metric D T)) :
    ExactMetricFairnessConstraints metric M D (mipAssignmentOfMIATree metric D T) := by
  classical
  set A := mipAssignmentOfMIATree metric D T
  have hTree : A.toMIATree hd = T := toMIATree_mipAssignmentOfMIATree hd metric D T
  have hu_eq : ∀ l : ℕ, A.u l = T.leafLabel l := fun _ ↦ rfl
  have hz_eq : ∀ (i : Fin n) (l : ℕ),
      ((A.z i l : ℕ) : ℝ) = if T.routedLeaf (D.toIncompleteSample i) = l then 1 else 0 :=
    z_real_mipAssignmentOfMIATree metric D T
  have hw_prod_bdd : ∀ (a b : Fin n → ℝ),
      (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
      ∀ l : ℕ, 0 ≤ ∑ i : Fin n, a i * b i * ((A.z i l : ℕ) : ℝ) ∧
        ∑ i : Fin n, a i * b i * ((A.z i l : ℕ) : ℝ) ≤ M := by
    intro a b ha hb l
    have hprod : ∀ i : Fin n, 0 ≤ a i * b i ∧ a i * b i ≤ 1 := fun i ↦
      ⟨mul_nonneg (ha i).1 (hb i).1, by nlinarith [(ha i).1, (ha i).2, (hb i).1, (hb i).2]⟩
    have hsb := sum_weighted_z_bounds hprod (fun i ↦ A.z i l)
    exact ⟨hsb.1, hsb.2.trans hM_n⟩
  have h0_bdd : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ M := ⟨le_rfl, by linarith⟩
  let AFpr : MIPAssignment n d T.depth :=
    { A with f0 := leafFairChoice .fprDiff 0 D T,
             f1 := leafFairChoice .fprDiff 1 D T,
             lFair := empFprDiff D.toIncompleteDataset T.predict }
  have hFprExact : FprFairnessConstraints M 0 D AFpr := by
    have h0_eq (l : ℕ) : leafFairChoice .fprDiff 0 D T l =
        if A.u l = 1 then
          ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ)
        else 0 := by
      simp [leafFairChoice, ← hu_eq, hz_eq]
    have h1_eq (l : ℕ) : leafFairChoice .fprDiff 1 D T l =
        if A.u l = 1 then
          ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ)
        else 0 := by
      simp [leafFairChoice, ← hu_eq, hz_eq]
    have hleaf : ∀ l ∈ leafNodes T.depth,
        (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((AFpr.z i l : ℕ) : ℝ) -
            M * (1 - ((AFpr.u l : ℕ) : ℝ)) ≤ AFpr.f0 l) ∧
        (AFpr.f0 l ≤ ∑ i : Fin n,
            (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((AFpr.z i l : ℕ) : ℝ) +
            M * (1 - ((AFpr.u l : ℕ) : ℝ)) + 0) ∧
        (0 - M * ((AFpr.u l : ℕ) : ℝ) ≤ AFpr.f0 l) ∧
        (AFpr.f0 l ≤ 0 + M * ((AFpr.u l : ℕ) : ℝ) + 0) ∧
        (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((AFpr.z i l : ℕ) : ℝ) -
            M * (1 - ((AFpr.u l : ℕ) : ℝ)) ≤ AFpr.f1 l) ∧
        (AFpr.f1 l ≤ ∑ i : Fin n,
            (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((AFpr.z i l : ℕ) : ℝ) +
            M * (1 - ((AFpr.u l : ℕ) : ℝ)) + 0) ∧
        (0 - M * ((AFpr.u l : ℕ) : ℝ) ≤ AFpr.f1 l) ∧
        (AFpr.f1 l ≤ 0 + M * ((AFpr.u l : ℕ) : ℝ) + 0) := by
      intro l _
      obtain ⟨c1, c2, c3, c4⟩ := leaf_bigM_exact_satisfies (M := M) (A.u l)
        (hw_prod_bdd _ _ (fun i ↦ (fin2_factor_bounds (D.y i)).2)
          (fun i ↦ (fin2_factor_bounds (D.s i)).2) l) h0_bdd
      obtain ⟨c5, c6, c7, c8⟩ := leaf_bigM_exact_satisfies (M := M) (A.u l)
        (hw_prod_bdd _ _ (fun i ↦ (fin2_factor_bounds (D.y i)).2)
          (fun i ↦ (fin2_factor_bounds (D.s i)).1) l) h0_bdd
      dsimp only [AFpr]
      rw [h0_eq l, h1_eq l]
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
    have hdiff := repaired_mip_fpr_diff_eq hd hε_pos hCore hleaf
    rw [hTree] at hdiff
    refine ⟨hleaf, ?_, ?_⟩
    · dsimp only [AFpr]
      rw [← hdiff]
      exact le_abs_self _
    · dsimp only [AFpr]
      rw [← hdiff]
      exact neg_le_abs _
  let AFnr : MIPAssignment n d T.depth :=
    { A with f0 := leafFairChoice .fnrDiff 0 D T,
             f1 := leafFairChoice .fnrDiff 1 D T,
             lFair := empFnrDiff D.toIncompleteDataset T.predict }
  have hFnrExact : FnrFairnessConstraints M 0 D AFnr := by
    have h0_eq (l : ℕ) : leafFairChoice .fnrDiff 0 D T l =
        if A.u l = 1 then 0
        else ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) := by
      simp [leafFairChoice, ← hu_eq, hz_eq]
    have h1_eq (l : ℕ) : leafFairChoice .fnrDiff 1 D T l =
        if A.u l = 1 then 0
        else ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) := by
      simp [leafFairChoice, ← hu_eq, hz_eq]
    have hleaf : ∀ l ∈ leafNodes T.depth,
        (0 - M * (1 - ((AFnr.u l : ℕ) : ℝ)) ≤ AFnr.f0 l) ∧
        (AFnr.f0 l ≤ 0 + M * (1 - ((AFnr.u l : ℕ) : ℝ)) + 0) ∧
        (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((AFnr.z i l : ℕ) : ℝ) -
            M * ((AFnr.u l : ℕ) : ℝ) ≤ AFnr.f0 l) ∧
        (AFnr.f0 l ≤ ∑ i : Fin n,
            ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((AFnr.z i l : ℕ) : ℝ) +
            M * ((AFnr.u l : ℕ) : ℝ) + 0) ∧
        (0 - M * (1 - ((AFnr.u l : ℕ) : ℝ)) ≤ AFnr.f1 l) ∧
        (AFnr.f1 l ≤ 0 + M * (1 - ((AFnr.u l : ℕ) : ℝ)) + 0) ∧
        (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((AFnr.z i l : ℕ) : ℝ) -
            M * ((AFnr.u l : ℕ) : ℝ) ≤ AFnr.f1 l) ∧
        (AFnr.f1 l ≤ ∑ i : Fin n,
            ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((AFnr.z i l : ℕ) : ℝ) +
            M * ((AFnr.u l : ℕ) : ℝ) + 0) := by
      intro l _
      obtain ⟨c1, c2, c3, c4⟩ := leaf_bigM_exact_satisfies (M := M) (A.u l) h0_bdd
        (hw_prod_bdd _ _ (fun i ↦ (fin2_factor_bounds (D.y i)).1)
          (fun i ↦ (fin2_factor_bounds (D.s i)).2) l)
      obtain ⟨c5, c6, c7, c8⟩ := leaf_bigM_exact_satisfies (M := M) (A.u l) h0_bdd
        (hw_prod_bdd _ _ (fun i ↦ (fin2_factor_bounds (D.y i)).1)
          (fun i ↦ (fin2_factor_bounds (D.s i)).1) l)
      dsimp only [AFnr]
      rw [h0_eq l, h1_eq l]
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
    have hdiff := repaired_mip_fnr_diff_eq hd hε_pos hCore hleaf
    rw [hTree] at hdiff
    refine ⟨hleaf, ?_, ?_⟩
    · dsimp only [AFnr]
      rw [← hdiff]
      exact le_abs_self _
    · dsimp only [AFnr]
      rw [← hdiff]
      exact neg_le_abs _
  cases metric with
  | accuracyDiff =>
    have h0_eq (l : ℕ) : A.f0 l =
        if A.u l = 1 then
          ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ)
        else
          ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) := by
      change leafFairChoice .accuracyDiff 0 D T l = _
      simp [leafFairChoice, ← hu_eq, hz_eq]
    have h1_eq (l : ℕ) : A.f1 l =
        if A.u l = 1 then
          ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ)
        else
          ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) := by
      change leafFairChoice .accuracyDiff 1 D T l = _
      simp [leafFairChoice, ← hu_eq, hz_eq]
    have hleaf : ∀ l ∈ leafNodes T.depth,
        (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
            M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.f0 l) ∧
        (A.f0 l ≤ ∑ i : Fin n,
            (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
            M * (1 - ((A.u l : ℕ) : ℝ)) + 0) ∧
        (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
            M * ((A.u l : ℕ) : ℝ) ≤ A.f0 l) ∧
        (A.f0 l ≤ ∑ i : Fin n,
            ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
            M * ((A.u l : ℕ) : ℝ) + 0) ∧
        (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
            M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.f1 l) ∧
        (A.f1 l ≤ ∑ i : Fin n,
            (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
            M * (1 - ((A.u l : ℕ) : ℝ)) + 0) ∧
        (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
            M * ((A.u l : ℕ) : ℝ) ≤ A.f1 l) ∧
        (A.f1 l ≤ ∑ i : Fin n,
            ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
            M * ((A.u l : ℕ) : ℝ) + 0) := by
      intro l _
      obtain ⟨c1, c2, c3, c4⟩ := leaf_bigM_exact_satisfies (M := M) (A.u l)
        (hw_prod_bdd _ _ (fun i ↦ (fin2_factor_bounds (D.y i)).2)
          (fun i ↦ (fin2_factor_bounds (D.s i)).2) l)
        (hw_prod_bdd _ _ (fun i ↦ (fin2_factor_bounds (D.y i)).1)
          (fun i ↦ (fin2_factor_bounds (D.s i)).2) l)
      obtain ⟨c5, c6, c7, c8⟩ := leaf_bigM_exact_satisfies (M := M) (A.u l)
        (hw_prod_bdd _ _ (fun i ↦ (fin2_factor_bounds (D.y i)).2)
          (fun i ↦ (fin2_factor_bounds (D.s i)).1) l)
        (hw_prod_bdd _ _ (fun i ↦ (fin2_factor_bounds (D.y i)).1)
          (fun i ↦ (fin2_factor_bounds (D.s i)).1) l)
      rw [h0_eq l, h1_eq l]
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
    have hdiff := repaired_mip_acc_diff_eq hd hε_pos hCore hleaf
    rw [hTree] at hdiff
    have hlFair : A.lFair = empAccuracyDiff D.toIncompleteDataset T.predict := by
      simp [A]
    refine ⟨hleaf, ?_, ?_⟩
    · rw [hlFair, ← hdiff]
      exact le_abs_self _
    · rw [hlFair, ← hdiff]
      exact neg_le_abs _
  | fprDiff =>
    have hA_eq : A = AFpr := by ext <;> simp [A, AFpr, mipAssignmentOfMIATree]
    change FprFairnessConstraints M 0 D A
    rwa [hA_eq]
  | fnrDiff =>
    have hA_eq : A = AFnr := by ext <;> simp [A, AFnr, mipAssignmentOfMIATree]
    change FnrFairnessConstraints M 0 D A
    rwa [hA_eq]
  | equalizedOdds =>
    refine ⟨leafFairChoice .fprDiff 0 D T, leafFairChoice .fprDiff 1 D T,
      empFprDiff D.toIncompleteDataset T.predict,
      leafFairChoice .fnrDiff 0 D T, leafFairChoice .fnrDiff 1 D T,
      empFnrDiff D.toIncompleteDataset T.predict,
      hFprExact, hFnrExact, ?_⟩
    simp [A]

/-- Completeness and exact objective representability of the repaired MILP: for every $d > 0$,
regularization parameter $\lambda \in \mathbb{R}$, fairness metric `metric : FairnessMetric`,
dataset `D : Dataset n d` with positive confusion-matrix denominators `HasPosMetricDenoms`, and
majority-labeled `T : MIATree d`, there exist thresholds $M_0 > 0$ and $\varepsilon_0 > 0$ such
that for all $M \ge M_0$ and all $\varepsilon \in (0, \varepsilon_0]$, $n > 0$ and `T` is realized
by a feasible `A : MIPAssignment n d T.depth` satisfying `A.toMIATree hd = T`,
`RepairedCoreConstraints M ε D A`, `ExactMetricFairnessConstraints metric M D A`,
`(metric = .accuracyDiff → RepairedProgram1Constraints M ε D A)`,
`A.lFair = empFairnessReg metric D.toIncompleteDataset T.predict`, and exact objective equality
$\frac{1}{n}\sum_{\ell \in \mathcal{L}_{T.\mathrm{depth}}} \mathrm{loss}(\ell) +
\lambda \cdot \ell_{\mathrm{fair}} = \mathrm{fairMIPObjective}\,\lambda\,\mathrm{metric}\,
\mathcal{D}\,T$. -/
theorem exists_mipAssignment_of_miaTree (hd : 0 < d) (lam : ℝ) (metric : FairnessMetric)
    (D : Dataset n d) (hDenom : HasPosMetricDenoms metric D.toIncompleteDataset)
    (T : MIATree d) (hMajT : T.IsMajorityLabeled D) :
    0 < n ∧
      ∃ M₀ > 0, ∃ ε₀ > 0, ∀ {M ε : ℝ}, M₀ ≤ M → 0 < ε → ε ≤ ε₀ →
        ∃ A : MIPAssignment n d T.depth,
          A.toMIATree hd = T ∧
            RepairedCoreConstraints M ε D A ∧
            ExactMetricFairnessConstraints metric M D A ∧
            (metric = .accuracyDiff → RepairedProgram1Constraints M ε D A) ∧
            A.lFair = empFairnessReg metric D.toIncompleteDataset T.predict ∧
            (∑ l ∈ leafNodes T.depth, A.loss l) / (n : ℝ) + lam * A.lFair =
              fairMIPObjective lam metric D.toIncompleteDataset T := by
  classical
  refine ⟨pos_samples_of_hasPosMetricDenoms hDenom, ?_⟩
  let mv : Fin n → ℕ → ℝ := fun i v ↦
    (1 - ((D.m i (T.feature v) : ℕ) : ℝ)) * D.x i (T.feature v)
  let pairs : Finset (Fin n × ℕ) := Finset.univ ×ˢ branchNodes T.depth
  obtain ⟨B_br, hB_br_pos, hB_br⟩ :=
    exists_pos_upper_bound pairs (fun iv ↦ T.threshold iv.2 - mv iv.1 iv.2)
  obtain ⟨ε_br, hε_br_pos, hε_br⟩ :=
    exists_pos_gap_lower_bound pairs (fun iv ↦ mv iv.1 iv.2 - T.threshold iv.2)
  refine ⟨max B_br ((n : ℝ) + 1), lt_of_lt_of_le hB_br_pos (le_max_left _ _),
    min ε_br 1, lt_min hε_br_pos zero_lt_one, ?_⟩
  intro M ε hM hε_pos hε_le
  have hM_br : B_br ≤ M := (le_max_left _ _).trans hM
  have hM_n : (n : ℝ) ≤ M := by linarith [le_max_right B_br ((n : ℝ) + 1)]
  have hε_gap : ε ≤ ε_br := hε_le.trans (min_le_left _ _)
  have hε_one : ε ≤ 1 := hε_le.trans (min_le_right _ _)
  let A := mipAssignmentOfMIATree metric D T
  have hTree : A.toMIATree hd = T := toMIATree_mipAssignmentOfMIATree hd metric D T
  obtain ⟨hOneHot, hAux, hOr, hRoute⟩ :=
    branch_constraints_mipAssignmentOfMIATree hd metric D T
      (fun i v hv ↦ (hB_br (i, v) (Finset.mem_product.mpr ⟨Finset.mem_univ i, hv⟩)).trans hM_br)
      (fun i v hv hgt ↦
        hε_gap.trans (hε_br (i, v) (Finset.mem_product.mpr ⟨Finset.mem_univ i, hv⟩) hgt))
  obtain ⟨hMaj, hLoss⟩ :=
    majority_and_loss_mipAssignmentOfMIATree metric D T hMajT hM_n hε_pos hε_one
  have hCore : RepairedCoreConstraints M ε D A :=
    ⟨hOneHot, hAux, hOr, hRoute, hMaj, hLoss⟩
  have hFair : ExactMetricFairnessConstraints metric M D A :=
    exactFairness_mipAssignmentOfMIATree hd metric D T hM_n hε_pos hCore
  have hObj : (∑ l ∈ leafNodes T.depth, A.loss l) / (n : ℝ) + lam * A.lFair =
      fairMIPObjective lam metric D.toIncompleteDataset T := by
    have hloss_eq : (∑ l ∈ leafNodes T.depth, A.loss l) / (n : ℝ) =
        empZeroOneLoss D.toIncompleteDataset T.predict := by
      rw [empZeroOneLoss_eq_sum_div, Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
        repaired_mip_total_loss_eq hd hε_pos hCore, hTree]
    rw [fairMIPObjective_def, hloss_eq]
    rfl
  refine ⟨A, hTree, hCore, hFair, ?_, rfl, hObj⟩
  rintro rfl
  exact ⟨hCore, hFair.mono_eps hε_pos.le⟩

/-! ### Non-degenerate intended-domain completeness witness -/

/-- Explicit 4-sample, 2-feature incomplete dataset in which feature `0` is genuinely missing on
sample `0` (`m 0 0 = 1`), observed on samples `1, 2, 3`, both sensitive groups have size `2`, and
all four `(s, y)` confusion-matrix cells have positive count `1`. -/
def miaWitnessDataset : Dataset 4 2 where
  x i _ := if i.val < 2 then 0 else 1
  m i j := if i.val = 0 ∧ j.val = 0 then 1 else 0
  y i := if i.val < 2 then 0 else 1
  s i := if i.val % 2 = 0 then 0 else 1

/-- Depth-1 `MIATree 2` splitting on feature `0` at threshold `1 / 2` with `missingLeft = true`
(routing missing feature values to left leaf `1` with prediction `0`, and observed values `> 1 / 2`
to right leaf `2` with prediction `1`). -/
noncomputable def miaWitnessTree : MIATree 2 where
  depth := 1
  feature _ := 0
  threshold _ := 1 / 2
  missingLeft _ := true
  leafLabel l := if l = 1 then 0 else 1

private lemma miaWitnessTree_routedLeaf (i : Fin 4) :
    miaWitnessTree.routedLeaf (miaWitnessDataset.toIncompleteSample i) =
      if i.val < 2 then 1 else 2 := by
  rw [MIATree.routedLeaf_apply, QueryDecisionTree.routedLeaf_apply,
    MIATree.toQueryDecisionTree_depth]
  change miaWitnessTree.toQueryDecisionTree.routeFrom 1 0
    (miaWitnessDataset.toIncompleteSample i) = if i.val < 2 then 1 else 2
  rw [QueryDecisionTree.routeFrom_succ, MIATree.toQueryDecisionTree_branchLeft]
  fin_cases i <;> dsimp only
  · have hx :
        miaWitnessDataset.toIncompleteSample ⟨0, by decide⟩ (miaWitnessTree.feature 0) = none := by
      simp [miaWitnessDataset, miaWitnessTree]
    rw [MIATree.branchLeft_of_none _ _ _ hx]
    simp [miaWitnessTree, routeStepBool_true, leftChild_apply, QueryDecisionTree.routeFrom_zero]
  · have hx :
        miaWitnessDataset.toIncompleteSample ⟨1, by decide⟩ (miaWitnessTree.feature 0) =
          some 0 := by
      simp [miaWitnessDataset, miaWitnessTree]
    rw [MIATree.branchLeft_of_some _ _ _ _ hx]
    norm_num [miaWitnessTree, routeStepBool_true, leftChild_apply, QueryDecisionTree.routeFrom_zero]
  · have hx :
        miaWitnessDataset.toIncompleteSample ⟨2, by decide⟩ (miaWitnessTree.feature 0) =
          some 1 := by
      simp [miaWitnessDataset, miaWitnessTree]
    rw [MIATree.branchLeft_of_some _ _ _ _ hx]
    norm_num [miaWitnessTree, routeStepBool_false, rightChild_apply,
      QueryDecisionTree.routeFrom_zero]
  · have hx :
        miaWitnessDataset.toIncompleteSample ⟨3, by decide⟩ (miaWitnessTree.feature 0) =
          some 1 := by
      simp [miaWitnessDataset, miaWitnessTree]
    rw [MIATree.branchLeft_of_some _ _ _ _ hx]
    norm_num [miaWitnessTree, routeStepBool_false, rightChild_apply,
      QueryDecisionTree.routeFrom_zero]

/-- Joint intended-domain non-vacuity of `HasPosMetricDenoms`, `MIATree.IsMajorityLabeled`, and
`exists_mipAssignment_of_miaTree` on `miaWitnessDataset` and `miaWitnessTree` across all four
metrics in `FairnessMetric`, with genuine missingness (`toIncompleteSample 0 0 = none`) and zero
objective value. -/
theorem exists_nondegenerate_mia_completeness_witness (lam : ℝ) (metric : FairnessMetric) :
    miaWitnessDataset.toIncompleteSample 0 0 = none ∧
      miaWitnessDataset.toIncompleteSample 2 0 = some 1 ∧
      HasPosMetricDenoms metric miaWitnessDataset.toIncompleteDataset ∧
      miaWitnessTree.IsMajorityLabeled miaWitnessDataset ∧
      ∃ M₀ > 0, ∃ ε₀ > 0, ∀ {M ε : ℝ}, M₀ ≤ M → 0 < ε → ε ≤ ε₀ →
        ∃ A : MIPAssignment 4 2 1,
          A.toMIATree (by decide) = miaWitnessTree ∧
            RepairedCoreConstraints M ε miaWitnessDataset A ∧
            ExactMetricFairnessConstraints metric M miaWitnessDataset A ∧
            (metric = .accuracyDiff → RepairedProgram1Constraints M ε miaWitnessDataset A) ∧
            (∑ l ∈ leafNodes 1, A.loss l) / 4 + lam * A.lFair =
              fairMIPObjective lam metric miaWitnessDataset.toIncompleteDataset miaWitnessTree := by
  have hGC0 : groupCount miaWitnessDataset.toIncompleteDataset 0 = 2 := by
    simp only [groupCount_def, Dataset.toIncompleteDataset_s, miaWitnessDataset, Finset.sum_boole]
    norm_cast
  have hGC1 : groupCount miaWitnessDataset.toIncompleteDataset 1 = 2 := by
    simp only [groupCount_def, Dataset.toIncompleteDataset_s, miaWitnessDataset, Finset.sum_boole]
    norm_cast
  have hGLC : ∀ g c : Fin 2, groupLabelCount miaWitnessDataset.toIncompleteDataset g c = 1 := by
    intro g c
    fin_cases g <;> fin_cases c <;>
      · simp only [groupLabelCount_def, Dataset.toIncompleteDataset_s,
          Dataset.toIncompleteDataset_y, miaWitnessDataset, Finset.sum_boole]
        norm_cast
  have hDenom : HasPosMetricDenoms metric miaWitnessDataset.toIncompleteDataset := by
    cases metric <;>
      simp only [hasPosMetricDenoms_accuracyDiff, hasPosMetricDenoms_fprDiff,
        hasPosMetricDenoms_fnrDiff, hasPosMetricDenoms_equalizedOdds, hGC0, hGC1, hGLC] <;>
      norm_num
  have hMaj : miaWitnessTree.IsMajorityLabeled miaWitnessDataset := by
    rw [MIATree.isMajorityLabeled_def]
    have hleaf1 : leafNodes miaWitnessTree.depth = {1, 2} := by decide
    intro l hl
    rw [hleaf1] at hl
    simp only [miaWitnessTree_routedLeaf]
    rcases Finset.mem_insert.mp hl with rfl | hl2
    · norm_num [Fin.sum_univ_four, miaWitnessTree, miaWitnessDataset]
    · rw [Finset.mem_singleton.mp hl2]
      norm_num [Fin.sum_univ_four, miaWitnessTree, miaWitnessDataset]
  obtain ⟨-, M₀, hM₀, ε₀, hε₀, hRealize⟩ :=
    exists_mipAssignment_of_miaTree (by decide) lam metric miaWitnessDataset hDenom
      miaWitnessTree hMaj
  refine ⟨by simp [miaWitnessDataset], by simp [miaWitnessDataset], hDenom, hMaj,
    M₀, hM₀, ε₀, hε₀, fun hM hε_pos hε_le ↦ ?_⟩
  obtain ⟨A, hTree, hCore, hFair, hProg, -, hObj⟩ := hRealize hM hε_pos hε_le
  exact ⟨A, hTree, hCore, hFair, hProg, by simpa [miaWitnessTree] using hObj⟩

end RepairedCompleteness

end Papers.arxiv_2109_10431
