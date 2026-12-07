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

public import Papers.arxiv_2109_10431.MIPFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the Repaired Fair MIA Tree MILP

This module proves soundness and fairness/loss bound equivalences for the repaired Mixed Integer
Linear Program in `MIPFormulation.lean` across all four group fairness metrics in `FairnessMetric`,
corresponding to Section 4.1 (`\eqref{eq:objective}`) and Appendix B (`optimization.tex`) of Jeong,
Wang, and Calmon (`arXiv:2109.10431v2`), verified under standard Lean axioms:

- **Routing and majority-vote equivalences** (`repaired_mip_routing_eq`,
  `repaired_mip_majority_rule`, `MIATree.IsMajorityLabeled`, `toMIATree_isMajorityLabeled`):
  every feasible assignment of `RepairedCoreConstraints` extracts a majority-labeled `MIATree`
  whose node-branching tests match $w_{i, v}$ and whose routed leaf indicators match $z_{i, \ell}$.
- **Empirical loss and fairness soundness bounds** (`repaired_mip_leaf_loss_eq`,
  `repaired_mip_total_loss_eq`, `repaired_mip_acc_diff_eq`, `repaired_mip_fpr_diff_eq`,
  `repaired_mip_fnr_diff_eq`, `repaired_mip_loss_and_fairness_bounds`,
  `repaired_mip_fairness_eps_bound`): $\frac{1}{n}\sum_\ell \mathrm{loss}(\ell)$ equals the exact
  empirical 0-1 loss of the extracted tree, while $\ell_{\mathrm{fair}}$ upper-bounds the exact
  empirical group fairness regularizer (and up to $\varepsilon \cdot 2^D (1 / N_0 + 1 / N_1)$ under
  perturbed leaf upper bounds).

## Main declarations

- `Papers.arxiv_2109_10431.repaired_mip_routing_eq`,
  `Papers.arxiv_2109_10431.repaired_mip_majority_rule`,
  `Papers.arxiv_2109_10431.MIATree.IsMajorityLabeled`,
  `Papers.arxiv_2109_10431.toMIATree_isMajorityLabeled`.
- `Papers.arxiv_2109_10431.repaired_mip_leaf_loss_eq`,
  `Papers.arxiv_2109_10431.repaired_mip_total_loss_eq`,
  `Papers.arxiv_2109_10431.HasPosMetricDenoms`,
  `Papers.arxiv_2109_10431.repaired_mip_acc_diff_eq`,
  `Papers.arxiv_2109_10431.repaired_mip_fpr_diff_eq`,
  `Papers.arxiv_2109_10431.repaired_mip_fnr_diff_eq`,
  `Papers.arxiv_2109_10431.repaired_mip_loss_and_fairness_bounds`,
  `Papers.arxiv_2109_10431.repaired_mip_fairness_eps_bound`.

## Source correspondence

Corresponds to `main.tex` (`\eqref{eq:objective}`, lines 587–601)
and `optimization.tex` (Appendix B, lines 9–127):

- Routing linearization (`\eqref{eq:branch_const1}`–`\eqref{eq:branch_const7}`):
  `repaired_mip_routing_eq`.
- Majority-vote leaf labeling (`\eqref{eq:leaf_const1}`–`\eqref{eq:leaf_const2}`):
  `repaired_mip_majority_rule`, `MIATree.IsMajorityLabeled`, `toMIATree_isMajorityLabeled`.
- Leaf 0-1 loss (`\eqref{eq:ft_loss}`, `\eqref{eq:loss_const1}`–`\eqref{eq:loss_const2}`) and
  fairness regularizers (`\eqref{eq:l_fair}`, `\eqref{eq:fair_reg_const_1}`–`\eqref{eq:l_fair_2}`,
  and FPR/FNR/Equalized Odds variants on lines 71–90): `repaired_mip_leaf_loss_eq`,
  `repaired_mip_total_loss_eq`, `repaired_mip_loss_and_fairness_bounds`,
  `repaired_mip_fairness_eps_bound`.

## Formalization Notes

See `MIPFormulation.lean` and `README.md#formalization-notes` for the two statement repairs in
Program 1 verified by
`verbatim_branch_const6_allows_spurious_left` and `verbatim_leaf_const_infeasible`.
-/

public section

namespace Papers.arxiv_2109_10431

open BinaryDecisionTree

section RepairedSoundness

variable {n d treeDepth : ℕ}

private lemma existsUnique_leaf_of_sum_eq_one {z : ℕ → Fin 2}
    (hsum : ∑ l ∈ leafNodes treeDepth, ((z l : ℕ) : ℝ) = 1) :
    ∃ l₀ ∈ leafNodes treeDepth, z l₀ = 1 ∧ ∀ l ∈ leafNodes treeDepth, l ≠ l₀ → z l = 0 := by
  have hnat : ∑ l ∈ leafNodes treeDepth, (z l : ℕ) = 1 := by exact_mod_cast hsum
  have hex : ∃ l₀ ∈ leafNodes treeDepth, z l₀ = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ l ∈ leafNodes treeDepth, (z l : ℕ) = 0 := by
      intro l hl
      rcases fin_two_eq_zero_or_one (z l) with h0 | h1
      · simp [h0]
      · exact absurd h1 (hno l hl)
    rw [Finset.sum_eq_zero hzero] at hnat
    omega
  obtain ⟨l₀, hl₀, hz₀⟩ := hex
  refine ⟨l₀, hl₀, hz₀, fun l hl hne ↦ ?_⟩
  rcases fin_two_eq_zero_or_one (z l) with h0 | h1
  · exact h0
  · exfalso
    have hsub : ({l₀, l} : Finset ℕ) ⊆ leafNodes treeDepth := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hl₀
      · exact Finset.mem_singleton.mp hm' ▸ hl
    have hle := Finset.sum_le_sum_of_subset (f := fun m : ℕ ↦ (z m : ℕ)) hsub
    rw [Finset.sum_pair (Ne.symm hne), hz₀, h1, hnat] at hle
    norm_num at hle

/-- Routing equivalence for the repaired MILP: for any $d > 0$, $\varepsilon > 0$, and feasible
core assignment `A`, at every sample $i$ and branch node $v \in \mathcal{B}_D$, $w_{i, v} = 1$ iff
the extracted MIA tree branches left at $v$, and at every leaf $\ell \in \mathcal{L}_D$,
$z_{i, \ell} = 1$ iff sample $i$ routes to $\ell$. -/
theorem repaired_mip_routing_eq {M ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) :
    (∀ (i : Fin n), ∀ v ∈ branchNodes treeDepth,
      A.w i v = 1 ↔ (A.toMIATree hd).branchLeft v (D.toIncompleteSample i) = true) ∧
    (∀ (i : Fin n), ∀ l ∈ leafNodes treeDepth,
      A.z i l = 1 ↔ (A.toMIATree hd).routedLeaf (D.toIncompleteSample i) = l) := by
  obtain ⟨⟨hpOneHot, hzOneHot⟩, hAux, hOr, hRoute, -, -⟩ := hCore
  have hw_iff : ∀ (i : Fin n), ∀ v ∈ branchNodes treeDepth,
      A.w i v = 1 ↔ (A.toMIATree hd).branchLeft v (D.toIncompleteSample i) = true := by
    intro i v hv
    have hp := hpOneHot v hv
    let jv : Fin d := oneHotFeature hd (A.p v)
    have hmask : maskedFeatureVal D A i v = (1 - ((D.m i jv : ℕ) : ℝ)) * D.x i jv := by
      rw [maskedFeatureVal_def]
      exact sum_mul_of_isOneHotVec hd hp _
    have hmiss : selectedMissing D A i v = ((D.m i jv : ℕ) : ℝ) := by
      rw [selectedMissing_def]
      exact sum_mul_of_isOneHotVec hd hp _
    obtain ⟨hc1, hc2, hc3, ⟨hc4a, hc4b⟩, ⟨hc5a, hc5b, hc5c⟩⟩ := hAux i v hv
    obtain ⟨hor1, hor2, hor3⟩ := hOr i v hv
    rw [hmask] at hc1 hc2
    rw [hmiss] at hc3 hc4a hc5a hc5b
    rcases fin_two_eq_zero_or_one (D.m i jv) with hm0 | hm1
    · have hx_some : D.toIncompleteSample i ((A.toMIATree hd).feature v) = some (D.x i jv) := by
        simp [Dataset.toIncompleteSample_apply, jv, hm0]
      rw [MIATree.branchLeft_of_some _ _ _ _ hx_some, decide_eq_true_eq,
        MIPAssignment.toMIATree_threshold]
      simp only [hm0, Fin.val_zero, Nat.cast_zero, sub_zero, one_mul, zero_add]
        at hc1 hc2 hc3 hc4a hc5a hc5b
      have hw2 : ((A.w2 i v : ℕ) : ℝ) = 0 := by
        have hnn : (0 : ℝ) ≤ ((A.w2 i v : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hw1_eq : ((A.w1 i v : ℕ) : ℝ) = ((A.wnm i v : ℕ) : ℝ) := by linarith
      have hw_eq : ((A.w i v : ℕ) : ℝ) = ((A.wnm i v : ℕ) : ℝ) := by linarith
      constructor
      · intro hw1
        have hwnm1 : A.wnm i v = 1 := by
          rcases fin_two_eq_zero_or_one (A.wnm i v) with h0 | h1
          · simp [hw1, h0] at hw_eq
          · exact h1
        simp only [hwnm1, Fin.val_one, Nat.cast_one, sub_self, mul_zero] at hc2
        linarith
      · intro hle
        have hwnm1 : A.wnm i v = 1 := by
          rcases fin_two_eq_zero_or_one (A.wnm i v) with h0 | h1
          · simp only [h0, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, mul_one, zero_sub]
              at hc1
            linarith
          · exact h1
        rcases fin_two_eq_zero_or_one (A.w i v) with h0 | h1
        · simp [h0, hwnm1] at hw_eq
        · exact h1
    · have hx_none : D.toIncompleteSample i ((A.toMIATree hd).feature v) = none := by
        simp [Dataset.toIncompleteSample_apply, jv, hm1]
      rw [MIATree.branchLeft_of_none _ _ _ hx_none, MIPAssignment.toMIATree_missingLeft,
        decide_eq_true_eq]
      simp only [hm1, Fin.val_one, Nat.cast_one, sub_self] at hc4a hc5a hc5b
      have hw1 : ((A.w1 i v : ℕ) : ℝ) = 0 := by
        have hnn : (0 : ℝ) ≤ ((A.w1 i v : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hw2_eq : ((A.w2 i v : ℕ) : ℝ) = ((A.c v : ℕ) : ℝ) := by linarith
      have hw_eq : ((A.w i v : ℕ) : ℝ) = ((A.c v : ℕ) : ℝ) := by linarith
      rcases fin_two_eq_zero_or_one (A.w i v) with hw | hw <;>
        rcases fin_two_eq_zero_or_one (A.c v) with hc | hc <;>
        simp [hw, hc] at hw_eq ⊢
  refine ⟨hw_iff, fun i l hl ↦ ?_⟩
  obtain ⟨l₀, hl₀, hzl₀, hzl_other⟩ := existsUnique_leaf_of_sum_eq_one (hzOneHot i)
  have hrouted_l₀ : (A.toMIATree hd).routedLeaf (D.toIncompleteSample i) = l₀ := by
    rw [(A.toMIATree hd).routedLeaf_eq_iff_subLeaves (D.toIncompleteSample i)
      (by rwa [MIPAssignment.toMIATree_depth])]
    simp only [MIPAssignment.toMIATree_depth]
    intro v hv
    obtain ⟨hrL, hrR⟩ := hRoute i v hv
    refine ⟨fun hmemL ↦ ?_, fun hmemR ↦ ?_⟩
    · have hle := hrL l₀ hmemL
      rw [hzl₀] at hle
      have hw1 : A.w i v = 1 := by
        rcases fin_two_eq_zero_or_one (A.w i v) with h0 | h1
        · norm_num [h0] at hle
        · exact h1
      exact (hw_iff i v hv).mp hw1
    · have hle := hrR l₀ hmemR
      rw [hzl₀] at hle
      have hw0 : A.w i v = 0 := by
        rcases fin_two_eq_zero_or_one (A.w i v) with h0 | h1
        · exact h0
        · norm_num [h1] at hle
      cases hb : (A.toMIATree hd).branchLeft v (D.toIncompleteSample i)
      · rfl
      · have hw1 := (hw_iff i v hv).mpr hb
        simp [hw0] at hw1
  rw [hrouted_l₀]
  constructor
  · intro hzl1
    by_contra hne
    have hz0 := hzl_other l hl (Ne.symm hne)
    simp [hz0] at hzl1
  · rintro rfl
    exact hzl₀

/-- Majority-rule equivalence for the repaired leaf constraints: for every $\varepsilon > 0$ and
leaf $\ell \in \mathcal{L}_D$, $u_\ell = 1$ if and only if the positive-label sample count in leaf
$\ell$ is at least the negative-label sample count in leaf $\ell$. -/
theorem repaired_mip_majority_rule {M ε : ℝ} (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hMaj : RepairedMajorityConstraints M ε D A) {l : ℕ} (hl : l ∈ leafNodes treeDepth) :
    A.u l = 1 ↔
      ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) ≤
        ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) := by
  obtain ⟨hmaj_ub, hmaj_lb⟩ := hMaj l hl
  have hdiff : ∑ i : Fin n, (2 * ((D.y i : ℕ) : ℝ) - 1) * ((A.z i l : ℕ) : ℝ) =
      (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ)) -
        ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff] at hmaj_ub hmaj_lb
  constructor
  · intro hu1
    simp only [hu1, Fin.val_one, Nat.cast_one, sub_self, mul_zero] at hmaj_lb
    linarith
  · intro hle
    rcases fin_two_eq_zero_or_one (A.u l) with hu0 | hu1
    · simp only [hu0, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, mul_one, zero_sub]
        at hmaj_ub
      linarith
    · exact hu1

/-- Majority-rule leaf labeling condition for an `MIATree d` on `D : Dataset n d`: at every leaf
$\ell \in \mathcal{L}_{T.\mathrm{depth}}$, $u_\ell = 1$ if and only if the number of positive-label
samples routed to $\ell$ is at least the number of negative-label samples routed to $\ell$. -/
def MIATree.IsMajorityLabeled (T : MIATree d) (D : Dataset n d) : Prop :=
  ∀ l ∈ leafNodes T.depth,
    T.leafLabel l = 1 ↔
      ∑ i : Fin n,
          (1 - ((D.y i : ℕ) : ℝ)) *
            (if T.routedLeaf (D.toIncompleteSample i) = l then 1 else 0) ≤
        ∑ i : Fin n,
          ((D.y i : ℕ) : ℝ) *
            (if T.routedLeaf (D.toIncompleteSample i) = l then 1 else 0)

lemma MIATree.isMajorityLabeled_def (T : MIATree d) (D : Dataset n d) :
    T.IsMajorityLabeled D ↔
      ∀ l ∈ leafNodes T.depth,
        T.leafLabel l = 1 ↔
          ∑ i : Fin n,
              (1 - ((D.y i : ℕ) : ℝ)) *
                (if T.routedLeaf (D.toIncompleteSample i) = l then 1 else 0) ≤
            ∑ i : Fin n,
              ((D.y i : ℕ) : ℝ) *
                (if T.routedLeaf (D.toIncompleteSample i) = l then 1 else 0) :=
  Iff.rfl

/-- Every feasible assignment of `RepairedCoreConstraints` with $d > 0$ and $\varepsilon > 0$
extracts a majority-labeled MIA tree. -/
theorem toMIATree_isMajorityLabeled {M ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) :
    (A.toMIATree hd).IsMajorityLabeled D := by
  rw [MIATree.isMajorityLabeled_def]
  intro l hl
  simp only [MIPAssignment.toMIATree_depth] at hl
  have hz_iff := fun i : Fin n ↦ (repaired_mip_routing_eq hd hε hCore).2 i l hl
  have hz_val : ∀ i : Fin n, ((A.z i l : ℕ) : ℝ) =
      if (A.toMIATree hd).routedLeaf (D.toIncompleteSample i) = l then 1 else 0 := by
    intro i
    rcases fin_two_eq_zero_or_one (A.z i l) with h0 | h1
    · split_ifs with heq
      · have := (hz_iff i).mpr heq
        simp [h0] at this
      · simp [h0]
    · split_ifs with heq
      · simp [h1]
      · exact absurd ((hz_iff i).mp h1) heq
  obtain ⟨-, -, -, -, hMaj, -⟩ := hCore
  simpa only [MIPAssignment.toMIATree_leafLabel, hz_val] using
    repaired_mip_majority_rule hε hMaj hl

/-- Under `RepairedCoreConstraints` with $\varepsilon > 0$, each leaf variable `A.loss l` equals
the exact misclassification count in leaf `l`. -/
theorem repaired_mip_leaf_loss_eq {M ε : ℝ} (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) {l : ℕ} (hl : l ∈ leafNodes treeDepth) :
    A.loss l = ∑ i : Fin n, zeroOneLoss (A.u l) (D.y i) * ((A.z i l : ℕ) : ℝ) := by
  obtain ⟨-, -, -, -, hMaj, hLoss⟩ := hCore
  obtain ⟨⟨hub0, hub1⟩, ⟨hlb0, hlb1⟩⟩ := hLoss l hl
  have hmaj_iff := repaired_mip_majority_rule hε hMaj hl
  rcases fin_two_eq_zero_or_one (A.u l) with hu0 | hu1
  · have hlt : ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) <
        ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) := by
      by_contra hnot
      have h1 := hmaj_iff.mpr (not_lt.mp hnot)
      simp [hu0] at h1
    simp only [hu0, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at hlb1
    have heq : A.loss l = ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) := by linarith
    rw [heq, hu0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zeroOneLoss_zero_fin_two]
  · have hle := hmaj_iff.mp hu1
    simp only [hu1, Fin.val_one, Nat.cast_one, sub_self, mul_zero, sub_zero] at hlb0
    have heq : A.loss l = ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) := by
      linarith
    rw [heq, hu1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zeroOneLoss_one_fin_two]

private lemma sum_z_indicator_eq {hd : 0 < d} {M ε : ℝ} (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) (i : Fin n) (g : ℕ → ℝ) :
    ∑ l ∈ leafNodes treeDepth, g l * ((A.z i l : ℕ) : ℝ) =
      g ((A.toMIATree hd).routedLeaf (D.toIncompleteSample i)) := by
  have hz_iff := (repaired_mip_routing_eq hd hε hCore).2 i
  set l₀ := (A.toMIATree hd).routedLeaf (D.toIncompleteSample i)
  have hl₀ : l₀ ∈ leafNodes treeDepth := by
    rw [← MIPAssignment.toMIATree_depth hd A]
    exact (A.toMIATree hd).routedLeaf_mem_leafNodes (D.toIncompleteSample i)
  rw [Finset.sum_eq_single l₀]
  · have hz1 : A.z i l₀ = 1 := (hz_iff l₀ hl₀).mpr rfl
    rw [hz1]
    simp only [Fin.val_one, Nat.cast_one, mul_one]
  · intro l hl hne
    have hz0 : A.z i l = 0 := by
      rcases fin_two_eq_zero_or_one (A.z i l) with h0 | h1
      · exact h0
      · exact absurd ((hz_iff l hl).mp h1).symm hne
    rw [hz0]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero]
  · intro habs
    exact absurd hl₀ habs

private lemma leaf_bigM_sum_bounds {hd : 0 < d} {M ε εF : ℝ} (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) (f : ℕ → ℝ) (wPos wNeg : Fin n → ℝ)
    (hbounds : ∀ l ∈ leafNodes treeDepth,
      (∑ i : Fin n, wPos i * ((A.z i l : ℕ) : ℝ) - M * (1 - ((A.u l : ℕ) : ℝ)) ≤ f l) ∧
      (f l ≤ ∑ i : Fin n, wPos i * ((A.z i l : ℕ) : ℝ) + M * (1 - ((A.u l : ℕ) : ℝ)) + εF) ∧
      (∑ i : Fin n, wNeg i * ((A.z i l : ℕ) : ℝ) - M * ((A.u l : ℕ) : ℝ) ≤ f l) ∧
      (f l ≤ ∑ i : Fin n, wNeg i * ((A.z i l : ℕ) : ℝ) + M * ((A.u l : ℕ) : ℝ) + εF)) :
    (∑ i : Fin n,
        (if (A.toMIATree hd).predict (D.toIncompleteSample i) = 1 then wPos i else wNeg i) ≤
      ∑ l ∈ leafNodes treeDepth, f l) ∧
    (∑ l ∈ leafNodes treeDepth, f l ≤
      (∑ i : Fin n,
        (if (A.toMIATree hd).predict (D.toIncompleteSample i) = 1 then wPos i else wNeg i)) +
        εF * (2 ^ treeDepth : ℝ)) := by
  let E : ℕ → ℝ := fun l ↦
    ∑ i : Fin n, (if A.u l = 1 then wPos i else wNeg i) * ((A.z i l : ℕ) : ℝ)
  have hleaf_E : ∀ l ∈ leafNodes treeDepth, E l ≤ f l ∧ f l ≤ E l + εF := by
    intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := hbounds l hl
    rcases fin_two_eq_zero_or_one (A.u l) with hu0 | hu1
    · simp only [hu0, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, add_zero] at h3 h4
      have hE : E l = ∑ i : Fin n, wNeg i * ((A.z i l : ℕ) : ℝ) := by simp [E, hu0]
      rw [hE]
      exact ⟨h3, h4⟩
    · simp only [hu1, Fin.val_one, Nat.cast_one, sub_self, mul_zero, sub_zero, add_zero] at h1 h2
      have hE : E l = ∑ i : Fin n, wPos i * ((A.z i l : ℕ) : ℝ) := by simp [E, hu1]
      rw [hE]
      exact ⟨h1, h2⟩
  have hsumE : ∑ l ∈ leafNodes treeDepth, E l =
      ∑ i : Fin n,
        (if (A.toMIATree hd).predict (D.toIncompleteSample i) = 1 then wPos i else wNeg i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [MIATree.predict_apply] using sum_z_indicator_eq (hd := hd) hε hCore i
      (fun l ↦ if A.u l = 1 then wPos i else wNeg i)
  refine ⟨?_, ?_⟩
  · rw [← hsumE]
    exact Finset.sum_le_sum fun l hl ↦ (hleaf_E l hl).1
  · calc ∑ l ∈ leafNodes treeDepth, f l
        ≤ ∑ l ∈ leafNodes treeDepth, (E l + εF) :=
          Finset.sum_le_sum fun l hl ↦ (hleaf_E l hl).2
      _ = (∑ l ∈ leafNodes treeDepth, E l) + (leafNodes treeDepth).card * εF := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ i : Fin n,
            (if (A.toMIATree hd).predict (D.toIncompleteSample i) = 1 then wPos i else wNeg i)) +
            εF * (2 ^ treeDepth : ℝ) := by
          rw [hsumE, card_leafNodes, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- Division-free total misclassification count identity: under `RepairedCoreConstraints`, the sum
of leaf losses $\sum_{\ell \in \mathcal{L}_D} \mathrm{loss}(\ell)$ equals the total sample 0-1
misclassification count of the extracted MIA tree. -/
theorem repaired_mip_total_loss_eq (hd : 0 < d) {M ε : ℝ} (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) :
    ∑ l ∈ leafNodes treeDepth, A.loss l =
      ∑ i : Fin n, zeroOneLoss ((A.toMIATree hd).predict (D.toIncompleteSample i)) (D.y i) := by
  have hloss_sum : ∑ l ∈ leafNodes treeDepth, A.loss l =
      ∑ l ∈ leafNodes treeDepth,
        ∑ i : Fin n, zeroOneLoss (A.u l) (D.y i) * ((A.z i l : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun l hl ↦ repaired_mip_leaf_loss_eq hε hCore hl
  rw [hloss_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [MIATree.predict_apply] using
    sum_z_indicator_eq (hd := hd) hε hCore i (fun l ↦ zeroOneLoss (A.u l) (D.y i))

/-- Non-degeneracy predicate ensuring strictly positive confusion-matrix denominators for a chosen
`FairnessMetric` on `D : IncompleteDataset n d`. -/
def HasPosMetricDenoms (metric : FairnessMetric) (D : IncompleteDataset n d) : Prop :=
  match metric with
  | .accuracyDiff => 0 < groupCount D 0 ∧ 0 < groupCount D 1
  | .fprDiff => 0 < groupLabelCount D 0 0 ∧ 0 < groupLabelCount D 1 0
  | .fnrDiff => 0 < groupLabelCount D 0 1 ∧ 0 < groupLabelCount D 1 1
  | .equalizedOdds =>
      (0 < groupLabelCount D 0 0 ∧ 0 < groupLabelCount D 1 0) ∧
        (0 < groupLabelCount D 0 1 ∧ 0 < groupLabelCount D 1 1)

@[simp]
lemma hasPosMetricDenoms_accuracyDiff (D : IncompleteDataset n d) :
    HasPosMetricDenoms .accuracyDiff D ↔ 0 < groupCount D 0 ∧ 0 < groupCount D 1 := by rfl

@[simp]
lemma hasPosMetricDenoms_fprDiff (D : IncompleteDataset n d) :
    HasPosMetricDenoms .fprDiff D ↔ 0 < groupLabelCount D 0 0 ∧ 0 < groupLabelCount D 1 0 := by rfl

@[simp]
lemma hasPosMetricDenoms_fnrDiff (D : IncompleteDataset n d) :
    HasPosMetricDenoms .fnrDiff D ↔ 0 < groupLabelCount D 0 1 ∧ 0 < groupLabelCount D 1 1 := by rfl

@[simp]
lemma hasPosMetricDenoms_equalizedOdds (D : IncompleteDataset n d) :
    HasPosMetricDenoms .equalizedOdds D ↔
      (0 < groupLabelCount D 0 0 ∧ 0 < groupLabelCount D 1 0) ∧
        (0 < groupLabelCount D 0 1 ∧ 0 < groupLabelCount D 1 1) := by rfl

/-- Positive group or group-label denominators imply a nonempty dataset ($n > 0$). -/
theorem pos_samples_of_hasPosMetricDenoms {metric : FairnessMetric} {D : IncompleteDataset n d}
    (hDenom : HasPosMetricDenoms metric D) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases metric with
    | accuracyDiff =>
      have h0 : groupCount D 0 = 0 := by simp [groupCount_def]
      linarith [hDenom.1]
    | fprDiff =>
      have h0 : groupLabelCount D 0 0 = 0 := by simp [groupLabelCount_def]
      linarith [hDenom.1]
    | fnrDiff =>
      have h0 : groupLabelCount D 0 1 = 0 := by simp [groupLabelCount_def]
      linarith [hDenom.1]
    | equalizedOdds =>
      have h0 : groupLabelCount D 0 0 = 0 := by simp [groupLabelCount_def]
      linarith [hDenom.1.1]
  · exact hn

private lemma fpr0_indicator_eq (p s y : Fin 2) :
    (if p = 1 then (1 - ((y : ℕ) : ℝ)) * (1 - ((s : ℕ) : ℝ)) else 0) =
      if s = 0 ∧ y = 0 then zeroOneLoss p y else 0 := by
  fin_cases p <;> fin_cases s <;> fin_cases y <;> simp

private lemma fpr1_indicator_eq (p s y : Fin 2) :
    (if p = 1 then (1 - ((y : ℕ) : ℝ)) * ((s : ℕ) : ℝ) else 0) =
      if s = 1 ∧ y = 0 then zeroOneLoss p y else 0 := by
  fin_cases p <;> fin_cases s <;> fin_cases y <;> simp

private lemma fnr0_indicator_eq (p s y : Fin 2) :
    (if p = 1 then 0 else ((y : ℕ) : ℝ) * (1 - ((s : ℕ) : ℝ))) =
      if s = 0 ∧ y = 1 then zeroOneLoss p y else 0 := by
  fin_cases p <;> fin_cases s <;> fin_cases y <;> simp

private lemma fnr1_indicator_eq (p s y : Fin 2) :
    (if p = 1 then 0 else ((y : ℕ) : ℝ) * ((s : ℕ) : ℝ)) =
      if s = 1 ∧ y = 1 then zeroOneLoss p y else 0 := by
  fin_cases p <;> fin_cases s <;> fin_cases y <;> simp

private lemma err0_indicator_eq (p s y : Fin 2) :
    (if p = 1 then (1 - ((y : ℕ) : ℝ)) * (1 - ((s : ℕ) : ℝ))
      else ((y : ℕ) : ℝ) * (1 - ((s : ℕ) : ℝ))) =
      if s = 0 then zeroOneLoss p y else 0 := by
  fin_cases p <;> fin_cases s <;> fin_cases y <;> simp

private lemma err1_indicator_eq (p s y : Fin 2) :
    (if p = 1 then (1 - ((y : ℕ) : ℝ)) * ((s : ℕ) : ℝ)
      else ((y : ℕ) : ℝ) * ((s : ℕ) : ℝ)) =
      if s = 1 then zeroOneLoss p y else 0 := by
  fin_cases p <;> fin_cases s <;> fin_cases y <;> simp

/-- Under `RepairedCoreConstraints` and exact (`ε = 0`) leaf accuracy-difference bounds, the
linearized group-error difference equals `empAccuracyDiff`. -/
theorem repaired_mip_acc_diff_eq {M ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) {f0 f1 : ℕ → ℝ}
    (hleaf : ∀ l ∈ leafNodes treeDepth,
      (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
          M * (1 - ((A.u l : ℕ) : ℝ)) ≤ f0 l) ∧
      (f0 l ≤ ∑ i : Fin n,
          (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
          M * (1 - ((A.u l : ℕ) : ℝ)) + 0) ∧
      (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
          M * ((A.u l : ℕ) : ℝ) ≤ f0 l) ∧
      (f0 l ≤ ∑ i : Fin n,
          ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
          M * ((A.u l : ℕ) : ℝ) + 0) ∧
      (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
          M * (1 - ((A.u l : ℕ) : ℝ)) ≤ f1 l) ∧
      (f1 l ≤ ∑ i : Fin n,
          (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
          M * (1 - ((A.u l : ℕ) : ℝ)) + 0) ∧
      (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
          M * ((A.u l : ℕ) : ℝ) ≤ f1 l) ∧
      (f1 l ≤ ∑ i : Fin n,
          ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
          M * ((A.u l : ℕ) : ℝ) + 0)) :
    |(∑ l ∈ leafNodes treeDepth, f0 l) / (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ))) -
        (∑ l ∈ leafNodes treeDepth, f1 l) / (∑ i : Fin n, ((D.s i : ℕ) : ℝ))| =
      empAccuracyDiff D.toIncompleteDataset (A.toMIATree hd).predict := by
  let T := A.toMIATree hd
  have hb0 := leaf_bigM_sum_bounds (hd := hd) (εF := 0) hε hCore f0
    (fun i ↦ (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)))
    (fun i ↦ ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)))
    (fun l hl ↦ by obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := hleaf l hl; exact ⟨h1, h2, h3, h4⟩)
  have hb1 := leaf_bigM_sum_bounds (hd := hd) (εF := 0) hε hCore f1
    (fun i ↦ (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ))
    (fun i ↦ ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ))
    (fun l hl ↦ by obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hleaf l hl; exact ⟨h5, h6, h7, h8⟩)
  have hsum0 : ∑ l ∈ leafNodes treeDepth, f0 l =
      groupErrorCount D.toIncompleteDataset T.predict 0 := by
    have heq : ∑ l ∈ leafNodes treeDepth, f0 l = ∑ i : Fin n,
        (if T.predict (D.toIncompleteSample i) = 1 then
          (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) else
          ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ))) := by linarith [hb0.1, hb0.2]
    rw [heq, groupErrorCount_def]
    simp only [Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      Dataset.toIncompleteDataset_s]
    exact Finset.sum_congr rfl fun i _ ↦ err0_indicator_eq _ _ _
  have hsum1 : ∑ l ∈ leafNodes treeDepth, f1 l =
      groupErrorCount D.toIncompleteDataset T.predict 1 := by
    have heq : ∑ l ∈ leafNodes treeDepth, f1 l = ∑ i : Fin n,
        (if T.predict (D.toIncompleteSample i) = 1 then
          (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) else
          ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ)) := by linarith [hb1.1, hb1.2]
    rw [heq, groupErrorCount_def]
    simp only [Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      Dataset.toIncompleteDataset_s]
    exact Finset.sum_congr rfl fun i _ ↦ err1_indicator_eq _ _ _
  rw [empAccuracyDiff_def, groupCount_zero_eq_sum, groupCount_one_eq_sum]
  simp only [Dataset.toIncompleteDataset_s, hsum0, hsum1]
  rfl

/-- Under `RepairedCoreConstraints` and exact (`ε = 0`) leaf FPR-difference bounds, the linearized
FPR difference equals `empFprDiff`. -/
theorem repaired_mip_fpr_diff_eq {M ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) {f0 f1 : ℕ → ℝ}
    (hleaf : ∀ l ∈ leafNodes treeDepth,
      (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
          M * (1 - ((A.u l : ℕ) : ℝ)) ≤ f0 l) ∧
      (f0 l ≤ ∑ i : Fin n,
          (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
          M * (1 - ((A.u l : ℕ) : ℝ)) + 0) ∧
      (0 - M * ((A.u l : ℕ) : ℝ) ≤ f0 l) ∧
      (f0 l ≤ 0 + M * ((A.u l : ℕ) : ℝ) + 0) ∧
      (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
          M * (1 - ((A.u l : ℕ) : ℝ)) ≤ f1 l) ∧
      (f1 l ≤ ∑ i : Fin n,
          (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
          M * (1 - ((A.u l : ℕ) : ℝ)) + 0) ∧
      (0 - M * ((A.u l : ℕ) : ℝ) ≤ f1 l) ∧
      (f1 l ≤ 0 + M * ((A.u l : ℕ) : ℝ) + 0)) :
    |(∑ l ∈ leafNodes treeDepth, f0 l) /
          (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) * (1 - ((D.y i : ℕ) : ℝ))) -
        (∑ l ∈ leafNodes treeDepth, f1 l) /
          (∑ i : Fin n, ((D.s i : ℕ) : ℝ) * (1 - ((D.y i : ℕ) : ℝ)))| =
      empFprDiff D.toIncompleteDataset (A.toMIATree hd).predict := by
  let T := A.toMIATree hd
  have hb0 := leaf_bigM_sum_bounds (hd := hd) (εF := 0) hε hCore f0
    (fun i ↦ (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ))) (fun _ ↦ 0)
    (fun l hl ↦ by
      obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := hleaf l hl
      exact ⟨h1, h2, by simpa using h3, by simpa using h4⟩)
  have hb1 := leaf_bigM_sum_bounds (hd := hd) (εF := 0) hε hCore f1
    (fun i ↦ (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ)) (fun _ ↦ 0)
    (fun l hl ↦ by
      obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hleaf l hl
      exact ⟨h5, h6, by simpa using h7, by simpa using h8⟩)
  have hsum0 : ∑ l ∈ leafNodes treeDepth, f0 l =
      groupClassErrorCount D.toIncompleteDataset T.predict 0 0 := by
    have heq : ∑ l ∈ leafNodes treeDepth, f0 l = ∑ i : Fin n,
        (if T.predict (D.toIncompleteSample i) = 1 then
          (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) else 0) := by linarith [hb0.1, hb0.2]
    rw [heq, groupClassErrorCount_def]
    simp only [Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      Dataset.toIncompleteDataset_s]
    exact Finset.sum_congr rfl fun i _ ↦ fpr0_indicator_eq _ _ _
  have hsum1 : ∑ l ∈ leafNodes treeDepth, f1 l =
      groupClassErrorCount D.toIncompleteDataset T.predict 1 0 := by
    have heq : ∑ l ∈ leafNodes treeDepth, f1 l = ∑ i : Fin n,
        (if T.predict (D.toIncompleteSample i) = 1 then
          (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) else 0) := by linarith [hb1.1, hb1.2]
    rw [heq, groupClassErrorCount_def]
    simp only [Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      Dataset.toIncompleteDataset_s]
    exact Finset.sum_congr rfl fun i _ ↦ fpr1_indicator_eq _ _ _
  have hden0 : groupLabelCount D.toIncompleteDataset 0 0 =
      ∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) * (1 - ((D.y i : ℕ) : ℝ)) := by
    rw [groupLabelCount_def]
    simp only [Dataset.toIncompleteDataset_s, Dataset.toIncompleteDataset_y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases fin_two_eq_zero_or_one (D.s i) with hs | hs <;>
      rcases fin_two_eq_zero_or_one (D.y i) with hy | hy <;> simp [hs, hy]
  have hden1 : groupLabelCount D.toIncompleteDataset 1 0 =
      ∑ i : Fin n, ((D.s i : ℕ) : ℝ) * (1 - ((D.y i : ℕ) : ℝ)) := by
    rw [groupLabelCount_def]
    simp only [Dataset.toIncompleteDataset_s, Dataset.toIncompleteDataset_y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases fin_two_eq_zero_or_one (D.s i) with hs | hs <;>
      rcases fin_two_eq_zero_or_one (D.y i) with hy | hy <;> simp [hs, hy]
  rw [empFprDiff_def, hsum0, hsum1, hden0, hden1]

/-- Under `RepairedCoreConstraints` and exact (`ε = 0`) leaf FNR-difference bounds, the linearized
FNR difference equals `empFnrDiff`. -/
theorem repaired_mip_fnr_diff_eq {M ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hCore : RepairedCoreConstraints M ε D A) {f0 f1 : ℕ → ℝ}
    (hleaf : ∀ l ∈ leafNodes treeDepth,
      (0 - M * (1 - ((A.u l : ℕ) : ℝ)) ≤ f0 l) ∧
      (f0 l ≤ 0 + M * (1 - ((A.u l : ℕ) : ℝ)) + 0) ∧
      (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
          M * ((A.u l : ℕ) : ℝ) ≤ f0 l) ∧
      (f0 l ≤ ∑ i : Fin n,
          ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
          M * ((A.u l : ℕ) : ℝ) + 0) ∧
      (0 - M * (1 - ((A.u l : ℕ) : ℝ)) ≤ f1 l) ∧
      (f1 l ≤ 0 + M * (1 - ((A.u l : ℕ) : ℝ)) + 0) ∧
      (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
          M * ((A.u l : ℕ) : ℝ) ≤ f1 l) ∧
      (f1 l ≤ ∑ i : Fin n,
          ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
          M * ((A.u l : ℕ) : ℝ) + 0)) :
    |(∑ l ∈ leafNodes treeDepth, f0 l) /
          (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) * ((D.y i : ℕ) : ℝ)) -
        (∑ l ∈ leafNodes treeDepth, f1 l) /
          (∑ i : Fin n, ((D.s i : ℕ) : ℝ) * ((D.y i : ℕ) : ℝ))| =
      empFnrDiff D.toIncompleteDataset (A.toMIATree hd).predict := by
  let T := A.toMIATree hd
  have hb0 := leaf_bigM_sum_bounds (hd := hd) (εF := 0) hε hCore f0
    (fun _ ↦ 0) (fun i ↦ ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)))
    (fun l hl ↦ by
      obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := hleaf l hl
      exact ⟨by simpa using h1, by simpa using h2, h3, h4⟩)
  have hb1 := leaf_bigM_sum_bounds (hd := hd) (εF := 0) hε hCore f1
    (fun _ ↦ 0) (fun i ↦ ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ))
    (fun l hl ↦ by
      obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hleaf l hl
      exact ⟨by simpa using h5, by simpa using h6, h7, h8⟩)
  have hsum0 : ∑ l ∈ leafNodes treeDepth, f0 l =
      groupClassErrorCount D.toIncompleteDataset T.predict 0 1 := by
    have heq : ∑ l ∈ leafNodes treeDepth, f0 l = ∑ i : Fin n,
        (if T.predict (D.toIncompleteSample i) = 1 then 0 else
          ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ))) := by linarith [hb0.1, hb0.2]
    rw [heq, groupClassErrorCount_def]
    simp only [Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      Dataset.toIncompleteDataset_s]
    exact Finset.sum_congr rfl fun i _ ↦ fnr0_indicator_eq _ _ _
  have hsum1 : ∑ l ∈ leafNodes treeDepth, f1 l =
      groupClassErrorCount D.toIncompleteDataset T.predict 1 1 := by
    have heq : ∑ l ∈ leafNodes treeDepth, f1 l = ∑ i : Fin n,
        (if T.predict (D.toIncompleteSample i) = 1 then 0 else
          ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ)) := by linarith [hb1.1, hb1.2]
    rw [heq, groupClassErrorCount_def]
    simp only [Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      Dataset.toIncompleteDataset_s]
    exact Finset.sum_congr rfl fun i _ ↦ fnr1_indicator_eq _ _ _
  have hden0 : groupLabelCount D.toIncompleteDataset 0 1 =
      ∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) * ((D.y i : ℕ) : ℝ) := by
    rw [groupLabelCount_def]
    simp only [Dataset.toIncompleteDataset_s, Dataset.toIncompleteDataset_y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases fin_two_eq_zero_or_one (D.s i) with hs | hs <;>
      rcases fin_two_eq_zero_or_one (D.y i) with hy | hy <;> simp [hs, hy]
  have hden1 : groupLabelCount D.toIncompleteDataset 1 1 =
      ∑ i : Fin n, ((D.s i : ℕ) : ℝ) * ((D.y i : ℕ) : ℝ) := by
    rw [groupLabelCount_def]
    simp only [Dataset.toIncompleteDataset_s, Dataset.toIncompleteDataset_y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases fin_two_eq_zero_or_one (D.s i) with hs | hs <;>
      rcases fin_two_eq_zero_or_one (D.y i) with hy | hy <;> simp [hs, hy]
  rw [empFnrDiff_def, hsum0, hsum1, hden0, hden1]

/-- Empirical loss identity and group-fairness lower bound for the repaired MILP across all four
metrics in `FairnessMetric` under exact upper/lower big-M fairness bounds and positive group/label
denominators: $\frac{1}{n} \sum_{\ell \in \mathcal{L}_D} \mathrm{loss}(\ell) =
\ell(\mathcal{D}, T.\mathrm{predict})$ (with $n > 0$) and
$\ell_{\mathrm{fair}} \ge \ell_{\mathrm{fair}}^{\mathrm{emp}}(\mathrm{metric}, \mathcal{D},
T.\mathrm{predict})$. -/
theorem repaired_mip_loss_and_fairness_bounds (metric : FairnessMetric) {M ε : ℝ}
    (hd : 0 < d) (hε : 0 < ε) {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hDenom : HasPosMetricDenoms metric D.toIncompleteDataset)
    (hCore : RepairedCoreConstraints M ε D A)
    (hFair : ExactMetricFairnessConstraints metric M D A) :
    0 < n ∧
      ((∑ l ∈ leafNodes treeDepth, A.loss l) / (n : ℝ) =
        empZeroOneLoss D.toIncompleteDataset (A.toMIATree hd).predict) ∧
      empFairnessReg metric D.toIncompleteDataset (A.toMIATree hd).predict ≤ A.lFair := by
  have hn : 0 < n := pos_samples_of_hasPosMetricDenoms hDenom
  refine ⟨hn, ?_, ?_⟩
  · rw [empZeroOneLoss_eq_sum_div, Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      repaired_mip_total_loss_eq hd hε hCore]
  cases metric with
  | accuracyDiff =>
    obtain ⟨hleaf, hge1, hge2⟩ := hFair
    rw [empFairnessReg_accuracyDiff, ← repaired_mip_acc_diff_eq hd hε hCore hleaf]
    exact abs_le.mpr ⟨by linarith, hge1⟩
  | fprDiff =>
    obtain ⟨hleaf, hge1, hge2⟩ := hFair
    rw [empFairnessReg_fprDiff, ← repaired_mip_fpr_diff_eq hd hε hCore hleaf]
    exact abs_le.mpr ⟨by linarith, hge1⟩
  | fnrDiff =>
    obtain ⟨hleaf, hge1, hge2⟩ := hFair
    rw [empFairnessReg_fnrDiff, ← repaired_mip_fnr_diff_eq hd hε hCore hleaf]
    exact abs_le.mpr ⟨by linarith, hge1⟩
  | equalizedOdds =>
    obtain ⟨fFpr0, fFpr1, lFpr, fFnr0, fFnr1, lFnr, ⟨hleafFpr, hFpr1, hFpr2⟩,
      ⟨hleafFnr, hFnr1, hFnr2⟩, hSum⟩ := hFair
    have h1 : empFprDiff D.toIncompleteDataset (A.toMIATree hd).predict ≤ lFpr := by
      rw [← repaired_mip_fpr_diff_eq hd hε hCore hleafFpr]
      exact abs_le.mpr ⟨by linarith, hFpr1⟩
    have h2 : empFnrDiff D.toIncompleteDataset (A.toMIATree hd).predict ≤ lFnr := by
      rw [← repaired_mip_fnr_diff_eq hd hε hCore hleafFnr]
      exact abs_le.mpr ⟨by linarith, hFnr1⟩
    rw [empFairnessReg_equalizedOdds]
    linarith

/-- Perturbed fairness lower bound for `RepairedProgram1Constraints` with positive upper-bound
tolerance $\varepsilon > 0$ and nonempty sensitive groups: `A.lFair` approximates
`empAccuracyDiff` up to at most $\varepsilon \cdot 2^D (1 / N_0 + 1 / N_1)$. -/
theorem repaired_mip_fairness_eps_bound {M ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {D : Dataset n d} {A : MIPAssignment n d treeDepth}
    (hProg : RepairedProgram1Constraints M ε D A)
    (hN0 : 0 < groupCount D.toIncompleteDataset 0)
    (hN1 : 0 < groupCount D.toIncompleteDataset 1) :
    0 < n ∧
      ((∑ l ∈ leafNodes treeDepth, A.loss l) / (n : ℝ) =
        empZeroOneLoss D.toIncompleteDataset (A.toMIATree hd).predict) ∧
      empAccuracyDiff D.toIncompleteDataset (A.toMIATree hd).predict -
          ε * (2 ^ treeDepth : ℝ) *
            (1 / groupCount D.toIncompleteDataset 0 +
              1 / groupCount D.toIncompleteDataset 1) ≤ A.lFair := by
  have hn : 0 < n := pos_samples_of_hasPosMetricDenoms (metric := .accuracyDiff) ⟨hN0, hN1⟩
  obtain ⟨hCore, hleaf, hge1, hge2⟩ := hProg
  refine ⟨hn, ?_, ?_⟩
  · rw [empZeroOneLoss_eq_sum_div, Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      repaired_mip_total_loss_eq hd hε hCore]
  let T := A.toMIATree hd
  have hb0 := leaf_bigM_sum_bounds (hd := hd) (εF := ε) hε hCore A.f0
    (fun i ↦ (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)))
    (fun i ↦ ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)))
    (fun l hl ↦ by
      obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := hleaf l hl
      exact ⟨h1, h2, h3, h4⟩)
  have hb1 := leaf_bigM_sum_bounds (hd := hd) (εF := ε) hε hCore A.f1
    (fun i ↦ (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ))
    (fun i ↦ ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ))
    (fun l hl ↦ by
      obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hleaf l hl
      exact ⟨h5, h6, h7, h8⟩)
  have hE0_eq : (∑ i : Fin n,
      (if T.predict (D.toIncompleteSample i) = 1 then
        (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) else
        ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)))) =
      groupErrorCount D.toIncompleteDataset T.predict 0 := by
    rw [groupErrorCount_def]
    simp only [Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      Dataset.toIncompleteDataset_s]
    exact Finset.sum_congr rfl fun i _ ↦ err0_indicator_eq _ _ _
  have hE1_eq : (∑ i : Fin n,
      (if T.predict (D.toIncompleteSample i) = 1 then
        (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) else
        ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ))) =
      groupErrorCount D.toIncompleteDataset T.predict 1 := by
    rw [groupErrorCount_def]
    simp only [Dataset.toIncompleteDataset_x, Dataset.toIncompleteDataset_y,
      Dataset.toIncompleteDataset_s]
    exact Finset.sum_congr rfl fun i _ ↦ err1_indicator_eq _ _ _
  rw [hE0_eq] at hb0
  rw [hE1_eq] at hb1
  have hden0 : ∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) = groupCount D.toIncompleteDataset 0 := by
    simpa [Dataset.toIncompleteDataset_s] using (groupCount_zero_eq_sum D.toIncompleteDataset).symm
  have hden1 : ∑ i : Fin n, ((D.s i : ℕ) : ℝ) = groupCount D.toIncompleteDataset 1 := by
    simpa [Dataset.toIncompleteDataset_s] using (groupCount_one_eq_sum D.toIncompleteDataset).symm
  rw [hden0] at hge1 hge2
  rw [hden1] at hge1 hge2
  have hdiv0_lb := div_le_div_of_nonneg_right hb0.1 hN0.le
  have hdiv0_ub : (∑ l ∈ leafNodes treeDepth, A.f0 l) / groupCount D.toIncompleteDataset 0 ≤
      groupErrorCount D.toIncompleteDataset T.predict 0 / groupCount D.toIncompleteDataset 0 +
        ε * (2 ^ treeDepth : ℝ) * (1 / groupCount D.toIncompleteDataset 0) := by
    calc (∑ l ∈ leafNodes treeDepth, A.f0 l) / groupCount D.toIncompleteDataset 0
        ≤ (groupErrorCount D.toIncompleteDataset T.predict 0 + ε * (2 ^ treeDepth : ℝ)) /
            groupCount D.toIncompleteDataset 0 :=
          div_le_div_of_nonneg_right hb0.2 hN0.le
      _ = groupErrorCount D.toIncompleteDataset T.predict 0 /
            groupCount D.toIncompleteDataset 0 +
            ε * (2 ^ treeDepth : ℝ) * (1 / groupCount D.toIncompleteDataset 0) := by
          rw [add_div, ← div_eq_mul_one_div]
  have hdiv1_lb := div_le_div_of_nonneg_right hb1.1 hN1.le
  have hdiv1_ub : (∑ l ∈ leafNodes treeDepth, A.f1 l) / groupCount D.toIncompleteDataset 1 ≤
      groupErrorCount D.toIncompleteDataset T.predict 1 / groupCount D.toIncompleteDataset 1 +
        ε * (2 ^ treeDepth : ℝ) * (1 / groupCount D.toIncompleteDataset 1) := by
    calc (∑ l ∈ leafNodes treeDepth, A.f1 l) / groupCount D.toIncompleteDataset 1
        ≤ (groupErrorCount D.toIncompleteDataset T.predict 1 + ε * (2 ^ treeDepth : ℝ)) /
            groupCount D.toIncompleteDataset 1 :=
          div_le_div_of_nonneg_right hb1.2 hN1.le
      _ = groupErrorCount D.toIncompleteDataset T.predict 1 /
            groupCount D.toIncompleteDataset 1 +
            ε * (2 ^ treeDepth : ℝ) * (1 / groupCount D.toIncompleteDataset 1) := by
          rw [add_div, ← div_eq_mul_one_div]
  have hpos_pad0 : 0 ≤ ε * (2 ^ treeDepth : ℝ) * (1 / groupCount D.toIncompleteDataset 0) :=
    mul_nonneg (mul_nonneg hε.le (by positivity)) (one_div_nonneg.mpr hN0.le)
  have hpos_pad1 : 0 ≤ ε * (2 ^ treeDepth : ℝ) * (1 / groupCount D.toIncompleteDataset 1) :=
    mul_nonneg (mul_nonneg hε.le (by positivity)) (one_div_nonneg.mpr hN1.le)
  rw [empAccuracyDiff_def]
  rcases le_or_gt
      (groupErrorCount D.toIncompleteDataset T.predict 0 / groupCount D.toIncompleteDataset 0 -
        groupErrorCount D.toIncompleteDataset T.predict 1 / groupCount D.toIncompleteDataset 1) 0
      with hneg | hpos
  · rw [abs_of_nonpos hneg]
    linarith
  · rw [abs_of_pos hpos]
    linarith

end RepairedSoundness

end Papers.arxiv_2109_10431
