module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongeun Kim, Sven Leyffer, Prasanna
   Balaprakash, "Learning Symbolic Expressions: Mixed-Integer Formulations, Cuts, and
   Heuristics", arXiv:2102.08351 (v2), https://arxiv.org/abs/2102.08351. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08351.MultiChoiceValueBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Tree Construction Heuristic (STreCH)

Formalizes Section 3 (`\label{sec:sr-heuristic}`, Figures 6--7, Equations `(14a)--(14b)`, and
Algorithms 1--3) of `arXiv:2102.08351v2`:
- **Motivating rational approximation (`fig:movitation`)**: `motivating_rational_approx`.
- **Expression-tree distance `(14a)` and `k`-neighborhoods `(14b)` (`sec:heur-basic`)**:
  `treeDist`, `kNeighborhood`, bilinear form `treeDist_eq_bilinear`, combinatorial disagreement
  count `treeDist_eq_card_diffAssignNodes`, metric axioms (`treeDist_self`, `treeDist_eq_zero_iff`,
  `treeDist_symm`, `treeDist_triangle`), and Figure 7 witness `fig7_neighbor_distance_three`.
- **Top-tree ancestor fixing (`sec:heur-fast`)**: `betaFixedNodes`, `SatisfiesBetaFix`, nonleaf
  characterization `mem_betaFixedNodes_one_iff`, and monotonicity (`betaFixedNodes_antitone`,
  `satisfiesBetaFix_mono`).
- **Algorithms 1--3 (`ResMINLP`, `Improve`, `STreCH`)**: `SatisfiesRestrictedMINLP`,
  `incumbent_mem_restrictedMINLP`, `subtree_zeroExtend_preserves_core`, `improve_shell_union`,
  well-founded `runImprove` and `runSTreCH`, feasibility preservation (`runImprove_feasible`,
  `runSTreCH_feasible`), and monotone MSE descent (`runImprove_mse_le`, `runSTreCH_mse_le`).

## Main declarations

- `Papers.«arxiv-2102.08351».motivating_rational_approx`, `Papers.«arxiv-2102.08351».treeDist`,
  `Papers.«arxiv-2102.08351».kNeighborhood`, `Papers.«arxiv-2102.08351».diffAssignNodes`,
  `Papers.«arxiv-2102.08351».treeDist_eq_bilinear`,
  `Papers.«arxiv-2102.08351».treeDist_eq_card_diffAssignNodes`,
  `Papers.«arxiv-2102.08351».fig7_neighbor_distance_three`,
  `Papers.«arxiv-2102.08351».betaFixedNodes`, `Papers.«arxiv-2102.08351».SatisfiesBetaFix`,
  `Papers.«arxiv-2102.08351».SatisfiesRestrictedMINLP`,
  `Papers.«arxiv-2102.08351».incumbent_mem_restrictedMINLP`,
  `Papers.«arxiv-2102.08351».subtree_zeroExtend_preserves_core`,
  `Papers.«arxiv-2102.08351».improve_shell_union`, `Papers.«arxiv-2102.08351».runImprove`,
  `Papers.«arxiv-2102.08351».runSTreCH`, `Papers.«arxiv-2102.08351».runImprove_feasible`,
  `Papers.«arxiv-2102.08351».runImprove_mse_le`, `Papers.«arxiv-2102.08351».runSTreCH_feasible`,
  `Papers.«arxiv-2102.08351».runSTreCH_mse_le`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec:sr-heuristic}`,
`(14a)--(14b)`, `\label{fig:movitation}`, `\label{fig:heur-neighbor}`, `\label{algo:MINLP}`,
`\label{algo:localsearch}`, `\label{algo:STreCH}`).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

/-! ### Motivating Rational Approximation -/

/-- Rational remainder identity and quadratic approximation bound on `[-1/2, 1/2]`. -/
theorem motivating_rational_approx :
    (∀ x : ℝ, x ≠ -1 →
      (1 - x + x ^ 2) / (1 + x) - (1 - x) / (1 + x) = x ^ 2 / (1 + x) ∧
      (1 + x) * ((1 - x + x ^ 2) / (1 + x) - (1 - x) / (1 + x)) = x ^ 2) ∧
    (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |(1 - x + x ^ 2) / (1 + x) - (1 - x) / (1 + x)| ≤ 2 * x ^ 2) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1x : 1 + x ≠ 0 := fun h ↦ hx (by linarith)
    have hdiff : (1 - x + x ^ 2) / (1 + x) - (1 - x) / (1 + x) = x ^ 2 / (1 + x) := by
      field_simp [h1x]; ring
    exact ⟨hdiff, by rw [hdiff, mul_div_cancel₀ _ h1x]⟩
  · have hpos : 0 < 1 + x := by linarith [hx.1]
    have hdiff : (1 - x + x ^ 2) / (1 + x) - (1 - x) / (1 + x) = x ^ 2 / (1 + x) := by
      field_simp [hpos.ne']; ring
    rw [hdiff, abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith [sq_nonneg x, hx.1]

/-! ### Expression-Tree Distance and `k`-Neighborhoods -/

section TreeDistance
variable {d : ℕ}

/-- Linear local-branching expression-tree distance $\delta(\bar{y}, y)$, invariant under scalar
constant changes `cBar ≠ c`. -/
noncomputable def treeDist (N : FullHeapTree) (P : Finset (ExprOp d)) (yBar y : AssignMap d) : ℝ :=
  (∑ n ∈ activeNodeSet N P yBar, (1 - y n (assignedOp P yBar n))) +
    ∑ n ∈ N.nodes \ activeNodeSet N P yBar, opSum y n (ExprOp.opSet P)

lemma treeDist_def (N : FullHeapTree) (P : Finset (ExprOp d)) (yBar y : AssignMap d) :
    treeDist N P yBar y = (∑ n ∈ activeNodeSet N P yBar, (1 - y n (assignedOp P yBar n))) +
      ∑ n ∈ N.nodes \ activeNodeSet N P yBar, opSum y n (ExprOp.opSet P) := rfl

/-- Set $\mathcal{NB}_k(\bar{y}) = \{y \mid \delta(\bar{y}, y) \le k\}$ of `k`-neighbors. -/
def kNeighborhood (N : FullHeapTree) (P : Finset (ExprOp d)) (yBar : AssignMap d) (k : ℝ) :
    Set (AssignMap d) := {y | treeDist N P yBar y ≤ k}

@[simp] lemma mem_kNeighborhood {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar y : AssignMap d}
    {k : ℝ} : y ∈ kNeighborhood N P yBar k ↔ treeDist N P yBar y ≤ k := Iff.rfl

/-- Nodes `n ∈ N.nodes` where `yBar` and `y` disagree on at least one `o ∈ ExprOp.opSet P`. -/
noncomputable def diffAssignNodes (N : FullHeapTree) (P : Finset (ExprOp d))
    (yBar y : AssignMap d) : Finset ℕ := by
  classical
  exact N.nodes.filter (fun n ↦ ∃ o ∈ ExprOp.opSet P, yBar n o ≠ y n o)

@[simp] lemma mem_diffAssignNodes {N : FullHeapTree} {P : Finset (ExprOp d)}
    {yBar y : AssignMap d} {n : ℕ} : n ∈ diffAssignNodes N P yBar y ↔
      n ∈ N.nodes ∧ ∃ o ∈ ExprOp.opSet P, yBar n o ≠ y n o := by
  classical simp [diffAssignNodes]

private lemma binary_other_eq_zero {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y) {n : ℕ} (hn : n ∈ N.nodes)
    {o o' : ExprOp d} (ho : o ∈ ExprOp.opSet P) (hyo : y n o = 1) (ho' : o' ∈ ExprOp.opSet P)
    (hne : o' ≠ o) : y n o' = 0 := by
  by_contra hne0
  have hyo' : y n o' = 1 := (hy.isBinary n o').eq_one_of_ne_zero hne0
  have hge : 1 ≤ opSum y n (ExprOp.opSet P) := by
    simpa [opSum_def, hyo] using Finset.single_le_sum (fun x _ ↦ hy.isValidRelaxY.nonneg n x) ho
  have hact : isActiveNode y P n :=
    isActiveNode_iff.mpr (le_antisymm ((satisfiesAtMostOneOp_iff.mp h1) n hn) hge)
  exact hne ((existsUnique_op_of_active hy h1 hn hact).unique ⟨ho', hyo'⟩ ⟨ho, hyo⟩)

/-- Choice-free bilinear representation of `treeDist` for at-most-one-operator binary `yBar`. -/
theorem treeDist_eq_bilinear {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar : AssignMap d}
    (hyBar : IsValidBinaryY N P yBar) (h1Bar : SatisfiesAtMostOneOp N P yBar) (y : AssignMap d) :
    treeDist N P yBar y =
      (∑ n ∈ activeNodeSet N P yBar, (1 - ∑ o ∈ ExprOp.opSet P, yBar n o * y n o)) +
        ∑ n ∈ N.nodes \ activeNodeSet N P yBar, opSum y n (ExprOp.opSet P) := by
  rw [treeDist_def]; congr 1; refine Finset.sum_congr rfl fun n hn_act ↦ ?_
  obtain ⟨hn, hact⟩ := mem_activeNodeSet.mp hn_act
  obtain ⟨hoBar, hyBar_o⟩ := assignedOp_spec hyBar h1Bar hn hact
  congr 1; symm; rw [Finset.sum_eq_single (assignedOp P yBar n)]
  · rw [hyBar_o, one_mul]
  · intro o ho hne; rw [binary_other_eq_zero hyBar h1Bar hn hoBar hyBar_o ho hne, zero_mul]
  · exact fun hnot ↦ absurd hoBar hnot

/-- Exact combinatorial characterization: between at-most-one-operator binary assignments,
`treeDist` equals the cardinality of `diffAssignNodes` across operator/operand changes, node
additions, and node deletions. -/
theorem treeDist_eq_card_diffAssignNodes {N : FullHeapTree} {P : Finset (ExprOp d)}
    {yBar y : AssignMap d} (hyBar : IsValidBinaryY N P yBar)
    (h1Bar : SatisfiesAtMostOneOp N P yBar) (hy : IsValidBinaryY N P y)
    (h1 : SatisfiesAtMostOneOp N P y) :
    treeDist N P yBar y = ((diffAssignNodes N P yBar y).card : ℝ) := by
  classical
  let ind : ℕ → ℝ := fun n ↦ if n ∈ diffAssignNodes N P yBar y then 1 else 0
  have hact_term : ∀ n ∈ activeNodeSet N P yBar, 1 - y n (assignedOp P yBar n) = ind n := by
    intro n hn_act; obtain ⟨hn, hact⟩ := mem_activeNodeSet.mp hn_act
    obtain ⟨hoBar, hyBar_o⟩ := assignedOp_spec hyBar h1Bar hn hact; dsimp only [ind]
    rcases hy.isBinary n (assignedOp P yBar n) with hy0 | hy1
    · have hmem : n ∈ diffAssignNodes N P yBar y :=
        mem_diffAssignNodes.mpr ⟨hn, assignedOp P yBar n, hoBar, by linarith⟩
      rw [hy0, sub_zero, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    · have hnot : n ∉ diffAssignNodes N P yBar y := by
        rw [mem_diffAssignNodes]; rintro ⟨_, o, ho, hne_val⟩
        by_cases heo : o = assignedOp P yBar n
        · subst heo; exact hne_val (hyBar_o.trans hy1.symm)
        · exact hne_val ((binary_other_eq_zero hyBar h1Bar hn hoBar hyBar_o ho heo).trans
            (binary_other_eq_zero hy h1 hn hoBar hy1 ho heo).symm)
      rw [hy1, sub_self, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hinact_term : ∀ n ∈ N.nodes \ activeNodeSet N P yBar, opSum y n (ExprOp.opSet P) = ind n :=
    fun n hn_sdiff ↦ by
      obtain ⟨hn, hnot_mem⟩ := Finset.mem_sdiff.mp hn_sdiff
      have hnotBar : ¬ isActiveNode yBar P n := fun h ↦ hnot_mem (mem_activeNodeSet.mpr ⟨hn, h⟩)
      dsimp only [ind]; by_cases hact_y : isActiveNode y P n
      · obtain ⟨o, ⟨ho, hyo⟩, _⟩ := existsUnique_op_of_active hy h1 hn hact_y
        have hBar0 := op_eq_zero_of_not_active hyBar h1Bar hn hnotBar ho
        have hmem : n ∈ diffAssignNodes N P yBar y :=
          mem_diffAssignNodes.mpr ⟨hn, o, ho, by linarith⟩
        rw [isActiveNode_iff.mp hact_y, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      · have hy_all0 : ∀ o ∈ ExprOp.opSet P, y n o = 0 :=
          fun o ho ↦ op_eq_zero_of_not_active hy h1 hn hact_y ho
        have hnot : n ∉ diffAssignNodes N P yBar y := by
          rw [mem_diffAssignNodes]; rintro ⟨_, o, ho, hne_val⟩
          exact hne_val ((op_eq_zero_of_not_active hyBar h1Bar hn hnotBar ho).trans
            (hy_all0 o ho).symm)
        rw [opSum_def, Finset.sum_eq_zero hy_all0, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hsub : activeNodeSet N P yBar ⊆ N.nodes := fun n hn ↦ (mem_activeNodeSet.mp hn).1
  rw [treeDist_def, Finset.sum_congr rfl hact_term, Finset.sum_congr rfl hinact_term,
    add_comm, Finset.sum_sdiff hsub, Finset.sum_boole]
  have hfilt : N.nodes.filter (· ∈ diffAssignNodes N P yBar y) = diffAssignNodes N P yBar y := by
    ext n; simp [mem_diffAssignNodes]
  rw [hfilt]

/-- Nonnegativity of `treeDist N P yBar y` over the continuous relaxation `y ∈ [0, 1]^{|Y|}`. -/
theorem treeDist_nonneg_of_relax {N : FullHeapTree} {P : Finset (ExprOp d)}
    (yBar : AssignMap d) {y : AssignMap d} (hy : IsValidRelaxY N P y) :
    0 ≤ treeDist N P yBar y := by
  rw [treeDist_def]; refine add_nonneg (Finset.sum_nonneg fun n _ ↦ ?_)
    (Finset.sum_nonneg fun n _ ↦ opSum_nonneg_of_relax hy n _)
  obtain ⟨hy_box, hy_zero⟩ := isValidRelaxY_iff.mp hy
  by_cases hp : (n, assignedOp P yBar n) ∈ N.validPairs P
  · linarith [(hy_box _ hp).2]
  · rw [(zeroOutsideY_iff.mp hy_zero) n _ hp]; norm_num

/-- Reflexivity of `treeDist` on at-most-one-operator binary assignments. -/
theorem treeDist_self {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar : AssignMap d}
    (hyBar : IsValidBinaryY N P yBar) (h1Bar : SatisfiesAtMostOneOp N P yBar) :
    treeDist N P yBar yBar = 0 := by
  rw [treeDist_eq_card_diffAssignNodes hyBar h1Bar hyBar h1Bar]
  have hemp : diffAssignNodes N P yBar yBar = ∅ := by ext n; simp [mem_diffAssignNodes]
  simp [hemp]

/-- Zero-distance characterization on at-most-one-operator binary assignments. -/
theorem treeDist_eq_zero_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar y : AssignMap d}
    (hyBar : IsValidBinaryY N P yBar) (h1Bar : SatisfiesAtMostOneOp N P yBar)
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y) :
    treeDist N P yBar y = 0 ↔ ∀ n ∈ N.nodes, ∀ o ∈ ExprOp.opSet P, yBar n o = y n o := by
  rw [treeDist_eq_card_diffAssignNodes hyBar h1Bar hy h1, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun hall n hn o ho ↦ by_contra fun hne ↦ hall n (mem_diffAssignNodes.mpr ⟨hn, o, ho, hne⟩),
    fun hall n hmem ↦ let ⟨hn, o, ho, hne⟩ := mem_diffAssignNodes.mp hmem; hne (hall n hn o ho)⟩

/-- Symmetry of `treeDist` on at-most-one-operator binary assignments. -/
theorem treeDist_symm {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar y : AssignMap d}
    (hyBar : IsValidBinaryY N P yBar) (h1Bar : SatisfiesAtMostOneOp N P yBar)
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y) :
    treeDist N P yBar y = treeDist N P y yBar := by
  rw [treeDist_eq_card_diffAssignNodes hyBar h1Bar hy h1,
    treeDist_eq_card_diffAssignNodes hy h1 hyBar h1Bar]; congr 2; ext n
  simp only [mem_diffAssignNodes, ne_comm]

/-- Triangle inequality for `treeDist` on at-most-one-operator binary assignments. -/
theorem treeDist_triangle {N : FullHeapTree} {P : Finset (ExprOp d)} {y₁ y₂ y₃ : AssignMap d}
    (hy₁ : IsValidBinaryY N P y₁) (h1₁ : SatisfiesAtMostOneOp N P y₁)
    (hy₂ : IsValidBinaryY N P y₂) (h1₂ : SatisfiesAtMostOneOp N P y₂)
    (hy₃ : IsValidBinaryY N P y₃) (h1₃ : SatisfiesAtMostOneOp N P y₃) :
    treeDist N P y₁ y₃ ≤ treeDist N P y₁ y₂ + treeDist N P y₂ y₃ := by
  classical
  rw [treeDist_eq_card_diffAssignNodes hy₁ h1₁ hy₃ h1₃,
    treeDist_eq_card_diffAssignNodes hy₁ h1₁ hy₂ h1₂,
    treeDist_eq_card_diffAssignNodes hy₂ h1₂ hy₃ h1₃]
  have hsub : diffAssignNodes N P y₁ y₃ ⊆
      diffAssignNodes N P y₁ y₂ ∪ diffAssignNodes N P y₂ y₃ := fun n hn ↦ by
    obtain ⟨hmem, o, ho, hne13⟩ := mem_diffAssignNodes.mp hn
    rw [Finset.mem_union, mem_diffAssignNodes, mem_diffAssignNodes]
    exact if h12 : y₁ n o = y₂ n o then Or.inr ⟨hmem, o, ho, fun h23 ↦ hne13 (h12.trans h23)⟩
      else Or.inl ⟨hmem, o, ho, h12⟩
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Every at-most-one-operator binary incumbent belongs to its own `k`-neighborhood for `0 ≤ k`. -/
theorem self_mem_kNeighborhood {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar : AssignMap d}
    (hyBar : IsValidBinaryY N P yBar) (h1Bar : SatisfiesAtMostOneOp N P yBar) {k : ℝ}
    (hk : 0 ≤ k) : yBar ∈ kNeighborhood N P yBar k := by
  rw [mem_kNeighborhood, treeDist_self hyBar h1Bar]; exact hk

/-- Monotonicity of `k`-neighborhoods in the radius `k`. -/
theorem kNeighborhood_mono {N : FullHeapTree} {P : Finset (ExprOp d)} (yBar : AssignMap d)
    {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) : kNeighborhood N P yBar k₁ ⊆ kNeighborhood N P yBar k₂ :=
  fun _ hy ↦ le_trans hy hk

/-- Witness for the two expression trees `2.0 / x_1` and `1.5 / (x_1 * x_2)` on `completeTree 2`
with `P = {.mul, .div}`: their constant values differ at node `2`, their node-assignment
disagreements are `{3, 6, 7}`, and their tree distance is `3`. -/
theorem fig7_neighbor_distance_three :
    let N := FullHeapTree.completeTree 2
    let P : Finset (ExprOp 2) := {.mul, .div}
    let yA : AssignMap 2 := fun n o ↦
      if (n = 1 ∧ o = .div) ∨ (n = 2 ∧ o = .cst) ∨ (n = 3 ∧ o = .var 0) then 1 else 0
    let cA : ℕ → ℝ := fun n ↦ if n = 2 then 2.0 else 0
    let yB : AssignMap 2 := fun n o ↦
      if (n = 1 ∧ o = .div) ∨ (n = 2 ∧ o = .cst) ∨ (n = 3 ∧ o = .mul) ∨
          (n = 6 ∧ o = .var 0) ∨ (n = 7 ∧ o = .var 1) then 1 else 0
    let cB : ℕ → ℝ := fun n ↦ if n = 2 then 1.5 else 0
    IsValidBinaryY N P yA ∧ SatisfiesImprovedTree N P yA ∧
    IsValidBinaryY N P yB ∧ SatisfiesImprovedTree N P yB ∧
    (∀ x : Fin 2 → ℝ, (extractSymExpr N P yA cA 1).eval x = 2.0 / x 0) ∧
    (∀ x : Fin 2 → ℝ, (extractSymExpr N P yB cB 1).eval x = 1.5 / (x 0 * x 1)) ∧
    cA 2 ≠ cB 2 ∧ diffAssignNodes N P yA yB = {3, 6, 7} ∧ treeDist N P yA yB = 3 := by
  intro N P yA cA yB cB
  have hnodes : N.nodes = {1, 2, 3, 4, 5, 6, 7} := by decide
  have hnt : N.nonterminals = {1, 2, 3} := by decide
  have hterm : N.terminals = {4, 5, 6, 7} := by decide
  have hbin : ExprOp.binSet P = {.mul, .div} := by ext o; cases o <;> simp [P]
  have hun : ExprOp.unSet P = ∅ := by ext o; cases o <;> simp [P]
  have hleaf : ExprOp.leafSet 2 = {.cst, .var 0, .var 1} := by
    ext o; cases o with | var j => fin_cases j <;> simp | _ => simp
  have hop : ExprOp.opSet P = {.mul, .div, .cst, .var 0, .var 1} := by
    rw [ExprOp.opSet_def, hbin, hun, hleaf]; ext o; simp; tauto
  have hyA : IsValidBinaryY N P yA := by
    rw [isValidBinaryY_iff, zeroOutsideY_iff]
    refine ⟨fun _ _ ↦ by dsimp only [yA]; split_ifs <;>
        [exact Optimization.isBinary_one; exact Optimization.isBinary_zero], fun n o hnot ↦ ?_⟩
    dsimp only [yA]; split_ifs with h
    · exfalso; apply hnot; rw [FullHeapTree.mem_validPairs, hnt, hterm, hop, hleaf]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rfl
  have hyB : IsValidBinaryY N P yB := by
    rw [isValidBinaryY_iff, zeroOutsideY_iff]
    refine ⟨fun _ _ ↦ by dsimp only [yB]; split_ifs <;>
        [exact Optimization.isBinary_one; exact Optimization.isBinary_zero], fun n o hnot ↦ ?_⟩
    dsimp only [yB]; split_ifs with h
    · exfalso; apply hnot; rw [FullHeapTree.mem_validPairs, hnt, hterm, hop, hleaf]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rfl
  have htreeA : SatisfiesImprovedTree N P yA := by
    rw [satisfiesImprovedTree_iff, satisfiesAtMostOneOp_iff, satisfiesAtLeastOneVar_iff]
    exact ⟨fun n hn ↦ by rw [hnodes] at hn; fin_cases hn <;> simp [opSum_def, hop, yA],
      by simp only [hnodes, Fin.sum_univ_two]; norm_num [yA],
      fun n hn ↦ by rw [hnt] at hn; fin_cases hn <;> simp [opSum_def, hbin, hun, hop, yA],
      fun n hn ↦ by rw [hnt] at hn; fin_cases hn <;> simp [opSum_def, hbin, hop, yA]⟩
  have htreeB : SatisfiesImprovedTree N P yB := by
    rw [satisfiesImprovedTree_iff, satisfiesAtMostOneOp_iff, satisfiesAtLeastOneVar_iff]
    exact ⟨fun n hn ↦ by rw [hnodes] at hn; fin_cases hn <;> simp [opSum_def, hop, yB],
      by simp only [hnodes, Fin.sum_univ_two]; norm_num [yB],
      fun n hn ↦ by rw [hnt] at hn; fin_cases hn <;> simp [opSum_def, hbin, hun, hop, yB],
      fun n hn ↦ by rw [hnt] at hn; fin_cases hn <;> simp [opSum_def, hbin, hop, yB]⟩
  have h1A := (satisfiesImprovedTree_iff.mp htreeA).1
  have h1B := (satisfiesImprovedTree_iff.mp htreeB).1
  have hevalA : ∀ x : Fin 2 → ℝ, (extractSymExpr N P yA cA 1).eval x = 2.0 / x 0 := fun x ↦ by
    rw [extractSymExpr_eq_binary (o := .div) hyA h1A cA (by simp [hnt]) (by simp [hop])
        (by simp [yA]) rfl, extractSymExpr_eq_cst hyA h1A cA (by simp [hnodes]) (by simp [hop])
        (by simp [yA]), extractSymExpr_eq_var hyA h1A cA (by simp [hnodes]) 0 (by simp [hop])
        (by simp [yA])]; simp [cA]
  have hevalB : ∀ x : Fin 2 → ℝ, (extractSymExpr N P yB cB 1).eval x = 1.5 / (x 0 * x 1) :=
    fun x ↦ by
      rw [extractSymExpr_eq_binary (o := .div) hyB h1B cB (by simp [hnt]) (by simp [hop])
          (by simp [yB]) rfl, extractSymExpr_eq_cst hyB h1B cB (by simp [hnodes]) (by simp [hop])
          (by simp [yB]), extractSymExpr_eq_binary (o := .mul) hyB h1B cB (by simp [hnt])
          (by simp [hop]) (by simp [yB]) rfl, extractSymExpr_eq_var hyB h1B cB (by simp [hnodes])
          0 (by simp [hop]) (by simp [yB]), extractSymExpr_eq_var hyB h1B cB (by simp [hnodes]) 1
          (by simp [hop]) (by simp [yB])]; simp [cB]
  have hdiff : diffAssignNodes N P yA yB = {3, 6, 7} := by
    ext n; rw [mem_diffAssignNodes, hnodes, hop]
    by_cases hn : n ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)
    · fin_cases hn <;> simp [yA, yB]
    · simp [hn, show n ∉ ({3, 6, 7} : Finset ℕ) from fun h ↦ hn (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega)]
  refine ⟨hyA, htreeA, hyB, htreeB, hevalA, hevalB, by norm_num [cA, cB], hdiff, ?_⟩
  rw [treeDist_eq_card_diffAssignNodes hyA h1A hyB h1B, hdiff]; norm_num
end TreeDistance

/-! ### Top-Tree Ancestor Fixing (`β`-Fixing) -/

section BetaFixing
variable {d : ℕ}

/-- Active incumbent nodes having an active descendant at the `β`-th lower generation. -/
noncomputable def betaFixedNodes (N : FullHeapTree) (P : Finset (ExprOp d))
    (yBar : AssignMap d) (β : ℕ) : Finset ℕ := by
  classical
  exact (activeNodeSet N P yBar).filter (fun n ↦ ∃ m ∈ activeNodeSet N P yBar, m / 2 ^ β = n)

@[simp] lemma mem_betaFixedNodes {N : FullHeapTree} {P : Finset (ExprOp d)}
    {yBar : AssignMap d} {β n : ℕ} : n ∈ betaFixedNodes N P yBar β ↔
      n ∈ activeNodeSet N P yBar ∧ ∃ m ∈ activeNodeSet N P yBar, m / 2 ^ β = n := by
  classical simp [betaFixedNodes]

/-- Top-tree fixing constraint fixing `y n o = yBar n o` for `n ∈ betaFixedNodes N P yBar β`. -/
def SatisfiesBetaFix (N : FullHeapTree) (P : Finset (ExprOp d))
    (yBar : AssignMap d) (β : ℕ) (y : AssignMap d) : Prop :=
  ∀ n ∈ betaFixedNodes N P yBar β, ∀ o ∈ ExprOp.opSet P, y n o = yBar n o

lemma satisfiesBetaFix_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar y : AssignMap d}
    {β : ℕ} : SatisfiesBetaFix N P yBar β y ↔
      ∀ n ∈ betaFixedNodes N P yBar β, ∀ o ∈ ExprOp.opSet P, y n o = yBar n o := Iff.rfl

/-- Every incumbent satisfies its own `β`-fixing constraint. -/
theorem satisfiesBetaFix_self (N : FullHeapTree) (P : Finset (ExprOp d))
    (yBar : AssignMap d) (β : ℕ) : SatisfiesBetaFix N P yBar β yBar := fun _ _ _ _ ↦ rfl

/-- When `β = 1`, `betaFixedNodes N P yBar 1` consists of all active nonleaf operator nodes. -/
theorem mem_betaFixedNodes_one_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar : AssignMap d}
    (hyBar : IsValidBinaryY N P yBar) (htree : SatisfiesImprovedTree N P yBar) {n : ℕ} :
    n ∈ betaFixedNodes N P yBar 1 ↔
      n ∈ N.nonterminals ∧ isActiveNode yBar P n ∧ isActiveNode yBar P (2 * n + 1) := by
  obtain ⟨h1Bar, _, h7a, h7b⟩ := satisfiesImprovedTree_iff.mp htree
  rw [mem_betaFixedNodes, pow_one]; refine ⟨?_, fun ⟨hnt, hact_n, hact_rc⟩ ↦
    ⟨mem_activeNodeSet.mpr ⟨(FullHeapTree.mem_nonterminals.mp hnt).1, hact_n⟩, 2 * n + 1,
      mem_activeNodeSet.mpr ⟨(FullHeapTree.child_mem_of_nonterminal hnt).2, hact_rc⟩, by omega⟩⟩
  rintro ⟨hn_act, m, hm_act, hdiv⟩
  obtain ⟨hn, hact_n⟩ := mem_activeNodeSet.mp hn_act
  obtain ⟨hm, hact_m⟩ := mem_activeNodeSet.mp hm_act
  have hn_pos : 1 ≤ n := N.pos_mem n hn
  have hnt : n ∈ N.nonterminals :=
    hdiv ▸ (parent_active_of_improvedTree hyBar htree hm (by omega) hact_m).1
  refine ⟨hnt, hact_n, ?_⟩
  rcases (show m = 2 * n ∨ m = 2 * n + 1 by omega) with rfl | rfl
  · have hB1 := (h7b n hnt).trans (isActiveNode_iff.mp hact_m)
    have hBU_ge : 1 ≤ opSum yBar n (ExprOp.binSet P ∪ ExprOp.unSet P) := by
      rw [opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hB1]
      exact le_add_of_nonneg_right (opSum_nonneg_of_relax hyBar.isValidRelaxY n _)
    have hle := (satisfiesAtMostOneOp_iff.mp h1Bar) n hn; rw [opSum_bin_un_add_leaf] at hle
    have hBU_le : opSum yBar n (ExprOp.binSet P ∪ ExprOp.unSet P) ≤ 1 := by
      linarith [opSum_nonneg_of_relax hyBar.isValidRelaxY n (ExprOp.leafSet d)]
    exact isActiveNode_iff.mpr ((h7a n hnt).symm.trans (le_antisymm hBU_le hBU_ge))
  · exact hact_m

private lemma ancestor_active_of_improvedTree {N : FullHeapTree} {P : Finset (ExprOp d)}
    {yBar : AssignMap d} (hyBar : IsValidBinaryY N P yBar)
    (htree : SatisfiesImprovedTree N P yBar) :
    ∀ k m : ℕ, m ∈ activeNodeSet N P yBar → 1 ≤ m / 2 ^ k → m / 2 ^ k ∈ activeNodeSet N P yBar
  | 0, m, hm, _ => by simpa using hm
  | k + 1, m, hm, hpos => by
      have hdiv : m / 2 ^ (k + 1) = (m / 2 ^ k) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv] at hpos ⊢
      obtain ⟨hm'_nodes, hact'⟩ := mem_activeNodeSet.mp
        (ancestor_active_of_improvedTree hyBar htree k m hm (by omega))
      exact mem_activeNodeSet.mpr ⟨N.parent_mem _ hm'_nodes (by omega),
        (parent_active_of_improvedTree hyBar htree hm'_nodes (by omega) hact').2⟩

/-- Increasing `β` shrinks the set of fixed top-tree nodes. -/
theorem betaFixedNodes_antitone {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar : AssignMap d}
    (hyBar : IsValidBinaryY N P yBar) (htree : SatisfiesImprovedTree N P yBar) {β₁ β₂ : ℕ}
    (hβ : β₁ ≤ β₂) : betaFixedNodes N P yBar β₂ ⊆ betaFixedNodes N P yBar β₁ := fun n hn ↦ by
  obtain ⟨hn_act, m, hm_act, hdiv⟩ := mem_betaFixedNodes.mp hn
  have hn_pos : 1 ≤ n := N.pos_mem n (mem_activeNodeSet.mp hn_act).1
  have hsplit : (m / 2 ^ (β₂ - β₁)) / 2 ^ β₁ = n := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.sub_add_cancel hβ, hdiv]
  have hm'_pos : 1 ≤ m / 2 ^ (β₂ - β₁) := by
    by_contra hlt; rw [Nat.lt_one_iff.mp (not_le.mp hlt), Nat.zero_div] at hsplit; omega
  exact mem_betaFixedNodes.mpr ⟨hn_act, m / 2 ^ (β₂ - β₁),
    ancestor_active_of_improvedTree hyBar htree (β₂ - β₁) m hm_act hm'_pos, hsplit⟩

/-- Increasing `β` relaxes the top-tree fixing constraint and enlarges the search space. -/
theorem satisfiesBetaFix_mono {N : FullHeapTree} {P : Finset (ExprOp d)} {yBar y : AssignMap d}
    (hyBar : IsValidBinaryY N P yBar) (htree : SatisfiesImprovedTree N P yBar) {β₁ β₂ : ℕ}
    (hβ : β₁ ≤ β₂) (hfix : SatisfiesBetaFix N P yBar β₁ y) : SatisfiesBetaFix N P yBar β₂ y :=
  fun n hn ↦ hfix n (betaFixedNodes_antitone hyBar htree hβ hn)
end BetaFixing

/-! ### Restricted MINLP, Subtree Initialization, and Algorithms `Improve` and `STreCH` -/

section HeuristicAlgorithms
variable {nData d : ℕ}

/-- Feasible constraint system of `ResMINLP`: combines `SatisfiesImprovedMINLP` with the distance
shell `k₁ ≤ treeDist N P yBar y ≤ k₂` and top-tree ancestor fixing `SatisfiesBetaFix`. -/
def SatisfiesRestrictedMINLP (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) (cLo cUp vLo vUp ε : ℝ) (yBar : AssignMap d) (k₁ k₂ : ℝ) (β : ℕ)
    (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v ∧
  k₁ ≤ treeDist N P yBar y ∧ treeDist N P yBar y ≤ k₂ ∧ SatisfiesBetaFix N P yBar β y

lemma satisfiesRestrictedMINLP_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {yBar : AssignMap d} {k₁ k₂ : ℝ} {β : ℕ}
    {y : AssignMap d} {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ} :
    SatisfiesRestrictedMINLP N P x cLo cUp vLo vUp ε yBar k₁ k₂ β y c v ↔
      SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v ∧
      k₁ ≤ treeDist N P yBar y ∧ treeDist N P yBar y ≤ k₂ ∧
      SatisfiesBetaFix N P yBar β y := Iff.rfl

/-- Start-value feasibility: whenever `k₁ ≤ 0 ≤ k₂`, the incumbent `(yBar, cBar, vBar)` itself is a
feasible starting solution for `ResMINLP`. -/
theorem incumbent_mem_restrictedMINLP {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ}
    {yBar : AssignMap d} {cBar : ℕ → ℝ} {vBar : Fin nData → ℕ → ℝ}
    (hminlp : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε yBar cBar vBar)
    {k₁ k₂ : ℝ} (hk₁ : k₁ ≤ 0) (hk₂ : 0 ≤ k₂) (β : ℕ) :
    SatisfiesRestrictedMINLP N P x cLo cUp vLo vUp ε yBar k₁ k₂ β yBar cBar vBar := by
  have hyBar := (satisfiesImprovedMINLP_iff.mp hminlp).1
  have h1Bar := (satisfiesImprovedTree_iff.mp (satisfiesImprovedMINLP_iff.mp hminlp).2.2.1).1
  rw [satisfiesRestrictedMINLP_iff, treeDist_self hyBar h1Bar]
  exact ⟨hminlp, hk₁, hk₂, satisfiesBetaFix_self N P yBar β⟩

private lemma validPairs_mono {N_init N : FullHeapTree} {P : Finset (ExprOp d)}
    (hsub : N_init.nodes ⊆ N.nodes) : N_init.validPairs P ⊆ N.validPairs P := fun p hp ↦ by
  rw [FullHeapTree.mem_validPairs] at hp ⊢
  rcases hp with ⟨hnt, ho⟩ | ⟨ht, hl⟩
  · obtain ⟨hn, h2n⟩ := FullHeapTree.mem_nonterminals.mp hnt
    exact Or.inl ⟨FullHeapTree.mem_nonterminals.mpr ⟨hsub hn, hsub h2n⟩, ho⟩
  · have hn : p.1 ∈ N.nodes := hsub (FullHeapTree.mem_terminals.mp ht).1
    exact if h2n : 2 * p.1 ∈ N.nodes then
      Or.inl ⟨FullHeapTree.mem_nonterminals.mpr ⟨hn, h2n⟩,
        ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.mem_leafSet.mp hl))⟩
    else Or.inr ⟨FullHeapTree.mem_terminals.mpr ⟨hn, h2n⟩, hl⟩

private lemma outside_nonterminals_children_and_ops {N_init : FullHeapTree}
    {P : Finset (ExprOp d)} {y : AssignMap d} (hy : IsValidBinaryY N_init P y)
    {n : ℕ} (hn_pos : 1 ≤ n) (hnot : n ∉ N_init.nonterminals) :
    2 * n ∉ N_init.nodes ∧ 2 * n + 1 ∉ N_init.nodes ∧
      ∀ o : ExprOp d, o.isLeaf = false → y n o = 0 := by
  have h2n : 2 * n ∉ N_init.nodes := fun hmem ↦ hnot (FullHeapTree.mem_nonterminals.mpr
    ⟨by simpa [show (2 * n) / 2 = n by omega] using N_init.parent_mem _ hmem (by omega), hmem⟩)
  have h2n1 : 2 * n + 1 ∉ N_init.nodes := fun hmem ↦ h2n ((N_init.full_children n
    (by simpa [show (2 * n + 1) / 2 = n by omega] using N_init.parent_mem _ hmem (by omega))).mpr
      hmem)
  refine ⟨h2n, h2n1, fun o hleaf_f ↦ (zeroOutsideY_iff.mp (isValidBinaryY_iff.mp hy).2) n o ?_⟩
  rw [FullHeapTree.mem_validPairs]; rintro (⟨hnt, _⟩ | ⟨_, hl⟩)
  · exact hnot hnt
  · rw [ExprOp.mem_leafSet, hleaf_f] at hl; exact Bool.false_ne_true hl

/-- Lifting an initial expression-tree solution `(y, c, v)` from `N_init.nodes ⊆ N.nodes` vanishing
outside `N_init.nodes` preserves all core tree, box, variable, and operator constraints on `N`. -/
theorem subtree_zeroExtend_preserves_core {N_init N : FullHeapTree} {P : Finset (ExprOp d)}
    (hsub : N_init.nodes ⊆ N.nodes) {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ}
    {y : AssignMap d} {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ}
    (hy : IsValidBinaryY N_init P y) (hbox : SatisfiesBoxBounds N_init cLo cUp vLo vUp c v)
    (htree : SatisfiesImprovedTree N_init P y)
    (hvar : SatisfiesImprovedVarBounds N_init P x vLo vUp y v)
    (hop : SatisfiesOperatorValueConstrs N_init cLo cUp vLo vUp ε y c v)
    (hc0 : ∀ n, n ∉ N_init.nodes → c n = 0)
    (hv0 : ∀ i : Fin nData, ∀ n, n ∉ N_init.nodes → v i n = 0) :
    IsValidBinaryY N P y ∧ SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧
    SatisfiesImprovedTree N P y ∧ SatisfiesImprovedVarBounds N P x vLo vUp y v ∧
    SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v := by
  have hy0_out : ∀ n, n ∉ N_init.nodes → ∀ o, y n o = 0 := fun n hn o ↦
    (zeroOutsideY_iff.mp (isValidBinaryY_iff.mp hy).2) n o
      (fun hp ↦ hn (FullHeapTree.fst_mem_of_mem_validPairs hp))
  have hyN : IsValidBinaryY N P y := by
    rw [isValidBinaryY_iff, zeroOutsideY_iff]; exact ⟨fun p _ ↦ hy.isBinary p.1 p.2, fun n o hnot ↦
      (zeroOutsideY_iff.mp (isValidBinaryY_iff.mp hy).2) n o
        (fun hp ↦ hnot (validPairs_mono hsub hp))⟩
  obtain ⟨⟨hv_c, hc_0, h0_c, hc_v⟩, hc_box, hv_box⟩ := satisfiesBoxBounds_iff.mp hbox
  have hboxN : SatisfiesBoxBounds N cLo cUp vLo vUp c v := by
    rw [satisfiesBoxBounds_iff]
    exact ⟨⟨hv_c, hc_0, h0_c, hc_v⟩,
      fun n _ ↦ if hn : n ∈ N_init.nodes then hc_box n hn else by rw [hc0 n hn]; exact ⟨hc_0, h0_c⟩,
      fun i n _ ↦ if hn : n ∈ N_init.nodes then hv_box i n hn else
        by rw [hv0 i n hn]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨h1_init, hvar_init, h7a_init, h7b_init⟩ := satisfiesImprovedTree_iff.mp htree
  have htreeN : SatisfiesImprovedTree N P y := by
    rw [satisfiesImprovedTree_iff, satisfiesAtMostOneOp_iff, satisfiesAtLeastOneVar_iff]
    refine ⟨fun n _ ↦ if hn : n ∈ N_init.nodes then (satisfiesAtMostOneOp_iff.mp h1_init) n hn else
        by rw [opSum_def, Finset.sum_eq_zero fun o _ ↦ hy0_out n hn o]; norm_num,
      le_trans (satisfiesAtLeastOneVar_iff.mp hvar_init)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
          Finset.sum_nonneg fun j _ ↦ hy.isValidRelaxY.nonneg n (.var j)),
      fun n hnt ↦ if hn_nt : n ∈ N_init.nonterminals then h7a_init n hn_nt else ?_,
      fun n hnt ↦ if hn_nt : n ∈ N_init.nonterminals then h7b_init n hn_nt else ?_⟩
    · obtain ⟨_, h2n1, hno_op⟩ := outside_nonterminals_children_and_ops hy
        (N.pos_mem n (FullHeapTree.mem_nonterminals.mp hnt).1) hn_nt
      rw [opSum_def, Finset.sum_eq_zero fun o ho ↦ hno_op o (by
            rcases Finset.mem_union.mp ho with hb | hu
            · exact ExprOp.isLeaf_eq_false_of_isBinary (ExprOp.mem_binSet.mp hb).2
            · exact ExprOp.isLeaf_eq_false_of_isUnary (ExprOp.mem_unSet.mp hu).2),
          opSum_def, Finset.sum_eq_zero fun o _ ↦ hy0_out _ h2n1 o]
    · obtain ⟨h2n, _, hno_op⟩ := outside_nonterminals_children_and_ops hy
        (N.pos_mem n (FullHeapTree.mem_nonterminals.mp hnt).1) hn_nt
      rw [opSum_def, Finset.sum_eq_zero fun o ho ↦
            hno_op o (ExprOp.isLeaf_eq_false_of_isBinary (ExprOp.mem_binSet.mp ho).2),
          opSum_def, Finset.sum_eq_zero fun o _ ↦ hy0_out _ h2n o]
  have hvarN : SatisfiesImprovedVarBounds N P x vLo vUp y v := by
    rw [satisfiesImprovedVarBounds_iff]; intro i n _
    exact if hn : n ∈ N_init.nodes then (satisfiesImprovedVarBounds_iff.mp hvar) i n hn else by
      rw [hv0 i n hn, Finset.sum_eq_zero fun j _ ↦ by rw [hy0_out n hn (.var j), mul_zero],
          opSum_def, Finset.sum_eq_zero fun o _ ↦ hy0_out n hn o, hy0_out n hn .cst]; norm_num
  obtain ⟨hlit, hsqrt_pr⟩ := satisfiesOperatorValueConstrs_iff.mp hop
  rw [satisfiesLiteralOperatorValueConstrs_def] at hlit
  rcases hlit with ⟨hcst, hadd, hsub_op, hmul_op, hdiv_op, hsqrt_op, hexp_op, hlog_op, hsq_op⟩
  have hmin_le0 : min (vLo ^ 2) (min (vLo * vUp) (vUp ^ 2)) ≤ 0 :=
    le_trans (min_le_right _ _)
      (le_trans (min_le_left _ _) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hmax_nonneg : 0 ≤ max (vLo ^ 2) (vUp ^ 2) := le_trans (sq_nonneg vLo) (le_max_left _ _)
  have hv_out (i : Fin nData) {n : ℕ} (hnt : n ∈ N.nonterminals) (hn : n ∉ N_init.nonterminals) :
      (vLo ≤ v i n ∧ v i n ≤ vUp) ∧ (v i n) ^ 2 ≤ max (vLo ^ 2) (vUp ^ 2) ∧
        v i (2 * n) = 0 ∧ v i (2 * n + 1) = 0 ∧
        ∀ o : ExprOp d, o.isLeaf = false → y n o = 0 := by
    have hn_nodes := (FullHeapTree.mem_nonterminals.mp hnt).1
    obtain ⟨h2n, h2n1, hno⟩ :=
      outside_nonterminals_children_and_ops hy (N.pos_mem n hn_nodes) hn
    exact ⟨(satisfiesBoxBounds_iff.mp hboxN).2.2 i n hn_nodes,
      if h0 : 0 ≤ v i n then le_trans (by
        have := (satisfiesBoxBounds_iff.mp hboxN).2.2 i n hn_nodes; nlinarith) (le_max_right _ _)
      else le_trans (by
        have := (satisfiesBoxBounds_iff.mp hboxN).2.2 i n hn_nodes; nlinarith) (le_max_left _ _),
      hv0 i _ h2n, hv0 i _ h2n1, hno⟩
  have hopN : SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v := by
    rw [satisfiesOperatorValueConstrs_iff, satisfiesLiteralOperatorValueConstrs_def,
      satisfiesPrincipalSqrtBound_iff]
    refine ⟨⟨fun i n _ ↦ if hn : n ∈ N_init.nodes then hcst i n hn else
        by rw [hv0 i n hn, hc0 n hn, hy0_out n hn .cst]; exact ⟨by linarith, by linarith⟩,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then hadd i n hn else ?_,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then hsub_op i n hn else ?_,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then hmul_op i n hn else ?_,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then hdiv_op i n hn else ?_,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then hsqrt_op i n hn else ?_,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then hexp_op i n hn else ?_,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then hlog_op i n hn else ?_,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then hsq_op i n hn else ?_⟩,
      fun i n hnt ↦ if hn : n ∈ N_init.nonterminals then
        (satisfiesPrincipalSqrtBound_iff.mp hsqrt_pr) i n hn else ?_⟩
    · obtain ⟨hb, _, l, r, z⟩ := hv_out i hnt hn; rw [l, r, z .add rfl]; constructor <;> linarith
    · obtain ⟨hb, _, l, r, z⟩ := hv_out i hnt hn; rw [l, r, z .sub rfl]; constructor <;> linarith
    · obtain ⟨hb, _, l, r, z⟩ := hv_out i hnt hn; rw [l, r, z .mul rfl]; constructor <;> linarith
    · obtain ⟨_, _, el, er, hno⟩ := hv_out i hnt hn; rw [el, er, hno .div rfl]
      exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
    · obtain ⟨_, hsq, _, er, hno⟩ := hv_out i hnt hn; rw [er, hno .sqrt rfl]
      exact ⟨by linarith, by nlinarith [sq_nonneg (v i n)], by linarith⟩
    · obtain ⟨hvb, _, _, er, hno⟩ := hv_out i hnt hn
      have hexp1 : 1 ≤ Real.exp vUp := Real.one_le_exp (by linarith)
      rw [er, hno .exp rfl, Real.exp_zero]; constructor <;> linarith
    · obtain ⟨hb, _, _, r, z⟩ := hv_out i hnt hn
      have hexp_le : Real.exp (v i n) ≤ Real.exp vUp := Real.exp_le_exp.mpr hb.2
      rw [r, z .log rfl]; exact ⟨by linarith, by linarith [Real.exp_nonneg (v i n)], by linarith⟩
    · obtain ⟨hb, _, _, r, z⟩ := hv_out i hnt hn; rw [r, z .sq rfl]; constructor <;> linarith
    · obtain ⟨hvb, _, _, _, hno⟩ := hv_out i hnt hn; rw [hno .sqrt rfl]; linarith
  exact ⟨hyN, hboxN, htreeN, hvarN, hopN⟩

/-- Neighborhood shell decomposition: stepping `[0, kInit]` through `t` shells covers
`[0, kInit + 2*t]`. -/
theorem improve_shell_union (kInit δ : ℝ) (t : ℕ) :
    δ ≤ kInit + 2 * (t : ℝ) ↔
      δ ≤ kInit ∨ ∃ s < t, kInit + 2 * (s : ℝ) ≤ δ ∧ δ ≤ kInit + 2 * ((s + 1 : ℕ) : ℝ) := by
  induction t with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ]; refine ⟨fun hle ↦ ?_, ?_⟩
      · exact if hm : δ ≤ kInit + 2 * (m : ℝ) then
          (ih.mp hm).imp id fun ⟨s, hs, h1, h2⟩ ↦ ⟨s, Nat.lt_succ_of_lt hs, h1, h2⟩
        else Or.inr ⟨m, Nat.lt_succ_self m, by linarith, by push_cast; linarith⟩
      · rintro (h0 | ⟨s, hs, _, h2⟩)
        · linarith [Nat.cast_nonneg (α := ℝ) m]
        · have hsm : ((s + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt hs
          linarith

/-- Termination reason of a single branch-and-bound `ResMINLP` call under early termination. -/
inductive SolverStopReason : Type
  | improved | nodeLimit | exhausted
  deriving DecidableEq, Repr

/-- Decision-variable iterate `(y, c, v)` of the symbolic-regression MINLP. -/
abbrev ExprIterate (nData d : ℕ) := AssignMap d × (ℕ → ℝ) × (Fin nData → ℕ → ℝ)

/-- Type of a `ResMINLP` subroutine mapping `(yBar, k₁, k₂, β, γ)` to a stop reason and iterate. -/
abbrev ResMinlpSolver (nData d : ℕ) :=
  AssignMap d → ℕ → ℕ → ℕ → ℕ → SolverStopReason × ExprIterate nData d

/-- Inner loop of `Improve` searching `k`-neighborhood shells, expanding `γ ← 10 * γ` on
node-limit stops, advancing `(k₁, k₂) ← (k₂, k₂ + 2)`, and relaxing `β ← β + 1` up to `βMax`. -/
noncomputable def runImproveLoop (nData : ℕ) (z : Fin nData → ℝ) (solver : ResMinlpSolver nData d)
    (kInit kMax βMax γMax : ℕ) (inc : ExprIterate nData d) (k₁ k₂ β γ : ℕ) :
    ExprIterate nData d :=
  let res := solver inc.1 k₁ k₂ β γ
  if mseObjective nData z res.2.2.2 < mseObjective nData z inc.2.2 then res.2
  else if res.1 = .nodeLimit ∧ 1 ≤ γ ∧ 10 * γ ≤ γMax then
    runImproveLoop nData z solver kInit kMax βMax γMax inc k₁ k₂ β (10 * γ)
  else if k₂ + 2 > kMax then
    if β + 1 > βMax then inc
    else runImproveLoop nData z solver kInit kMax βMax γMax inc 0 kInit (β + 1) γ
  else runImproveLoop nData z solver kInit kMax βMax γMax inc k₂ (k₂ + 2) β γ
termination_by (βMax + 1 - β, (kMax + 1 - k₂, γMax + 1 - γ))
decreasing_by all_goals first | (right; right; omega) | (left; omega) | (right; left; omega)

/-- Procedure `Improve` initialized at `(k₁, k₂, β, γ) = (0, kInit, βInit, γInit)`. -/
noncomputable def runImprove (nData : ℕ) (z : Fin nData → ℝ) (solver : ResMinlpSolver nData d)
    (kInit kMax βInit βMax γInit γMax : ℕ) (inc : ExprIterate nData d) : ExprIterate nData d :=
  runImproveLoop nData z solver kInit kMax βMax γMax inc 0 kInit βInit γInit

lemma runImprove_def (nData : ℕ) (z : Fin nData → ℝ) (solver : ResMinlpSolver nData d)
    (kInit kMax βInit βMax γInit γMax : ℕ) (inc : ExprIterate nData d) :
    runImprove nData z solver kInit kMax βInit βMax γInit γMax inc =
      runImproveLoop nData z solver kInit kMax βMax γMax inc 0 kInit βInit γInit := rfl

private lemma runImproveLoop_spec (nData : ℕ) (z : Fin nData → ℝ) (solver : ResMinlpSolver nData d)
    (kInit kMax βMax γMax : ℕ) (inc : ExprIterate nData d) (k₁ k₂ β γ : ℕ) :
    let out := runImproveLoop nData z solver kInit kMax βMax γMax inc k₁ k₂ β γ
    out = inc ∨ (mseObjective nData z out.2.2 < mseObjective nData z inc.2.2 ∧
      ∃ k₁' k₂' β' γ', out = (solver inc.1 k₁' k₂' β' γ').2 ∧
        (k₂ ≤ kMax → kInit ≤ kMax → k₂' ≤ kMax) ∧ (β ≤ βMax → β' ≤ βMax)) := by
  rw [runImproveLoop]; dsimp only; split_ifs with hlt hlim hkgt hβgt
  · exact Or.inr ⟨hlt, k₁, k₂, β, γ, rfl, fun h _ ↦ h, id⟩
  · exact runImproveLoop_spec nData z solver kInit kMax βMax γMax inc k₁ k₂ β (10 * γ)
  · exact Or.inl rfl
  · exact (runImproveLoop_spec nData z solver kInit kMax βMax γMax inc 0 kInit (β + 1) γ).imp id
      fun ⟨hlt', k₁', k₂', β', γ', hout, hk, hβ⟩ ↦
        ⟨hlt', k₁', k₂', β', γ', hout, fun _ hkI ↦ hk hkI hkI, fun _ ↦ hβ (by omega)⟩
  · exact (runImproveLoop_spec nData z solver kInit kMax βMax γMax inc k₂ (k₂ + 2) β γ).imp id
      fun ⟨hlt', k₁', k₂', β', γ', hout, hk, hβ⟩ ↦
        ⟨hlt', k₁', k₂', β', γ', hout, fun _ hkI ↦ hk (by omega) hkI, hβ⟩
termination_by (βMax + 1 - β, (kMax + 1 - k₂, γMax + 1 - γ))
decreasing_by all_goals first | (right; right; omega) | (left; omega) | (right; left; omega)

/-- Monotone MSE descent of `runImprove`: training error never increases, and strictly decreases
whenever the returned iterate differs from the input incumbent. -/
theorem runImprove_mse_le (nData : ℕ) (z : Fin nData → ℝ) (solver : ResMinlpSolver nData d)
    (kInit kMax βInit βMax γInit γMax : ℕ) (inc : ExprIterate nData d) :
    let out := runImprove nData z solver kInit kMax βInit βMax γInit γMax inc
    mseObjective nData z out.2.2 ≤ mseObjective nData z inc.2.2 ∧
      (out ≠ inc → mseObjective nData z out.2.2 < mseObjective nData z inc.2.2) := by
  dsimp only [runImprove_def]
  rcases runImproveLoop_spec nData z solver kInit kMax βMax γMax inc 0 kInit βInit γInit with
    h_eq | ⟨hlt, _⟩
  · rw [h_eq]; exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
  · exact ⟨hlt.le, fun _ ↦ hlt⟩

/-- Feasibility preservation of `runImprove`: if `inc` satisfies `SatisfiesImprovedMINLP` and every
improving `solver` step returns a restricted-MINLP feasible iterate, then `runImprove` returns an
iterate satisfying `SatisfiesImprovedMINLP` (and `SatisfiesRestrictedMINLP` within `kMax`, `βMax`
whenever an improvement occurs). -/
theorem runImprove_feasible {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} (z : Fin nData → ℝ) {cLo cUp vLo vUp ε : ℝ}
    {solver : ResMinlpSolver nData d}
    (hsolver : ∀ (yBar : AssignMap d) (cBar : ℕ → ℝ) (vBar : Fin nData → ℕ → ℝ),
      SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε yBar cBar vBar → ∀ k₁ k₂ β γ : ℕ,
        let cand := (solver yBar k₁ k₂ β γ).2
        mseObjective nData z cand.2.2 < mseObjective nData z vBar →
        SatisfiesRestrictedMINLP N P x cLo cUp vLo vUp ε yBar (k₁ : ℝ) (k₂ : ℝ) β
          cand.1 cand.2.1 cand.2.2)
    (kInit kMax βInit βMax γInit γMax : ℕ) {inc : ExprIterate nData d}
    (hinc : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε inc.1 inc.2.1 inc.2.2) :
    let out := runImprove nData z solver kInit kMax βInit βMax γInit γMax inc
    SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε out.1 out.2.1 out.2.2 ∧
      (out ≠ inc → kInit ≤ kMax → βInit ≤ βMax → ∃ k₁ k₂ β : ℕ, k₂ ≤ kMax ∧ β ≤ βMax ∧
        SatisfiesRestrictedMINLP N P x cLo cUp vLo vUp ε inc.1 (k₁ : ℝ) (k₂ : ℝ) β
          out.1 out.2.1 out.2.2) := by
  dsimp only [runImprove_def]
  rcases runImproveLoop_spec nData z solver kInit kMax βMax γMax inc 0 kInit βInit γInit with
    h_eq | ⟨hlt, k₁', k₂', β', γ', hout, hk, hβ⟩
  · rw [h_eq]; exact ⟨hinc, fun hne _ _ ↦ absurd rfl hne⟩
  · have hres : SatisfiesRestrictedMINLP N P x cLo cUp vLo vUp ε inc.1 (k₁' : ℝ) (k₂' : ℝ) β'
        (runImproveLoop nData z solver kInit kMax βMax γMax inc 0 kInit βInit γInit).1
        (runImproveLoop nData z solver kInit kMax βMax γMax inc 0 kInit βInit γInit).2.1
        (runImproveLoop nData z solver kInit kMax βMax γMax inc 0 kInit βInit γInit).2.2 := by
      rw [hout]; exact hsolver inc.1 inc.2.1 inc.2.2 hinc k₁' k₂' β' γ' (hout ▸ hlt)
    exact ⟨(satisfiesRestrictedMINLP_iff.mp hres).1,
      fun _ hkI hβI ↦ ⟨k₁', k₂', β', hk hkI hkI, hβ hβI, hres⟩⟩

/-- Outer loop `STreCH`: repeatedly invokes `runImprove` while empirical MSE strictly decreases. -/
noncomputable def runSTreCH (nData : ℕ) (z : Fin nData → ℝ) (solver : ResMinlpSolver nData d)
    (kInit kMax βInit βMax γInit γMax : ℕ) : ℕ → ExprIterate nData d → ExprIterate nData d
  | 0, inc => inc
  | maxIter + 1, inc =>
      let next := runImprove nData z solver kInit kMax βInit βMax γInit γMax inc
      if mseObjective nData z next.2.2 < mseObjective nData z inc.2.2 then
        runSTreCH nData z solver kInit kMax βInit βMax γInit γMax maxIter next
      else inc

/-- Monotone MSE descent of `runSTreCH` across outer iterations. -/
theorem runSTreCH_mse_le (nData : ℕ) (z : Fin nData → ℝ) (solver : ResMinlpSolver nData d)
    (kInit kMax βInit βMax γInit γMax maxIter : ℕ) (inc : ExprIterate nData d) :
    let out := runSTreCH nData z solver kInit kMax βInit βMax γInit γMax maxIter inc
    mseObjective nData z out.2.2 ≤ mseObjective nData z inc.2.2 ∧
      (out ≠ inc → mseObjective nData z out.2.2 < mseObjective nData z inc.2.2) := by
  induction maxIter generalizing inc with
  | zero => exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
  | succ m ih =>
      dsimp only [runSTreCH]; split_ifs with hlt
      · have hstrict := lt_of_le_of_lt
          (ih (runImprove nData z solver kInit kMax βInit βMax γInit γMax inc)).1 hlt
        exact ⟨hstrict.le, fun _ ↦ hstrict⟩
      · exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩

/-- Feasibility preservation of `runSTreCH` from any `SatisfiesImprovedMINLP`-feasible iterate. -/
theorem runSTreCH_feasible {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} (z : Fin nData → ℝ) {cLo cUp vLo vUp ε : ℝ}
    {solver : ResMinlpSolver nData d}
    (hsolver : ∀ (yBar : AssignMap d) (cBar : ℕ → ℝ) (vBar : Fin nData → ℕ → ℝ),
      SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε yBar cBar vBar → ∀ k₁ k₂ β γ : ℕ,
        let cand := (solver yBar k₁ k₂ β γ).2
        mseObjective nData z cand.2.2 < mseObjective nData z vBar →
        SatisfiesRestrictedMINLP N P x cLo cUp vLo vUp ε yBar (k₁ : ℝ) (k₂ : ℝ) β
          cand.1 cand.2.1 cand.2.2)
    (kInit kMax βInit βMax γInit γMax maxIter : ℕ) {inc : ExprIterate nData d}
    (hinc : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε inc.1 inc.2.1 inc.2.2) :
    let out := runSTreCH nData z solver kInit kMax βInit βMax γInit γMax maxIter inc
    SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε out.1 out.2.1 out.2.2 := by
  induction maxIter generalizing inc with
  | zero => exact hinc
  | succ m ih =>
      dsimp only [runSTreCH]; split_ifs with hlt
      · exact ih (runImprove_feasible z hsolver kInit kMax βInit βMax γInit γMax hinc).1
      · exact hinc

end HeuristicAlgorithms

end Papers.arxiv_2102_08351
