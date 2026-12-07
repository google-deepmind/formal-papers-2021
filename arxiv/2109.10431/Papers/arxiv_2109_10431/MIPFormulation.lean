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

public import Papers.arxiv_2109_10431.FairMIPTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Integer Programming Formulation for Fair MIA Decision Trees

This module formalizes the Mixed Integer Linear Program (Program 1) carriers, linearized constraint
systems, and verbatim-formulation counterexamples for training fair MIA decision trees from
Appendix B (`optimization.tex`) of Jeong, Wang, and Calmon (`arXiv:2109.10431v2`), verified under
standard Lean axioms:

- Finite training datasets (`Dataset`) with numeric feature matrix $x_{i, j}$, missingness mask
  $m_{i, j} \in \{0, 1\}$, binary labels $y_i \in \{0, 1\}$, and sensitive attributes
  $s_i \in \{0, 1\}$, together with incomplete-sample conversion (`Dataset.toIncompleteSample`,
  `Dataset.toIncompleteDataset`).
- Full MILP assignment carrier (`MIPAssignment`) containing all decision and auxiliary variables
  $(p, q, c, u, w, w^{(1)}, w^{(2)}, w^{(\mathrm{nm})}, z, \mathrm{loss}, f_{\cdot, 0},
  f_{\cdot, 1}, \ell_{\mathrm{fair}})$ and canonical `MIATree` extraction
  (`MIPAssignment.toMIATree`).
- Verbatim Program 1 constraints (`VerbatimProgram1Constraints`) and formal counterexamples for
  both MILP discrepancies (`verbatim_branch_const6_allows_spurious_left`,
  `verbatim_program1_infeasible_of_neg_sample`, and `verbatim_leaf_const_infeasible`).
- Repaired MILP constraint systems (`RepairedCoreConstraints`, `RepairedProgram1Constraints`,
  `FprFairnessConstraints`, `FnrFairnessConstraints`, `EqualizedOddsConstraints`,
  `ExactMetricFairnessConstraints`), whose soundness and completeness equivalences are proved in
  `MIPCorrectness.lean`.

## Main declarations

- `Papers.arxiv_2109_10431.Dataset`, `Papers.arxiv_2109_10431.Dataset.toIncompleteSample`,
  `Papers.arxiv_2109_10431.MIPAssignment`, `Papers.arxiv_2109_10431.MIPAssignment.toMIATree`.
- `Papers.arxiv_2109_10431.VerbatimProgram1Constraints`,
  `Papers.arxiv_2109_10431.verbatim_branch_const6_allows_spurious_left`,
  `Papers.arxiv_2109_10431.verbatim_program1_infeasible_of_neg_sample`,
  `Papers.arxiv_2109_10431.verbatim_leaf_const_infeasible`.
- `Papers.arxiv_2109_10431.RepairedCoreConstraints`,
  `Papers.arxiv_2109_10431.RepairedProgram1Constraints`,
  `Papers.arxiv_2109_10431.FprFairnessConstraints`,
  `Papers.arxiv_2109_10431.FnrFairnessConstraints`,
  `Papers.arxiv_2109_10431.EqualizedOddsConstraints`,
  `Papers.arxiv_2109_10431.ExactMetricFairnessConstraints`,
  `Papers.arxiv_2109_10431.exists_repaired_program1_feasible`.

## Source correspondence

Corresponds to `optimization.tex` (Appendix B, lines 1–129):

- Program 1 (``, `\eqref{eq:one_hot_const}`–`\eqref{eq:l_fair_2}`):
  `MIPAssignment`, `VerbatimProgram1Constraints`, `RepairedCoreConstraints`,
  `RepairedProgram1Constraints`.
- FPR, FNR, and Equalized Odds MILP variants (`optimization.tex`, lines 71–90):
  `FprFairnessConstraints`, `FnrFairnessConstraints`, `EqualizedOddsConstraints`,
  `ExactMetricFairnessConstraints`.

## Formalization Notes

Two statement discrepancies in Program 1 (`optimization.tex`, lines 110 and 112–113) are
documented and accompanied by formal counterexamples:

1. **Missing upper bound in OR linearization (`\eqref{eq:branch_const6}`, line 110)**: Program 1
   imposes only $w_{i, v} \ge w_{i, v}^{(1)}$ and $w_{i, v} \ge w_{i, v}^{(2)}$ without the upper
   bound $w_{i, v} \le w_{i, v}^{(1)} + w_{i, v}^{(2)}$ needed to enforce
   $w_{i, v} = w_{i, v}^{(1)} \lor w_{i, v}^{(2)}$. Without this upper bound, an observed sample
   with $x_{i, j_v} > q_v$ ($w^{(1)} = w^{(2)} = 0$) can feasibly set $w_{i, v} = 1$ and route into
   the left subtree (`verbatim_branch_const6_allows_spurious_left`).
2. **Majority-rule coefficient and sign typos (`\eqref{eq:leaf_const1}`–`\eqref{eq:leaf_const2}`,
   lines 112–113)**: Program 1 writes $\sum_i 2(y_i - 1) z_{i, l}$ in place of
   $\sum_i (2 y_i - 1) z_{i, l}$ and $+M(1 - u_l) - \varepsilon(1 - u_l)$ in place of
   $-M(1 - u_l)$ on the right-hand side of `\eqref{eq:leaf_const2}`. Whenever any routed sample has
   $y_i = 0$ and $M > 0$, neither $u_l = 0$ nor $u_l = 1$ satisfies both verbatim inequalities
   (`verbatim_leaf_const_infeasible`).
-/

public section

namespace Papers.arxiv_2109_10431

open BinaryDecisionTree

/-! ### Finite masked dataset and MILP assignment carriers -/

/-- Finite training dataset of $n$ samples over $d$ features represented by a numeric matrix
$x_{i, j} \in \mathbb{R}$, missingness indicator matrix $m_{i, j} \in \{0, 1\}$ (`1` = missing,
`0` = observed), binary labels $y_i \in \{0, 1\}$, and binary sensitive group attributes
$s_i \in \{0, 1\}$. -/
@[ext]
structure Dataset (n d : ℕ) where
  /-- Numeric feature matrix $x_{i, j} \in \mathbb{R}$ (masked at entries with $m_{i, j} = 1$). -/
  x : Fin n → Fin d → ℝ
  /-- Missingness indicator $m_{i, j} \in \{0, 1\}$ (`1` = missing, `0` = observed). -/
  m : Fin n → Fin d → Fin 2
  /-- Binary target labels $y_i \in \{0, 1\}$. -/
  y : Fin n → Fin 2
  /-- Binary sensitive group attributes $s_i \in \{0, 1\}$. -/
  s : Fin n → Fin 2

namespace Dataset

variable {n d : ℕ}

/-- Converts sample $i$ of `D : Dataset n d` into an incomplete feature vector
`Fin d → Option ℝ`, mapping observed entries ($m_{i, j} = 0$) to `some (D.x i j)` and missing
entries ($m_{i, j} = 1$) to `none`. -/
def toIncompleteSample (D : Dataset n d) (i : Fin n) (j : Fin d) : Option ℝ :=
  if D.m i j = 0 then some (D.x i j) else none

lemma toIncompleteSample_def (D : Dataset n d) (i : Fin n) :
    D.toIncompleteSample i = fun j ↦ if D.m i j = 0 then some (D.x i j) else none := by rfl

@[simp]
lemma toIncompleteSample_apply (D : Dataset n d) (i : Fin n) (j : Fin d) :
    D.toIncompleteSample i j = if D.m i j = 0 then some (D.x i j) else none := by rfl

/-- Bundles `D : Dataset n d` into an `IncompleteDataset n d`. -/
def toIncompleteDataset (D : Dataset n d) : IncompleteDataset n d where
  x := D.toIncompleteSample
  y := D.y
  s := D.s

lemma toIncompleteDataset_def (D : Dataset n d) :
    D.toIncompleteDataset = ⟨D.toIncompleteSample, D.y, D.s⟩ := by rfl

@[simp]
lemma toIncompleteDataset_x (D : Dataset n d) :
    D.toIncompleteDataset.x = D.toIncompleteSample := by rfl

@[simp]
lemma toIncompleteDataset_y (D : Dataset n d) :
    D.toIncompleteDataset.y = D.y := by rfl

@[simp]
lemma toIncompleteDataset_s (D : Dataset n d) :
    D.toIncompleteDataset.s = D.s := by rfl

end Dataset

/-- Complete assignment of binary and continuous decision/auxiliary variables in the MIA fair
decision tree MILP for $n$ samples, $d$ features, and tree depth $D$. -/
@[ext]
structure MIPAssignment (n d D : ℕ) where
  /-- One-hot feature-selection binary variables $p_{v, j} \in \{0, 1\}$. -/
  p : ℕ → Fin d → Fin 2
  /-- Real splitting thresholds $q_v \in \mathbb{R}$. -/
  q : ℕ → ℝ
  /-- Binary missing-value routing flags $c_v \in \{0, 1\}$ (`1` = left, `0` = right). -/
  c : ℕ → Fin 2
  /-- Binary leaf class predictions $u_\ell \in \{0, 1\}$. -/
  u : ℕ → Fin 2
  /-- Binary node routing indicators $w_{i, v} \in \{0, 1\}$ (`1` = left, `0` = right). -/
  w : Fin n → ℕ → Fin 2
  /-- Observed-value left-branch indicators $w_{i, v}^{(1)} \in \{0, 1\}$. -/
  w1 : Fin n → ℕ → Fin 2
  /-- Missing-value left-branch indicators $w_{i, v}^{(2)} \in \{0, 1\}$. -/
  w2 : Fin n → ℕ → Fin 2
  /-- Non-missing threshold comparison indicators $w_{i, v}^{(\mathrm{nm})} \in \{0, 1\}$. -/
  wnm : Fin n → ℕ → Fin 2
  /-- One-hot leaf destination indicators $z_{i, \ell} \in \{0, 1\}$. -/
  z : Fin n → ℕ → Fin 2
  /-- Leaf-wise misclassification counts $\mathrm{loss}(\ell) \in \mathbb{R}$. -/
  loss : ℕ → ℝ
  /-- Leaf-wise group-0 error auxiliary variables $f_{\ell, 0} \in \mathbb{R}$. -/
  f0 : ℕ → ℝ
  /-- Leaf-wise group-1 error auxiliary variables $f_{\ell, 1} \in \mathbb{R}$. -/
  f1 : ℕ → ℝ
  /-- Epigraph fairness regularizer variable $\ell_{\mathrm{fair}} \in \mathbb{R}$. -/
  lFair : ℝ

namespace MIPAssignment

variable {n d treeDepth : ℕ}

/-- Extracts the `MIATree d` represented by `(A.p, A.q, A.c, A.u)` when $d > 0$. -/
noncomputable def toMIATree (hd : 0 < d) (A : MIPAssignment n d treeDepth) : MIATree d where
  depth := treeDepth
  feature v := oneHotFeature hd (A.p v)
  threshold := A.q
  missingLeft v := decide (A.c v = 1)
  leafLabel := A.u

lemma toMIATree_def (hd : 0 < d) (A : MIPAssignment n d treeDepth) :
    A.toMIATree hd =
      { depth := treeDepth
        feature := fun v ↦ oneHotFeature hd (A.p v)
        threshold := A.q
        missingLeft := fun v ↦ decide (A.c v = 1)
        leafLabel := A.u } := by rfl

@[simp]
lemma toMIATree_depth (hd : 0 < d) (A : MIPAssignment n d treeDepth) :
    (A.toMIATree hd).depth = treeDepth := by rfl

@[simp]
lemma toMIATree_feature (hd : 0 < d) (A : MIPAssignment n d treeDepth) (v : ℕ) :
    (A.toMIATree hd).feature v = oneHotFeature hd (A.p v) := by rfl

@[simp]
lemma toMIATree_threshold (hd : 0 < d) (A : MIPAssignment n d treeDepth) :
    (A.toMIATree hd).threshold = A.q := by rfl

@[simp]
lemma toMIATree_missingLeft (hd : 0 < d) (A : MIPAssignment n d treeDepth) (v : ℕ) :
    (A.toMIATree hd).missingLeft v = decide (A.c v = 1) := by rfl

@[simp]
lemma toMIATree_leafLabel (hd : 0 < d) (A : MIPAssignment n d treeDepth) :
    (A.toMIATree hd).leafLabel = A.u := by rfl

end MIPAssignment

/-! ### Linearized MILP building blocks: verbatim vs. repaired constraints -/

section MIPConstraints

variable {n d treeDepth : ℕ}

/-- Linearized masked feature value $\sum_{j=0}^{d-1} p_{v, j} (1 - m_{i, j}) x_{i, j}$ at sample
$i$ and branch node $v$. -/
def maskedFeatureVal (D : Dataset n d) (A : MIPAssignment n d treeDepth)
    (i : Fin n) (v : ℕ) : ℝ :=
  ∑ j : Fin d, ((A.p v j : ℕ) : ℝ) * ((1 - ((D.m i j : ℕ) : ℝ)) * D.x i j)

lemma maskedFeatureVal_def (D : Dataset n d) (A : MIPAssignment n d treeDepth)
    (i : Fin n) (v : ℕ) :
    maskedFeatureVal D A i v =
      ∑ j : Fin d, ((A.p v j : ℕ) : ℝ) * ((1 - ((D.m i j : ℕ) : ℝ)) * D.x i j) := by rfl

/-- Linearized selected-feature missingness indicator $\sum_{j=0}^{d-1} p_{v, j} m_{i, j}$ at
sample $i$ and branch node $v$. -/
def selectedMissing (D : Dataset n d) (A : MIPAssignment n d treeDepth)
    (i : Fin n) (v : ℕ) : ℝ :=
  ∑ j : Fin d, ((A.p v j : ℕ) : ℝ) * ((D.m i j : ℕ) : ℝ)

lemma selectedMissing_def (D : Dataset n d) (A : MIPAssignment n d treeDepth)
    (i : Fin n) (v : ℕ) :
    selectedMissing D A i v =
      ∑ j : Fin d, ((A.p v j : ℕ) : ℝ) * ((D.m i j : ℕ) : ℝ) := by rfl

/-- One-hot constraints on feature selection rows $p_v$ ($v \in \mathcal{B}_D$) and leaf assignment
rows $z_i$ ($i \in [n]$). -/
@[expose] def OneHotConstraints (A : MIPAssignment n d treeDepth) : Prop :=
  (∀ v ∈ branchNodes treeDepth, IsOneHotVec (A.p v)) ∧
    (∀ i : Fin n, ∑ l ∈ leafNodes treeDepth, ((A.z i l : ℕ) : ℝ) = 1)

/-- Auxiliary branching linearization constraints governing $w^{(\mathrm{nm})}$, $w^{(1)}$, and
$w^{(2)}$ at all $i \in [n]$ and $v \in \mathcal{B}_D$. -/
@[expose] def BranchAuxConstraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  ∀ (i : Fin n), ∀ v ∈ branchNodes treeDepth,
    (A.q v - maskedFeatureVal D A i v ≤
        M * ((A.wnm i v : ℕ) : ℝ) - ε * (1 - ((A.wnm i v : ℕ) : ℝ))) ∧
      (-M * (1 - ((A.wnm i v : ℕ) : ℝ)) ≤ A.q v - maskedFeatureVal D A i v) ∧
      ((1 - selectedMissing D A i v) + ((A.wnm i v : ℕ) : ℝ) ≤ ((A.w1 i v : ℕ) : ℝ) + 1) ∧
      (((A.w1 i v : ℕ) : ℝ) ≤ 1 - selectedMissing D A i v ∧
        ((A.w1 i v : ℕ) : ℝ) ≤ ((A.wnm i v : ℕ) : ℝ)) ∧
      (selectedMissing D A i v + ((A.c v : ℕ) : ℝ) ≤ ((A.w2 i v : ℕ) : ℝ) + 1 ∧
        ((A.w2 i v : ℕ) : ℝ) ≤ selectedMissing D A i v ∧
        ((A.w2 i v : ℕ) : ℝ) ≤ ((A.c v : ℕ) : ℝ))

/-- Verbatim lower-bound-only OR constraint $w_{i, v} \ge w_{i, v}^{(1)}$ and
$w_{i, v} \ge w_{i, v}^{(2)}$ (omitting $w_{i, v} \le w_{i, v}^{(1)} + w_{i, v}^{(2)}$). -/
@[expose] def VerbatimBranchOrConstraint (A : MIPAssignment n d treeDepth) : Prop :=
  ∀ (i : Fin n), ∀ v ∈ branchNodes treeDepth,
    ((A.w1 i v : ℕ) : ℝ) ≤ ((A.w i v : ℕ) : ℝ) ∧
      ((A.w2 i v : ℕ) : ℝ) ≤ ((A.w i v : ℕ) : ℝ)

/-- Repaired exact OR linearization constraints $w_{i, v} \ge w_{i, v}^{(1)}$,
$w_{i, v} \ge w_{i, v}^{(2)}$, and $w_{i, v} \le w_{i, v}^{(1)} + w_{i, v}^{(2)}$. -/
@[expose] def RepairedBranchOrConstraint (A : MIPAssignment n d treeDepth) : Prop :=
  ∀ (i : Fin n), ∀ v ∈ branchNodes treeDepth,
    ((A.w1 i v : ℕ) : ℝ) ≤ ((A.w i v : ℕ) : ℝ) ∧
      ((A.w2 i v : ℕ) : ℝ) ≤ ((A.w i v : ℕ) : ℝ) ∧
      ((A.w i v : ℕ) : ℝ) ≤ ((A.w1 i v : ℕ) : ℝ) + ((A.w2 i v : ℕ) : ℝ)

/-- Sub-leaf path routing constraints $z_{i, \ell} \le w_{i, v}$ for $\ell \in \mathcal{L}^L(v)$
and $z_{i, \ell} \le 1 - w_{i, v}$ for $\ell \in \mathcal{L}^R(v)$. -/
@[expose] def LeafRoutingConstraints (A : MIPAssignment n d treeDepth) : Prop :=
  ∀ (i : Fin n), ∀ v ∈ branchNodes treeDepth,
    (∀ l ∈ leftSubLeaves treeDepth v, ((A.z i l : ℕ) : ℝ) ≤ ((A.w i v : ℕ) : ℝ)) ∧
      (∀ l ∈ rightSubLeaves treeDepth v, ((A.z i l : ℕ) : ℝ) ≤ 1 - ((A.w i v : ℕ) : ℝ))

/-- Verbatim majority-rule leaf constraints
$\sum_i 2(y_i - 1) z_{i, \ell} \le M u_\ell - \varepsilon(1 - u_\ell)$ and
$\sum_i 2(y_i - 1) z_{i, \ell} \ge M(1 - u_\ell) - \varepsilon(1 - u_\ell)$. -/
@[expose] def VerbatimMajorityConstraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  ∀ l ∈ leafNodes treeDepth,
    (∑ i : Fin n, 2 * (((D.y i : ℕ) : ℝ) - 1) * ((A.z i l : ℕ) : ℝ) ≤
        M * ((A.u l : ℕ) : ℝ) - ε * (1 - ((A.u l : ℕ) : ℝ))) ∧
      (M * (1 - ((A.u l : ℕ) : ℝ)) - ε * (1 - ((A.u l : ℕ) : ℝ)) ≤
        ∑ i : Fin n, 2 * (((D.y i : ℕ) : ℝ) - 1) * ((A.z i l : ℕ) : ℝ))

/-- Repaired majority-rule leaf constraints
$\sum_i (2 y_i - 1) z_{i, \ell} \le M u_\ell - \varepsilon(1 - u_\ell)$ and
$\sum_i (2 y_i - 1) z_{i, \ell} \ge -M(1 - u_\ell)$. -/
@[expose] def RepairedMajorityConstraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  ∀ l ∈ leafNodes treeDepth,
    (∑ i : Fin n, (2 * ((D.y i : ℕ) : ℝ) - 1) * ((A.z i l : ℕ) : ℝ) ≤
        M * ((A.u l : ℕ) : ℝ) - ε * (1 - ((A.u l : ℕ) : ℝ))) ∧
      (-M * (1 - ((A.u l : ℕ) : ℝ)) ≤
        ∑ i : Fin n, (2 * ((D.y i : ℕ) : ℝ) - 1) * ((A.z i l : ℕ) : ℝ))

/-- Leaf-wise 0-1 misclassification loss constraints governing $\mathrm{loss}(\ell)$ for all
$\ell \in \mathcal{L}_D$. -/
@[expose] def LeafLossConstraints (M : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  ∀ l ∈ leafNodes treeDepth,
    (A.loss l ≤ ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) ∧
      A.loss l ≤ ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ)) ∧
    (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
        M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.loss l ∧
      ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
        M * ((A.u l : ℕ) : ℝ) ≤ A.loss l)

/-- Accuracy-difference fairness regularizer constraints on $f_{\ell, 0}$, $f_{\ell, 1}$, and
$\ell_{\mathrm{fair}}$ with upper-bound tolerance $\varepsilon$. -/
@[expose] def AccuracyFairnessConstraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  (∀ l ∈ leafNodes treeDepth,
    (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
        M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.f0 l) ∧
    (A.f0 l ≤
      ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
        M * (1 - ((A.u l : ℕ) : ℝ)) + ε) ∧
    (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
        M * ((A.u l : ℕ) : ℝ) ≤ A.f0 l) ∧
    (A.f0 l ≤
      ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
        M * ((A.u l : ℕ) : ℝ) + ε) ∧
    (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
        M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.f1 l) ∧
    (A.f1 l ≤
      ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
        M * (1 - ((A.u l : ℕ) : ℝ)) + ε) ∧
    (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
        M * ((A.u l : ℕ) : ℝ) ≤ A.f1 l) ∧
    (A.f1 l ≤
      ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
        M * ((A.u l : ℕ) : ℝ) + ε)) ∧
  ((∑ l ∈ leafNodes treeDepth, A.f0 l) / (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ))) -
      (∑ l ∈ leafNodes treeDepth, A.f1 l) / (∑ i : Fin n, ((D.s i : ℕ) : ℝ)) ≤ A.lFair) ∧
  (-((∑ l ∈ leafNodes treeDepth, A.f0 l) / (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ))) -
      (∑ l ∈ leafNodes treeDepth, A.f1 l) / (∑ i : Fin n, ((D.s i : ℕ) : ℝ))) ≤ A.lFair)

/-- False-positive-rate (FPR) difference fairness constraints on $f_{\ell, 0}$, $f_{\ell, 1}$, and
$\ell_{\mathrm{fair}}$ with upper-bound tolerance $\varepsilon$. -/
@[expose] def FprFairnessConstraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  (∀ l ∈ leafNodes treeDepth,
    (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
        M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.f0 l) ∧
    (A.f0 l ≤
      ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
        M * (1 - ((A.u l : ℕ) : ℝ)) + ε) ∧
    (0 - M * ((A.u l : ℕ) : ℝ) ≤ A.f0 l) ∧
    (A.f0 l ≤ 0 + M * ((A.u l : ℕ) : ℝ) + ε) ∧
    (∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
        M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.f1 l) ∧
    (A.f1 l ≤
      ∑ i : Fin n, (1 - ((D.y i : ℕ) : ℝ)) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
        M * (1 - ((A.u l : ℕ) : ℝ)) + ε) ∧
    (0 - M * ((A.u l : ℕ) : ℝ) ≤ A.f1 l) ∧
    (A.f1 l ≤ 0 + M * ((A.u l : ℕ) : ℝ) + ε)) ∧
  ((∑ l ∈ leafNodes treeDepth, A.f0 l) /
      (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) * (1 - ((D.y i : ℕ) : ℝ))) -
    (∑ l ∈ leafNodes treeDepth, A.f1 l) /
      (∑ i : Fin n, ((D.s i : ℕ) : ℝ) * (1 - ((D.y i : ℕ) : ℝ))) ≤ A.lFair) ∧
  (-((∑ l ∈ leafNodes treeDepth, A.f0 l) /
      (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) * (1 - ((D.y i : ℕ) : ℝ))) -
    (∑ l ∈ leafNodes treeDepth, A.f1 l) /
      (∑ i : Fin n, ((D.s i : ℕ) : ℝ) * (1 - ((D.y i : ℕ) : ℝ)))) ≤ A.lFair)

/-- False-negative-rate (FNR) difference fairness constraints on $f_{\ell, 0}$, $f_{\ell, 1}$, and
$\ell_{\mathrm{fair}}$ with upper-bound tolerance $\varepsilon$. -/
@[expose] def FnrFairnessConstraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  (∀ l ∈ leafNodes treeDepth,
    (0 - M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.f0 l) ∧
    (A.f0 l ≤ 0 + M * (1 - ((A.u l : ℕ) : ℝ)) + ε) ∧
    (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) -
        M * ((A.u l : ℕ) : ℝ) ≤ A.f0 l) ∧
    (A.f0 l ≤
      ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * (1 - ((D.s i : ℕ) : ℝ)) * ((A.z i l : ℕ) : ℝ) +
        M * ((A.u l : ℕ) : ℝ) + ε) ∧
    (0 - M * (1 - ((A.u l : ℕ) : ℝ)) ≤ A.f1 l) ∧
    (A.f1 l ≤ 0 + M * (1 - ((A.u l : ℕ) : ℝ)) + ε) ∧
    (∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) -
        M * ((A.u l : ℕ) : ℝ) ≤ A.f1 l) ∧
    (A.f1 l ≤
      ∑ i : Fin n, ((D.y i : ℕ) : ℝ) * ((D.s i : ℕ) : ℝ) * ((A.z i l : ℕ) : ℝ) +
        M * ((A.u l : ℕ) : ℝ) + ε)) ∧
  ((∑ l ∈ leafNodes treeDepth, A.f0 l) /
      (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) * ((D.y i : ℕ) : ℝ)) -
    (∑ l ∈ leafNodes treeDepth, A.f1 l) /
      (∑ i : Fin n, ((D.s i : ℕ) : ℝ) * ((D.y i : ℕ) : ℝ)) ≤ A.lFair) ∧
  (-((∑ l ∈ leafNodes treeDepth, A.f0 l) /
      (∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) * ((D.y i : ℕ) : ℝ)) -
    (∑ l ∈ leafNodes treeDepth, A.f1 l) /
      (∑ i : Fin n, ((D.s i : ℕ) : ℝ) * ((D.y i : ℕ) : ℝ))) ≤ A.lFair)

/-- Equalized-odds fairness constraints combining separate FPR leaf variables `(fFpr0, fFpr1, lFpr)`
and FNR leaf variables `(fFnr0, fFnr1, lFnr)` with `lFpr + lFnr ≤ A.lFair`. -/
@[expose] def EqualizedOddsConstraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth)
    (fFpr0 fFpr1 : ℕ → ℝ) (lFpr : ℝ) (fFnr0 fFnr1 : ℕ → ℝ) (lFnr : ℝ) : Prop :=
  FprFairnessConstraints M ε D
      ({ A with f0 := fFpr0, f1 := fFpr1, lFair := lFpr } : MIPAssignment n d treeDepth) ∧
    FnrFairnessConstraints M ε D
      ({ A with f0 := fFnr0, f1 := fFnr1, lFair := lFnr } : MIPAssignment n d treeDepth) ∧
    lFpr + lFnr ≤ A.lFair

/-- Complete verbatim MILP constraint system with the accuracy-difference regularizer. -/
@[expose] def VerbatimProgram1Constraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  OneHotConstraints A ∧
    BranchAuxConstraints M ε D A ∧
    VerbatimBranchOrConstraint A ∧
    LeafRoutingConstraints A ∧
    VerbatimMajorityConstraints M ε D A ∧
    LeafLossConstraints M D A ∧
    AccuracyFairnessConstraints M ε D A

/-- Repaired core MILP constraints (one-hot encoding, repaired branch OR linearization, sub-leaf
routing, repaired majority-vote leaf labeling, and leaf 0-1 loss). -/
@[expose] def RepairedCoreConstraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  OneHotConstraints A ∧
    BranchAuxConstraints M ε D A ∧
    RepairedBranchOrConstraint A ∧
    LeafRoutingConstraints A ∧
    RepairedMajorityConstraints M ε D A ∧
    LeafLossConstraints M D A

/-- Complete repaired MILP constraint system with the accuracy-difference regularizer. -/
@[expose] def RepairedProgram1Constraints (M ε : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  RepairedCoreConstraints M ε D A ∧ AccuracyFairnessConstraints M ε D A

/-- Exact upper/lower big-M fairness regularizer constraints (`ε_fair = 0` on leaf fairness upper
bounds) unified across all four `FairnessMetric` choices. -/
@[expose] def ExactMetricFairnessConstraints (metric : FairnessMetric) (M : ℝ) (D : Dataset n d)
    (A : MIPAssignment n d treeDepth) : Prop :=
  match metric with
  | .accuracyDiff => AccuracyFairnessConstraints M 0 D A
  | .fprDiff => FprFairnessConstraints M 0 D A
  | .fnrDiff => FnrFairnessConstraints M 0 D A
  | .equalizedOdds =>
      ∃ (fFpr0 fFpr1 : ℕ → ℝ) (lFpr : ℝ) (fFnr0 fFnr1 : ℕ → ℝ) (lFnr : ℝ),
        EqualizedOddsConstraints M 0 D A fFpr0 fFpr1 lFpr fFnr0 fFnr1 lFnr

end MIPConstraints

/-! ### Formal errata counterexamples for verbatim Program 1 -/

section ErrataCounterexamples

/-- Explicit 2-sample, 1-feature dataset with observed feature value `5`, positive labels `y = 1`,
and balanced groups `s = [0, 1]`. -/
def spuriousLeftDataset : Dataset 2 1 where
  x _ _ := 5
  m _ _ := 0
  y _ := 1
  s i := i

/-- Explicit depth-1 `MIPAssignment 2 1 1` with root threshold `q_0 = 0 < 5 = x_{i, 0}` and
`w^{(1)} = w^{(2)} = 0`, yet spuriously setting `w_{i, 0} = 1` and routing samples to left leaf `1`
(`z_{i, 1} = 1`, `z_{i, 2} = 0`). -/
def spuriousLeftAssignment : MIPAssignment 2 1 1 where
  p _ _ := 1
  q _ := 0
  c _ := 0
  u _ := 1
  w _ _ := 1
  w1 _ _ := 0
  w2 _ _ := 0
  wnm _ _ := 0
  z _ l := if l = 1 then 1 else 0
  loss _ := 0
  f0 _ := 0
  f1 _ := 0
  lFair := 0

/-- Counterexample to the verbatim OR constraint: `spuriousLeftAssignment` satisfies the entire
`VerbatimProgram1Constraints` system (with `M = 10`, `ε = 1 / 10`, and positive group
denominators), has an observed feature `x_{0, 0} = 5 > 0 = q_0` with
`w^{(1)}_{0, 0} = w^{(2)}_{0, 0} = 0`, yet sets `w_{0, 0} = 1` and `z_{0, 1} = 1` (left leaf `1`)
whereas the true MIA tree routes sample `0` right (`branchLeft = false`, `routedLeaf = 2`). -/
theorem verbatim_branch_const6_allows_spurious_left :
    VerbatimProgram1Constraints 10 (1 / 10) spuriousLeftDataset spuriousLeftAssignment ∧
      spuriousLeftDataset.m 0 0 = 0 ∧
      spuriousLeftAssignment.q 0 < spuriousLeftDataset.x 0 0 ∧
      spuriousLeftAssignment.w1 0 0 = 0 ∧
      spuriousLeftAssignment.w2 0 0 = 0 ∧
      spuriousLeftAssignment.w 0 0 = 1 ∧
      (spuriousLeftAssignment.toMIATree (by decide)).branchLeft 0
        (spuriousLeftDataset.toIncompleteSample 0) = false ∧
      spuriousLeftAssignment.z 0 1 = 1 ∧
      (spuriousLeftAssignment.toMIATree (by decide)).routedLeaf
        (spuriousLeftDataset.toIncompleteSample 0) = 2 := by
  have hbranch1 : branchNodes 1 = {0} := by decide
  have hleaf1 : leafNodes 1 = {1, 2} := by decide
  have hleft : leftSubLeaves 1 0 = {1} := by decide
  have hright : rightSubLeaves 1 0 = {2} := by decide
  refine ⟨?_, rfl, by norm_num [spuriousLeftAssignment, spuriousLeftDataset], rfl, rfl, rfl,
    ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun v hv ↦ ?_, fun i ↦ ?_⟩
      · rw [hbranch1, Finset.mem_singleton] at hv
        subst hv
        simp [isOneHotVec_iff, spuriousLeftAssignment]
      · rw [hleaf1]
        norm_num [spuriousLeftAssignment]
    · intro i v hv
      rw [hbranch1, Finset.mem_singleton] at hv
      subst hv
      norm_num [maskedFeatureVal, selectedMissing, spuriousLeftDataset, spuriousLeftAssignment]
    · intro i v hv
      rw [hbranch1, Finset.mem_singleton] at hv
      subst hv
      norm_num [spuriousLeftAssignment]
    · intro i v hv
      rw [hbranch1, Finset.mem_singleton] at hv
      subst hv
      rw [hleft, hright]
      simp [spuriousLeftAssignment]
    · intro l hl
      rw [hleaf1] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · norm_num [Fin.sum_univ_two, spuriousLeftDataset, spuriousLeftAssignment]
      · rw [Finset.mem_singleton.mp hl2]
        norm_num [Fin.sum_univ_two, spuriousLeftDataset, spuriousLeftAssignment]
    · intro l hl
      rw [hleaf1] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · norm_num [Fin.sum_univ_two, spuriousLeftDataset, spuriousLeftAssignment]
      · rw [Finset.mem_singleton.mp hl2]
        norm_num [Fin.sum_univ_two, spuriousLeftDataset, spuriousLeftAssignment]
    · refine ⟨fun l hl ↦ ?_, ?_, ?_⟩
      · rw [hleaf1] at hl
        rcases Finset.mem_insert.mp hl with rfl | hl2
        · norm_num [Fin.sum_univ_two, spuriousLeftDataset, spuriousLeftAssignment]
        · rw [Finset.mem_singleton.mp hl2]
          norm_num [Fin.sum_univ_two, spuriousLeftDataset, spuriousLeftAssignment]
      · norm_num [hleaf1, Fin.sum_univ_two, spuriousLeftDataset, spuriousLeftAssignment]
      · norm_num [hleaf1, Fin.sum_univ_two, spuriousLeftDataset, spuriousLeftAssignment]
  · have hfeat : (spuriousLeftAssignment.toMIATree (by decide)).feature 0 = 0 :=
      Subsingleton.elim _ _
    have hx : spuriousLeftDataset.toIncompleteSample 0
        ((spuriousLeftAssignment.toMIATree (by decide)).feature 0) = some 5 := by
      rw [hfeat]; rfl
    rw [MIATree.branchLeft_of_some _ _ _ _ hx, decide_eq_false_iff_not]
    norm_num [spuriousLeftAssignment]
  · have hfeat : (spuriousLeftAssignment.toMIATree (by decide)).feature 0 = 0 :=
      Subsingleton.elim _ _
    have hx : spuriousLeftDataset.toIncompleteSample 0
        ((spuriousLeftAssignment.toMIATree (by decide)).feature 0) = some 5 := by
      rw [hfeat]; rfl
    have hb0 : (spuriousLeftAssignment.toMIATree (by decide)).branchLeft 0
        (spuriousLeftDataset.toIncompleteSample 0) = false := by
      rw [MIATree.branchLeft_of_some _ _ _ _ hx, decide_eq_false_iff_not]
      norm_num [spuriousLeftAssignment]
    rw [MIATree.routedLeaf_apply, QueryDecisionTree.routedLeaf_apply,
      MIATree.toQueryDecisionTree_depth, MIPAssignment.toMIATree_depth,
      QueryDecisionTree.routeFrom_succ, MIATree.toQueryDecisionTree_branchLeft, hb0,
      routeStepBool_false, rightChild_apply, QueryDecisionTree.routeFrom_zero]

/-- Explicit 4-sample balanced dataset over 1 feature in which all four `(s, y)` confusion-matrix
cells `(0, 0), (1, 0), (0, 1), (1, 1)` have positive count `1`. -/
def balancedFourPointDataset : Dataset 4 1 where
  x i _ := if i.val < 2 then 0 else 1
  m _ _ := 0
  y i := if i.val < 2 then 0 else 1
  s i := if i.val % 2 = 0 then 0 else 1

/-- General infeasibility of the verbatim majority-rule leaf inequalities: on any dataset
`D : Dataset n d` containing at least one negative-label sample (`D.y i₀ = 0`), for every tree
depth `treeDepth`, every $M > 0$, and every $\varepsilon \in \mathbb{R}$, no assignment satisfies
`VerbatimProgram1Constraints M ε D A`. -/
theorem verbatim_program1_infeasible_of_neg_sample {n d treeDepth : ℕ} {M : ℝ} (hM : 0 < M)
    (ε : ℝ) {D : Dataset n d} {i₀ : Fin n} (hy₀ : D.y i₀ = 0) :
    ¬ ∃ A : MIPAssignment n d treeDepth, VerbatimProgram1Constraints M ε D A := by
  rintro ⟨A, hOneHot, -, -, -, hMaj, -, -⟩
  have hex_leaf : ∃ l₀ ∈ leafNodes treeDepth, A.z i₀ l₀ = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ l ∈ leafNodes treeDepth, ((A.z i₀ l : ℕ) : ℝ) = 0 := by
      intro l hl
      rcases fin_two_eq_zero_or_one (A.z i₀ l) with h0 | h1
      · simp [h0]
      · exact absurd h1 (hno l hl)
    have hsum := hOneHot.2 i₀
    rw [Finset.sum_eq_zero hzero] at hsum
    norm_num at hsum
  obtain ⟨l₀, hl₀, hzl₀⟩ := hex_leaf
  have hterm_nonpos :
      ∀ i : Fin n, 2 * (((D.y i : ℕ) : ℝ) - 1) * ((A.z i l₀ : ℕ) : ℝ) ≤ 0 := by
    intro i
    rcases fin_two_eq_zero_or_one (D.y i) with hy | hy <;>
      rcases fin_two_eq_zero_or_one (A.z i l₀) with hz | hz <;>
      norm_num [hy, hz]
  have hsum_le :
      ∑ i : Fin n, 2 * (((D.y i : ℕ) : ℝ) - 1) * ((A.z i l₀ : ℕ) : ℝ) ≤ -2 := by
    have hle_single :=
      Finset.single_le_sum (f := fun i : Fin n ↦
          -(2 * (((D.y i : ℕ) : ℝ) - 1) * ((A.z i l₀ : ℕ) : ℝ)))
        (fun i _ ↦ neg_nonneg.mpr (hterm_nonpos i)) (Finset.mem_univ i₀)
    rw [Finset.sum_neg_distrib] at hle_single
    have hi₀_val : 2 * (((D.y i₀ : ℕ) : ℝ) - 1) * ((A.z i₀ l₀ : ℕ) : ℝ) = -2 := by
      norm_num [hy₀, hzl₀]
    linarith
  obtain ⟨hle, hge⟩ := hMaj l₀ hl₀
  rcases fin_two_eq_zero_or_one (A.u l₀) with hu | hu
  · simp only [hu, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, mul_one, zero_sub] at hle hge
    linarith
  · simp only [hu, Fin.val_one, Nat.cast_one, sub_self, mul_zero] at hge
    linarith

/-- Concrete non-degenerate counterexample to the verbatim majority-rule leaf inequalities: on
`balancedFourPointDataset` (where both sensitive groups and all four `(s, y)` cells are nonempty),
for every tree depth `treeDepth`, every $M > 0$, and every $\varepsilon \in \mathbb{R}$, no
assignment satisfies `VerbatimProgram1Constraints M ε balancedFourPointDataset A`. -/
theorem verbatim_leaf_const_infeasible {treeDepth : ℕ} {M : ℝ} (hM : 0 < M) (ε : ℝ) :
    groupCount balancedFourPointDataset.toIncompleteDataset 0 = 2 ∧
      groupCount balancedFourPointDataset.toIncompleteDataset 1 = 2 ∧
      (∀ g c : Fin 2, groupLabelCount balancedFourPointDataset.toIncompleteDataset g c = 1) ∧
      ¬ ∃ A : MIPAssignment 4 1 treeDepth,
          VerbatimProgram1Constraints M ε balancedFourPointDataset A := by
  refine ⟨?_, ?_, ?_,
    verbatim_program1_infeasible_of_neg_sample (i₀ := 0) hM ε rfl⟩
  · simp only [groupCount_def, Dataset.toIncompleteDataset_s, balancedFourPointDataset,
      Finset.sum_boole]
    norm_cast
  · simp only [groupCount_def, Dataset.toIncompleteDataset_s, balancedFourPointDataset,
      Finset.sum_boole]
    norm_cast
  · intro g c
    fin_cases g <;> fin_cases c <;>
      · simp only [groupLabelCount_def, Dataset.toIncompleteDataset_s,
          Dataset.toIncompleteDataset_y, balancedFourPointDataset, Finset.sum_boole]
        norm_cast

/-- Non-vacuity witness for the repaired MILP: repairing `spuriousLeftAssignment` to route both
samples to right leaf `2` (`w_{i, 0} = 0`, `z_{i, 2} = 1`) satisfies `RepairedProgram1Constraints`,
`ExactMetricFairnessConstraints .accuracyDiff`, and achieves exact objective value `0`. -/
theorem exists_repaired_program1_feasible :
    ∃ A : MIPAssignment 2 1 1,
      RepairedProgram1Constraints 10 (1 / 10) spuriousLeftDataset A ∧
        ExactMetricFairnessConstraints .accuracyDiff 10 spuriousLeftDataset A ∧
        A.lFair = 0 := by
  let A : MIPAssignment 2 1 1 :=
    { spuriousLeftAssignment with
      w := fun _ _ ↦ 0
      z := fun _ l ↦ if l = 2 then 1 else 0 }
  have hbranch1 : branchNodes 1 = {0} := by decide
  have hleaf1 : leafNodes 1 = {1, 2} := by decide
  have hleft : leftSubLeaves 1 0 = {1} := by decide
  have hright : rightSubLeaves 1 0 = {2} := by decide
  refine ⟨A, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, rfl⟩
  · refine ⟨fun v hv ↦ ?_, fun i ↦ ?_⟩
    · rw [hbranch1, Finset.mem_singleton] at hv
      subst hv
      simp [isOneHotVec_iff, A, spuriousLeftAssignment]
    · rw [hleaf1]
      norm_num [A]
  · intro i v hv
    rw [hbranch1, Finset.mem_singleton] at hv
    subst hv
    norm_num [maskedFeatureVal, selectedMissing, spuriousLeftDataset, A, spuriousLeftAssignment]
  · intro i v hv
    rw [hbranch1, Finset.mem_singleton] at hv
    subst hv
    norm_num [A, spuriousLeftAssignment]
  · intro i v hv
    rw [hbranch1, Finset.mem_singleton] at hv
    subst hv
    rw [hleft, hright]
    simp [A]
  · intro l hl
    rw [hleaf1] at hl
    rcases Finset.mem_insert.mp hl with rfl | hl2
    · norm_num [Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
    · rw [Finset.mem_singleton.mp hl2]
      norm_num [Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
  · intro l hl
    rw [hleaf1] at hl
    rcases Finset.mem_insert.mp hl with rfl | hl2
    · norm_num [Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
    · rw [Finset.mem_singleton.mp hl2]
      norm_num [Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
  · refine ⟨fun l hl ↦ ?_, ?_, ?_⟩
    · rw [hleaf1] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · norm_num [Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
      · rw [Finset.mem_singleton.mp hl2]
        norm_num [Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
    · norm_num [hleaf1, Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
    · norm_num [hleaf1, Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
  · refine ⟨fun l hl ↦ ?_, ?_, ?_⟩
    · rw [hleaf1] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · norm_num [Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
      · rw [Finset.mem_singleton.mp hl2]
        norm_num [Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
    · norm_num [hleaf1, Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]
    · norm_num [hleaf1, Fin.sum_univ_two, spuriousLeftDataset, A, spuriousLeftAssignment]

end ErrataCounterexamples

end Papers.arxiv_2109_10431
