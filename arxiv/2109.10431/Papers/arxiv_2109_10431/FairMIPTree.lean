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

public import Papers.arxiv_2109_10431.Framework
public import PaperLib.Computability.DecisionTree.BreadthFirstIndexing
public import PaperLib.Computability.DecisionTree.QueryDecisionTree

/-!
# Fair Decision Trees with Missing Values and Fair MIP Forest

This module formalizes decision trees using "Missing Incorporated in Attribute" (MIA) splitting,
the Fair MIP Forest ensemble classifier, empirical group fairness regularizers, the
fairness-regularized training objective, and the worked depth-2 tree example from Section 4 and
Appendix B of Jeong, Wang, and Calmon (`arXiv:2109.10431v2`):

- One-hot feature-selection row predicates (`IsOneHotVec`, `oneHotVec`, `oneHotFeature`) bridging
  binary feature-selection rows $p_v \in \{0, 1\}^d$ to coordinate indices in `Fin d`.
- Complete binary MIA decision trees (`MIATree`) with threshold and missingness-direction splits
  (`MIATree.branchLeft`), exact equivalences with the two MIA split criteria, and canonical
  embedding (`MIATree.toQueryDecisionTree`) into `BinaryDecisionTree.QueryDecisionTree`, together
  with sub-leaf routing characterizations (`MIATree.routedLeaf_eq_iff_subLeaves`).
- Fair MIP Forest ensembles (`FairMIPForest`, `FairMIPForest.predictForest`) aggregating multiple
  MIA trees by majority vote.
- Incomplete labeled datasets (`IncompleteDataset`), empirical 0-1 risk (`empZeroOneLoss`), the
  four group fairness regularizers (`FairnessMetric`: `accuracyDiff`, `fprDiff`, `fnrDiff`,
  `equalizedOdds`; `empFairnessReg`), and the fairness-regularized objective (`fairMIPObjective`,
  `\eqref{eq:objective}`).
- Full worked verification of the depth-2 MIA tree and incomplete sample in Figure 1
  (`fig:MIPForest_fig`: `fig1Tree`, `fig1Sample`).

## Main declarations

- `Papers.arxiv_2109_10431.IsOneHotVec`, `Papers.arxiv_2109_10431.oneHotFeature`: one-hot
  feature-selection vectors and unique selected coordinate extraction.
- `Papers.arxiv_2109_10431.MIATree`, `Papers.arxiv_2109_10431.MIATree.branchLeft`,
  `Papers.arxiv_2109_10431.MIATree.toQueryDecisionTree`,
  `Papers.arxiv_2109_10431.MIATree.routedLeaf`, `Papers.arxiv_2109_10431.MIATree.predict`:
  MIA decision trees and their canonical `QueryDecisionTree` bridge.
- `Papers.arxiv_2109_10431.FairMIPForest`,
  `Papers.arxiv_2109_10431.FairMIPForest.predictForest`: ensemble classifier under majority rule.
- `Papers.arxiv_2109_10431.IncompleteDataset`, `Papers.arxiv_2109_10431.FairnessMetric`,
  `Papers.arxiv_2109_10431.empZeroOneLoss`, `Papers.arxiv_2109_10431.empFairnessReg`,
  `Papers.arxiv_2109_10431.fairMIPObjective`: empirical loss, group fairness regularizers, and
  regularized objective.
- `Papers.arxiv_2109_10431.fig1Tree`, `Papers.arxiv_2109_10431.fig1Sample`: worked example from
  Figure 1 (``).

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 557–605) and
`optimization.tex` (Appendix B, lines 51–90):

- Section 4.1 (``, MIA splitting criteria): `MIATree`,
  `MIATree.branchLeft`, `MIATree.branchLeft_eq_true_iff_of_missingLeft_true`,
  `MIATree.branchLeft_eq_true_iff_of_missingLeft_false`,
  `MIATree.branchLeft_eq_true_iff_eq_none_of_lt`.
- Section 4.1 (`\eqref{eq:objective}`) & Appendix B (`\eqref{eq:l_fair}` and FPR/FNR/EO variants):
  `IncompleteDataset`, `FairnessMetric`, `empZeroOneLoss`, `empAccuracyDiff`, `empFprDiff`,
  `empFnrDiff`, `empEqualizedOdds`, `empFairnessReg`, `fairMIPObjective`.
- Section 4.1 (Fair MIP Forest majority rule): `FairMIPForest`, `FairMIPForest.predictForest`.
- Figure 1 (``): `fig1Tree`, `fig1Sample`, `fig1Tree_branchLeft_zero`,
  `fig1Tree_branchLeft_one`, `fig1Tree_branchLeft_two`, `fig1Tree_routedLeaf`, `fig1Tree_predict`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10431

open BinaryDecisionTree

/-! ### Binary indicator arithmetic and one-hot feature selection -/

section OneHotFeature

/-- Every element of `Fin 2` is either `0` or `1`. -/
lemma fin_two_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- Relationship between `zeroOneLoss` on `Fin 2` and `{0, 1}` arithmetic when predicting `1`. -/
lemma zeroOneLoss_one_fin_two (y : Fin 2) :
    zeroOneLoss (1 : Fin 2) y = 1 - ((y : ℕ) : ℝ) := by
  fin_cases y <;> simp

/-- Relationship between `zeroOneLoss` on `Fin 2` and `{0, 1}` arithmetic when predicting `0`. -/
lemma zeroOneLoss_zero_fin_two (y : Fin 2) :
    zeroOneLoss (0 : Fin 2) y = ((y : ℕ) : ℝ) := by
  fin_cases y <;> simp

/-- Canonical one-hot binary row vector $e_{j_0} \in \{0, 1\}^d$ with `1` at coordinate $j_0$ and
`0` elsewhere. -/
def oneHotVec {d : ℕ} (j₀ : Fin d) (j : Fin d) : Fin 2 :=
  if j = j₀ then 1 else 0

lemma oneHotVec_def {d : ℕ} (j₀ : Fin d) :
    oneHotVec j₀ = fun j ↦ if j = j₀ then 1 else 0 := by rfl

@[simp]
lemma oneHotVec_apply {d : ℕ} (j₀ j : Fin d) :
    oneHotVec j₀ j = if j = j₀ then 1 else 0 := by rfl

/-- Predicate asserting that a binary vector $p \in \{0, 1\}^d$ is one-hot encoded:
$\sum_{j=0}^{d-1} p_j = 1$. -/
def IsOneHotVec {d : ℕ} (p : Fin d → Fin 2) : Prop :=
  ∑ j : Fin d, (p j : ℕ) = 1

lemma isOneHotVec_def {d : ℕ} (p : Fin d → Fin 2) :
    IsOneHotVec p ↔ ∑ j : Fin d, (p j : ℕ) = 1 := by rfl

@[simp]
lemma isOneHotVec_iff {d : ℕ} {p : Fin d → Fin 2} :
    IsOneHotVec p ↔ ∑ j : Fin d, (p j : ℕ) = 1 := by rfl

/-- Real-sum characterization of `IsOneHotVec`. -/
lemma isOneHotVec_iff_sum_real {d : ℕ} {p : Fin d → Fin 2} :
    IsOneHotVec p ↔ ∑ j : Fin d, ((p j : ℕ) : ℝ) = 1 := by
  rw [isOneHotVec_iff]
  exact_mod_cast Iff.rfl

/-- Every canonical basis row `oneHotVec j₀` is one-hot encoded. -/
lemma isOneHotVec_oneHotVec {d : ℕ} (j₀ : Fin d) : IsOneHotVec (oneHotVec j₀) := by
  rw [isOneHotVec_iff, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hne
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ j₀) habs

/-- Any one-hot vector over `Fin d` forces `0 < d`. -/
lemma pos_of_isOneHotVec {d : ℕ} {p : Fin d → Fin 2} (hp : IsOneHotVec p) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [isOneHotVec_iff] at hp
    simp at hp
  · exact hd

/-- A one-hot binary vector $p \in \{0, 1\}^d$ has a unique coordinate $j_0$ with $p_{j_0} = 1$. -/
theorem existsUnique_eq_one_of_isOneHotVec {d : ℕ} {p : Fin d → Fin 2} (hp : IsOneHotVec p) :
    ∃! j : Fin d, p j = 1 := by
  rw [isOneHotVec_iff] at hp
  have hex : ∃ j : Fin d, p j = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ j : Fin d, (p j : ℕ) = 0 := by
      intro j
      rcases fin_two_eq_zero_or_one (p j) with h0 | h1
      · simp [h0]
      · exact absurd h1 (hno j)
    simp [hzero] at hp
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
  by_contra hne
  have hle : (p j₀ : ℕ) + (p j₁ : ℕ) ≤ ∑ j : Fin d, (p j : ℕ) := by
    have hpair : ({j₀, j₁} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset (f := fun j : Fin d ↦ (p j : ℕ)) hpair
    rwa [Finset.sum_pair (Ne.symm hne)] at hsum
  rw [hj₀, hj₁, hp] at hle
  norm_num at hle

/-- Extracts the selected coordinate $j \in \{0, \dots, d - 1\}$ from a binary feature-selection
row $p \in \{0, 1\}^d$ when $d > 0$, defaulting to `0` if no entry equals `1`. -/
noncomputable def oneHotFeature {d : ℕ} (hd : 0 < d) (p : Fin d → Fin 2) : Fin d := by
  classical
  exact if h : ∃ j : Fin d, p j = 1 then Classical.choose h else ⟨0, hd⟩

/-- When $p$ is one-hot encoded, `oneHotFeature` evaluates to `1` under $p$. -/
lemma oneHotFeature_eq_one {d : ℕ} {p : Fin d → Fin 2} (hd : 0 < d) (hp : IsOneHotVec p) :
    p (oneHotFeature hd p) = 1 := by
  classical
  obtain ⟨j₀, hj₀, _⟩ := existsUnique_eq_one_of_isOneHotVec hp
  unfold oneHotFeature
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact absurd ⟨j₀, hj₀⟩ hex

/-- When $p$ is one-hot encoded, every coordinate distinct from `oneHotFeature` has $p_j = 0$. -/
lemma eq_zero_of_ne_oneHotFeature {d : ℕ} {p : Fin d → Fin 2} (hd : 0 < d) (hp : IsOneHotVec p)
    {j : Fin d} (hne : j ≠ oneHotFeature hd p) : p j = 0 := by
  obtain ⟨j₀, _, hunique⟩ := existsUnique_eq_one_of_isOneHotVec hp
  have hfeat : oneHotFeature hd p = j₀ := hunique _ (oneHotFeature_eq_one hd hp)
  rcases fin_two_eq_zero_or_one (p j) with h0 | h1
  · exact h0
  · exact absurd (hunique j h1 ▸ hfeat.symm) hne

/-- If $p_{j_0} = 1$ for a one-hot vector $p$, then `oneHotFeature` equals $j_0$. -/
lemma oneHotFeature_eq_of_eq_one {d : ℕ} {p : Fin d → Fin 2} (hd : 0 < d) (hp : IsOneHotVec p)
    {j₀ : Fin d} (hj₀ : p j₀ = 1) : oneHotFeature hd p = j₀ := by
  obtain ⟨_, _, hunique⟩ := existsUnique_eq_one_of_isOneHotVec hp
  exact (hunique _ (oneHotFeature_eq_one hd hp)).trans (hunique _ hj₀).symm

/-- Taking the inner product of any real vector $f \in \mathbb{R}^d$ with a one-hot row $p$
projects onto `f (oneHotFeature hd p)`. -/
lemma sum_mul_of_isOneHotVec {d : ℕ} {p : Fin d → Fin 2} (hd : 0 < d) (hp : IsOneHotVec p)
    (f : Fin d → ℝ) :
    ∑ j : Fin d, ((p j : ℕ) : ℝ) * f j = f (oneHotFeature hd p) := by
  rw [Finset.sum_eq_single (oneHotFeature hd p)]
  · rw [oneHotFeature_eq_one hd hp]
    simp
  · intro j _ hne
    rw [eq_zero_of_ne_oneHotFeature hd hp hne]
    simp
  · intro habs
    exact absurd (Finset.mem_univ _) habs

end OneHotFeature

/-! ### MIA decision trees and canonical `QueryDecisionTree` bridge -/

/-- A complete binary decision tree of fixed depth $D$ using "Missing Incorporated in Attribute"
(MIA) axis-aligned splits over $d$ potentially missing real features
$\tilde{x} \in (\mathbb{R} \cup \{*\})^d$ and binary leaf predictions in $\{0, 1\}$. -/
@[ext]
structure MIATree (d : ℕ) where
  /-- Fixed depth $D \in \mathbb{N}$ of the complete binary tree. -/
  depth : ℕ
  /-- Selected feature coordinate $j_v \in \{0, \dots, d - 1\}$ at branch node $v$. -/
  feature : ℕ → Fin d
  /-- Real threshold $q_v \in \mathbb{R}$ at branch node $v$. -/
  threshold : ℕ → ℝ
  /-- Missing-value routing flag $c_v \in \mathrm{Bool}$ at branch node $v$: `true` routes missing
  entries (`none`) to the left child and `false` routes missing entries to the right child. -/
  missingLeft : ℕ → Bool
  /-- Binary class label $u_\ell \in \{0, 1\}$ assigned at leaf node $\ell$. -/
  leafLabel : ℕ → Fin 2

namespace MIATree

section RoutingAndEquivalences

variable {d : ℕ}

/-- Single-node MIA left-branch test at node $v$ on an incomplete feature vector
$x : \mathrm{Fin}\, d \to \mathrm{Option}\, \mathbb{R}$: observed values $a \le q_v$ branch left,
and missing values (`none`) follow `T.missingLeft v`. -/
noncomputable def branchLeft (T : MIATree d) (v : ℕ) (x : Fin d → Option ℝ) : Bool :=
  match x (T.feature v) with
  | some val => decide (val ≤ T.threshold v)
  | none => T.missingLeft v

lemma branchLeft_def (T : MIATree d) (v : ℕ) (x : Fin d → Option ℝ) :
    T.branchLeft v x =
      match x (T.feature v) with
      | some val => decide (val ≤ T.threshold v)
      | none => T.missingLeft v := by rfl

@[simp]
lemma branchLeft_of_some (T : MIATree d) (v : ℕ) (x : Fin d → Option ℝ) (val : ℝ)
    (hx : x (T.feature v) = some val) :
    T.branchLeft v x = decide (val ≤ T.threshold v) := by
  simp [branchLeft, hx]

@[simp]
lemma branchLeft_of_none (T : MIATree d) (v : ℕ) (x : Fin d → Option ℝ)
    (hx : x (T.feature v) = none) :
    T.branchLeft v x = T.missingLeft v := by
  simp [branchLeft, hx]

/-- First MIA split criterion: when `T.missingLeft v = true`, node $v$ sends $x$ to the left branch
if and only if either $x_{j_v}$ is observed with $x_{j_v} \le q_v$ or $x_{j_v}$ is missing
(`none`). -/
theorem branchLeft_eq_true_iff_of_missingLeft_true (T : MIATree d) {v : ℕ}
    (hc : T.missingLeft v = true) (x : Fin d → Option ℝ) :
    T.branchLeft v x = true ↔
      (∃ val : ℝ, x (T.feature v) = some val ∧ val ≤ T.threshold v) ∨
        x (T.feature v) = none := by
  cases hx : x (T.feature v) with
  | none => simp [branchLeft, hx, hc]
  | some val => simp [branchLeft, hx]

/-- Complementary right-branch characterization when `T.missingLeft v = true`: node $v$ sends $x$
to the right branch if and only if $x_{j_v}$ is observed and strictly exceeds $q_v$. -/
theorem branchLeft_eq_false_iff_of_missingLeft_true (T : MIATree d) {v : ℕ}
    (hc : T.missingLeft v = true) (x : Fin d → Option ℝ) :
    T.branchLeft v x = false ↔
      ∃ val : ℝ, x (T.feature v) = some val ∧ T.threshold v < val := by
  cases hx : x (T.feature v) with
  | none => simp [branchLeft, hx, hc]
  | some val => simp [branchLeft, hx, not_le]

/-- Second MIA split criterion: when `T.missingLeft v = false`, node $v$ sends $x$ to the left
branch if and only if $x_{j_v}$ is observed and satisfies $x_{j_v} \le q_v$. -/
theorem branchLeft_eq_true_iff_of_missingLeft_false (T : MIATree d) {v : ℕ}
    (hc : T.missingLeft v = false) (x : Fin d → Option ℝ) :
    T.branchLeft v x = true ↔
      ∃ val : ℝ, x (T.feature v) = some val ∧ val ≤ T.threshold v := by
  cases hx : x (T.feature v) with
  | none => simp [branchLeft, hx, hc]
  | some val => simp [branchLeft, hx]

/-- Complementary right-branch characterization when `T.missingLeft v = false`: node $v$ sends $x$
to the right branch if and only if either $x_{j_v}$ is observed with $x_{j_v} > q_v$ or $x_{j_v}$
is missing (`none`). -/
theorem branchLeft_eq_false_iff_of_missingLeft_false (T : MIATree d) {v : ℕ}
    (hc : T.missingLeft v = false) (x : Fin d → Option ℝ) :
    T.branchLeft v x = false ↔
      (∃ val : ℝ, x (T.feature v) = some val ∧ T.threshold v < val) ∨
        x (T.feature v) = none := by
  cases hx : x (T.feature v) with
  | none => simp [branchLeft, hx, hc]
  | some val => simp [branchLeft, hx, not_le]

/-- Pure-missingness split realization: when `T.missingLeft v = true` and `T.threshold v` lies
strictly below any observed value of $x_{j_v}$, `T.branchLeft v x = true` tests purely whether
$x_{j_v}$ is missing (`none`). -/
theorem branchLeft_eq_true_iff_eq_none_of_lt (T : MIATree d) {v : ℕ}
    (hc : T.missingLeft v = true) {x : Fin d → Option ℝ}
    (hlow : ∀ val : ℝ, x (T.feature v) = some val → T.threshold v < val) :
    T.branchLeft v x = true ↔ x (T.feature v) = none := by
  rw [T.branchLeft_eq_true_iff_of_missingLeft_true hc x]
  constructor
  · rintro (⟨val, hx, hle⟩ | hnone)
    · exact absurd (hlow val hx) (not_lt.mpr hle)
    · exact hnone
  · exact Or.inr

/-- Canonical embedding of an `MIATree d` into `BinaryDecisionTree.QueryDecisionTree` over
incomplete feature vectors `Fin d → Option ℝ` and binary labels `Fin 2`. -/
noncomputable def toQueryDecisionTree (T : MIATree d) :
    QueryDecisionTree (Fin d → Option ℝ) (Fin 2) where
  depth := T.depth
  branchLeft := T.branchLeft
  leafLabel := T.leafLabel

lemma toQueryDecisionTree_def (T : MIATree d) :
    T.toQueryDecisionTree =
      { depth := T.depth
        branchLeft := T.branchLeft
        leafLabel := T.leafLabel } := by rfl

@[simp]
lemma toQueryDecisionTree_depth (T : MIATree d) :
    T.toQueryDecisionTree.depth = T.depth := by rfl

@[simp]
lemma toQueryDecisionTree_branchLeft (T : MIATree d) :
    T.toQueryDecisionTree.branchLeft = T.branchLeft := by rfl

@[simp]
lemma toQueryDecisionTree_leafLabel (T : MIATree d) :
    T.toQueryDecisionTree.leafLabel = T.leafLabel := by rfl

/-- Terminal breadth-first leaf node reached by routing incomplete sample $x$ from root `0`. -/
noncomputable def routedLeaf (T : MIATree d) (x : Fin d → Option ℝ) : ℕ :=
  T.toQueryDecisionTree.routedLeaf x

lemma routedLeaf_def (T : MIATree d) :
    T.routedLeaf = T.toQueryDecisionTree.routedLeaf := by rfl

@[simp]
lemma routedLeaf_apply (T : MIATree d) (x : Fin d → Option ℝ) :
    T.routedLeaf x = T.toQueryDecisionTree.routedLeaf x := by rfl

/-- Region of incomplete inputs routed to breadth-first leaf index $\ell$. -/
noncomputable def leafRegion (T : MIATree d) (ℓ : ℕ) : Set (Fin d → Option ℝ) :=
  T.toQueryDecisionTree.leafRegion ℓ

lemma leafRegion_def (T : MIATree d) :
    T.leafRegion = T.toQueryDecisionTree.leafRegion := by rfl

@[simp]
lemma mem_leafRegion {T : MIATree d} {ℓ : ℕ} {x : Fin d → Option ℝ} :
    x ∈ T.leafRegion ℓ ↔ T.routedLeaf x = ℓ := by rfl

/-- Binary class prediction $\hat{y} = u_{\ell_T(x)} \in \{0, 1\}$ assigned by $T$ to $x$. -/
noncomputable def predict (T : MIATree d) (x : Fin d → Option ℝ) : Fin 2 :=
  T.toQueryDecisionTree.eval x

lemma predict_def (T : MIATree d) :
    T.predict = T.toQueryDecisionTree.eval := by rfl

@[simp]
lemma predict_apply (T : MIATree d) (x : Fin d → Option ℝ) :
    T.predict x = T.leafLabel (T.routedLeaf x) := by rfl

/-- Every incomplete input $x$ routes to a leaf in `leafNodes T.depth`. -/
theorem routedLeaf_mem_leafNodes (T : MIATree d) (x : Fin d → Option ℝ) :
    T.routedLeaf x ∈ leafNodes T.depth :=
  T.toQueryDecisionTree.routedLeaf_mem_leafNodes x

/-- Distinct leaf indices have disjoint MIA leaf regions. -/
theorem disjoint_leafRegion (T : MIATree d) {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (T.leafRegion ℓ₁) (T.leafRegion ℓ₂) :=
  T.toQueryDecisionTree.disjoint_leafRegion hne

/-- The leaf regions over `leafNodes T.depth` partition the full incomplete input space. -/
theorem iUnion_leafRegion (T : MIATree d) :
    (⋃ ℓ ∈ leafNodes T.depth, T.leafRegion ℓ) = Set.univ :=
  T.toQueryDecisionTree.iUnion_leafRegion

/-- One-hot leaf-indicator sum identity for the predicted class label of $T$. -/
theorem predict_val_eq_sum_leafNodes (T : MIATree d) (x : Fin d → Option ℝ) :
    ((T.predict x : ℕ) : ℝ) =
      ∑ ℓ ∈ leafNodes T.depth,
        ((T.leafLabel ℓ : ℕ) : ℝ) * (if T.routedLeaf x = ℓ then 1 else 0) := by
  rw [Finset.sum_eq_single (T.routedLeaf x)]
  · simp
  · intro ℓ _ hne
    split_ifs with h
    · exact absurd h.symm hne
    · simp
  · intro habs
    exact absurd (T.routedLeaf_mem_leafNodes x) habs

private lemma queryTree_routedLeaf_mem_subLeaves {X Y : Type*} (Q : QueryDecisionTree X Y)
    (x : X) {k : ℕ} (hk : k ≤ Q.depth) :
    Q.routedLeaf x ∈ subLeaves Q.depth (Q.routeFrom k 0 x) := by
  have hstep : Q.routedLeaf x = Q.routeFrom (Q.depth - k) (Q.routeFrom k 0 x) x := by
    rw [QueryDecisionTree.routedLeaf_apply, ← Q.routeFrom_add k (Q.depth - k) 0 x,
      Nat.add_sub_of_le hk]
  rw [hstep, subLeaves_apply, Q.nodeDepth_routeFrom, nodeDepth_zero, zero_add]
  exact Q.routeFrom_mem_subtreeLeaves (Q.depth - k) (Q.routeFrom k 0 x) x

/-- Sub-leaf routing characterization: for any leaf $\ell \in \mathcal{L}_D$, an incomplete input
$x$ routes to $\ell$ if and only if at every branch node $v \in \mathcal{B}_D$, membership of
$\ell$ in the left (respectively right) sub-leaves of $v$ implies that $x$ branches left
(respectively right) at $v$. -/
theorem routedLeaf_eq_iff_subLeaves (T : MIATree d) (x : Fin d → Option ℝ) {ℓ : ℕ}
    (hℓ : ℓ ∈ leafNodes T.depth) :
    T.routedLeaf x = ℓ ↔
      ∀ v ∈ branchNodes T.depth,
        (ℓ ∈ leftSubLeaves T.depth v → T.branchLeft v x = true) ∧
          (ℓ ∈ rightSubLeaves T.depth v → T.branchLeft v x = false) := by
  constructor
  · rintro rfl v hv
    have hk : nodeDepth v < T.depth := nodeDepth_lt hv
    have h0 : (0 : ℕ) ∈ levelBranchNodes 0 := by
      rw [levelNodes_zero]
      simp
    have hu_mem : T.toQueryDecisionTree.routeFrom (nodeDepth v) 0 x ∈
        levelBranchNodes (nodeDepth v) := by
      simpa using T.toQueryDecisionTree.routeFrom_mem_levelBranchNodes (nodeDepth v) h0 x
    have hrouted_u : T.routedLeaf x ∈
        subLeaves T.depth (T.toQueryDecisionTree.routeFrom (nodeDepth v) 0 x) :=
      queryTree_routedLeaf_mem_subLeaves T.toQueryDecisionTree x (Nat.le_of_lt hk)
    by_cases huv : T.toQueryDecisionTree.routeFrom (nodeDepth v) 0 x = v
    · have hstep : T.routedLeaf x ∈
          subLeaves T.depth (routeStepBool (T.branchLeft v x) v) := by
        have h1 := queryTree_routedLeaf_mem_subLeaves T.toQueryDecisionTree x hk
        rwa [T.toQueryDecisionTree.routeFrom_add (nodeDepth v) 1 0 x, huv,
          QueryDecisionTree.routeFrom_succ, QueryDecisionTree.routeFrom_zero,
          toQueryDecisionTree_branchLeft] at h1
      cases hb : T.branchLeft v x
      · rw [hb, routeStepBool_false, ← rightSubLeaves_eq] at hstep
        refine ⟨fun hL ↦ ?_, fun _ ↦ rfl⟩
        exact False.elim (Finset.disjoint_left.mp (disjoint_subLeaves T.depth v) hL hstep)
      · rw [hb, routeStepBool_true, ← leftSubLeaves_eq] at hstep
        refine ⟨fun _ ↦ rfl, fun hR ↦ ?_⟩
        exact False.elim (Finset.disjoint_left.mp (disjoint_subLeaves T.depth v) hstep hR)
    · have hdisj : Disjoint
          (subLeaves T.depth (T.toQueryDecisionTree.routeFrom (nodeDepth v) 0 x))
          (subLeaves T.depth v) := by
        rw [subLeaves_apply, subLeaves_apply, nodeDepth_eq_level hu_mem]
        exact disjoint_subtreeLeaves (T.depth - nodeDepth v) huv
      have hnot : T.routedLeaf x ∉ subLeaves T.depth v :=
        Finset.disjoint_left.mp hdisj hrouted_u
      rw [← union_subLeaves hv, Finset.mem_union, not_or] at hnot
      exact ⟨fun hL ↦ absurd hL hnot.1, fun hR ↦ absurd hR hnot.2⟩
  · intro hcond
    have hind : ∀ k ≤ T.depth,
        ℓ ∈ subLeaves T.depth (T.toQueryDecisionTree.routeFrom k 0 x) := by
      intro k hk
      induction k with
      | zero => simpa [subLeaves_zero] using hℓ
      | succ k ih =>
        have hk_lt : k < T.depth := Nat.lt_of_succ_le hk
        let v := T.toQueryDecisionTree.routeFrom k 0 x
        have hv_depth : nodeDepth v = k := by
          simp [v, QueryDecisionTree.nodeDepth_routeFrom]
        have hv_branch : v ∈ branchNodes T.depth :=
          mem_branch_iff_lt.mpr (hv_depth ▸ hk_lt)
        have hmem_v : ℓ ∈ leftSubLeaves T.depth v ∪ rightSubLeaves T.depth v := by
          rw [union_subLeaves hv_branch]
          exact ih (Nat.le_of_lt hk_lt)
        have hstep : T.toQueryDecisionTree.routeFrom (k + 1) 0 x =
            routeStepBool (T.branchLeft v x) v := by
          rw [T.toQueryDecisionTree.routeFrom_add k 1 0 x, QueryDecisionTree.routeFrom_succ,
            QueryDecisionTree.routeFrom_zero, toQueryDecisionTree_branchLeft]
        rw [hstep]
        rcases Finset.mem_union.mp hmem_v with hL | hR
        · rw [(hcond v hv_branch).1 hL, routeStepBool_true, ← leftSubLeaves_eq]
          exact hL
        · rw [(hcond v hv_branch).2 hR, routeStepBool_false, ← rightSubLeaves_eq]
          exact hR
    have hend := hind T.depth le_rfl
    change ℓ ∈ subLeaves T.depth (T.routedLeaf x) at hend
    rw [subLeaves_of_mem_leafNodes (T.routedLeaf_mem_leafNodes x), Finset.mem_singleton] at hend
    exact hend.symm

end RoutingAndEquivalences

end MIATree

/-! ### Fair MIP Forest ensemble and majority-rule prediction -/

/-- Fair MIP Forest ensemble consisting of a list of trained `MIATree d` classifiers combined via
majority voting. -/
@[ext]
structure FairMIPForest (d : ℕ) where
  /-- Component MIA decision trees in the ensemble. -/
  trees : List (MIATree d)

namespace FairMIPForest

variable {d : ℕ}

/-- Number of trees in the forest predicting positive class `1` on input $x$. -/
noncomputable def posVotes (F : FairMIPForest d) (x : Fin d → Option ℝ) : ℕ :=
  (F.trees.map (fun T ↦ (T.predict x : ℕ))).sum

lemma posVotes_def (F : FairMIPForest d) (x : Fin d → Option ℝ) :
    F.posVotes x = (F.trees.map (fun T ↦ (T.predict x : ℕ))).sum := by rfl

/-- Number of trees in the forest predicting negative class `0` on input $x$. -/
noncomputable def negVotes (F : FairMIPForest d) (x : Fin d → Option ℝ) : ℕ :=
  (F.trees.map (fun T ↦ 1 - (T.predict x : ℕ))).sum

lemma negVotes_def (F : FairMIPForest d) (x : Fin d → Option ℝ) :
    F.negVotes x = (F.trees.map (fun T ↦ 1 - (T.predict x : ℕ))).sum := by rfl

/-- Positive and negative tree votes partition the ensemble size `F.trees.length`. -/
theorem posVotes_add_negVotes (F : FairMIPForest d) (x : Fin d → Option ℝ) :
    F.posVotes x + F.negVotes x = F.trees.length := by
  rcases F with ⟨trees⟩
  simp only [posVotes_def, negVotes_def]
  induction trees with
  | nil => simp
  | cons T ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hT : (T.predict x : ℕ) + (1 - (T.predict x : ℕ)) = 1 := by
      rcases fin_two_eq_zero_or_one (T.predict x) with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    omega

/-- Majority-rule ensemble prediction: predicts `1` if positive votes are at least negative votes,
and `0` otherwise. -/
noncomputable def predictForest (F : FairMIPForest d) (x : Fin d → Option ℝ) : Fin 2 :=
  if F.negVotes x ≤ F.posVotes x then 1 else 0

lemma predictForest_def (F : FairMIPForest d) (x : Fin d → Option ℝ) :
    F.predictForest x = if F.negVotes x ≤ F.posVotes x then 1 else 0 := by rfl

@[simp]
lemma predictForest_eq_one_iff (F : FairMIPForest d) (x : Fin d → Option ℝ) :
    F.predictForest x = 1 ↔ F.negVotes x ≤ F.posVotes x := by
  rw [predictForest_def]
  split_ifs with h <;> simp [h]

@[simp]
lemma predictForest_eq_zero_iff (F : FairMIPForest d) (x : Fin d → Option ℝ) :
    F.predictForest x = 0 ↔ F.posVotes x < F.negVotes x := by
  rw [predictForest_def]
  split_ifs with h <;> simp [h, not_le.mp]

/-- A singleton Fair MIP Forest `[T]` agrees pointwise with `T.predict`. -/
@[simp]
theorem predictForest_singleton (T : MIATree d) (x : Fin d → Option ℝ) :
    (FairMIPForest.mk [T]).predictForest x = T.predict x := by
  rw [predictForest_def, posVotes_def, negVotes_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases fin_two_eq_zero_or_one (T.predict x) with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

end FairMIPForest

/-! ### Empirical 0-1 loss, group fairness regularizers, and regularized objective -/

/-- Finite labeled dataset of $n$ incomplete feature vectors in $(\mathbb{R} \cup \{*\})^d$ paired
with binary labels $y_i \in \{0, 1\}$ and binary sensitive attributes $s_i \in \{0, 1\}$. -/
@[ext]
structure IncompleteDataset (n d : ℕ) where
  /-- Incomplete feature vectors $x_i : \mathrm{Fin}\, d \to \mathrm{Option}\, \mathbb{R}$. -/
  x : Fin n → Fin d → Option ℝ
  /-- Binary class labels $y_i \in \{0, 1\}$. -/
  y : Fin n → Fin 2
  /-- Binary sensitive group attributes $s_i \in \{0, 1\}$. -/
  s : Fin n → Fin 2

/-- Confusion-matrix group fairness regularizers supported by Fair MIP Forest. -/
inductive FairnessMetric where
  /-- Group error-rate (accuracy) difference
  $|\widehat{\Pr}(\hat{Y} \neq Y \mid S = 0) - \widehat{\Pr}(\hat{Y} \neq Y \mid S = 1)|$. -/
  | accuracyDiff
  /-- False positive rate difference
  $|\widehat{\Pr}(\hat{Y} \neq Y \mid S = 0, Y = 0) -
    \widehat{\Pr}(\hat{Y} \neq Y \mid S = 1, Y = 0)|$. -/
  | fprDiff
  /-- False negative rate difference
  $|\widehat{\Pr}(\hat{Y} \neq Y \mid S = 0, Y = 1) -
    \widehat{\Pr}(\hat{Y} \neq Y \mid S = 1, Y = 1)|$. -/
  | fnrDiff
  /-- Equalized odds regularizer equal to the sum of empirical FPR difference and empirical FNR
  difference. -/
  | equalizedOdds
  deriving DecidableEq, Repr

section EmpiricalObjectives

variable {n d : ℕ}

/-- Empirical 0-1 classification risk $\ell(\mathcal{D}) = \frac{1}{n} \sum_{i=1}^n
\mathbf{1}[h(\tilde{x}_i) \neq y_i]$ on an incomplete dataset `D`. -/
noncomputable def empZeroOneLoss (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) : ℝ :=
  empRisk D.x D.y zeroOneLoss h

lemma empZeroOneLoss_def (D : IncompleteDataset n d) (h : (Fin d → Option ℝ) → Fin 2) :
    empZeroOneLoss D h = empRisk D.x D.y zeroOneLoss h := by rfl

/-- Division formula for `empZeroOneLoss`. -/
lemma empZeroOneLoss_eq_sum_div (D : IncompleteDataset n d) (h : (Fin d → Option ℝ) → Fin 2) :
    empZeroOneLoss D h = (∑ i : Fin n, zeroOneLoss (h (D.x i)) (D.y i)) / (n : ℝ) := by
  rw [empZeroOneLoss_def, empRisk_def, div_eq_inv_mul]

/-- Empirical 0-1 loss is always nonnegative. -/
lemma empZeroOneLoss_nonneg (D : IncompleteDataset n d) (h : (Fin d → Option ℝ) → Fin 2) :
    0 ≤ empZeroOneLoss D h := by
  rw [empZeroOneLoss_eq_sum_div]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ zeroOneLoss_nonneg _ _) (Nat.cast_nonneg n)

/-- Sample count in sensitive group $g \in \{0, 1\}$. -/
def groupCount (D : IncompleteDataset n d) (g : Fin 2) : ℝ :=
  ∑ i : Fin n, if D.s i = g then 1 else 0

lemma groupCount_def (D : IncompleteDataset n d) (g : Fin 2) :
    groupCount D g = ∑ i : Fin n, if D.s i = g then 1 else 0 := by rfl

lemma groupCount_zero_eq_sum (D : IncompleteDataset n d) :
    groupCount D 0 = ∑ i : Fin n, (1 - ((D.s i : ℕ) : ℝ)) := by
  rw [groupCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases fin_two_eq_zero_or_one (D.s i) with h0 | h1
  · simp [h0]
  · simp [h1]

lemma groupCount_one_eq_sum (D : IncompleteDataset n d) :
    groupCount D 1 = ∑ i : Fin n, ((D.s i : ℕ) : ℝ) := by
  rw [groupCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases fin_two_eq_zero_or_one (D.s i) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Number of misclassified samples in sensitive group $g \in \{0, 1\}$. -/
noncomputable def groupErrorCount (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) (g : Fin 2) : ℝ :=
  ∑ i : Fin n, if D.s i = g then zeroOneLoss (h (D.x i)) (D.y i) else 0

lemma groupErrorCount_def (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) (g : Fin 2) :
    groupErrorCount D h g =
      ∑ i : Fin n, if D.s i = g then zeroOneLoss (h (D.x i)) (D.y i) else 0 := by rfl

/-- Sample count in sensitive group $g \in \{0, 1\}$ with ground-truth label $c \in \{0, 1\}$. -/
def groupLabelCount (D : IncompleteDataset n d) (g c : Fin 2) : ℝ :=
  ∑ i : Fin n, if D.s i = g ∧ D.y i = c then 1 else 0

lemma groupLabelCount_def (D : IncompleteDataset n d) (g c : Fin 2) :
    groupLabelCount D g c = ∑ i : Fin n, if D.s i = g ∧ D.y i = c then 1 else 0 := by rfl

/-- Number of misclassified samples in sensitive group $g \in \{0, 1\}$ with ground-truth label
$c \in \{0, 1\}$. -/
noncomputable def groupClassErrorCount (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) (g c : Fin 2) : ℝ :=
  ∑ i : Fin n, if D.s i = g ∧ D.y i = c then zeroOneLoss (h (D.x i)) (D.y i) else 0

lemma groupClassErrorCount_def (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) (g c : Fin 2) :
    groupClassErrorCount D h g c =
      ∑ i : Fin n, if D.s i = g ∧ D.y i = c then zeroOneLoss (h (D.x i)) (D.y i) else 0 := by rfl

/-- Empirical accuracy (error-rate) difference between sensitive groups `0` and `1`. -/
noncomputable def empAccuracyDiff (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) : ℝ :=
  |groupErrorCount D h 0 / groupCount D 0 - groupErrorCount D h 1 / groupCount D 1|

lemma empAccuracyDiff_def (D : IncompleteDataset n d) (h : (Fin d → Option ℝ) → Fin 2) :
    empAccuracyDiff D h =
      |groupErrorCount D h 0 / groupCount D 0 - groupErrorCount D h 1 / groupCount D 1| := by rfl

/-- Empirical false positive rate difference between sensitive groups `0` and `1`. -/
noncomputable def empFprDiff (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) : ℝ :=
  |groupClassErrorCount D h 0 0 / groupLabelCount D 0 0 -
    groupClassErrorCount D h 1 0 / groupLabelCount D 1 0|

lemma empFprDiff_def (D : IncompleteDataset n d) (h : (Fin d → Option ℝ) → Fin 2) :
    empFprDiff D h =
      |groupClassErrorCount D h 0 0 / groupLabelCount D 0 0 -
        groupClassErrorCount D h 1 0 / groupLabelCount D 1 0| := by rfl

/-- Empirical false negative rate difference between sensitive groups `0` and `1`. -/
noncomputable def empFnrDiff (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) : ℝ :=
  |groupClassErrorCount D h 0 1 / groupLabelCount D 0 1 -
    groupClassErrorCount D h 1 1 / groupLabelCount D 1 1|

lemma empFnrDiff_def (D : IncompleteDataset n d) (h : (Fin d → Option ℝ) → Fin 2) :
    empFnrDiff D h =
      |groupClassErrorCount D h 0 1 / groupLabelCount D 0 1 -
        groupClassErrorCount D h 1 1 / groupLabelCount D 1 1| := by rfl

/-- Empirical equalized odds regularizer equal to the sum of empirical FPR difference and
empirical FNR difference. -/
noncomputable def empEqualizedOdds (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) : ℝ :=
  empFprDiff D h + empFnrDiff D h

lemma empEqualizedOdds_def (D : IncompleteDataset n d) (h : (Fin d → Option ℝ) → Fin 2) :
    empEqualizedOdds D h = empFprDiff D h + empFnrDiff D h := by rfl

/-- Unified empirical group fairness regularizer $\ell_{\mathrm{fair}}(\mathcal{D})$ parameterized
by `FairnessMetric`. -/
noncomputable def empFairnessReg (metric : FairnessMetric) (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) : ℝ :=
  match metric with
  | .accuracyDiff => empAccuracyDiff D h
  | .fprDiff => empFprDiff D h
  | .fnrDiff => empFnrDiff D h
  | .equalizedOdds => empEqualizedOdds D h

@[simp]
lemma empFairnessReg_accuracyDiff (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) :
    empFairnessReg .accuracyDiff D h = empAccuracyDiff D h := by rfl

@[simp]
lemma empFairnessReg_fprDiff (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) :
    empFairnessReg .fprDiff D h = empFprDiff D h := by rfl

@[simp]
lemma empFairnessReg_fnrDiff (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) :
    empFairnessReg .fnrDiff D h = empFnrDiff D h := by rfl

@[simp]
lemma empFairnessReg_equalizedOdds (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) :
    empFairnessReg .equalizedOdds D h = empFprDiff D h + empFnrDiff D h := by rfl

/-- Every empirical fairness regularizer in `FairnessMetric` is nonnegative. -/
lemma empFairnessReg_nonneg (metric : FairnessMetric) (D : IncompleteDataset n d)
    (h : (Fin d → Option ℝ) → Fin 2) :
    0 ≤ empFairnessReg metric D h := by
  cases metric with
  | accuracyDiff => exact abs_nonneg _
  | fprDiff => exact abs_nonneg _
  | fnrDiff => exact abs_nonneg _
  | equalizedOdds => exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Fairness-regularized MIA decision tree objective
$\ell(\mathcal{D}) + \lambda \cdot \ell_{\mathrm{fair}}(\mathcal{D})$ with regularization weight
$\lambda \in \mathbb{R}$. -/
noncomputable def fairMIPObjective (lam : ℝ) (metric : FairnessMetric)
    (D : IncompleteDataset n d) (T : MIATree d) : ℝ :=
  empZeroOneLoss D T.predict + lam * empFairnessReg metric D T.predict

lemma fairMIPObjective_def (lam : ℝ) (metric : FairnessMetric)
    (D : IncompleteDataset n d) (T : MIATree d) :
    fairMIPObjective lam metric D T =
      empZeroOneLoss D T.predict + lam * empFairnessReg metric D T.predict := by rfl

/-- For $\lambda \ge 0$, `fairMIPObjective` is nonnegative. -/
lemma fairMIPObjective_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (metric : FairnessMetric)
    (D : IncompleteDataset n d) (T : MIATree d) :
    0 ≤ fairMIPObjective lam metric D T :=
  add_nonneg (empZeroOneLoss_nonneg D T.predict)
    (mul_nonneg hlam (empFairnessReg_nonneg metric D T.predict))

end EmpiricalObjectives

/-! ### Worked depth-2 MIA tree example -/

section WorkedExample

/-- The $3 \times 4$ one-hot feature-selection matrix
$P = \begin{bmatrix} 0 & 0 & 1 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \end{bmatrix}$ for the worked
depth-2 MIA tree over $d = 4$ features. -/
def fig1MatrixP : Fin 3 → Fin 4 → Fin 2
  | 0 => oneHotVec 2
  | 1 => oneHotVec 0
  | 2 => oneHotVec 3

/-- Worked depth-2 `MIATree 4` with branch nodes `0, 1, 2` splitting on 0-indexed features
`2, 0, 3` at thresholds `[1.5, 0, -7]` with missingness routing `[true, false, false]` and leaf
predictions `[1, 0, 1, 0]` on breadth-first leaves `3, 4, 5, 6`. -/
def fig1Tree : MIATree 4 where
  depth := 2
  feature
    | 0 => 2
    | 1 => 0
    | 2 => 3
    | _ => 0
  threshold
    | 0 => 1.5
    | 1 => 0
    | 2 => -7
    | _ => 0
  missingLeft
    | 0 => true
    | 1 => false
    | 2 => false
    | _ => false
  leafLabel
    | 3 => 1
    | 4 => 0
    | 5 => 1
    | 6 => 0
    | _ => 0

/-- Worked incomplete sample $x = [-5, 100, 2.2, *]$ in $(\mathbb{R} \cup \{*\})^4$. -/
def fig1Sample : Fin 4 → Option ℝ
  | 0 => some (-5)
  | 1 => some 100
  | 2 => some 2.2
  | 3 => none

/-- Each row of `fig1MatrixP` is one-hot and extracts the corresponding branch feature of
`fig1Tree`. -/
theorem fig1MatrixP_oneHotFeature (v : Fin 3) :
    IsOneHotVec (fig1MatrixP v) ∧
      oneHotFeature (by decide) (fig1MatrixP v) = fig1Tree.feature v.val := by
  fin_cases v <;>
    refine ⟨isOneHotVec_oneHotVec _, oneHotFeature_eq_of_eq_one (by decide)
      (isOneHotVec_oneHotVec _) ?_⟩ <;> rfl

/-- At root node `0` (feature `2`, threshold `1.5`, `missingLeft = true`), sample value `2.2`
exceeds `1.5`, so `fig1Tree` branches right (`false`). -/
theorem fig1Tree_branchLeft_zero : fig1Tree.branchLeft 0 fig1Sample = false := by
  have hx : fig1Sample (fig1Tree.feature 0) = some (2.2 : ℝ) := rfl
  rw [MIATree.branchLeft_of_some _ _ _ _ hx, decide_eq_false_iff_not]
  norm_num [fig1Tree]

/-- At branch node `1` (feature `0`, threshold `0`, `missingLeft = false`), sample value `-5`
satisfies `-5 ≤ 0`, so `fig1Tree` branches left (`true`). -/
theorem fig1Tree_branchLeft_one : fig1Tree.branchLeft 1 fig1Sample = true := by
  have hx : fig1Sample (fig1Tree.feature 1) = some (-5 : ℝ) := rfl
  rw [MIATree.branchLeft_of_some _ _ _ _ hx, decide_eq_true_eq]
  norm_num [fig1Tree]

/-- At branch node `2` (feature `3`, threshold `-7`, `missingLeft = false`), the 4th coordinate is
missing (`none`), so `fig1Tree` branches right (`false`). -/
theorem fig1Tree_branchLeft_two : fig1Tree.branchLeft 2 fig1Sample = false := by
  have hx : fig1Sample (fig1Tree.feature 2) = none := rfl
  rw [MIATree.branchLeft_of_none _ _ _ hx]
  rfl

/-- Routing `fig1Sample` through `fig1Tree` reaches breadth-first leaf `6` (the fourth leaf in
`leafNodes 2 = {3, 4, 5, 6}`, corresponding to one-hot leaf vector `[0, 0, 0, 1]`). -/
theorem fig1Tree_routedLeaf : fig1Tree.routedLeaf fig1Sample = 6 := by
  rw [MIATree.routedLeaf_apply, QueryDecisionTree.routedLeaf_apply]
  change fig1Tree.toQueryDecisionTree.routeFrom 2 0 fig1Sample = 6
  rw [QueryDecisionTree.routeFrom_succ, MIATree.toQueryDecisionTree_branchLeft,
    fig1Tree_branchLeft_zero, routeStepBool_false, rightChild_apply]
  norm_num
  rw [fig1Tree_branchLeft_two, routeStepBool_false, rightChild_apply]

/-- Evaluating `fig1Tree` on `fig1Sample` predicts class `0` (`u_4 = 0`). -/
theorem fig1Tree_predict : fig1Tree.predict fig1Sample = 0 := by
  rw [MIATree.predict_apply, fig1Tree_routedLeaf]
  rfl

end WorkedExample

end Papers.arxiv_2109_10431
