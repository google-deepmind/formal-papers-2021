module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Aldeghi, Florian Häse, Riley J.
   Hickman, Isaac Tamblyn, and Alán Aspuru-Guzik, "Golem: An algorithm for robust experiment and
   process optimization", arXiv:2103.03716 (v2), https://arxiv.org/abs/2103.03716, DOI:
   https://doi.org/10.1039/D1SC01545A. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2103_03716.Defs
public import TauCeti.Probability.Distributions.Categorical.Basic

/-!
# Categorical Input Domains, One-Hot Simplices, and Tree Ensembles for Golem

Formalizes Golem's analytical expectation, second-moment, and variance decompositions over
$\mathbb{S}^{D \times C}$ and $(\mathrm{Fin}\,C)^D$ (`arXiv:2103.03716v2`, `SI S.1.C`): `oneHot`,
`oneHotEquiv`, `CategoricalBox`, `CategoricalTree` (`CategoricalTree.pureLeaf_prob_eq_weight`),
`CategoricalTreeEnsemble`, and concrete $D = 2, C = 3$ witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset Convexity Function
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2103_03716

private lemma sum_getElem_eq_map_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (∑ i : Fin L.length, f L[i]) = (L.map f).sum := by
  rw [← List.sum_ofFn]; exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ ↦ by simp)

/-! ### One-hot simplex encoding -/

/-- One-hot encoding of $x \in (\mathrm{Fin}\,C)^D$ in $\mathbb{R}^{D \times C}$. -/
@[expose] def oneHot {D C : ℕ} (x : Fin D → Fin C) : Fin D → Fin C → ℝ :=
  fun d c ↦ if x d = c then 1 else 0
lemma oneHot_def {D C : ℕ} (x : Fin D → Fin C) (d : Fin D) (c : Fin C) :
    oneHot x d c = if x d = c then 1 else 0 := rfl

/-- Every entry of a one-hot encoded categorical point lies in $\{0, 1\}$. -/
theorem oneHot_mem_zero_one {D C : ℕ} (x : Fin D → Fin C) (d : Fin D) (c : Fin C) :
    oneHot x d c = 0 ∨ oneHot x d c = 1 := by by_cases h : x d = c <;> simp [oneHot_def, h]

/-- Each dimension of a one-hot encoded categorical point sums to $1$ across categories. -/
theorem sum_oneHot_eq_one {D C : ℕ} (x : Fin D → Fin C) (d : Fin D) :
    ∑ c : Fin C, oneHot x d c = 1 := by simp [oneHot_def]

/-- One-hot encoding is injective: distinct categorical tuples map to distinct indicator arrays. -/
theorem oneHot_injective {D C : ℕ} : Function.Injective (@oneHot D C) := by
  intro x y h; funext d
  have h1 : oneHot x d (x d) = oneHot y d (x d) := congrFun (congrFun h d) (x d)
  simp only [oneHot_def, ↓reduceIte] at h1
  by_contra hne
  rw [ite_eq_right (fun heq ↦ hne heq.symm)] at h1
  exact one_ne_zero h1

/-- Surjectivity onto $\mathbb{S}^{D \times C}$: every binary matrix $z \in \{0, 1\}^{D \times C}$
with unit row sums $\sum_{c=1}^C z_{d,c} = 1$ arises from a categorical tuple via `oneHot`. -/
theorem exists_oneHot_eq_of_zero_one_sum_one {D C : ℕ} (z : Fin D → Fin C → ℝ)
    (hz01 : ∀ d c, z d c = 0 ∨ z d c = 1) (hzsum : ∀ d, ∑ c : Fin C, z d c = 1) :
    ∃ x : Fin D → Fin C, oneHot x = z := by
  have hex : ∀ d : Fin D, ∃ c₀ : Fin C, z d c₀ = 1 := fun d ↦ by
    by_contra hnone; push Not at hnone
    have hsum0 : ∑ c : Fin C, z d c = 0 :=
      Finset.sum_eq_zero fun c _ ↦ (hz01 d c).elim id fun hc1 ↦ absurd hc1 (hnone c)
    linarith [hzsum d]
  choose x hx using hex
  refine ⟨x, funext fun d ↦ funext fun c ↦ ?_⟩
  rw [oneHot_def]
  by_cases hxc : x d = c
  · rw [ite_eq_left hxc, ← hxc, hx d]
  · rw [ite_eq_right hxc]
    refine (hz01 d c).elim Eq.symm fun hc1 ↦ False.elim ?_
    have hpair : ∑ i ∈ ({x d, c} : Finset (Fin C)), z d i ≤ ∑ i : Fin C, z d i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
        rcases hz01 d i with hi0 | hi1 <;> linarith
    rw [Finset.sum_pair hxc] at hpair
    linarith [hzsum d, hx d]

/-- Canonical equivalence between $(\mathrm{Fin}\,C)^D$ and $\mathbb{S}^{D \times C}$. -/
@[expose] noncomputable def oneHotEquiv (D C : ℕ) : (Fin D → Fin C) ≃
    {z : Fin D → Fin C → ℝ // (∀ d c, z d c = 0 ∨ z d c = 1) ∧ ∀ d, ∑ c : Fin C, z d c = 1} :=
  Equiv.ofBijective (fun x ↦ ⟨oneHot x, oneHot_mem_zero_one x, sum_oneHot_eq_one x⟩)
    ⟨fun _ _ h ↦ oneHot_injective (congrArg Subtype.val h), fun ⟨z, hz01, hzsum⟩ ↦
      (exists_oneHot_eq_of_zero_one_sum_one z hz01 hzsum).elim fun x hx ↦ ⟨x, Subtype.ext hx⟩⟩

@[simp] lemma oneHotEquiv_apply {D C : ℕ} (x : Fin D → Fin C) :
    ((oneHotEquiv D C x : {z : Fin D → Fin C → ℝ //
        (∀ d c, z d c = 0 ∨ z d c = 1) ∧ ∀ d, ∑ c : Fin C, z d c = 1}) :
      Fin D → Fin C → ℝ) = oneHot x := rfl

/-! ### Categorical rectangular tiles -/

/-- A $D$-dimensional categorical rectangular tile
$\mathcal{T}_m^{D \times C} = \prod_{d=1}^D A_{m,d}$ with $A_{m,d} \subseteq \mathrm{Fin}\,C$. -/
@[ext]
structure CategoricalBox (D C : ℕ) where
  /-- Admissible category subset in each dimension $d$. -/
  allowed : Fin D → Finset (Fin C)

namespace CategoricalBox

/-- Full categorical space $(\mathrm{Fin}\,C)^D$. -/
@[expose] def univ (D C : ℕ) : CategoricalBox D C := ⟨fun _ ↦ Finset.univ⟩
lemma univ_def (D C : ℕ) : univ D C = ⟨fun _ ↦ Finset.univ⟩ := rfl

/-- Set realization of a categorical box inside $(\mathrm{Fin}\,C)^D$. -/
@[expose] def toSet {D C : ℕ} (B : CategoricalBox D C) : Set (Fin D → Fin C) :=
  Set.univ.pi fun d ↦ (B.allowed d : Set (Fin C))
lemma toSet_def {D C : ℕ} (B : CategoricalBox D C) :
    B.toSet = Set.univ.pi fun d ↦ (B.allowed d : Set (Fin C)) := rfl

@[simp] lemma mem_toSet_iff {D C : ℕ} (B : CategoricalBox D C) (x : Fin D → Fin C) :
    x ∈ B.toSet ↔ ∀ d : Fin D, x d ∈ B.allowed d := by simp [toSet_def]
@[simp] lemma toSet_univ (D C : ℕ) : (CategoricalBox.univ D C).toSet = Set.univ := by
  ext x; simp [univ_def]

/-- Filter coordinate $d$ to categories inside subset $S \subseteq \mathrm{Fin}\,C$. -/
@[expose] def splitIn {D C : ℕ} (B : CategoricalBox D C) (d : Fin D) (S : Finset (Fin C)) :
    CategoricalBox D C := ⟨Function.update B.allowed d (B.allowed d ∩ S)⟩
lemma splitIn_def {D C : ℕ} (B : CategoricalBox D C) (d : Fin D) (S : Finset (Fin C)) :
    B.splitIn d S = ⟨Function.update B.allowed d (B.allowed d ∩ S)⟩ := rfl

/-- Filter coordinate $d$ to categories outside subset $S \subseteq \mathrm{Fin}\,C$. -/
@[expose] def splitOut {D C : ℕ} (B : CategoricalBox D C) (d : Fin D) (S : Finset (Fin C)) :
    CategoricalBox D C := ⟨Function.update B.allowed d (B.allowed d \ S)⟩
lemma splitOut_def {D C : ℕ} (B : CategoricalBox D C) (d : Fin D) (S : Finset (Fin C)) :
    B.splitOut d S = ⟨Function.update B.allowed d (B.allowed d \ S)⟩ := rfl

/-- Coordinatewise intersection of two $D$-dimensional categorical boxes. -/
@[expose] def inter {D C : ℕ} (B₁ B₂ : CategoricalBox D C) : CategoricalBox D C :=
  ⟨fun d ↦ B₁.allowed d ∩ B₂.allowed d⟩
lemma inter_def {D C : ℕ} (B₁ B₂ : CategoricalBox D C) :
    B₁.inter B₂ = ⟨fun d ↦ B₁.allowed d ∩ B₂.allowed d⟩ := rfl

@[simp] lemma allowed_univ {D C : ℕ} (d : Fin D) :
    (CategoricalBox.univ D C).allowed d = Finset.univ := rfl
@[simp] lemma allowed_splitIn_self {D C : ℕ} (B : CategoricalBox D C) (d : Fin D)
    (S : Finset (Fin C)) : (B.splitIn d S).allowed d = B.allowed d ∩ S := by simp [splitIn_def]
@[simp] lemma allowed_splitIn_of_ne {D C : ℕ} (B : CategoricalBox D C) {d i : Fin D} (h : i ≠ d)
    (S : Finset (Fin C)) : (B.splitIn d S).allowed i = B.allowed i := by simp [splitIn_def, h]
@[simp] lemma allowed_splitOut_self {D C : ℕ} (B : CategoricalBox D C) (d : Fin D)
    (S : Finset (Fin C)) : (B.splitOut d S).allowed d = B.allowed d \ S := by simp [splitOut_def]
@[simp] lemma allowed_splitOut_of_ne {D C : ℕ} (B : CategoricalBox D C) {d i : Fin D} (h : i ≠ d)
    (S : Finset (Fin C)) : (B.splitOut d S).allowed i = B.allowed i := by simp [splitOut_def, h]
@[simp] lemma allowed_inter {D C : ℕ} (B₁ B₂ : CategoricalBox D C) (d : Fin D) :
    (B₁.inter B₂).allowed d = B₁.allowed d ∩ B₂.allowed d := rfl
@[simp] lemma univ_inter {D C : ℕ} (B : CategoricalBox D C) :
    (CategoricalBox.univ D C).inter B = B := by ext d c; simp
@[simp] lemma inter_univ {D C : ℕ} (B : CategoricalBox D C) :
    B.inter (CategoricalBox.univ D C) = B := by ext d c; simp

private lemma toSet_update_inter {D C : ℕ} (B : CategoricalBox D C) (d : Fin D)
    (T : Finset (Fin C)) :
    (⟨Function.update B.allowed d (B.allowed d ∩ T)⟩ : CategoricalBox D C).toSet =
      B.toSet ∩ {x : Fin D → Fin C | x d ∈ T} := by
  ext x; simp only [mem_toSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, (Finset.mem_inter.mp (by simpa using h d)).2⟩,
    fun ⟨hB, hx⟩ i ↦ ?_⟩
  · rcases eq_or_ne i d with rfl | hi
    · exact (Finset.mem_inter.mp (by simpa using h i)).1
    · simpa [hi] using h i
  · rcases eq_or_ne i d with rfl | hi
    · simp [hB i, hx]
    · simp [hi, hB i]

/-- Left categorical box split restricts coordinate $d$ to categories inside $S$. -/
lemma toSet_splitIn {D C : ℕ} (B : CategoricalBox D C) (d : Fin D) (S : Finset (Fin C)) :
    (B.splitIn d S).toSet = B.toSet ∩ {x : Fin D → Fin C | x d ∈ S} :=
  toSet_update_inter B d S

/-- Right categorical box split restricts coordinate $d$ to categories outside $S$. -/
lemma toSet_splitOut {D C : ℕ} (B : CategoricalBox D C) (d : Fin D) (S : Finset (Fin C)) :
    (B.splitOut d S).toSet = B.toSet ∩ {x : Fin D → Fin C | x d ∉ S} := by
  rw [splitOut_def, Finset.sdiff_eq_inter_compl, toSet_update_inter]
  ext x; simp

/-- Coordinatewise intersection of categorical boxes corresponds to set intersection. -/
lemma toSet_inter {D C : ℕ} (B₁ B₂ : CategoricalBox D C) :
    (B₁.inter B₂).toSet = B₁.toSet ∩ B₂.toSet := by
  ext x; simp only [mem_toSet_iff, allowed_inter, Finset.mem_inter, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun d ↦ (h d).1, fun d ↦ (h d).2⟩, fun ⟨h₁, h₂⟩ d ↦ ⟨h₁ d, h₂ d⟩⟩

/-- Coordinate tile probability formula for $p_d \in \Delta^{C-1}$. -/
theorem categoricalMeasure_real_allowed {C : ℕ} (p : StdSimplex ℝ≥0 (Fin C))
    (A : Finset (Fin C)) :
    (TauCeti.Probability.categoricalMeasure p).real (A : Set (Fin C)) =
      ∑ c : Fin C, (p.weights c : ℝ) * (if c ∈ A then 1 else 0) := by
  rw [measureReal_def, show (∑ c : Fin C, (p.weights c : ℝ) * (if c ∈ A then 1 else 0)) =
      ∑ c ∈ A, (p.weights c : ℝ) by simp [mul_ite],
    show (A : Set (Fin C)) = ⋃ c ∈ A, ({c} : Set (Fin C)) from by ext c; simp,
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top),
    TauCeti.Probability.categoricalMeasure_singleton]

/-- Product tile probability formula under independent simplex distributions. -/
theorem measureReal_pi_categorical_eq_prod {D C : ℕ} (B : CategoricalBox D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    (Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)).real B.toSet =
      ∏ d : Fin D, ∑ c : Fin C, ((p d).weights c : ℝ) * (if c ∈ B.allowed d then 1 else 0) := by
  rw [measureReal_def, toSet_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun d _ ↦ by
    rw [← measureReal_def, categoricalMeasure_real_allowed]

end CategoricalBox

/-! ### Categorical regression trees -/

/-- A regression tree over $(\mathrm{Fin}\,C)^D$, splitting internal nodes on `x dim ∈ subset`. -/
inductive CategoricalTree (D C : ℕ) where
  /-- Leaf predicting constant value $v \in \mathbb{R}$. -/
  | leaf (val : ℝ) : CategoricalTree D C
  /-- Internal split on `x dim ∈ subset`. -/
  | node (dim : Fin D) (subset : Finset (Fin C)) (left right : CategoricalTree D C) :
      CategoricalTree D C

namespace CategoricalTree

/-- Pointwise evaluation of a categorical regression tree. -/
@[expose] def eval {D C : ℕ} : CategoricalTree D C → (Fin D → Fin C) → ℝ
  | leaf v, _ => v
  | node d S l r, x => if x d ∈ S then l.eval x else r.eval x
@[simp] lemma eval_leaf {D C : ℕ} (v : ℝ) (x : Fin D → Fin C) :
    (leaf v : CategoricalTree D C).eval x = v := rfl
@[simp] lemma eval_node {D C : ℕ} (d : Fin D) (S : Finset (Fin C))
    (l r : CategoricalTree D C) (x : Fin D → Fin C) :
    (node d S l r).eval x = if x d ∈ S then l.eval x else r.eval x := rfl

/-- Number of leaves $M \in \mathbb{N}^*$ of a categorical regression tree. -/
@[expose] def numLeaves {D C : ℕ} : CategoricalTree D C → ℕ
  | leaf _ => 1
  | node _ _ l r => l.numLeaves + r.numLeaves
@[simp] lemma numLeaves_leaf {D C : ℕ} (v : ℝ) :
    (leaf v : CategoricalTree D C).numLeaves = 1 := rfl
@[simp] lemma numLeaves_node {D C : ℕ} (d : Fin D) (S : Finset (Fin C))
    (l r : CategoricalTree D C) : (node d S l r).numLeaves = l.numLeaves + r.numLeaves := rfl

/-- Maximum root-to-leaf depth of a categorical regression tree. -/
@[expose] def depth {D C : ℕ} : CategoricalTree D C → ℕ
  | leaf _ => 0
  | node _ _ l r => 1 + max l.depth r.depth
@[simp] lemma depth_leaf {D C : ℕ} (v : ℝ) : (leaf v : CategoricalTree D C).depth = 0 := rfl
@[simp] lemma depth_node {D C : ℕ} (d : Fin D) (S : Finset (Fin C))
    (l r : CategoricalTree D C) : (node d S l r).depth = 1 + max l.depth r.depth := rfl

/-- Extract leaf boxes inside a bounding categorical box `B`. -/
@[expose] def leavesIn {D C : ℕ} :
    CategoricalTree D C → CategoricalBox D C → List (CategoricalBox D C × ℝ)
  | leaf v, B => [(B, v)]
  | node d S l r, B => l.leavesIn (B.splitIn d S) ++ r.leavesIn (B.splitOut d S)
@[simp] lemma leavesIn_leaf {D C : ℕ} (v : ℝ) (B : CategoricalBox D C) :
    (leaf v : CategoricalTree D C).leavesIn B = [(B, v)] := rfl
@[simp] lemma leavesIn_node {D C : ℕ} (d : Fin D) (S : Finset (Fin C))
    (l r : CategoricalTree D C) (B : CategoricalBox D C) :
    (node d S l r).leavesIn B = l.leavesIn (B.splitIn d S) ++ r.leavesIn (B.splitOut d S) := rfl

/-- Finite categorical tessellation induced by `T`. -/
@[expose] def leaves {D C : ℕ} (T : CategoricalTree D C) : List (CategoricalBox D C × ℝ) :=
  T.leavesIn (CategoricalBox.univ D C)
lemma leaves_def {D C : ℕ} (T : CategoricalTree D C) :
    T.leaves = T.leavesIn (CategoricalBox.univ D C) := rfl

/-- Closed-form Golem expectation over categorical inputs. -/
@[expose] noncomputable def golemExpectation {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) : ℝ :=
  ∑ i : Fin T.leaves.length, (T.leaves[i]).2 * ∏ d : Fin D, ∑ c : Fin C,
    ((p d).weights c : ℝ) * (if c ∈ (T.leaves[i]).1.allowed d then 1 else 0)
lemma golemExpectation_def {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    T.golemExpectation p = ∑ i : Fin T.leaves.length, (T.leaves[i]).2 * ∏ d : Fin D,
      ∑ c : Fin C, ((p d).weights c : ℝ) *
        (if c ∈ (T.leaves[i]).1.allowed d then 1 else 0) := rfl

/-- Recursive Golem expectation of a categorical subtree restricted to categorical box `B`. -/
@[expose] noncomputable def golemExpectationIn {D C : ℕ} :
    CategoricalTree D C → CategoricalBox D C → (Fin D → StdSimplex ℝ≥0 (Fin C)) → ℝ
  | leaf v, B, p =>
      v * ∏ d : Fin D, ∑ c : Fin C, ((p d).weights c : ℝ) * (if c ∈ B.allowed d then 1 else 0)
  | node d S l r, B, p =>
      l.golemExpectationIn (B.splitIn d S) p + r.golemExpectationIn (B.splitOut d S) p
@[simp] lemma golemExpectationIn_leaf {D C : ℕ} (v : ℝ) (B : CategoricalBox D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    (leaf v : CategoricalTree D C).golemExpectationIn B p =
      v * ∏ d : Fin D, ∑ c : Fin C, ((p d).weights c : ℝ) * (if c ∈ B.allowed d then 1 else 0) :=
  rfl
@[simp] lemma golemExpectationIn_node {D C : ℕ} (d : Fin D) (S : Finset (Fin C))
    (l r : CategoricalTree D C) (B : CategoricalBox D C) (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    (node d S l r).golemExpectationIn B p =
      l.golemExpectationIn (B.splitIn d S) p + r.golemExpectationIn (B.splitOut d S) p := rfl

/-- Closed-form Golem second moment over categorical inputs. -/
@[expose] noncomputable def golemSecondMoment {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) : ℝ :=
  ∑ i : Fin T.leaves.length, (T.leaves[i]).2 ^ 2 * ∏ d : Fin D, ∑ c : Fin C,
    ((p d).weights c : ℝ) * (if c ∈ (T.leaves[i]).1.allowed d then 1 else 0)
lemma golemSecondMoment_def {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    T.golemSecondMoment p = ∑ i : Fin T.leaves.length, (T.leaves[i]).2 ^ 2 * ∏ d : Fin D,
      ∑ c : Fin C, ((p d).weights c : ℝ) *
        (if c ∈ (T.leaves[i]).1.allowed d then 1 else 0) := rfl

private lemma leaf_subset_of_mem_leavesIn {D C : ℕ} (T : CategoricalTree D C)
    {B : CategoricalBox D C} {tile : CategoricalBox D C × ℝ} (ht : tile ∈ T.leavesIn B) :
    tile.1.toSet ⊆ B.toSet := by
  induction T generalizing B with
  | leaf _ => simp only [leavesIn_leaf, List.mem_singleton] at ht; subst ht; exact Subset.rfl
  | node d S l r ihl ihr =>
    simp only [leavesIn_node, List.mem_append] at ht
    rcases ht with hl | hr
    · exact (ihl hl).trans (by rw [CategoricalBox.toSet_splitIn]; exact inter_subset_left)
    · exact (ihr hr).trans (by rw [CategoricalBox.toSet_splitOut]; exact inter_subset_left)

/-- Constant leaf-tile evaluation: $T(x) = f_m$ on each leaf tile $\mathcal{T}_m^{D \times C}$. -/
theorem eval_eq_of_mem_leavesIn {D C : ℕ} (T : CategoricalTree D C) {B : CategoricalBox D C}
    {tile : CategoricalBox D C × ℝ} (ht : tile ∈ T.leavesIn B) {x : Fin D → Fin C}
    (hx : x ∈ tile.1.toSet) : T.eval x = tile.2 := by
  induction T generalizing B with
  | leaf _ => simp only [leavesIn_leaf, List.mem_singleton] at ht; subst ht; rfl
  | node d S l r ihl ihr =>
    simp only [leavesIn_node, List.mem_append] at ht
    rcases ht with hl | hr
    · have hxL : x d ∈ S :=
        (CategoricalBox.toSet_splitIn B d S ▸ l.leaf_subset_of_mem_leavesIn hl hx).2
      rw [eval_node, ite_eq_left hxL]; exact ihl hl
    · have hxR : x d ∉ S :=
        (CategoricalBox.toSet_splitOut B d S ▸ r.leaf_subset_of_mem_leavesIn hr hx).2
      rw [eval_node, ite_eq_right hxR]; exact ihr hr

/-- On every leaf tile of `T.leaves`, the categorical tree evaluates to the constant leaf value. -/
theorem eval_eq_of_mem_leaves {D C : ℕ} (T : CategoricalTree D C)
    {tile : CategoricalBox D C × ℝ} (ht : tile ∈ T.leaves) {x : Fin D → Fin C}
    (hx : x ∈ tile.1.toSet) : T.eval x = tile.2 := by
  rw [leaves_def] at ht; exact T.eval_eq_of_mem_leavesIn ht hx

private lemma pairwise_disjoint_leavesIn {D C : ℕ} (T : CategoricalTree D C)
    (B : CategoricalBox D C) :
    (T.leavesIn B).Pairwise (fun a b ↦ Disjoint a.1.toSet b.1.toSet) := by
  induction T generalizing B with
  | leaf _ => simp
  | node d S l r ihl ihr =>
    rw [leavesIn_node, List.pairwise_append]
    refine ⟨ihl _, ihr _, fun a ha b hb ↦ Disjoint.mono (l.leaf_subset_of_mem_leavesIn ha)
      (r.leaf_subset_of_mem_leavesIn hb) (Set.disjoint_left.2 fun _ hxL hxR ↦ ?_)⟩
    rw [CategoricalBox.toSet_splitIn] at hxL; rw [CategoricalBox.toSet_splitOut] at hxR
    exact hxR.2 hxL.2

private lemma biUnion_leavesIn_eq {D C : ℕ} (T : CategoricalTree D C) (B : CategoricalBox D C) :
    (⋃ i : Fin (T.leavesIn B).length, ((T.leavesIn B)[i]).1.toSet) = B.toSet := by
  induction T generalizing B with
  | leaf _ => ext x; simp
  | node d S l r ihl ihr =>
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨_, hi⟩ ↦ (node d S l r).leaf_subset_of_mem_leavesIn (List.getElem_mem ..) hi,
      fun hxB ↦ ?_⟩
    by_cases hxd : x d ∈ S
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ((ihl (B.splitIn d S)).symm ▸
        (by rw [CategoricalBox.toSet_splitIn]; exact ⟨hxB, hxd⟩ : x ∈ (B.splitIn d S).toSet))
      exact ⟨⟨j.val, by simp; omega⟩, by simpa [List.getElem_append_left j.isLt] using hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ((ihr (B.splitOut d S)).symm ▸
        (by rw [CategoricalBox.toSet_splitOut]; exact ⟨hxB, hxd⟩ : x ∈ (B.splitOut d S).toSet))
      exact ⟨⟨(l.leavesIn (B.splitIn d S)).length + j.val, by simp⟩,
        by simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hj⟩

/-- The indexed leaf tiles of a categorical regression tree are pairwise disjoint. -/
theorem pairwiseDisjoint_leaves {D C : ℕ} (T : CategoricalTree D C) :
    Pairwise (Disjoint on fun i : Fin T.leaves.length ↦ (T.leaves[i]).1.toSet) := by
  have hp := List.pairwise_iff_getElem.mp (T.pairwise_disjoint_leavesIn (CategoricalBox.univ D C))
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hp i.val j.val i.isLt j.isLt h
  · exact (hp j.val i.val j.isLt i.isLt h).symm

/-- The leaf tiles of a categorical regression tree partition all of $(\mathrm{Fin}\,C)^D$. -/
theorem iUnion_leaves_eq_univ {D C : ℕ} (T : CategoricalTree D C) :
    (⋃ i : Fin T.leaves.length, (T.leaves[i]).1.toSet) = Set.univ :=
  (T.biUnion_leavesIn_eq (CategoricalBox.univ D C)).trans (CategoricalBox.toSet_univ D C)

/-- Canonical `FiniteTessellation (Fin D → Fin C)` induced by a categorical tree. -/
@[expose] def toTessellation {D C : ℕ} (T : CategoricalTree D C) :
    FiniteTessellation (Fin D → Fin C) where
  numTiles := T.leaves.length
  tile i := (T.leaves[i]).1.toSet
  val i := (T.leaves[i]).2
  measurableSet_tile _ := MeasurableSet.of_discrete
  pairwiseDisjoint := T.pairwiseDisjoint_leaves
  iUnion_eq_univ := T.iUnion_leaves_eq_univ

/-- Evaluating the tessellation induced by `T` agrees pointwise with `T.eval`. -/
theorem toTessellation_eval_eq {D C : ℕ} (T : CategoricalTree D C) (x : Fin D → Fin C) :
    T.toTessellation.eval x = T.eval x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (T.toTessellation.iUnion_eq_univ ▸ Set.mem_univ x : x ∈ ⋃ i, T.toTessellation.tile i)
  rw [T.toTessellation.eval_eq_of_mem hi]
  exact (T.eval_eq_of_mem_leaves (List.getElem_mem ..) hi).symm

private lemma eval_eq_sum_indicator {D C : ℕ} (T : CategoricalTree D C) (x : Fin D → Fin C) :
    T.eval x = ∑ i : Fin T.leaves.length,
      ((T.leaves[i]).1.toSet).indicator (fun _ ↦ (T.leaves[i]).2) x := by
  rw [← T.toTessellation_eval_eq, FiniteTessellation.eval_def]; rfl

/-- Every categorical tree belongs to $L^p(\mu)$ for any finite measure $\mu$. -/
theorem memLp_eval {D C : ℕ} (T : CategoricalTree D C) (μ : Measure (Fin D → Fin C))
    [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp T.eval p μ := by
  rw [show T.eval = T.toTessellation.eval from funext fun x ↦ (T.toTessellation_eval_eq x).symm]
  exact T.toTessellation.memLp_eval μ p

/-- Every categorical tree is integrable with respect to any finite measure $\mu$. -/
theorem integrable_eval {D C : ℕ} (T : CategoricalTree D C) (μ : Measure (Fin D → Fin C))
    [IsFiniteMeasure μ] : Integrable T.eval μ :=
  memLp_one_iff_integrable.mp (T.memLp_eval μ 1)

private lemma list_map_sum_leavesIn_eq_golemExpectationIn {D C : ℕ} (T : CategoricalTree D C)
    (B : CategoricalBox D C) (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    ((T.leavesIn B).map fun tile ↦ tile.2 * ∏ d : Fin D, ∑ c : Fin C,
        ((p d).weights c : ℝ) * (if c ∈ tile.1.allowed d then 1 else 0)).sum =
      T.golemExpectationIn B p := by
  induction T generalizing B with
  | leaf v => simp
  | node d S l r ihl ihr =>
    rw [leavesIn_node, List.map_append, List.sum_append, ihl, ihr, golemExpectationIn_node]

/-- Recursive evaluation identity for categorical trees. -/
theorem golemExpectation_eq_golemExpectationIn {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    T.golemExpectation p = T.golemExpectationIn (CategoricalBox.univ D C) p := by
  rw [golemExpectation_def, sum_getElem_eq_map_sum T.leaves (fun tile ↦ tile.2 * ∏ d : Fin D,
      ∑ c : Fin C, ((p d).weights c : ℝ) * (if c ∈ tile.1.allowed d then 1 else 0)),
    leaves_def, list_map_sum_leavesIn_eq_golemExpectationIn]

/-- General tile-expectation identity for $\varphi \circ T$ on categorical inputs. -/
theorem integral_comp_eval_eq_sum_tiles {D C : ℕ} (T : CategoricalTree D C) (φ : ℝ → ℝ)
    (μ : Measure (Fin D → Fin C)) [IsFiniteMeasure μ] :
    ∫ x, φ (T.eval x) ∂μ =
      ∑ i : Fin T.leaves.length, φ (T.leaves[i]).2 * μ.real (T.leaves[i]).1.toSet := by
  simp_rw [← T.toTessellation_eval_eq]
  exact T.toTessellation.integral_comp_eval_eq_sum φ μ

/-- **Main categorical Golem identity**: under independent categorical simplex uncertainties
$p_1, \dots, p_D \in \Delta^{C-1}$, the expectation of `T.eval` equals `T.golemExpectation p`. -/
theorem integral_eval_pi_eq_golemExpectation {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    ∫ x, T.eval x ∂(Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)) =
      T.golemExpectation p := by
  rw [show (∫ x, T.eval x ∂_) = ∫ x, id (T.eval x) ∂_ from rfl,
    T.integral_comp_eval_eq_sum_tiles id _, golemExpectation_def]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ (CategoricalBox.measureReal_pi_categorical_eq_prod _ _)

/-- Closed-form second moment for a categorical regression tree under independent simplex laws. -/
theorem integral_sq_eval_pi_eq_golemSecondMoment {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    ∫ x, (T.eval x) ^ 2 ∂(Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)) =
      T.golemSecondMoment p := by
  rw [T.integral_comp_eval_eq_sum_tiles (· ^ 2), golemSecondMoment_def]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ (CategoricalBox.measureReal_pi_categorical_eq_prod _ _)

/-- Closed-form variance for a categorical regression tree under independent simplex laws. -/
theorem variance_eval_pi_eq_golem {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    Var[T.eval; Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)] =
      T.golemSecondMoment p - (T.golemExpectation p) ^ 2 := by
  rw [variance_eq_sub (T.memLp_eval _ 2), T.integral_eval_pi_eq_golemExpectation p]
  change ∫ x, (T.eval x) ^ 2 ∂_ - (T.golemExpectation p) ^ 2 = _
  rw [T.integral_sq_eval_pi_eq_golemSecondMoment p]

/-- Pure-leaf simplification: when a leaf tile contains a single category $c_0$ in dimension $d$,
the indicator sum collapses to $p_d(c_0)$. -/
theorem pureLeaf_prob_eq_weight {C : ℕ} (p : StdSimplex ℝ≥0 (Fin C)) (c₀ : Fin C) :
    ∑ c : Fin C, (p.weights c : ℝ) * (if c ∈ ({c₀} : Finset (Fin C)) then 1 else 0) =
      (p.weights c₀ : ℝ) := by simp

/-- When every leaf tile of a categorical tree is pure in every dimension, `golemExpectation`
reduces directly to a product of point weights. -/
theorem golemExpectation_eq_of_pureLeaves {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) (cLeaf : Fin T.leaves.length → Fin D → Fin C)
    (hpure : ∀ i d, (T.leaves[i]).1.allowed d = {cLeaf i d}) :
    T.golemExpectation p =
      ∑ i : Fin T.leaves.length,
        (T.leaves[i]).2 * ∏ d : Fin D, ((p d).weights (cLeaf i d) : ℝ) := by
  rw [golemExpectation_def]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.prod_congr rfl fun d _ ↦ ?_)
  rw [hpure i d]; exact pureLeaf_prob_eq_weight (p d) (cLeaf i d)

/-- Finite simplex-sum Golem expectation formula over $(\mathrm{Fin}\,C)^D$. -/
theorem sum_eval_mul_prod_weights_eq_golemExpectation {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    (∑ x : Fin D → Fin C, T.eval x * ∏ d : Fin D, ((p d).weights (x d) : ℝ)) =
      T.golemExpectation p := by
  let μ := Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)
  rw [← T.integral_eval_pi_eq_golemExpectation p, integral_fintype (T.integrable_eval μ)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsing : ({x} : Set (Fin D → Fin C)) = (⟨fun d ↦ {x d}⟩ : CategoricalBox D C).toSet := by
    ext y; simp [funext_iff]
  rw [smul_eq_mul, hsing, CategoricalBox.measureReal_pi_categorical_eq_prod, mul_comm]
  simp

end CategoricalTree

/-! ### Categorical regression tree ensembles -/

/-- Finite ensemble of $T$ categorical regression trees over $(\mathrm{Fin}\,C)^D$. -/
@[ext]
structure CategoricalTreeEnsemble (D C : ℕ) where
  /-- Number of trees $T$. -/
  size : ℕ
  /-- Indexed family of categorical regression trees $f_1, \dots, f_T$. -/
  trees : Fin size → CategoricalTree D C

namespace CategoricalTreeEnsemble

/-- Ensemble prediction $\bar{f}(\bm{x}) = \frac{1}{T} \sum_{t=1}^T f_t(\bm{x})$. -/
@[expose] noncomputable def eval {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (x : Fin D → Fin C) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x
lemma eval_def {D C : ℕ} (E : CategoricalTreeEnsemble D C) (x : Fin D → Fin C) :
    E.eval x = (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x := rfl

/-- Closed-form Golem expectation for a categorical tree ensemble. -/
@[expose] noncomputable def golemExpectation {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).golemExpectation p
lemma golemExpectation_def {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    E.golemExpectation p = (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).golemExpectation p := rfl

/-- Closed-form Golem second moment for a categorical tree ensemble via pairwise leaf
intersections. -/
@[expose] noncomputable def golemSecondMoment {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) : ℝ :=
  (E.size : ℝ)⁻¹ ^ 2 * ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size,
    ∑ i₁ : Fin (E.trees t₁).leaves.length, ∑ i₂ : Fin (E.trees t₂).leaves.length,
      ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2 * ∏ d : Fin D, ∑ c : Fin C,
        ((p d).weights c : ℝ) * (if c ∈ ((E.trees t₁).leaves[i₁]).1.allowed d ∩
          ((E.trees t₂).leaves[i₂]).1.allowed d then 1 else 0)
lemma golemSecondMoment_def {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    E.golemSecondMoment p = (E.size : ℝ)⁻¹ ^ 2 * ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size,
      ∑ i₁ : Fin (E.trees t₁).leaves.length, ∑ i₂ : Fin (E.trees t₂).leaves.length,
        ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2 * ∏ d : Fin D, ∑ c : Fin C,
          ((p d).weights c : ℝ) * (if c ∈ ((E.trees t₁).leaves[i₁]).1.allowed d ∩
            ((E.trees t₂).leaves[i₂]).1.allowed d then 1 else 0) := rfl

/-- Across-tree empirical variance $\frac{1}{T}\sum_{t=1}^T (g_t(p) - \bar{g}(p))^2$. -/
@[expose] noncomputable def acrossTreeVariance {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, ((E.trees t).golemExpectation p - E.golemExpectation p) ^ 2
lemma acrossTreeVariance_def {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    E.acrossTreeVariance p = (E.size : ℝ)⁻¹ *
      ∑ t : Fin E.size, ((E.trees t).golemExpectation p - E.golemExpectation p) ^ 2 := rfl

/-- Total leaf count across all trees in a categorical ensemble. -/
@[expose] def totalLeaves {D C : ℕ} (E : CategoricalTreeEnsemble D C) : ℕ :=
  ∑ t : Fin E.size, (E.trees t).numLeaves
lemma totalLeaves_def {D C : ℕ} (E : CategoricalTreeEnsemble D C) :
    E.totalLeaves = ∑ t : Fin E.size, (E.trees t).numLeaves := rfl

/-- Across-tree empirical variance of a categorical ensemble is nonnegative. -/
theorem acrossTreeVariance_nonneg {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    0 ≤ E.acrossTreeVariance p := by
  rw [E.acrossTreeVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Main Golem identity for categorical tree ensembles**: under independent categorical simplex
laws $p_1, \dots, p_D \in \Delta^{C-1}$, the expectation of `E.eval` equals
`E.golemExpectation p`. -/
theorem integral_eval_pi_eq_golemExpectation {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    ∫ x, E.eval x ∂(Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)) =
      E.golemExpectation p := by
  simp only [eval_def, golemExpectation_def, integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum Finset.univ fun t _ ↦ (E.trees t).integrable_eval _]
  exact Finset.sum_congr rfl fun t _ ↦ (E.trees t).integral_eval_pi_eq_golemExpectation p

/-- Finite simplex-sum Golem expectation formula for categorical tree ensembles over
$(\mathrm{Fin}\,C)^D$. -/
theorem sum_eval_mul_prod_weights_eq_golemExpectation {D C : ℕ}
    (E : CategoricalTreeEnsemble D C) (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    (∑ x : Fin D → Fin C, E.eval x * ∏ d : Fin D, ((p d).weights (x d) : ℝ)) =
      E.golemExpectation p := by
  simp only [eval_def, golemExpectation_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← (E.trees t).sum_eval_mul_prod_weights_eq_golemExpectation p, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma indicator_inter_const_mul {α : Type*} (s t : Set α) (a b : ℝ) (x : α) :
    s.indicator (fun _ ↦ a) x * t.indicator (fun _ ↦ b) x =
      (s ∩ t).indicator (fun _ ↦ a * b) x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t
  · simp [Set.indicator_of_mem, hs, ht]
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, ht]
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, ht]
  · simp [Set.indicator_of_notMem, hs, ht]

private lemma integral_mul_eval_eq_sum_inter {D C : ℕ} (T₁ T₂ : CategoricalTree D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    ∫ x, T₁.eval x * T₂.eval x
        ∂(Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)) =
      ∑ i₁ : Fin T₁.leaves.length, ∑ i₂ : Fin T₂.leaves.length,
        (T₁.leaves[i₁]).2 * (T₂.leaves[i₂]).2 * ∏ d : Fin D, ∑ c : Fin C,
          ((p d).weights c : ℝ) * (if c ∈ (T₁.leaves[i₁]).1.allowed d ∩
            (T₂.leaves[i₂]).1.allowed d then 1 else 0) := by
  have hprod : ∀ x : Fin D → Fin C, T₁.eval x * T₂.eval x =
      ∑ i₁ : Fin T₁.leaves.length, ∑ i₂ : Fin T₂.leaves.length,
        ((T₁.leaves[i₁]).1.inter (T₂.leaves[i₂]).1).toSet.indicator
          (fun _ ↦ (T₁.leaves[i₁]).2 * (T₂.leaves[i₂]).2) x := by
    intro x
    rw [T₁.eval_eq_sum_indicator, T₂.eval_eq_sum_indicator, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i₂ _ ↦ by
      rw [CategoricalBox.toSet_inter, indicator_inter_const_mul]
  simp_rw [hprod, MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  exact Finset.sum_congr rfl fun i₂ _ ↦ by
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
      CategoricalBox.measureReal_pi_categorical_eq_prod, mul_comm]; rfl

/-- Closed-form second moment for a categorical tree ensemble under independent simplex laws. -/
theorem integral_sq_eval_pi_eq_golemSecondMoment {D C : ℕ}
    (E : CategoricalTreeEnsemble D C) (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    ∫ x, (E.eval x) ^ 2
        ∂(Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)) =
      E.golemSecondMoment p := by
  have hsq : ∀ x : Fin D → Fin C, (E.eval x) ^ 2 = (E.size : ℝ)⁻¹ ^ 2 *
      ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size, (E.trees t₁).eval x * (E.trees t₂).eval x := by
    intro x; rw [E.eval_def, mul_pow, pow_two (∑ t, _), Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun t₁ _ ↦ Finset.mul_sum _ _ _)
  simp_rw [hsq, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  rw [golemSecondMoment_def]
  refine congrArg _ (Finset.sum_congr rfl fun t₁ _ ↦ ?_)
  exact Finset.sum_congr rfl fun t₂ _ ↦
    integral_mul_eval_eq_sum_inter (E.trees t₁) (E.trees t₂) p

/-- Closed-form variance for a categorical tree ensemble under independent simplex laws. -/
theorem variance_eval_pi_eq_golem {D C : ℕ} (E : CategoricalTreeEnsemble D C)
    (p : Fin D → StdSimplex ℝ≥0 (Fin C)) :
    Var[E.eval; Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)] =
      E.golemSecondMoment p - (E.golemExpectation p) ^ 2 := by
  have hmem : MemLp E.eval 2
      (Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)) :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (∑ y : Fin D → Fin C, |E.eval y|) (ae_of_all _ (fun x ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun y _ ↦ abs_nonneg (E.eval y)) (Finset.mem_univ x)))
  rw [variance_eq_sub hmem, E.integral_eval_pi_eq_golemExpectation p]
  change ∫ x, (E.eval x) ^ 2 ∂_ - (E.golemExpectation p) ^ 2 = _
  rw [E.integral_sq_eval_pi_eq_golemSecondMoment p]
end CategoricalTreeEnsemble

/-! ### Non-vacuity witnesses for categorical trees -/

private lemma simplex_three_total (a b c : ℝ≥0) (h : a + b + c = 1) :
    (Finsupp.equivFunOnFinite.symm ![a, b, c]).sum (fun _ x ↦ x) = 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- Non-degenerate 3-category simplex vector $(1/2, 1/4, 1/4) \in \Delta^2$. -/
noncomputable def witnessSimplexA : StdSimplex ℝ≥0 (Fin 3) :=
  ⟨Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 4, 1 / 4], fun _ ↦ bot_le,
    simplex_three_total _ _ _ (by norm_num)⟩

/-- Uniform 3-category simplex vector $(1/3, 1/3, 1/3) \in \Delta^2$. -/
noncomputable def witnessSimplexB : StdSimplex ℝ≥0 (Fin 3) :=
  ⟨Finsupp.equivFunOnFinite.symm ![1 / 3, 1 / 3, 1 / 3], fun _ ↦ bot_le,
    simplex_three_total _ _ _ (by norm_num)⟩

/-- Concrete 2-dimensional 3-category regression tree splitting on `{0}` and `{1, 2}`. -/
def witnessCategoricalTree : CategoricalTree 2 3 :=
  .node 0 ({0} : Finset (Fin 3)) (.leaf 2)
    (.node 1 ({1, 2} : Finset (Fin 3)) (.leaf 6) (.leaf 0))

/-- Exact closed-form evaluation of `witnessCategoricalTree` under independent simplex laws. -/
theorem witnessCategoricalTree_integral :
    ∫ x, witnessCategoricalTree.eval x ∂(Measure.pi fun d : Fin 2 ↦
        TauCeti.Probability.categoricalMeasure
          (if d = 0 then witnessSimplexA else witnessSimplexB)) = 3 := by
  rw [witnessCategoricalTree.integral_eval_pi_eq_golemExpectation,
    CategoricalTree.golemExpectation_eq_golemExpectationIn, witnessCategoricalTree]
  simp [Fin.prod_univ_two, Fin.sum_univ_three, witnessSimplexA, witnessSimplexB]
  norm_num
end Papers.arxiv_2103_03716
