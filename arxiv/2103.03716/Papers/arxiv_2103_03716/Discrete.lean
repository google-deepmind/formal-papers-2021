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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2103_03716.Defs
public import TauCeti.Probability.Distributions.DiscreteLaplace.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Discrete Input Domains for Golem (`arXiv:2103.03716v2`)

Formalizes Golem's analytical expectation, second-moment, and variance decompositions over discrete
($\mathbb{N}^D$ and $\mathbb{Z}^D$) input spaces from Supplementary Information Section S.1.B and
Table S1 (S7 Discrete Laplace) of Aldeghi et al. (`arXiv:2103.03716v2`), including both the
unfolded $\mathbb{Z}$-supported Discrete Laplace law (`TauCeti.Probability.discreteLaplaceMeasure`)
and its $\mathbb{N}$-conditioned/folded counterparts. All results hold under standard Lean axioms
inside `namespace Papers.arxiv_2103_03716`.
-/

public section

namespace Papers.arxiv_2103_03716

open MeasureTheory ProbabilityTheory Set Finset Function
open scoped ENNReal NNReal BigOperators

private lemma sum_getElem_eq_map_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (∑ i : Fin L.length, f L[i]) = (L.map f).sum := by
  rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

private lemma set_pi_update_inter_eq {D : ℕ} {α : Type*} (S : Fin D → Set α) (d : Fin D)
    (T : Set α) :
    Set.univ.pi (Function.update S d (S d ∩ T)) = Set.univ.pi S ∩ {x | x d ∈ T} := by
  ext x; simp only [Set.mem_univ_pi, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, (by simpa using h d : x d ∈ S d ∧ x d ∈ T).2⟩,
    fun ⟨hS, hx⟩ i ↦ by by_cases hi : i = d <;> simp [hi, hS, hx]⟩
  by_cases hi : i = d
  · subst hi; exact (by simpa using h i : x i ∈ S i ∧ x i ∈ T).1
  · simpa [hi] using h i

private lemma indicator_mul_indicator {α : Type*} (S₁ S₂ : Set α) (v₁ v₂ : ℝ) (x : α) :
    S₁.indicator (fun _ ↦ v₁) x * S₂.indicator (fun _ ↦ v₂) x =
      (S₁ ∩ S₂).indicator (fun _ ↦ v₁ * v₂) x := by
  by_cases h₁ : x ∈ S₁
  · by_cases h₂ : x ∈ S₂
    · simp [h₁, h₂]
    · simp [h₂]
  · simp [h₁]

/-! ### Discrete intervals $(l, u] \subseteq \mathbb{N}$ (SI Section S.1.B) -/

/-- Extended discrete interval $(l, u] \subseteq \mathbb{N}$ (`none` represents $\pm\infty$). -/
@[ext]
structure DiscreteInterval where
  /-- Strict lower bound $l \in \mathbb{N}$ (`none` for $-\infty$). -/
  lower : Option ℕ
  /-- Inclusive upper bound $u \in \mathbb{N}$ (`none` for $+\infty$). -/
  upper : Option ℕ
deriving DecidableEq

namespace DiscreteInterval

/-- All natural numbers $\mathbb{N}$. -/
@[expose] def univ : DiscreteInterval := ⟨none, none⟩
lemma univ_def : univ = ⟨none, none⟩ := rfl
@[simp] lemma univ_lower : univ.lower = none := rfl
@[simp] lemma univ_upper : univ.upper = none := rfl

/-- Left split at threshold $t \in \mathbb{N}$: intersecting with $\{n \mid n \le t\}$. -/
@[expose] def splitLeft (I : DiscreteInterval) (t : ℕ) : DiscreteInterval :=
  ⟨I.lower, match I.upper with | none => some t | some u => some (min u t)⟩
lemma splitLeft_def (I : DiscreteInterval) (t : ℕ) : I.splitLeft t =
    ⟨I.lower, match I.upper with | none => some t | some u => some (min u t)⟩ := rfl

/-- Right split at threshold $t \in \mathbb{N}$: intersecting with $\{n \mid t < n\}$. -/
@[expose] def splitRight (I : DiscreteInterval) (t : ℕ) : DiscreteInterval :=
  ⟨match I.lower with | none => some t | some l => some (max l t), I.upper⟩
lemma splitRight_def (I : DiscreteInterval) (t : ℕ) : I.splitRight t =
    ⟨match I.lower with | none => some t | some l => some (max l t), I.upper⟩ := rfl

/-- Intersection of two extended discrete intervals. -/
@[expose] def inter (I J : DiscreteInterval) : DiscreteInterval where
  lower := match I.lower, J.lower with
    | none, l₂ => l₂ | l₁, none => l₁ | some l₁, some l₂ => some (max l₁ l₂)
  upper := match I.upper, J.upper with
    | none, u₂ => u₂ | u₁, none => u₁ | some u₁, some u₂ => some (min u₁ u₂)
lemma inter_def (I J : DiscreteInterval) : I.inter J =
    ⟨match I.lower, J.lower with
      | none, l₂ => l₂ | l₁, none => l₁ | some l₁, some l₂ => some (max l₁ l₂),
     match I.upper, J.upper with
      | none, u₂ => u₂ | u₁, none => u₁ | some u₁, some u₂ => some (min u₁ u₂)⟩ := rfl

@[simp] lemma splitLeft_univ (t : ℕ) : univ.splitLeft t = mk none (some t) := rfl
@[simp] lemma splitRight_univ (t : ℕ) : univ.splitRight t = mk (some t) none := rfl
@[simp] lemma univ_inter (I : DiscreteInterval) : univ.inter I = I := by
  rcases I with ⟨l, u⟩; cases l <;> cases u <;> rfl
@[simp] lemma inter_univ (I : DiscreteInterval) : I.inter univ = I := by
  rcases I with ⟨l, u⟩; cases l <;> cases u <;> rfl

/-- Set realization of a discrete interval in $\mathbb{N}$. -/
@[expose] def toSet (I : DiscreteInterval) : Set ℕ :=
  {n : ℕ | (match I.lower with | none => True | some l => l < n) ∧
           (match I.upper with | none => True | some u => n ≤ u)}
lemma toSet_def (I : DiscreteInterval) : I.toSet =
    {n : ℕ | (match I.lower with | none => True | some l => l < n) ∧
             (match I.upper with | none => True | some u => n ≤ u)} := rfl
@[simp] lemma mem_toSet_iff (I : DiscreteInterval) (n : ℕ) : n ∈ I.toSet ↔
    (match I.lower with | none => True | some l => l < n) ∧
    (match I.upper with | none => True | some u => n ≤ u) := by
  rw [I.toSet_def]; exact Iff.rfl
@[simp] lemma toSet_none_none : (mk none none).toSet = Set.univ := by ext; simp
@[simp] lemma toSet_univ : univ.toSet = Set.univ := by ext; simp [univ_def]
@[simp] lemma toSet_none_some (u : ℕ) : (mk none (some u)).toSet = Set.Iic u := by ext; simp
@[simp] lemma toSet_some_none (l : ℕ) : (mk (some l) none).toSet = Set.Ioi l := by ext; simp
@[simp] lemma toSet_some_some (l u : ℕ) : (mk (some l) (some u)).toSet = Set.Ioc l u := by ext; simp

/-- Left discrete interval split intersects with $\{n \in \mathbb{N} \mid n \le t\}$. -/
theorem toSet_splitLeft (I : DiscreteInterval) (t : ℕ) :
    (I.splitLeft t).toSet = I.toSet ∩ Set.Iic t := by
  rcases I with ⟨l, u⟩; ext n; cases l <;> cases u <;> simp [splitLeft_def, le_min_iff]

/-- Right discrete interval split intersects with $\{n \in \mathbb{N} \mid t < n\}$. -/
theorem toSet_splitRight (I : DiscreteInterval) (t : ℕ) :
    (I.splitRight t).toSet = I.toSet ∩ Set.Ioi t := by
  rcases I with ⟨l, u⟩; ext n; cases l <;> cases u <;> simp [splitRight_def, max_lt_iff, and_comm]

/-- Intersection of discrete intervals corresponds to set intersection. -/
theorem toSet_inter (I J : DiscreteInterval) : (I.inter J).toSet = I.toSet ∩ J.toSet := by
  rcases I with ⟨l₁, u₁⟩; rcases J with ⟨l₂, u₂⟩
  ext n; cases l₁ <;> cases l₂ <;> cases u₁ <;> cases u₂ <;>
    simp [inter_def, max_lt_iff, le_min_iff, and_comm, and_left_comm, and_assoc]

/-- Clamped discrete CDF difference $F(u) - F(l)$ over $\mathbb{N}$. -/
@[expose] noncomputable def discreteCdfDiff (I : DiscreteInterval) (ν : Measure ℕ) : ℝ :=
  match I.lower, I.upper with
  | none, none => 1 | none, some u => ν.real (Set.Iic u)
  | some l, none => 1 - ν.real (Set.Iic l)
  | some l, some u => if l ≤ u then ν.real (Set.Iic u) - ν.real (Set.Iic l) else 0
lemma discreteCdfDiff_def (I : DiscreteInterval) (ν : Measure ℕ) : I.discreteCdfDiff ν =
    match I.lower, I.upper with
    | none, none => 1 | none, some u => ν.real (Set.Iic u)
    | some l, none => 1 - ν.real (Set.Iic l)
    | some l, some u => if l ≤ u then ν.real (Set.Iic u) - ν.real (Set.Iic l) else 0 := rfl
@[simp] lemma discreteCdfDiff_none_none (ν : Measure ℕ) :
    (mk none none).discreteCdfDiff ν = 1 := rfl
@[simp] lemma discreteCdfDiff_univ (ν : Measure ℕ) : univ.discreteCdfDiff ν = 1 := rfl
@[simp] lemma discreteCdfDiff_none_some (u : ℕ) (ν : Measure ℕ) :
    (mk none (some u)).discreteCdfDiff ν = ν.real (Set.Iic u) := rfl
@[simp] lemma discreteCdfDiff_some_none (l : ℕ) (ν : Measure ℕ) :
    (mk (some l) none).discreteCdfDiff ν = 1 - ν.real (Set.Iic l) := rfl
@[simp] lemma discreteCdfDiff_some_some (l u : ℕ) (ν : Measure ℕ) :
    (mk (some l) (some u)).discreteCdfDiff ν =
      if l ≤ u then ν.real (Set.Iic u) - ν.real (Set.Iic l) else 0 := rfl

/-- Exact discrete CDF-difference identity for intervals $(l, u] \subseteq \mathbb{N}$. -/
theorem measureReal_eq_discreteCdfDiff (I : DiscreteInterval) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : ν.real I.toSet = I.discreteCdfDiff ν := by
  rcases I with ⟨l, u⟩; cases l <;> cases u
  · rw [toSet_none_none, probReal_univ, discreteCdfDiff_none_none]
  · rw [toSet_none_some, discreteCdfDiff_none_some]
  · rw [toSet_some_none, discreteCdfDiff_some_none, ← compl_Iic,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  · rw [toSet_some_some, discreteCdfDiff_some_some]; split_ifs with hlu
    · rw [← Set.Iic_sdiff_Iic,
        measureReal_sdiff (Set.Iic_subset_Iic.2 hlu) MeasurableSet.of_discrete]
    · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hlu)), measureReal_empty]

end DiscreteInterval

/-! ### Discrete axis-aligned boxes in $\mathbb{N}^D$ -/

/-- A $D$-dimensional discrete rectangular tile $\prod_{d=1}^D I_d \subseteq \mathbb{N}^D$. -/
@[ext]
structure DiscreteBox (D : ℕ) where
  /-- Coordinate discrete intervals along each dimension $d \in \mathrm{Fin}\,D$. -/
  coord : Fin D → DiscreteInterval

namespace DiscreteBox

/-- Full discrete space $\mathbb{N}^D$. -/
@[expose] def univ (D : ℕ) : DiscreteBox D := ⟨fun _ ↦ DiscreteInterval.univ⟩
@[simp] lemma coord_univ {D : ℕ} (d : Fin D) : (univ D).coord d = DiscreteInterval.univ := rfl

/-- Set realization of a discrete box inside $\mathbb{N}^D$. -/
@[expose] def toSet {D : ℕ} (B : DiscreteBox D) : Set (Fin D → ℕ) :=
  Set.univ.pi fun d ↦ (B.coord d).toSet
lemma toSet_def {D : ℕ} (B : DiscreteBox D) :
    B.toSet = Set.univ.pi fun d ↦ (B.coord d).toSet := rfl
@[simp] lemma mem_toSet_iff {D : ℕ} (B : DiscreteBox D) (x : Fin D → ℕ) :
    x ∈ B.toSet ↔ ∀ d, x d ∈ (B.coord d).toSet := by simp [toSet_def]
@[simp] lemma toSet_univ (D : ℕ) : (univ D).toSet = Set.univ := by ext; simp

/-- Left split along coordinate $d$ at integer threshold $t$. -/
@[expose] def splitLeft {D : ℕ} (B : DiscreteBox D) (d : Fin D) (t : ℕ) : DiscreteBox D :=
  ⟨Function.update B.coord d ((B.coord d).splitLeft t)⟩

/-- Right split along coordinate $d$ at integer threshold $t$. -/
@[expose] def splitRight {D : ℕ} (B : DiscreteBox D) (d : Fin D) (t : ℕ) : DiscreteBox D :=
  ⟨Function.update B.coord d ((B.coord d).splitRight t)⟩

/-- Coordinatewise intersection of two $D$-dimensional discrete boxes. -/
@[expose] def inter {D : ℕ} (B₁ B₂ : DiscreteBox D) : DiscreteBox D :=
  ⟨fun d ↦ (B₁.coord d).inter (B₂.coord d)⟩

@[simp] lemma coord_splitLeft_self {D : ℕ} (B : DiscreteBox D) (d : Fin D) (t : ℕ) :
    (B.splitLeft d t).coord d = (B.coord d).splitLeft t := by simp [splitLeft]
@[simp] lemma coord_splitLeft_of_ne {D : ℕ} (B : DiscreteBox D) {d i : Fin D} (h : i ≠ d)
    (t : ℕ) : (B.splitLeft d t).coord i = B.coord i := by simp [splitLeft, h]
@[simp] lemma coord_splitRight_self {D : ℕ} (B : DiscreteBox D) (d : Fin D) (t : ℕ) :
    (B.splitRight d t).coord d = (B.coord d).splitRight t := by simp [splitRight]
@[simp] lemma coord_splitRight_of_ne {D : ℕ} (B : DiscreteBox D) {d i : Fin D} (h : i ≠ d)
    (t : ℕ) : (B.splitRight d t).coord i = B.coord i := by simp [splitRight, h]
@[simp] lemma coord_inter {D : ℕ} (B₁ B₂ : DiscreteBox D) (d : Fin D) :
    (B₁.inter B₂).coord d = (B₁.coord d).inter (B₂.coord d) := rfl
@[simp] lemma univ_inter {D : ℕ} (B : DiscreteBox D) : (univ D).inter B = B :=
  DiscreteBox.ext (funext fun d ↦ by simp [univ])
@[simp] lemma inter_univ {D : ℕ} (B : DiscreteBox D) : B.inter (univ D) = B :=
  DiscreteBox.ext (funext fun d ↦ by simp [univ])

/-- Splitting a discrete box left along coordinate `d` intersects with $\{x \mid x_d \le t\}$. -/
theorem toSet_splitLeft {D : ℕ} (B : DiscreteBox D) (d : Fin D) (t : ℕ) :
    (B.splitLeft d t).toSet = B.toSet ∩ {x : Fin D → ℕ | x d ≤ t} := by
  rw [toSet_def, show (fun i ↦ ((B.splitLeft d t).coord i).toSet) =
    Function.update (fun i ↦ (B.coord i).toSet) d ((B.coord d).toSet ∩ Set.Iic t) from
    funext fun i ↦ by by_cases hi : i = d <;> simp [hi, DiscreteInterval.toSet_splitLeft],
    set_pi_update_inter_eq]; rfl

/-- Splitting a discrete box right along coordinate `d` intersects with $\{x \mid t < x_d\}$. -/
theorem toSet_splitRight {D : ℕ} (B : DiscreteBox D) (d : Fin D) (t : ℕ) :
    (B.splitRight d t).toSet = B.toSet ∩ {x : Fin D → ℕ | t < x d} := by
  rw [toSet_def, show (fun i ↦ ((B.splitRight d t).coord i).toSet) =
    Function.update (fun i ↦ (B.coord i).toSet) d ((B.coord d).toSet ∩ Set.Ioi t) from
    funext fun i ↦ by by_cases hi : i = d <;> simp [hi, DiscreteInterval.toSet_splitRight],
    set_pi_update_inter_eq]; rfl

/-- Intersection of discrete boxes corresponds to set intersection. -/
theorem toSet_inter {D : ℕ} (B₁ B₂ : DiscreteBox D) :
    (B₁.inter B₂).toSet = B₁.toSet ∩ B₂.toSet := by
  ext x; simp only [mem_toSet_iff, coord_inter, DiscreteInterval.toSet_inter, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun d ↦ (h d).1, fun d ↦ (h d).2⟩, fun ⟨h₁, h₂⟩ d ↦ ⟨h₁ d, h₂ d⟩⟩

/-- Factorized probability of a discrete box under independent discrete coordinate laws. -/
theorem measureReal_pi_eq_prod {D : ℕ} (B : DiscreteBox D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    (Measure.pi ν).real B.toSet = ∏ d : Fin D, (B.coord d).discreteCdfDiff (ν d) := by
  rw [measureReal_def, toSet_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, DiscreteInterval.measureReal_eq_discreteCdfDiff]

end DiscreteBox

/-! ### Discrete regression trees over $\mathbb{N}^D$ -/

/-- Axis-aligned binary regression tree over the discrete input domain $\mathbb{N}^D$. -/
inductive DiscreteRegressionTree (D : ℕ) where
  /-- Leaf predicting constant value $v \in \mathbb{R}$. -/
  | leaf (val : ℝ) : DiscreteRegressionTree D
  /-- Internal split node along coordinate `dim` at integer threshold `thresh`. -/
  | node (dim : Fin D) (thresh : ℕ) (left right : DiscreteRegressionTree D) :
      DiscreteRegressionTree D

namespace DiscreteRegressionTree

/-- Pointwise evaluation of a discrete regression tree on $\bm{x} \in \mathbb{N}^D$. -/
@[expose] def eval {D : ℕ} : DiscreteRegressionTree D → (Fin D → ℕ) → ℝ
  | leaf v, _ => v
  | node d t l r, x => if x d ≤ t then l.eval x else r.eval x
@[simp] lemma eval_leaf {D : ℕ} (v : ℝ) (x : Fin D → ℕ) :
    (leaf v : DiscreteRegressionTree D).eval x = v := rfl
@[simp] lemma eval_node {D : ℕ} (d : Fin D) (t : ℕ) (l r : DiscreteRegressionTree D)
    (x : Fin D → ℕ) : (node d t l r).eval x = if x d ≤ t then l.eval x else r.eval x := rfl

/-- Number of leaves $M \in \mathbb{N}^*$ of a discrete regression tree. -/
@[expose] def numLeaves {D : ℕ} : DiscreteRegressionTree D → ℕ
  | leaf _ => 1
  | node _ _ l r => l.numLeaves + r.numLeaves
@[simp] lemma numLeaves_leaf {D : ℕ} (v : ℝ) : (leaf v : DiscreteRegressionTree D).numLeaves = 1 :=
  rfl
@[simp] lemma numLeaves_node {D : ℕ} (d : Fin D) (t : ℕ) (l r : DiscreteRegressionTree D) :
    (node d t l r).numLeaves = l.numLeaves + r.numLeaves := rfl

/-- Maximum root-to-leaf depth of a discrete regression tree. -/
@[expose] def depth {D : ℕ} : DiscreteRegressionTree D → ℕ
  | leaf _ => 0
  | node _ _ l r => 1 + max l.depth r.depth
@[simp] lemma depth_leaf {D : ℕ} (v : ℝ) : (leaf v : DiscreteRegressionTree D).depth = 0 := rfl
@[simp] lemma depth_node {D : ℕ} (d : Fin D) (t : ℕ) (l r : DiscreteRegressionTree D) :
    (node d t l r).depth = 1 + max l.depth r.depth := rfl

/-- Extract the finite list of leaf boxes inside a bounding discrete box `B`. -/
@[expose] def leavesIn {D : ℕ} : DiscreteRegressionTree D → DiscreteBox D → List (DiscreteBox D × ℝ)
  | leaf v, B => [(B, v)]
  | node d t l r, B => l.leavesIn (B.splitLeft d t) ++ r.leavesIn (B.splitRight d t)
@[simp] lemma leavesIn_leaf {D : ℕ} (v : ℝ) (B : DiscreteBox D) :
    (leaf v : DiscreteRegressionTree D).leavesIn B = [(B, v)] := rfl
@[simp] lemma leavesIn_node {D : ℕ} (d : Fin D) (t : ℕ) (l r : DiscreteRegressionTree D)
    (B : DiscreteBox D) : (node d t l r).leavesIn B =
      l.leavesIn (B.splitLeft d t) ++ r.leavesIn (B.splitRight d t) := rfl

/-- The finite tessellation $\{\mathcal{T}_m^D, f_m\}_{m=1}^M$ of $\mathbb{N}^D$. -/
@[expose] def leaves {D : ℕ} (T : DiscreteRegressionTree D) : List (DiscreteBox D × ℝ) :=
  T.leavesIn (DiscreteBox.univ D)
lemma leaves_def {D : ℕ} (T : DiscreteRegressionTree D) :
    T.leaves = T.leavesIn (DiscreteBox.univ D) := rfl

private lemma length_leavesIn {D : ℕ} (T : DiscreteRegressionTree D) (B : DiscreteBox D) :
    (T.leavesIn B).length = T.numLeaves := by
  induction T generalizing B with | leaf _ => rfl | node _ _ _ _ ihl ihr => simp [ihl, ihr]

@[simp] lemma length_leaves {D : ℕ} (T : DiscreteRegressionTree D) :
    T.leaves.length = T.numLeaves := by rw [leaves_def]; exact T.length_leavesIn _

/-- Closed-form Golem expectation over $\mathbb{N}^D$ for independent discrete coordinate laws. -/
@[expose] noncomputable def golemExpectation {D : ℕ} (T : DiscreteRegressionTree D)
    (ν : Fin D → Measure ℕ) : ℝ :=
  ∑ i : Fin T.leaves.length,
    (T.leaves[i]).2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).discreteCdfDiff (ν d)
lemma golemExpectation_def {D : ℕ} (T : DiscreteRegressionTree D) (ν : Fin D → Measure ℕ) :
    T.golemExpectation ν = ∑ i : Fin T.leaves.length,
      (T.leaves[i]).2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).discreteCdfDiff (ν d) := rfl

/-- Recursive Golem expectation of a discrete subtree restricted to discrete box `B`. -/
@[expose] noncomputable def golemExpectationIn {D : ℕ} :
    DiscreteRegressionTree D → DiscreteBox D → (Fin D → Measure ℕ) → ℝ
  | leaf v, B, ν => v * ∏ d : Fin D, (B.coord d).discreteCdfDiff (ν d)
  | node d t l r, B, ν =>
      l.golemExpectationIn (B.splitLeft d t) ν + r.golemExpectationIn (B.splitRight d t) ν
@[simp] lemma golemExpectationIn_leaf {D : ℕ} (v : ℝ) (B : DiscreteBox D)
    (ν : Fin D → Measure ℕ) : (leaf v : DiscreteRegressionTree D).golemExpectationIn B ν =
      v * ∏ d : Fin D, (B.coord d).discreteCdfDiff (ν d) := rfl
@[simp] lemma golemExpectationIn_node {D : ℕ} (d : Fin D) (t : ℕ)
    (l r : DiscreteRegressionTree D) (B : DiscreteBox D) (ν : Fin D → Measure ℕ) :
    (node d t l r).golemExpectationIn B ν =
      l.golemExpectationIn (B.splitLeft d t) ν + r.golemExpectationIn (B.splitRight d t) ν := rfl

/-- Closed-form Golem second moment over $\mathbb{N}^D$ for independent discrete coordinate laws. -/
@[expose] noncomputable def golemSecondMoment {D : ℕ} (T : DiscreteRegressionTree D)
    (ν : Fin D → Measure ℕ) : ℝ :=
  ∑ i : Fin T.leaves.length,
    (T.leaves[i]).2 ^ 2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).discreteCdfDiff (ν d)
lemma golemSecondMoment_def {D : ℕ} (T : DiscreteRegressionTree D) (ν : Fin D → Measure ℕ) :
    T.golemSecondMoment ν = ∑ i : Fin T.leaves.length,
      (T.leaves[i]).2 ^ 2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).discreteCdfDiff (ν d) := rfl

private lemma leaf_subset_of_mem_leavesIn {D : ℕ} (T : DiscreteRegressionTree D)
    {B : DiscreteBox D} {tile : DiscreteBox D × ℝ} (ht : tile ∈ T.leavesIn B) :
    tile.1.toSet ⊆ B.toSet := by
  induction T generalizing B with
  | leaf _ => simp only [leavesIn_leaf, List.mem_singleton] at ht; subst ht; exact Subset.rfl
  | node _ _ _ _ ihl ihr =>
    rcases List.mem_append.mp (leavesIn_node .. ▸ ht) with hl | hr
    · exact (ihl hl).trans (DiscreteBox.toSet_splitLeft .. ▸ inter_subset_left)
    · exact (ihr hr).trans (DiscreteBox.toSet_splitRight .. ▸ inter_subset_left)

/-- The discrete tree takes the constant leaf value $f_m$ throughout tile $\mathcal{T}_m^D$. -/
theorem eval_eq_of_mem_leavesIn {D : ℕ} (T : DiscreteRegressionTree D) {B : DiscreteBox D}
    {tile : DiscreteBox D × ℝ} (ht : tile ∈ T.leavesIn B) {x : Fin D → ℕ}
    (hx : x ∈ tile.1.toSet) : T.eval x = tile.2 := by
  induction T generalizing B with
  | leaf _ => simp only [leavesIn_leaf, List.mem_singleton] at ht; subst ht; rfl
  | node d t l r ihl ihr =>
    rcases List.mem_append.mp (leavesIn_node .. ▸ ht) with hl | hr
    · have hle : x d ≤ t :=
        (DiscreteBox.toSet_splitLeft .. ▸ l.leaf_subset_of_mem_leavesIn hl hx).2
      rw [eval_node, ite_eq_left_iff.mpr fun h ↦ absurd hle h]; exact ihl hl
    · have hgt : t < x d :=
        (DiscreteBox.toSet_splitRight .. ▸ r.leaf_subset_of_mem_leavesIn hr hx).2
      rw [eval_node, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]; exact ihr hr

/-- On every leaf tile $(\mathcal{T}_m^D, f_m)$ of `T.leaves`, the discrete tree takes $f_m$. -/
theorem eval_eq_of_mem_leaves {D : ℕ} (T : DiscreteRegressionTree D) {tile : DiscreteBox D × ℝ}
    (ht : tile ∈ T.leaves) {x : Fin D → ℕ} (hx : x ∈ tile.1.toSet) : T.eval x = tile.2 :=
  T.eval_eq_of_mem_leavesIn (leaves_def T ▸ ht) hx

private lemma pairwise_disjoint_leavesIn {D : ℕ} (T : DiscreteRegressionTree D)
    (B : DiscreteBox D) : (T.leavesIn B).Pairwise (fun a b ↦ Disjoint a.1.toSet b.1.toSet) := by
  induction T generalizing B with
  | leaf _ => simp
  | node d t l r ihl ihr =>
    rw [leavesIn_node, List.pairwise_append]
    refine ⟨ihl _, ihr _, fun a ha b hb ↦ Disjoint.mono
      (DiscreteBox.toSet_splitLeft B d t ▸ l.leaf_subset_of_mem_leavesIn ha)
      (DiscreteBox.toSet_splitRight B d t ▸ r.leaf_subset_of_mem_leavesIn hb)
      (Set.disjoint_left.2 fun x hxL hxR ↦ by
        have h1 : x d ≤ t := hxL.2; have h2 : t < x d := hxR.2; exact not_lt_of_ge h1 h2)⟩

private lemma biUnion_leavesIn_eq {D : ℕ} (T : DiscreteRegressionTree D) (B : DiscreteBox D) :
    (⋃ i : Fin (T.leavesIn B).length, ((T.leavesIn B)[i]).1.toSet) = B.toSet := by
  induction T generalizing B with
  | leaf _ => ext; simp
  | node d t l r ihl ihr =>
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ ↦ (node d t l r).leaf_subset_of_mem_leavesIn (List.getElem_mem ..) hi,
      fun hxB ↦ ?_⟩
    by_cases hxd : x d ≤ t
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (by rw [ihl, DiscreteBox.toSet_splitLeft]; exact ⟨hxB, hxd⟩)
      exact ⟨⟨j.val, by simp; omega⟩, by simpa [List.getElem_append_left j.isLt] using hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp
        (by rw [ihr, DiscreteBox.toSet_splitRight]; exact ⟨hxB, lt_of_not_ge hxd⟩)
      exact ⟨⟨(l.leavesIn (B.splitLeft d t)).length + j.val, by simp⟩,
        by simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hj⟩

/-- The indexed leaf tiles of a discrete regression tree are pairwise disjoint. -/
theorem pairwiseDisjoint_leaves {D : ℕ} (T : DiscreteRegressionTree D) :
    Pairwise (Disjoint on fun i : Fin T.leaves.length ↦ (T.leaves[i]).1.toSet) := by
  have hp := List.pairwise_iff_getElem.mp (T.pairwise_disjoint_leavesIn (DiscreteBox.univ D))
  intro i j hij; rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact hp _ _ i.isLt j.isLt h
  · exact absurd (Fin.ext h) hij
  · exact (hp _ _ j.isLt i.isLt h).symm

/-- The leaf tiles of a discrete regression tree partition all of $\mathbb{N}^D$. -/
theorem iUnion_leaves_eq_univ {D : ℕ} (T : DiscreteRegressionTree D) :
    (⋃ i : Fin T.leaves.length, (T.leaves[i]).1.toSet) = Set.univ :=
  (T.biUnion_leavesIn_eq (DiscreteBox.univ D)).trans (DiscreteBox.toSet_univ D)

/-- Convert a discrete regression tree to its canonical `FiniteTessellation (Fin D → ℕ)`. -/
@[expose] def toTessellation {D : ℕ} (T : DiscreteRegressionTree D) :
    FiniteTessellation (Fin D → ℕ) where
  numTiles := T.leaves.length; tile i := (T.leaves[i]).1.toSet; val i := (T.leaves[i]).2
  measurableSet_tile _ := MeasurableSet.of_discrete
  pairwiseDisjoint := T.pairwiseDisjoint_leaves; iUnion_eq_univ := T.iUnion_leaves_eq_univ

/-- Evaluating the tessellation induced by `T` agrees pointwise with `T.eval`. -/
theorem toTessellation_eval_eq {D : ℕ} (T : DiscreteRegressionTree D) (x : Fin D → ℕ) :
    T.toTessellation.eval x = T.eval x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (T.toTessellation.iUnion_eq_univ ▸ Set.mem_univ x)
  exact T.toTessellation.eval_eq_of_mem hi ▸
    (T.eval_eq_of_mem_leaves (List.getElem_mem ..) hi).symm

/-- Every discrete regression tree belongs to $L^p(\mu)$ for any finite measure $\mu$. -/
theorem memLp_eval {D : ℕ} (T : DiscreteRegressionTree D) (μ : Measure (Fin D → ℕ))
    [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp T.eval p μ :=
  (funext fun x ↦ (T.toTessellation_eval_eq x).symm) ▸ T.toTessellation.memLp_eval μ p

/-- Every discrete regression tree is integrable with respect to any finite measure. -/
theorem integrable_eval {D : ℕ} (T : DiscreteRegressionTree D) (μ : Measure (Fin D → ℕ))
    [IsFiniteMeasure μ] : Integrable T.eval μ :=
  memLp_one_iff_integrable.mp (T.memLp_eval μ 1)

private lemma list_map_sum_leavesIn_eq_golemExpectationIn {D : ℕ} (T : DiscreteRegressionTree D)
    (B : DiscreteBox D) (ν : Fin D → Measure ℕ) : ((T.leavesIn B).map fun t ↦
      t.2 * ∏ d : Fin D, (t.1.coord d).discreteCdfDiff (ν d)).sum = T.golemExpectationIn B ν := by
  induction T generalizing B with | leaf _ => simp | node _ _ _ _ ihl ihr => simp [ihl, ihr]

/-- Recursive evaluation identity on $\mathbb{N}^D$: `T.golemExpectation ν` equals
`T.golemExpectationIn (DiscreteBox.univ D) ν`. -/
theorem golemExpectation_eq_golemExpectationIn {D : ℕ} (T : DiscreteRegressionTree D)
    (ν : Fin D → Measure ℕ) :
    T.golemExpectation ν = T.golemExpectationIn (DiscreteBox.univ D) ν := by
  rw [golemExpectation_def, sum_getElem_eq_map_sum T.leaves
    (fun tile ↦ tile.2 * ∏ d : Fin D, (tile.1.coord d).discreteCdfDiff (ν d)),
    leaves_def, list_map_sum_leavesIn_eq_golemExpectationIn]

/-- General tile-expectation identity for $\varphi \circ T$ on $\mathbb{N}^D$. -/
theorem integral_comp_eval_eq_sum_tiles {D : ℕ} (T : DiscreteRegressionTree D) (φ : ℝ → ℝ)
    (μ : Measure (Fin D → ℕ)) [IsFiniteMeasure μ] : ∫ x, φ (T.eval x) ∂μ =
      ∑ i : Fin T.leaves.length, φ (T.leaves[i]).2 * μ.real (T.leaves[i]).1.toSet := by
  simp_rw [← T.toTessellation_eval_eq]; exact T.toTessellation.integral_comp_eval_eq_sum φ μ

/-- Tile-weighted expectation formula on $\mathbb{N}^D$. -/
theorem integral_eval_eq_sum_tiles {D : ℕ} (T : DiscreteRegressionTree D)
    (μ : Measure (Fin D → ℕ)) [IsFiniteMeasure μ] : ∫ x, T.eval x ∂μ =
      ∑ i : Fin T.leaves.length, (T.leaves[i]).2 * μ.real (T.leaves[i]).1.toSet :=
  T.integral_comp_eval_eq_sum_tiles id μ

/-- Factorized Golem expectation formula on $\mathbb{N}^D$ under product measure. -/
theorem integral_eval_pi_eq_golemExpectation {D : ℕ} (T : DiscreteRegressionTree D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, T.eval x ∂(Measure.pi ν) = T.golemExpectation ν := by
  rw [T.integral_eval_eq_sum_tiles (Measure.pi ν), golemExpectation_def]
  simp_rw [DiscreteBox.measureReal_pi_eq_prod]

/-- Countable-series Golem expectation formula on $\mathbb{N}^D$. -/
theorem hasSum_eval_pi_golemExpectation {D : ℕ} (T : DiscreteRegressionTree D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    HasSum (fun x : Fin D → ℕ ↦ T.eval x * (Measure.pi ν).real {x}) (T.golemExpectation ν) := by
  have hf' : Integrable T.eval
      (Measure.sum fun a : Fin D → ℕ ↦ (Measure.pi ν) {a} • Measure.dirac a) := by
    rw [Measure.sum_smul_dirac]; exact T.integrable_eval (Measure.pi ν)
  have hsum := hasSum_integral_measure hf'
  rw [Measure.sum_smul_dirac, T.integral_eval_pi_eq_golemExpectation ν] at hsum
  exact hsum.congr_fun fun a ↦ by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def, mul_comm]

/-- Closed-form second moment on $\mathbb{N}^D$ under independent discrete coordinate laws. -/
theorem integral_sq_eval_pi_eq_golemSecondMoment {D : ℕ} (T : DiscreteRegressionTree D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, (T.eval x) ^ 2 ∂(Measure.pi ν) = T.golemSecondMoment ν := by
  rw [T.integral_comp_eval_eq_sum_tiles (fun v ↦ v ^ 2) (Measure.pi ν), golemSecondMoment_def]
  simp_rw [DiscreteBox.measureReal_pi_eq_prod]

/-- Closed-form variance on $\mathbb{N}^D$ under independent discrete coordinate laws. -/
theorem variance_eval_pi_eq_golem {D : ℕ} (T : DiscreteRegressionTree D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    Var[T.eval; Measure.pi ν] = T.golemSecondMoment ν - (T.golemExpectation ν) ^ 2 := by
  rw [variance_eq_sub (T.memLp_eval (Measure.pi ν) 2), T.integral_eval_pi_eq_golemExpectation ν,
    ← T.integral_sq_eval_pi_eq_golemSecondMoment ν]; rfl

end DiscreteRegressionTree

/-! ### Discrete tree ensembles over $\mathbb{N}^D$ -/

/-- Finite ensemble of $T$ discrete regression trees over $\mathbb{N}^D$. -/
@[ext]
structure DiscreteTreeEnsemble (D : ℕ) where
  /-- Number of trees $T$. -/
  size : ℕ
  /-- Indexed family of discrete regression trees $f_1, \dots, f_T$. -/
  trees : Fin size → DiscreteRegressionTree D

namespace DiscreteTreeEnsemble

/-- Ensemble prediction $\bar{f}(\bm{x}) = \frac{1}{T} \sum_{t=1}^T f_t(\bm{x})$. -/
@[expose] noncomputable def eval {D : ℕ} (E : DiscreteTreeEnsemble D) (x : Fin D → ℕ) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x
lemma eval_def {D : ℕ} (E : DiscreteTreeEnsemble D) (x : Fin D → ℕ) :
    E.eval x = (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x := rfl

/-- Closed-form Golem expectation for a discrete tree ensemble. -/
@[expose] noncomputable def golemExpectation {D : ℕ} (E : DiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℕ) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).golemExpectation ν
lemma golemExpectation_def {D : ℕ} (E : DiscreteTreeEnsemble D) (ν : Fin D → Measure ℕ) :
    E.golemExpectation ν = (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).golemExpectation ν := rfl

/-- Closed-form Golem second moment for a discrete tree ensemble via pairwise leaf
intersections. -/
@[expose] noncomputable def golemSecondMoment {D : ℕ} (E : DiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℕ) : ℝ :=
  (E.size : ℝ)⁻¹ ^ 2 * ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size,
    ∑ i₁ : Fin (E.trees t₁).leaves.length, ∑ i₂ : Fin (E.trees t₂).leaves.length,
      ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2 * ∏ d : Fin D,
        DiscreteInterval.discreteCdfDiff ((((E.trees t₁).leaves[i₁]).1.coord d).inter
          (((E.trees t₂).leaves[i₂]).1.coord d)) (ν d)
lemma golemSecondMoment_def {D : ℕ} (E : DiscreteTreeEnsemble D) (ν : Fin D → Measure ℕ) :
    E.golemSecondMoment ν = (E.size : ℝ)⁻¹ ^ 2 * ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size,
      ∑ i₁ : Fin (E.trees t₁).leaves.length, ∑ i₂ : Fin (E.trees t₂).leaves.length,
        ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2 * ∏ d : Fin D,
          DiscreteInterval.discreteCdfDiff ((((E.trees t₁).leaves[i₁]).1.coord d).inter
            (((E.trees t₂).leaves[i₂]).1.coord d)) (ν d) := rfl

/-- Across-tree empirical variance $\frac{1}{T}\sum_{t=1}^T (g_t(\nu) - \bar{g}(\nu))^2$. -/
@[expose] noncomputable def acrossTreeVariance {D : ℕ} (E : DiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℕ) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, ((E.trees t).golemExpectation ν - E.golemExpectation ν) ^ 2
lemma acrossTreeVariance_def {D : ℕ} (E : DiscreteTreeEnsemble D) (ν : Fin D → Measure ℕ) :
    E.acrossTreeVariance ν = (E.size : ℝ)⁻¹ *
      ∑ t : Fin E.size, ((E.trees t).golemExpectation ν - E.golemExpectation ν) ^ 2 := rfl

/-- Total leaf count across all trees in the ensemble. -/
@[expose] def totalLeaves {D : ℕ} (E : DiscreteTreeEnsemble D) : ℕ :=
  ∑ t : Fin E.size, (E.trees t).numLeaves
lemma totalLeaves_def {D : ℕ} (E : DiscreteTreeEnsemble D) :
    E.totalLeaves = ∑ t : Fin E.size, (E.trees t).numLeaves := rfl

/-- Across-tree empirical variance of a discrete tree ensemble is nonnegative. -/
theorem acrossTreeVariance_nonneg {D : ℕ} (E : DiscreteTreeEnsemble D) (ν : Fin D → Measure ℕ) :
    0 ≤ E.acrossTreeVariance ν := by
  rw [E.acrossTreeVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every discrete tree ensemble prediction is measurable on $\mathbb{N}^D$. -/
theorem measurable_eval {D : ℕ} (E : DiscreteTreeEnsemble D) : Measurable E.eval :=
  Measurable.of_discrete (f := E.eval)

private lemma exists_bound_abs_eval {D : ℕ} (E : DiscreteTreeEnsemble D) :
    ∃ C : ℝ, ∀ x : Fin D → ℕ, |E.eval x| ≤ C := by
  choose B hB using fun t : Fin E.size ↦ (E.trees t).toTessellation.exists_bound_abs_eval
  refine ⟨(E.size : ℝ)⁻¹ * ∑ t : Fin E.size, B t, fun x ↦ ?_⟩
  rw [eval_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t _ ↦ (E.trees t).toTessellation_eval_eq x ▸ hB t x)

/-- Every discrete tree ensemble belongs to $L^p(\mu)$ for any finite measure $\mu$. -/
theorem memLp_eval {D : ℕ} (E : DiscreteTreeEnsemble D) (μ : Measure (Fin D → ℕ))
    [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp E.eval p μ := by
  obtain ⟨C, hC⟩ := E.exists_bound_abs_eval
  exact MemLp.of_bound E.measurable_eval.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Closed-form Golem expectation for a discrete tree ensemble under product measure. -/
theorem integral_eval_pi_eq_golemExpectation {D : ℕ} (E : DiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, E.eval x ∂(Measure.pi ν) = E.golemExpectation ν := by
  simp only [eval_def, golemExpectation_def, integral_const_mul]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    fun t _ ↦ (E.trees t).integrable_eval (Measure.pi ν)]
  simp_rw [(E.trees _).integral_eval_pi_eq_golemExpectation ν]

private lemma integral_sum2 {X α : Type*} [MeasurableSpace X] [Fintype α] {γ : α → Type*}
    [∀ a, Fintype (γ a)] {μ : Measure X} (f : (a : α) → γ a → X → ℝ)
    (hf : ∀ a c, Integrable (f a c) μ) :
    ∫ x, (∑ a, ∑ c, f a c x) ∂μ = ∑ a, ∑ c, ∫ x, f a c x ∂μ := by
  rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦ hf _ _]
  simp_rw [integral_finsetSum Finset.univ fun _ _ ↦ hf _ _]

/-- Closed-form Golem second moment for a discrete tree ensemble via pairwise leaf
intersections. -/
theorem integral_sq_eval_pi_eq_golemSecondMoment {D : ℕ} (E : DiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, (E.eval x) ^ 2 ∂(Measure.pi ν) = E.golemSecondMoment ν := by
  let term : (t₁ t₂ : Fin E.size) → Fin (E.trees t₁).leaves.length →
      Fin (E.trees t₂).leaves.length → (Fin D → ℕ) → ℝ := fun t₁ t₂ i₁ i₂ x ↦
    ((((E.trees t₁).leaves[i₁]).1.inter ((E.trees t₂).leaves[i₂]).1).toSet).indicator
      (fun _ ↦ ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2) x
  have hint : ∀ t₁ t₂ i₁ i₂, Integrable (term t₁ t₂ i₁ i₂) (Measure.pi ν) := fun _ _ _ _ ↦
    (integrable_const _).indicator MeasurableSet.of_discrete
  have htree : ∀ (T : DiscreteRegressionTree D) x, T.eval x = ∑ i : Fin T.leaves.length,
      ((T.leaves[i]).1.toSet).indicator (fun _ ↦ (T.leaves[i]).2) x :=
    fun T x ↦ T.toTessellation_eval_eq x ▸ rfl
  have hsq : (fun x ↦ (E.eval x) ^ 2) = fun x ↦ (E.size : ℝ)⁻¹ ^ 2 *
      ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size, ∑ i₁ : Fin (E.trees t₁).leaves.length,
        ∑ i₂ : Fin (E.trees t₂).leaves.length, term t₁ t₂ i₁ i₂ x := by
    funext x; rw [eval_def, mul_pow]; congr 1
    simp_rw [htree, sq, Finset.sum_mul_sum, indicator_mul_indicator, ← DiscreteBox.toSet_inter]
    rfl
  rw [hsq, integral_const_mul, golemSecondMoment_def,
    integral_sum2 _ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
      integrable_finsetSum Finset.univ fun _ _ ↦ hint ..]
  congr 1; refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [integral_sum2 _ fun _ _ ↦ hint ..]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [MeasureTheory.integral_indicator MeasurableSet.of_discrete, setIntegral_const,
    smul_eq_mul, mul_comm, DiscreteBox.measureReal_pi_eq_prod]; rfl

/-- Closed-form variance for a discrete tree ensemble under independent discrete coordinate laws. -/
theorem variance_eval_pi_eq_golem {D : ℕ} (E : DiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    Var[E.eval; Measure.pi ν] = E.golemSecondMoment ν - (E.golemExpectation ν) ^ 2 := by
  rw [variance_eq_sub (E.memLp_eval (Measure.pi ν) 2), E.integral_eval_pi_eq_golemExpectation ν,
    ← E.integral_sq_eval_pi_eq_golemSecondMoment ν]; rfl

end DiscreteTreeEnsemble

/-! ### Integer discrete intervals $(l, u] \subseteq \mathbb{Z}$ (SI Section S.1.B) -/

/-- Extended discrete interval $(l, u] \subseteq \mathbb{Z}$ (`none` represents $\pm\infty$). -/
@[ext]
structure IntDiscreteInterval where
  /-- Strict lower bound $l \in \mathbb{Z}$ (`none` for $-\infty$). -/
  lower : Option ℤ
  /-- Inclusive upper bound $u \in \mathbb{Z}$ (`none` for $+\infty$). -/
  upper : Option ℤ
deriving DecidableEq

namespace IntDiscreteInterval

/-- All integers $\mathbb{Z}$. -/
@[expose] def univ : IntDiscreteInterval := ⟨none, none⟩
lemma univ_def : univ = ⟨none, none⟩ := rfl
@[simp] lemma univ_lower : univ.lower = none := rfl
@[simp] lemma univ_upper : univ.upper = none := rfl

/-- Left split at threshold $t \in \mathbb{Z}$: intersecting with $\{k \mid k \le t\}$. -/
@[expose] def splitLeft (I : IntDiscreteInterval) (t : ℤ) : IntDiscreteInterval :=
  ⟨I.lower, match I.upper with | none => some t | some u => some (min u t)⟩
lemma splitLeft_def (I : IntDiscreteInterval) (t : ℤ) : I.splitLeft t =
    ⟨I.lower, match I.upper with | none => some t | some u => some (min u t)⟩ := rfl

/-- Right split at threshold $t \in \mathbb{Z}$: intersecting with $\{k \mid t < k\}$. -/
@[expose] def splitRight (I : IntDiscreteInterval) (t : ℤ) : IntDiscreteInterval :=
  ⟨match I.lower with | none => some t | some l => some (max l t), I.upper⟩
lemma splitRight_def (I : IntDiscreteInterval) (t : ℤ) : I.splitRight t =
    ⟨match I.lower with | none => some t | some l => some (max l t), I.upper⟩ := rfl

/-- Intersection of two extended integer intervals. -/
@[expose] def inter (I J : IntDiscreteInterval) : IntDiscreteInterval where
  lower := match I.lower, J.lower with
    | none, l₂ => l₂ | l₁, none => l₁ | some l₁, some l₂ => some (max l₁ l₂)
  upper := match I.upper, J.upper with
    | none, u₂ => u₂ | u₁, none => u₁ | some u₁, some u₂ => some (min u₁ u₂)
lemma inter_def (I J : IntDiscreteInterval) : I.inter J =
    ⟨match I.lower, J.lower with
      | none, l₂ => l₂ | l₁, none => l₁ | some l₁, some l₂ => some (max l₁ l₂),
     match I.upper, J.upper with
      | none, u₂ => u₂ | u₁, none => u₁ | some u₁, some u₂ => some (min u₁ u₂)⟩ := rfl

@[simp] lemma splitLeft_univ (t : ℤ) : univ.splitLeft t = mk none (some t) := rfl
@[simp] lemma splitRight_univ (t : ℤ) : univ.splitRight t = mk (some t) none := rfl
@[simp] lemma univ_inter (I : IntDiscreteInterval) : univ.inter I = I := by
  rcases I with ⟨l, u⟩; cases l <;> cases u <;> rfl
@[simp] lemma inter_univ (I : IntDiscreteInterval) : I.inter univ = I := by
  rcases I with ⟨l, u⟩; cases l <;> cases u <;> rfl

/-- Set realization of an integer discrete interval in $\mathbb{Z}$. -/
@[expose] def toSet (I : IntDiscreteInterval) : Set ℤ :=
  {k : ℤ | (match I.lower with | none => True | some l => l < k) ∧
           (match I.upper with | none => True | some u => k ≤ u)}
lemma toSet_def (I : IntDiscreteInterval) : I.toSet =
    {k : ℤ | (match I.lower with | none => True | some l => l < k) ∧
             (match I.upper with | none => True | some u => k ≤ u)} := rfl
@[simp] lemma mem_toSet_iff (I : IntDiscreteInterval) (k : ℤ) : k ∈ I.toSet ↔
    (match I.lower with | none => True | some l => l < k) ∧
    (match I.upper with | none => True | some u => k ≤ u) := by
  rw [I.toSet_def]; exact Iff.rfl
@[simp] lemma toSet_none_none : (mk none none).toSet = Set.univ := by ext; simp
@[simp] lemma toSet_univ : univ.toSet = Set.univ := by ext; simp [univ_def]
@[simp] lemma toSet_none_some (u : ℤ) : (mk none (some u)).toSet = Set.Iic u := by ext; simp
@[simp] lemma toSet_some_none (l : ℤ) : (mk (some l) none).toSet = Set.Ioi l := by ext; simp
@[simp] lemma toSet_some_some (l u : ℤ) : (mk (some l) (some u)).toSet = Set.Ioc l u := by ext; simp

/-- Left integer interval split intersects with $\{k \in \mathbb{Z} \mid k \le t\}$. -/
theorem toSet_splitLeft (I : IntDiscreteInterval) (t : ℤ) :
    (I.splitLeft t).toSet = I.toSet ∩ Set.Iic t := by
  rcases I with ⟨l, u⟩; ext k; cases l <;> cases u <;> simp [splitLeft_def, le_min_iff]

/-- Right integer interval split intersects with $\{k \in \mathbb{Z} \mid t < k\}$. -/
theorem toSet_splitRight (I : IntDiscreteInterval) (t : ℤ) :
    (I.splitRight t).toSet = I.toSet ∩ Set.Ioi t := by
  rcases I with ⟨l, u⟩; ext k; cases l <;> cases u <;> simp [splitRight_def, max_lt_iff, and_comm]

/-- Intersection of integer discrete intervals corresponds to set intersection. -/
theorem toSet_inter (I J : IntDiscreteInterval) :
    (I.inter J).toSet = I.toSet ∩ J.toSet := by
  rcases I with ⟨l₁, u₁⟩; rcases J with ⟨l₂, u₂⟩
  ext k; cases l₁ <;> cases l₂ <;> cases u₁ <;> cases u₂ <;>
    simp [inter_def, max_lt_iff, le_min_iff, and_comm, and_left_comm, and_assoc]

/-- Clamped discrete CDF difference $F(u) - F(l)$ over $\mathbb{Z}$. -/
@[expose] noncomputable def discreteCdfDiff (I : IntDiscreteInterval) (ν : Measure ℤ) : ℝ :=
  match I.lower, I.upper with
  | none, none => 1 | none, some u => ν.real (Set.Iic u)
  | some l, none => 1 - ν.real (Set.Iic l)
  | some l, some u => if l ≤ u then ν.real (Set.Iic u) - ν.real (Set.Iic l) else 0
lemma discreteCdfDiff_def (I : IntDiscreteInterval) (ν : Measure ℤ) : I.discreteCdfDiff ν =
    match I.lower, I.upper with
    | none, none => 1 | none, some u => ν.real (Set.Iic u)
    | some l, none => 1 - ν.real (Set.Iic l)
    | some l, some u => if l ≤ u then ν.real (Set.Iic u) - ν.real (Set.Iic l) else 0 := rfl
@[simp] lemma discreteCdfDiff_none_none (ν : Measure ℤ) :
    (mk none none).discreteCdfDiff ν = 1 := rfl
@[simp] lemma discreteCdfDiff_univ (ν : Measure ℤ) : univ.discreteCdfDiff ν = 1 := rfl
@[simp] lemma discreteCdfDiff_none_some (u : ℤ) (ν : Measure ℤ) :
    (mk none (some u)).discreteCdfDiff ν = ν.real (Set.Iic u) := rfl
@[simp] lemma discreteCdfDiff_some_none (l : ℤ) (ν : Measure ℤ) :
    (mk (some l) none).discreteCdfDiff ν = 1 - ν.real (Set.Iic l) := rfl
@[simp] lemma discreteCdfDiff_some_some (l u : ℤ) (ν : Measure ℤ) :
    (mk (some l) (some u)).discreteCdfDiff ν =
      if l ≤ u then ν.real (Set.Iic u) - ν.real (Set.Iic l) else 0 := rfl

/-- Exact discrete CDF-difference identity for intervals $(l, u] \subseteq \mathbb{Z}$. -/
theorem measureReal_eq_discreteCdfDiff (I : IntDiscreteInterval) (ν : Measure ℤ)
    [IsProbabilityMeasure ν] : ν.real I.toSet = I.discreteCdfDiff ν := by
  rcases I with ⟨l, u⟩; cases l <;> cases u
  · rw [toSet_none_none, probReal_univ, discreteCdfDiff_none_none]
  · rw [toSet_none_some, discreteCdfDiff_none_some]
  · rw [toSet_some_none, discreteCdfDiff_some_none, ← compl_Iic,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  · rw [toSet_some_some, discreteCdfDiff_some_some]; split_ifs with hlu
    · rw [← Set.Iic_sdiff_Iic,
        measureReal_sdiff (Set.Iic_subset_Iic.2 hlu) MeasurableSet.of_discrete]
    · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hlu)), measureReal_empty]

end IntDiscreteInterval

/-! ### Discrete axis-aligned boxes in $\mathbb{Z}^D$ -/

/-- A $D$-dimensional integer rectangular tile $\prod_{d=1}^D I_d \subseteq \mathbb{Z}^D$. -/
@[ext]
structure IntDiscreteBox (D : ℕ) where
  /-- Coordinate integer intervals along each dimension $d \in \mathrm{Fin}\,D$. -/
  coord : Fin D → IntDiscreteInterval

namespace IntDiscreteBox

/-- Full integer space $\mathbb{Z}^D$. -/
@[expose] def univ (D : ℕ) : IntDiscreteBox D := ⟨fun _ ↦ IntDiscreteInterval.univ⟩
@[simp] lemma coord_univ {D : ℕ} (d : Fin D) :
    (univ D).coord d = IntDiscreteInterval.univ := rfl

/-- Set realization of an integer discrete box inside $\mathbb{Z}^D$. -/
@[expose] def toSet {D : ℕ} (B : IntDiscreteBox D) : Set (Fin D → ℤ) :=
  Set.univ.pi fun d ↦ (B.coord d).toSet
lemma toSet_def {D : ℕ} (B : IntDiscreteBox D) :
    B.toSet = Set.univ.pi fun d ↦ (B.coord d).toSet := rfl
@[simp] lemma mem_toSet_iff {D : ℕ} (B : IntDiscreteBox D) (x : Fin D → ℤ) :
    x ∈ B.toSet ↔ ∀ d, x d ∈ (B.coord d).toSet := by simp [toSet_def]
@[simp] lemma toSet_univ (D : ℕ) : (univ D).toSet = Set.univ := by ext; simp

/-- Left split along coordinate $d$ at integer threshold $t \in \mathbb{Z}$. -/
@[expose] def splitLeft {D : ℕ} (B : IntDiscreteBox D) (d : Fin D) (t : ℤ) : IntDiscreteBox D :=
  ⟨Function.update B.coord d ((B.coord d).splitLeft t)⟩

/-- Right split along coordinate $d$ at integer threshold $t \in \mathbb{Z}$. -/
@[expose] def splitRight {D : ℕ} (B : IntDiscreteBox D) (d : Fin D) (t : ℤ) :
    IntDiscreteBox D :=
  ⟨Function.update B.coord d ((B.coord d).splitRight t)⟩

/-- Coordinatewise intersection of two $D$-dimensional integer boxes. -/
@[expose] def inter {D : ℕ} (B₁ B₂ : IntDiscreteBox D) : IntDiscreteBox D :=
  ⟨fun d ↦ (B₁.coord d).inter (B₂.coord d)⟩

@[simp] lemma coord_splitLeft_self {D : ℕ} (B : IntDiscreteBox D) (d : Fin D) (t : ℤ) :
    (B.splitLeft d t).coord d = (B.coord d).splitLeft t := by simp [splitLeft]
@[simp] lemma coord_splitLeft_of_ne {D : ℕ} (B : IntDiscreteBox D) {d i : Fin D} (h : i ≠ d)
    (t : ℤ) : (B.splitLeft d t).coord i = B.coord i := by simp [splitLeft, h]
@[simp] lemma coord_splitRight_self {D : ℕ} (B : IntDiscreteBox D) (d : Fin D) (t : ℤ) :
    (B.splitRight d t).coord d = (B.coord d).splitRight t := by simp [splitRight]
@[simp] lemma coord_splitRight_of_ne {D : ℕ} (B : IntDiscreteBox D) {d i : Fin D} (h : i ≠ d)
    (t : ℤ) : (B.splitRight d t).coord i = B.coord i := by simp [splitRight, h]
@[simp] lemma coord_inter {D : ℕ} (B₁ B₂ : IntDiscreteBox D) (d : Fin D) :
    (B₁.inter B₂).coord d = (B₁.coord d).inter (B₂.coord d) := rfl
@[simp] lemma univ_inter {D : ℕ} (B : IntDiscreteBox D) : (univ D).inter B = B :=
  IntDiscreteBox.ext (funext fun d ↦ by simp [univ])
@[simp] lemma inter_univ {D : ℕ} (B : IntDiscreteBox D) : B.inter (univ D) = B :=
  IntDiscreteBox.ext (funext fun d ↦ by simp [univ])

/-- Splitting an integer box left along coordinate `d` intersects with $\{x \mid x_d \le t\}$. -/
theorem toSet_splitLeft {D : ℕ} (B : IntDiscreteBox D) (d : Fin D) (t : ℤ) :
    (B.splitLeft d t).toSet = B.toSet ∩ {x : Fin D → ℤ | x d ≤ t} := by
  rw [toSet_def, show (fun i ↦ ((B.splitLeft d t).coord i).toSet) =
    Function.update (fun i ↦ (B.coord i).toSet) d ((B.coord d).toSet ∩ Set.Iic t) from
    funext fun i ↦ by by_cases hi : i = d <;> simp [hi, IntDiscreteInterval.toSet_splitLeft],
    set_pi_update_inter_eq]; rfl

/-- Splitting an integer box right along coordinate `d` intersects with $\{x \mid t < x_d\}$. -/
theorem toSet_splitRight {D : ℕ} (B : IntDiscreteBox D) (d : Fin D) (t : ℤ) :
    (B.splitRight d t).toSet = B.toSet ∩ {x : Fin D → ℤ | t < x d} := by
  rw [toSet_def, show (fun i ↦ ((B.splitRight d t).coord i).toSet) =
    Function.update (fun i ↦ (B.coord i).toSet) d ((B.coord d).toSet ∩ Set.Ioi t) from
    funext fun i ↦ by by_cases hi : i = d <;> simp [hi, IntDiscreteInterval.toSet_splitRight],
    set_pi_update_inter_eq]; rfl

/-- Intersection of integer boxes corresponds to set intersection. -/
theorem toSet_inter {D : ℕ} (B₁ B₂ : IntDiscreteBox D) :
    (B₁.inter B₂).toSet = B₁.toSet ∩ B₂.toSet := by
  ext x; simp only [mem_toSet_iff, coord_inter, IntDiscreteInterval.toSet_inter, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun d ↦ (h d).1, fun d ↦ (h d).2⟩, fun ⟨h₁, h₂⟩ d ↦ ⟨h₁ d, h₂ d⟩⟩

/-- Factorized probability of an integer box under independent integer coordinate laws. -/
theorem measureReal_pi_eq_prod {D : ℕ} (B : IntDiscreteBox D)
    (ν : Fin D → Measure ℤ) [∀ d, IsProbabilityMeasure (ν d)] :
    (Measure.pi ν).real B.toSet = ∏ d : Fin D, (B.coord d).discreteCdfDiff (ν d) := by
  rw [measureReal_def, toSet_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, IntDiscreteInterval.measureReal_eq_discreteCdfDiff]

end IntDiscreteBox

/-! ### Discrete regression trees over $\mathbb{Z}^D$ -/

/-- Axis-aligned binary regression tree over the integer input domain $\mathbb{Z}^D$. -/
inductive IntDiscreteRegressionTree (D : ℕ) where
  /-- Leaf predicting constant value $v \in \mathbb{R}$. -/
  | leaf (val : ℝ) : IntDiscreteRegressionTree D
  /-- Internal split node along coordinate `dim` at integer threshold `thresh : ℤ`. -/
  | node (dim : Fin D) (thresh : ℤ) (left right : IntDiscreteRegressionTree D) :
      IntDiscreteRegressionTree D

namespace IntDiscreteRegressionTree

/-- Pointwise evaluation of an integer regression tree on $\bm{x} \in \mathbb{Z}^D$. -/
@[expose] def eval {D : ℕ} : IntDiscreteRegressionTree D → (Fin D → ℤ) → ℝ
  | leaf v, _ => v
  | node d t l r, x => if x d ≤ t then l.eval x else r.eval x
@[simp] lemma eval_leaf {D : ℕ} (v : ℝ) (x : Fin D → ℤ) :
    (leaf v : IntDiscreteRegressionTree D).eval x = v := rfl
@[simp] lemma eval_node {D : ℕ} (d : Fin D) (t : ℤ) (l r : IntDiscreteRegressionTree D)
    (x : Fin D → ℤ) : (node d t l r).eval x = if x d ≤ t then l.eval x else r.eval x := rfl

/-- Number of leaves $M \in \mathbb{N}^*$ of an integer regression tree. -/
@[expose] def numLeaves {D : ℕ} : IntDiscreteRegressionTree D → ℕ
  | leaf _ => 1
  | node _ _ l r => l.numLeaves + r.numLeaves
@[simp] lemma numLeaves_leaf {D : ℕ} (v : ℝ) :
    (leaf v : IntDiscreteRegressionTree D).numLeaves = 1 := rfl
@[simp] lemma numLeaves_node {D : ℕ} (d : Fin D) (t : ℤ) (l r : IntDiscreteRegressionTree D) :
    (node d t l r).numLeaves = l.numLeaves + r.numLeaves := rfl

/-- Maximum root-to-leaf depth of an integer regression tree. -/
@[expose] def depth {D : ℕ} : IntDiscreteRegressionTree D → ℕ
  | leaf _ => 0
  | node _ _ l r => 1 + max l.depth r.depth
@[simp] lemma depth_leaf {D : ℕ} (v : ℝ) :
    (leaf v : IntDiscreteRegressionTree D).depth = 0 := rfl
@[simp] lemma depth_node {D : ℕ} (d : Fin D) (t : ℤ) (l r : IntDiscreteRegressionTree D) :
    (node d t l r).depth = 1 + max l.depth r.depth := rfl

/-- Extract the finite list of leaf boxes inside a bounding integer box `B`. -/
@[expose] def leavesIn {D : ℕ} :
    IntDiscreteRegressionTree D → IntDiscreteBox D → List (IntDiscreteBox D × ℝ)
  | leaf v, B => [(B, v)]
  | node d t l r, B => l.leavesIn (B.splitLeft d t) ++ r.leavesIn (B.splitRight d t)
@[simp] lemma leavesIn_leaf {D : ℕ} (v : ℝ) (B : IntDiscreteBox D) :
    (leaf v : IntDiscreteRegressionTree D).leavesIn B = [(B, v)] := rfl
@[simp] lemma leavesIn_node {D : ℕ} (d : Fin D) (t : ℤ) (l r : IntDiscreteRegressionTree D)
    (B : IntDiscreteBox D) : (node d t l r).leavesIn B =
      l.leavesIn (B.splitLeft d t) ++ r.leavesIn (B.splitRight d t) := rfl

/-- The finite tessellation $\{\mathcal{T}_m^D, f_m\}_{m=1}^M$ of $\mathbb{Z}^D$. -/
@[expose] def leaves {D : ℕ} (T : IntDiscreteRegressionTree D) : List (IntDiscreteBox D × ℝ) :=
  T.leavesIn (IntDiscreteBox.univ D)
lemma leaves_def {D : ℕ} (T : IntDiscreteRegressionTree D) :
    T.leaves = T.leavesIn (IntDiscreteBox.univ D) := rfl

private lemma length_leavesIn {D : ℕ} (T : IntDiscreteRegressionTree D) (B : IntDiscreteBox D) :
    (T.leavesIn B).length = T.numLeaves := by
  induction T generalizing B with | leaf _ => rfl | node _ _ _ _ ihl ihr => simp [ihl, ihr]

@[simp] lemma length_leaves {D : ℕ} (T : IntDiscreteRegressionTree D) :
    T.leaves.length = T.numLeaves := by rw [leaves_def]; exact T.length_leavesIn _

/-- Closed-form Golem expectation over $\mathbb{Z}^D$ for independent integer coordinate laws. -/
@[expose] noncomputable def golemExpectation {D : ℕ} (T : IntDiscreteRegressionTree D)
    (ν : Fin D → Measure ℤ) : ℝ :=
  ∑ i : Fin T.leaves.length,
    (T.leaves[i]).2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).discreteCdfDiff (ν d)
lemma golemExpectation_def {D : ℕ} (T : IntDiscreteRegressionTree D) (ν : Fin D → Measure ℤ) :
    T.golemExpectation ν = ∑ i : Fin T.leaves.length,
      (T.leaves[i]).2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).discreteCdfDiff (ν d) := rfl

/-- Recursive Golem expectation of an integer subtree restricted to integer box `B`. -/
@[expose] noncomputable def golemExpectationIn {D : ℕ} :
    IntDiscreteRegressionTree D → IntDiscreteBox D → (Fin D → Measure ℤ) → ℝ
  | leaf v, B, ν => v * ∏ d : Fin D, (B.coord d).discreteCdfDiff (ν d)
  | node d t l r, B, ν =>
      l.golemExpectationIn (B.splitLeft d t) ν + r.golemExpectationIn (B.splitRight d t) ν
@[simp] lemma golemExpectationIn_leaf {D : ℕ} (v : ℝ) (B : IntDiscreteBox D)
    (ν : Fin D → Measure ℤ) : (leaf v : IntDiscreteRegressionTree D).golemExpectationIn B ν =
      v * ∏ d : Fin D, (B.coord d).discreteCdfDiff (ν d) := rfl
@[simp] lemma golemExpectationIn_node {D : ℕ} (d : Fin D) (t : ℤ)
    (l r : IntDiscreteRegressionTree D) (B : IntDiscreteBox D) (ν : Fin D → Measure ℤ) :
    (node d t l r).golemExpectationIn B ν =
      l.golemExpectationIn (B.splitLeft d t) ν + r.golemExpectationIn (B.splitRight d t) ν := rfl

/-- Closed-form Golem second moment over $\mathbb{Z}^D$ for independent integer laws. -/
@[expose] noncomputable def golemSecondMoment {D : ℕ} (T : IntDiscreteRegressionTree D)
    (ν : Fin D → Measure ℤ) : ℝ :=
  ∑ i : Fin T.leaves.length,
    (T.leaves[i]).2 ^ 2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).discreteCdfDiff (ν d)
lemma golemSecondMoment_def {D : ℕ} (T : IntDiscreteRegressionTree D) (ν : Fin D → Measure ℤ) :
    T.golemSecondMoment ν = ∑ i : Fin T.leaves.length,
      (T.leaves[i]).2 ^ 2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).discreteCdfDiff (ν d) := rfl

private lemma leaf_subset_of_mem_leavesIn {D : ℕ} (T : IntDiscreteRegressionTree D)
    {B : IntDiscreteBox D} {tile : IntDiscreteBox D × ℝ} (ht : tile ∈ T.leavesIn B) :
    tile.1.toSet ⊆ B.toSet := by
  induction T generalizing B with
  | leaf _ => simp only [leavesIn_leaf, List.mem_singleton] at ht; subst ht; exact Subset.rfl
  | node _ _ _ _ ihl ihr =>
    rcases List.mem_append.mp (leavesIn_node .. ▸ ht) with hl | hr
    · exact (ihl hl).trans (IntDiscreteBox.toSet_splitLeft .. ▸ inter_subset_left)
    · exact (ihr hr).trans (IntDiscreteBox.toSet_splitRight .. ▸ inter_subset_left)

/-- The integer tree takes the constant leaf value $f_m$ throughout tile $\mathcal{T}_m^D$. -/
theorem eval_eq_of_mem_leavesIn {D : ℕ} (T : IntDiscreteRegressionTree D) {B : IntDiscreteBox D}
    {tile : IntDiscreteBox D × ℝ} (ht : tile ∈ T.leavesIn B) {x : Fin D → ℤ}
    (hx : x ∈ tile.1.toSet) : T.eval x = tile.2 := by
  induction T generalizing B with
  | leaf _ => simp only [leavesIn_leaf, List.mem_singleton] at ht; subst ht; rfl
  | node d t l r ihl ihr =>
    rcases List.mem_append.mp (leavesIn_node .. ▸ ht) with hl | hr
    · have hle : x d ≤ t :=
        (IntDiscreteBox.toSet_splitLeft .. ▸ l.leaf_subset_of_mem_leavesIn hl hx).2
      rw [eval_node, ite_eq_left_iff.mpr fun h ↦ absurd hle h]; exact ihl hl
    · have hgt : t < x d :=
        (IntDiscreteBox.toSet_splitRight .. ▸ r.leaf_subset_of_mem_leavesIn hr hx).2
      rw [eval_node, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]; exact ihr hr

/-- On every leaf tile $(\mathcal{T}_m^D, f_m)$ of `T.leaves`, the integer tree takes $f_m$. -/
theorem eval_eq_of_mem_leaves {D : ℕ} (T : IntDiscreteRegressionTree D)
    {tile : IntDiscreteBox D × ℝ} (ht : tile ∈ T.leaves) {x : Fin D → ℤ}
    (hx : x ∈ tile.1.toSet) : T.eval x = tile.2 :=
  T.eval_eq_of_mem_leavesIn (leaves_def T ▸ ht) hx

private lemma pairwise_disjoint_leavesIn {D : ℕ} (T : IntDiscreteRegressionTree D)
    (B : IntDiscreteBox D) : (T.leavesIn B).Pairwise (fun a b ↦ Disjoint a.1.toSet b.1.toSet) := by
  induction T generalizing B with
  | leaf _ => simp
  | node d t l r ihl ihr =>
    rw [leavesIn_node, List.pairwise_append]
    refine ⟨ihl _, ihr _, fun a ha b hb ↦ Disjoint.mono
      (IntDiscreteBox.toSet_splitLeft B d t ▸ l.leaf_subset_of_mem_leavesIn ha)
      (IntDiscreteBox.toSet_splitRight B d t ▸ r.leaf_subset_of_mem_leavesIn hb)
      (Set.disjoint_left.2 fun x hxL hxR ↦ by
        have h1 : x d ≤ t := hxL.2; have h2 : t < x d := hxR.2; exact not_lt_of_ge h1 h2)⟩

private lemma biUnion_leavesIn_eq {D : ℕ} (T : IntDiscreteRegressionTree D)
    (B : IntDiscreteBox D) :
    (⋃ i : Fin (T.leavesIn B).length, ((T.leavesIn B)[i]).1.toSet) = B.toSet := by
  induction T generalizing B with
  | leaf _ => ext; simp
  | node d t l r ihl ihr =>
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ ↦ (node d t l r).leaf_subset_of_mem_leavesIn (List.getElem_mem ..) hi,
      fun hxB ↦ ?_⟩
    by_cases hxd : x d ≤ t
    · obtain ⟨j, hj⟩ := mem_iUnion.mp
        (by rw [ihl, IntDiscreteBox.toSet_splitLeft]; exact ⟨hxB, hxd⟩)
      exact ⟨⟨j.val, by simp; omega⟩, by simpa [List.getElem_append_left j.isLt] using hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp
        (by rw [ihr, IntDiscreteBox.toSet_splitRight]; exact ⟨hxB, lt_of_not_ge hxd⟩)
      exact ⟨⟨(l.leavesIn (B.splitLeft d t)).length + j.val, by simp⟩,
        by simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hj⟩

/-- The indexed leaf tiles of an integer regression tree are pairwise disjoint. -/
theorem pairwiseDisjoint_leaves {D : ℕ} (T : IntDiscreteRegressionTree D) :
    Pairwise (Disjoint on fun i : Fin T.leaves.length ↦ (T.leaves[i]).1.toSet) := by
  have hp := List.pairwise_iff_getElem.mp (T.pairwise_disjoint_leavesIn (IntDiscreteBox.univ D))
  intro i j hij; rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact hp _ _ i.isLt j.isLt h
  · exact absurd (Fin.ext h) hij
  · exact (hp _ _ j.isLt i.isLt h).symm

/-- The leaf tiles of an integer regression tree partition all of $\mathbb{Z}^D$. -/
theorem iUnion_leaves_eq_univ {D : ℕ} (T : IntDiscreteRegressionTree D) :
    (⋃ i : Fin T.leaves.length, (T.leaves[i]).1.toSet) = Set.univ :=
  (T.biUnion_leavesIn_eq (IntDiscreteBox.univ D)).trans (IntDiscreteBox.toSet_univ D)

/-- Convert an integer regression tree to its canonical `FiniteTessellation (Fin D → ℤ)`. -/
@[expose] def toTessellation {D : ℕ} (T : IntDiscreteRegressionTree D) :
    FiniteTessellation (Fin D → ℤ) where
  numTiles := T.leaves.length; tile i := (T.leaves[i]).1.toSet; val i := (T.leaves[i]).2
  measurableSet_tile _ := MeasurableSet.of_discrete
  pairwiseDisjoint := T.pairwiseDisjoint_leaves; iUnion_eq_univ := T.iUnion_leaves_eq_univ

/-- Evaluating the tessellation induced by `T` agrees pointwise with `T.eval`. -/
theorem toTessellation_eval_eq {D : ℕ} (T : IntDiscreteRegressionTree D) (x : Fin D → ℤ) :
    T.toTessellation.eval x = T.eval x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (T.toTessellation.iUnion_eq_univ ▸ Set.mem_univ x)
  exact T.toTessellation.eval_eq_of_mem hi ▸
    (T.eval_eq_of_mem_leaves (List.getElem_mem ..) hi).symm

/-- Every integer regression tree belongs to $L^p(\mu)$ for any finite measure $\mu$. -/
theorem memLp_eval {D : ℕ} (T : IntDiscreteRegressionTree D) (μ : Measure (Fin D → ℤ))
    [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp T.eval p μ :=
  (funext fun x ↦ (T.toTessellation_eval_eq x).symm) ▸ T.toTessellation.memLp_eval μ p

/-- Every integer regression tree is integrable with respect to any finite measure. -/
theorem integrable_eval {D : ℕ} (T : IntDiscreteRegressionTree D) (μ : Measure (Fin D → ℤ))
    [IsFiniteMeasure μ] : Integrable T.eval μ :=
  memLp_one_iff_integrable.mp (T.memLp_eval μ 1)

private lemma list_map_sum_leavesIn_eq_golemExpectationIn {D : ℕ}
    (T : IntDiscreteRegressionTree D) (B : IntDiscreteBox D) (ν : Fin D → Measure ℤ) :
    ((T.leavesIn B).map fun t ↦
      t.2 * ∏ d : Fin D, (t.1.coord d).discreteCdfDiff (ν d)).sum =
        T.golemExpectationIn B ν := by
  induction T generalizing B with | leaf _ => simp | node _ _ _ _ ihl ihr => simp [ihl, ihr]

/-- Recursive evaluation identity on $\mathbb{Z}^D$: `T.golemExpectation ν` equals
`T.golemExpectationIn (IntDiscreteBox.univ D) ν`. -/
theorem golemExpectation_eq_golemExpectationIn {D : ℕ} (T : IntDiscreteRegressionTree D)
    (ν : Fin D → Measure ℤ) :
    T.golemExpectation ν = T.golemExpectationIn (IntDiscreteBox.univ D) ν := by
  rw [golemExpectation_def, sum_getElem_eq_map_sum T.leaves
    (fun tile ↦ tile.2 * ∏ d : Fin D, (tile.1.coord d).discreteCdfDiff (ν d)),
    leaves_def, list_map_sum_leavesIn_eq_golemExpectationIn]

/-- General tile-expectation identity for $\varphi \circ T$ on $\mathbb{Z}^D$. -/
theorem integral_comp_eval_eq_sum_tiles {D : ℕ} (T : IntDiscreteRegressionTree D) (φ : ℝ → ℝ)
    (μ : Measure (Fin D → ℤ)) [IsFiniteMeasure μ] : ∫ x, φ (T.eval x) ∂μ =
      ∑ i : Fin T.leaves.length, φ (T.leaves[i]).2 * μ.real (T.leaves[i]).1.toSet := by
  simp_rw [← T.toTessellation_eval_eq]; exact T.toTessellation.integral_comp_eval_eq_sum φ μ

/-- Tile-weighted expectation formula on $\mathbb{Z}^D$. -/
theorem integral_eval_eq_sum_tiles {D : ℕ} (T : IntDiscreteRegressionTree D)
    (μ : Measure (Fin D → ℤ)) [IsFiniteMeasure μ] : ∫ x, T.eval x ∂μ =
      ∑ i : Fin T.leaves.length, (T.leaves[i]).2 * μ.real (T.leaves[i]).1.toSet :=
  T.integral_comp_eval_eq_sum_tiles id μ

/-- Factorized Golem expectation formula on $\mathbb{Z}^D$ under product measure. -/
theorem integral_eval_pi_eq_golemExpectation {D : ℕ} (T : IntDiscreteRegressionTree D)
    (ν : Fin D → Measure ℤ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, T.eval x ∂(Measure.pi ν) = T.golemExpectation ν := by
  rw [T.integral_eval_eq_sum_tiles (Measure.pi ν), golemExpectation_def]
  simp_rw [IntDiscreteBox.measureReal_pi_eq_prod]

/-- Countable-series Golem expectation formula on $\mathbb{Z}^D$. -/
theorem hasSum_eval_pi_golemExpectation {D : ℕ} (T : IntDiscreteRegressionTree D)
    (ν : Fin D → Measure ℤ) [∀ d, IsProbabilityMeasure (ν d)] :
    HasSum (fun x : Fin D → ℤ ↦ T.eval x * (Measure.pi ν).real {x}) (T.golemExpectation ν) := by
  have hf' : Integrable T.eval
      (Measure.sum fun a : Fin D → ℤ ↦ (Measure.pi ν) {a} • Measure.dirac a) := by
    rw [Measure.sum_smul_dirac]; exact T.integrable_eval (Measure.pi ν)
  have hsum := hasSum_integral_measure hf'
  rw [Measure.sum_smul_dirac, T.integral_eval_pi_eq_golemExpectation ν] at hsum
  exact hsum.congr_fun fun a ↦ by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def, mul_comm]

/-- Closed-form second moment on $\mathbb{Z}^D$ under independent integer coordinate laws. -/
theorem integral_sq_eval_pi_eq_golemSecondMoment {D : ℕ} (T : IntDiscreteRegressionTree D)
    (ν : Fin D → Measure ℤ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, (T.eval x) ^ 2 ∂(Measure.pi ν) = T.golemSecondMoment ν := by
  rw [T.integral_comp_eval_eq_sum_tiles (fun v ↦ v ^ 2) (Measure.pi ν), golemSecondMoment_def]
  simp_rw [IntDiscreteBox.measureReal_pi_eq_prod]

/-- Closed-form variance on $\mathbb{Z}^D$ under independent integer coordinate laws. -/
theorem variance_eval_pi_eq_golem {D : ℕ} (T : IntDiscreteRegressionTree D)
    (ν : Fin D → Measure ℤ) [∀ d, IsProbabilityMeasure (ν d)] :
    Var[T.eval; Measure.pi ν] = T.golemSecondMoment ν - (T.golemExpectation ν) ^ 2 := by
  rw [variance_eq_sub (T.memLp_eval (Measure.pi ν) 2), T.integral_eval_pi_eq_golemExpectation ν,
    ← T.integral_sq_eval_pi_eq_golemSecondMoment ν]; rfl

end IntDiscreteRegressionTree

/-! ### Integer discrete tree ensembles over $\mathbb{Z}^D$ -/

/-- Finite ensemble of $T$ integer regression trees over $\mathbb{Z}^D$. -/
@[ext]
structure IntDiscreteTreeEnsemble (D : ℕ) where
  /-- Number of trees $T$. -/
  size : ℕ
  /-- Indexed family of integer regression trees $f_1, \dots, f_T$. -/
  trees : Fin size → IntDiscreteRegressionTree D

namespace IntDiscreteTreeEnsemble

/-- Ensemble prediction $\bar{f}(\bm{x}) = \frac{1}{T} \sum_{t=1}^T f_t(\bm{x})$. -/
@[expose] noncomputable def eval {D : ℕ} (E : IntDiscreteTreeEnsemble D) (x : Fin D → ℤ) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x
lemma eval_def {D : ℕ} (E : IntDiscreteTreeEnsemble D) (x : Fin D → ℤ) :
    E.eval x = (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x := rfl

/-- Closed-form Golem expectation for an integer tree ensemble. -/
@[expose] noncomputable def golemExpectation {D : ℕ} (E : IntDiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℤ) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).golemExpectation ν
lemma golemExpectation_def {D : ℕ} (E : IntDiscreteTreeEnsemble D) (ν : Fin D → Measure ℤ) :
    E.golemExpectation ν = (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).golemExpectation ν := rfl

/-- Closed-form Golem second moment for an integer tree ensemble via pairwise leaf
intersections. -/
@[expose] noncomputable def golemSecondMoment {D : ℕ} (E : IntDiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℤ) : ℝ :=
  (E.size : ℝ)⁻¹ ^ 2 * ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size,
    ∑ i₁ : Fin (E.trees t₁).leaves.length, ∑ i₂ : Fin (E.trees t₂).leaves.length,
      ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2 * ∏ d : Fin D,
        IntDiscreteInterval.discreteCdfDiff ((((E.trees t₁).leaves[i₁]).1.coord d).inter
          (((E.trees t₂).leaves[i₂]).1.coord d)) (ν d)
lemma golemSecondMoment_def {D : ℕ} (E : IntDiscreteTreeEnsemble D) (ν : Fin D → Measure ℤ) :
    E.golemSecondMoment ν = (E.size : ℝ)⁻¹ ^ 2 * ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size,
      ∑ i₁ : Fin (E.trees t₁).leaves.length, ∑ i₂ : Fin (E.trees t₂).leaves.length,
        ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2 * ∏ d : Fin D,
          IntDiscreteInterval.discreteCdfDiff ((((E.trees t₁).leaves[i₁]).1.coord d).inter
            (((E.trees t₂).leaves[i₂]).1.coord d)) (ν d) := rfl

/-- Across-tree empirical variance $\frac{1}{T}\sum_{t=1}^T (g_t(\nu) - \bar{g}(\nu))^2$. -/
@[expose] noncomputable def acrossTreeVariance {D : ℕ} (E : IntDiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℤ) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, ((E.trees t).golemExpectation ν - E.golemExpectation ν) ^ 2
lemma acrossTreeVariance_def {D : ℕ} (E : IntDiscreteTreeEnsemble D) (ν : Fin D → Measure ℤ) :
    E.acrossTreeVariance ν = (E.size : ℝ)⁻¹ *
      ∑ t : Fin E.size, ((E.trees t).golemExpectation ν - E.golemExpectation ν) ^ 2 := rfl

/-- Total leaf count across all trees in the integer ensemble. -/
@[expose] def totalLeaves {D : ℕ} (E : IntDiscreteTreeEnsemble D) : ℕ :=
  ∑ t : Fin E.size, (E.trees t).numLeaves
lemma totalLeaves_def {D : ℕ} (E : IntDiscreteTreeEnsemble D) :
    E.totalLeaves = ∑ t : Fin E.size, (E.trees t).numLeaves := rfl

/-- Across-tree empirical variance of an integer tree ensemble is nonnegative. -/
theorem acrossTreeVariance_nonneg {D : ℕ} (E : IntDiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℤ) : 0 ≤ E.acrossTreeVariance ν := by
  rw [E.acrossTreeVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every integer tree ensemble prediction is measurable on $\mathbb{Z}^D$. -/
theorem measurable_eval {D : ℕ} (E : IntDiscreteTreeEnsemble D) : Measurable E.eval :=
  Measurable.of_discrete (f := E.eval)

private lemma exists_bound_abs_eval {D : ℕ} (E : IntDiscreteTreeEnsemble D) :
    ∃ C : ℝ, ∀ x : Fin D → ℤ, |E.eval x| ≤ C := by
  choose B hB using fun t : Fin E.size ↦ (E.trees t).toTessellation.exists_bound_abs_eval
  refine ⟨(E.size : ℝ)⁻¹ * ∑ t : Fin E.size, B t, fun x ↦ ?_⟩
  rw [eval_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t _ ↦ (E.trees t).toTessellation_eval_eq x ▸ hB t x)

/-- Every integer tree ensemble belongs to $L^p(\mu)$ for any finite measure $\mu$. -/
theorem memLp_eval {D : ℕ} (E : IntDiscreteTreeEnsemble D) (μ : Measure (Fin D → ℤ))
    [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp E.eval p μ := by
  obtain ⟨C, hC⟩ := E.exists_bound_abs_eval
  exact MemLp.of_bound E.measurable_eval.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Closed-form Golem expectation for an integer tree ensemble under product measure. -/
theorem integral_eval_pi_eq_golemExpectation {D : ℕ} (E : IntDiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℤ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, E.eval x ∂(Measure.pi ν) = E.golemExpectation ν := by
  simp only [eval_def, golemExpectation_def, integral_const_mul]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    fun t _ ↦ (E.trees t).integrable_eval (Measure.pi ν)]
  simp_rw [(E.trees _).integral_eval_pi_eq_golemExpectation ν]

/-- Closed-form Golem second moment for an integer tree ensemble via pairwise leaf
intersections. -/
theorem integral_sq_eval_pi_eq_golemSecondMoment {D : ℕ} (E : IntDiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℤ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, (E.eval x) ^ 2 ∂(Measure.pi ν) = E.golemSecondMoment ν := by
  let term : (t₁ t₂ : Fin E.size) → Fin (E.trees t₁).leaves.length →
      Fin (E.trees t₂).leaves.length → (Fin D → ℤ) → ℝ := fun t₁ t₂ i₁ i₂ x ↦
    ((((E.trees t₁).leaves[i₁]).1.inter ((E.trees t₂).leaves[i₂]).1).toSet).indicator
      (fun _ ↦ ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2) x
  have hint : ∀ t₁ t₂ i₁ i₂, Integrable (term t₁ t₂ i₁ i₂) (Measure.pi ν) := fun _ _ _ _ ↦
    (integrable_const _).indicator MeasurableSet.of_discrete
  have htree : ∀ (T : IntDiscreteRegressionTree D) x, T.eval x = ∑ i : Fin T.leaves.length,
      ((T.leaves[i]).1.toSet).indicator (fun _ ↦ (T.leaves[i]).2) x :=
    fun T x ↦ T.toTessellation_eval_eq x ▸ rfl
  have hsq : (fun x ↦ (E.eval x) ^ 2) = fun x ↦ (E.size : ℝ)⁻¹ ^ 2 *
      ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size, ∑ i₁ : Fin (E.trees t₁).leaves.length,
        ∑ i₂ : Fin (E.trees t₂).leaves.length, term t₁ t₂ i₁ i₂ x := by
    funext x; rw [eval_def, mul_pow]; congr 1
    simp_rw [htree, sq, Finset.sum_mul_sum, indicator_mul_indicator, ← IntDiscreteBox.toSet_inter]
    rfl
  rw [hsq, integral_const_mul, golemSecondMoment_def,
    DiscreteTreeEnsemble.integral_sum2 _ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
      integrable_finsetSum Finset.univ fun _ _ ↦ hint ..]
  congr 1; refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [DiscreteTreeEnsemble.integral_sum2 _ fun _ _ ↦ hint ..]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [MeasureTheory.integral_indicator MeasurableSet.of_discrete, setIntegral_const,
    smul_eq_mul, mul_comm, IntDiscreteBox.measureReal_pi_eq_prod]; rfl

/-- Closed-form variance for an integer tree ensemble under independent integer coordinate laws. -/
theorem variance_eval_pi_eq_golem {D : ℕ} (E : IntDiscreteTreeEnsemble D)
    (ν : Fin D → Measure ℤ) [∀ d, IsProbabilityMeasure (ν d)] :
    Var[E.eval; Measure.pi ν] = E.golemSecondMoment ν - (E.golemExpectation ν) ^ 2 := by
  rw [variance_eq_sub (E.memLp_eval (Measure.pi ν) 2), E.integral_eval_pi_eq_golemExpectation ν,
    ← E.integral_sq_eval_pi_eq_golemSecondMoment ν]; rfl

end IntDiscreteTreeEnsemble

/-! ### Non-vacuity witnesses for discrete regression trees -/

/-- Concrete 1D discrete regression tree splitting at $n \le 0$ vs. $n > 0$. -/
@[expose] def witnessDiscreteTree : DiscreteRegressionTree 1 := .node 0 0 (.leaf 1) (.leaf 3)

private lemma witnessDiscreteTree_integral_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∫ x, witnessDiscreteTree.eval x ∂(Measure.pi fun _ : Fin 1 ↦ ν) = 3 - 2 * ν.real {0} := by
  rw [witnessDiscreteTree.integral_eval_pi_eq_golemExpectation,
    DiscreteRegressionTree.golemExpectation_eq_golemExpectationIn, witnessDiscreteTree]
  simp [show (Set.Iic (0 : ℕ) : Set ℕ) = {0} by ext; simp]; ring

/-- Exact evaluation of `witnessDiscreteTree` under `poissonMeasure r`. -/
theorem witnessDiscreteTree_integral_poisson (r : ℝ≥0) :
    ∫ x, witnessDiscreteTree.eval x ∂(Measure.pi fun _ : Fin 1 ↦ poissonMeasure r) =
      3 - 2 * Real.exp (-(r : ℝ)) := by
  rw [witnessDiscreteTree_integral_eq, TauCeti.Probability.poissonMeasure_real_singleton_zero]

/-- Shifted Poisson evaluation ($n \mapsto n + 1$, supported on $\{n \mid n \ge 1\}$). -/
theorem witnessDiscreteTree_integral_shifted_poisson (r : ℝ≥0) :
    ∫ x, witnessDiscreteTree.eval x
        ∂(Measure.pi fun _ : Fin 1 ↦ (poissonMeasure r).map (· + 1)) = 3 := by
  have : IsProbabilityMeasure ((poissonMeasure r).map (· + 1)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [witnessDiscreteTree_integral_eq, measureReal_def,
    Measure.map_apply (measurable_add_const 1) (measurableSet_singleton 0),
    show (fun n : ℕ ↦ n + 1) ⁻¹' {0} = ∅ by ext; simp]; simp

/-- Nonnegative integer discrete Laplace law obtained as the `Int.natAbs`-folded
$\mathbb{N}$-projection of `TauCeti.Probability.discreteLaplaceMeasure m q`. Contrast with
`truncatedDiscreteLaplaceNatMeasure` (the `Set.Ici 0`-conditioned law on $\mathbb{N}$) and the
unfolded $\mathbb{Z}$-supported law `TauCeti.Probability.discreteLaplaceMeasure` used directly in
`witnessIntDiscreteTree_integral_discreteLaplace`. -/
@[expose] noncomputable def discreteLaplaceNatMeasure (m : ℤ) (q : ℝ) : Measure ℕ :=
  (TauCeti.Probability.discreteLaplaceMeasure m q).map Int.natAbs
lemma discreteLaplaceNatMeasure_def (m : ℤ) (q : ℝ) : discreteLaplaceNatMeasure m q =
    (TauCeti.Probability.discreteLaplaceMeasure m q).map Int.natAbs := rfl

/-- For `0 ≤ q < 1`, `discreteLaplaceNatMeasure m q` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_discreteLaplaceNatMeasure (m : ℤ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) : IsProbabilityMeasure (discreteLaplaceNatMeasure m q) :=
  have := TauCeti.Probability.isProbabilityMeasure_discreteLaplaceMeasure m hq0 hq1
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Exact evaluation of `witnessDiscreteTree` under the `Int.natAbs`-folded law
`discreteLaplaceNatMeasure 0 q` for $0 \le q < 1$. See
`witnessIntDiscreteTree_integral_discreteLaplace` for the unfolded $\mathbb{Z}$-supported Discrete
Laplace evaluation and `witnessDiscreteTree_integral_truncatedDiscreteLaplace` for the
`Set.Ici 0`-conditioned law on $\mathbb{N}$. -/
theorem witnessDiscreteTree_integral_discreteLaplace (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫ x, witnessDiscreteTree.eval x
        ∂(Measure.pi fun _ : Fin 1 ↦ discreteLaplaceNatMeasure 0 q) =
      3 - 2 * ((1 - q) / (1 + q)) := by
  have := isProbabilityMeasure_discreteLaplaceNatMeasure 0 hq0 hq1
  rw [witnessDiscreteTree_integral_eq, discreteLaplaceNatMeasure_def, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
    show Int.natAbs ⁻¹' ({0} : Set ℕ) = ({0} : Set ℤ) by ext; simp, ← measureReal_def,
    TauCeti.Probability.discreteLaplaceMeasure_real_singleton 0 hq0 hq1.le 0,
    TauCeti.Probability.discreteLaplaceWeightReal_def]; simp

private lemma discreteLaplaceMeasure_Ioi_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    TauCeti.Probability.discreteLaplaceMeasure 0 q (Set.Ioi 0) = ENNReal.ofReal (q / (1 + q)) := by
  have hIoi : (Set.Ioi (0 : ℤ)) = ⋃ n : ℕ, {(n : ℤ) + 1} := by
    ext k; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hk ↦ ⟨(k - 1).toNat, by omega⟩, fun ⟨n, hn⟩ ↦ by omega⟩
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({(n : ℤ) + 1} : Set ℤ)) := fun i j hij ↦
    Set.disjoint_singleton.mpr (by omega)
  rw [hIoi, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
  simp_rw [TauCeti.Probability.discreteLaplaceMeasure_singleton 0 hq0]
  have hgeom : HasSum (fun n : ℕ ↦ (1 - q) * q ^ (n + 1) / (1 + q)) (q / (1 + q)) := by
    have h1 : 1 - q ≠ 0 := by linarith
    have h2 : 1 + q ≠ 0 := by linarith
    have hs :=
      (((hasSum_geometric_of_lt_one hq0 hq1).mul_left q).mul_left (1 - q)).div_const (1 + q)
    rw [show (1 - q) * (q * (1 - q)⁻¹) / (1 + q) = q / (1 + q) by field_simp] at hs
    exact hs.congr_fun fun n ↦ by rw [pow_succ']
  have hsum : HasSum (fun n : ℕ ↦ TauCeti.Probability.discreteLaplaceWeightReal 0 q ((n : ℤ) + 1))
      (q / (1 + q)) := hgeom.congr_fun fun n ↦ by
    rw [TauCeti.Probability.discreteLaplaceWeightReal_def]
    have habs : ((n : ℤ) + 1 - 0).natAbs = n + 1 := by omega
    rw [habs]
  have hnn : ∀ n : ℕ, 0 ≤ TauCeti.Probability.discreteLaplaceWeightReal 0 q ((n : ℤ) + 1) :=
    fun n ↦ TauCeti.Probability.discreteLaplaceWeightReal_nonneg 0 hq0 hq1.le _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]

/-- Concrete 1D integer regression tree splitting at $k \le 0$ vs. $k > 0$. -/
@[expose] def witnessIntDiscreteTree : IntDiscreteRegressionTree 1 := .node 0 0 (.leaf 1) (.leaf 3)

private lemma witnessIntDiscreteTree_integral_eq (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    ∫ x, witnessIntDiscreteTree.eval x ∂(Measure.pi fun _ : Fin 1 ↦ ν) =
      3 - 2 * ν.real (Set.Iic 0) := by
  rw [witnessIntDiscreteTree.integral_eval_pi_eq_golemExpectation,
    IntDiscreteRegressionTree.golemExpectation_eq_golemExpectationIn, witnessIntDiscreteTree]
  simp; ring

/-- Exact evaluation of `witnessIntDiscreteTree` directly under the unfolded
$\mathbb{Z}$-supported Discrete Laplace law `TauCeti.Probability.discreteLaplaceMeasure 0 q`
for $0 \le q < 1$. -/
theorem witnessIntDiscreteTree_integral_discreteLaplace (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫ x, witnessIntDiscreteTree.eval x
        ∂(Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.discreteLaplaceMeasure 0 q) =
      (1 + 3 * q) / (1 + q) := by
  have := TauCeti.Probability.isProbabilityMeasure_discreteLaplaceMeasure 0 hq0 hq1
  have hIic : (TauCeti.Probability.discreteLaplaceMeasure 0 q).real (Set.Iic 0) =
      1 - q / (1 + q) := by
    rw [← compl_Ioi, probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_def,
      discreteLaplaceMeasure_Ioi_zero hq0 hq1, ENNReal.toReal_ofReal (by positivity)]
  rw [witnessIntDiscreteTree_integral_eq, hIic]
  have hpos : 1 + q ≠ 0 := by linarith
  field_simp; ring

/-- Nonnegative integer discrete Laplace law obtained by conditioning
`TauCeti.Probability.discreteLaplaceMeasure m q` on `Set.Ici (0 : ℤ)` and mapping via `Int.toNat`,
matching the literal $\mathbb{N}$ support in Table S1 (S7). -/
@[expose] noncomputable def truncatedDiscreteLaplaceNatMeasure (m : ℤ) (q : ℝ) : Measure ℕ :=
  ((TauCeti.Probability.discreteLaplaceMeasure m q)[| Set.Ici (0 : ℤ)]).map Int.toNat
lemma truncatedDiscreteLaplaceNatMeasure_def (m : ℤ) (q : ℝ) :
    truncatedDiscreteLaplaceNatMeasure m q =
      ((TauCeti.Probability.discreteLaplaceMeasure m q)[| Set.Ici (0 : ℤ)]).map Int.toNat := rfl

/-- For `0 ≤ q < 1` and `0 ≤ m ∨ 0 < q`, `truncatedDiscreteLaplaceNatMeasure m q` is a
probability measure on `ℕ` (when `q = 0` and `m < 0`, the conditioned event `Set.Ici 0` has
zero mass). -/
theorem isProbabilityMeasure_truncatedDiscreteLaplaceNatMeasure (m : ℤ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hmq : 0 ≤ m ∨ 0 < q) :
    IsProbabilityMeasure (truncatedDiscreteLaplaceNatMeasure m q) := by
  have := TauCeti.Probability.isProbabilityMeasure_discreteLaplaceMeasure m hq0 hq1
  have hpos : TauCeti.Probability.discreteLaplaceMeasure m q (Set.Ici 0) ≠ 0 := by
    rcases hmq with hm | hq
    · rcases eq_or_lt_of_le hq0 with rfl | hq
      · simp [TauCeti.Probability.discreteLaplaceMeasure_zero_right, hm]
      · exact ne_of_gt <| lt_of_lt_of_le
          (TauCeti.Probability.discreteLaplaceMeasure_singleton_pos m hq hq1 0)
          (measure_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
    · exact ne_of_gt <| lt_of_lt_of_le
        (TauCeti.Probability.discreteLaplaceMeasure_singleton_pos m hq hq1 0)
        (measure_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
  have : IsProbabilityMeasure
      ((TauCeti.Probability.discreteLaplaceMeasure m q)[| Set.Ici (0 : ℤ)]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Exact singleton mass at `0` under the `Set.Ici 0`-conditioned Discrete Laplace law
`truncatedDiscreteLaplaceNatMeasure 0 q` for $0 \le q < 1$. -/
theorem truncatedDiscreteLaplaceNatMeasure_real_singleton_zero {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (truncatedDiscreteLaplaceNatMeasure 0 q).real {0} = 1 - q := by
  have hIci_eq : Set.Ici (0 : ℤ) = {0} ∪ Set.Ioi 0 := by ext k; simp [le_iff_eq_or_lt, eq_comm]
  have hIci_meas : TauCeti.Probability.discreteLaplaceMeasure 0 q (Set.Ici 0) =
      ENNReal.ofReal (1 / (1 + q)) := by
    rw [hIci_eq, measure_union (Set.disjoint_singleton_left.mpr (by simp))
      MeasurableSet.of_discrete, TauCeti.Probability.discreteLaplaceMeasure_singleton 0 hq0 0,
      discreteLaplaceMeasure_Ioi_zero hq0 hq1, TauCeti.Probability.discreteLaplaceWeightReal_def]
    have h1q : 0 ≤ (1 - q) / (1 + q) := div_nonneg (by linarith) (by linarith)
    have hq1q : 0 ≤ q / (1 + q) := div_nonneg hq0 (by linarith)
    rw [show (0 - 0 : ℤ).natAbs = 0 by rfl, pow_zero, mul_one,
      ← ENNReal.ofReal_add h1q hq1q]
    congr 1
    have hpos : 1 + q ≠ 0 := by linarith
    field_simp; ring
  have hpre : Set.Ici (0 : ℤ) ∩ Int.toNat ⁻¹' ({0} : Set ℕ) = {0} := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [truncatedDiscreteLaplaceNatMeasure_def, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hpre, hIci_meas,
    TauCeti.Probability.discreteLaplaceMeasure_singleton 0 hq0 0,
    TauCeti.Probability.discreteLaplaceWeightReal_def,
    show (0 - 0 : ℤ).natAbs = 0 by rfl, pow_zero, mul_one, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
  have hpos : 1 + q ≠ 0 := by linarith
  field_simp

/-- Exact evaluation of `witnessDiscreteTree` under the `Set.Ici 0`-conditioned law
`truncatedDiscreteLaplaceNatMeasure 0 q` on `ℕ` for $0 \le q < 1$. -/
theorem witnessDiscreteTree_integral_truncatedDiscreteLaplace (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫ x, witnessDiscreteTree.eval x
        ∂(Measure.pi fun _ : Fin 1 ↦ truncatedDiscreteLaplaceNatMeasure 0 q) =
      1 + 2 * q := by
  have := isProbabilityMeasure_truncatedDiscreteLaplaceNatMeasure 0 hq0 hq1 (Or.inl le_rfl)
  rw [witnessDiscreteTree_integral_eq,
    truncatedDiscreteLaplaceNatMeasure_real_singleton_zero hq0 hq1]
  ring

end Papers.arxiv_2103_03716
