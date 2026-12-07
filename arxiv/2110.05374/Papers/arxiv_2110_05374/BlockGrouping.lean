module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MDependent
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2110_05374.Defs

/-!
# Local `m`-Dependence, Block Factors, and Path-Tree Block Grouping

Dependency, block-factor, path-tree block-grouping, and variance-proxy infrastructure for
Section 2.3 of *When Janson meets McDiarmid: Bounded difference inequalities under
graph-dependence* (`arXiv:2110.05374v2`, Rui-Ray Zhang), proved under standard Lean axioms.

## Main declarations

- `IsPrefixSuffixMDependent`, `mDepGraph`, `isPrefixSuffixMDependent_iff_isStrongDependencyGraph`,
  `isPrefixSuffixMDependent_iff_isMDependent`, `IsBlockFactor`,
  `isStrongDependencyGraph_of_isBlockFactor`, `isPrefixSuffixMDependent_of_isBlockFactor`.
- `numBlocks`, `mDepBlock`, `pathGraph_adj_iff_natAbs`, `isTree_pathGraph_of_pos`, `blockVec`,
  `blockEquiv`, `blockMeasurableEquiv`, `blockLipConst`, `mDepVarianceProxy`,
  `mDepVarianceProxy_eq_zero_iff`, `pathGraph_treeVarianceProxy_eq_mDepVarianceProxy`,
  `paulinVarianceProxy`, `mDepVarianceProxy_uniform_le`.

## Source correspondence & errata

Corresponds to `main1.tex` (`arXiv:2110.05374v2`), Section 2.3:
Definition `\label{m-dependence result}` (lines 666--671), block factors (lines 673--680),
block-partition and variance-proxy setup for Corollary `\label{m}` (`\label{m-ie}`,
lines 685--707), Remark 2.10 (lines 709--739), and path-grouping reduction (lines 759--784).
Source discrepancies: When `m ∣ n`, `\label{B}`'s second clause `B_{⌈n/m⌉} := [n] \ ⋃_{j ∈
[⌊n/m⌋]} B_j`
literally yields `B_{n/m} = ∅` (`⌊n/m⌋ = ⌈n/m⌉`); Remark 2.10 (line 732) and lines 767--782
confirm the consecutive size-`m` partition `mDepBlock n m` formalized here.
-/

public section
namespace Papers.arxiv_2110_05374
open MeasureTheory ProbabilityTheory SimpleGraph Function

/-! ### 1. Prefix-Suffix `m`-Dependence, `mDepGraph`, and Three-Way Equivalence -/
section MDependence
variable {n m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- Banded dependency graph `D_{n, m}` on `Fin n` joining distinct indices at distance `≤ m`. -/
def mDepGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ m
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [← Int.natAbs_neg, neg_sub]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency in `mDepGraph n m` is decidable. -/
instance instDecidableRelMDepGraphAdj (n m : ℕ) : DecidableRel (mDepGraph n m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ m))
theorem mDepGraph_def (n m : ℕ) :
    (mDepGraph n m).Adj = fun u v : Fin n ↦ u ≠ v ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ m := by rfl
@[simp, grind =] theorem mDepGraph_adj {u v : Fin n} :
    (mDepGraph n m).Adj u v ↔ u ≠ v ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ m := by rfl
/-- Distinct coordinates `u ≠ v` in `Fin n` are non-adjacent in `mDepGraph n m` iff their index
distance strictly exceeds `m`. -/
theorem not_mDepGraph_adj_iff_of_ne {u v : Fin n} (huv : u ≠ v) :
    ¬ (mDepGraph n m).Adj u v ↔ m < ((u : ℤ) - (v : ℤ)).natAbs := by simp [huv]

private lemma indepFun_prod_left_of_indepFun_pair {γ₁ γ₂ γ₃ : Type*}
    [MeasurableSpace γ₁] [MeasurableSpace γ₂] [MeasurableSpace γ₃] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {U : Ω₀ → γ₁} {V : Ω₀ → γ₂} {W : Ω₀ → γ₃}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hUV : IndepFun U V μ) (hUVW : IndepFun (fun ω ↦ (U ω, V ω)) W μ) :
    IndepFun (fun ω ↦ (U ω, W ω)) V μ := by
  have _ : IsProbabilityMeasure (μ.map U) := ⟨by rw [Measure.map_apply hU .univ]; simp⟩
  have _ : IsProbabilityMeasure (μ.map V) := ⟨by rw [Measure.map_apply hV .univ]; simp⟩
  have _ : IsProbabilityMeasure (μ.map W) := ⟨by rw [Measure.map_apply hW .univ]; simp⟩
  have hmapUV := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hUV
  have hmapUW := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable).mp
    (hUVW.comp measurable_fst measurable_id)
  have hmapUVW : μ.map (fun ω ↦ ((U ω, V ω), W ω)) =
      ((μ.map U).prod (μ.map V)).prod (μ.map W) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk hV).aemeasurable hW.aemeasurable).mp
      hUVW, hmapUV]
  have hrhs : μ.map (fun ω ↦ (U ω, W ω, V ω)) = (μ.map U).prod ((μ.map W).prod (μ.map V)) := by
    calc μ.map (fun ω ↦ (U ω, W ω, V ω))
        = ((μ.map (fun ω ↦ ((U ω, V ω), W ω))).map MeasurableEquiv.prodAssoc).map
            (Prod.map id Prod.swap) := by
          rw [Measure.map_map (measurable_id.prodMap measurable_swap)
            MeasurableEquiv.prodAssoc.measurable, Measure.map_map
            ((measurable_id.prodMap measurable_swap).comp MeasurableEquiv.prodAssoc.measurable)
            ((hU.prodMk hV).prodMk hW)]; rfl
      _ = (μ.map U).prod ((μ.map W).prod (μ.map V)) := by
          rw [hmapUVW, Measure.prodAssoc_prod,
            ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
            Measure.prod_swap]
  rw [indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk hW).aemeasurable hV.aemeasurable, hmapUW,
    ← Measure.map_id (μ := ((μ.map U).prod (μ.map W)).prod (μ.map V)),
    ← MeasurableEquiv.symm_comp_self MeasurableEquiv.prodAssoc,
    ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod, ← hrhs,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hU.prodMk (hW.prodMk hV))]; rfl

section HetMDep
variable {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]

/-- Prefix-suffix `m`-dependence of `X : ∀ i : Fin n, Ω₀ → α i` under `μ`: each `X i` is
measurable and `(X j)_{j ≤ i}` is independent of `(X k)_{i + m < k}` for every `i : Fin n`. -/
def IsPrefixSuffixMDependent (m : ℕ) (X : ∀ i : Fin n, Ω₀ → α i) (μ : Measure Ω₀) : Prop :=
  (∀ i, Measurable (X i)) ∧ ∀ i : Fin n,
    IndepFun (fun ω (j : Finset.univ.filter (· ≤ i)) ↦ X j.1 ω)
      (fun ω (j : Finset.univ.filter (fun k : Fin n ↦ i.1 + m < k.1)) ↦ X j.1 ω) μ
theorem isPrefixSuffixMDependent_def (m : ℕ) (X : ∀ i : Fin n, Ω₀ → α i) (μ : Measure Ω₀) :
    IsPrefixSuffixMDependent m X μ ↔ (∀ i, Measurable (X i)) ∧ ∀ i : Fin n,
      IndepFun (fun ω (j : Finset.univ.filter (· ≤ i)) ↦ X j.1 ω)
        (fun ω (j : Finset.univ.filter (fun k : Fin n ↦ i.1 + m < k.1)) ↦ X j.1 ω) μ := by rfl
@[simp, grind =] theorem isPrefixSuffixMDependent_iff {X : ∀ i : Fin n, Ω₀ → α i}
    {μ : Measure Ω₀} :
    IsPrefixSuffixMDependent m X μ ↔ (∀ i, Measurable (X i)) ∧ ∀ i : Fin n,
      IndepFun (fun ω (j : Finset.univ.filter (· ≤ i)) ↦ X j.1 ω)
        (fun ω (j : Finset.univ.filter (fun k : Fin n ↦ i.1 + m < k.1)) ↦ X j.1 ω) μ := by rfl
/-- Each coordinate random variable of a prefix-suffix `m`-dependent family is measurable. -/
theorem IsPrefixSuffixMDependent.measurable {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀}
    (h : IsPrefixSuffixMDependent m X μ) (i : Fin n) : Measurable (X i) := h.1 i

/-- Strong `(mDepGraph n m)`-dependence implies prefix-suffix `m`-dependence. -/
theorem isPrefixSuffixMDependent_of_isStrongDependencyGraph {X : ∀ i : Fin n, Ω₀ → α i}
    {μ : Measure Ω₀} (h : IsStrongDependencyGraph (mDepGraph n m) X μ) :
    IsPrefixSuffixMDependent m X μ := by
  refine ⟨h.measurable, fun i ↦ h.indepFun_finset (Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_)
    fun a ha b hb ↦ ?_⟩
  · have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2; omega
  · have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
    rw [mDepGraph_adj, not_and_or, not_le]; right; omega

private lemma indepFun_of_sep_max_lt {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (hX : IsPrefixSuffixMDependent m X μ) {A B : Finset (Fin n)}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, m < ((a : ℤ) - (b : ℤ)).natAbs) (hmax : B.max' hB < A.max' hA)
    (ih : ∀ A' B' : Finset (Fin n), (A' ∪ B').card < (A ∪ B).card →
      (∀ a ∈ A', ∀ b ∈ B', m < ((a : ℤ) - (b : ℤ)).natAbs) →
      IndepFun (fun ω (a : A') ↦ X a.1 ω) (fun ω (b : B') ↦ X b.1 ω) μ) :
    IndepFun (fun ω (a : A) ↦ X a.1 ω) (fun ω (b : B) ↦ X b.1 ω) μ := by
  let b₀ := B.max' hB; let A₁ := A.filter (· ≤ b₀); let A₂ := A.filter (b₀ < ·)
  have hcard : (A₁ ∪ B).card < (A ∪ B).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.union_subset_union_left (Finset.filter_subset _ A), fun heq ↦ ?_⟩)
    rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left B (Finset.max'_mem A hA)) with h1 | h2
    · exact not_le_of_gt hmax (Finset.mem_filter.mp h1).2
    · exact not_le_of_gt hmax (Finset.le_max' B _ h2)
  have h_ih := ih A₁ B hcard fun a ha b hb ↦ hsep a (Finset.mem_filter.mp ha).1 b hb
  have hA₂ : ∀ w ∈ A₂, b₀.1 + m < w.1 := fun w hw ↦ by
    have := hsep w (Finset.mem_filter.mp hw).1 b₀ (Finset.max'_mem B hB)
    have : b₀.1 < w.1 := (Finset.mem_filter.mp hw).2; omega
  let res {S T : Finset (Fin n)} (hST : S ⊆ T) (g : ∀ t : T, α t.1) (s : S) : α s.1 :=
    g ⟨s.1, hST s.2⟩
  have hres {S T : Finset (Fin n)} (hST : S ⊆ T) : Measurable (res hST) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hA₁_sub : A₁ ⊆ Finset.univ.filter (· ≤ b₀) :=
    fun _ hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  have hB_sub : B ⊆ Finset.univ.filter (· ≤ b₀) :=
    fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' B v hv⟩
  have h_split : IndepFun (fun ω ↦ (fun u : A₁ ↦ X u.1 ω, fun v : B ↦ X v.1 ω))
      (fun ω (w : A₂) ↦ X w.1 ω) μ :=
    (hX.2 b₀).comp ((hres hA₁_sub).prodMk (hres hB_sub))
      (hres fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₂ w hw⟩)
  have h_comb := indepFun_prod_left_of_indepFun_pair (Measurable.of_eval fun u ↦ hX.1 u.1)
    (Measurable.of_eval fun v ↦ hX.1 v.1) (Measurable.of_eval fun w ↦ hX.1 w.1) h_ih h_split
  let glue : ((∀ u : A₁, α u.1) × (∀ w : A₂, α w.1)) → (∀ a : A, α a.1) := fun p a ↦
    if ha : a.1 ≤ b₀ then p.1 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, ha⟩⟩
    else p.2 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, lt_of_not_ge ha⟩⟩
  have hglue : Measurable glue := Measurable.of_eval fun a ↦ by
    dsimp only [glue]; split_ifs with ha
    · exact (measurable_pi_apply (a := (⟨a.1, _⟩ : A₁))).comp measurable_fst
    · exact (measurable_pi_apply (a := (⟨a.1, _⟩ : A₂))).comp measurable_snd
  exact (h_comb.comp hglue measurable_id).congr
    (Filter.Eventually.of_forall fun _ ↦ funext fun _ ↦ by dsimp [glue]; split_ifs <;> rfl)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Under a probability measure, prefix-suffix `m`-dependence upgrades to strong
`(mDepGraph n m)`-dependence across all disjoint separated index subsets. -/
theorem IsPrefixSuffixMDependent.isStrongDependencyGraph {X : ∀ i : Fin n, Ω₀ → α i}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hX : IsPrefixSuffixMDependent m X μ) :
    IsStrongDependencyGraph (mDepGraph n m) X μ := by
  refine isStrongDependencyGraph_iff.mpr ⟨hX.1, ?_⟩
  suffices hmain : ∀ N : ℕ, ∀ A B : Finset (Fin n), (A ∪ B).card = N →
      (∀ a ∈ A, ∀ b ∈ B, m < ((a : ℤ) - (b : ℤ)).natAbs) →
      IndepFun (fun ω (a : A) ↦ X a.1 ω) (fun ω (b : B) ↦ X b.1 ω) μ by
    intro A B hAB hadj; exact hmain (A ∪ B).card A B rfl fun a ha b hb ↦
      (not_mDepGraph_adj_iff_of_ne fun heq ↦ by
        subst heq; exact Finset.disjoint_left.mp hAB ha hb).mp (hadj a ha b hb)
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A B hN hsep; by_cases hA : A = ∅
    · subst hA; rw [show (fun ω (a : (∅ : Finset (Fin n))) ↦ X a.1 ω) =
        fun _ a ↦ (Finset.notMem_empty _ a.2).elim from
        funext₂ fun _ a ↦ (Finset.notMem_empty _ a.2).elim]; exact indepFun_const_left _ _
    · by_cases hB : B = ∅
      · subst hB; rw [show (fun ω (b : (∅ : Finset (Fin n))) ↦ X b.1 ω) =
          fun _ b ↦ (Finset.notMem_empty _ b.2).elim from
          funext₂ fun _ b ↦ (Finset.notMem_empty _ b.2).elim]; exact indepFun_const_right _ _
      · have hAne := Finset.nonempty_iff_ne_empty.mpr hA
        have hBne := Finset.nonempty_iff_ne_empty.mpr hB
        have hne_max : A.max' hAne ≠ B.max' hBne := fun heq ↦ by
          have hm_lt := hsep _ (Finset.max'_mem A hAne) _ (Finset.max'_mem B hBne)
          rw [heq, sub_self, Int.natAbs_zero] at hm_lt; exact Nat.not_lt_zero m hm_lt
        rcases lt_or_gt_of_ne hne_max with hlt | hgt
        · refine (indepFun_of_sep_max_lt hX hBne hAne ?_ hlt ?_).symm
          · intro b hb a ha; rw [← Int.natAbs_neg, neg_sub]; exact hsep a ha b hb
          · exact fun B' A' hcard hsep' ↦ ih (B' ∪ A').card
              (by rw [← hN, Finset.union_comm A B]; exact hcard) B' A' rfl hsep'
        · exact indepFun_of_sep_max_lt hX hAne hBne hsep hgt fun A' B' hcard hsep' ↦
            ih (A' ∪ B').card (hN ▸ hcard) A' B' rfl hsep'

/-- Equivalence of prefix-suffix `m`-dependence and `(mDepGraph n m)`-dependence. -/
theorem isPrefixSuffixMDependent_iff_isStrongDependencyGraph {X : ∀ i : Fin n, Ω₀ → α i}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] :
    IsPrefixSuffixMDependent m X μ ↔ IsStrongDependencyGraph (mDepGraph n m) X μ :=
  ⟨IsPrefixSuffixMDependent.isStrongDependencyGraph,
    isPrefixSuffixMDependent_of_isStrongDependencyGraph⟩
end HetMDep

/-- For homogeneous codomains, strong `(mDepGraph n m)`-dependence is equivalent to coordinate
measurability together with `ProbabilityTheory.IsMDependent`. -/
theorem isStrongDependencyGraph_mDepGraph_iff_isMDependent {β : Type*} [MeasurableSpace β]
    {X : Fin n → Ω₀ → β} {μ : Measure Ω₀} :
    IsStrongDependencyGraph (mDepGraph n m) X μ ↔
      (∀ i, Measurable (X i)) ∧ IsMDependent μ m X := by
  rw [isStrongDependencyGraph_iff, isMDependent_iff]
  refine and_congr_right fun _ ↦ ⟨fun h A B hsep ↦ h A B ?_ ?_, fun h A B hAB hadj ↦ h A B ?_⟩
  · exact Finset.disjoint_left.mpr fun i hiA hiB ↦ by have := hsep i hiA i hiB; simp at this
  · intro a ha b hb; rw [mDepGraph_adj, not_and_or, not_le]; exact Or.inr (hsep a ha b hb)
  · exact fun a ha b hb ↦ (not_mDepGraph_adj_iff_of_ne fun heq ↦ by
      subst heq; exact Finset.disjoint_left.mp hAB ha hb).mp (hadj a ha b hb)

/-- Equivalence of prefix-suffix `m`-dependence and `ProbabilityTheory.IsMDependent`. -/
theorem isPrefixSuffixMDependent_iff_isMDependent {β : Type*} [MeasurableSpace β]
    {X : Fin n → Ω₀ → β} {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i)) :
    IsPrefixSuffixMDependent m X μ ↔ IsMDependent μ m X := by
  rw [isPrefixSuffixMDependent_iff_isStrongDependencyGraph,
    isStrongDependencyGraph_mDepGraph_iff_isMDependent, and_iff_right hX]
end MDependence

/-! ### 2. `k`-Block Factors are `(k - 1)`-Dependent -/
section BlockFactors
variable {n k : ℕ} {Ω₀ β : Type*} [MeasurableSpace β] {α : Fin n → Type*}
  [∀ i, MeasurableSpace (α i)]

/-- `X` is a **`k`-block factor** of `Y : ℤ → Ω₀ → β` if `X i ω = g i (r ↦ Y (i + r) ω)` for
measurable maps `g i : (Fin k → β) → α i`. -/
def IsBlockFactor (k : ℕ) (Y : ℤ → Ω₀ → β) (X : ∀ i : Fin n, Ω₀ → α i) : Prop :=
  ∃ g : ∀ i : Fin n, (Fin k → β) → α i,
    (∀ i, Measurable (g i)) ∧ ∀ i ω, X i ω = g i (fun r : Fin k ↦ Y ((i : ℤ) + (r : ℤ)) ω)
theorem isBlockFactor_def (k : ℕ) (Y : ℤ → Ω₀ → β) (X : ∀ i : Fin n, Ω₀ → α i) :
    IsBlockFactor k Y X ↔ ∃ g : ∀ i : Fin n, (Fin k → β) → α i, (∀ i, Measurable (g i)) ∧
      ∀ i ω, X i ω = g i (fun r : Fin k ↦ Y ((i : ℤ) + (r : ℤ)) ω) := by rfl
@[simp, grind =] theorem isBlockFactor_iff {Y : ℤ → Ω₀ → β} {X : ∀ i : Fin n, Ω₀ → α i} :
    IsBlockFactor k Y X ↔ ∃ g : ∀ i : Fin n, (Fin k → β) → α i, (∀ i, Measurable (g i)) ∧
      ∀ i ω, X i ω = g i (fun r : Fin k ↦ Y ((i : ℤ) + (r : ℤ)) ω) := by rfl

/-- Every `k`-block factor (`1 ≤ k`) of mutually independent variables admits `mDepGraph n (k - 1)`
as a strong dependency graph. -/
theorem isStrongDependencyGraph_of_isBlockFactor [MeasurableSpace Ω₀] {Y : ℤ → Ω₀ → β}
    {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀} (hk : 1 ≤ k) (hY_meas : ∀ z, Measurable (Y z))
    (hY_indep : iIndepFun Y μ) (hbf : IsBlockFactor k Y X) :
    IsStrongDependencyGraph (mDepGraph n (k - 1)) X μ := by
  rcases hbf with ⟨g, hg_meas, hgX⟩
  let S : Fin n → Finset ℤ := fun i ↦ Finset.univ.image (fun r : Fin k ↦ (i : ℤ) + (r : ℤ))
  let φ : ∀ i : Fin n, (∀ z : S i, β) → α i := fun i w ↦
    g i (fun r : Fin k ↦ w ⟨(i : ℤ) + (r : ℤ), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
  refine isStrongDependencyGraph_blockFactor hY_meas hY_indep S φ
    (fun i ↦ (hg_meas i).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
    hgX (mDepGraph n (k - 1)) fun u v huv hndisj ↦ ?_
  rcases Finset.not_disjoint_iff.mp hndisj with ⟨z, hzu, hzv⟩
  rcases Finset.mem_image.mp hzu with ⟨r₁, _, hr₁⟩
  rcases Finset.mem_image.mp hzv with ⟨r₂, _, hr₂⟩
  have := r₁.2; have := r₂.2; exact ⟨huv, by omega⟩

/-- Every `k`-block factor (`1 ≤ k`) of mutually independent variables is `(k - 1)`-dependent. -/
theorem isPrefixSuffixMDependent_of_isBlockFactor [MeasurableSpace Ω₀] {Y : ℤ → Ω₀ → β}
    {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀} (hk : 1 ≤ k) (hY_meas : ∀ z, Measurable (Y z))
    (hY_indep : iIndepFun Y μ) (hbf : IsBlockFactor k Y X) :
    IsPrefixSuffixMDependent (k - 1) X μ :=
  isPrefixSuffixMDependent_of_isStrongDependencyGraph
    (isStrongDependencyGraph_of_isBlockFactor hk hY_meas hY_indep hbf)
end BlockFactors

/-! ### 3. Consecutive Block Partition, Path Tree Reduction, and Variance Proxies -/
section BlockPartitionAndPath
variable {n m : ℕ}

/-- Number of consecutive size-`m` blocks covering `Fin n`, equal to `⌈n / m⌉` when `0 < m`. -/
def numBlocks (n m : ℕ) : ℕ := (n + m - 1) / m
theorem numBlocks_def (n m : ℕ) : numBlocks n m = (n + m - 1) / m := by rfl
/-- When `0 < n` and `0 < m`, the block count `numBlocks n m` is strictly positive. -/
theorem numBlocks_pos (hn : 0 < n) (hm : 0 < m) : 0 < numBlocks n m := Nat.div_pos (by omega) hm
/-- For `0 < m`, `numBlocks n m` blocks of length `m` cover at least `n` coordinates. -/
theorem le_numBlocks_mul (hm : 0 < m) : n ≤ numBlocks n m * m := by
  rw [numBlocks_def]; have := Nat.div_add_mod (n + m - 1) m; have := Nat.mod_lt (n + m - 1) hm
  have : m * ((n + m - 1) / m) = (n + m - 1) / m * m := Nat.mul_comm _ _; omega
/-- When `m ∣ n`, the block count `numBlocks n m` equals `n / m`. -/
theorem numBlocks_eq_div_of_dvd (hdvd : m ∣ n) : numBlocks n m = n / m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rcases zero_dvd_iff.mp hdvd with rfl; simp [numBlocks_def]
  · rcases hdvd with ⟨q, rfl⟩; have hm_pos := Nat.pos_of_ne_zero hm
    rw [numBlocks_def, show m * q + m - 1 = m * q + (m - 1) by omega, Nat.mul_add_div hm_pos,
      Nat.div_eq_of_lt (by omega : m - 1 < m), Nat.add_zero, Nat.mul_div_right q hm_pos]
/-- When `0 < m` and `¬ m ∣ n`, the block count `numBlocks n m` equals `n / m + 1`. -/
theorem numBlocks_eq_div_add_one_of_not_dvd (hm : 0 < m) (hndvd : ¬ m ∣ n) :
    numBlocks n m = n / m + 1 := by
  have hmod_ne : n % m ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt := Nat.mod_lt n hm; have := Nat.div_add_mod n m; have := Nat.mul_add_one m (n / m)
  rw [numBlocks_def, show n + m - 1 = m * (n / m + 1) + (n % m - 1) by omega,
    Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : n % m - 1 < m), Nat.add_zero]

/-- The `j`-th consecutive `m`-block `B_j = {k ∈ Fin n | j * m ≤ k < (j + 1) * m}`. -/
def mDepBlock (n m : ℕ) (j : Fin (numBlocks n m)) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ j.1 * m ≤ k.1 ∧ k.1 < (j.1 + 1) * m
theorem mDepBlock_def (n m : ℕ) (j : Fin (numBlocks n m)) :
    mDepBlock n m j = Finset.univ.filter fun k : Fin n ↦ j.1 * m ≤ k.1 ∧ k.1 < (j.1 + 1) * m := by
  rfl
@[simp, grind =] theorem mem_mDepBlock {j : Fin (numBlocks n m)} {k : Fin n} :
    k ∈ mDepBlock n m j ↔ j.1 * m ≤ k.1 ∧ k.1 < (j.1 + 1) * m := by simp [mDepBlock_def]

/-- Block index `⌊k / m⌋` containing coordinate `k : Fin n` when `0 < m`. -/
def blockIndex (hm : 0 < m) (k : Fin n) : Fin (numBlocks n m) :=
  ⟨k.1 / m, Nat.div_lt_of_lt_mul (by
    have := le_numBlocks_mul (n := n) hm
    have : m * numBlocks n m = numBlocks n m * m := Nat.mul_comm _ _; omega)⟩
private lemma blockIndex_val (hm : 0 < m) (k : Fin n) : (blockIndex hm k).1 = k.1 / m := rfl
/-- Every coordinate `k : Fin n` lies in its assigned block `mDepBlock n m (blockIndex hm k)`. -/
theorem mem_mDepBlock_blockIndex (hm : 0 < m) (k : Fin n) :
    k ∈ mDepBlock n m (blockIndex hm k) := by
  rw [mem_mDepBlock, blockIndex_val]; have := Nat.div_add_mod k.1 m; have := Nat.mod_lt k.1 hm
  have : k.1 / m * m = m * (k.1 / m) := Nat.mul_comm _ _
  have : (k.1 / m + 1) * m = m * (k.1 / m) + m := by ring
  omega
/-- For `0 < m`, coordinate `k` belongs to `mDepBlock n m j` iff `j = blockIndex hm k`. -/
theorem mem_mDepBlock_iff_eq_blockIndex (hm : 0 < m) {j : Fin (numBlocks n m)} {k : Fin n} :
    k ∈ mDepBlock n m j ↔ j = blockIndex hm k :=
  ⟨fun hk ↦ Fin.ext ((Nat.div_eq_of_lt_le (mem_mDepBlock.mp hk).1 (mem_mDepBlock.mp hk).2).symm),
    fun h ↦ h ▸ mem_mDepBlock_blockIndex hm k⟩
private lemma mul_lt_of_fin_numBlocks (hm : 0 < m) (j : Fin (numBlocks n m)) : j.1 * m < n := by
  have hmul : (j.1 + 1) * m ≤ (n + m - 1) / m * m := Nat.mul_le_mul_right m j.2
  have hdiv : (n + m - 1) / m * m ≤ n + m - 1 :=
    Nat.mul_comm _ _ ▸ Nat.mul_div_le (n + m - 1) m
  have := Nat.add_one_mul j.1 m; omega
/-- For `0 < m`, every block `mDepBlock n m j` (`j : Fin (numBlocks n m)`) is nonempty. -/
theorem mDepBlock_nonempty (hm : 0 < m) (j : Fin (numBlocks n m)) : (mDepBlock n m j).Nonempty :=
  ⟨⟨j.1 * m, mul_lt_of_fin_numBlocks hm j⟩, (mem_mDepBlock (n := n) (m := m) (j := j)).mpr
    ⟨le_rfl, by dsimp; have := Nat.add_one_mul j.1 m; omega⟩⟩

private lemma card_mDepBlock_eq (n m : ℕ) (j : Fin (numBlocks n m)) :
    (mDepBlock n m j).card = min n ((j.1 + 1) * m) - j.1 * m := by
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, show (mDepBlock n m j).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico (j.1 * m) (min n ((j.1 + 1) * m)) from by
    ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_mDepBlock, Finset.mem_Ico,
      lt_min_iff]
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ ⟨hk.1, k.2, hk.2⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨x, h2⟩, ⟨h1, h3⟩, rfl⟩⟩, Nat.card_Ico]
private lemma card_mDepBlock_le (n m : ℕ) (j : Fin (numBlocks n m)) :
    (mDepBlock n m j).card ≤ m := by
  rw [card_mDepBlock_eq]; have := Nat.add_one_mul j.1 m; omega
private lemma card_mDepBlock_of_mul_le {j : Fin (numBlocks n m)} (hj : (j.1 + 1) * m ≤ n) :
    (mDepBlock n m j).card = m := by
  rw [card_mDepBlock_eq]; have := Nat.add_one_mul j.1 m; omega
/-- Every non-final block (`j + 1 < numBlocks n m`) has cardinality `m`. -/
theorem card_mDepBlock_of_add_one_lt {j : Fin (numBlocks n m)} (hj : j.1 + 1 < numBlocks n m) :
    (mDepBlock n m j).card = m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have h0 : j.1 < 0 := by simpa [numBlocks_def] using j.2
    omega
  · exact card_mDepBlock_of_mul_le
      (mul_lt_of_fin_numBlocks (Nat.pos_of_ne_zero hm0) ⟨j.1 + 1, hj⟩).le
/-- When `m ∣ n` and `0 < m`, every block `mDepBlock n m j` has exact cardinality `m`. -/
theorem card_mDepBlock_of_dvd (_hm : 0 < m) (hdvd : m ∣ n) (j : Fin (numBlocks n m)) :
    (mDepBlock n m j).card = m :=
  card_mDepBlock_of_mul_le <|
    (Nat.mul_le_mul_right m (show j.1 < n / m from numBlocks_eq_div_of_dvd hdvd ▸ j.2)).trans_eq
      (Nat.div_mul_cancel hdvd)
/-- Distinct blocks `mDepBlock n m i` and `mDepBlock n m j` are disjoint. -/
theorem pairwise_disjoint_mDepBlock (n m : ℕ) : Pairwise (Disjoint on mDepBlock n m) := by
  intro i j hij; refine Finset.disjoint_left.mpr fun k hki hkj ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · have h0 : i.1 < 0 := by simpa [numBlocks_def] using i.2
    omega
  · have hm := Nat.pos_of_ne_zero hm0
    exact hij (((mem_mDepBlock_iff_eq_blockIndex hm).mp hki).trans
      ((mem_mDepBlock_iff_eq_blockIndex hm).mp hkj).symm)
/-- For `0 < m`, the blocks `mDepBlock n m j` cover `Finset.univ : Finset (Fin n)`. -/
theorem biUnion_mDepBlock (hm : 0 < m) : Finset.univ.biUnion (mDepBlock n m) = Finset.univ := by
  ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨blockIndex hm k, mem_mDepBlock_blockIndex hm k⟩
/-- For `0 < n` and `0 < m`, the last block equals the complement of the union of all preceding
blocks. -/
theorem mDepBlock_last_eq_sdiff (hn : 0 < n) (hm : 0 < m) :
    mDepBlock n m ⟨numBlocks n m - 1, Nat.sub_one_lt_of_lt (numBlocks_pos hn hm)⟩ =
      Finset.univ \
        (Finset.univ.filter (fun j : Fin (numBlocks n m) ↦ j.1 < numBlocks n m - 1)).biUnion
          (mDepBlock n m) := by
  have hpos := numBlocks_pos hn hm; ext k
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and,
    not_exists, not_and, mem_mDepBlock_iff_eq_blockIndex hm]
  refine ⟨fun h j hj_lt hj_eq ↦ ?_, fun h ↦ Fin.ext ?_⟩
  · have hval := congrArg Fin.val (h.trans hj_eq.symm); dsimp at hval; omega
  · dsimp; have hlt := (blockIndex hm k).2
    by_contra hne; exact h (blockIndex hm k) (by omega) rfl

/-- Left endpoint `i` in `Fin K` of path edge `i : Fin (K - 1)`. -/
def pathEdgeFst {K : ℕ} (i : Fin (K - 1)) : Fin K := ⟨i.1, by omega⟩
/-- Right endpoint `i + 1` in `Fin K` of path edge `i : Fin (K - 1)`. -/
def pathEdgeSnd {K : ℕ} (i : Fin (K - 1)) : Fin K := ⟨i.1 + 1, by omega⟩
@[simp] theorem val_pathEdgeFst {K : ℕ} (i : Fin (K - 1)) : (pathEdgeFst i).1 = i.1 := by rfl
@[simp] theorem val_pathEdgeSnd {K : ℕ} (i : Fin (K - 1)) : (pathEdgeSnd i).1 = i.1 + 1 := by rfl
/-- Vertices `u, v : Fin K` are adjacent in `pathGraph K` iff `|u - v| = 1`. -/
theorem pathGraph_adj_iff_natAbs {K : ℕ} {u v : Fin K} :
    (pathGraph K).Adj u v ↔ ((u : ℤ) - (v : ℤ)).natAbs = 1 := by rw [pathGraph_adj]; omega
/-- For `0 < K`, the path graph `pathGraph K` is a tree. -/
theorem isTree_pathGraph_of_pos {K : ℕ} (hK : 0 < K) : (pathGraph K).IsTree :=
  isTree_pathGraph.mpr hK.ne'
/-- Reindexes a symmetric edge sum over `(pathGraph K).edgeFinset` as a sum over `Fin (K - 1)`. -/
theorem sum_edgeFinset_pathGraph {K : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Fin K → Fin K → M) (hF : ∀ u v, F u v = F v u) :
    ∑ e ∈ (pathGraph K).edgeFinset, Sym2.lift ⟨F, hF⟩ e =
      ∑ i : Fin (K - 1), F (pathEdgeFst i) (pathEdgeSnd i) := by
  let emb : Fin (K - 1) ↪ Sym2 (Fin K) :=
    ⟨fun i ↦ s(pathEdgeFst i, pathEdgeSnd i), fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
        simp at h1v h2v; omega⟩
  have hedge : (pathGraph K).edgeFinset = Finset.univ.map emb := by
    ext ⟨u, v⟩; simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_map,
      Finset.mem_univ, true_and, emb]
    refine ⟨fun h ↦ ?_, fun ⟨_, hi⟩ ↦ ?_⟩
    · rcases h with h1 | h2
      · exact ⟨⟨u.1, by have := v.2; omega⟩,
          Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext (by simp [h1])⟩)⟩
      · exact ⟨⟨v.1, by have := u.2; omega⟩,
          Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext (by simp [h2])⟩)⟩
    · rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rw [hedge, Finset.sum_map]; rfl

/-- Block-grouped random vector `(X k)_{k ∈ mDepBlock n m j}` for `j : Fin (numBlocks n m)`. -/
def blockVec (n m : ℕ) {Ω₀ : Type*} {α : Fin n → Type*} (X : ∀ i : Fin n, Ω₀ → α i)
    (j : Fin (numBlocks n m)) (ω : Ω₀) (k : mDepBlock n m j) : α k.1 := X k.1 ω
theorem blockVec_def (n m : ℕ) {Ω₀ : Type*} {α : Fin n → Type*} (X : ∀ i : Fin n, Ω₀ → α i) :
    blockVec n m X = fun j ω (k : mDepBlock n m j) ↦ X k.1 ω := by rfl
@[simp, grind =] theorem blockVec_apply {Ω₀ : Type*} {α : Fin n → Type*}
    (X : ∀ i : Fin n, Ω₀ → α i) (j : Fin (numBlocks n m)) (ω : Ω₀) (k : mDepBlock n m j) :
    blockVec n m X j ω k = X k.1 ω := by rfl

/-- Coordinate reassembly equivalence flattening block tuples into `∀ k : Fin n, α k`. -/
def blockEquiv (n m : ℕ) (hm : 0 < m) {α : Fin n → Type*} :
    (∀ j : Fin (numBlocks n m), ∀ k : mDepBlock n m j, α k.1) ≃ (∀ k : Fin n, α k) where
  toFun y k := y (blockIndex hm k) ⟨k, mem_mDepBlock_blockIndex hm k⟩
  invFun x j k := x k.1
  left_inv y := by funext j ⟨k, hk⟩; cases ((mem_mDepBlock_iff_eq_blockIndex hm).mp hk).symm; rfl
  right_inv _ := funext fun _ ↦ rfl
@[simp, grind =] theorem blockEquiv_apply (hm : 0 < m) {α : Fin n → Type*}
    (y : ∀ j : Fin (numBlocks n m), ∀ k : mDepBlock n m j, α k.1) (k : Fin n) :
    blockEquiv n m hm y k = y (blockIndex hm k) ⟨k, mem_mDepBlock_blockIndex hm k⟩ := by rfl
@[simp, grind =] theorem blockEquiv_symm_apply (hm : 0 < m) {α : Fin n → Type*}
    (x : ∀ k : Fin n, α k) (j : Fin (numBlocks n m)) (k : mDepBlock n m j) :
    (blockEquiv n m hm).symm x j k = x k.1 := by rfl
/-- Applying `blockEquiv n m hm` to the block-grouped vector `blockVec n m X · ω` recovers the
original sample tuple `X · ω`. -/
theorem blockEquiv_blockVec (hm : 0 < m) {Ω₀ : Type*} {α : Fin n → Type*}
    (X : ∀ i : Fin n, Ω₀ → α i) (ω : Ω₀) :
    blockEquiv n m hm (fun j ↦ blockVec n m X j ω) = fun k ↦ X k ω := by rfl

/-- Measurable coordinate reassembly equivalence between block-grouped and flat product spaces. -/
def blockMeasurableEquiv (n m : ℕ) (hm : 0 < m) {α : Fin n → Type*} [∀ k, MeasurableSpace (α k)] :
    (∀ j : Fin (numBlocks n m), ∀ k : mDepBlock n m j, α k.1) ≃ᵐ (∀ k : Fin n, α k) where
  toEquiv := blockEquiv n m hm
  measurable_toFun := Measurable.of_eval fun k ↦
    (measurable_pi_apply (a := (⟨k, mem_mDepBlock_blockIndex hm k⟩ :
      mDepBlock n m (blockIndex hm k)))).comp (measurable_pi_apply (blockIndex hm k))
  measurable_invFun :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun k ↦ measurable_pi_apply k.1
/-- The coordinate reassembly equivalence `blockEquiv n m hm` is measurable. -/
theorem measurable_blockEquiv (hm : 0 < m) {α : Fin n → Type*} [∀ k, MeasurableSpace (α k)] :
    Measurable (blockEquiv n m hm (α := α)) := (blockMeasurableEquiv n m hm).measurable_toFun

/-- Grouping an `(mDepGraph n m)`-dependent vector into `m`-blocks (`0 < m`) yields a
`(pathGraph (numBlocks n m))`-dependent random vector. -/
theorem isStrongDependencyGraph_pathGraph_blockVec (hm : 0 < m) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i : Fin n, Ω₀ → α i} {μ : Measure Ω₀}
    (hX : IsStrongDependencyGraph (mDepGraph n m) X μ) :
    IsStrongDependencyGraph (pathGraph (numBlocks n m)) (blockVec n m X) μ := by
  refine isStrongDependencyGraph_iff.mpr
    ⟨fun j ↦ Measurable.of_eval fun k ↦ hX.measurable k.1, fun A B hAB hadj ↦ ?_⟩
  let SA := A.biUnion (mDepBlock n m); let SB := B.biUnion (mDepBlock n m)
  have hdisj : Disjoint SA SB := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    rcases Finset.mem_biUnion.mp hkA with ⟨u, hu, hku⟩
    rcases Finset.mem_biUnion.mp hkB with ⟨v, hv, hkv⟩
    exact Finset.disjoint_left.mp hAB hu ((((mem_mDepBlock_iff_eq_blockIndex hm).mp hku).trans
      ((mem_mDepBlock_iff_eq_blockIndex hm).mp hkv).symm) ▸ hv)
  have hsep {u v a b : ℕ} (huv : u + 2 ≤ v) (ha : a < (u + 1) * m) (hb : v * m ≤ b) :
      m < ((a : ℤ) - (b : ℤ)).natAbs := by
    have := Nat.mul_le_mul_right m huv; have : (u + 2) * m = (u + 1) * m + m := by ring
    omega
  have hnotadj : ∀ a ∈ SA, ∀ b ∈ SB, ¬ (mDepGraph n m).Adj a b := fun a ha b hb ↦ by
    rcases Finset.mem_biUnion.mp ha with ⟨u, hu, hau⟩
    rcases Finset.mem_biUnion.mp hb with ⟨v, hv, hbv⟩
    have huv_ne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hAB hu (heq ▸ hv)
    have huv_nadj : u.1 + 1 ≠ v.1 ∧ v.1 + 1 ≠ u.1 := by
      simpa only [pathGraph_adj, not_or] using hadj u hu v hv
    have hau' := mem_mDepBlock.mp hau; have hbv' := mem_mDepBlock.mp hbv
    rw [mDepGraph_adj, not_and_or, not_le]; right
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv_ne) with hlt | hgt
    · exact hsep (by omega) hau'.2 hbv'.1
    · rw [← Int.natAbs_neg, neg_sub]; exact hsep (by omega) hbv'.2 hau'.1
  exact (hX.indepFun_finset hdisj hnotadj).comp
    (show Measurable (fun (g : ∀ a : SA, α a.1) (u : A) (k : mDepBlock n m u.1) ↦
        g ⟨k.1, Finset.mem_biUnion.mpr ⟨u.1, u.2, k.2⟩⟩) from
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (show Measurable (fun (g : ∀ b : SB, α b.1) (v : B) (k : mDepBlock n m v.1) ↦
        g ⟨k.1, Finset.mem_biUnion.mpr ⟨v.1, v.2, k.2⟩⟩) from
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _)

/-- Block-aggregated Hamming Lipschitz weight `c̃_j = ∑_{k ∈ B_j} c_k`. -/
def blockLipConst (n m : ℕ) (c : Fin n → ℝ) (j : Fin (numBlocks n m)) : ℝ :=
  ∑ k ∈ mDepBlock n m j, c k
theorem blockLipConst_def (n m : ℕ) (c : Fin n → ℝ) :
    blockLipConst n m c = fun j ↦ ∑ k ∈ mDepBlock n m j, c k := by rfl
@[simp, grind =] theorem blockLipConst_apply (n m : ℕ) (c : Fin n → ℝ) (j : Fin (numBlocks n m)) :
    blockLipConst n m c j = ∑ k ∈ mDepBlock n m j, c k := by rfl

/-- Composing a Hamming `c`-Lipschitz function with `blockEquiv n m hm` yields a Hamming
`(blockLipConst n m c)`-Lipschitz function on the block product space. -/
theorem IsHammingLipschitz.comp_blockEquiv (hm : 0 < m) {α : Fin n → Type*}
    {f : (∀ k : Fin n, α k) → ℝ} {c : Fin n → ℝ} (hf : IsHammingLipschitz f c) :
    IsHammingLipschitz (f ∘ blockEquiv n m hm) (blockLipConst n m c) := by
  rw [isHammingLipschitz_def]
  refine ⟨fun j ↦ Finset.sum_nonneg fun k _ ↦ hf.nonneg k, fun y y' S hyy' ↦ ?_⟩
  have hagree : ∀ k ∉ S.biUnion (mDepBlock n m),
      blockEquiv n m hm y k = blockEquiv n m hm y' k := fun k hk ↦ by
    simp only [blockEquiv_apply, hyy' (blockIndex hm k) fun hjS ↦
      hk (Finset.mem_biUnion.mpr ⟨blockIndex hm k, hjS, mem_mDepBlock_blockIndex hm k⟩)]
  exact (hf.abs_sub_le hagree).trans_eq
    (by rw [Finset.sum_biUnion (fun _ _ _ _ hij ↦ pairwise_disjoint_mDepBlock n m hij)]; rfl)

/-- Block-grouped variance proxy for `m`-dependent concentration:
`∑_{i < ⌈n/m⌉ - 1} (∑_{k ∈ B_i ∪ B_{i+1}} c_k)^2 + min_i (∑_{k ∈ B_i} c_k)^2`. -/
def mDepVarianceProxy (n m : ℕ) (c : Fin n → ℝ) : ℝ :=
  (∑ i : Fin (numBlocks n m - 1),
    (∑ k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c k) ^ 2) +
  if h : 0 < numBlocks n m then
    (Finset.univ : Finset (Fin (numBlocks n m))).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (fun i ↦ (∑ k ∈ mDepBlock n m i, c k) ^ 2) else 0
theorem mDepVarianceProxy_def (n m : ℕ) (c : Fin n → ℝ) :
    mDepVarianceProxy n m c = (∑ i : Fin (numBlocks n m - 1),
      (∑ k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c k) ^ 2) +
      if h : 0 < numBlocks n m then
        (Finset.univ : Finset (Fin (numBlocks n m))).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
          (fun i ↦ (∑ k ∈ mDepBlock n m i, c k) ^ 2) else 0 := by rfl
/-- Simplifies `mDepVarianceProxy n m c` when `0 < n` and `0 < m` by discharging positivity of
`numBlocks n m`. -/
theorem mDepVarianceProxy_eq_of_pos (hn : 0 < n) (hm : 0 < m) (c : Fin n → ℝ) :
    mDepVarianceProxy n m c = (∑ i : Fin (numBlocks n m - 1),
      (∑ k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c k) ^ 2) +
      (Finset.univ : Finset (Fin (numBlocks n m))).inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, numBlocks_pos hn hm⟩⟩)
        (fun i ↦ (∑ k ∈ mDepBlock n m i, c k) ^ 2) := by
  simp [mDepVarianceProxy_def, numBlocks_pos hn hm]

private lemma sInf_range_sq_eq_inf'_sq {K : ℕ} (hK : 0 < K) (g : Fin K → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (sInf (Set.range g)) ^ 2 = (Finset.univ : Finset (Fin K)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun i ↦ (g i) ^ 2) := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) g
  have hsInf : sInf (Set.range g) = g i₀ :=
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact hg i⟩ ⟨i₀, rfl⟩)
      (le_csInf (Set.range_nonempty g)
        (by rintro _ ⟨i, rfl⟩; exact hi₀ ▸ Finset.inf'_le g (Finset.mem_univ i)))
  rw [hsInf]; exact le_antisymm
    (Finset.le_inf' _ _ fun i _ ↦ pow_le_pow_left₀ (hg i₀)
      (hi₀ ▸ Finset.inf'_le g (Finset.mem_univ i)) 2)
    (Finset.inf'_le (fun i ↦ (g i) ^ 2) (Finset.mem_univ i₀))

/-- Exact algebraic identity between the tree variance proxy on `SimpleGraph.pathGraph` with
block Lipschitz weights `blockLipConst n m c` and `mDepVarianceProxy n m c`. -/
theorem pathGraph_treeVarianceProxy_eq_mDepVarianceProxy (hn : 0 < n) (hm : 0 < m)
    {c : Fin n → ℝ} (hc : ∀ k, 0 ≤ c k) :
    (sInf (Set.range (blockLipConst n m c))) ^ 2 +
      ∑ e ∈ (pathGraph (numBlocks n m)).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (blockLipConst n m c u + blockLipConst n m c v) ^ 2,
          fun u v ↦ by dsimp only; rw [add_comm]⟩ e = mDepVarianceProxy n m c := by
  rw [mDepVarianceProxy_eq_of_pos hn hm, sInf_range_sq_eq_inf'_sq (numBlocks_pos hn hm)
    (blockLipConst n m c) (fun _ ↦ Finset.sum_nonneg fun k _ ↦ hc k),
    sum_edgeFinset_pathGraph, add_comm]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : pathEdgeFst i ≠ pathEdgeSnd i := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [blockLipConst_apply, blockLipConst_apply,
    ← Finset.sum_union (pairwise_disjoint_mDepBlock n m hne)]

/-- Paulin's unminimized block variance proxy, using the last block instead of the minimum. -/
def paulinVarianceProxy (n m : ℕ) (c : Fin n → ℝ) : ℝ :=
  (∑ i : Fin (numBlocks n m - 1),
    (∑ k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c k) ^ 2) +
  if h : 0 < numBlocks n m then
    (∑ k ∈ mDepBlock n m ⟨numBlocks n m - 1, Nat.sub_one_lt_of_lt h⟩, c k) ^ 2 else 0
theorem paulinVarianceProxy_def (n m : ℕ) (c : Fin n → ℝ) :
    paulinVarianceProxy n m c = (∑ i : Fin (numBlocks n m - 1),
      (∑ k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c k) ^ 2) +
      if h : 0 < numBlocks n m then
        (∑ k ∈ mDepBlock n m ⟨numBlocks n m - 1, Nat.sub_one_lt_of_lt h⟩, c k) ^ 2
      else 0 := by rfl
/-- The minimized variance proxy `mDepVarianceProxy n m c` is bounded above by
`paulinVarianceProxy n m c`. -/
theorem mDepVarianceProxy_le_paulin (n m : ℕ) (c : Fin n → ℝ) :
    mDepVarianceProxy n m c ≤ paulinVarianceProxy n m c := by
  rw [mDepVarianceProxy_def, paulinVarianceProxy_def]; refine add_le_add le_rfl ?_
  by_cases h : 0 < numBlocks n m
  · simp only [h, ↓reduceDIte]
    let jLast : Fin (numBlocks n m) := ⟨numBlocks n m - 1, Nat.sub_one_lt_of_lt h⟩
    rw [Subsingleton.elim (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) ⟨jLast, Finset.mem_univ jLast⟩]
    exact Finset.inf'_le (fun i : Fin (numBlocks n m) ↦ (∑ k ∈ mDepBlock n m i, c k) ^ 2)
      (Finset.mem_univ jLast)
  · simp only [h, ↓reduceDIte, le_rfl]

/-- Closed-form evaluation of `mDepVarianceProxy n m` for constant weights `c₀` when `m ∣ n`. -/
theorem mDepVarianceProxy_uniform_of_dvd (hn : 0 < n) (hm : 0 < m) (hdvd : m ∣ n) (c₀ : ℝ) :
    mDepVarianceProxy n m (fun _ ↦ c₀) =
      (2 * (m : ℝ) * c₀) ^ 2 * ((n / m - 1 : ℕ) : ℝ) + ((m : ℝ) * c₀) ^ 2 := by
  have hK := numBlocks_eq_div_of_dvd hdvd; rw [mDepVarianceProxy_eq_of_pos hn hm]
  have hsum : (∑ i : Fin (numBlocks n m - 1),
      (∑ _k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c₀) ^ 2) =
        (2 * (m : ℝ) * c₀) ^ 2 * ((n / m - 1 : ℕ) : ℝ) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (numBlocks n m - 1))),
        (∑ _k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c₀) ^ 2 =
          (2 * (m : ℝ) * c₀) ^ 2 := fun i _ ↦ by
      have hne : pathEdgeFst i ≠ pathEdgeSnd i := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      rw [Finset.sum_const, nsmul_eq_mul,
        Finset.card_union_of_disjoint (pairwise_disjoint_mDepBlock n m hne),
        card_mDepBlock_of_dvd hm hdvd, card_mDepBlock_of_dvd hm hdvd]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hK]; ring
  have hconst : ∀ i : Fin (numBlocks n m),
      (∑ _k ∈ mDepBlock n m i, c₀) ^ 2 = ((m : ℝ) * c₀) ^ 2 := fun i ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, card_mDepBlock_of_dvd hm hdvd]
  rw [hsum]; congr 1; simp only [hconst]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0, numBlocks_pos hn hm⟩))
    (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)

/-- Global uniform bound `mDepVarianceProxy n m (fun _ ↦ c₀) ≤ 4 * m * n * c₀ ^ 2`. -/
theorem mDepVarianceProxy_uniform_le (n m : ℕ) (c₀ : ℝ) :
    mDepVarianceProxy n m (fun _ ↦ c₀) ≤ 4 * (m : ℝ) * (n : ℝ) * c₀ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hK : numBlocks 0 m = 0 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [numBlocks_def]
      · rw [numBlocks_def, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega : m - 1 < m)
    simp [mDepVarianceProxy_def, hK]
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [mDepVarianceProxy_def, numBlocks_def]
    · have hn := Nat.pos_of_ne_zero hn0; have hm := Nat.pos_of_ne_zero hm0
      have hpos := numBlocks_pos hn hm; let K := numBlocks n m
      let lastIdx : Fin K := ⟨K - 1, Nat.sub_one_lt_of_lt hpos⟩
      let r := (mDepBlock n m lastIdx).card; have hr_le : r ≤ m := card_mDepBlock_le n m lastIdx
      have hn_eq : n = (K - 1) * m + r := by
        have hr : r = min n ((K - 1 + 1) * m) - (K - 1) * m := card_mDepBlock_eq n m lastIdx
        rw [Nat.sub_add_cancel hpos, min_eq_left (le_numBlocks_mul hm)] at hr
        have h2 : (K - 1) * m < n := mul_lt_of_fin_numBlocks hm lastIdx
        omega
      refine (mDepVarianceProxy_le_paulin n m (fun _ ↦ c₀)).trans ?_
      rw [paulinVarianceProxy_def]; simp only [hpos, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul]
      have hedge_le : (∑ i : Fin (K - 1),
          (((mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i)).card : ℝ) *
            c₀) ^ 2) ≤ ((K - 1 : ℕ) : ℝ) * ((2 * (m : ℝ)) ^ 2 * c₀ ^ 2) := by
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        have hcard2 : ((mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i)).card : ℝ) ≤
            2 * m := by
          exact_mod_cast (Finset.card_union_le _ _).trans ((Nat.add_le_add
            (card_mDepBlock_le n m _) (card_mDepBlock_le n m _)).trans_eq (Nat.two_mul m).symm)
        exact (mul_pow _ c₀ 2).trans_le (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard2 2) (sq_nonneg c₀))
      have hcoef : ((K - 1 : ℕ) : ℝ) * (2 * m) ^ 2 + r ^ 2 ≤
          4 * m * (((K - 1 : ℕ) : ℝ) * m + r) := by
        nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_le : (r : ℝ) ≤ m)
          (Nat.cast_nonneg r)]
      rw [show (n : ℝ) = ((K - 1 : ℕ) : ℝ) * m + r by exact_mod_cast hn_eq]
      linarith [hedge_le, mul_le_mul_of_nonneg_right hcoef (sq_nonneg c₀),
        show ((r : ℝ) * c₀) ^ 2 = r ^ 2 * c₀ ^ 2 by ring]
/-- For `0 < n`, `0 < m`, and nonnegative weights `c`, the variance proxy `mDepVarianceProxy n m c`
vanishes if and only if `c` is identically zero. -/
theorem mDepVarianceProxy_eq_zero_iff (hn : 0 < n) (hm : 0 < m) {c : Fin n → ℝ}
    (hc : ∀ k, 0 ≤ c k) : mDepVarianceProxy n m c = 0 ↔ ∀ k, c k = 0 := by
  have hK := numBlocks_pos hn hm
  have hne : (Finset.univ : Finset (Fin (numBlocks n m))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  refine ⟨fun h0 k ↦ ?_, fun hc0 ↦ ?_⟩
  · rw [mDepVarianceProxy_eq_of_pos hn hm] at h0
    have hS0 : 0 ≤ ∑ i : Fin (numBlocks n m - 1),
        (∑ x ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hM0 : 0 ≤ Finset.univ.inf' hne (fun i ↦ (∑ x ∈ mDepBlock n m i, c x) ^ 2) :=
      Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _
    let j := blockIndex hm k
    have hkj : k ∈ mDepBlock n m j := mem_mDepBlock_blockIndex hm k
    by_cases hK1 : numBlocks n m = 1
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne
        (fun i ↦ (∑ x ∈ mDepBlock n m i, c x) ^ 2)
      have hji₀ : j = i₀ := Fin.ext (by omega)
      have hsq0 : (∑ x ∈ mDepBlock n m j, c x) ^ 2 = 0 := by rw [hji₀, ← hi₀]; linarith
      exact le_antisymm ((Finset.single_le_sum (fun x _ ↦ hc x) hkj).trans_eq
        (sq_eq_zero_iff.mp hsq0)) (hc k)
    · have hS_eq0 : ∑ i : Fin (numBlocks n m - 1),
          (∑ x ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c x) ^ 2 = 0 := by
        linarith
      have hedge0 (i : Fin (numBlocks n m - 1)) :
          ∑ x ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i), c x = 0 :=
        sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hS_eq0
          i (Finset.mem_univ i)
      by_cases hj : j.1 < numBlocks n m - 1
      · let i : Fin (numBlocks n m - 1) := ⟨j.1, hj⟩
        have hmem : k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i) :=
          Finset.mem_union_left _ (show k ∈ mDepBlock n m j from hkj)
        exact le_antisymm ((Finset.single_le_sum (fun x _ ↦ hc x) hmem).trans_eq (hedge0 i)) (hc k)
      · let i : Fin (numBlocks n m - 1) := ⟨numBlocks n m - 2, by omega⟩
        have hsnd : pathEdgeSnd i = j := Fin.ext (by have := j.2; dsimp [pathEdgeSnd, i]; omega)
        have hmem : k ∈ mDepBlock n m (pathEdgeFst i) ∪ mDepBlock n m (pathEdgeSnd i) :=
          Finset.mem_union_right _ (hsnd.symm ▸ hkj)
        exact le_antisymm ((Finset.single_le_sum (fun x _ ↦ hc x) hmem).trans_eq (hedge0 i)) (hc k)
  · rw [mDepVarianceProxy_eq_of_pos hn hm]
    have hinf0 : Finset.univ.inf' hne (fun _ : Fin (numBlocks n m) ↦ (0 : ℝ)) = 0 :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0, hK⟩)) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
    simp [hc0, hinf0]
end BlockPartitionAndPath

end Papers.arxiv_2110_05374
