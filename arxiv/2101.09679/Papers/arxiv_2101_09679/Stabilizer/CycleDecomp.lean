module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Ahmed Elkelesh, Moustafa
   Ebada, Sebastian Cammerer, Stephan ten Brink, "On the Automorphism Group of Polar Codes",
   arXiv:2101.09679 (v1), https://arxiv.org/abs/2101.09679. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Papers.arxiv_2101_09679.MonomialCode

import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation

/-!
# Support Intervals, Cycle-Component Decomposition, and Interval Symmetric Subgroups

This module formalizes the permutation-interval primitives from Section III of Geiselhart et al.,
*On the Automorphism Group of Polar Codes* (`arXiv:2101.09679v3`):

* Permutation support extrema `permMin`, `permMax` (`\label{eq:minmax}`) and support interval
  `permInterval`.
* Interval disjointness `IsIntervalDisjoint` and interlocked permutations `IsInterlocked`.
* The interval-disjoint cycle-component decomposition `intervalDisjointDecomp` ($T(\pi)$),
  obtained by merging interlocked cycles in `π.cycleFactorsFinset`, together with its pairwise
  interval-disjointness and non-commutative product reconstruction.
* The interval symmetric subgroup `intervalPermSubgroup Ω'` of permutations fixing all `i ∉ Ω'`
  and its generation by transpositions and adjacent transpositions.

## Main declarations

* `Papers.«arxiv-2101.09679».support_nonempty_of_ne_one`,
  `Papers.«arxiv-2101.09679».permMin`, `Papers.«arxiv-2101.09679».permMax`,
  `Papers.«arxiv-2101.09679».permInterval`.
* `Papers.«arxiv-2101.09679».IsIntervalDisjoint`, `Papers.«arxiv-2101.09679».IsInterlocked`.
* `Papers.«arxiv-2101.09679».intervalDisjointDecomp`,
  `Papers.«arxiv-2101.09679».intervalDisjointDecomp_pairwise_intervalDisjoint`,
  `Papers.«arxiv-2101.09679».noncommProd_intervalDisjointDecomp`.
* `Papers.«arxiv-2101.09679».intervalPermSubgroup`,
  `Papers.«arxiv-2101.09679».intervalPermSubgroup_le_of_swap_mem`,
  `Papers.«arxiv-2101.09679».intervalPermSubgroup_Icc_le_of_adj_swap_mem`.

## Source correspondence

* `PolarAutomorphisms.tex` (Section III, `\label{eq:minmax}`).

## Formalization notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2101_09679

/-! ### 1. Permutation support extrema and intervals -/

section SupportIntervals

/-- Non-emptiness of `π.support` whenever `π ≠ 1`. -/
theorem support_nonempty_of_ne_one {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ≠ 1) :
    π.support.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (by rwa [ne_eq, Equiv.Perm.support_eq_empty_iff])

/-- The smallest variable index `i : Fin n` not fixed by a non-trivial permutation `π ≠ 1`
(`\label{eq:minmax}`). -/
def permMin {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) : Fin n :=
  π.support.min' (support_nonempty_of_ne_one hπ)

/-- Definitional formula for `permMin`. -/
theorem permMin_def {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    permMin π hπ = π.support.min' (support_nonempty_of_ne_one hπ) :=
  rfl

/-- The largest variable index `i : Fin n` not fixed by a non-trivial permutation `π ≠ 1`
(`\label{eq:minmax}`). -/
def permMax {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) : Fin n :=
  π.support.max' (support_nonempty_of_ne_one hπ)

/-- Definitional formula for `permMax`. -/
theorem permMax_def {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    permMax π hπ = π.support.max' (support_nonempty_of_ne_one hπ) :=
  rfl

theorem permMin_mem_support {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    permMin π hπ ∈ π.support :=
  Finset.min'_mem _ _

theorem permMax_mem_support {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    permMax π hπ ∈ π.support :=
  Finset.max'_mem _ _

theorem permMin_le {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ≠ 1) {i : Fin n}
    (hi : i ∈ π.support) : permMin π hπ ≤ i :=
  Finset.min'_le _ _ hi

theorem le_permMax {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ≠ 1) {i : Fin n}
    (hi : i ∈ π.support) : i ≤ permMax π hπ :=
  Finset.le_max' _ _ hi

theorem permMin_le_permMax {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    permMin π hπ ≤ permMax π hπ :=
  permMin_le hπ (permMax_mem_support π hπ)

/-- The closed interval `[permMin π, permMax π]` spanned by the support of `π` when `π ≠ 1`,
and `∅` when `π = 1`. -/
def permInterval {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  if hπ : π ≠ 1 then Finset.Icc (permMin π hπ) (permMax π hπ) else ∅

/-- Explicit formula for `permInterval π` when `π ≠ 1`. -/
theorem permInterval_of_ne_one {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ≠ 1) :
    permInterval π = Finset.Icc (permMin π hπ) (permMax π hπ) := by
  simp [permInterval, hπ]

/-- The support interval of the identity permutation is empty. -/
@[simp]
theorem permInterval_one (n : ℕ) : permInterval (1 : Equiv.Perm (Fin n)) = ∅ := by
  simp [permInterval]

@[simp]
theorem permInterval_eq_empty_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permInterval π = ∅ ↔ π = 1 := by
  by_cases hπ : π = 1
  · simp [hπ]
  · rw [permInterval_of_ne_one hπ]
    simp only [hπ, iff_false]
    exact Finset.Nonempty.ne_empty ⟨permMin π hπ,
      Finset.mem_Icc.mpr ⟨le_rfl, permMin_le_permMax π hπ⟩⟩

theorem permInterval_nonempty_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permInterval π).Nonempty ↔ π ≠ 1 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, permInterval_eq_empty_iff]

theorem permMin_mem_permInterval {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    permMin π hπ ∈ permInterval π := by
  rw [permInterval_of_ne_one hπ, Finset.mem_Icc]
  exact ⟨le_rfl, permMin_le_permMax π hπ⟩

theorem permMax_mem_permInterval {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    permMax π hπ ∈ permInterval π := by
  rw [permInterval_of_ne_one hπ, Finset.mem_Icc]
  exact ⟨permMin_le_permMax π hπ, le_rfl⟩

theorem support_subset_permInterval {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.support ⊆ permInterval π := by
  by_cases hπ : π = 1
  · simp [hπ]
  · rw [permInterval_of_ne_one hπ]
    intro i hi
    exact Finset.mem_Icc.mpr ⟨permMin_le hπ hi, le_permMax hπ hi⟩

theorem mem_permInterval_of_apply_ne {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : π i ≠ i) : i ∈ permInterval π :=
  support_subset_permInterval π (Equiv.Perm.mem_support.mpr hi)

theorem apply_eq_self_of_notMem_permInterval {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i ∉ permInterval π) : π i = i := by
  by_contra hne
  exact hi (mem_permInterval_of_apply_ne hne)

@[simp]
theorem permInterval_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permInterval π⁻¹ = permInterval π := by
  by_cases hπ : π = 1
  · simp [hπ]
  · have hinv : π⁻¹ ≠ 1 := inv_ne_one.mpr hπ
    rw [permInterval_of_ne_one hinv, permInterval_of_ne_one hπ]
    have hmin : permMin π⁻¹ hinv = permMin π hπ := by
      simp [permMin_def, Equiv.Perm.support_inv]
    have hmax : permMax π⁻¹ hinv = permMax π hπ := by
      simp [permMax_def, Equiv.Perm.support_inv]
    rw [hmin, hmax]

theorem permInterval_swap {n : ℕ} {a b : Fin n} (hab : a < b) :
    permInterval (Equiv.swap a b) = Finset.Icc a b := by
  have hne : a ≠ b := ne_of_lt hab
  have hswap : Equiv.swap a b ≠ 1 := by
    intro h
    have := DFunLike.congr_fun h a
    simp at this
    exact hne this.symm
  have hsupp : (Equiv.swap a b).support = {a, b} := Equiv.Perm.support_swap hne
  rw [permInterval_of_ne_one hswap]
  have hmin : permMin (Equiv.swap a b) hswap = a := by
    apply le_antisymm
    · exact permMin_le hswap (hsupp ▸ Finset.mem_insert_self a {b})
    · have hm := permMin_mem_support (Equiv.swap a b) hswap
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · rw [h]
      · rw [h]; exact le_of_lt hab
  have hmax : permMax (Equiv.swap a b) hswap = b := by
    apply le_antisymm
    · have hm := permMax_mem_support (Equiv.swap a b) hswap
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · rw [h]; exact le_of_lt hab
      · rw [h]
    · exact le_permMax hswap (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  rw [hmin, hmax]

/-- Two permutations `π₁` and `π₂` are *interval disjoint* when their support intervals
`permInterval π₁` and `permInterval π₂` are disjoint (`\label{eq:minmax}`). -/
def IsIntervalDisjoint {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) : Prop :=
  Disjoint (permInterval π₁) (permInterval π₂)

/-- Definitional formula for `IsIntervalDisjoint`. -/
theorem isIntervalDisjoint_def {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    IsIntervalDisjoint π₁ π₂ ↔ Disjoint (permInterval π₁) (permInterval π₂) :=
  Iff.rfl

theorem IsIntervalDisjoint.symm {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : IsIntervalDisjoint π₁ π₂) : IsIntervalDisjoint π₂ π₁ :=
  Disjoint.symm h

theorem IsIntervalDisjoint.commute {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : IsIntervalDisjoint π₁ π₂) : Commute π₁ π₂ :=
  (Equiv.Perm.disjoint_iff_disjoint_support.mpr
    (h.mono (support_subset_permInterval π₁) (support_subset_permInterval π₂))).commute

/-- Two permutations `π₁` and `π₂` are *interlocked* when they are not interval disjoint and do
not share support elements. -/
def IsInterlocked {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) : Prop :=
  ¬IsIntervalDisjoint π₁ π₂ ∧ Disjoint π₁.support π₂.support

/-- Definitional formula for `IsInterlocked`. -/
theorem isInterlocked_def {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    IsInterlocked π₁ π₂ ↔ ¬IsIntervalDisjoint π₁ π₂ ∧ Disjoint π₁.support π₂.support :=
  Iff.rfl

end SupportIntervals

/-! ### 2. Interval-disjoint cycle-component decomposition -/

section CycleComponentDecomposition

/-- Overlap relation between cycle factors of `π`. -/
def cycleOverlapRel {n : ℕ} (π σ₁ σ₂ : Equiv.Perm (Fin n)) : Prop :=
  σ₁ ∈ π.cycleFactorsFinset ∧ σ₂ ∈ π.cycleFactorsFinset ∧ ¬IsIntervalDisjoint σ₁ σ₂

private lemma cycleOverlapRel_symm {n : ℕ} {π σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : cycleOverlapRel π σ₁ σ₂) : cycleOverlapRel π σ₂ σ₁ :=
  ⟨h.2.1, h.1, fun hdisj ↦ h.2.2 hdisj.symm⟩

/-- Equivalence relation generated by interval overlap among cycle factors of `π`. -/
def cycleOverlapEqv {n : ℕ} (π σ₁ σ₂ : Equiv.Perm (Fin n)) : Prop :=
  Relation.ReflTransGen (cycleOverlapRel π) σ₁ σ₂

private lemma cycleOverlapEqv_refl {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    cycleOverlapEqv π σ σ :=
  Relation.ReflTransGen.refl

private lemma cycleOverlapEqv_trans {n : ℕ} {π σ₁ σ₂ σ₃ : Equiv.Perm (Fin n)}
    (h₁ : cycleOverlapEqv π σ₁ σ₂) (h₂ : cycleOverlapEqv π σ₂ σ₃) :
    cycleOverlapEqv π σ₁ σ₃ :=
  Relation.ReflTransGen.trans h₁ h₂

private lemma cycleOverlapEqv_symm {n : ℕ} {π σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : cycleOverlapEqv π σ₁ σ₂) : cycleOverlapEqv π σ₂ σ₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (cycleOverlapRel_symm hbc)) ih

/-- Connected cycle component of `σ` in `π.cycleFactorsFinset` under interval overlap. -/
noncomputable def cycleComponent {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact π.cycleFactorsFinset.filter fun τ ↦ cycleOverlapEqv π σ τ

theorem cycleComponent_subset_cycleFactorsFinset {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    cycleComponent π σ ⊆ π.cycleFactorsFinset := by
  classical
  exact Finset.filter_subset _ _

theorem mem_cycleComponent_iff {n : ℕ} {π σ τ : Equiv.Perm (Fin n)} :
    τ ∈ cycleComponent π σ ↔ τ ∈ π.cycleFactorsFinset ∧ cycleOverlapEqv π σ τ := by
  classical
  simp [cycleComponent]

private lemma cycleComponent_eq_iff {n : ℕ} {π σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : σ₁ ∈ π.cycleFactorsFinset) :
    cycleComponent π σ₁ = cycleComponent π σ₂ ↔ cycleOverlapEqv π σ₁ σ₂ := by
  constructor
  · intro heq
    have hmem : σ₁ ∈ cycleComponent π σ₂ :=
      heq ▸ mem_cycleComponent_iff.mpr ⟨h₁, cycleOverlapEqv_refl π σ₁⟩
    exact cycleOverlapEqv_symm (mem_cycleComponent_iff.mp hmem).2
  · intro heqv
    ext τ
    simp only [mem_cycleComponent_iff]
    exact ⟨fun ⟨hτ, h1τ⟩ ↦ ⟨hτ, cycleOverlapEqv_trans (cycleOverlapEqv_symm heqv) h1τ⟩,
      fun ⟨hτ, h2τ⟩ ↦ ⟨hτ, cycleOverlapEqv_trans heqv h2τ⟩⟩

/-- Set of overlap-connected cycle components of `π`. -/
noncomputable def cycleComponentsFinset {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (Finset (Equiv.Perm (Fin n))) := by
  classical
  exact π.cycleFactorsFinset.image (cycleComponent π)

private lemma cycleComponentsFinset_pairwise_disjoint {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (cycleComponentsFinset π : Set (Finset (Equiv.Perm (Fin n)))).Pairwise Disjoint := by
  classical
  intro E₁ hE₁ E₂ hE₂ hne
  rcases Finset.mem_image.mp hE₁ with ⟨σ₁, hσ₁, rfl⟩
  rcases Finset.mem_image.mp hE₂ with ⟨σ₂, hσ₂, rfl⟩
  rw [Finset.disjoint_left]
  intro τ hτ₁ hτ₂
  rcases mem_cycleComponent_iff.mp hτ₁ with ⟨_, heqv₁⟩
  rcases mem_cycleComponent_iff.mp hτ₂ with ⟨_, heqv₂⟩
  exact hne ((cycleComponent_eq_iff hσ₁).mpr
    (cycleOverlapEqv_trans heqv₁ (cycleOverlapEqv_symm heqv₂)))

private lemma biUnion_cycleComponentsFinset {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (cycleComponentsFinset π).biUnion id = π.cycleFactorsFinset := by
  classical
  ext τ
  simp only [Finset.mem_biUnion, id_eq, cycleComponentsFinset, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨σ, _, rfl⟩, hτ⟩
    exact (mem_cycleComponent_iff.mp hτ).1
  · intro hτ
    exact ⟨cycleComponent π τ, ⟨τ, hτ, rfl⟩,
      mem_cycleComponent_iff.mpr ⟨hτ, cycleOverlapEqv_refl π τ⟩⟩

/-- Pairwise commutativity of any subset of `π.cycleFactorsFinset`. -/
theorem subset_cycleFactorsFinset_pairwise_commute {n : ℕ} {π : Equiv.Perm (Fin n)}
    {E : Finset (Equiv.Perm (Fin n))} (hE : E ⊆ π.cycleFactorsFinset) :
    (E : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
  (Equiv.Perm.cycleFactorsFinset_mem_commute π).mono hE

/-- Product of a subset `E ⊆ π.cycleFactorsFinset` of disjoint cycles of `π`. -/
def prodCycleSubset {n : ℕ} {π : Equiv.Perm (Fin n)}
    (E : Finset (Equiv.Perm (Fin n))) (hE : E ⊆ π.cycleFactorsFinset) :
    Equiv.Perm (Fin n) :=
  E.noncommProd id (subset_cycleFactorsFinset_pairwise_commute hE)

/-- Definitional formula for `prodCycleSubset`. -/
theorem prodCycleSubset_def {n : ℕ} {π : Equiv.Perm (Fin n)}
    (E : Finset (Equiv.Perm (Fin n))) (hE : E ⊆ π.cycleFactorsFinset) :
    prodCycleSubset E hE = E.noncommProd id (subset_cycleFactorsFinset_pairwise_commute hE) :=
  rfl

private lemma cycleFactorsFinset_prodCycleSubset {n : ℕ} {π : Equiv.Perm (Fin n)}
    {E : Finset (Equiv.Perm (Fin n))} (hE : E ⊆ π.cycleFactorsFinset) :
    (prodCycleSubset E hE).cycleFactorsFinset = E := by
  rw [Equiv.Perm.cycleFactorsFinset_eq_finset]
  refine ⟨fun σ hσ ↦ (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hE hσ)).1,
    (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π).mono hE, rfl⟩

private lemma prodCycleSubset_ne_one {n : ℕ} {π : Equiv.Perm (Fin n)}
    {E : Finset (Equiv.Perm (Fin n))} (hE : E ⊆ π.cycleFactorsFinset) (hne : E.Nonempty) :
    prodCycleSubset E hE ≠ 1 := by
  intro h1
  have hcf := cycleFactorsFinset_prodCycleSubset hE
  rw [h1, Equiv.Perm.cycleFactorsFinset_one] at hcf
  exact hne.ne_empty hcf.symm

private lemma support_prodCycleSubset {n : ℕ} {π : Equiv.Perm (Fin n)}
    {E : Finset (Equiv.Perm (Fin n))} (hE : E ⊆ π.cycleFactorsFinset) :
    (prodCycleSubset E hE).support = E.biUnion Equiv.Perm.support := by
  ext x
  rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset,
    cycleFactorsFinset_prodCycleSubset hE, Finset.mem_biUnion]

/-- The support interval of a connected cycle component equals the union of the support intervals
of its constituent cycles. -/
theorem permInterval_prodCycleComponent {n : ℕ} {π σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ π.cycleFactorsFinset) :
    permInterval (prodCycleSubset (cycleComponent π σ)
      (cycleComponent_subset_cycleFactorsFinset π σ)) =
      (cycleComponent π σ).biUnion permInterval := by
  classical
  let E := cycleComponent π σ
  have hE : E ⊆ π.cycleFactorsFinset := cycleComponent_subset_cycleFactorsFinset π σ
  have hE_ne : E.Nonempty := ⟨σ, mem_cycleComponent_iff.mpr ⟨hσ, cycleOverlapEqv_refl π σ⟩⟩
  let ρ := prodCycleSubset E hE
  have hρ : ρ ≠ 1 := prodCycleSubset_ne_one hE hE_ne
  have hsupp : ρ.support = E.biUnion Equiv.Perm.support := support_prodCycleSubset hE
  apply Finset.Subset.antisymm
  · intro x hx
    rw [permInterval_of_ne_one hρ, Finset.mem_Icc] at hx
    rcases hx with ⟨hmin_x, hx_max⟩
    have hmin_mem : permMin ρ hρ ∈ E.biUnion Equiv.Perm.support := hsupp ▸ permMin_mem_support ρ hρ
    have hmax_mem : permMax ρ hρ ∈ E.biUnion Equiv.Perm.support := hsupp ▸ permMax_mem_support ρ hρ
    rcases Finset.mem_biUnion.mp hmin_mem with ⟨τ_min, hτ_min, hmin_supp⟩
    rcases Finset.mem_biUnion.mp hmax_mem with ⟨τ_max, hτ_max, hmax_supp⟩
    have hτ_min_ne : τ_min ≠ 1 := by
      intro h1
      rw [h1, Equiv.Perm.support_one] at hmin_supp
      simp at hmin_supp
    have hτ_max_ne : τ_max ≠ 1 := by
      intro h1
      rw [h1, Equiv.Perm.support_one] at hmax_supp
      simp at hmax_supp
    have ha_le_x : permMin τ_min hτ_min_ne ≤ x :=
      (permMin_le hτ_min_ne hmin_supp).trans hmin_x
    have hx_le_b : x ≤ permMax τ_max hτ_max_ne :=
      hx_max.trans (le_permMax hτ_max_ne hmax_supp)
    by_contra hx_notMem
    simp only [Finset.mem_biUnion, not_exists, not_and] at hx_notMem
    let E_lt := E.filter fun τ ↦ ∀ y ∈ permInterval τ, y < x
    have h_lt_nonempty : E_lt.Nonempty := by
      refine ⟨τ_min, Finset.mem_filter.mpr ⟨hτ_min, fun y hy ↦ ?_⟩⟩
      rw [permInterval_of_ne_one hτ_min_ne, Finset.mem_Icc] at hy
      have hnot : x ∉ permInterval τ_min := hx_notMem τ_min hτ_min
      rw [permInterval_of_ne_one hτ_min_ne, Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact absurd (lt_of_le_of_lt ha_le_x hlt) (lt_irrefl _)
      · exact lt_of_le_of_lt hy.2 hgt
    have h_gt_not : τ_max ∉ E_lt := by
      intro hmem
      have hlt := (Finset.mem_filter.mp hmem).2 (permMax τ_max hτ_max_ne)
        (permMax_mem_permInterval τ_max hτ_max_ne)
      exact not_lt.mpr hx_le_b hlt
    have hclosed : ∀ {α₁ α₂ : Equiv.Perm (Fin n)}, α₁ ∈ E_lt → α₂ ∈ E →
        cycleOverlapRel π α₁ α₂ → α₂ ∈ E_lt := by
      intro α₁ α₂ hα₁ hα₂ hov
      have hov' := hov.2.2
      rw [isIntervalDisjoint_def, Finset.not_disjoint_iff] at hov'
      rcases hov' with ⟨z, hz₁, hz₂⟩
      have hzx : z < x := (Finset.mem_filter.mp hα₁).2 z hz₁
      have hα₂_ne : α₂ ≠ 1 := (permInterval_nonempty_iff α₂).mp ⟨z, hz₂⟩
      refine Finset.mem_filter.mpr ⟨hα₂, fun y hy ↦ ?_⟩
      rw [permInterval_of_ne_one hα₂_ne, Finset.mem_Icc] at hy hz₂
      have hnot : x ∉ permInterval α₂ := hx_notMem α₂ hα₂
      rw [permInterval_of_ne_one hα₂_ne, Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact absurd (hz₂.1.trans (le_of_lt hzx)) (not_le.mpr hlt)
      · exact lt_of_le_of_lt hy.2 hgt
    have hstep : ∀ {α₁ α₂ : Equiv.Perm (Fin n)},
        Relation.ReflTransGen (cycleOverlapRel π) α₁ α₂ →
        α₁ ∈ E_lt → α₂ ∈ E → α₂ ∈ E_lt := by
      intro α₁ α₂ hrt
      induction hrt with
      | refl => intro h1 _; exact h1
      | @tail b c _ hbc ih =>
        intro h1 hc
        have hb_mem : b ∈ E := mem_cycleComponent_iff.mpr
          ⟨hbc.1,
            cycleOverlapEqv_trans (mem_cycleComponent_iff.mp hc).2
              (cycleOverlapEqv_symm (Relation.ReflTransGen.single hbc))⟩
        exact hclosed (ih h1 hb_mem) hc hbc
    rcases h_lt_nonempty with ⟨α₀, hα₀⟩
    have heqv₀ : cycleOverlapEqv π α₀ τ_max :=
      cycleOverlapEqv_trans (cycleOverlapEqv_symm (mem_cycleComponent_iff.mp
        (Finset.mem_filter.mp hα₀).1).2) (mem_cycleComponent_iff.mp hτ_max).2
    exact h_gt_not (hstep heqv₀ hα₀ hτ_max)
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨τ, hτ, hxτ⟩
    have hτ_ne : τ ≠ 1 := (permInterval_nonempty_iff τ).mp ⟨x, hxτ⟩
    rw [permInterval_of_ne_one hτ_ne, Finset.mem_Icc] at hxτ
    rw [permInterval_of_ne_one hρ, Finset.mem_Icc]
    have hmin_supp : permMin τ hτ_ne ∈ ρ.support := by
      rw [hsupp]
      exact Finset.mem_biUnion.mpr ⟨τ, hτ, permMin_mem_support τ hτ_ne⟩
    have hmax_supp : permMax τ hτ_ne ∈ ρ.support := by
      rw [hsupp]
      exact Finset.mem_biUnion.mpr ⟨τ, hτ, permMax_mem_support τ hτ_ne⟩
    exact ⟨(permMin_le hρ hmin_supp).trans hxτ.1, hxτ.2.trans (le_permMax hρ hmax_supp)⟩

/-- The *interval-disjoint decomposition* `T(π)` of `π : Equiv.Perm (Fin n)`, obtained by
merging all interlocked cycles in `π.cycleFactorsFinset` into pairwise interval-disjoint
sub-permutations (`\label{eq:minmax}`). -/
noncomputable def intervalDisjointDecomp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact π.cycleFactorsFinset.image fun σ ↦
    prodCycleSubset (cycleComponent π σ) (cycleComponent_subset_cycleFactorsFinset π σ)

/-- The interval-disjoint decomposition of the identity permutation is empty. -/
@[simp]
theorem intervalDisjointDecomp_one (n : ℕ) :
    intervalDisjointDecomp (1 : Equiv.Perm (Fin n)) = ∅ := by
  classical
  simp [intervalDisjointDecomp]

theorem mem_intervalDisjointDecomp_iff {n : ℕ} {π ρ : Equiv.Perm (Fin n)} :
    ρ ∈ intervalDisjointDecomp π ↔
      ∃ σ ∈ π.cycleFactorsFinset,
        ρ = prodCycleSubset (cycleComponent π σ)
          (cycleComponent_subset_cycleFactorsFinset π σ) := by
  classical
  simp [intervalDisjointDecomp, eq_comm]

theorem mem_intervalDisjointDecomp_ne_one {n : ℕ} {π ρ : Equiv.Perm (Fin n)}
    (hρ : ρ ∈ intervalDisjointDecomp π) : ρ ≠ 1 := by
  classical
  rcases mem_intervalDisjointDecomp_iff.mp hρ with ⟨σ, hσ, rfl⟩
  exact prodCycleSubset_ne_one _ ⟨σ, mem_cycleComponent_iff.mpr ⟨hσ, cycleOverlapEqv_refl π σ⟩⟩

theorem cycleFactorsFinset_subset_of_mem_intervalDisjointDecomp {n : ℕ}
    {π ρ : Equiv.Perm (Fin n)} (hρ : ρ ∈ intervalDisjointDecomp π) :
    ρ.cycleFactorsFinset ⊆ π.cycleFactorsFinset := by
  classical
  rcases mem_intervalDisjointDecomp_iff.mp hρ with ⟨σ, _, rfl⟩
  rw [cycleFactorsFinset_prodCycleSubset]
  exact cycleComponent_subset_cycleFactorsFinset π σ

theorem biUnion_cycleFactorsFinset_intervalDisjointDecomp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (intervalDisjointDecomp π).biUnion Equiv.Perm.cycleFactorsFinset = π.cycleFactorsFinset := by
  classical
  ext τ
  simp only [Finset.mem_biUnion, mem_intervalDisjointDecomp_iff]
  constructor
  · rintro ⟨_, ⟨σ, _, rfl⟩, hτ⟩
    rw [cycleFactorsFinset_prodCycleSubset] at hτ
    exact (mem_cycleComponent_iff.mp hτ).1
  · intro hτ
    refine ⟨prodCycleSubset (cycleComponent π τ)
      (cycleComponent_subset_cycleFactorsFinset π τ), ⟨τ, hτ, rfl⟩, ?_⟩
    rw [cycleFactorsFinset_prodCycleSubset]
    exact mem_cycleComponent_iff.mpr ⟨hτ, cycleOverlapEqv_refl π τ⟩

theorem biUnion_permInterval_intervalDisjointDecomp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (intervalDisjointDecomp π).biUnion permInterval =
      π.cycleFactorsFinset.biUnion permInterval := by
  classical
  ext x
  simp only [Finset.mem_biUnion, mem_intervalDisjointDecomp_iff]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hx⟩
    rw [permInterval_prodCycleComponent hσ, Finset.mem_biUnion] at hx
    rcases hx with ⟨τ, hτ, hxτ⟩
    exact ⟨τ, (mem_cycleComponent_iff.mp hτ).1, hxτ⟩
  · rintro ⟨τ, hτ, hxτ⟩
    refine ⟨prodCycleSubset (cycleComponent π τ)
      (cycleComponent_subset_cycleFactorsFinset π τ), ⟨τ, hτ, rfl⟩, ?_⟩
    rw [permInterval_prodCycleComponent hτ, Finset.mem_biUnion]
    exact ⟨τ, mem_cycleComponent_iff.mpr ⟨hτ, cycleOverlapEqv_refl π τ⟩, hxτ⟩

/-- Distinct components in `intervalDisjointDecomp π` are pairwise interval-disjoint. -/
theorem intervalDisjointDecomp_pairwise_intervalDisjoint {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ ρ₁ ∈ intervalDisjointDecomp π, ∀ ρ₂ ∈ intervalDisjointDecomp π,
      ρ₁ ≠ ρ₂ → IsIntervalDisjoint ρ₁ ρ₂ := by
  classical
  intro ρ₁ hρ₁ ρ₂ hρ₂ hne
  rcases mem_intervalDisjointDecomp_iff.mp hρ₁ with ⟨σ₁, hσ₁, rfl⟩
  rcases mem_intervalDisjointDecomp_iff.mp hρ₂ with ⟨σ₂, hσ₂, rfl⟩
  rw [isIntervalDisjoint_def, permInterval_prodCycleComponent hσ₁,
    permInterval_prodCycleComponent hσ₂, Finset.disjoint_biUnion_left]
  intro τ₁ hτ₁
  rw [Finset.disjoint_biUnion_right]
  intro τ₂ hτ₂
  by_contra hnot
  have hrel : cycleOverlapRel π τ₁ τ₂ :=
    ⟨(mem_cycleComponent_iff.mp hτ₁).1, (mem_cycleComponent_iff.mp hτ₂).1, hnot⟩
  have heqv : cycleOverlapEqv π σ₁ σ₂ :=
    cycleOverlapEqv_trans (mem_cycleComponent_iff.mp hτ₁).2
      (cycleOverlapEqv_trans (Relation.ReflTransGen.single hrel)
        (cycleOverlapEqv_symm (mem_cycleComponent_iff.mp hτ₂).2))
  have hcomp : cycleComponent π σ₁ = cycleComponent π σ₂ :=
    (cycleComponent_eq_iff hσ₁).mpr heqv
  apply hne
  simp only [prodCycleSubset, hcomp]

/-- Distinct components in `intervalDisjointDecomp π` pairwise commute. -/
theorem intervalDisjointDecomp_pairwise_commute {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (intervalDisjointDecomp π : Set (Equiv.Perm (Fin n))).Pairwise Commute := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hne
  exact (intervalDisjointDecomp_pairwise_intervalDisjoint π ρ₁ hρ₁ ρ₂ hρ₂ hne).commute

/-- Reconstructing `π` as the non-commutative product of its interval-disjoint cycle components
`intervalDisjointDecomp π`. -/
theorem noncommProd_intervalDisjointDecomp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (intervalDisjointDecomp π).noncommProd id (intervalDisjointDecomp_pairwise_commute π) = π := by
  classical
  let f : Finset (Equiv.Perm (Fin n)) → Equiv.Perm (Fin n) := fun E ↦
    (E ∩ π.cycleFactorsFinset).noncommProd id
      (subset_cycleFactorsFinset_pairwise_commute Finset.inter_subset_right)
  have hf_eq : ∀ {E : Finset (Equiv.Perm (Fin n))} (hE : E ⊆ π.cycleFactorsFinset),
      f E = prodCycleSubset E hE := by
    intro E hE
    rw [prodCycleSubset]
    exact Finset.noncommProd_congr (Finset.inter_eq_left.mpr hE) (fun _ _ ↦ rfl) _
  have himg_eq : intervalDisjointDecomp π = (cycleComponentsFinset π).image f := by
    ext ρ
    simp only [mem_intervalDisjointDecomp_iff, cycleComponentsFinset, Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨cycleComponent π σ, ⟨σ, hσ, rfl⟩,
        hf_eq (cycleComponent_subset_cycleFactorsFinset π σ)⟩
    · rintro ⟨E, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, hf_eq (cycleComponent_subset_cycleFactorsFinset π σ)⟩
  suffices hpart : ∀ (S : Finset (Finset (Equiv.Perm (Fin n))))
      (hS : S ⊆ cycleComponentsFinset π)
      (hcomm_S : ((S.image f : Finset (Equiv.Perm (Fin n))) :
          Set (Equiv.Perm (Fin n))).Pairwise Commute),
      (S.image f).noncommProd id hcomm_S =
      (S.biUnion id).noncommProd id
        (subset_cycleFactorsFinset_pairwise_commute fun τ hτ ↦ by
          rcases Finset.mem_biUnion.mp hτ with ⟨E, hES, hτE⟩
          rcases Finset.mem_image.mp (hS hES) with ⟨σ, _, rfl⟩
          exact (mem_cycleComponent_iff.mp hτE).1) by
    have h1 := hpart (cycleComponentsFinset π) (Finset.Subset.refl _)
      (himg_eq ▸ intervalDisjointDecomp_pairwise_commute π)
    have h2 : (intervalDisjointDecomp π).noncommProd id
        (intervalDisjointDecomp_pairwise_commute π) =
        ((cycleComponentsFinset π).biUnion id).noncommProd id
          (subset_cycleFactorsFinset_pairwise_commute
            (biUnion_cycleComponentsFinset π).le) := by
      convert h1 using 2
    rw [h2, Finset.noncommProd_congr (biUnion_cycleComponentsFinset π) (fun _ _ ↦ rfl)]
    exact Equiv.Perm.cycleFactorsFinset_noncommProd π
  intro S
  induction S using Finset.cons_induction_on with
  | empty =>
    intro _ _
    simp only [Finset.image_empty, Finset.noncommProd_empty, Finset.biUnion_empty]
  | cons E S' hES' ih =>
    intro hsub hcomm_S
    have hE_mem : E ∈ cycleComponentsFinset π := hsub (Finset.mem_cons_self E S')
    have hS'_sub : S' ⊆ cycleComponentsFinset π := (Finset.subset_cons hES').trans hsub
    have hE_sub : E ⊆ π.cycleFactorsFinset := by
      rcases Finset.mem_image.mp hE_mem with ⟨σ, _, rfl⟩
      exact cycleComponent_subset_cycleFactorsFinset π σ
    have hS'_bi_sub : S'.biUnion id ⊆ π.cycleFactorsFinset := by
      intro τ hτ
      rcases Finset.mem_biUnion.mp hτ with ⟨F, hFS', hτF⟩
      rcases Finset.mem_image.mp (hS'_sub hFS') with ⟨σ, _, rfl⟩
      exact (mem_cycleComponent_iff.mp hτF).1
    have hdisj_ES' : Disjoint E (S'.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro F hFS'
      exact cycleComponentsFinset_pairwise_disjoint π hE_mem (hS'_sub hFS')
        (ne_of_mem_of_not_mem hFS' hES').symm
    have hfE_notMem : f E ∉ S'.image f := by
      rw [Finset.mem_image]
      rintro ⟨F, hFS', hEq⟩
      have hF_sub : F ⊆ π.cycleFactorsFinset := by
        rcases Finset.mem_image.mp (hS'_sub hFS') with ⟨σ, _, rfl⟩
        exact cycleComponent_subset_cycleFactorsFinset π σ
      have hcf1 : (f E).cycleFactorsFinset = E := by
        rw [hf_eq hE_sub, cycleFactorsFinset_prodCycleSubset]
      have hcf2 : (f F).cycleFactorsFinset = F := by
        rw [hf_eq hF_sub, cycleFactorsFinset_prodCycleSubset]
      have hEF : E = F := by rw [← hcf1, ← hcf2, hEq]
      exact hES' (hEF ▸ hFS')
    have himg_cons : (Finset.cons E S' hES').image f =
        Finset.cons (f E) (S'.image f) hfE_notMem := by
      ext x
      simp only [Finset.mem_image, Finset.mem_cons]
      constructor
      · rintro ⟨F, rfl | hFS', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨F, hFS', rfl⟩
      · rintro (rfl | ⟨F, hFS', rfl⟩)
        · exact ⟨E, Or.inl rfl, rfl⟩
        · exact ⟨F, Or.inr hFS', rfl⟩
    have hcomm_cons : ((Finset.cons (f E) (S'.image f) hfE_notMem :
        Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
      himg_cons ▸ hcomm_S
    have hcomm_S'_img : ((S'.image f : Finset (Equiv.Perm (Fin n))) :
        Set (Equiv.Perm (Fin n))).Pairwise Commute :=
      hcomm_cons.mono (Finset.subset_cons hfE_notMem)
    have hprod_lhs : ((Finset.cons E S' hES').image f).noncommProd id hcomm_S =
        f E * (S'.image f).noncommProd id hcomm_S'_img := by
      rw [Finset.noncommProd_congr himg_cons (fun _ _ ↦ rfl),
        Finset.noncommProd_cons (S'.image f) (f E) id hfE_notMem hcomm_cons]
      rfl
    rw [hprod_lhs, ih hS'_sub hcomm_S'_img]
    have hbi_cons : (Finset.cons E S' hES').biUnion id = E ∪ S'.biUnion id := by
      ext x
      simp [Finset.mem_biUnion]
    have hunion_sub : E ∪ S'.biUnion id ⊆ π.cycleFactorsFinset :=
      Finset.union_subset hE_sub hS'_bi_sub
    rw [hf_eq hE_sub, prodCycleSubset, ← Finset.noncommProd_union_of_disjoint hdisj_ES' id
      (subset_cycleFactorsFinset_pairwise_commute hunion_sub)]
    exact Finset.noncommProd_congr hbi_cons.symm (fun _ _ ↦ rfl) _

end CycleComponentDecomposition

/-! ### 3. Interval symmetric subgroups -/

section IntervalSymmetricSubgroup

/-- The symmetric subgroup `S(Ω') ≤ S(Fin n)` of permutations fixing every variable index outside
`Ω' : Finset (Fin n)` (`\label{eq:stabilizer_thm}`). -/
def intervalPermSubgroup {n : ℕ} (Ω' : Finset (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | ∀ i, i ∉ Ω' → π i = i}
  one_mem' _ _ := rfl
  mul_mem' {π₁ π₂} h₁ h₂ i hi := by
    simp [h₂ i hi, h₁ i hi]
  inv_mem' {π} hπ i hi :=
    Equiv.Perm.inv_eq_iff_eq.mpr (hπ i hi).symm

/-- Membership characterization for `intervalPermSubgroup Ω'`. -/
@[simp, grind =]
theorem mem_intervalPermSubgroup_iff {n : ℕ} {Ω' : Finset (Fin n)} {π : Equiv.Perm (Fin n)} :
    π ∈ intervalPermSubgroup Ω' ↔ ∀ i, i ∉ Ω' → π i = i :=
  Iff.rfl

theorem mem_intervalPermSubgroup_iff_support_subset {n : ℕ} {Ω' : Finset (Fin n)}
    {π : Equiv.Perm (Fin n)} :
    π ∈ intervalPermSubgroup Ω' ↔ π.support ⊆ Ω' := by
  simp only [mem_intervalPermSubgroup_iff, Finset.subset_iff, Equiv.Perm.mem_support,
    not_imp_comm]

theorem mem_intervalPermSubgroup_permInterval {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ intervalPermSubgroup (permInterval π) :=
  fun _ hi ↦ apply_eq_self_of_notMem_permInterval hi

theorem intervalPermSubgroup_mono {n : ℕ} {Ω₁ Ω₂ : Finset (Fin n)} (h : Ω₁ ⊆ Ω₂) :
    intervalPermSubgroup Ω₁ ≤ intervalPermSubgroup Ω₂ :=
  fun _ hπ i hi ↦ hπ i fun hi₁ ↦ hi (h hi₁)

theorem swap_mem_intervalPermSubgroup {n : ℕ} {Ω' : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ Ω') (hb : b ∈ Ω') :
    Equiv.swap a b ∈ intervalPermSubgroup Ω' := by
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi (h ▸ ha)) (fun h ↦ hi (h ▸ hb))

/-- If every transposition `Equiv.swap a b` with `a, b ∈ Ω'` lies in `H`, then
`intervalPermSubgroup Ω' ≤ H`. -/
theorem intervalPermSubgroup_le_of_swap_mem {n : ℕ} {Ω' : Finset (Fin n)}
    {H : Subgroup (Equiv.Perm (Fin n))}
    (hswap : ∀ a ∈ Ω', ∀ b ∈ Ω', Equiv.swap a b ∈ H) :
    intervalPermSubgroup Ω' ≤ H := by
  suffices hgen : ∀ (k : ℕ) (π : Equiv.Perm (Fin n)),
      π.support ⊆ Ω' → #π.support = k → π ∈ H by
    intro π hπ
    exact hgen #π.support π (mem_intervalPermSubgroup_iff_support_subset.mp hπ) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro π hsupp hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h1 : π = 1 := Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp hk)
      rw [h1]
      exact H.one_mem
    · have hne : π.support.Nonempty := Finset.card_pos.mp (hk ▸ hk_pos)
      rcases hne with ⟨a, ha⟩
      have ha_ne : π a ≠ a := Equiv.Perm.mem_support.mp ha
      have hπa_supp : π a ∈ π.support := Equiv.Perm.apply_mem_support.mpr ha
      let π' := Equiv.swap a (π a) * π
      have hπ'_supp : π'.support ⊆ π.support.erase a := by
        intro x hx
        rw [Equiv.Perm.mem_support] at hx
        rw [Finset.mem_erase, Equiv.Perm.mem_support]
        refine ⟨?_, ?_⟩
        · rintro rfl
          apply hx
          simp [π']
        · intro hfix
          apply hx
          simp only [π', Equiv.Perm.mul_apply, hfix]
          exact Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ ha_ne (h ▸ hfix))
            (fun h ↦ ha_ne (π.injective (h ▸ hfix)))
      have hcard_lt : #π'.support < k := by
        rw [← hk]
        calc
          #π'.support ≤ #(π.support.erase a) := Finset.card_le_card hπ'_supp
          _ < #π.support := Finset.card_erase_lt_of_mem ha
      have hπ'_sub : π'.support ⊆ Ω' := hπ'_supp.trans ((Finset.erase_subset _ _).trans hsupp)
      have hπ'_mem : π' ∈ H := ih #π'.support hcard_lt π' hπ'_sub rfl
      have hdecomp : π = Equiv.swap a (π a) * π' := by
        simp [π', ← mul_assoc]
      rw [hdecomp]
      exact H.mul_mem (hswap a (hsupp ha) (π a) (hsupp hπa_supp)) hπ'_mem

/-- If every adjacent transposition `Equiv.swap i (i + 1)` inside `Finset.Icc l r` lies in `H`,
then `intervalPermSubgroup (Finset.Icc l r) ≤ H`. -/
theorem intervalPermSubgroup_Icc_le_of_adj_swap_mem {n : ℕ} {l r : Fin n}
    {H : Subgroup (Equiv.Perm (Fin n))}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < n), l.1 ≤ i → i + 1 ≤ r.1 →
      Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ ∈ H) :
    intervalPermSubgroup (Finset.Icc l r) ≤ H := by
  refine intervalPermSubgroup_le_of_swap_mem fun a ha b hb ↦ ?_
  rw [Finset.mem_Icc] at ha hb
  suffices hgen : ∀ (d : ℕ) (x y : Fin n),
      l ≤ x → x ≤ y → y ≤ r → y.1 - x.1 = d → Equiv.swap x y ∈ H by
    rcases le_total a b with hab | hba
    · exact hgen (b.1 - a.1) a b ha.1 hab hb.2 rfl
    · rw [Equiv.swap_comm]
      exact hgen (a.1 - b.1) b a hb.1 hba ha.2 rfl
  intro d
  induction d with
  | zero =>
    intro x y _ hxy _ hd
    have heq : x = y := Fin.ext (by
      have hle : x.1 ≤ y.1 := hxy
      omega)
    subst heq
    rw [Equiv.swap_self]
    exact H.one_mem
  | succ d ih =>
    intro x y hlx hxy hyr hd
    have hxy_lt : x.1 < y.1 := by
      have : x.1 ≤ y.1 := hxy
      omega
    let z : Fin n := ⟨y.1 - 1, by omega⟩
    have hxz : x ≤ z := Fin.le_def.mpr (by dsimp [z]; omega)
    have hzy : z.1 + 1 = y.1 := by dsimp [z]; omega
    have hzy_fin : ⟨z.1 + 1, by omega⟩ = y := Fin.ext hzy
    have hswap_zy : Equiv.swap z y ∈ H := by
      rw [← hzy_fin]
      exact hadj z.1 (by omega) (by dsimp [z]; omega) (by dsimp [z]; omega)
    have hswap_xz : Equiv.swap x z ∈ H :=
      ih x z hlx hxz (by dsimp [z]; omega) (by dsimp [z]; omega)
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hxz_eq : x = z := Fin.ext (by dsimp [z]; omega)
      rw [hxz_eq]
      exact hswap_zy
    · have hxz_lt : x.1 < z.1 := by dsimp [z]; omega
      have hzy_lt : z.1 < y.1 := by dsimp [z]; omega
      have hxz_ne : x ≠ z := fun h ↦ Nat.ne_of_lt hxz_lt (congrArg Fin.val h)
      have hyz_ne : y ≠ z := fun h ↦ Nat.ne_of_gt hzy_lt (congrArg Fin.val h)
      have hxy_ne : x ≠ y := fun h ↦
        Nat.ne_of_lt hxy_lt (congrArg Fin.val h)
      have hconj : Equiv.swap x y = Equiv.swap z y * Equiv.swap x z * Equiv.swap z y := by
        ext u
        simp only [Equiv.Perm.mul_apply]
        by_cases hux : u = x
        · rw [hux, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz_ne hxy_ne,
            Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases huy : u = y
          · rw [huy, Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxz_ne hxy_ne]
          · by_cases huz : u = z
            · rw [huz, Equiv.swap_apply_of_ne_of_ne hxz_ne.symm hyz_ne.symm, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hxy_ne.symm hyz_ne, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hux huy, Equiv.swap_apply_of_ne_of_ne huz huy,
                Equiv.swap_apply_of_ne_of_ne hux huz, Equiv.swap_apply_of_ne_of_ne huz huy]
      rw [hconj]
      exact H.mul_mem (H.mul_mem hswap_zy hswap_xz) hswap_zy

end IntervalSymmetricSubgroup

end Papers.arxiv_2101_09679
