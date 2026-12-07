module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Lappo, Noah A. Rosenberg, "A lattice
   structure for ancestral configurations arising from the relationship between gene trees and
   species trees", arXiv:2111.10456 (v3), https://arxiv.org/abs/2111.10456, DOI:
   https://doi.org/10.1016/j.dam.2023.09.033. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10456.BranchingCounts

/-!
# Maximal Chains and Labeled Histories

This module formalizes labeled histories $H(S)$ and Theorem 3 from
Section 5 of Egor Lappo (Alimpiev) and Noah A. Rosenberg, *A lattice
structure for ancestral configurations arising from the relationship between gene trees and species
trees* (`arXiv:2111.10456v3`), under standard Lean axioms:

1. **Labeled histories $H(S)$**: `IsLabeledHistory`, `labeledHistories`,
   `LabeledHistory`, and `numLabeledHistories`.
2. **Prefix coalescence ideals and bijections**: `prefixIdeals`,
   `rootConfigOfIdeal`, `maximalChainOfLabeledHistory`, `maximalChainEquivLabeledHistory`,
   `digraphPathEquivLabeledHistory`, `MaximalChain.length_configs`, and
   `MaximalChain.length_configs_eq_card_leafFinset_sub_one`.

## Main declarations

- `Papers.arxiv_2111_10456.IsLabeledHistory`, `Papers.arxiv_2111_10456.labeledHistories`,
  `Papers.arxiv_2111_10456.LabeledHistory`, `Papers.arxiv_2111_10456.numLabeledHistories`
- `Papers.arxiv_2111_10456.maximalChainEquivLabeledHistory`,
  `Papers.arxiv_2111_10456.digraphPathEquivLabeledHistory`,
  `Papers.arxiv_2111_10456.MaximalChain.length_configs`,
  `Papers.arxiv_2111_10456.MaximalChain.length_configs_eq_card_leafFinset_sub_one`

## Source correspondence

- `main.tex`:
  - Section 5 (`\label{sec:chains}`, lines 222–245) & Theorem 3:
    `IsLabeledHistory`, `labeledHistories`, `LabeledHistory`, `numLabeledHistories`,
    `maximalChainEquivLabeledHistory`, `digraphPathEquivLabeledHistory`,
    `MaximalChain.length_configs`, `MaximalChain.length_configs_eq_card_leafFinset_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

private theorem isChain_map_of_isChain {β γ : Type*} {R : β → β → Prop} {S : γ → γ → Prop}
    (f : β → γ) (h : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List β}, l.IsChain R → (l.map f).IsChain S
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, hchain => by
    rcases List.isChain_cons_cons.mp hchain with ⟨hab, hrest⟩
    exact List.isChain_cons_cons.mpr ⟨h a b hab, isChain_map_of_isChain f h hrest⟩

/-! ### 1. Labeled Histories $H(S)$ -/

variable {α : Type*} [DecidableEq α]

/-- A list `L` of internal subtrees is a labeled history of `S` if it enumerates all non-root
internal coalescences `nonRootInternalSubtrees S` without repetition and respects the tree partial
order: no descendant coalescence `v ∈ internalSubtrees u` appears after `u` in `L`. -/
def IsLabeledHistory (S : BinaryTreeShape α) (L : List (BinaryTreeShape α)) : Prop :=
  L.Nodup ∧ L.toFinset = nonRootInternalSubtrees S ∧
    L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)

lemma isLabeledHistory_def (S : BinaryTreeShape α) (L : List (BinaryTreeShape α)) :
    IsLabeledHistory S L =
      (L.Nodup ∧ L.toFinset = nonRootInternalSubtrees S ∧
        L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)) := rfl

theorem isLabeledHistory_iff {S : BinaryTreeShape α} {L : List (BinaryTreeShape α)} :
    IsLabeledHistory S L ↔
      L.Nodup ∧ L.toFinset = nonRootInternalSubtrees S ∧
        L.Pairwise (fun u v ↦ v ∉ internalSubtrees u) := .rfl

/-- Decidability of `IsLabeledHistory`. -/
instance instDecidablePredIsLabeledHistory (S : BinaryTreeShape α) :
    DecidablePred (IsLabeledHistory S) :=
  fun L ↦ inferInstanceAs
    (Decidable (L.Nodup ∧ L.toFinset = nonRootInternalSubtrees S ∧
      L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)))

theorem isLabeledHistory_iff_getElem {S : BinaryTreeShape α} {L : List (BinaryTreeShape α)} :
    IsLabeledHistory S L ↔
      L.Nodup ∧ L.toFinset = nonRootInternalSubtrees S ∧
        ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
          i < j → L[j] ∉ internalSubtrees L[i] := by
  rw [isLabeledHistory_iff, List.pairwise_iff_getElem]

/-- The finite set $H(S)$ of all labeled histories of `S`. -/
def labeledHistories (S : BinaryTreeShape α) : Finset (List (BinaryTreeShape α)) :=
  (nodupListsOfCard (nonRootInternalSubtrees S)
    (nonRootInternalSubtrees S).card).filter (IsLabeledHistory S)

lemma labeledHistories_def (S : BinaryTreeShape α) :
    labeledHistories S =
      (nodupListsOfCard (nonRootInternalSubtrees S)
        (nonRootInternalSubtrees S).card).filter (IsLabeledHistory S) := rfl

@[simp, grind =] theorem mem_labeledHistories_iff {S : BinaryTreeShape α}
    {L : List (BinaryTreeShape α)} :
    L ∈ labeledHistories S ↔ IsLabeledHistory S L := by
  simp only [labeledHistories, mem_filter, mem_nodupListsOfCard_self_iff, and_iff_right_iff_imp]
  exact fun h ↦ ⟨h.1, h.2.1⟩

/-- The carrier type of labeled histories $H(S)$ of a species tree `S`. -/
@[ext]
structure LabeledHistory (S : BinaryTreeShape α) where
  /-- The ordered sequence of non-root coalescences. -/
  val : List (BinaryTreeShape α)
  /-- Proof that `val` is a valid labeled history of `S`. -/
  property : IsLabeledHistory S val

/-- Decidable equality on `LabeledHistory S`. -/
instance instDecidableEqLabeledHistory (S : BinaryTreeShape α) :
    DecidableEq (LabeledHistory S) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) LabeledHistory.ext_iff.symm

/-- Canonical equivalence between `LabeledHistory S` and `{L // L ∈ labeledHistories S}`. -/
def LabeledHistory.equivSubtype (S : BinaryTreeShape α) :
    LabeledHistory S ≃ {L : List (BinaryTreeShape α) // L ∈ labeledHistories S} where
  toFun x := ⟨x.val, mem_labeledHistories_iff.mpr x.property⟩
  invFun x := ⟨x.1, mem_labeledHistories_iff.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem LabeledHistory.equivSubtype_apply_val (S : BinaryTreeShape α)
    (x : LabeledHistory S) : (LabeledHistory.equivSubtype S x).1 = x.val := rfl

@[simp] theorem LabeledHistory.equivSubtype_symm_val (S : BinaryTreeShape α)
    (x : {L : List (BinaryTreeShape α) // L ∈ labeledHistories S}) :
    ((LabeledHistory.equivSubtype S).symm x).val = x.1 := rfl

/-- Finite type instance on `LabeledHistory S`. -/
instance instFintypeLabeledHistory (S : BinaryTreeShape α) : Fintype (LabeledHistory S) :=
  Fintype.ofEquiv {L // L ∈ labeledHistories S} (LabeledHistory.equivSubtype S).symm

/-- The number $h(S) = |H(S)|$ of labeled histories of `S`. -/
def numLabeledHistories (S : BinaryTreeShape α) : ℕ := (labeledHistories S).card

lemma numLabeledHistories_def (S : BinaryTreeShape α) :
    numLabeledHistories S = (labeledHistories S).card := rfl

@[simp] theorem labeledHistories_leaf (a : α) : labeledHistories (.leaf a) = {[]} := by
  ext L
  simp only [mem_labeledHistories_iff, isLabeledHistory_iff, nonRootInternalSubtrees_leaf,
    List.toFinset_eq_empty_iff, mem_singleton]
  exact ⟨fun h ↦ h.2.1, fun h ↦ by subst h; simp⟩

@[simp] theorem numLabeledHistories_leaf (a : α) : numLabeledHistories (.leaf a) = 1 := by
  simp [numLabeledHistories]

/-! ### 2. Prefix Coalescence Ideals and Bijections -/

/-- The sequence of cumulative prefix Finsets `[∅, {u₁}, {u₁, u₂}, ...]` of a list `L`. -/
def prefixIdeals : List (BinaryTreeShape α) → List (Finset (BinaryTreeShape α))
  | [] => [∅]
  | u :: us => ∅ :: (prefixIdeals us).map (insert u)

@[simp] theorem prefixIdeals_nil : prefixIdeals ([] : List (BinaryTreeShape α)) = [∅] := rfl
@[simp] theorem prefixIdeals_cons (u : BinaryTreeShape α) (us : List (BinaryTreeShape α)) :
    prefixIdeals (u :: us) = ∅ :: (prefixIdeals us).map (insert u) := rfl

@[simp] theorem length_prefixIdeals (L : List (BinaryTreeShape α)) :
    (prefixIdeals L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem prefixIdeals_ne_nil (L : List (BinaryTreeShape α)) : prefixIdeals L ≠ [] := by
  cases L <;> simp

@[simp] theorem head?_prefixIdeals (L : List (BinaryTreeShape α)) :
    (prefixIdeals L).head? = some ∅ := by cases L <;> rfl

@[simp] theorem getLast?_prefixIdeals (L : List (BinaryTreeShape α)) :
    (prefixIdeals L).getLast? = some L.toFinset := by
  induction L with
  | nil => rfl
  | cons u us ih =>
    rw [prefixIdeals_cons, List.getLast?_cons_of_ne_nil (by simp), List.getLast?_map, ih]; simp

theorem mem_prefixIdeals_iff_exists_take {L : List (BinaryTreeShape α)}
    {I : Finset (BinaryTreeShape α)} :
    I ∈ prefixIdeals L ↔ ∃ k ≤ L.length, I = (L.take k).toFinset := by
  induction L generalizing I with
  | nil =>
    simp only [prefixIdeals_nil, List.mem_singleton, List.length_nil, Nat.le_zero_eq,
      exists_eq_left, List.take_nil, List.toFinset_nil]
  | cons u us ih =>
    simp only [prefixIdeals_cons, List.mem_cons, List.mem_map, ih, List.length_cons]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨k + 1, Nat.succ_le_succ hk, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        exact Or.inr ⟨(us.take k).toFinset, ⟨k, Nat.le_of_succ_le_succ hk, rfl⟩, by simp⟩

theorem subset_toFinset_of_mem_prefixIdeals {L : List (BinaryTreeShape α)}
    {I : Finset (BinaryTreeShape α)} (hI : I ∈ prefixIdeals L) : I ⊆ L.toFinset := by
  rcases mem_prefixIdeals_iff_exists_take.mp hI with ⟨k, _, rfl⟩
  exact fun x hx ↦ List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))

theorem isChain_prefixIdeals {L : List (BinaryTreeShape α)} (hnd : L.Nodup) :
    (prefixIdeals L).IsChain (fun I J ↦ ∃ u ∈ L, u ∉ I ∧ J = insert u I) := by
  induction L with
  | nil => simp
  | cons u us ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_us⟩
    rw [prefixIdeals_cons]
    cases h_us : prefixIdeals us with
    | nil => exact (prefixIdeals_ne_nil us h_us).elim
    | cons I₀ rest =>
      have hI₀ : I₀ = ∅ := Option.some.inj (by rw [← head?_prefixIdeals us, h_us]; rfl)
      subst hI₀
      simp only [List.map_cons, List.isChain_cons_cons]
      refine ⟨⟨u, List.mem_cons_self, notMem_empty u, rfl⟩, ?_⟩
      have hchain := ih hnd_us; rw [h_us] at hchain
      refine isChain_map_of_isChain (insert u) ?_ hchain
      rintro I J ⟨v, hv_us, hv_not_I, rfl⟩
      have hvu : v ≠ u := fun heq ↦ hu_not (heq ▸ hv_us)
      refine ⟨v, List.mem_cons_of_mem u hv_us, by simp [hvu, hv_not_I], ?_⟩
      ext x; simp [mem_insert]; tauto

theorem isCoalescenceIdeal_of_mem_prefixIdeals {S : BinaryTreeShape α}
    {L : List (BinaryTreeShape α)} (hL : IsLabeledHistory S L)
    {I : Finset (BinaryTreeShape α)} (hI : I ∈ prefixIdeals L) :
    IsCoalescenceIdeal S I := by
  rcases hL with ⟨hnd, hfin, hpw⟩
  rcases mem_prefixIdeals_iff_exists_take.mp hI with ⟨k, hk, rfl⟩
  have hsub : (L.take k).toFinset ⊆ nonRootInternalSubtrees S :=
    (subset_toFinset_of_mem_prefixIdeals hI).trans hfin.le
  refine ⟨hsub, fun u hu w hw ↦ ?_⟩
  rcases List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hu) with ⟨i, hi, rfl⟩
  have hw_nr : w ∈ nonRootInternalSubtrees S :=
    internalSubtrees_subset_nonRootInternalSubtrees_of_mem (hsub hu) hw
  rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp (hfin.symm ▸ hw_nr)) with ⟨j, hj, rfl⟩
  have hjk : j < k := by
    by_contra hge
    exact List.pairwise_iff_getElem.mp hpw i j (by omega) hj (by omega) hw
  exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩)

theorem pairwise_of_mem_prefixIdeals_downwardClosed
    {L : List (BinaryTreeShape α)} (hnd : L.Nodup)
    (hdown : ∀ I ∈ prefixIdeals L, ∀ u ∈ I, internalSubtrees u ⊆ I) :
    L.Pairwise (fun u v ↦ v ∉ internalSubtrees u) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hmem
  let I := (L.take (i + 1)).toFinset
  have hI : I ∈ prefixIdeals L := mem_prefixIdeals_iff_exists_take.mpr ⟨i + 1, by omega, rfl⟩
  have hi_mem : L[i] ∈ I :=
    List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩)
  have hj_mem : L[j] ∈ I := hdown I hI L[i] hi_mem hmem
  rcases List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hj_mem) with ⟨m, hm, heq⟩
  have hmj : m = j := (hnd.getElem_inj_iff).mp heq
  omega

theorem prefixIdeals_injective {L₁ L₂ : List (BinaryTreeShape α)}
    (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (heq : prefixIdeals L₁ = prefixIdeals L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => have := congrArg List.length heq; simp at this
  | cons u₁ us₁ ih =>
    cases L₂ with
    | nil => have := congrArg List.length heq; simp at this
    | cons u₂ us₂ =>
      rcases List.nodup_cons.mp hnd₁ with ⟨hu₁, hnd_us₁⟩
      rcases List.nodup_cons.mp hnd₂ with ⟨hu₂, hnd_us₂⟩
      simp only [prefixIdeals_cons, List.cons.injEq] at heq
      have hhead : ((prefixIdeals us₁).map (insert u₁)).head? =
          ((prefixIdeals us₂).map (insert u₂)).head? := by rw [heq.2]
      simp only [List.head?_map, head?_prefixIdeals, Option.map_some, Option.some.injEq,
        insert_empty_eq, singleton_inj] at hhead
      subst hhead; congr 1
      apply ih hnd_us₁ hnd_us₂
      have herase {us : List (BinaryTreeShape α)} (hu : u₁ ∉ us) :
          ((prefixIdeals us).map (insert u₁)).map (fun I ↦ I.erase u₁) = prefixIdeals us := by
        rw [List.map_map]; nth_rw 2 [← List.map_id (prefixIdeals us)]
        exact List.map_congr_left fun I hI ↦ erase_insert (fun h ↦ hu (List.mem_toFinset.mp
          (subset_toFinset_of_mem_prefixIdeals hI h)))
      rw [← herase hu₁, heq.2, herase hu₂]

theorem exists_prefixIdeals_of_isChain (Is : List (Finset (BinaryTreeShape α)))
    (hne : Is ≠ []) (hchain : Is.IsChain (fun I J ↦ ∃ u ∉ I, J = insert u I)) :
    ∀ I₀, Is.head? = some I₀ →
      ∃ L : List (BinaryTreeShape α),
        L.Nodup ∧ Disjoint L.toFinset I₀ ∧ Is = (prefixIdeals L).map (· ∪ I₀) := by
  induction Is with
  | nil => exact (hne rfl).elim
  | cons I₀ rest ih =>
    intro I₀' hhead; injection hhead with hI₀; subst hI₀
    cases rest with
    | nil => exact ⟨[], List.nodup_nil, by simp, by simp⟩
    | cons I₁ tail =>
      rw [List.isChain_cons_cons] at hchain
      rcases hchain with ⟨⟨u, hu_not, rfl⟩, hchain_rest⟩
      rcases ih (List.cons_ne_nil _ _) hchain_rest (insert u I₀) rfl with
        ⟨us, hnd_us, hdisj_us, hrest_eq⟩
      have hu_not_us : u ∉ us := fun hu_us ↦
        Finset.disjoint_left.mp hdisj_us (List.mem_toFinset.mpr hu_us) (mem_insert_self u I₀)
      refine ⟨u :: us, List.nodup_cons.mpr ⟨hu_not_us, hnd_us⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, disjoint_insert_left]
        exact ⟨hu_not, hdisj_us.mono_right (subset_insert u I₀)⟩
      · rw [prefixIdeals_cons, List.map_cons, empty_union, hrest_eq, List.map_map]
        congr 1; apply List.map_congr_left
        intro J _; ext x; simp only [Function.comp_apply, mem_insert, mem_union]; tauto

/-- Convert a coalescence ideal `I` of `S` into a `RootConfig S` (defaulting to `minConfig S`
outside `coalescenceIdeals S`). -/
def rootConfigOfIdeal {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) (hB : IsBranch S)
    (I : Finset (BinaryTreeShape α)) : RootConfig S :=
  if hI : IsCoalescenceIdeal S I then
    ⟨configOfCoalescences S I, (mem_matchingAncestralConfigs_iff hS).mpr ⟨hB, I, hI, rfl⟩⟩
  else
    ⟨minConfig S, minConfig_mem_matchingAncestralConfigs hS hB⟩

lemma rootConfigOfIdeal_def {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) (hB : IsBranch S)
    (I : Finset (BinaryTreeShape α)) :
    rootConfigOfIdeal hS hB I =
      if hI : IsCoalescenceIdeal S I then
        ⟨configOfCoalescences S I, (mem_matchingAncestralConfigs_iff hS).mpr ⟨hB, I, hI, rfl⟩⟩
      else
        ⟨minConfig S, minConfig_mem_matchingAncestralConfigs hS hB⟩ := rfl

theorem rootConfigOfIdeal_val {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) (hB : IsBranch S)
    {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal S I) :
    (rootConfigOfIdeal hS hB I).val = configOfCoalescences S I := by simp [rootConfigOfIdeal, hI]

@[simp] theorem coalescencesOfConfig_rootConfigOfIdeal {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S)
    {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal S I) :
    coalescencesOfConfig (rootConfigOfIdeal hS hB I).val = I := by
  rw [rootConfigOfIdeal_val hS hB hI, coalescencesOfConfig_configOfCoalescences hI]

/-- Construct the maximal chain in `RootConfig S` associated with a labeled history `H` of `S`. -/
def maximalChainOfLabeledHistory {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (H : LabeledHistory S) : MaximalChain S where
  configs := (prefixIdeals H.val).map (rootConfigOfIdeal hS hB)
  head_val := by
    rw [List.head?_map, head?_prefixIdeals, Option.map_some, Option.map_some,
      rootConfigOfIdeal_val hS hB (isCoalescenceIdeal_empty S), configOfCoalescences_empty,
      minConfig_def]
  getLast_val := by
    rw [List.getLast?_map, getLast?_prefixIdeals, H.property.2.1, Option.map_some, Option.map_some,
      rootConfigOfIdeal_val hS hB (isCoalescenceIdeal_nonRootInternalSubtrees S), maxConfig_def]
  isChain := by
    have hchain : (prefixIdeals H.val).IsChain
        (fun I J ↦ IsCoalescenceIdeal S I ∧ IsCoalescenceIdeal S J ∧
          ∃ u ∈ H.val, u ∉ I ∧ J = insert u I) := by
      rw [List.isChain_iff_getElem]; intro i hi
      exact ⟨isCoalescenceIdeal_of_mem_prefixIdeals H.property (List.getElem_mem _),
        isCoalescenceIdeal_of_mem_prefixIdeals H.property (List.getElem_mem _),
        List.isChain_iff_getElem.mp (isChain_prefixIdeals H.property.1) i hi⟩
    refine isChain_map_of_isChain (rootConfigOfIdeal hS hB) ?_ hchain
    rintro I J ⟨hI, hJ, u, hu_L, hu_not, hJ_eq⟩
    rw [covBy_iff_coalescencesOfConfig_insert hS,
      coalescencesOfConfig_rootConfigOfIdeal hS hB hI,
      coalescencesOfConfig_rootConfigOfIdeal hS hB hJ]
    exact ⟨u, H.property.2.1 ▸ List.mem_toFinset.mpr hu_L, hu_not, hJ_eq⟩

@[simp] theorem maximalChainOfLabeledHistory_configs {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (H : LabeledHistory S) :
    (maximalChainOfLabeledHistory hS hB H).configs =
      (prefixIdeals H.val).map (rootConfigOfIdeal hS hB) := rfl

theorem map_coalescencesOfConfig_maximalChainOfLabeledHistory {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (H : LabeledHistory S) :
    (maximalChainOfLabeledHistory hS hB H).configs.map
      (fun x ↦ coalescencesOfConfig x.val) = prefixIdeals H.val := by
  simp only [maximalChainOfLabeledHistory_configs, List.map_map]
  conv_rhs => rw [← List.map_id (prefixIdeals H.val)]
  exact List.map_congr_left fun I hI ↦ coalescencesOfConfig_rootConfigOfIdeal hS hB
    (isCoalescenceIdeal_of_mem_prefixIdeals H.property hI)

/-- For any uniquely leaf-labeled branch tree `S`, the maximal chains in the lattice $C(S)$ are
in canonical bijection with the labeled histories $H(S)$. -/
noncomputable def maximalChainEquivLabeledHistory {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    MaximalChain S ≃ LabeledHistory S :=
  (Equiv.ofBijective (maximalChainOfLabeledHistory hS hB) ⟨by
    intro H₁ H₂ heq
    have hcfg : (maximalChainOfLabeledHistory hS hB H₁).configs.map
        (fun x ↦ coalescencesOfConfig x.val) =
      (maximalChainOfLabeledHistory hS hB H₂).configs.map
        (fun x ↦ coalescencesOfConfig x.val) := by rw [heq]
    rw [map_coalescencesOfConfig_maximalChainOfLabeledHistory hS hB H₁,
      map_coalescencesOfConfig_maximalChainOfLabeledHistory hS hB H₂] at hcfg
    exact LabeledHistory.ext (prefixIdeals_injective H₁.property.1 H₂.property.1 hcfg), by
    intro C
    let Is : List (Finset (BinaryTreeShape α)) :=
      C.configs.map (fun x ↦ coalescencesOfConfig x.val)
    have hne : Is ≠ [] := fun hnil ↦ by
      have hhead := C.head_val; rw [List.map_eq_nil_iff.mp hnil] at hhead; cases hhead
    have hhead : Is.head? = some ∅ := by
      rcases Option.map_eq_some_iff.mp C.head_val with ⟨x₀, hx₀, hx₀_val⟩
      simp only [Is, List.head?_map, hx₀, Option.map_some, Option.some.injEq]
      rw [hx₀_val, minConfig_def, ← configOfCoalescences_empty S,
        coalescencesOfConfig_configOfCoalescences (isCoalescenceIdeal_empty S)]
    have hlast : Is.getLast? = some (nonRootInternalSubtrees S) := by
      rcases Option.map_eq_some_iff.mp C.getLast_val with ⟨x_last, hxl, hxl_val⟩
      simp only [Is, List.getLast?_map, hxl, Option.map_some, Option.some.injEq]
      rw [hxl_val, maxConfig_def,
        coalescencesOfConfig_configOfCoalescences (isCoalescenceIdeal_nonRootInternalSubtrees S)]
    have hchain : Is.IsChain (fun I J ↦ ∃ u ∉ I, J = insert u I) :=
      isChain_map_of_isChain (fun x : RootConfig S ↦ coalescencesOfConfig x.val)
        (fun x y hxy ↦ by
          rcases (covBy_iff_coalescencesOfConfig_insert hS x y).mp hxy with ⟨u, _, hnot, heq⟩
          exact ⟨u, hnot, heq⟩) C.isChain
    rcases exists_prefixIdeals_of_isChain Is hne hchain ∅ hhead with ⟨L, hnd, _, hIs_eq⟩
    have hIs_eq' : Is = prefixIdeals L := by simpa using hIs_eq
    have hfin : L.toFinset = nonRootInternalSubtrees S := by
      have := getLast?_prefixIdeals L; rw [← hIs_eq', hlast] at this
      exact (Option.some.inj this).symm
    have hIdeals : ∀ I ∈ prefixIdeals L, IsCoalescenceIdeal S I := by
      intro I hI; rw [← hIs_eq', List.mem_map] at hI
      rcases hI with ⟨x, _, rfl⟩; exact isCoalescenceIdeal_coalescencesOfConfig hS x
    let H : LabeledHistory S :=
      ⟨L, hnd, hfin, pairwise_of_mem_prefixIdeals_downwardClosed hnd (fun I hI ↦ (hIdeals I hI).2)⟩
    refine ⟨H, MaximalChain.ext ?_⟩
    have hmap_eq : (maximalChainOfLabeledHistory hS hB H).configs.map
        (fun x ↦ coalescencesOfConfig x.val) =
      C.configs.map (fun x ↦ coalescencesOfConfig x.val) := by
      rw [map_coalescencesOfConfig_maximalChainOfLabeledHistory hS hB H, ← hIs_eq']
    exact List.map_injective_iff.mpr (fun _ _ ↦ coalescencesOfConfig_injective hS) hmap_eq⟩).symm

@[simp] theorem maximalChainEquivLabeledHistory_symm_apply {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (H : LabeledHistory S) :
    (maximalChainEquivLabeledHistory hS hB).symm H = maximalChainOfLabeledHistory hS hB H := rfl

theorem maximalChainEquivLabeledHistory_symm_configs {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (H : LabeledHistory S) :
    ((maximalChainEquivLabeledHistory hS hB).symm H).configs =
      (prefixIdeals H.val).map (rootConfigOfIdeal hS hB) := rfl

/-- Directed paths from the minimal to the maximal configuration in the Hasse digraph $D(S)$ are
in canonical bijection with the labeled histories $H(S)$. -/
noncomputable def digraphPathEquivLabeledHistory {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    MaximalDigraphPath S ≃ LabeledHistory S :=
  (maximalChainEquivDigraphPath S).symm.trans (maximalChainEquivLabeledHistory hS hB)

@[simp] theorem digraphPathEquivLabeledHistory_symm_vertices {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (H : LabeledHistory S) :
    ((digraphPathEquivLabeledHistory hS hB).symm H).vertices =
      (prefixIdeals H.val).map (rootConfigOfIdeal hS hB) := rfl

/-- Every maximal chain in $C(S)$ has length `(nonRootInternalSubtrees S).card + 1`. -/
theorem MaximalChain.length_configs {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (c : MaximalChain S) :
    c.configs.length = (nonRootInternalSubtrees S).card + 1 := by
  obtain ⟨H, rfl⟩ := (maximalChainEquivLabeledHistory hS hB).symm.surjective c
  simp only [maximalChainEquivLabeledHistory_symm_apply, maximalChainOfLabeledHistory_configs,
    List.length_map, length_prefixIdeals]
  rw [← H.property.2.1, List.toFinset_card_of_nodup H.property.1]

/-- For an $n$-leaf uniquely leaf-labeled branch tree `S`, every maximal chain in $C(S)$ contains
$n - 1$ root configurations (`(leafFinset S).card - 1`). -/
theorem MaximalChain.length_configs_eq_card_leafFinset_sub_one {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (c : MaximalChain S) :
    c.configs.length = (leafFinset S).card - 1 := by
  rw [MaximalChain.length_configs hS hB c, card_nonRootInternalSubtrees hS,
    card_leafFinset_eq_numBranches_add_one hS]
  have hB' : 1 ≤ S.numBranches := hB
  omega

end Papers.arxiv_2111_10456
