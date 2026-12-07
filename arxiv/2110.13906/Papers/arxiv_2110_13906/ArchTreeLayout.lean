module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13906.ArchDiagrams

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Planar DFS Layout of Edge-Labelled Trees into Arch Diagrams

Constructs the canonical planar depth-first traversal `dfsEquiv T : Option (Fin n) ≃ Fin (n + 1)`
and the inverse embedding `archOfTree : EdgeLabelledTree n → ArchDiagram n`, proving
noncrossingness and counterclockwise edge-label monotonicity.

All results are proved under standard Lean axioms.

## Main declarations

* `dfsKids`, `dfsLeft`, `dfsRight`, `dfsSublist`, `dfsList`, `dfsEquiv`: planar depth-first
  vertex ordering of `EdgeLabelledTree n` with root placed at `0`.
* `dfsMin`, `dfsMax`, `hook_contiguous_dfsEquiv`, `archOfTree`, `archOfTreeIso`: canonical planar
  embedding `EdgeLabelledTree n → ArchDiagram n` and underlying graph isomorphism.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 2.1: canonical planar embedding `\mathcal{E}_n
  \to \mathcal{A}_n`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

private lemma flatMap_attach_val {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x ↦ f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]; congr 1

/-- Sorted list of edge labels `j` that are children of `x` in `T` satisfying predicate `P`. -/
noncomputable def dfsKids {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n))
    (P : Fin n → Prop) : List (Fin n) := by
  classical
  exact (Finset.univ.filter fun j : Fin n ↦
    (T.isTree.isRootedForest_singleton none).IsChild x (some j) ∧ P j).sort (· ≤ ·)

/-- Membership characterization for `dfsKids T x P`. -/
theorem mem_dfsKids {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n))
    (P : Fin n → Prop) (j : Fin n) :
    j ∈ dfsKids T x P ↔ (T.isTree.isRootedForest_singleton none).IsChild x (some j) ∧ P j := by
  classical
  simp [dfsKids]

private lemma pairwise_lt_dfsKids {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n))
    (P : Fin n → Prop) : (dfsKids T x P).Pairwise (· < ·) := by
  classical
  exact ((Finset.pairwise_sort _ (· ≤ ·)).and (Finset.sort_nodup _ _)).imp
    fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne

/-- Left-branch DFS child edges around `x` in `T`: empty at `none`, children `j > i` at `some i`.
-/
noncomputable def dfsLeft {n : ℕ} (T : EdgeLabelledTree n) : Option (Fin n) → List (Fin n)
  | none => []
  | some i => dfsKids T (some i) (i < ·)

/-- Right-branch DFS child edges around `x` in `T`: all root children at `none`, children `j < i`
at `some i`. -/
noncomputable def dfsRight {n : ℕ} (T : EdgeLabelledTree n) : Option (Fin n) → List (Fin n)
  | none => dfsKids T none (fun _ ↦ True)
  | some i => dfsKids T (some i) (· < i)

/-- Every edge label in `dfsLeft T x` is a child of `x` in `T`. -/
theorem isChild_of_mem_dfsLeft {n : ℕ} {T : EdgeLabelledTree n} {x : Option (Fin n)}
    {j : Fin n} (hj : j ∈ dfsLeft T x) :
    (T.isTree.isRootedForest_singleton none).IsChild x (some j) := by
  cases x with | none => cases hj | some i => exact ((mem_dfsKids T (some i) _ j).mp hj).1

/-- Every edge label in `dfsRight T x` is a child of `x` in `T`. -/
theorem isChild_of_mem_dfsRight {n : ℕ} {T : EdgeLabelledTree n} {x : Option (Fin n)}
    {j : Fin n} (hj : j ∈ dfsRight T x) :
    (T.isTree.isRootedForest_singleton none).IsChild x (some j) := by
  cases x with
  | none => exact ((mem_dfsKids T none _ j).mp hj).1
  | some i => exact ((mem_dfsKids T (some i) _ j).mp hj).1

private lemma mem_dfsLeft_or_dfsRight {n : ℕ} {T : EdgeLabelledTree n} {x : Option (Fin n)}
    {j : Fin n} (hc : (T.isTree.isRootedForest_singleton none).IsChild x (some j)) :
    j ∈ dfsLeft T x ∨ j ∈ dfsRight T x := by
  cases x with
  | none => exact Or.inr ((mem_dfsKids T none _ j).mpr ⟨hc, trivial⟩)
  | some i =>
    rcases lt_or_gt_of_ne (fun h ↦ hc.ne (congrArg some h.symm)) with h | h
    exacts [Or.inr ((mem_dfsKids T (some i) _ j).mpr ⟨hc, h⟩),
      Or.inl ((mem_dfsKids T (some i) _ j).mpr ⟨hc, h⟩)]

/-- Edge labels in `dfsLeft T x` are strictly increasing. -/
theorem pairwise_lt_dfsLeft {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n)) :
    (dfsLeft T x).Pairwise (· < ·) := by
  cases x with | none => exact .nil | some i => exact pairwise_lt_dfsKids T (some i) _

/-- Edge labels in `dfsRight T x` are strictly increasing. -/
theorem pairwise_lt_dfsRight {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n)) :
    (dfsRight T x).Pairwise (· < ·) := by
  cases x with
  | none => exact pairwise_lt_dfsKids T none _
  | some i => exact pairwise_lt_dfsKids T (some i) _

private noncomputable def dfsSublistAux {n : ℕ} (T : EdgeLabelledTree n)
    (hFT : T.graph.IsRootedForest {none}) (x : Option (Fin n)) : List (Option (Fin n)) :=
  ((dfsLeft T x).attach.flatMap fun (p : {j : Fin n // j ∈ dfsLeft T x}) ↦
    have _hdec : hFT.hookLength (some p.1) < hFT.hookLength x :=
      hookLength_lt_of_isChild hFT (isChild_of_mem_dfsLeft p.2)
    dfsSublistAux T hFT (some p.1)) ++ [x] ++
  ((dfsRight T x).attach.flatMap fun (p : {j : Fin n // j ∈ dfsRight T x}) ↦
    have _hdec : hFT.hookLength (some p.1) < hFT.hookLength x :=
      hookLength_lt_of_isChild hFT (isChild_of_mem_dfsRight p.2)
    dfsSublistAux T hFT (some p.1))
termination_by hFT.hookLength x

/-- In-order planar DFS traversal of the subtree rooted at `x` in `T`. -/
noncomputable def dfsSublist {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n)) :
    List (Option (Fin n)) := dfsSublistAux T (T.isTree.isRootedForest_singleton none) x

/-- Full planar DFS vertex ordering of `T : EdgeLabelledTree n`. -/
noncomputable def dfsList {n : ℕ} (T : EdgeLabelledTree n) : List (Option (Fin n)) :=
  dfsSublist T none

/-- Recursive unfolding of `dfsSublist T x`. -/
theorem dfsSublist_eq {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n)) :
    dfsSublist T x =
      (dfsLeft T x).flatMap (fun j ↦ dfsSublist T (some j)) ++ [x] ++
      (dfsRight T x).flatMap (fun j ↦ dfsSublist T (some j)) := by
  refine Eq.trans ?_
    (congrArg₂ (· ++ [x] ++ ·) (flatMap_attach_val _ _) (flatMap_attach_val _ _))
  change dfsSublistAux T _ x = _; unfold dfsSublistAux; rfl

/-- `z ∈ dfsSublist T x` iff `x` is an ancestor of `z` in `T`. -/
theorem mem_dfsSublist {n : ℕ} (T : EdgeLabelledTree n) (x z : Option (Fin n)) :
    z ∈ dfsSublist T x ↔ (T.isTree.isRootedForest_singleton none).IsAncestor x z := by
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  suffices ∀ k (y : Option (Fin n)), hFT.hookLength y = k →
      (z ∈ dfsSublist T y ↔ hFT.IsAncestor y z) from this _ x rfl
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro y hy
  rw [dfsSublist_eq, List.mem_append, List.mem_append, List.mem_singleton,
    List.mem_flatMap, List.mem_flatMap, hFT.isAncestor_iff_eq_or_exists_isChild]
  refine ⟨?_, ?_⟩
  · rintro ((⟨j, hj, hz⟩ | rfl) | ⟨j, hj, hz⟩)
    · have hjc := isChild_of_mem_dfsLeft hj
      exact Or.inr ⟨some j, hjc, (ih _ (hy ▸ hookLength_lt_of_isChild hFT hjc) (some j) rfl).mp hz⟩
    · exact Or.inl rfl
    · have hjc := isChild_of_mem_dfsRight hj
      exact Or.inr ⟨some j, hjc, (ih _ (hy ▸ hookLength_lt_of_isChild hFT hjc) (some j) rfl).mp hz⟩
  · rintro (rfl | ⟨_ | j, hvc, hvz⟩)
    exacts [Or.inl (Or.inr rfl), absurd rfl hvc.notMem_roots, by
      have hlt := hy ▸ hookLength_lt_of_isChild hFT hvc
      rcases mem_dfsLeft_or_dfsRight hvc with hj | hj
      · exact Or.inl (Or.inl ⟨j, hj, (ih _ hlt (some j) rfl).mpr hvz⟩)
      · exact Or.inr ⟨j, hj, (ih _ hlt (some j) rfl).mpr hvz⟩]

private lemma nodup_dfsSublist {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n)) :
    (dfsSublist T x).Nodup := by
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  suffices ∀ k (y : Option (Fin n)), hFT.hookLength y = k → (dfsSublist T y).Nodup from
    this _ x rfl
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro y hy
  have hdisj : ∀ {j₁ j₂ : Fin n}, j₁ ≠ j₂ → hFT.IsChild y (some j₁) → hFT.IsChild y (some j₂) →
      ∀ z ∈ dfsSublist T (some j₁), z ∉ dfsSublist T (some j₂) := fun hne hc₁ hc₂ z hz₁ hz₂ ↦ by
    rw [mem_dfsSublist] at hz₁ hz₂; exact hne (Option.some.inj (hc₁.isAncestor_unique hc₂ hz₁ hz₂))
  have hnot_par : ∀ {j : Fin n}, hFT.IsChild y (some j) → y ∉ dfsSublist T (some j) :=
    fun hc hm ↦ by rw [mem_dfsSublist] at hm; exact hc.ne (hc.isAncestor.antisymm hm)
  have hnd : ∀ {L : List (Fin n)}, L.Pairwise (· < ·) → (∀ j ∈ L, hFT.IsChild y (some j)) →
      (L.flatMap fun j ↦ dfsSublist T (some j)).Nodup := fun {L} hpw hL ↦
    List.nodup_flatMap.mpr ⟨fun j hj ↦ ih _ (hy ▸ hookLength_lt_of_isChild hFT (hL j hj)) _ rfl,
      hpw.nodup.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hne z hz₁ hz₂ ↦
        hdisj hne (hL j₁ hj₁) (hL j₂ hj₂) z hz₁ hz₂⟩
  rw [dfsSublist_eq, List.nodup_append, List.nodup_append]
  refine ⟨⟨hnd (pairwise_lt_dfsLeft T y) (fun _ ↦ isChild_of_mem_dfsLeft),
      List.nodup_singleton _, fun z hz₁ _ hz₂ heq ↦ ?_⟩,
    hnd (pairwise_lt_dfsRight T y) (fun _ ↦ isChild_of_mem_dfsRight), fun z hz₁ _ hz₂ heq ↦ ?_⟩
  · rw [List.mem_singleton] at hz₂; subst hz₂; subst heq
    rcases List.mem_flatMap.mp hz₁ with ⟨j, hj, hm⟩
    exact hnot_par (isChild_of_mem_dfsLeft hj) hm
  · subst heq; rw [List.mem_append, List.mem_flatMap, List.mem_singleton] at hz₁
    rcases List.mem_flatMap.mp hz₂ with ⟨j₂, hj₂, hz₂'⟩
    rcases hz₁ with ⟨j₁, hj₁, hz₁'⟩ | rfl
    · have hne : j₁ ≠ j₂ := by
        cases y with
        | none => cases hj₁
        | some i =>
          exact ne_of_gt (lt_trans ((mem_dfsKids T (some i) _ j₂).mp hj₂).2
            ((mem_dfsKids T (some i) _ j₁).mp hj₁).2)
      exact hdisj hne (isChild_of_mem_dfsLeft hj₁) (isChild_of_mem_dfsRight hj₂) z hz₁' hz₂'
    · exact hnot_par (isChild_of_mem_dfsRight hj₂) hz₂'

private lemma mem_dfsList {n : ℕ} (T : EdgeLabelledTree n) (z : Option (Fin n)) :
    z ∈ dfsList T := by
  rw [dfsList, mem_dfsSublist]
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  exact (hFT.isAncestor_of_mem_roots_iff (Set.mem_singleton none) z).mpr
    (Set.mem_singleton_iff.mp (hFT.rootOf_mem_roots z))

private lemma nodup_dfsList {n : ℕ} (T : EdgeLabelledTree n) : (dfsList T).Nodup :=
  nodup_dfsSublist T none

/-- Length of `dfsList T` equals `n + 1`. -/
theorem length_dfsList {n : ℕ} (T : EdgeLabelledTree n) : (dfsList T).length = n + 1 := by
  classical
  have h1 : (dfsList T).toFinset = Finset.univ := by ext z; simp [mem_dfsList]
  have h2 := List.toFinset_card_of_nodup (nodup_dfsList T)
  rw [h1, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at h2; exact h2.symm

/-- Vertex position bijection `Option (Fin n) ≃ Fin (n + 1)` given by `dfsList T`. -/
noncomputable def dfsEquiv {n : ℕ} (T : EdgeLabelledTree n) : Option (Fin n) ≃ Fin (n + 1) := by
  classical
  exact
    { toFun := fun z ↦
        ⟨(dfsList T).idxOf z, (length_dfsList T) ▸ List.idxOf_lt_length_iff.mpr (mem_dfsList T z)⟩
      invFun := fun k ↦ (dfsList T)[k.1]'(by rw [length_dfsList]; exact k.2)
      left_inv := fun z ↦ List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_dfsList T z))
      right_inv := fun k ↦ Fin.ext
        ((nodup_dfsList T).idxOf_getElem k.1 (by rw [length_dfsList]; exact k.2)) }

/-- The root `none` is placed at `0` by `dfsEquiv T`. -/
theorem dfsEquiv_none_eq_zero {n : ℕ} (T : EdgeLabelledTree n) : dfsEquiv T none = 0 := by
  classical
  apply Fin.ext; change (dfsList T).idxOf none = 0
  rw [dfsList, dfsSublist_eq]
  have hL : dfsLeft T none = [] := rfl
  rw [hL, List.flatMap_nil, List.nil_append, List.singleton_append, List.idxOf_cons_eq _ rfl]

/-- Left endpoint of edge `e` in the planar DFS layout of `T`. -/
noncomputable def dfsMin {n : ℕ} (T : EdgeLabelledTree n) (e : Fin n) : Fin (n + 1) :=
  min (dfsEquiv T (some e))
    (dfsEquiv T ((T.isTree.isRootedForest_singleton none).forestParent (some e)))

/-- Definitional unfolding of `dfsMin`. -/
theorem dfsMin_def {n : ℕ} (T : EdgeLabelledTree n) (e : Fin n) :
    dfsMin T e = min (dfsEquiv T (some e))
      (dfsEquiv T ((T.isTree.isRootedForest_singleton none).forestParent (some e))) := by rfl

/-- Right endpoint of edge `e` in the planar DFS layout of `T`. -/
noncomputable def dfsMax {n : ℕ} (T : EdgeLabelledTree n) (e : Fin n) : Fin (n + 1) :=
  max (dfsEquiv T (some e))
    (dfsEquiv T ((T.isTree.isRootedForest_singleton none).forestParent (some e)))

/-- Definitional unfolding of `dfsMax`. -/
theorem dfsMax_def {n : ℕ} (T : EdgeLabelledTree n) (e : Fin n) :
    dfsMax T e = max (dfsEquiv T (some e))
      (dfsEquiv T ((T.isTree.isRootedForest_singleton none).forestParent (some e))) := by rfl

private lemma list_flatMap_slice {α β : Type*} (l : List α) (f : α → List β) {a : α}
    (ha : a ∈ l) : ∃ pre suf : List β, l.flatMap f = pre ++ f a ++ suf := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | ht; · exact ⟨[], t.flatMap f, by simp⟩
    obtain ⟨pre, suf, h⟩ := ih ht; exact ⟨f b ++ pre, suf, by simp [h, List.append_assoc]⟩

private lemma list_flatMap_split_two {α β : Type*} [LinearOrder α]
    {L : List α} (f : α → List β) (hsort : L.Pairwise (· < ·)) {a₁ a₂ : α}
    (ha₁ : a₁ ∈ L) (ha₂ : a₂ ∈ L) (hlt : a₁ < a₂) :
    ∃ A B C : List β, L.flatMap f = A ++ f a₁ ++ B ++ f a₂ ++ C := by
  induction L with
  | nil => cases ha₁
  | cons x t ih =>
    rw [List.pairwise_cons] at hsort; rw [List.mem_cons] at ha₁ ha₂
    rcases ha₁ with rfl | ht₁ <;> rcases ha₂ with rfl | ht₂
    · exact absurd hlt (lt_irrefl _)
    · obtain ⟨B, C, h⟩ := list_flatMap_slice t f ht₂
      exact ⟨[], B, C, by simp [h, List.append_assoc]⟩
    · exact absurd (hsort.1 a₁ ht₁) (lt_asymm hlt)
    · obtain ⟨A, B, C, h⟩ := ih hsort.2 ht₁ ht₂
      exact ⟨f x ++ A, B, C, by simp [h, List.append_assoc]⟩

private lemma dfsSublist_slice {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n)) :
    ∃ pre suf : List (Option (Fin n)), dfsList T = pre ++ dfsSublist T x ++ suf := by
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  suffices ∀ d (y : Option (Fin n)), T.graph.dist y none = d →
      ∃ pre suf, dfsList T = pre ++ dfsSublist T y ++ suf from this _ x rfl
  intro d; induction d with
  | zero =>
    intro y hy; rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at hy
    rcases hy with rfl | hnr
    exacts [⟨[], [], by simp [dfsList]⟩, absurd (T.isTree.connected y none) hnr]
  | succ d ih =>
    intro y hy; have hne : y ≠ none := fun h ↦ by subst h; rw [SimpleGraph.dist_self] at hy; omega
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, y = some j :=
      match y, hne with | none, h => absurd rfl h | some j, _ => ⟨j, rfl⟩
    have hr : hFT.rootOf (some j) = none := Set.mem_singleton_iff.mp (hFT.rootOf_mem_roots _)
    have hdist := hFT.dist_forestParent_add_one (v := some j) (by simp); rw [hr] at hdist
    obtain ⟨pre₀, suf₀, hslice₀⟩ := ih (hFT.forestParent (some j)) (by omega)
    have hchild : hFT.IsChild (hFT.forestParent (some j)) (some j) :=
      (hFT.isChild_iff _ _).mpr ⟨by simp, rfl⟩
    rcases mem_dfsLeft_or_dfsRight hchild with hj | hj <;>
      obtain ⟨pre₁, suf₁, hs⟩ := list_flatMap_slice _ (fun c ↦ dfsSublist T (some c)) hj
    · exact ⟨pre₀ ++ pre₁, suf₁ ++ [hFT.forestParent (some j)] ++
        (dfsRight T (hFT.forestParent (some j))).flatMap (fun c ↦ dfsSublist T (some c)) ++ suf₀,
        by rw [hslice₀, dfsSublist_eq, hs]; simp only [List.append_assoc]⟩
    · exact ⟨pre₀ ++ (dfsLeft T (hFT.forestParent (some j))).flatMap
          (fun c ↦ dfsSublist T (some c)) ++ [hFT.forestParent (some j)] ++ pre₁, suf₁ ++ suf₀,
        by rw [hslice₀, dfsSublist_eq, hs]; simp only [List.append_assoc]⟩

private lemma idxOf_lt_of_split {α : Type*} [BEq α] [LawfulBEq α]
    {L pre suf : List α} (hL : L = pre ++ suf) (hnd : L.Nodup)
    {a b : α} (ha : a ∈ pre) (hb : b ∈ suf) : L.idxOf a < L.idxOf b := by
  subst hL; have hnd' := List.nodup_append.mp hnd
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem fun h ↦ hnd'.2.2 b h b hb rfl]
  have := List.idxOf_lt_length_iff.mpr ha; omega

/-- Every hook of `T` forms a contiguous interval under `dfsEquiv T`. -/
theorem hook_contiguous_dfsEquiv {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n))
    {a b c : Option (Fin n)} (ha : a ∈ (T.isTree.isRootedForest_singleton none).hook x)
    (hb : b ∈ (T.isTree.isRootedForest_singleton none).hook x)
    (hle₁ : dfsEquiv T a ≤ dfsEquiv T c) (hle₂ : dfsEquiv T c ≤ dfsEquiv T b) :
    c ∈ (T.isTree.isRootedForest_singleton none).hook x := by
  classical
  obtain ⟨pre, suf, hslice⟩ := dfsSublist_slice T x
  rw [SimpleGraph.IsRootedForest.mem_hook, ← mem_dfsSublist] at ha hb ⊢
  have hnd := nodup_dfsList T; have hc_mem := mem_dfsList T c; rw [hslice] at hc_mem
  rcases List.mem_append.mp hc_mem with hpm | hs
  · rcases List.mem_append.mp hpm with hp | hm
    · exact absurd (idxOf_lt_of_split (by rw [hslice, List.append_assoc]) hnd hp
        (List.mem_append_left suf ha)) (not_lt_of_ge hle₁)
    · exact hm
  · exact absurd (idxOf_lt_of_split hslice hnd (List.mem_append_right pre hb) hs)
      (not_lt_of_ge hle₂)

private lemma dfsEquiv_lt_of_slice_split {n : ℕ} (T : EdgeLabelledTree n)
    {x : Option (Fin n)} {pre suf : List (Option (Fin n))}
    (hslice : dfsSublist T x = pre ++ suf) {a b : Option (Fin n)}
    (ha : a ∈ pre) (hb : b ∈ suf) : dfsEquiv T a < dfsEquiv T b := by
  classical
  obtain ⟨P, S, hL⟩ := dfsSublist_slice T x
  exact idxOf_lt_of_split (by rw [hL, hslice]; simp only [List.append_assoc])
    (nodup_dfsList T) (List.mem_append_right P ha) (List.mem_append_left S hb)

private lemma dfsEquiv_lt_of_flatMap_split {n : ℕ} (T : EdgeLabelledTree n)
    {x : Option (Fin n)} {P S : List (Option (Fin n))} {L : List (Fin n)}
    (hpw : L.Pairwise (· < ·))
    (hslice : dfsSublist T x = P ++ L.flatMap (fun j ↦ dfsSublist T (some j)) ++ S)
    {j₁ j₂ : Fin n} (hj₁ : j₁ ∈ L) (hj₂ : j₂ ∈ L) (hlt : j₁ < j₂) :
    dfsEquiv T (some j₁) < dfsEquiv T (some j₂) := by
  obtain ⟨A, B, C, hfm⟩ := list_flatMap_split_two (fun j ↦ dfsSublist T (some j)) hpw hj₁ hj₂ hlt
  have hsp : dfsSublist T x =
      (P ++ A ++ dfsSublist T (some j₁)) ++ (B ++ dfsSublist T (some j₂) ++ C ++ S) := by
    rw [hslice, hfm]; simp only [List.append_assoc]
  have hself : ∀ z : Option (Fin n), z ∈ dfsSublist T z := fun z ↦
    (mem_dfsSublist T z z).mpr ((T.isTree.isRootedForest_singleton none).isAncestor_refl z)
  exact dfsEquiv_lt_of_slice_split T hsp (List.mem_append_right _ (hself _))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (hself _))))

private lemma dfsEquiv_lt_dfsLeft {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n))
    {j₁ j₂ : Fin n} (hj₁ : j₁ ∈ dfsLeft T x) (hj₂ : j₂ ∈ dfsLeft T x) (hlt : j₁ < j₂) :
    dfsEquiv T (some j₁) < dfsEquiv T (some j₂) :=
  dfsEquiv_lt_of_flatMap_split T (pairwise_lt_dfsLeft T x)
    (by rw [dfsSublist_eq, List.nil_append, List.append_assoc]) hj₁ hj₂ hlt

private lemma dfsEquiv_lt_dfsRight {n : ℕ} (T : EdgeLabelledTree n) (x : Option (Fin n))
    {j₁ j₂ : Fin n} (hj₁ : j₁ ∈ dfsRight T x) (hj₂ : j₂ ∈ dfsRight T x) (hlt : j₁ < j₂) :
    dfsEquiv T (some j₁) < dfsEquiv T (some j₂) :=
  dfsEquiv_lt_of_flatMap_split T (pairwise_lt_dfsRight T x)
    (by rw [dfsSublist_eq]; exact (List.append_nil _).symm) hj₁ hj₂ hlt

/-- Any child `some j` with `i < j` precedes `some i` in `dfsEquiv T`. -/
theorem dfsEquiv_child_left {n : ℕ} (T : EdgeLabelledTree n) {i j : Fin n}
    (hc : (T.isTree.isRootedForest_singleton none).IsChild (some i) (some j)) (hlt : i < j) :
    dfsEquiv T (some j) < dfsEquiv T (some i) := by
  have hsp : dfsSublist T (some i) =
      (dfsLeft T (some i)).flatMap (fun k ↦ dfsSublist T (some k)) ++
        ([some i] ++ (dfsRight T (some i)).flatMap (fun k ↦ dfsSublist T (some k))) := by
    rw [dfsSublist_eq, List.append_assoc]
  exact dfsEquiv_lt_of_slice_split T hsp
    (List.mem_flatMap.mpr ⟨j, (mem_dfsKids T (some i) (i < ·) j).mpr ⟨hc, hlt⟩,
      (mem_dfsSublist T _ _).mpr ((T.isTree.isRootedForest_singleton none).isAncestor_refl _)⟩)
    (List.mem_append_left _ (List.mem_singleton_self _))

/-- Any child `some j` with `j < i` succeeds `some i` in `dfsEquiv T`. -/
theorem dfsEquiv_child_right {n : ℕ} (T : EdgeLabelledTree n) {i j : Fin n}
    (hc : (T.isTree.isRootedForest_singleton none).IsChild (some i) (some j)) (hlt : j < i) :
    dfsEquiv T (some i) < dfsEquiv T (some j) :=
  dfsEquiv_lt_of_slice_split T (x := some i) (dfsSublist_eq T (some i))
    (List.mem_append_right _ (List.mem_singleton_self _))
    (List.mem_flatMap.mpr ⟨j, (mem_dfsKids T (some i) (· < i) j).mpr ⟨hc, hlt⟩,
      (mem_dfsSublist T _ _).mpr ((T.isTree.isRootedForest_singleton none).isAncestor_refl _)⟩)

private lemma parent_mem_hook_of_mem_hook_of_ne {V : Type*} [Fintype V] {T : SimpleGraph V}
    {roots : Set V} (hF : T.IsRootedForest roots) {w z : V} (hz : z ∈ hF.hook w) (hne : z ≠ w) :
    hF.forestParent z ∈ hF.hook w := by
  rw [hF.mem_hook, hF.isAncestor_iff] at hz ⊢
  rcases hz with ⟨_ | m, hm⟩
  exacts [absurd hm hne, ⟨m, by rwa [Function.iterate_succ_apply] at hm⟩]

private lemma archOfTree_noncrossing_aux {n : ℕ} (T : EdgeLabelledTree n)
    (e₁ : Fin n) {z z' : Option (Fin n)} (hadj : T.graph.Adj z z')
    (hlt : dfsMin T e₁ < dfsEquiv T z) (hgt : dfsEquiv T z < dfsMax T e₁) :
    dfsEquiv T z' ≤ dfsMax T e₁ := by
  dsimp only [dfsMin, dfsMax] at hlt hgt ⊢
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  let pos := dfsEquiv T; let u : Option (Fin n) := some e₁; let v := hFT.forestParent u
  have hne_uv : ∀ w, pos w = pos u ∨ pos w = pos v → z ≠ w := fun w hw heq ↦ by
    subst heq; rcases le_total (pos u) (pos v) with huv | huv
    · rw [min_eq_left huv] at hlt; rw [max_eq_right huv] at hgt
      rcases hw with h | h <;> rw [h] at hlt hgt <;>
        first | exact lt_irrefl _ hlt | exact lt_irrefl _ hgt
    · rw [min_eq_right huv] at hlt; rw [max_eq_left huv] at hgt
      rcases hw with h | h <;> rw [h] at hlt hgt <;>
        first | exact lt_irrefl _ hlt | exact lt_irrefl _ hgt
  have hzu : z ≠ u := hne_uv u (Or.inl rfl); have hzv : z ≠ v := hne_uv v (Or.inr rfl)
  have hz_v : z ∈ hFT.hook v := by
    have hu_hook : u ∈ hFT.hook v := (hFT.mem_hook _ _).mpr ((hFT.isAncestor_iff _ _).mpr ⟨1, rfl⟩)
    rcases le_total (pos u) (pos v) with huv | huv
    · rw [min_eq_left huv] at hlt; rw [max_eq_right huv] at hgt
      exact hook_contiguous_dfsEquiv T v hu_hook (hFT.self_mem_hook v) hlt.le hgt.le
    · rw [min_eq_right huv] at hlt; rw [max_eq_left huv] at hgt
      exact hook_contiguous_dfsEquiv T v (hFT.self_mem_hook v) hu_hook hlt.le hgt.le
  have hex : ∃ w : Option (Fin n), z ∈ hFT.hook w ∧
      (hFT.forestParent w = u ∨ hFT.forestParent w = v) ∧ u ∉ hFT.hook w ∧ v ∉ hFT.hook w := by
    by_cases hzu_hook : z ∈ hFT.hook u
    · obtain ⟨c, hc, hzc⟩ := (hFT.isAncestor_iff_eq_or_exists_isChild u z).mp
        ((hFT.mem_hook u z).mp hzu_hook) |>.resolve_left hzu.symm
      refine ⟨c, (hFT.mem_hook c z).mpr hzc, Or.inl hc.forestParent_eq,
        fun hm ↦ hc.ne (hc.isAncestor.antisymm ((hFT.mem_hook c u).mp hm)), fun hm ↦
        (hFT.adj_forestParent_of_notMem_roots (v := u) (by simp)).ne
          ((hc.isAncestor.trans ((hFT.mem_hook c v).mp hm)).antisymm
            ((hFT.isAncestor_iff _ _).mpr ⟨1, rfl⟩))⟩
    · obtain ⟨j, hj, hzj⟩ := (hFT.isAncestor_iff_eq_or_exists_isChild v z).mp
        ((hFT.mem_hook v z).mp hz_v) |>.resolve_left hzv.symm
      have hju : j ≠ u := fun h ↦ hzu_hook ((hFT.mem_hook u z).mpr (h ▸ hzj))
      refine ⟨j, (hFT.mem_hook j z).mpr hzj, Or.inr hj.forestParent_eq, fun hm ↦ hju
        (hj.isAncestor_unique ((hFT.isChild_iff v u).mpr ⟨by simp, rfl⟩)
          ((hFT.mem_hook j u).mp hm) (hFT.isAncestor_refl u)),
        fun hm ↦ hj.ne (hj.isAncestor.antisymm ((hFT.mem_hook j v).mp hm))⟩
  obtain ⟨w, hzw, hpw, hu_not, hv_not⟩ := hex
  have hbound : ∀ y ∈ hFT.hook w, pos y ≤ max (pos u) (pos v) := fun y hy ↦ by
    by_contra hgt_y; push Not at hgt_y
    rcases max_choice (pos u) (pos v) with hm | hm
    · exact hu_not (hook_contiguous_dfsEquiv T w hzw hy (hm ▸ hgt.le) (hm ▸ hgt_y.le))
    · exact hv_not (hook_contiguous_dfsEquiv T w hzw hy (hm ▸ hgt.le) (hm ▸ hgt_y.le))
  have hadj_par : hFT.forestParent z = z' ∨ hFT.forestParent z' = z := by
    have hfp : ∀ x, hFT.forestParent x = T.isTree.rootParent none x := fun x ↦ by
      by_cases hx : x = none
      · subst hx; rw [hFT.forestParent_of_mem_roots (Set.mem_singleton _), T.isTree.rootParent_self]
      · have hrx : hFT.rootOf x = none := Set.mem_singleton_iff.mp (hFT.rootOf_mem_roots x)
        refine (hFT.forestParent_eq_iff x _).mpr
          (Or.inr ⟨by rw [hrx]; exact hx, T.isTree.adj_rootParent_of_ne hx, ?_⟩)
        rw [hrx]; have := T.isTree.dist_rootParent_add_one hx; omega
    simpa only [hfp] using ((T.isTree.adj_iff_rootParent none z z').mp hadj).2
  rcases hadj_par with rfl | hpar
  · by_cases hzw_eq : z = w
    · rcases hpw with hwu | hwv
      · rw [hzw_eq, hwu]; exact le_max_left _ _
      · rw [hzw_eq, hwv]; exact le_max_right _ _
    · exact hbound _ (parent_mem_hook_of_mem_hook_of_ne hFT hzw hzw_eq)
  · exact hbound z' ((hFT.mem_hook w z').mpr
      (((hFT.mem_hook w z).mp hzw).trans ((hFT.isAncestor_iff _ _).mpr ⟨1, hpar⟩)))

private lemma if_min_max {α : Type*} [LinearOrder α] {a b x : α} (hab : a ≠ b)
    (hx : x = min a b ∨ x = max a b) :
    (if x = min a b then max a b else min a b) = if x = a then b else a := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp only [min_eq_left h.le, max_eq_right h.le]
  · simp only [min_eq_right h.le, max_eq_left h.le] at hx ⊢
    rcases hx with rfl | rfl <;> [simp [hab.symm]; simp [hab]]

private lemma if_dfsMin_dfsMax {n : ℕ} (T : EdgeLabelledTree n) (e : Fin n) (x : Option (Fin n))
    (hx : dfsEquiv T x = dfsMin T e ∨ dfsEquiv T x = dfsMax T e) :
    ∃ y : Option (Fin n),
      (if dfsEquiv T x = dfsMin T e then dfsMax T e else dfsMin T e) = dfsEquiv T y ∧
      ((x = some e ∧ y = (T.isTree.isRootedForest_singleton none).forestParent (some e)) ∨
       ((T.isTree.isRootedForest_singleton none).IsChild x (some e) ∧ y = some e)) := by
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n)); let pos := dfsEquiv T
  have hne := pos.injective.ne (hFT.adj_forestParent_of_notMem_roots (v := some e) (by simp)).ne
  have hif : (if pos x = dfsMin T e then dfsMax T e else dfsMin T e) =
      if pos x = pos (some e) then pos (hFT.forestParent (some e)) else pos (some e) :=
    if_min_max hne hx
  rw [hif]; by_cases hxe : x = some e
  · exact ⟨_, ite_eq_left_iff.mpr fun h ↦ absurd (congrArg pos hxe) h, Or.inl ⟨hxe, rfl⟩⟩
  · have hxp : x = hFT.forestParent (some e) := by
      rcases hx with h | h <;> dsimp only [dfsMin, dfsMax] at h
      · rcases min_choice (pos (some e)) (pos (hFT.forestParent (some e))) with hm | hm
        exacts [absurd (pos.injective (h.trans hm)) hxe, pos.injective (h.trans hm)]
      · rcases max_choice (pos (some e)) (pos (hFT.forestParent (some e))) with hm | hm
        exacts [absurd (pos.injective (h.trans hm)) hxe, pos.injective (h.trans hm)]
    exact ⟨some e, ite_eq_right_iff.mpr fun h ↦ absurd (pos.injective h) hxe,
      Or.inr ⟨(hFT.isChild_iff x (some e)).mpr ⟨by simp, hxp.symm⟩, rfl⟩⟩

private lemma ccwInc_dfsEquiv {n : ℕ} (T : EdgeLabelledTree n) {e₁ e₂ : Fin n}
    {v : Fin (n + 1)} (he : e₁ < e₂)
    (hv₁ : v = dfsMin T e₁ ∨ v = dfsMax T e₁) (hv₂ : v = dfsMin T e₂ ∨ v = dfsMax T e₂) :
    ccwLt v (if v = dfsMin T e₁ then dfsMax T e₁ else dfsMin T e₁)
      (if v = dfsMin T e₂ then dfsMax T e₂ else dfsMin T e₂) := by
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n)); let pos := dfsEquiv T
  obtain ⟨x, rfl⟩ := pos.surjective v
  obtain ⟨y₁, hy₁, hrel₁⟩ := if_dfsMin_dfsMax T e₁ x hv₁
  obtain ⟨y₂, hy₂, hrel₂⟩ := if_dfsMin_dfsMax T e₂ x hv₂
  rw [hy₁, hy₂]
  have hy_ne : ∀ {e y}, ((x = some e ∧ y = hFT.forestParent (some e)) ∨
      (hFT.IsChild x (some e) ∧ y = some e)) → pos y ≠ pos x := fun {e y} h ↦ pos.injective.ne <| by
    rcases h with ⟨rfl, rfl⟩ | ⟨hc, rfl⟩
    exacts [(hFT.adj_forestParent_of_notMem_roots (v := some e) (by simp)).ne', hc.ne.symm]
  cases x with
  | none =>
    rw [dfsEquiv_none_eq_zero, ccwLt_zero]
    rcases hrel₁ with ⟨h0, _⟩ | ⟨hc₁, rfl⟩; · cases h0
    rcases hrel₂ with ⟨h0, _⟩ | ⟨hc₂, rfl⟩; · cases h0
    exact dfsEquiv_lt_dfsRight T none ((mem_dfsKids T none _ e₁).mpr ⟨hc₁, trivial⟩)
      ((mem_dfsKids T none _ e₂).mpr ⟨hc₂, trivial⟩) he
  | some i =>
    rw [ccwLt_iff_of_ne (hy_ne hrel₁) (hy_ne hrel₂)]
    have hp_not : ∀ e : Fin n, hFT.forestParent (some e) ∉ hFT.hook (some e) := fun e hm ↦
      (hFT.adj_forestParent_of_notMem_roots (v := some e) (by simp)).ne
        (((hFT.isAncestor_iff (hFT.forestParent (some e)) (some e)).mpr ⟨1, rfl⟩).antisymm
          ((hFT.mem_hook _ _).mp hm)).symm
    rcases hrel₁ with ⟨hxe₁, rfl⟩ | ⟨hc₁, rfl⟩
    · obtain rfl : e₁ = i := Option.some.inj hxe₁.symm
      rcases hrel₂ with ⟨hxe₂, rfl⟩ | ⟨hc₂, rfl⟩
      · exact absurd (Option.some.inj hxe₂.symm) he.ne.symm
      · have hlt_y₂ := dfsEquiv_child_left T hc₂ he
        rcases lt_or_gt_of_ne (hy_ne (Or.inl ⟨rfl, rfl⟩)).symm with hxp | hpx
        · exact Or.inl ⟨hxp, hlt_y₂⟩
        · refine Or.inr ⟨iff_of_false (not_lt_of_gt hpx) (not_lt_of_gt hlt_y₂), by_contra fun hle ↦
            hp_not e₁ (hook_contiguous_dfsEquiv T (some e₁)
              ((hFT.mem_hook _ _).mpr hc₂.isAncestor) (hFT.self_mem_hook _) (not_lt.mp hle) hpx.le)⟩
    · rcases hrel₂ with ⟨hxe₂, rfl⟩ | ⟨hc₂, rfl⟩
      · obtain rfl : e₂ = i := Option.some.inj hxe₂.symm
        have hlt_y₁ := dfsEquiv_child_right T hc₁ he
        rcases lt_or_gt_of_ne (hy_ne (Or.inl ⟨rfl, rfl⟩)).symm with hxp | hpx
        · refine Or.inr ⟨iff_of_true hlt_y₁ hxp, by_contra fun hle ↦ hp_not e₂
            (hook_contiguous_dfsEquiv T (some e₂) (hFT.self_mem_hook _)
              ((hFT.mem_hook _ _).mpr hc₁.isAncestor) hxp.le (not_lt.mp hle))⟩
        · exact Or.inl ⟨hlt_y₁, hpx⟩
      · rcases lt_or_gt_of_ne (fun h ↦ hc₁.ne (congrArg some h.symm)) with he₁i | hie₁ <;>
          rcases lt_or_gt_of_ne (fun h ↦ hc₂.ne (congrArg some h.symm)) with he₂i | hie₂
        · exact Or.inr ⟨iff_of_true (dfsEquiv_child_right T hc₁ he₁i)
            (dfsEquiv_child_right T hc₂ he₂i), dfsEquiv_lt_dfsRight T (some i)
            ((mem_dfsKids T (some i) (· < i) e₁).mpr ⟨hc₁, he₁i⟩)
            ((mem_dfsKids T (some i) (· < i) e₂).mpr ⟨hc₂, he₂i⟩) he⟩
        · exact Or.inl ⟨dfsEquiv_child_right T hc₁ he₁i, dfsEquiv_child_left T hc₂ hie₂⟩
        · exact absurd (lt_trans hie₁ (lt_trans he he₂i)) (lt_irrefl i)
        · exact Or.inr ⟨iff_of_false (not_lt_of_gt (dfsEquiv_child_left T hc₁ hie₁))
            (not_lt_of_gt (dfsEquiv_child_left T hc₂ hie₂)), dfsEquiv_lt_dfsLeft T (some i)
            ((mem_dfsKids T (some i) (i < ·) e₁).mpr ⟨hc₁, hie₁⟩)
            ((mem_dfsKids T (some i) (i < ·) e₂).mpr ⟨hc₂, hie₂⟩) he⟩

/-- Unordered endpoint pair `s(min a b, max a b)` equals `s(a, b)`. -/
theorem sym2_min_max {α : Type*} [LinearOrder α] (a b : α) :
    s(min a b, max a b) = s(a, b) := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- Graph isomorphism between `T.graph` and `archGraphOf l r` induced by an endpoint-matching
vertex bijection. -/
noncomputable def graphIsoOfEndpoints {n : ℕ} (T : EdgeLabelledTree n)
    {l r : Fin n → Fin (n + 1)} (f : Option (Fin n) ≃ Fin (n + 1))
    (hsym : ∀ e : Fin n, s(l e, r e) =
      s(f (some e), f ((T.isTree.isRootedForest_singleton none).forestParent (some e)))) :
    T.graph ≃g archGraphOf l r where
  toEquiv := f
  map_rel_iff' := by
    intro x y
    let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
    rw [archGraphOf_adj]; refine ⟨fun ⟨_, e, h⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · have hadj := hFT.adj_forestParent_of_notMem_roots (v := some e) (by simp)
      have heq : s(f x, f y) = s(f (some e), f (hFT.forestParent (some e))) := by
        rw [← hsym e]; rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · rw [hx, hy]
        · rw [hx, hy, Sym2.eq_swap]
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [f.injective h1, f.injective h2]
      exacts [hadj, hadj.symm]
    · have hmem := T.graph.mem_edgeSet.mpr hxy
      let e := T.edgeEquiv.symm ⟨s(x, y), hmem⟩
      have he_eq := (T.edgeEquiv_apply_coe e).symm.trans
        (congrArg Subtype.val (T.edgeEquiv.apply_symm_apply ⟨s(x, y), hmem⟩))
      have he_pos : s(l e, r e) = s(f x, f y) := by
        rw [hsym e]; rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
        · rw [← h1, ← h2, Sym2.eq_swap]
      refine ⟨f.injective.ne hxy.ne, e, ?_⟩
      rcases Sym2.eq_iff.mp he_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩]

/-- Canonical planar DFS layout `EdgeLabelledTree n → ArchDiagram n`. -/
noncomputable def archOfTree {n : ℕ} (T : EdgeLabelledTree n) : ArchDiagram n :=
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n)); let pos := dfsEquiv T
  let l := dfsMin T; let r := dfsMax T
  have hlt : ∀ e : Fin n, l e < r e := fun e ↦ min_lt_max.mpr
    (pos.injective.ne (hFT.adj_forestParent_of_notMem_roots (v := some e) (by simp)).ne)
  have hsym : ∀ e : Fin n, s(l e, r e) = s(pos (some e), pos (hFT.forestParent (some e))) :=
    fun _ ↦ sym2_min_max _ _
  have hnoncross : ∀ e₁ e₂ : Fin n, ¬ (l e₁ < l e₂ ∧ l e₂ < r e₁ ∧ r e₁ < r e₂) := by
    intro e₁ e₂ ⟨h1, h2, h3⟩
    have hadj : T.graph.Adj (pos.symm (l e₂)) (pos.symm (r e₂)) := by
      have hadj_e := hFT.adj_forestParent_of_notMem_roots (v := some e₂) (by simp)
      rcases Sym2.eq_iff.mp (hsym e₂) with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;>
        rw [hL, hR, pos.symm_apply_apply, pos.symm_apply_apply]
      exacts [hadj_e, hadj_e.symm]
    have hres := archOfTree_noncrossing_aux T e₁ hadj
      (by rw [pos.apply_symm_apply]; exact h1) (by rw [pos.apply_symm_apply]; exact h2)
    rw [pos.apply_symm_apply] at hres; exact not_le_of_gt h3 hres
  ⟨l, r, hlt, hnoncross, fun hv₁ hv₂ he ↦ ccwInc_dfsEquiv T he hv₁ hv₂,
    (SimpleGraph.Iso.isTree_iff (graphIsoOfEndpoints T pos hsym).symm).mpr T.isTree⟩

/-- Left endpoints of `archOfTree T` agree with `dfsMin T`. -/
@[simp, grind =] theorem archOfTree_leftEnd {n : ℕ} (T : EdgeLabelledTree n) :
    (archOfTree T).leftEnd = dfsMin T := by rfl

/-- Right endpoints of `archOfTree T` agree with `dfsMax T`. -/
@[simp, grind =] theorem archOfTree_rightEnd {n : ℕ} (T : EdgeLabelledTree n) :
    (archOfTree T).rightEnd = dfsMax T := by rfl

/-- Pointwise evaluation of `graphIsoOfEndpoints`. -/
@[simp, grind =] theorem graphIsoOfEndpoints_apply {n : ℕ} (T : EdgeLabelledTree n)
    {l r : Fin n → Fin (n + 1)} (f : Option (Fin n) ≃ Fin (n + 1))
    (hsym : ∀ e : Fin n, s(l e, r e) =
      s(f (some e), f ((T.isTree.isRootedForest_singleton none).forestParent (some e))))
    (x : Option (Fin n)) : graphIsoOfEndpoints T f hsym x = f x := by rfl

/-- Graph isomorphism `T.graph ≃g (archOfTree T).graph` given by `dfsEquiv T`. -/
noncomputable def archOfTreeIso {n : ℕ} (T : EdgeLabelledTree n) :
    T.graph ≃g (archOfTree T).graph where
  toEquiv := dfsEquiv T
  map_rel_iff' {x y} := by
    rw [ArchDiagram.graph_def, archOfTree_leftEnd, archOfTree_rightEnd]
    exact (graphIsoOfEndpoints T (dfsEquiv T) fun _ ↦ sym2_min_max _ _).map_rel_iff

/-- Pointwise evaluation of `archOfTreeIso T`. -/
@[simp, grind =] theorem archOfTreeIso_apply {n : ℕ} (T : EdgeLabelledTree n)
    (x : Option (Fin n)) : archOfTreeIso T x = dfsEquiv T x := by rfl

/-- At the root `none`, `dfsLeft T none` is empty. -/
@[simp, grind =] theorem dfsLeft_none {n : ℕ} (T : EdgeLabelledTree n) :
    dfsLeft T none = [] := by rfl

/-- Membership in `dfsLeft T (some i)` characterizes child edges `j > i`. -/
@[simp, grind =] theorem mem_dfsLeft_some {n : ℕ} (T : EdgeLabelledTree n) (i j : Fin n) :
    j ∈ dfsLeft T (some i) ↔
      (T.isTree.isRootedForest_singleton none).IsChild (some i) (some j) ∧ i < j :=
  mem_dfsKids T (some i) (i < ·) j

/-- Membership in `dfsRight T (some i)` characterizes child edges `j < i`. -/
@[simp, grind =] theorem mem_dfsRight_some {n : ℕ} (T : EdgeLabelledTree n) (i j : Fin n) :
    j ∈ dfsRight T (some i) ↔
      (T.isTree.isRootedForest_singleton none).IsChild (some i) (some j) ∧ j < i :=
  mem_dfsKids T (some i) (· < i) j

/-- Definitional unfolding of `dfsList`. -/
theorem dfsList_def {n : ℕ} (T : EdgeLabelledTree n) :
    dfsList T = dfsSublist T none := by rfl

/-- Inverse evaluation of `dfsEquiv T` indexes directly into `dfsList T`. -/
@[simp, grind =] theorem dfsEquiv_symm_apply {n : ℕ} (T : EdgeLabelledTree n) (k : Fin (n + 1)) :
    (dfsEquiv T).symm k = (dfsList T)[k.1]'(by rw [length_dfsList]; exact k.2) := by rfl

end Papers.arxiv_2110_13906
