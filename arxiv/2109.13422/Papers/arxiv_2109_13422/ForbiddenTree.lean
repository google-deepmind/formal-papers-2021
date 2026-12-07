module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Hat guessing number and
   guaranteed subgraphs", arXiv:2109.13422, https://arxiv.org/abs/2109.13422. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2109.13422/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2109_13422.DegreeAndIndepSet
public import Papers.arxiv_2109_13422.TreedepthAndDirac

import Mathlib.Algebra.BigOperators.Fin

/-!
# Forbidden Tree Subgraphs, $t$-ary Tree Bounds, and Girth Open Questions

This module formalizes the forbidden-tree hat guessing bounds, guaranteed-tree-subgraph corollary,
and open-question implications of Peter Bradshaw, *On the hat guessing number and guaranteed
subgraphs* (`arXiv:2109.13422v2`), proved under standard Lean axioms:

1. **Folklore tree-containment and chromatic bound**: every finite tree $T$ embeds into any
   nonempty finite graph of minimum degree at least $|V(T)| - 1$, so every finite $T$-free graph
   is $(|V(T)| - 2)$-degenerate ($|V(T)| \ge 2$) and $(|V(T)| - 1)$-colorable.
2. **Canonical perfect $t$-ary trees, `IsKaryTreeOfHeight`, and universal tree embedding**:
   the carrier `KaryTreeVert h t` and graph `perfectKaryTree h t`, root distances, height $h$,
   child counts, vertex count $\sum_{i=0}^h t^i < 2 t^h$ ($t \ge 2$), the general predicate
   `IsKaryTreeOfHeight`, and embedding of every finite tree into some `perfectKaryTree h t`.
3. **Explicit $t$-ary tree bound and triple-exponential estimate**: `karyTreeHatBound h t`, greedy
   leaf-extension inside high degrees, sharp $(k - 1)$-class independent-set peeling, the bound
   $\mathrm{HG}(G) < N(h, t) < (e t)^{2^{4 t^h} t^{4 h t^h}}$, and uniform bounds in $\mathbb{N}$.
4. **Forbidden trees, forbidden forests, and guaranteed subgraphs**: uniform hat guessing bounds
   for finite $T$-free and forest-free graphs, and guaranteed tree/forest subgraphs in families of
   unbounded hat guessing number.
5. **Open questions on forbidden subgraphs and girth, plus concrete cyclic witness**:
   `ForbiddenSubgraphHatGuessingQuestion`, `LargeGirthHatGuessingQuestion` (and its finite `girth`
   equivalence), the unconditional acyclic direction, the girth-to-forbidden-subgraph reduction,
   and a connected cyclic $C_4$ witness forbidding the claw $K_{1,3}$.

## Main declarations

- `Papers.«arxiv-2109.13422».isContained_of_isTree_of_forall_card_sub_one_le_ncard_neighborSet`,
  `Papers.«arxiv-2109.13422».colorable_card_sub_one_of_free_isTree`,
  `Papers.«arxiv-2109.13422».chromaticNumber_le_card_sub_one_of_free_isTree`
- `Papers.«arxiv-2109.13422».KaryTreeVert`, `Papers.«arxiv-2109.13422».perfectKaryTree`,
  `Papers.«arxiv-2109.13422».perfectKaryTreeRoot`, `Papers.«arxiv-2109.13422».IsKaryTreeOfHeight`,
  `Papers.«arxiv-2109.13422».isTree_perfectKaryTree`,
  `Papers.«arxiv-2109.13422».rootedTreeHeight_perfectKaryTree`,
  `Papers.«arxiv-2109.13422».isKaryTreeOfHeight_perfectKaryTree`,
  `Papers.«arxiv-2109.13422».exists_isContained_perfectKaryTree_of_isTree`
- `Papers.«arxiv-2109.13422».karyTreeHatBound`,
  `Papers.«arxiv-2109.13422».free_perfectKaryTree_induce_highDegree`,
  `Papers.«arxiv-2109.13422».hatGuessingNumber_lt_pow_pow_of_colorable`,
  `Papers.«arxiv-2109.13422».hatGuessingNumber_lt_karyTreeHatBound`,
  `Papers.«arxiv-2109.13422».karyTreeHatBound_eq_exp_prod`,
  `Papers.«arxiv-2109.13422».karyTreeHatBound_le_exp_sum`,
  `Papers.«arxiv-2109.13422».karyTreeHatBound_lt_triple_exp`,
  `Papers.«arxiv-2109.13422».hatGuessingNumber_lt_triple_exp_of_free_perfectKaryTree`,
  `Papers.«arxiv-2109.13422».exists_hatGuessingNumber_lt_of_free_perfectKaryTree`,
  `Papers.«arxiv-2109.13422».exists_hatGuessingNumber_lt_of_free_karyTree`
- `Papers.«arxiv-2109.13422».exists_hatGuessingNumber_le_of_free_isTree`,
  `Papers.«arxiv-2109.13422».exists_hatGuessingNumber_le_of_not_nonempty_copy`,
  `Papers.«arxiv-2109.13422».exists_hatGuessingNumber_le_of_free_isAcyclic`,
  `Papers.«arxiv-2109.13422».exists_isContained_of_unbounded_hatGuessingNumber_isTree`
- `Papers.«arxiv-2109.13422».ForbiddenSubgraphHatGuessingQuestion`,
  `Papers.«arxiv-2109.13422».LargeGirthHatGuessingQuestion`,
  `Papers.«arxiv-2109.13422».largeGirthHatGuessingQuestion_iff_girth`,
  `Papers.«arxiv-2109.13422».bounded_hatGuessingNumber_of_isAcyclic`,
  `Papers.«arxiv-2109.13422».forbiddenSubgraphQuestion_of_largeGirthQuestion`,
  `Papers.«arxiv-2109.13422».cycleGraph_four_forbiddenTree_witness`

## Source correspondence

Corresponds to `Hats_forbiddden_tree.tex`:
- Section 1, line 86, Theorem 1.1 (`\label{thm:main}`, lines 90–93), and line 105:
  `exists_isContained_of_unbounded_hatGuessingNumber_isTree`,
  `exists_hatGuessingNumber_le_of_free_isTree`, `exists_hatGuessingNumber_le_of_free_isAcyclic`,
  `colorable_card_sub_one_of_free_isTree`, `chromaticNumber_le_card_sub_one_of_free_isTree`.
- Section 2, line 124, Theorem 2.2 (`\label{thm:t-ary}`, lines 125–141), and Equation `(\ref{Nht})`
  (lines 145–148): `KaryTreeVert`, `perfectKaryTree`, `IsKaryTreeOfHeight`,
  `exists_isContained_perfectKaryTree_of_isTree`, `karyTreeHatBound`,
  `free_perfectKaryTree_induce_highDegree`, `hatGuessingNumber_lt_karyTreeHatBound`,
  `karyTreeHatBound_eq_exp_prod`, `karyTreeHatBound_lt_triple_exp`,
  `exists_hatGuessingNumber_lt_of_free_karyTree`.
- Section 4, Question 4.1 (`\label{q:H}`, lines 267–270), Question 4.2 (`\label{q:girth}`,
  lines 273–276), and line 277: `ForbiddenSubgraphHatGuessingQuestion`,
  `LargeGirthHatGuessingQuestion`, `largeGirthHatGuessingQuestion_iff_girth`,
  `bounded_hatGuessingNumber_of_isAcyclic`, `forbiddenSubgraphQuestion_of_largeGirthQuestion`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2109_13422

/-! ### 1. Folklore Tree-Containment Lemma and Chromatic Bound -/

private lemma card_toFinset_eq_ncard {α : Type*} [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] :
    s.toFinset.card = s.ncard := by
  rw [← Set.ncard_coe_finset, Set.coe_toFinset]

/-- **Folklore minimum-degree tree-containment lemma**: every finite tree $T$ embeds as a subgraph
into any nonempty finite graph $H$ in which every vertex has at least $|V(T)| - 1$ neighbors. -/
theorem isContained_of_isTree_of_forall_card_sub_one_le_ncard_neighborSet {W U : Type*}
    [Finite W] [Finite U] [Nonempty U] {T : SimpleGraph W} {H : SimpleGraph U}
    (hT : T.IsTree) (hdeg : ∀ u : U, Nat.card W - 1 ≤ (H.neighborSet u).ncard) :
    T ⊑ H := by
  cases nonempty_fintype W
  cases nonempty_fintype U
  have aux : ∀ (n : ℕ) {X : Type _} [Fintype X] {S : SimpleGraph X},
      Fintype.card X = n → S.IsTree →
      (∀ u : U, n - 1 ≤ (H.neighborSet u).ncard) → S ⊑ H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X _ S hcard hS hdegS
      classical
      by_cases hn1 : n ≤ 1
      · have _ : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn1)
        obtain ⟨u₀⟩ := ‹Nonempty U›
        exact ⟨⟨⟨fun _ ↦ u₀, fun hadj ↦ (hadj.ne (Subsingleton.elim _ _)).elim⟩,
          fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
      · obtain ⟨r⟩ := hS.connected.nonempty
        obtain ⟨v, hvr, _, _, hno_desc, _, _, hS', _, _⟩ :=
          exists_max_dist_leaf (by omega : 1 < Fintype.card X) hS r
        let p : X := hS.treeParent r v
        have hpar : hS.IsChild r p v := hS.isChild_treeParent hvr
        have hpv : p ≠ v := hpar.ne
        have hadj_v_iff : ∀ w : X, S.Adj w v ↔ w = p := fun w ↦
          ⟨fun hadj ↦ ((hS.adj_iff_isChild_or_isChild (o := r)).mp hadj).elim
            (fun hwv ↦ hwv.unique_parent hpar)
            (fun hvw ↦ (hvw.ne (hno_desc w hvw.isAncestor).symm).elim),
            fun hwp ↦ hwp ▸ hpar.adj⟩
        let X' : Set X := {w : X | w ≠ v}
        have hX'_fin : X'.toFinset = Finset.univ.erase v := by ext w; simp [X']
        have hcard' : Fintype.card X' = n - 1 := by
          rw [← Set.toFinset_card, hX'_fin, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, hcard]
        obtain ⟨f'⟩ := ih (n - 1) (by omega) hcard' hS'
          (fun u ↦ (by omega : (n - 1) - 1 ≤ n - 1).trans (hdegS u))
        have hf'_inj : Function.Injective f' := f'.injective
        let p' : X' := ⟨p, hpv⟩
        let up : U := f' p'
        let S_img : Finset U := Finset.univ.image f'
        have hup_mem : up ∈ S_img := Finset.mem_image_of_mem f' (Finset.mem_univ p')
        have hS_card : S_img.card = n - 1 := by
          rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcard']
        have herase_card : (S_img.erase up).card = n - 2 := by
          rw [Finset.card_erase_of_mem hup_mem, hS_card]; omega
        let N_fin : Finset U := (H.neighborSet up).toFinset
        have hN_card : n - 1 ≤ N_fin.card := by
          rw [card_toFinset_eq_ncard]; exact hdegS up
        obtain ⟨z, hzN, hz_not_erase⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card (by omega : (S_img.erase up).card < N_fin.card)
        have hadj_up_z : H.Adj up z := by simpa [N_fin] using hzN
        have hz_fresh : ∀ x : X', f' x ≠ z := by
          intro x hfx
          rw [← hfx] at hz_not_erase hadj_up_z
          by_cases hfx_up : f' x = up
          · exact hadj_up_z.ne hfx_up.symm
          · exact hz_not_erase
              (Finset.mem_erase.mpr ⟨hfx_up, Finset.mem_image_of_mem f' (Finset.mem_univ x)⟩)
        let f : X → U := fun w ↦ if hw : w = v then z else f' ⟨w, hw⟩
        have hf_inj : Function.Injective f := by
          intro w₁ w₂ hfw
          by_cases hw₁ : w₁ = v <;> by_cases hw₂ : w₂ = v
          · exact hw₁.trans hw₂.symm
          · simp only [f, hw₁, hw₂, ↓reduceDIte] at hfw
            exact (hz_fresh ⟨w₂, hw₂⟩ hfw.symm).elim
          · simp only [f, hw₁, hw₂, ↓reduceDIte] at hfw
            exact (hz_fresh ⟨w₁, hw₁⟩ hfw).elim
          · simp only [f, hw₁, hw₂, ↓reduceDIte] at hfw
            exact congrArg Subtype.val (hf'_inj hfw)
        have hf_hom : ∀ {w₁ w₂ : X}, S.Adj w₁ w₂ → H.Adj (f w₁) (f w₂) := by
          intro w₁ w₂ hadj
          by_cases hw₁ : w₁ = v <;> by_cases hw₂ : w₂ = v
          · exact (hadj.ne (hw₁.trans hw₂.symm)).elim
          · subst hw₁
            have hxp : (⟨w₂, hw₂⟩ : X') = p' := Subtype.ext ((hadj_v_iff w₂).mp hadj.symm)
            simp only [f, ↓reduceDIte, hw₂, hxp]; exact hadj_up_z.symm
          · subst hw₂
            have hxp : (⟨w₁, hw₁⟩ : X') = p' := Subtype.ext ((hadj_v_iff w₁).mp hadj)
            simp only [f, ↓reduceDIte, hw₁, hxp]; exact hadj_up_z
          · simp only [f, hw₁, hw₂, ↓reduceDIte]
            exact f'.toHom.map_adj (SimpleGraph.induce_adj.mpr hadj)
        exact ⟨⟨⟨f, hf_hom⟩, hf_inj⟩⟩
  rw [Nat.card_eq_fintype_card] at hdeg
  exact aux (Fintype.card W) rfl hT hdeg

/-- Every $T$-free graph (where $T$ is a finite tree on at least $2$ vertices) is
$(|V(T)| - 2)$-subgraph-degenerate. -/
theorem isSubgraphDegenerate_card_sub_two_of_free_isTree {V W : Type*} [Finite W]
    {G : SimpleGraph V} {T : SimpleGraph W} (hcard : 2 ≤ Nat.card W) (hT : T.IsTree)
    (hfree : T.Free G) : G.IsSubgraphDegenerate (Nat.card W - 2) := by
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S hSfin hSne
  by_contra! hall
  have _ : Finite S := hSfin.to_subtype
  have _ : Nonempty S := hSne.to_subtype
  have hdeg : ∀ u : S, Nat.card W - 1 ≤ ((G.induce S).neighborSet u).ncard := by
    intro u
    have himg : Subtype.val '' (G.induce S).neighborSet u = {w ∈ S | G.Adj u.1 w} := by
      ext w
      exact ⟨fun ⟨⟨_, hw⟩, hadj, rfl⟩ ↦ ⟨hw, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
    have hgt := hall u.1 u.2
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective] at hgt
    omega
  exact hfree ((isContained_of_isTree_of_forall_card_sub_one_le_ncard_neighborSet hT hdeg).trans
    ⟨SimpleGraph.Copy.induce G S⟩)

/-- **Folklore tree-free colorability bound**: if $T$ is a finite tree and $G$ is a finite $T$-free
graph, then $G$ is $(|V(T)| - 1)$-colorable. -/
theorem colorable_card_sub_one_of_free_isTree {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) (hfree : T.Free G) :
    G.Colorable (Nat.card W - 1) := by
  by_cases hcard : 2 ≤ Nat.card W
  · have hdeg := isSubgraphDegenerate_card_sub_two_of_free_isTree hcard hT hfree
    exact (by omega : Nat.card W - 2 + 1 = Nat.card W - 1) ▸ hdeg.colorable_of_finite
  · have _ : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have _ : IsEmpty V := by
      by_contra hne
      obtain ⟨v₀⟩ := not_isEmpty_iff.mp hne
      exact hfree ⟨⟨⟨fun _ ↦ v₀, fun hadj ↦ (hadj.ne (Subsingleton.elim _ _)).elim⟩,
        fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
    rw [show Nat.card W - 1 = 0 by omega]
    exact SimpleGraph.Colorable.of_isEmpty 0

/-- **Folklore tree-free chromatic number bound**: every finite $T$-free graph ($T$ a finite tree)
has chromatic number at most $|V(T)| - 1$. -/
theorem chromaticNumber_le_card_sub_one_of_free_isTree {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) (hfree : T.Free G) :
    G.chromaticNumber ≤ (Nat.card W - 1 : ℕ) :=
  (colorable_card_sub_one_of_free_isTree hT hfree).chromaticNumber_le

/-! ### 2. Canonical Perfect $t$-ary Trees, `IsKaryTreeOfHeight`, and Universal Tree Embedding -/

/-- Vertex type of the canonical perfect $t$-ary tree of height $h$: pairs `⟨d, f⟩` consisting of
a depth `d : Fin (h + 1)` and a child-index tuple `f : Fin d.1 → Fin t`. -/
abbrev KaryTreeVert (h t : ℕ) : Type :=
  Σ d : Fin (h + 1), Fin d.1 → Fin t

/-- The canonical perfect $t$-ary tree of height $h$ on `KaryTreeVert h t`: two vertices are
adjacent iff one has depth $d < h$ with tuple $f : \mathrm{Fin}\;d \to \mathrm{Fin}\;t$ and the
other has depth $d + 1$ with tuple $g : \mathrm{Fin}\;(d + 1) \to \mathrm{Fin}\;t$ extending $f$
via $\forall i,\;g(i.\mathrm{castSucc}) = f(i)$. -/
def perfectKaryTree (h t : ℕ) : SimpleGraph (KaryTreeVert h t) where
  Adj x y :=
    ∃ (d : ℕ) (hd : d < h) (f : Fin d → Fin t) (g : Fin (d + 1) → Fin t),
      ((x = ⟨⟨d, by omega⟩, f⟩ ∧ y = ⟨⟨d + 1, by omega⟩, g⟩) ∨
        (y = ⟨⟨d, by omega⟩, f⟩ ∧ x = ⟨⟨d + 1, by omega⟩, g⟩)) ∧
      ∀ i : Fin d, g i.castSucc = f i
  symm := ⟨by
    rintro x y ⟨d, hd, f, g, hxy, hfg⟩
    exact ⟨d, hd, f, g, hxy.symm, hfg⟩⟩
  loopless := ⟨by
    rintro x ⟨d, _, f, g, ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩, _⟩ <;>
      · have h1 := congrArg (fun z : KaryTreeVert h t ↦ z.1.1) hx₁
        have h2 := congrArg (fun z : KaryTreeVert h t ↦ z.1.1) hx₂
        dsimp only at h1 h2; omega⟩

/-- Definitional expansion of adjacency in `perfectKaryTree h t`. -/
theorem perfectKaryTree_adj_def (h t : ℕ) (x y : KaryTreeVert h t) :
    (perfectKaryTree h t).Adj x y =
      ∃ (d : ℕ) (hd : d < h) (f : Fin d → Fin t) (g : Fin (d + 1) → Fin t),
        ((x = ⟨⟨d, by omega⟩, f⟩ ∧ y = ⟨⟨d + 1, by omega⟩, g⟩) ∨
          (y = ⟨⟨d, by omega⟩, f⟩ ∧ x = ⟨⟨d + 1, by omega⟩, g⟩)) ∧
        ∀ i : Fin d, g i.castSucc = f i := rfl

/-- Characterization of adjacency in `perfectKaryTree h t`. -/
@[simp, grind =]
theorem perfectKaryTree_adj (h t : ℕ) (x y : KaryTreeVert h t) :
    (perfectKaryTree h t).Adj x y ↔
      ∃ (d : ℕ) (hd : d < h) (f : Fin d → Fin t) (g : Fin (d + 1) → Fin t),
        ((x = ⟨⟨d, by omega⟩, f⟩ ∧ y = ⟨⟨d + 1, by omega⟩, g⟩) ∨
          (y = ⟨⟨d, by omega⟩, f⟩ ∧ x = ⟨⟨d + 1, by omega⟩, g⟩)) ∧
        ∀ i : Fin d, g i.castSucc = f i := Iff.rfl

/-- Coordinate characterization of adjacency in `perfectKaryTree h t` in terms of depth increments
and prefix agreement. -/
theorem perfectKaryTree_adj_iff_step {h t : ℕ} {x y : KaryTreeVert h t} :
    (perfectKaryTree h t).Adj x y ↔
      (∃ (hxy : y.1.1 = x.1.1 + 1), ∀ i : Fin x.1.1, y.2 ⟨i.1, by omega⟩ = x.2 i) ∨
      (∃ (hyx : x.1.1 = y.1.1 + 1), ∀ i : Fin y.1.1, x.2 ⟨i.1, by omega⟩ = y.2 i) := by
  rcases x with ⟨⟨dx, hdx⟩, fx⟩
  rcases y with ⟨⟨dy, hdy⟩, gy⟩
  rw [perfectKaryTree_adj]
  constructor
  · rintro ⟨d, hd, f, g, ⟨hx, hy⟩ | ⟨hy, hx⟩, hfg⟩
    · obtain rfl : dx = d := congrArg (fun z : KaryTreeVert h t ↦ z.1.1) hx
      obtain rfl : dy = dx + 1 := congrArg (fun z : KaryTreeVert h t ↦ z.1.1) hy
      obtain rfl : fx = f := eq_of_heq (Sigma.mk.inj_iff.mp hx).2
      obtain rfl : gy = g := eq_of_heq (Sigma.mk.inj_iff.mp hy).2
      exact .inl ⟨rfl, fun i ↦ hfg i⟩
    · obtain rfl : dy = d := congrArg (fun z : KaryTreeVert h t ↦ z.1.1) hy
      obtain rfl : dx = dy + 1 := congrArg (fun z : KaryTreeVert h t ↦ z.1.1) hx
      obtain rfl : gy = f := eq_of_heq (Sigma.mk.inj_iff.mp hy).2
      obtain rfl : fx = g := eq_of_heq (Sigma.mk.inj_iff.mp hx).2
      exact .inr ⟨rfl, fun i ↦ hfg i⟩
  · rintro (⟨hxy, hfg⟩ | ⟨hyx, hfg⟩)
    · dsimp only at hxy hfg; subst hxy
      exact ⟨dx, by omega, fx, gy, .inl ⟨rfl, rfl⟩, fun i ↦ hfg i⟩
    · dsimp only at hyx hfg; subst hyx
      exact ⟨dy, by omega, gy, fx, .inr ⟨rfl, rfl⟩, fun i ↦ hfg i⟩

instance (h t : ℕ) : DecidableRel (perfectKaryTree h t).Adj := fun x y ↦
  decidable_of_iff _ (perfectKaryTree_adj_iff_step (x := x) (y := y)).symm

/-- Canonical root vertex `⟨0, Fin.elim0⟩` of `perfectKaryTree h t` at depth $0$. -/
def perfectKaryTreeRoot (h t : ℕ) : KaryTreeVert h t := ⟨0, Fin.elim0⟩

/-- Definitional expansion of `perfectKaryTreeRoot`. -/
theorem perfectKaryTreeRoot_def (h t : ℕ) : perfectKaryTreeRoot h t = ⟨0, Fin.elim0⟩ := rfl

@[simp, grind =]
theorem perfectKaryTreeRoot_fst (h t : ℕ) : (perfectKaryTreeRoot h t).1 = 0 := rfl

private def karyPrefixVert {h t : ℕ} (x : KaryTreeVert h t) (k : ℕ) (hk : k ≤ x.1.1) :
    KaryTreeVert h t :=
  ⟨⟨k, lt_of_le_of_lt hk x.1.2⟩, fun i : Fin k ↦ x.2 ⟨i.1, lt_of_lt_of_le i.2 hk⟩⟩

private lemma karyPrefixVert_zero {h t : ℕ} (x : KaryTreeVert h t) :
    karyPrefixVert x 0 (Nat.zero_le _) = perfectKaryTreeRoot h t :=
  Sigma.ext rfl (heq_of_eq (funext fun i ↦ i.elim0))

private lemma karyPrefixVert_self {h t : ℕ} (x : KaryTreeVert h t) :
    karyPrefixVert x x.1.1 le_rfl = x := by
  rcases x with ⟨⟨d, hd⟩, f⟩; rfl

private lemma adj_karyPrefixVert_succ {h t : ℕ} (x : KaryTreeVert h t) {k : ℕ}
    (hk : k + 1 ≤ x.1.1) :
    (perfectKaryTree h t).Adj
      (karyPrefixVert x k (Nat.le_of_succ_le hk)) (karyPrefixVert x (k + 1) hk) :=
  perfectKaryTree_adj_iff_step.mpr (.inl ⟨rfl, fun _ ↦ rfl⟩)

private def karyRootWalk {h t : ℕ} (x : KaryTreeVert h t) :
    ∀ (k : ℕ) (hk : k ≤ x.1.1),
      (perfectKaryTree h t).Walk (perfectKaryTreeRoot h t) (karyPrefixVert x k hk)
  | 0, _ => SimpleGraph.Walk.nil.copy rfl (karyPrefixVert_zero x).symm
  | k + 1, hk =>
      (karyRootWalk x k (Nat.le_of_succ_le hk)).concat (adj_karyPrefixVert_succ x hk)

private lemma length_karyRootWalk {h t : ℕ} (x : KaryTreeVert h t) :
    ∀ (k : ℕ) (hk : k ≤ x.1.1), (karyRootWalk x k hk).length = k
  | 0, _ => by simp [karyRootWalk]
  | k + 1, hk => by simp [karyRootWalk, length_karyRootWalk x k (Nat.le_of_succ_le hk)]

/-- The canonical perfect $t$-ary tree `perfectKaryTree h t` is a tree. -/
theorem isTree_perfectKaryTree (h t : ℕ) : (perfectKaryTree h t).IsTree := by
  have hreach_root : ∀ x : KaryTreeVert h t,
      (perfectKaryTree h t).Reachable (perfectKaryTreeRoot h t) x := fun x ↦ by
    rw [← karyPrefixVert_self x]
    exact (karyRootWalk x x.1.1 le_rfl).reachable
  have hconn : (perfectKaryTree h t).Connected :=
    (SimpleGraph.connected_iff _).mpr
      ⟨fun x y ↦ (hreach_root x).symm.trans (hreach_root y), ⟨perfectKaryTreeRoot h t⟩⟩
  refine ⟨hconn, fun u c hc ↦ ?_⟩
  classical
  let D : Finset ℕ := c.support.toFinset.image (fun z : KaryTreeVert h t ↦ z.1.1)
  have hD_ne : D.Nonempty :=
    ⟨u.1.1, Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr c.start_mem_support, rfl⟩⟩
  obtain ⟨y, hy_mem, hy_max⟩ := Finset.mem_image.mp (Finset.max'_mem D hD_ne)
  have hy_supp : y ∈ c.support := List.mem_toFinset.mp hy_mem
  have hle_y : ∀ z ∈ c.support, z.1.1 ≤ y.1.1 := fun z hz ↦ by
    rw [hy_max]; exact Finset.le_max' D z.1.1 (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hz))
  let c' := c.rotate y hy_supp
  have hc' : c'.IsCycle := hc.rotate hy_supp
  have hz₁_adj : (perfectKaryTree h t).Adj y c'.snd := c'.adj_snd hc'.not_nil
  have hz₂_adj : (perfectKaryTree h t).Adj y c'.penultimate :=
    (c'.adj_penultimate hc'.not_nil).symm
  have hz₁_le : c'.snd.1.1 ≤ y.1.1 :=
    hle_y c'.snd ((c.mem_support_rotate_iff y hy_supp).mp (c'.getVert_mem_support 1))
  have hz₂_le : c'.penultimate.1.1 ≤ y.1.1 :=
    hle_y c'.penultimate
      ((c.mem_support_rotate_iff y hy_supp).mp (c'.getVert_mem_support (c'.length - 1)))
  have hpar_eq : ∀ {z : KaryTreeVert h t},
      (perfectKaryTree h t).Adj y z → z.1.1 ≤ y.1.1 →
      ∃ (hy_pos : 1 ≤ y.1.1), z = karyPrefixVert y (y.1.1 - 1) (by omega) := by
    intro z hadj hzle
    rcases y with ⟨⟨dy, hdy⟩, gy⟩
    rcases z with ⟨⟨dz, hdz⟩, fz⟩
    rcases perfectKaryTree_adj_iff_step.mp hadj with ⟨hzy, _⟩ | ⟨hyz, hfg⟩
    · dsimp only at hzy hzle; omega
    · dsimp only at hyz hfg
      subst hyz
      exact ⟨Nat.le_add_left 1 dz, Sigma.ext rfl (heq_of_eq (funext fun i ↦ (hfg i).symm))⟩
  obtain ⟨_, hz₁_eq⟩ := hpar_eq hz₁_adj hz₁_le
  obtain ⟨_, hz₂_eq⟩ := hpar_eq hz₂_adj hz₂_le
  exact hc'.snd_ne_penultimate (hz₁_eq.trans hz₂_eq.symm)

private lemma walk_depth_bound {h t : ℕ} {u v : KaryTreeVert h t}
    (p : (perfectKaryTree h t).Walk u v) : v.1.1 ≤ u.1.1 + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rcases perfectKaryTree_adj_iff_step.mp hab with ⟨hba, _⟩ | ⟨hab', _⟩ <;>
      · simp only [SimpleGraph.Walk.length_cons]; omega

/-- In `perfectKaryTree h t`, the distance from `perfectKaryTreeRoot h t` to any vertex `x` equals
its depth `x.1.1`. -/
theorem dist_perfectKaryTreeRoot (h t : ℕ) (x : KaryTreeVert h t) :
    (perfectKaryTree h t).dist (perfectKaryTreeRoot h t) x = x.1.1 := by
  apply le_antisymm
  · conv_lhs => rw [← karyPrefixVert_self x]
    exact (SimpleGraph.dist_le (karyRootWalk x x.1.1 le_rfl)).trans_eq
      (length_karyRootWalk x x.1.1 le_rfl)
  · obtain ⟨p, _, hp⟩ :=
      (isTree_perfectKaryTree h t).connected.exists_path_of_dist (perfectKaryTreeRoot h t) x
    have hb := walk_depth_bound p
    rwa [perfectKaryTreeRoot_fst, Fin.val_zero, zero_add, hp] at hb

/-- For $t \ge 1$, the rooted tree `(perfectKaryTree h t, perfectKaryTreeRoot h t)` has exact
height $h$. -/
theorem rootedTreeHeight_perfectKaryTree (h : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    rootedTreeHeight (perfectKaryTree h t) (perfectKaryTreeRoot h t) = h := by
  apply le_antisymm
  · rw [rootedTreeHeight_le_iff]
    intro x; rw [dist_perfectKaryTreeRoot]; exact Nat.lt_succ_iff.mp x.1.2
  · let x_max : KaryTreeVert h t := ⟨⟨h, Nat.lt_succ_self h⟩, fun _ ↦ ⟨0, ht⟩⟩
    exact (dist_perfectKaryTreeRoot h t x_max).symm.le.trans
      (dist_le_rootedTreeHeight (perfectKaryTree h t) (perfectKaryTreeRoot h t) x_max)

/-- Exact vertex count of `KaryTreeVert h t`: $|V(\text{perfectKaryTree}\;h\;t)| =
\sum_{i=0}^h t^i$. -/
theorem natCard_karyTreeVert (h t : ℕ) :
    Nat.card (KaryTreeVert h t) = ∑ i ∈ Finset.range (h + 1), t ^ i := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ d : Fin (h + 1), Fintype.card (Fin d.1 → Fin t) = t ^ d.1 := fun d ↦ by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp_rw [hterm]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ t ^ i) (h + 1)

/-- Geometric series bound for $t \ge 2$: $\sum_{i=0}^h t^i < 2 t^h$. -/
theorem sum_pow_lt_two_mul_pow (h : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    ∑ i ∈ Finset.range (h + 1), t ^ i < 2 * t ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ]
    have hmul : 2 * t ^ h ≤ t ^ (h + 1) := pow_succ' t h ▸ Nat.mul_le_mul_right (t ^ h) ht
    omega

/-- For $t \ge 2$, the perfect $t$-ary tree of height $h$ has strictly fewer than $2 t^h$
vertices. -/
theorem natCard_karyTreeVert_lt_two_mul_pow (h : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    Nat.card (KaryTreeVert h t) < 2 * t ^ h :=
  natCard_karyTreeVert h t ▸ sum_pow_lt_two_mul_pow h ht

/-- At height $h = 1$, `perfectKaryTree 1 t` is the star $K_{1, t}$, so any finite
`(perfectKaryTree 1 t)`-free graph has every vertex of degree strictly less than $t$. -/
theorem ncard_neighborSet_lt_of_free_perfectKaryTree_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (hfree : (perfectKaryTree 1 t).Free G) (v : V) :
    (G.neighborSet v).ncard < t := by
  cases nonempty_fintype V
  classical
  by_contra! hge
  have hcard : Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet v) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hge
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let φ : KaryTreeVert 1 t → V := fun x ↦
    if hx : x.1.1 = 0 then v else (emb (x.2 ⟨0, by omega⟩)).1
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    rcases x with ⟨⟨dx, hdx⟩, fx⟩
    rcases y with ⟨⟨dy, hdy⟩, gy⟩
    by_cases hx0 : dx = 0 <;> by_cases hy0 : dy = 0
    · subst hx0; subst hy0
      exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ i.elim0))
    · simp only [φ, hx0, hy0, ↓reduceDIte] at hxy
      exact ((emb _).2.ne hxy).elim
    · simp only [φ, hx0, hy0, ↓reduceDIte] at hxy
      exact ((emb _).2.ne hxy.symm).elim
    · simp only [φ, hx0, hy0, ↓reduceDIte] at hxy
      obtain rfl : dx = 1 := by omega
      obtain rfl : dy = 1 := by omega
      have ha : fx ⟨0, Nat.zero_lt_one⟩ = gy ⟨0, Nat.zero_lt_one⟩ :=
        emb.injective (Subtype.ext hxy)
      refine Sigma.ext rfl (heq_of_eq (funext fun i : Fin 1 ↦ ?_))
      have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hi0]; exact ha
  have hφ_hom : ∀ {x y : KaryTreeVert 1 t}, (perfectKaryTree 1 t).Adj x y → G.Adj (φ x) (φ y) := by
    intro x y hadj
    rcases perfectKaryTree_adj_iff_step.mp hadj with ⟨hxy, _⟩ | ⟨hyx, _⟩
    · have hx0 : x.1.1 = 0 := by omega
      have hy1 : y.1.1 ≠ 0 := by omega
      simp only [φ, hx0, hy1, ↓reduceDIte]; exact (emb _).2
    · have hy0 : y.1.1 = 0 := by omega
      have hx1 : x.1.1 ≠ 0 := by omega
      simp only [φ, hx1, hy0, ↓reduceDIte]; exact (emb _).2.symm
  exact hfree ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩

/-- A graph `T : SimpleGraph W` is a *$t$-ary tree of height $h$* if `T` is a tree admitting a root
`r : W` of height $h$ in which every non-leaf vertex (i.e., every vertex whose rooted child set is
nonempty) has exactly $t$ children. -/
def IsKaryTreeOfHeight {W : Type*} (T : SimpleGraph W) (h t : ℕ) : Prop :=
  ∃ (hT : T.IsTree) (r : W),
    rootedTreeHeight T r = h ∧
    ∀ u : W, (hT.children r u).Nonempty → (hT.children r u).ncard = t

/-- Definitional expansion of `IsKaryTreeOfHeight`. -/
theorem isKaryTreeOfHeight_def {W : Type*} (T : SimpleGraph W) (h t : ℕ) :
    IsKaryTreeOfHeight T h t =
      ∃ (hT : T.IsTree) (r : W),
        rootedTreeHeight T r = h ∧
        ∀ u : W, (hT.children r u).Nonempty → (hT.children r u).ncard = t := rfl

/-- Logical characterization of `IsKaryTreeOfHeight`. -/
@[simp, grind =]
theorem isKaryTreeOfHeight_iff {W : Type*} {T : SimpleGraph W} {h t : ℕ} :
    IsKaryTreeOfHeight T h t ↔
      ∃ (hT : T.IsTree) (r : W),
        rootedTreeHeight T r = h ∧
        ∀ u : W, (hT.children r u).Nonempty → (hT.children r u).ncard = t := Iff.rfl

private lemma isChild_perfectKaryTree_iff {h t : ℕ} (hT : (perfectKaryTree h t).IsTree)
    {u v : KaryTreeVert h t} :
    hT.IsChild (perfectKaryTreeRoot h t) u v ↔
      ∃ (huv : v.1.1 = u.1.1 + 1), ∀ i : Fin u.1.1, v.2 ⟨i.1, by omega⟩ = u.2 i := by
  rw [hT.isChild_iff_adj_and_dist_eq, dist_perfectKaryTreeRoot, dist_perfectKaryTreeRoot,
    perfectKaryTree_adj_iff_step]
  exact ⟨fun ⟨h, _⟩ ↦ h.elim id fun ⟨hvu, _⟩ ↦ by omega, fun ⟨huv, hfg⟩ ↦ ⟨.inl ⟨huv, hfg⟩, huv⟩⟩

/-- In `perfectKaryTree h t`, every vertex `u` at depth strictly less than $h$ has exactly $t$
children relative to `perfectKaryTreeRoot h t`. -/
theorem ncard_children_perfectKaryTree_of_lt {h t : ℕ} (hT : (perfectKaryTree h t).IsTree)
    {u : KaryTreeVert h t} (hu : u.1.1 < h) :
    (hT.children (perfectKaryTreeRoot h t) u).ncard = t := by
  classical
  let extChild (a : Fin t) : KaryTreeVert h t :=
    ⟨⟨u.1.1 + 1, by omega⟩, fun i : Fin (u.1.1 + 1) ↦ if hi : i.1 < u.1.1 then u.2 ⟨i.1, hi⟩ else a⟩
  have hext_mem (a : Fin t) : extChild a ∈ hT.children (perfectKaryTreeRoot h t) u := by
    rw [hT.mem_children_iff, isChild_perfectKaryTree_iff]
    exact ⟨rfl, fun i ↦ by dsimp only [extChild]; simp [i.2]⟩
  let e : Fin t ≃ hT.children (perfectKaryTreeRoot h t) u :=
    { toFun := fun a ↦ ⟨extChild a, hext_mem a⟩
      invFun := fun v ↦
        have huv := ((isChild_perfectKaryTree_iff hT).mp v.2).1
        v.1.2 ⟨u.1.1, by omega⟩
      left_inv := fun a ↦ by dsimp only [extChild]; simp
      right_inv := fun ⟨v, hv⟩ ↦ by
        obtain ⟨huv, hfg⟩ := (isChild_perfectKaryTree_iff hT).mp hv
        apply Subtype.ext
        rcases v with ⟨⟨dv, hdv⟩, gv⟩
        dsimp only at huv hfg; subst huv
        refine Sigma.ext rfl (heq_of_eq (funext fun i : Fin (u.1.1 + 1) ↦ ?_))
        dsimp only [extChild]
        split_ifs with hi
        · exact (hfg ⟨i.1, hi⟩).symm
        · have hilt : i.1 < u.1.1 + 1 := i.2
          have hi_eq : i = ⟨u.1.1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
          rw [hi_eq] }
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr e.symm, Fintype.card_fin]

/-- In `perfectKaryTree h t`, every vertex `u` at depth $h$ is a leaf (has empty child set) relative
to `perfectKaryTreeRoot h t`. -/
theorem children_perfectKaryTree_eq_empty_of_eq {h t : ℕ} (hT : (perfectKaryTree h t).IsTree)
    {u : KaryTreeVert h t} (hu : u.1.1 = h) :
    hT.children (perfectKaryTreeRoot h t) u = ∅ := by
  ext v
  simp only [hT.mem_children_iff, isChild_perfectKaryTree_iff, Set.mem_empty_iff_false, iff_false,
    not_exists]
  intro huv _; have := v.1.2; omega

/-- For $t \ge 1$, the canonical perfect $t$-ary tree `perfectKaryTree h t` satisfies
`IsKaryTreeOfHeight (perfectKaryTree h t) h t`. -/
theorem isKaryTreeOfHeight_perfectKaryTree (h : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    IsKaryTreeOfHeight (perfectKaryTree h t) h t := by
  have hT := isTree_perfectKaryTree h t
  refine ⟨hT, perfectKaryTreeRoot h t, rootedTreeHeight_perfectKaryTree h ht, fun u hne ↦ ?_⟩
  by_cases hu : u.1.1 < h
  · exact ncard_children_perfectKaryTree_of_lt hT hu
  · rw [children_perfectKaryTree_eq_empty_of_eq hT (by have := u.1.2; omega)] at hne
    exact (Set.not_nonempty_empty hne).elim

/-- Graph isomorphisms between finite vertex types preserve `IsKaryTreeOfHeight`. -/
theorem IsKaryTreeOfHeight.of_iso {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (e : T₁ ≃g T₂) {h t : ℕ}
    (hK : IsKaryTreeOfHeight T₁ h t) : IsKaryTreeOfHeight T₂ h t := by
  obtain ⟨hT₁, r₁, hht₁, hch₁⟩ := hK
  have hT₂ : T₂.IsTree := e.isTree_iff.mp hT₁
  have hdist : ∀ x : W₁, T₂.dist (e r₁) (e x) = T₁.dist r₁ x := fun x ↦ by
    have hp : ((hT₁.uniquePath r₁ x).map e.toHom).IsPath :=
      (hT₁.uniquePath_isPath r₁ x).map (f := e.toHom) e.injective
    have heq : (hT₁.uniquePath r₁ x).map e.toHom = hT₂.uniquePath (e r₁) (e x) :=
      hT₂.uniquePath_eq_of_isPath hp
    rw [← hT₂.uniquePath_length_eq_dist, ← heq, SimpleGraph.Walk.length_map,
      hT₁.uniquePath_length_eq_dist]
  have hht₂ : rootedTreeHeight T₂ (e r₁) = h := by
    rw [← hht₁]
    refine le_antisymm (rootedTreeHeight_le_iff.mpr fun y ↦ ?_) ?_
    · obtain ⟨x, rfl⟩ := e.surjective y
      rw [hdist x]; exact dist_le_rootedTreeHeight T₁ r₁ x
    · obtain ⟨x, hx⟩ := exists_dist_eq_rootedTreeHeight T₁ r₁
      exact (hx.symm.trans (hdist x).symm).le.trans (dist_le_rootedTreeHeight T₂ (e r₁) (e x))
  have hchild_img : ∀ x : W₁, hT₂.children (e r₁) (e x) = e '' hT₁.children r₁ x := fun x ↦ by
    ext y; constructor
    · intro hy; obtain ⟨z, rfl⟩ := e.surjective y
      rw [hT₂.mem_children_iff, hT₂.isChild_iff_adj_and_dist_eq, e.map_adj_iff, hdist z, hdist x]
        at hy
      exact ⟨z, hT₁.isChild_iff_adj_and_dist_eq.mpr hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [hT₁.mem_children_iff, hT₁.isChild_iff_adj_and_dist_eq] at hz
      rwa [hT₂.mem_children_iff, hT₂.isChild_iff_adj_and_dist_eq, e.map_adj_iff, hdist z, hdist x]
  refine ⟨hT₂, e r₁, hht₂, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [hchild_img x] at hy ⊢
  rw [Set.ncard_image_of_injective _ e.injective]
  exact hch₁ x hy.of_image

private lemma tree_dist_getVert_uniquePath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (r v : W) {k : ℕ} (hk : k ≤ T.dist r v) :
    T.dist r ((hT.uniquePath r v).getVert k) = k := by
  classical
  let p := hT.uniquePath r v
  have hp : p.IsPath := hT.uniquePath_isPath r v
  have hkl : k ≤ p.length := (hT.uniquePath_length_eq_dist r v) ▸ hk
  let w := p.getVert k
  have hw : w ∈ p.support := p.getVert_mem_support k
  have htake : p.takeUntil w hw = hT.uniquePath r w := hT.uniquePath_eq_of_isPath (hp.takeUntil hw)
  have hdist : T.dist r w = p.support.idxOf w := by
    rw [← hT.uniquePath_length_eq_dist r w, ← htake, SimpleGraph.Walk.length_takeUntil]
  have hidx_lt : p.support.idxOf w < p.support.length := List.idxOf_lt_length_of_mem hw
  rw [p.length_support] at hidx_lt
  rw [hdist]
  exact hp.getVert_injOn (Nat.lt_succ_iff.mp hidx_lt) hkl (p.getVert_support_idxOf hw)

private lemma karyTreeVert_snd_eq {h t : ℕ} {x y : KaryTreeVert h t} (hxy : x = y)
    {k : ℕ} (hkx : k < x.1.1) (hky : k < y.1.1) :
    x.2 ⟨k, hkx⟩ = y.2 ⟨k, hky⟩ := by
  subst hxy; rfl

/-- **Universal tree embedding into perfect $t$-ary trees**: every finite tree $T$ embeds as a
subgraph into `perfectKaryTree h t` for some integers $h \ge 1$ and $t \ge 2$. -/
theorem exists_isContained_perfectKaryTree_of_isTree {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ h t : ℕ, 1 ≤ h ∧ 2 ≤ t ∧ T ⊑ perfectKaryTree h t := by
  cases nonempty_fintype W
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  let h : ℕ := max 1 (rootedTreeHeight T r)
  let t : ℕ := max 2 (Fintype.card W)
  have hex_idx : ∀ u : W, Nonempty (hT.children r u ↪ Fin t) := fun u ↦ by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (Fintype.card_subtype_le _).trans (le_max_right 2 _)
  let idx : ∀ u : W, hT.children r u ↪ Fin t := fun u ↦ (hex_idx u).some
  have hidx_congr : ∀ {a₁ a₂ b₁ b₂ : W} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (hc₁ : hT.IsChild r a₁ b₁) (hc₂ : hT.IsChild r a₂ b₂),
      idx a₁ ⟨b₁, hc₁⟩ = idx a₂ ⟨b₂, hc₂⟩ := by
    intro a₁ a₂ b₁ b₂ ha hb _ _; subst ha; subst hb; rfl
  have hstep_child : ∀ (w : W) {k : ℕ} (hk : k < T.dist r w),
      hT.IsChild r ((hT.uniquePath r w).getVert k) ((hT.uniquePath r w).getVert (k + 1)) := by
    intro w k hk
    have hkl : k < (hT.uniquePath r w).length := (hT.uniquePath_length_eq_dist r w) ▸ hk
    refine hT.isChild_iff_adj_and_dist_eq.mpr ⟨(hT.uniquePath r w).adj_getVert_succ hkl, ?_⟩
    rw [tree_dist_getVert_uniquePath hT r w hk, tree_dist_getVert_uniquePath hT r w hk.le]
  let φ : W → KaryTreeVert h t := fun w ↦
    ⟨⟨T.dist r w, Nat.lt_succ_of_le ((dist_le_rootedTreeHeight T r w).trans (le_max_right 1 _))⟩,
      fun i ↦ idx ((hT.uniquePath r w).getVert i.1)
        ⟨(hT.uniquePath r w).getVert (i.1 + 1), hstep_child w i.2⟩⟩
  have hφ_child : ∀ {u v : W}, hT.IsChild r u v → (perfectKaryTree h t).Adj (φ u) (φ v) := by
    intro u v huv
    have hconcat : hT.uniquePath r v = (hT.uniquePath r u).concat huv.adj :=
      hT.isAcyclic.path_concat (hT.uniquePath_isPath r u) (hT.uniquePath_isPath r v)
        huv.adj huv.isAncestor
    have hget_eq : ∀ {j : ℕ} (hj : j ≤ T.dist r u),
        (hT.uniquePath r v).getVert j = (hT.uniquePath r u).getVert j := by
      intro j hj
      have hjl : j ≤ (hT.uniquePath r u).length := (hT.uniquePath_length_eq_dist r u) ▸ hj
      rw [hconcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
      split_ifs
      rfl
    exact perfectKaryTree_adj_iff_step.mpr
      (.inl ⟨huv.vertexLength_eq, fun i ↦ hidx_congr (hget_eq i.2.le) (hget_eq i.2) _ _⟩)
  have hφ_hom : ∀ {u v : W}, T.Adj u v → (perfectKaryTree h t).Adj (φ u) (φ v) := fun hadj ↦
    ((hT.adj_iff_isChild_or_isChild (o := r)).mp hadj).elim hφ_child fun hvu ↦ (hφ_child hvu).symm
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    have hduv : T.dist r u = T.dist r v := congrArg (fun z : KaryTreeVert h t ↦ z.1.1) huv
    have hvert : ∀ k : ℕ, k ≤ T.dist r u →
        (hT.uniquePath r u).getVert k = (hT.uniquePath r v).getVert k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hku : k < T.dist r u := hk
        have hkv : k < T.dist r v := hduv ▸ hk
        have ha : (hT.uniquePath r u).getVert k = (hT.uniquePath r v).getVert k := ih hku.le
        have hsnd := karyTreeVert_snd_eq huv hku hkv
        dsimp only [φ] at hsnd
        have hidx_eq : idx ((hT.uniquePath r u).getVert k) ⟨_, hstep_child u hku⟩ =
            idx ((hT.uniquePath r u).getVert k) ⟨_, ha.symm ▸ hstep_child v hkv⟩ :=
          hsnd.trans (hidx_congr ha.symm rfl _ _)
        exact congrArg Subtype.val ((idx ((hT.uniquePath r u).getVert k)).injective hidx_eq)
    have hend := hvert (T.dist r u) le_rfl
    have hu_end : (hT.uniquePath r u).getVert (T.dist r u) = u := by
      rw [← hT.uniquePath_length_eq_dist r u, SimpleGraph.Walk.getVert_length]
    have hv_end : (hT.uniquePath r v).getVert (T.dist r u) = v := by
      rw [hduv, ← hT.uniquePath_length_eq_dist r v, SimpleGraph.Walk.getVert_length]
    exact hu_end.symm.trans (hend.trans hv_end)
  exact ⟨h, t, le_max_left 1 _, le_max_left 2 _, ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩⟩

/-! ### 3. Explicit $t$-ary Tree Bound `karyTreeHatBound`, Peeling, and Equation `(\ref{Nht})` -/

/-- Explicit recursive upper bound $N(h, t)$ on the hat guessing number of finite graphs forbidding
a $t$-ary tree of height $h$: $N(0, t) = N(1, t) = e t$ and
$N(h + 2, t) = N(h + 1, t)^{(2 t^{h + 2})^{2 t^{h + 2}}}$. -/
noncomputable def karyTreeHatBound : ℕ → ℕ → ℝ
  | 0, t => Real.exp 1 * t
  | 1, t => Real.exp 1 * t
  | h + 2, t => (karyTreeHatBound (h + 1) t) ^ ((2 * t ^ (h + 2)) ^ (2 * t ^ (h + 2)))

/-- Definitional case split of `karyTreeHatBound`. -/
theorem karyTreeHatBound_def (h t : ℕ) :
    karyTreeHatBound h t =
      match h with
      | 0 => Real.exp 1 * t
      | 1 => Real.exp 1 * t
      | m + 2 => (karyTreeHatBound (m + 1) t) ^ ((2 * t ^ (m + 2)) ^ (2 * t ^ (m + 2))) := by
  cases h with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem karyTreeHatBound_zero (t : ℕ) : karyTreeHatBound 0 t = Real.exp 1 * t := rfl

@[simp, grind =]
theorem karyTreeHatBound_one (t : ℕ) : karyTreeHatBound 1 t = Real.exp 1 * t := rfl

@[simp, grind =]
theorem karyTreeHatBound_add_two (h t : ℕ) :
    karyTreeHatBound (h + 2) t =
      (karyTreeHatBound (h + 1) t) ^ ((2 * t ^ (h + 2)) ^ (2 * t ^ (h + 2))) := rfl

private lemma two_le_karyTreeHatBound (h : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    2 ≤ karyTreeHatBound h t := by
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have ht_real : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht
  have hbase : 2 ≤ Real.exp 1 * t := by nlinarith
  induction h with
  | zero => exact hbase
  | succ m ih =>
    cases m with
    | zero => exact hbase
    | succ n =>
      rw [karyTreeHatBound_add_two]
      have hexp_pos : 1 ≤ (2 * t ^ (n + 2)) ^ (2 * t ^ (n + 2)) := by
        apply Nat.one_le_pow
        have : 1 ≤ t ^ (n + 2) := Nat.one_le_pow _ _ (by omega)
        omega
      exact ih.trans ((pow_one (karyTreeHatBound (n + 1) t)).symm.le.trans
        (pow_le_pow_right₀ (by linarith) hexp_pos))

/-- **Greedy leaf-extension lemma**: for $h \ge 2$ and $t \ge 2$, if a finite graph $G$ is
`(perfectKaryTree h t)`-free, then its induced subgraph on vertices of degree at least $2 t^h$ in
$G$ is `(perfectKaryTree (h - 1) t)`-free. -/
theorem free_perfectKaryTree_induce_highDegree {V : Type*} [Finite V] {G : SimpleGraph V}
    {h t : ℕ} (hh : 2 ≤ h) (ht : 2 ≤ t) (hfree : (perfectKaryTree h t).Free G) :
    (perfectKaryTree (h - 1) t).Free (G.induce {v : V | 2 * t ^ h ≤ (G.neighborSet v).ncard}) := by
  cases nonempty_fintype V
  classical
  rintro ⟨f₀⟩
  let h' : ℕ := h - 1
  have hh_eq : h = h' + 1 := by omega
  let k : ℕ := 2 * t ^ h
  let g₀ : KaryTreeVert h' t → V := fun x ↦ (f₀ x).1
  have hg₀_inj : Function.Injective g₀ := Subtype.val_injective.comp f₀.injective
  have hg₀_deg : ∀ x : KaryTreeVert h' t, k ≤ (G.neighborSet (g₀ x)).ncard := fun x ↦ (f₀ x).2
  let T_img : Finset V := Finset.univ.image g₀
  have hT_card : T_img.card < 2 * t ^ h' := by
    rw [Finset.card_image_of_injective _ hg₀_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact natCard_karyTreeVert_lt_two_mul_pow h' ht
  let leafOfTuple (w : Fin h' → Fin t) : KaryTreeVert h' t := ⟨⟨h', Nat.lt_succ_self h'⟩, w⟩
  let L : ℕ := t ^ h'
  have hL_card : Fintype.card (Fin L) = Fintype.card (Fin h' → Fin t) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  let eL : Fin L ≃ (Fin h' → Fin t) := Fintype.equivOfCardEq hL_card
  have hex_greedy : ∀ (j : ℕ) (hj : j ≤ L),
      ∃ Φ : Fin j → Fin t → V,
        (∀ (r : Fin j) (a : Fin t),
          G.Adj (g₀ (leafOfTuple (eL ⟨r.1, r.2.trans_le hj⟩))) (Φ r a)) ∧
        (∀ r a, Φ r a ∉ T_img) ∧
        (∀ r₁ a₁ r₂ a₂, Φ r₁ a₁ = Φ r₂ a₂ → r₁ = r₂ ∧ a₁ = a₂) := by
    intro j
    induction j with
    | zero =>
      exact fun _ ↦ ⟨fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r₁ ↦ r₁.elim0⟩
    | succ j ih =>
      intro hj
      obtain ⟨Φ, hΦ_adj, hΦ_fresh, hΦ_inj⟩ := ih (Nat.le_of_succ_le hj)
      let prevImg : Finset V :=
        (Finset.univ : Finset (Fin j × Fin t)).image (fun p ↦ Φ p.1 p.2)
      have hprev_card : prevImg.card ≤ j * t := by
        calc prevImg.card
            ≤ (Finset.univ : Finset (Fin j × Fin t)).card := Finset.card_image_le
          _ = j * t := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      let used : Finset V := T_img ∪ prevImg
      have hused_card : used.card < 2 * t ^ h' + j * t :=
        lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
      let r_cur : Fin L := ⟨j, hj⟩
      let v_cur : V := g₀ (leafOfTuple (eL r_cur))
      let nbrFin : Finset V := (G.neighborSet v_cur).toFinset
      have hnbr_card : k ≤ nbrFin.card := by
        rw [card_toFinset_eq_ncard]; exact hg₀_deg (leafOfTuple (eL r_cur))
      have hk_split : 2 * t ^ h' + (j + 1) * t ≤ k := by
        have h1 : 2 * t ^ h' ≤ t ^ (h' + 1) := pow_succ' t h' ▸ Nat.mul_le_mul_right (t ^ h') ht
        have h2 : (j + 1) * t ≤ t ^ (h' + 1) := pow_succ t h' ▸ Nat.mul_le_mul_right t hj
        change 2 * t ^ h' + (j + 1) * t ≤ 2 * t ^ h; rw [hh_eq]; omega
      let avail : Finset V := nbrFin \ used
      have havail_card : t ≤ avail.card := by
        have hsdiff := Finset.card_le_card_sdiff_add_card (s := nbrFin) (t := used)
        have hj1t : (j + 1) * t = j * t + t := Nat.succ_mul j t
        dsimp only [avail, k] at *
        omega
      have hcard_emb : Fintype.card (Fin t) ≤ Fintype.card avail := by
        rw [Fintype.card_fin, Fintype.card_coe]; exact havail_card
      obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_emb
      let Φ' : Fin (j + 1) → Fin t → V := fun r a ↦
        if hr : r.1 < j then Φ ⟨r.1, hr⟩ a else (emb a).1
      refine ⟨Φ', ?_, ?_, ?_⟩
      · intro r a; dsimp only [Φ']; split_ifs with hr
        · exact hΦ_adj ⟨r.1, hr⟩ a
        · have hr_eq : (⟨r.1, r.2.trans_le hj⟩ : Fin L) = r_cur :=
            Fin.ext (by dsimp only [r_cur]; omega)
          rw [hr_eq]
          have hmem : (emb a).1 ∈ nbrFin := (Finset.mem_sdiff.mp (emb a).2).1
          simpa [nbrFin] using hmem
      · intro r a; dsimp only [Φ']; split_ifs with hr
        · exact hΦ_fresh ⟨r.1, hr⟩ a
        · exact fun hmem ↦ (Finset.mem_sdiff.mp (emb a).2).2 (Finset.mem_union_left _ hmem)
      · intro r₁ a₁ r₂ a₂ heq; dsimp only [Φ'] at heq
        by_cases hr₁ : r₁.1 < j <;> by_cases hr₂ : r₂.1 < j
        · simp only [hr₁, hr₂, ↓reduceDIte] at heq
          obtain ⟨hr₁₂, ha₁₂⟩ := hΦ_inj ⟨r₁.1, hr₁⟩ a₁ ⟨r₂.1, hr₂⟩ a₂ heq
          exact ⟨Fin.ext (congrArg (Fin.val : Fin j → ℕ) hr₁₂), ha₁₂⟩
        · simp only [hr₁, hr₂, ↓reduceDIte] at heq
          have hin : Φ ⟨r₁.1, hr₁⟩ a₁ ∈ prevImg :=
            Finset.mem_image_of_mem (fun p : Fin j × Fin t ↦ Φ p.1 p.2)
              (Finset.mem_univ (⟨r₁.1, hr₁⟩, a₁))
          exact ((Finset.mem_sdiff.mp (emb a₂).2).2 (heq ▸ Finset.mem_union_right _ hin)).elim
        · simp only [hr₁, hr₂, ↓reduceDIte] at heq
          have hin : Φ ⟨r₂.1, hr₂⟩ a₂ ∈ prevImg :=
            Finset.mem_image_of_mem (fun p : Fin j × Fin t ↦ Φ p.1 p.2)
              (Finset.mem_univ (⟨r₂.1, hr₂⟩, a₂))
          exact ((Finset.mem_sdiff.mp (emb a₁).2).2 (heq.symm ▸ Finset.mem_union_right _ hin)).elim
        · simp only [hr₁, hr₂, ↓reduceDIte] at heq
          exact ⟨Fin.ext (by omega), emb.injective (Subtype.ext heq)⟩
  obtain ⟨Φ, hΦ_adj, hΦ_fresh, hΦ_inj⟩ := hex_greedy L le_rfl
  let ψ : (Fin h' → Fin t) → Fin t → V := fun w a ↦ Φ (eL.symm w) a
  have hψ_adj : ∀ w a, G.Adj (g₀ (leafOfTuple w)) (ψ w a) := fun w a ↦ by
    simpa [ψ] using hΦ_adj (eL.symm w) a
  have hψ_fresh : ∀ w a x, ψ w a ≠ g₀ x := by
    intro w a x heq
    have hmem : g₀ x ∈ T_img := Finset.mem_image_of_mem g₀ (Finset.mem_univ x)
    rw [← heq] at hmem
    exact hΦ_fresh (eL.symm w) a hmem
  have hψ_inj : ∀ w₁ a₁ w₂ a₂, ψ w₁ a₁ = ψ w₂ a₂ → w₁ = w₂ ∧ a₁ = a₂ := fun w₁ a₁ w₂ a₂ heq ↦ by
    obtain ⟨hr, ha⟩ := hΦ_inj _ a₁ _ a₂ heq
    exact ⟨eL.symm.injective hr, ha⟩
  let F : KaryTreeVert h t → V := fun x ↦
    if hx : x.1.1 ≤ h' then g₀ ⟨⟨x.1.1, Nat.lt_succ_of_le hx⟩, x.2⟩
    else ψ (fun i : Fin h' ↦ x.2 ⟨i.1, by omega⟩) (x.2 ⟨h', by omega⟩)
  have hF_inj : Function.Injective F := by
    intro x y hxy
    by_cases hx : x.1.1 ≤ h' <;> by_cases hy : y.1.1 ≤ h'
    · simp only [F, hx, hy, ↓reduceDIte] at hxy
      have hinj := hg₀_inj hxy
      have hd : x.1.1 = y.1.1 := congrArg (fun z : KaryTreeVert h' t ↦ z.1.1) hinj
      rcases x with ⟨⟨dx, hdx⟩, fx⟩; rcases y with ⟨⟨dy, hdy⟩, gy⟩
      dsimp only at hd; subst hd
      obtain rfl : fx = gy := eq_of_heq (Sigma.mk.inj_iff.mp hinj).2
      rfl
    · simp only [F, hx, hy, ↓reduceDIte] at hxy; exact (hψ_fresh _ _ _ hxy.symm).elim
    · simp only [F, hx, hy, ↓reduceDIte] at hxy; exact (hψ_fresh _ _ _ hxy).elim
    · simp only [F, hx, hy, ↓reduceDIte] at hxy
      obtain ⟨hw, ha⟩ := hψ_inj _ _ _ _ hxy
      rcases x with ⟨⟨dx, hdx⟩, fx⟩; rcases y with ⟨⟨dy, hdy⟩, gy⟩
      dsimp only at hx hy
      have hdy_h : dy = h := by omega
      obtain rfl : dy = dx := by omega
      refine Sigma.ext rfl (heq_of_eq (funext fun i : Fin dy ↦ ?_))
      by_cases hi : i.1 < h'
      · exact congrFun hw ⟨i.1, hi⟩
      · have hilt : i.1 < dy := i.2
        have hi_eq : (⟨i.1, hilt⟩ : Fin dy) = ⟨h', by omega⟩ := Fin.ext (by dsimp only; omega)
        change fx ⟨i.1, hilt⟩ = gy ⟨i.1, hilt⟩
        rw [hi_eq]; exact ha
  have hF_step : ∀ {x y : KaryTreeVert h t},
      (∃ (hxy : y.1.1 = x.1.1 + 1), ∀ i : Fin x.1.1, y.2 ⟨i.1, by omega⟩ = x.2 i) →
      G.Adj (F x) (F y) := by
    rintro x y ⟨hxy, hfg⟩
    have hx_le : x.1.1 ≤ h' := by have := y.1.2; omega
    by_cases hy_le : y.1.1 ≤ h'
    · simp only [F, hx_le, hy_le, ↓reduceDIte]
      exact f₀.toHom.map_adj (perfectKaryTree_adj_iff_step.mpr (.inl ⟨hxy, hfg⟩))
    · have hx_eq : x.1.1 = h' := by omega
      simp only [F, hx_le, hy_le, ↓reduceDIte]
      rcases x with ⟨⟨dx, hdx⟩, fx⟩
      dsimp only at hx_eq hxy hfg; subst hx_eq
      have hw_eq : (fun i : Fin h' ↦ y.2 ⟨i.1, by omega⟩) = fx := funext hfg
      rw [hw_eq]; exact hψ_adj fx (y.2 ⟨h', by omega⟩)
  have hF_hom : ∀ {x y : KaryTreeVert h t}, (perfectKaryTree h t).Adj x y → G.Adj (F x) (F y) :=
    fun hadj ↦ (perfectKaryTree_adj_iff_step.mp hadj).elim hF_step fun hstep ↦ (hF_step hstep).symm
  exact hfree ⟨⟨⟨F, hF_hom⟩, hF_inj⟩⟩

/-- **Sharp $(k - 1)$-color-class peeling bound**: if $k \ge 2$, $m \ge 2$, $G$ is
$(k - 1)$-colorable, and the induced subgraph on vertices of degree at least $k$ in $G$ has hat
guessing number strictly less than $m$, then $\mathrm{HG}(G) < m^{k^{k - 1}}$. -/
theorem hatGuessingNumber_lt_pow_pow_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hcol : G.Colorable (k - 1))
    (hHG : (G.induce {v : V | k ≤ (G.neighborSet v).ncard}).hatGuessingNumber < m) :
    G.hatGuessingNumber < m ^ (k ^ (k - 1)) := by
  cases nonempty_fintype V
  obtain ⟨C⟩ := hcol
  have hm_ge : ∀ j : ℕ, 2 ≤ m ^ (k ^ j) := fun j ↦
    (by simpa using hm : 2 ≤ m ^ 1).trans
      (Nat.pow_le_pow_right (by omega) (Nat.one_le_pow j k (by omega)))
  let S (j : ℕ) : Set V := {v : V | k ≤ (G.neighborSet v).ncard ∨ (C v).1 < j}
  have hpeel : ∀ j : ℕ, j ≤ k - 1 → (G.induce (S j)).hatGuessingNumber < m ^ (k ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hS0 : S 0 = {v : V | k ≤ (G.neighborSet v).ncard} := by ext v; simp [S]
      rw [hS0, pow_zero, pow_one]; exact hHG
    | succ j ih =>
      intro hj
      let Uj : Set (S (j + 1)) := {x : S (j + 1) | x.1 ∉ S j}
      have hUj_indep : (G.induce (S (j + 1))).IsIndepSet Uj := by
        intro x hx y hy _ hadj
        have hx_j : (C x.1).1 = j := x.2.elim (fun h ↦ (hx (.inl h)).elim) fun h ↦ by
          have : ¬ ((C x.1).1 < j) := fun hlt ↦ hx (.inr hlt); omega
        have hy_j : (C y.1).1 = j := y.2.elim (fun h ↦ (hy (.inl h)).elim) fun h ↦ by
          have : ¬ ((C y.1).1 < j) := fun hlt ↦ hy (.inr hlt); omega
        exact C.valid hadj (Fin.ext (hx_j.trans hy_j.symm))
      have hUj_deg : ∀ u ∈ Uj, ((G.induce (S (j + 1))).neighborSet u).ncard ≤ k - 1 := by
        intro u hu
        have hu_lt : (G.neighborSet u.1).ncard ≤ k - 1 := by
          have : ¬ (k ≤ (G.neighborSet u.1).ncard) := fun h ↦ hu (.inl h); omega
        have himg : Subtype.val '' ((G.induce (S (j + 1))).neighborSet u) ⊆ G.neighborSet u.1 := by
          rintro _ ⟨w, hw, rfl⟩; exact hw
        calc ((G.induce (S (j + 1))).neighborSet u).ncard
            = (Subtype.val '' ((G.induce (S (j + 1))).neighborSet u)).ncard :=
              (Set.ncard_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (G.neighborSet u.1).ncard := Set.ncard_le_ncard himg (G.neighborSet u.1).toFinite
          _ ≤ k - 1 := hu_lt
      have hsub : S j ⊆ S (j + 1) := fun v hv ↦ hv.imp id (by omega)
      let ej : (G.induce (S (j + 1))).induce Ujᶜ ≃g G.induce (S j) :=
        { toFun := fun x ↦ ⟨x.1.1, Classical.not_not.mp x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hsub y.2⟩, fun hnot ↦ hnot y.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      have hrem : ((G.induce (S (j + 1))).induce Ujᶜ).hatGuessingNumber < m ^ (k ^ j) :=
        ej.hatGuessingNumber_eq ▸ ih (by omega)
      have hle_pow := hatGuessingNumber_le_pow_of_isIndepSet (by omega) (hm_ge j)
        hUj_indep hUj_deg hrem
      have hpos : 0 < (m ^ (k ^ j)) ^ (k - 1) := Nat.pow_pos (by have := hm_ge j; omega)
      have hmul_eq : (m ^ (k ^ j)) ^ (k - 1) * (m ^ (k ^ j)) = (m ^ (k ^ j)) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hlt_pow : (m ^ (k ^ j)) ^ (k - 1) < m ^ (k ^ (j + 1)) := by
        calc (m ^ (k ^ j)) ^ (k - 1)
            = (m ^ (k ^ j)) ^ (k - 1) * 1 := (Nat.mul_one _).symm
          _ < (m ^ (k ^ j)) ^ (k - 1) * (m ^ (k ^ j)) :=
              Nat.mul_lt_mul_of_pos_left (by have := hm_ge j; omega) hpos
          _ = (m ^ (k ^ j)) ^ k := hmul_eq
          _ = m ^ (k ^ (j + 1)) := by rw [← pow_mul, ← pow_succ]
      exact lt_of_le_of_lt hle_pow hlt_pow
  have hSn : S (k - 1) = Set.univ := by
    ext v; simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact .inr (C v).isLt
  have h1 := hpeel (k - 1) le_rfl
  rwa [hSn, G.induceUnivIso.hatGuessingNumber_eq] at h1

private lemma hatGuessingNumber_lt_real_pow_pow_of_colorable {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} {R : ℝ} (hk : 2 ≤ k) (hR : 2 ≤ R) (hcol : G.Colorable (k - 1))
    (hHG : ((G.induce {v : V | k ≤ (G.neighborSet v).ncard}).hatGuessingNumber : ℝ) < R) :
    (G.hatGuessingNumber : ℝ) < R ^ (k ^ k) := by
  let H' := G.induce {v : V | k ≤ (G.neighborSet v).ncard}
  set m : ℕ := max (H'.hatGuessingNumber + 1) 2 with hm_def
  have hnat_lt : G.hatGuessingNumber < m ^ (k ^ (k - 1)) :=
    hatGuessingNumber_lt_pow_pow_of_colorable hk (le_max_right _ 2) hcol
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ 2))
  have hR_add_lt : R + 1 < R ^ k := by
    have hsq : R + 1 < R ^ 2 := by nlinarith
    exact lt_of_lt_of_le hsq (pow_le_pow_right₀ (by linarith) hk)
  have hm_lt_Rk : (m : ℝ) < R ^ k := by
    rcases max_choice (H'.hatGuessingNumber + 1) 2 with heq | heq <;>
      · rw [hm_def, heq]; push_cast; linarith
  have hexp_ne : k ^ (k - 1) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by omega))
  have hkk : k * k ^ (k - 1) = k ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  calc (G.hatGuessingNumber : ℝ)
      < ((m ^ (k ^ (k - 1)) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat_lt
    _ = (m : ℝ) ^ (k ^ (k - 1)) := by push_cast; rfl
    _ < (R ^ k) ^ (k ^ (k - 1)) := pow_lt_pow_left₀ hm_lt_Rk (Nat.cast_nonneg m) hexp_ne
    _ = R ^ (k ^ k) := by rw [← pow_mul, hkk]

/-- **Recursive real bound for `(perfectKaryTree h t)`-free graphs**: for $h \ge 1$ and $t \ge 2$,
every finite `(perfectKaryTree h t)`-free graph $G$ satisfies
$\mathrm{HG}(G) < \mathrm{karyTreeHatBound}\;h\;t$. -/
theorem hatGuessingNumber_lt_karyTreeHatBound {V : Type*} [Finite V] {G : SimpleGraph V}
    {h t : ℕ} (hh : 1 ≤ h) (ht : 2 ≤ t) (hfree : (perfectKaryTree h t).Free G) :
    (G.hatGuessingNumber : ℝ) < karyTreeHatBound h t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : h ≠ 0)
  induction m generalizing V G with
  | zero =>
    rw [Nat.zero_add, karyTreeHatBound_one]
    exact hatGuessingNumber_lt_exp_mul_of_forall_ncard_neighborSet_lt (by omega)
      (ncard_neighborSet_lt_of_free_perfectKaryTree_one hfree)
  | succ n ih =>
    change (G.hatGuessingNumber : ℝ) < karyTreeHatBound (n + 2) t
    rw [karyTreeHatBound_add_two]
    let k : ℕ := 2 * t ^ (n + 2)
    have hk2 : 2 ≤ k := by have : 1 ≤ t ^ (n + 2) := Nat.one_le_pow _ _ (by omega); omega
    have hcol₀ := colorable_card_sub_one_of_free_isTree (isTree_perfectKaryTree (n + 2) t) hfree
    have hcard_lt : Nat.card (KaryTreeVert (n + 2) t) < k :=
      natCard_karyTreeVert_lt_two_mul_pow (n + 2) ht
    have hfree_ind := free_perfectKaryTree_induce_highDegree (h := n + 2) (by omega) ht hfree
    exact hatGuessingNumber_lt_real_pow_pow_of_colorable hk2
      (two_le_karyTreeHatBound (n + 1) ht) (hcol₀.mono (by omega))
      (ih (Nat.le_add_left 1 n) hfree_ind)

/-- Exact exponential-sum formula for `karyTreeHatBound h t` ($h \ge 1$):
$N(h, t) = (e t)^{2^{\sum_{j=2}^h 2 t^j}\,t^{\sum_{j=2}^h 2 j t^j}}$. -/
theorem karyTreeHatBound_eq_exp_prod {h t : ℕ} (hh : 1 ≤ h) :
    karyTreeHatBound h t =
      (Real.exp 1 * t) ^
        (2 ^ (∑ j ∈ Finset.Icc 2 h, 2 * t ^ j) *
          t ^ (∑ j ∈ Finset.Icc 2 h, 2 * j * t ^ j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : h ≠ 0)
  induction m with
  | zero => simp
  | succ n ih =>
    change karyTreeHatBound (n + 2) t = _
    rw [karyTreeHatBound_add_two, ih (Nat.le_add_left 1 n), ← pow_mul]
    congr 1
    have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : n + 2 ∉ Finset.Icc 2 (n + 1) := by simp
    rw [hIcc, Finset.sum_insert hnotMem, Finset.sum_insert hnotMem]
    let A := ∑ j ∈ Finset.Icc 2 (n + 1), 2 * t ^ j
    let B := ∑ j ∈ Finset.Icc 2 (n + 1), 2 * j * t ^ j
    let m₂ := n + 2
    have hfactor : (2 * t ^ m₂) ^ (2 * t ^ m₂) = 2 ^ (2 * t ^ m₂) * t ^ (2 * m₂ * t ^ m₂) := by
      rw [mul_pow, ← pow_mul]; congr 2; ring
    rw [hfactor, add_comm (2 * t ^ m₂) A, add_comm (2 * m₂ * t ^ m₂) B, pow_add, pow_add]
    ring

/-- Upper-bound form of the exponential-sum formula for `karyTreeHatBound h t` ($h \ge 1$). -/
theorem karyTreeHatBound_le_exp_sum {h t : ℕ} (hh : 1 ≤ h) :
    karyTreeHatBound h t ≤
      (Real.exp 1 * t) ^
        (2 ^ (∑ j ∈ Finset.Icc 2 h, 2 * t ^ j) *
          t ^ (∑ j ∈ Finset.Icc 2 h, 2 * j * t ^ j)) :=
  (karyTreeHatBound_eq_exp_prod hh).le

/-- **Strict triple-exponential bound on `karyTreeHatBound`**: for $h \ge 1$ and $t \ge 2$,
$N(h, t) < (e t)^{2^{4 t^h}\,t^{4 h t^h}}$. -/
theorem karyTreeHatBound_lt_triple_exp {h t : ℕ} (hh : 1 ≤ h) (ht : 2 ≤ t) :
    karyTreeHatBound h t <
      (Real.exp 1 * t) ^ (2 ^ (4 * t ^ h) * t ^ (4 * h * t ^ h)) := by
  rw [karyTreeHatBound_eq_exp_prod hh]
  have hsub : Finset.Icc 2 h ⊆ Finset.range (h + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  have hsum_pow : ∑ j ∈ Finset.Icc 2 h, t ^ j < 2 * t ^ h :=
    (Finset.sum_le_sum_of_subset hsub).trans_lt (sum_pow_lt_two_mul_pow h ht)
  have hsum₁ : ∑ j ∈ Finset.Icc 2 h, 2 * t ^ j < 4 * t ^ h := by
    rw [← Finset.mul_sum]; omega
  have hsum₂ : ∑ j ∈ Finset.Icc 2 h, 2 * j * t ^ j < 4 * h * t ^ h := by
    have hle : ∑ j ∈ Finset.Icc 2 h, 2 * j * t ^ j ≤ ∑ j ∈ Finset.Icc 2 h, 2 * h * t ^ j :=
      Finset.sum_le_sum fun j hj ↦
        Nat.mul_le_mul_right (t ^ j) (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hj).2)
    rw [← Finset.mul_sum] at hle
    calc ∑ j ∈ Finset.Icc 2 h, 2 * j * t ^ j
        ≤ (2 * h) * (∑ j ∈ Finset.Icc 2 h, t ^ j) := hle
      _ < (2 * h) * (2 * t ^ h) := Nat.mul_lt_mul_of_pos_left hsum_pow (by omega)
      _ = 4 * h * t ^ h := by ring
  have hexp_lt :
      2 ^ (∑ j ∈ Finset.Icc 2 h, 2 * t ^ j) * t ^ (∑ j ∈ Finset.Icc 2 h, 2 * j * t ^ j) <
        2 ^ (4 * t ^ h) * t ^ (4 * h * t ^ h) :=
    Nat.mul_lt_mul'' (Nat.pow_lt_pow_right (by decide) hsum₁)
      (Nat.pow_lt_pow_right (by omega) hsum₂)
  have hbase_gt : 1 < Real.exp 1 * t := by
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have ht_real : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht
    nlinarith
  exact pow_lt_pow_right₀ hbase_gt hexp_lt

/-- **Triple-exponential hat guessing bound for `(perfectKaryTree h t)`-free graphs**: for
$h \ge 1$ and $t \ge 2$, every finite `(perfectKaryTree h t)`-free graph $G$ satisfies
$\mathrm{HG}(G) < (e t)^{2^{4 t^h}\,t^{4 h t^h}}$. -/
theorem hatGuessingNumber_lt_triple_exp_of_free_perfectKaryTree {V : Type*} [Finite V]
    {G : SimpleGraph V} {h t : ℕ} (hh : 1 ≤ h) (ht : 2 ≤ t)
    (hfree : (perfectKaryTree h t).Free G) :
    (G.hatGuessingNumber : ℝ) <
      (Real.exp 1 * t) ^ (2 ^ (4 * t ^ h) * t ^ (4 * h * t ^ h)) :=
  (hatGuessingNumber_lt_karyTreeHatBound hh ht hfree).trans (karyTreeHatBound_lt_triple_exp hh ht)

/-- For integers $h \ge 1$ and $t \ge 2$, there exists $N \in \mathbb{N}$ such that every finite
`(perfectKaryTree h t)`-free graph $G$ satisfies $\mathrm{HG}(G) < N$. -/
theorem exists_hatGuessingNumber_lt_of_free_perfectKaryTree.{u} {h t : ℕ}
    (hh : 1 ≤ h) (ht : 2 ≤ t) :
    ∃ N : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      (perfectKaryTree h t).Free G → G.hatGuessingNumber < N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (karyTreeHatBound h t)
  exact ⟨N, fun G hfree ↦
    Nat.cast_lt.mp ((hatGuessingNumber_lt_karyTreeHatBound hh ht hfree).trans hN)⟩

/-- **Uniform hat guessing bound for graphs forbidding $t$-ary trees of height $h$**: for integers
$h \ge 1$ and $t \ge 2$, there exists $N \in \mathbb{N}$ such that every finite graph $G$
containing no subgraph isomorphic to a $t$-ary tree of height $h$ satisfies $\mathrm{HG}(G) < N$. -/
theorem exists_hatGuessingNumber_lt_of_free_karyTree.{u, v} {h t : ℕ}
    (hh : 1 ≤ h) (ht : 2 ≤ t) :
    ∃ N : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      (∀ {U : Type v} [Finite U] (K : SimpleGraph U),
        IsKaryTreeOfHeight K h t → K.Free G) →
      G.hatGuessingNumber < N := by
  obtain ⟨N, hN⟩ := exists_hatGuessingNumber_lt_of_free_perfectKaryTree.{u} hh ht
  refine ⟨N, fun G hfree_all ↦ ?_⟩
  let U₀ : Type v := ULift.{v} (KaryTreeVert h t)
  let K₀ : SimpleGraph U₀ := (perfectKaryTree h t).comap ULift.down
  let iso₀ : K₀ ≃g perfectKaryTree h t := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  have hK₀ : IsKaryTreeOfHeight K₀ h t :=
    (isKaryTreeOfHeight_perfectKaryTree h (by omega)).of_iso iso₀.symm
  exact hN G ((SimpleGraph.free_congr_left iso₀).mp (hfree_all K₀ hK₀))

/-! ### 4. Forbidden Trees, Forbidden Forests, and Guaranteed Subgraphs -/

/-- **Bradshaw's forbidden-tree hat guessing theorem**: for every finite tree $T$, there exists
$N \in \mathbb{N}$ such that every finite $T$-free graph $G$ satisfies $\mathrm{HG}(G) \le N$. -/
theorem exists_hatGuessingNumber_le_of_free_isTree.{u, w} {W : Type w} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ N : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      T.Free G → G.hatGuessingNumber ≤ N := by
  obtain ⟨h, t, hh, ht, hsub⟩ := exists_isContained_perfectKaryTree_of_isTree hT
  obtain ⟨N, hN⟩ := exists_hatGuessingNumber_lt_of_free_perfectKaryTree.{u} hh ht
  exact ⟨N, fun G hfree ↦ (hN G fun hKG ↦ hfree (hsub.trans hKG)).le⟩

/-- Copy-nonexistence form of `exists_hatGuessingNumber_le_of_free_isTree`. -/
theorem exists_hatGuessingNumber_le_of_not_nonempty_copy.{u, w} {W : Type w} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ N : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      ¬ Nonempty (T.Copy G) → G.hatGuessingNumber ≤ N :=
  exists_hatGuessingNumber_le_of_free_isTree.{u, w} hT

/-- Every nonempty finite acyclic graph (forest) is a spanning subgraph of a tree on the same
vertex type. -/
theorem exists_isTree_ge_of_isAcyclic {W : Type*} [Finite W] [Nonempty W]
    {H : SimpleGraph W} (hH : H.IsAcyclic) :
    ∃ T : SimpleGraph W, H ≤ T ∧ T.IsTree := by
  cases nonempty_fintype W
  classical
  have aux : ∀ (m : ℕ) {F : SimpleGraph W},
      Fintype.card F.ConnectedComponent = m → F.IsAcyclic →
      ∃ T : SimpleGraph W, F ≤ T ∧ T.IsTree := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro F hcard hF
      by_cases hconn : F.Connected
      · exact ⟨F, le_rfl, ⟨hconn, hF⟩⟩
      · obtain ⟨r⟩ := ‹Nonempty W›
        have hex_unreach : ∃ w : W, ¬ F.Reachable r w := by
          by_contra hall; push Not at hall
          exact hconn (F.connected_iff_exists_forall_reachable.mpr ⟨r, hall⟩)
        obtain ⟨w, hnot_reach⟩ := hex_unreach
        have hrw_ne : r ≠ w := fun heq ↦ hnot_reach (heq ▸ .refl r)
        let F' : SimpleGraph W := F ⊔ SimpleGraph.edge r w
        have hFF' : F ≤ F' := le_sup_left
        let π : F.ConnectedComponent → F'.ConnectedComponent :=
          SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hFF')
        let c₁ : F.ConnectedComponent := F.connectedComponentMk r
        let c₂ : F.ConnectedComponent := F.connectedComponentMk w
        have hc₁₂_ne : c₁ ≠ c₂ := fun heq ↦ hnot_reach (SimpleGraph.ConnectedComponent.exact heq)
        have hrw_adj : F'.Adj r w :=
          Or.inr ((SimpleGraph.edge_adj r w r w).mpr ⟨Or.inl ⟨rfl, rfl⟩, hrw_ne⟩)
        have hπ₁₂ : π c₁ = π c₂ := SimpleGraph.ConnectedComponent.sound hrw_adj.reachable
        have huniv_sub :
            (Finset.univ : Finset F'.ConnectedComponent) ⊆ (Finset.univ.erase c₁).image π := by
          intro d _; obtain ⟨x, rfl⟩ := d.exists_rep
          by_cases hxc₁ : F.connectedComponentMk x = c₁
          · refine Finset.mem_image.mpr
              ⟨c₂, Finset.mem_erase.mpr ⟨hc₁₂_ne.symm, Finset.mem_univ _⟩, ?_⟩
            rw [← hπ₁₂, ← hxc₁]; rfl
          · exact Finset.mem_image.mpr
              ⟨F.connectedComponentMk x, Finset.mem_erase.mpr ⟨hxc₁, Finset.mem_univ _⟩, rfl⟩
        have hlt_comp : Fintype.card F'.ConnectedComponent < m := by
          have hc_pos : 0 < m := hcard ▸ Fintype.card_pos_iff.mpr ⟨c₁⟩
          calc Fintype.card F'.ConnectedComponent
              = (Finset.univ : Finset F'.ConnectedComponent).card := Finset.card_univ.symm
            _ ≤ ((Finset.univ.erase c₁).image π).card := Finset.card_le_card huniv_sub
            _ ≤ (Finset.univ.erase c₁).card := Finset.card_image_le
            _ = m - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_univ, hcard]
            _ < m := by omega
        obtain ⟨T, hF'T, hT⟩ := ih _ hlt_comp rfl (hF.sup_edge_of_not_reachable hnot_reach)
        exact ⟨T, hFF'.trans hF'T, hT⟩
  exact aux (Fintype.card H.ConnectedComponent) rfl hH

/-- **Forbidden-forest hat guessing theorem**: for every finite acyclic graph (forest) $H$, there
exists $N \in \mathbb{N}$ such that every finite $H$-free graph $G$ satisfies
$\mathrm{HG}(G) \le N$. -/
theorem exists_hatGuessingNumber_le_of_free_isAcyclic.{u, w} {W : Type w} [Finite W]
    {H : SimpleGraph W} (hH : H.IsAcyclic) :
    ∃ N : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      H.Free G → G.hatGuessingNumber ≤ N := by
  rcases isEmpty_or_nonempty W with hempty | hne
  · exact ⟨0, fun G hfree ↦ (hfree SimpleGraph.IsContained.of_isEmpty).elim⟩
  · obtain ⟨T, hHT, hT⟩ := exists_isTree_ge_of_isAcyclic hH
    obtain ⟨N, hN⟩ := exists_hatGuessingNumber_le_of_free_isTree.{u, w} hT
    exact ⟨N, fun G hfree ↦ hN G fun hTG ↦ hfree (hTG.mono_left hHT)⟩

/-- **Guaranteed tree subgraphs in graph families of unbounded hat guessing number**: if a family
of finite graphs `(G i)` has unbounded hat guessing number, then every finite tree $T$ appears as a
subgraph (`T ⊑ G i`) of some member of the family. -/
theorem exists_isContained_of_unbounded_hatGuessingNumber_isTree
    {ι : Type*} {V : ι → Type*} [∀ i, Finite (V i)] (G : ∀ i : ι, SimpleGraph (V i))
    (hunb : ∀ M : ℕ, ∃ i : ι, M < (G i).hatGuessingNumber)
    {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ i : ι, T ⊑ G i := by
  obtain ⟨N, hN⟩ := exists_hatGuessingNumber_le_of_free_isTree hT
  obtain ⟨i, hi⟩ := hunb N
  by_contra hnone
  have hle : (G i).hatGuessingNumber ≤ N := hN (G i) fun hsub ↦ hnone ⟨i, hsub⟩
  omega

/-- **Guaranteed forest subgraphs in graph families of unbounded hat guessing number**: if a family
of finite graphs `(G i)` has unbounded hat guessing number, then every finite acyclic graph $H$
appears as a subgraph (`H ⊑ G i`) of some member of the family. -/
theorem exists_isContained_of_unbounded_hatGuessingNumber_isAcyclic
    {ι : Type*} {V : ι → Type*} [∀ i, Finite (V i)] (G : ∀ i : ι, SimpleGraph (V i))
    (hunb : ∀ M : ℕ, ∃ i : ι, M < (G i).hatGuessingNumber)
    {W : Type*} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic) :
    ∃ i : ι, H ⊑ G i := by
  obtain ⟨N, hN⟩ := exists_hatGuessingNumber_le_of_free_isAcyclic hH
  obtain ⟨i, hi⟩ := hunb N
  by_contra hnone
  have hle : (G i).hatGuessingNumber ≤ N := hN (G i) fun hsub ↦ hnone ⟨i, hsub⟩
  omega

/-! ### 5. Open Questions on Forbidden Subgraphs and Girth, plus Concrete Cyclic Witness -/

/-- **Bradshaw's forbidden-subgraph hat-guessing question** (Peter Bradshaw, *On the hat guessing
number and guaranteed subgraphs*, `arXiv:2109.13422`): whether, for every finite graph $H$, the
class of finite $H$-free graphs has bounded hat guessing number if and only if $H$ is acyclic. -/
def ForbiddenSubgraphHatGuessingQuestion : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    (∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), H.Free G → G.hatGuessingNumber ≤ N) ↔
      H.IsAcyclic

/-- Definitional expansion of `ForbiddenSubgraphHatGuessingQuestion`. -/
theorem forbiddenSubgraphHatGuessingQuestion_def :
    ForbiddenSubgraphHatGuessingQuestion =
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        (∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), H.Free G → G.hatGuessingNumber ≤ N) ↔
          H.IsAcyclic := rfl

/-- Logical characterization of `ForbiddenSubgraphHatGuessingQuestion`. -/
@[simp, grind =]
theorem forbiddenSubgraphHatGuessingQuestion_iff :
    ForbiddenSubgraphHatGuessingQuestion ↔
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        (∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), H.Free G → G.hatGuessingNumber ≤ N) ↔
          H.IsAcyclic := Iff.rfl

/-- **Large-girth and hat-guessing question** (Xiaoyu He, Yuzu Ido, and Benjamin Przybocki,
*Hat guessing on books and windmills*, 2020; Peter Bradshaw, *On the hat guessing number and
guaranteed subgraphs*, `arXiv:2109.13422`): whether there exist finite graphs of arbitrarily large
extended girth and arbitrarily large hat guessing number. -/
def LargeGirthHatGuessingQuestion : Prop :=
  ∀ g N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    (g : ℕ∞) ≤ G.egirth ∧ N < G.hatGuessingNumber

/-- Definitional expansion of `LargeGirthHatGuessingQuestion`. -/
theorem largeGirthHatGuessingQuestion_def :
    LargeGirthHatGuessingQuestion =
      ∀ g N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (g : ℕ∞) ≤ G.egirth ∧ N < G.hatGuessingNumber := rfl

/-- Logical characterization of `LargeGirthHatGuessingQuestion`. -/
@[simp, grind =]
theorem largeGirthHatGuessingQuestion_iff :
    LargeGirthHatGuessingQuestion ↔
      ∀ g N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (g : ℕ∞) ≤ G.egirth ∧ N < G.hatGuessingNumber := Iff.rfl

/-- Equivalence of `LargeGirthHatGuessingQuestion` with its formulation on non-acyclic finite
graphs via `SimpleGraph.girth` (avoiding the `0` convention on acyclic graphs by requiring
$\mathrm{HG}(G) > \max(N, 2)$). -/
theorem largeGirthHatGuessingQuestion_iff_girth :
    LargeGirthHatGuessingQuestion ↔
      ∀ g N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ G.IsAcyclic ∧ g ≤ G.girth ∧ N < G.hatGuessingNumber := by
  rw [largeGirthHatGuessingQuestion_iff]
  constructor
  · intro hgirth g N
    obtain ⟨n, G, hge_egirth, hgt_HG⟩ := hgirth g (max N 2)
    have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
      have hle2 := hatGuessingNumber_le_two_of_isAcyclic hacyc
      have h2le : 2 ≤ max N 2 := le_max_right N 2
      omega
    obtain ⟨a, w, hw, hgirth_eq⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot_acyc
    have hgw : (g : ℕ∞) ≤ (w.length : ℕ∞) := SimpleGraph.le_egirth.mp hge_egirth a w hw
    exact ⟨n, G, hnot_acyc, hgirth_eq ▸ Nat.cast_le.mp hgw,
      lt_of_le_of_lt (le_max_left N 2) hgt_HG⟩
  · intro hgirth g N
    obtain ⟨n, G, _, hg_le, hgt_HG⟩ := hgirth g N
    exact ⟨n, G, (Nat.cast_le.mpr hg_le).trans SimpleGraph.natCast_girth_le_egirth, hgt_HG⟩

/-- **Unconditional acyclic direction of `ForbiddenSubgraphHatGuessingQuestion`**: for every finite
acyclic graph $H$ on `Fin m`, the class of finite $H$-free graphs on `Fin n` has bounded hat
guessing number. -/
theorem bounded_hatGuessingNumber_of_isAcyclic (m : ℕ) (H : SimpleGraph (Fin m))
    (hH : H.IsAcyclic) :
    ∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), H.Free G → G.hatGuessingNumber ≤ N := by
  obtain ⟨N, hN⟩ := exists_hatGuessingNumber_le_of_free_isAcyclic.{0, 0} hH
  exact ⟨N, fun _ G hfree ↦ hN G hfree⟩

/-- **Reduction from `ForbiddenSubgraphHatGuessingQuestion` to `LargeGirthHatGuessingQuestion`**:
an affirmative answer to the large-girth question implies an affirmative answer to the
forbidden-subgraph characterization question. -/
theorem forbiddenSubgraphQuestion_of_largeGirthQuestion
    (hgirth : LargeGirthHatGuessingQuestion) :
    ForbiddenSubgraphHatGuessingQuestion := by
  rw [forbiddenSubgraphHatGuessingQuestion_iff]
  intro m H
  refine ⟨?_, bounded_hatGuessingNumber_of_isAcyclic m H⟩
  rintro ⟨N, hN⟩
  by_contra hnot_acyc
  obtain ⟨a, w, _, hH_egirth⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
  obtain ⟨n, G, hG_egirth, hG_HG⟩ :=
    (largeGirthHatGuessingQuestion_iff.mp hgirth) (w.length + 1) N
  have hfree : H.Free G := fun hsub ↦ by
    have hlt_cast : ((w.length + 1 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞) :=
      hG_egirth.trans (hsub.egirth_le.trans_eq hH_egirth)
    have hbad : w.length + 1 ≤ w.length := Nat.cast_le.mp hlt_cast
    omega
  have hle_N : G.hatGuessingNumber ≤ N := hN n G hfree
  omega

/-- **Concrete connected cyclic witness (`cycleGraph 4` forbidding `perfectKaryTree 1 3`)**: the
$4$-cycle $C_4$ is connected and non-acyclic, forbids the claw $K_{1,3}$ (`perfectKaryTree 1 3`,
which satisfies `IsKaryTreeOfHeight _ 1 3`), satisfies $2 \le \mathrm{HG}(C_4)$, and satisfies
$\mathrm{HG}(C_4) < \mathrm{karyTreeHatBound}\;1\;3 = 3 e$. -/
theorem cycleGraph_four_forbiddenTree_witness :
    (SimpleGraph.cycleGraph 4).Connected ∧
      ¬ (SimpleGraph.cycleGraph 4).IsAcyclic ∧
      IsKaryTreeOfHeight (perfectKaryTree 1 3) 1 3 ∧
      (perfectKaryTree 1 3).Free (SimpleGraph.cycleGraph 4) ∧
      2 ≤ (SimpleGraph.cycleGraph 4).hatGuessingNumber ∧
      ((SimpleGraph.cycleGraph 4).hatGuessingNumber : ℝ) < karyTreeHatBound 1 3 ∧
      karyTreeHatBound 1 3 = Real.exp 1 * 3 := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected := by
    refine (SimpleGraph.cycleGraph 4).connected_iff_exists_forall_reachable.mpr ⟨0, fun x ↦ ?_⟩
    fin_cases x
    · exact .refl 0
    · exact (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1).reachable
    · exact (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1).reachable.trans
        (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2).reachable
    · exact (by decide : (SimpleGraph.cycleGraph 4).Adj 0 3).reachable
  have hcyc : ¬ (SimpleGraph.cycleGraph 4).IsAcyclic :=
    fun h ↦ h (SimpleGraph.cycleGraph.cycle 1) SimpleGraph.cycleGraph.isCycle_cycle
  have hkary : IsKaryTreeOfHeight (perfectKaryTree 1 3) 1 3 :=
    isKaryTreeOfHeight_perfectKaryTree 1 (by decide)
  have hfree : (perfectKaryTree 1 3).Free (SimpleGraph.cycleGraph 4) := by
    rintro ⟨f⟩
    let r := perfectKaryTreeRoot 1 3
    have hdeg_le : (perfectKaryTree 1 3).degree r ≤ (SimpleGraph.cycleGraph 4).degree (f r) :=
      f.degree_le r
    have hdeg_C4 : (SimpleGraph.cycleGraph 4).degree (f r) = 2 :=
      SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := f r)
    have hT := isTree_perfectKaryTree 1 3
    have hdeg_r : 3 ≤ (perfectKaryTree 1 3).degree r := by
      calc 3 = (hT.children r r).ncard :=
            (ncard_children_perfectKaryTree_of_lt hT (by decide : r.1.1 < 1)).symm
        _ ≤ ((perfectKaryTree 1 3).neighborSet r).ncard :=
            Set.ncard_le_ncard (hT.children_subset_neighborSet r r) (Set.toFinite _)
        _ = (perfectKaryTree 1 3).degree r := SimpleGraph.ncard_neighborSet _ r
    omega
  have h2_le : 2 ≤ (SimpleGraph.cycleGraph 4).hatGuessingNumber := by
    let embK2 : (⊤ : SimpleGraph (Fin 2)).Copy (SimpleGraph.cycleGraph 4) :=
      { toHom :=
          { toFun := fun i ↦ ⟨i.1, by omega⟩
            map_rel' := by
              intro a b hab
              fin_cases a <;> fin_cases b
              · exact (hab rfl).elim
              · decide
              · decide
              · exact (hab rfl).elim }
        injective' := fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h) }
    have hle := hatGuessingNumber_le_of_copy embK2
    rwa [hatGuessingNumber_completeGraph 2] at hle
  have hlt_bound :
      ((SimpleGraph.cycleGraph 4).hatGuessingNumber : ℝ) < karyTreeHatBound 1 3 :=
    hatGuessingNumber_lt_karyTreeHatBound le_rfl (by decide) hfree
  exact ⟨hconn, hcyc, hkary, hfree, h2_le, hlt_bound, by simp⟩

end Papers.arxiv_2109_13422
