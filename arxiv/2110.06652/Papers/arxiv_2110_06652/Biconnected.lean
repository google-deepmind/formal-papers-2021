module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import Papers.arxiv_2110_06652.QuiverCurrents
public import TauCeti.Combinatorics.Quiver.StronglyConnectedComponent
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
import PaperLib.Combinatorics.Quiver.Homology
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Biconnected Components, Block-Cut Trees, Current Conservation, and Cycle Equivalence

This module formalizes loopless and antisymmetric (Coulomb) quivers, biconnected quivers and
blocks, the block-cut tree, the condensation poset of strongly connected components, current
conservation across blocks, and the simple-cycle arrow equivalences from Section 2.2, Appendix A.2,
and Appendix A.4 of Pierre Descombes and Boris Pioline, *On the existence of scaling multi-centered
black holes* (`arXiv:2110.06652v3`).

## Main declarations

* `Papers.arxiv_2110_06652.IsLoopless`, `Papers.arxiv_2110_06652.IsAntisymmetricQuiver`,
  `Papers.arxiv_2110_06652.DSZCenter`: loopless and antisymmetric quivers and the DSZ quiver.
* `Papers.arxiv_2110_06652.IsBiconnectedQuiver`,
  `Papers.arxiv_2110_06652.existsUnique_block_of_arrow`,
  `Papers.arxiv_2110_06652.totalEquivSigmaBlockArrows`,
  `Papers.arxiv_2110_06652.simpleCycleEquivSigmaBlockCycles`,
  `Papers.arxiv_2110_06652.blockCutGraph_isTree_iff_isWeaklyConnected`: Lemma A.2
  (Appendix A.2, line 1560).
* `Papers.arxiv_2110_06652.isStronglyConnected_iff_subsingleton_scc`,
  `Papers.arxiv_2110_06652.CondensationRel`,
  `Papers.arxiv_2110_06652.not_transGen_condensationRel_self`: SCC condensation poset
  (Section 2.2, Figure 2).
* `Papers.arxiv_2110_06652.restrictCurrent`,
  `Papers.arxiv_2110_06652.boundaryMap₁_eq_sum_blocks`,
  `Papers.arxiv_2110_06652.isConservedCurrent_iff_forall_block`: Lemma A.3
  (Appendix A.2, line 1579).
* `Papers.arxiv_2110_06652.isStronglyConnected_iff_forall_block`,
  `Papers.arxiv_2110_06652.CycleShareEquiv`,
  `Papers.arxiv_2110_06652.arrowBlock_eq_iff_cycleShareEquiv`,
  `Papers.arxiv_2110_06652.IncidentCycleEquiv`,
  `Papers.arxiv_2110_06652.incidentCycleEquiv_of_isBiconnected_of_isStronglyConnected`:
  Lemma A.4 (Appendix A.2, line 1584) and Appendix A.4 incident-arrow cycle equivalence.

## Source correspondence

* Section 1 (Eq. (1.1)), Section 2.2 (Figure 1, Figure 2), Appendix A.2
  (Lemma A.2, Lemma A.3, Lemma A.4), Appendix A.4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver
open scoped BigOperators

universe u v

/-! ### 1. Induced Subquivers, Loopless & Antisymmetric Quivers, and DSZ Quivers -/

section SubquiverAndCycles

/-- Induced quiver structure on a vertex subtype `{x : V // P x}` of a quiver `V`. -/
scoped instance instQuiverSubtype {V : Type u} [Quiver.{v} V] {P : V → Prop} :
    Quiver.{v} {x : V // P x} where
  Hom x y := x.1 ⟶ y.1

/-- Finiteness of hom-types on an induced vertex-subtype quiver `{x : V // P x}`. -/
scoped instance instFintypeHomSubtype {V : Type u} [Quiver.{v} V]
    [∀ a b : V, Fintype (a ⟶ b)] {P : V → Prop} (x y : {z : V // P z}) :
    Fintype (x ⟶ y) :=
  inferInstanceAs (Fintype (x.1 ⟶ y.1))

/-- Decidable equality on hom-types of an induced vertex-subtype quiver `{z : V // P z}`. -/
scoped instance instDecidableEqHomSubtype {V : Type u} [Quiver.{v} V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {P : V → Prop} (x y : {z : V // P z}) :
    DecidableEq (x ⟶ y) :=
  inferInstanceAs (DecidableEq (x.1 ⟶ y.1))

/-- Noncomputable fallback `Fintype` instance on vertex subtypes of a finite vertex type `V`. -/
noncomputable scoped instance (priority := low) instFintypeSubtype {V : Type u} [Finite V]
    {P : V → Prop} : Fintype {x : V // P x} :=
  Fintype.ofFinite {x : V // P x}

/-- Canonical inclusion prefunctor of an induced vertex-subtype quiver `{x : V // P x}` into `V`. -/
@[expose] def subtypeIncl {V : Type u} [Quiver.{v} V] (P : V → Prop) : {x : V // P x} ⥤q V where
  obj x := x.1
  map f := f

@[simp, grind =] theorem subtypeIncl_obj {V : Type u} [Quiver.{v} V] (P : V → Prop)
    (x : {z : V // P z}) : (subtypeIncl P).obj x = x.1 := rfl

@[simp, grind =] theorem subtypeIncl_map {V : Type u} [Quiver.{v} V] (P : V → Prop)
    {x y : {z : V // P z}} (f : x ⟶ y) : (subtypeIncl P).map f = f := rfl

@[simp, grind =] theorem mapTotal_subtypeIncl {V : Type u} [Quiver.{v} V] (P : V → Prop)
    (a : Total {z : V // P z}) :
    (subtypeIncl P).mapTotal a = ⟨a.left.1, a.right.1, a.hom⟩ := rfl

/-- The total-arrow inclusion `(subtypeIncl P).mapTotal` is injective. -/
theorem mapTotal_subtypeIncl_injective {V : Type u} [Quiver.{v} V] (P : V → Prop) :
    Function.Injective (subtypeIncl P).mapTotal :=
  (subtypeIncl P).mapTotal_injective Subtype.val_injective (fun ⦃_ _⦄ _ _ h ↦ h)

/-- The underlying undirected simple graph of `{x : V // P x}` coincides with
`(TauCeti.Quiver.underlyingGraph V).induce {x : V | P x}`. -/
theorem underlyingGraph_subtype_eq_induce {V : Type u} [Quiver.{v} V] (P : V → Prop) :
    TauCeti.Quiver.underlyingGraph {x : V // P x} =
      (TauCeti.Quiver.underlyingGraph V).induce {x : V | P x} := by
  ext x y
  rw [TauCeti.Quiver.underlyingGraph_adj, SimpleGraph.induce_adj,
    TauCeti.Quiver.underlyingGraph_adj]
  exact and_congr (not_congr Subtype.ext_iff) Iff.rfl

/-- For any vertex set `B : Set V`, `underlyingGraph B = (underlyingGraph V).induce B`. -/
theorem underlyingGraph_set_eq_induce {V : Type u} [Quiver.{v} V] (B : Set V) :
    TauCeti.Quiver.underlyingGraph B = (TauCeti.Quiver.underlyingGraph V).induce B :=
  underlyingGraph_subtype_eq_induce (· ∈ B)

private theorem eq_nil_or_toPath_comp {V : Type u} [Quiver.{v} V] {u v : V} (p : Path u v) :
    (∃ h : u = v, p = h ▸ Path.nil) ∨
      ∃ (x : V) (e : u ⟶ x) (r : Path x v), p = e.toPath.comp r := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons p' e' ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨x, e, r, rfl⟩
    · exact Or.inr ⟨_, e', Path.nil, rfl⟩
    · exact Or.inr ⟨x, e, r.cons e', by rw [Path.comp_cons]⟩

private theorem vertices_eq_cons_map_right {V : Type u} [Quiver.{v} V] {a b : V} (p : Path a b) :
    p.vertices = a :: p.toTotalList.map Total.right := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [Path.vertices_cons, List.concat_eq_append, ih, Path.toTotalList_cons, List.map_append,
      List.map_singleton, List.cons_append]

private theorem perm_map_right_dropLast {V : Type u} [Quiver.{v} V] {v : V} (c : Path v v) :
    List.Perm (c.toTotalList.map Total.right) c.vertices.dropLast := by
  have heq : v :: c.toTotalList.map Total.right = c.vertices.dropLast ++ [v] :=
    (vertices_eq_cons_map_right c).symm.trans c.dropLast_append_end_eq.symm
  cases hdl : c.vertices.dropLast with
  | nil =>
    rw [hdl, List.nil_append] at heq
    rw [List.cons.inj heq |>.2]
  | cons x tl =>
    have hh := c.vertices_head?
    rw [← c.dropLast_append_end_eq, hdl, List.cons_append, List.head?_cons,
      Option.some.injEq] at hh
    subst hh
    rw [hdl, List.cons_append] at heq
    rw [List.cons.inj heq |>.2]
    exact List.perm_append_comm

private theorem exists_nodup_path_subset {V : Type u} [Quiver.{v} V] {u v : V} (p : Path u v) :
    ∃ q : Path u v, q.vertices.Nodup ∧
      (∀ z ∈ q.vertices, z ∈ p.vertices) ∧ (∀ e ∈ q.toTotalList, e ∈ p.toTotalList) := by
  induction p with
  | nil => exact ⟨Path.nil, by simp, fun _ hz ↦ hz, fun _ he ↦ he⟩
  | @cons w y p' e ih =>
    obtain ⟨q', hq'nodup, hq'v, hq'e⟩ := ih
    by_cases hy : y ∈ q'.vertices
    · obtain ⟨q₁, q₂, hq_eq⟩ := q'.exists_eq_comp_of_mem_vertices hy
      subst hq_eq
      have hy_q₂ : y ∈ q₂.vertices := q₂.start_mem_vertices
      have hq₁_nodup : q₁.vertices.Nodup := by
        rw [Path.vertices_comp, List.nodup_append] at hq'nodup
        rw [← q₁.dropLast_append_end_eq, List.nodup_append]
        refine ⟨hq'nodup.1, List.nodup_singleton y, fun a ha b hb hab ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst b
        exact hq'nodup.2.2 a ha y hy_q₂ hab
      refine ⟨q₁, hq₁_nodup, fun z hz ↦ ?_, fun a ha ↦ ?_⟩
      · rw [Path.vertices_cons, List.concat_eq_append, List.mem_append]; left; apply hq'v
        rw [Path.vertices_comp, List.mem_append]
        rw [← q₁.dropLast_append_end_eq, List.mem_append, List.mem_singleton] at hz
        exact hz.elim Or.inl (fun h ↦ Or.inr (h ▸ hy_q₂))
      · rw [Path.toTotalList_cons, List.mem_append]; left; apply hq'e
        rw [Path.toTotalList_comp, List.mem_append]; exact Or.inl ha
    · refine ⟨q'.cons e, ?_, fun z hz ↦ ?_, fun a ha ↦ ?_⟩
      · rw [Path.vertices_cons, List.nodup_concat]; exact ⟨hy, hq'nodup⟩
      · rw [Path.vertices_cons, List.concat_eq_append, List.mem_append] at hz ⊢
        exact hz.imp (hq'v z) id
      · rw [Path.toTotalList_cons, List.mem_append] at ha ⊢; exact ha.imp (hq'e a) id

/-- The number of bundled arrows in `w : SimpleCycle V` equals the length of any vertex-simple
closed path representing `w`. -/
theorem SimpleCycle.card_arrows_eq_length {V : Type u} [Quiver.{v} V] (w : SimpleCycle V) {v : V}
    {c : Path v v} (hc : c.IsCycle) (hmem : ∀ e : Total V, e ∈ w.arrows ↔ e ∈ c.toTotalList) :
    w.arrows.card = c.length := by
  classical
  have hfin : w.arrows = c.toTotalList.toFinset := by ext e; rw [hmem, List.mem_toFinset]
  rw [hfin, List.toFinset_card_of_nodup (nodup_toTotalList_of_isCycle hc), Path.length_toTotalList]

private theorem eq_of_nodup_map_right {V : Type u} [Quiver.{v} V] {L : List (Total V)}
    (hnd : (L.map Total.right).Nodup) {x y : Total V} (hx : x ∈ L) (hy : y ∈ L)
    (hf : x.right = y.right) : x = y := by
  induction L with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hnd.1 (hf ▸ List.mem_map_of_mem hy')).elim
    · exact (hnd.1 (hf.symm ▸ List.mem_map_of_mem hx')).elim
    · exact ih hnd.2 hx' hy'

/-- In any simple oriented cycle `w`, no two distinct arrows share the same target vertex. -/
theorem SimpleCycle.right_injOn {V : Type u} [Quiver.{v} V] (w : SimpleCycle V) :
    Set.InjOn Total.right (w.arrows : Set (Total V)) := by
  rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
  have hnodup := (perm_map_right_dropLast c).nodup_iff.mpr hc.2
  exact fun _ he₁ _ he₂ heq ↦ eq_of_nodup_map_right hnodup ((hmem _).mp he₁) ((hmem _).mp he₂) heq

variable (V : Type u) [Quiver.{v} V]

/-- A quiver `V` is *loopless* (has no `1`-cycles) if every self-hom type `i ⟶ i` is empty. -/
@[expose] def IsLoopless : Prop := ∀ i : V, IsEmpty (i ⟶ i)

/-- Definitional unfolding of `IsLoopless`. -/
theorem isLoopless_def : IsLoopless V = ∀ i : V, IsEmpty (i ⟶ i) := rfl

/-- Equivalence unfolding `IsLoopless`. -/
@[grind =] theorem isLoopless_iff : IsLoopless V ↔ ∀ i : V, IsEmpty (i ⟶ i) := Iff.rfl

variable {V}

/-- Arrows of a loopless quiver have distinct source and target vertices. -/
theorem IsLoopless.ne_of_hom (h : IsLoopless V) {i j : V} (e : i ⟶ j) : i ≠ j := by
  rintro rfl; exact (h i).false e

/-- Every bundled arrow on a loopless quiver satisfies `a.left ≠ a.right`. -/
theorem IsLoopless.left_ne_right (h : IsLoopless V) (a : Total V) : a.left ≠ a.right :=
  h.ne_of_hom a.hom

/-- Every bundled arrow on a loopless quiver gives an edge in `underlyingGraph V`. -/
theorem IsLoopless.underlyingGraph_adj_of_total (h : IsLoopless V) (a : Total V) :
    (TauCeti.Quiver.underlyingGraph V).Adj a.left a.right :=
  TauCeti.Quiver.underlyingGraph_adj_of_hom a.hom (h.left_ne_right a)

/-- Every induced vertex-subtype quiver of a loopless quiver is loopless. -/
theorem IsLoopless.subtype (h : IsLoopless V) (P : V → Prop) : IsLoopless {x : V // P x} :=
  fun x ↦ h x.1

/-- Every simple oriented cycle on a loopless quiver contains at least `2` arrows. -/
theorem IsLoopless.two_le_card_arrows (h : IsLoopless V) (w : SimpleCycle V) :
    2 ≤ w.arrows.card := by
  rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
  rw [w.card_arrows_eq_length hc hmem]
  have hpos := hc.1
  rcases c with _ | ⟨_ | ⟨_, _⟩, e⟩
  · simp at hpos
  · exact ((h v).false e).elim
  · simp

variable (V)

/-- A quiver `V` is *antisymmetric* (no `1`- or `2`-cycles) if arrows between any pair of nodes go
in at most one direction. -/
@[expose] def IsAntisymmetricQuiver : Prop := ∀ i j : V, Nonempty (i ⟶ j) → IsEmpty (j ⟶ i)

/-- Definitional unfolding of `IsAntisymmetricQuiver`. -/
theorem isAntisymmetricQuiver_def :
    IsAntisymmetricQuiver V = ∀ i j : V, Nonempty (i ⟶ j) → IsEmpty (j ⟶ i) := rfl

/-- Equivalence unfolding `IsAntisymmetricQuiver`. -/
@[grind =] theorem isAntisymmetricQuiver_iff :
    IsAntisymmetricQuiver V ↔ ∀ i j : V, Nonempty (i ⟶ j) → IsEmpty (j ⟶ i) := Iff.rfl

variable {V}

/-- Every antisymmetric quiver is loopless. -/
theorem IsAntisymmetricQuiver.isLoopless (h : IsAntisymmetricQuiver V) : IsLoopless V :=
  fun i ↦ ⟨fun e ↦ (h i i ⟨e⟩).false e⟩

/-- Every induced vertex-subtype quiver of an antisymmetric quiver is antisymmetric. -/
theorem IsAntisymmetricQuiver.subtype (h : IsAntisymmetricQuiver V) (P : V → Prop) :
    IsAntisymmetricQuiver {x : V // P x} :=
  fun x y hxy ↦ h x.1 y.1 hxy

/-- Every simple oriented cycle on an antisymmetric quiver contains at least `3` arrows. -/
theorem IsAntisymmetricQuiver.three_le_card_arrows (h : IsAntisymmetricQuiver V)
    (w : SimpleCycle V) : 3 ≤ w.arrows.card := by
  rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
  rw [w.card_arrows_eq_length hc hmem]
  have hpos := hc.1
  rcases c with _ | ⟨_ | ⟨_ | ⟨_, _⟩, e₂⟩, e₁⟩
  · simp at hpos
  · exact ((h.isLoopless v).false e₁).elim
  · exact ((h v _ ⟨e₂⟩).false e₁).elim
  · simp

end SubquiverAndCycles

section DSZQuiver

/-- Node carrier of the Dirac–Schwinger–Zwanziger quiver attached to an integer pairing
$\kappa : V \to V \to \mathbb{Z}$, with $\max(\kappa_{ij}, 0)$ arrows from $i$ to $j$
(Section 1, Eq. (1.1)). -/
@[ext] structure DSZCenter {V : Type u} (κ : V → V → ℤ) : Type u where
  /-- Underlying center index in `V`. -/
  val : V

namespace DSZCenter

/-- Canonical bijection between `DSZCenter κ` and `V`. -/
@[expose] def equiv {V : Type u} (κ : V → V → ℤ) : DSZCenter κ ≃ V where
  toFun i := i.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply {V : Type u} (κ : V → V → ℤ) (i : DSZCenter κ) :
    equiv κ i = i.val := rfl

@[simp, grind =] theorem equiv_symm_apply {V : Type u} (κ : V → V → ℤ) (v : V) :
    (equiv κ).symm v = ⟨v⟩ := rfl

end DSZCenter

/-- Decidable equality on `DSZCenter κ`. -/
@[expose, instance_reducible] def DSZCenter.instDecidableEq {V : Type u} [DecidableEq V]
    (κ : V → V → ℤ) : DecidableEq (DSZCenter κ) := Equiv.decidableEq (DSZCenter.equiv κ)
/-- Finiteness of `DSZCenter κ`. -/
@[instance_reducible] def DSZCenter.instFintype {V : Type u} [Fintype V] (κ : V → V → ℤ) :
    Fintype (DSZCenter κ) := Fintype.ofEquiv V (DSZCenter.equiv κ).symm
/-- Nonemptiness of `DSZCenter κ`. -/
theorem DSZCenter.instNonempty {V : Type u} [Nonempty V] (κ : V → V → ℤ) :
    Nonempty (DSZCenter κ) := (DSZCenter.equiv κ).nonempty
/-- Nontriviality of `DSZCenter κ`. -/
theorem DSZCenter.instNontrivial {V : Type u} [Nontrivial V] (κ : V → V → ℤ) :
    Nontrivial (DSZCenter κ) := (DSZCenter.equiv κ).nontrivial
/-- Quiver structure on `DSZCenter κ` having `Int.toNat (κ i.val j.val)` arrows from `i` to `j`. -/
@[expose, instance_reducible] def DSZCenter.instQuiver {V : Type u} (κ : V → V → ℤ) :
    Quiver.{0} (DSZCenter κ) where
  Hom i j := Fin (Int.toNat (κ i.val j.val))

scoped[Papers.arxiv_2110_06652] attribute [instance]
  DSZCenter.instDecidableEq DSZCenter.instFintype DSZCenter.instNonempty
  DSZCenter.instNontrivial DSZCenter.instQuiver

/-- Finiteness of hom-types on `DSZCenter κ`. -/
@[instance_reducible] def DSZCenter.instFintypeHom {V : Type u} (κ : V → V → ℤ)
    (i j : DSZCenter κ) : Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype (Fin (Int.toNat (κ i.val j.val))))
/-- Decidable equality on hom-types of `DSZCenter κ`. -/
@[instance_reducible] def DSZCenter.instDecidableEqHom {V : Type u} (κ : V → V → ℤ)
    (i j : DSZCenter κ) : DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq (Fin (Int.toNat (κ i.val j.val))))

scoped[Papers.arxiv_2110_06652] attribute [instance]
  DSZCenter.instFintypeHom DSZCenter.instDecidableEqHom

namespace DSZCenter

/-- The number of arrows from `i` to `j` in `DSZCenter κ` is `Int.toNat (κ i.val j.val)`. -/
@[simp] theorem card_hom {V : Type u} (κ : V → V → ℤ) (i j : DSZCenter κ) :
    Fintype.card (i ⟶ j) = Int.toNat (κ i.val j.val) := Fintype.card_fin _

/-- There exists an arrow `i ⟶ j` in `DSZCenter κ` iff `0 < κ i.val j.val`. -/
theorem nonempty_hom_iff {V : Type u} (κ : V → V → ℤ) (i j : DSZCenter κ) :
    Nonempty (i ⟶ j) ↔ 0 < κ i.val j.val := by
  change Nonempty (Fin (Int.toNat (κ i.val j.val))) ↔ _
  rw [Fin.pos_iff_nonempty.symm]; omega

/-- For a skew-symmetric Dirac pairing `κ i j = -κ j i`, the signed arrow count recovers `κ`. -/
theorem card_hom_sub_card_hom {V : Type u} {κ : V → V → ℤ}
    (hskew : ∀ x y : V, κ x y = -κ y x) (i j : DSZCenter κ) :
    (Fintype.card (i ⟶ j) : ℤ) - (Fintype.card (j ⟶ i) : ℤ) = κ i.val j.val := by
  rw [card_hom, card_hom, hskew j.val i.val]; omega

/-- For a skew-symmetric Dirac pairing `κ i j = -κ j i`, `DSZCenter κ` is antisymmetric. -/
theorem isAntisymmetricQuiver {V : Type u} {κ : V → V → ℤ}
    (hskew : ∀ x y : V, κ x y = -κ y x) : IsAntisymmetricQuiver (DSZCenter κ) := by
  intro i j hij
  rw [nonempty_hom_iff] at hij
  refine ⟨fun e ↦ ?_⟩
  have hji : 0 < κ j.val i.val := (nonempty_hom_iff κ j i).mp ⟨e⟩
  have := hskew i.val j.val; omega

/-- For a skew-symmetric Dirac pairing `κ i j = -κ j i`, `DSZCenter κ` is loopless. -/
theorem isLoopless {V : Type u} {κ : V → V → ℤ}
    (hskew : ∀ x y : V, κ x y = -κ y x) : IsLoopless (DSZCenter κ) :=
  (isAntisymmetricQuiver hskew).isLoopless

end DSZCenter

end DSZQuiver

/-! ### 2. Biconnected Quivers, Blocks, and the Block-Cut Tree (Section 2.2, Appendix A.2) -/

section BiconnectedAndBlocks

variable (V : Type u) [Quiver.{v} V]

/-- A quiver `V` is *biconnected* if its underlying undirected simple graph is biconnected. -/
def IsBiconnectedQuiver : Prop := (TauCeti.Quiver.underlyingGraph V).IsBiconnected

/-- Definitional unfolding of `IsBiconnectedQuiver`. -/
theorem isBiconnectedQuiver_def :
    IsBiconnectedQuiver V = (TauCeti.Quiver.underlyingGraph V).IsBiconnected := by rfl

/-- Equivalence unfolding `IsBiconnectedQuiver`. -/
@[grind =] theorem isBiconnectedQuiver_iff :
    IsBiconnectedQuiver V ↔
      IsWeaklyConnected V ∧ ∀ i : V, ¬ (TauCeti.Quiver.underlyingGraph V).IsCutVertex i := by
  rw [isBiconnectedQuiver_def, SimpleGraph.isBiconnected_iff, isWeaklyConnected_def]

variable {V}

/-- Every biconnected quiver is weakly connected. -/
theorem IsBiconnectedQuiver.isWeaklyConnected (h : IsBiconnectedQuiver V) :
    IsWeaklyConnected V := (isBiconnectedQuiver_iff V).mp h |>.1

/-- A biconnected quiver has no cut vertex in its underlying simple graph. -/
theorem IsBiconnectedQuiver.not_isCutVertex (h : IsBiconnectedQuiver V) (i : V) :
    ¬ (TauCeti.Quiver.underlyingGraph V).IsCutVertex i :=
  (isBiconnectedQuiver_iff V).mp h |>.2 i

/-- A quiver `V` is biconnected iff it is weakly connected and deleting any single node `i` leaves
a preconnected underlying graph on `{j : V // j ≠ i}` (Appendix A.2). -/
theorem isBiconnectedQuiver_iff_preconnected_compl :
    IsBiconnectedQuiver V ↔
      IsWeaklyConnected V ∧
        ∀ i : V, (TauCeti.Quiver.underlyingGraph {j : V // j ≠ i}).Preconnected := by
  rw [isBiconnectedQuiver_iff]
  refine and_congr_right fun hconn ↦ forall_congr' fun i ↦ ?_
  rw [isWeaklyConnected_def] at hconn
  rw [hconn.isCutVertex_iff_not_preconnected, not_not, underlyingGraph_subtype_eq_induce]; rfl

/-- A quiver `V` is biconnected iff it is weakly connected and for every node `i : V`, the
complement `{j : V // j ≠ i}` is either weakly connected or a subsingleton. -/
theorem isBiconnectedQuiver_iff_compl_connected_or_subsingleton :
    IsBiconnectedQuiver V ↔
      IsWeaklyConnected V ∧
        ∀ i : V, IsWeaklyConnected {j : V // j ≠ i} ∨ Subsingleton {j : V // j ≠ i} := by
  rw [isBiconnectedQuiver_iff_preconnected_compl]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [isWeaklyConnected_def]
  refine ⟨fun hpre ↦ ?_, fun h ↦ h.elim (·.preconnected) fun _ x y ↦ Subsingleton.elim x y ▸ .rfl⟩
  by_cases hne : Nonempty {j : V // j ≠ i}
  · exact Or.inl ⟨hpre⟩
  · rw [not_nonempty_iff] at hne; exact Or.inr inferInstance

/-- On a quiver `V` with at least two nodes (`[Nontrivial V]`), `V` is biconnected iff it is weakly
connected and removing any node `i` leaves a weakly connected quiver `{j : V // j ≠ i}`. -/
theorem isBiconnectedQuiver_iff_compl_isWeaklyConnected [Nontrivial V] :
    IsBiconnectedQuiver V ↔
      IsWeaklyConnected V ∧ ∀ i : V, IsWeaklyConnected {j : V // j ≠ i} := by
  rw [isBiconnectedQuiver_iff_preconnected_compl]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  obtain ⟨j, hji⟩ := exists_ne i
  have : Nonempty {x : V // x ≠ i} := ⟨⟨j, hji⟩⟩
  rw [isWeaklyConnected_def, SimpleGraph.connected_iff]
  exact ⟨fun hp ↦ ⟨hp, inferInstance⟩, fun hc ↦ hc.1⟩

/-- Deleting any single node from a nontrivial biconnected quiver leaves a weakly connected
subquiver. -/
theorem IsBiconnectedQuiver.isWeaklyConnected_compl [Nontrivial V] (h : IsBiconnectedQuiver V)
    (i : V) : IsWeaklyConnected {j : V // j ≠ i} :=
  (isBiconnectedQuiver_iff_compl_isWeaklyConnected.mp h).2 i

/-- The blocks of `TauCeti.Quiver.underlyingGraph V` are precisely the maximal vertex subsets whose
induced subquiver is biconnected. -/
theorem isBlock_underlyingGraph_iff_maximal_isBiconnectedQuiver (B : Set V) :
    (TauCeti.Quiver.underlyingGraph V).IsBlock B ↔
      Maximal (fun C : Set V ↦ IsBiconnectedQuiver C) B := by
  rw [SimpleGraph.isBlock_iff, maximal_subset_iff]
  have hiff : ∀ C : Set V,
      (((TauCeti.Quiver.underlyingGraph V).induce C).Connected ∧
        ∀ v, ¬ ((TauCeti.Quiver.underlyingGraph V).induce C).IsCutVertex v) ↔
        IsBiconnectedQuiver C := by
    intro C; rw [isBiconnectedQuiver_iff, isWeaklyConnected_def, underlyingGraph_set_eq_induce]
  refine ⟨fun ⟨hconn, hcut, hmax⟩ ↦ ⟨(hiff B).mp ⟨hconn, hcut⟩, fun C hC hBC ↦ ?_⟩,
    fun ⟨hB, hmax⟩ ↦ ?_⟩
  · obtain ⟨hcC, hcutC⟩ := (hiff C).mpr hC; exact hmax hcC hcutC hBC
  · obtain ⟨hcB, hcutB⟩ := (hiff B).mpr hB
    exact ⟨hcB, hcutB, fun {C} hcC hcutC hBC ↦ hmax ((hiff C).mp ⟨hcC, hcutC⟩) hBC⟩

/-- Every block `b : (TauCeti.Quiver.underlyingGraph V).BlockVertex` induces a biconnected
subquiver. -/
theorem isBiconnectedQuiver_block (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) :
    IsBiconnectedQuiver b.val :=
  ((isBlock_underlyingGraph_iff_maximal_isBiconnectedQuiver b.val).mp b.2).prop

/-- **Lemma A.2(i), vertex intersection (Appendix A.2)**: Two distinct biconnected
components of a quiver share at most one node. -/
theorem inter_subsingleton_of_ne_blockVertex
    {b₁ b₂ : (TauCeti.Quiver.underlyingGraph V).BlockVertex} (hne : b₁ ≠ b₂) :
    (b₁.val ∩ b₂.val).Subsingleton :=
  b₁.2.inter_subsingleton b₂.2 fun h ↦ hne (Subtype.ext h)

/-- **Lemma A.2(i), unique block of an arrow (Appendix A.2)**: On a loopless quiver,
every bundled arrow belongs to a unique biconnected component. -/
theorem existsUnique_block_of_arrow (hloop : IsLoopless V) (a : Total V) :
    ∃! b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
      a.left ∈ b.val ∧ a.right ∈ b.val := by
  obtain ⟨B, ⟨hB, huvB⟩, huniq⟩ :=
    (hloop.underlyingGraph_adj_of_total a).existsUnique_isBlock_superset_pair
  refine ⟨⟨B, hB⟩, ⟨huvB (by simp), huvB (by simp)⟩, fun b' ⟨hl, hr⟩ ↦ Subtype.ext ?_⟩
  refine huniq b'.val ⟨b'.2, fun x hx ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact hl
  · exact Set.mem_singleton_iff.mp hx ▸ hr

/-- The unique biconnected component containing a bundled arrow `a` of a loopless quiver. -/
noncomputable def arrowBlock (hloop : IsLoopless V) (a : Total V) :
    (TauCeti.Quiver.underlyingGraph V).BlockVertex :=
  (existsUnique_block_of_arrow hloop a).choose

/-- Both endpoints of `a` belong to `(arrowBlock hloop a).val`. -/
theorem arrowBlock_spec (hloop : IsLoopless V) (a : Total V) :
    a.left ∈ (arrowBlock hloop a).val ∧ a.right ∈ (arrowBlock hloop a).val :=
  (existsUnique_block_of_arrow hloop a).choose_spec.1

/-- Any block containing both endpoints of `a` equals `arrowBlock hloop a`. -/
theorem eq_arrowBlock_of_mem (hloop : IsLoopless V) {a : Total V}
    {b : (TauCeti.Quiver.underlyingGraph V).BlockVertex} (hl : a.left ∈ b.val)
    (hr : a.right ∈ b.val) : b = arrowBlock hloop a :=
  (existsUnique_block_of_arrow hloop a).choose_spec.2 b ⟨hl, hr⟩

/-- `arrowBlock hloop a = b` iff both endpoints of `a` lie in `b.val`. -/
theorem arrowBlock_eq_iff (hloop : IsLoopless V) {a : Total V}
    {b : (TauCeti.Quiver.underlyingGraph V).BlockVertex} :
    arrowBlock hloop a = b ↔ a.left ∈ b.val ∧ a.right ∈ b.val :=
  ⟨fun h ↦ h ▸ arrowBlock_spec hloop a, fun ⟨hl, hr⟩ ↦ (eq_arrowBlock_of_mem hloop hl hr).symm⟩

/-- **Lemma A.2(i), arrow partition (Appendix A.2)**: Canonical bijection partitioning
the bundled arrows `Total V` of a loopless quiver across `Total b.val` of its blocks. -/
noncomputable def totalEquivSigmaBlockArrows (hloop : IsLoopless V) :
    Total V ≃ Σ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, Total b.val where
  toFun a := ⟨arrowBlock hloop a,
    ⟨⟨a.left, (arrowBlock_spec hloop a).1⟩, ⟨a.right, (arrowBlock_spec hloop a).2⟩, a.hom⟩⟩
  invFun s := ⟨s.2.left.1, s.2.right.1, s.2.hom⟩
  left_inv _ := rfl
  right_inv s := by
    have h_ext : ∀ {b₁ b₂ : (TauCeti.Quiver.underlyingGraph V).BlockVertex}
        {a₁ : Total b₁.val} {a₂ : Total b₂.val}, b₁ = b₂ →
        (subtypeIncl (· ∈ b₁.val)).mapTotal a₁ = (subtypeIncl (· ∈ b₂.val)).mapTotal a₂ →
        (⟨b₁, a₁⟩ : Σ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, Total b.val) =
          ⟨b₂, a₂⟩ := by
      rintro b₁ b₂ a₁ a₂ rfl ha
      exact congrArg (Sigma.mk b₁) (mapTotal_subtypeIncl_injective _ ha)
    exact h_ext (eq_arrowBlock_of_mem hloop s.2.left.2 s.2.right.2).symm rfl

@[simp, grind =] theorem totalEquivSigmaBlockArrows_fst (hloop : IsLoopless V)
    (a : Total V) : (totalEquivSigmaBlockArrows hloop a).1 = arrowBlock hloop a := by rfl

@[simp, grind =] theorem totalEquivSigmaBlockArrows_symm_apply (hloop : IsLoopless V)
    (s : Σ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, Total b.val) :
    (totalEquivSigmaBlockArrows hloop).symm s =
      (subtypeIncl (· ∈ s.1.val)).mapTotal s.2 := by rfl

private theorem walk_of_nodup_path {u v : V} (p : Path u v) (hp : p.vertices.Nodup) :
    ∃ w : (TauCeti.Quiver.underlyingGraph V).Walk u v, w.support = p.vertices := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons q e ih =>
    rw [Path.vertices_cons, List.nodup_concat] at hp
    obtain ⟨w, hw⟩ := ih hp.2
    have hadj : (TauCeti.Quiver.underlyingGraph V).Adj _ _ :=
      TauCeti.Quiver.underlyingGraph_adj_of_hom e (fun h ↦ hp.1 (h ▸ q.end_mem_vertices))
    exact ⟨w.concat hadj, by
      rw [SimpleGraph.Walk.support_concat, hw, Path.vertices_cons, List.concat_eq_append]⟩

private def liftPathToSet {B : Set V} {u v : V} :
    (p : Path u v) → (hp : ∀ z ∈ p.vertices, z ∈ B) →
      Path (⟨u, hp u p.start_mem_vertices⟩ : B) ⟨v, hp v p.end_mem_vertices⟩
  | .nil, _ => .nil
  | .cons q e, hp =>
    (liftPathToSet q fun z hz ↦ hp z (by
      rw [Path.vertices_cons, List.concat_eq_append, List.mem_append]; exact Or.inl hz)).cons e

private theorem mapPath_liftPathToSet {B : Set V} {u v : V} (p : Path u v)
    (hp : ∀ z ∈ p.vertices, z ∈ B) :
    (subtypeIncl (· ∈ B)).mapPath (liftPathToSet p hp) = p := by
  induction p with
  | nil => rfl
  | cons q e ih => exact congrArg (fun r : Path u _ ↦ r.cons e) (ih _)

private theorem toTotalList_mapPath_subtypeIncl (P : V → Prop) {x y : {z : V // P z}}
    (p : Path x y) :
    ((subtypeIncl P).mapPath p).toTotalList =
      p.toTotalList.map (subtypeIncl P).mapTotal := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [Prefunctor.mapPath_cons, Path.toTotalList_cons, Path.toTotalList_cons, List.map_append,
      List.map_singleton, ih]; rfl

/-- Push forward a simple oriented cycle from an induced vertex-subtype quiver `{z : V // P z}`
into `SimpleCycle V`. -/
noncomputable def pushSimpleCycle (P : V → Prop) (w : SimpleCycle {z : V // P z}) :
    SimpleCycle V :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ a b : V, DecidableEq (a ⟶ b) := fun a b ↦ Classical.decEq (a ⟶ b)
  { arrows := w.arrows.map ⟨(subtypeIncl P).mapTotal, mapTotal_subtypeIncl_injective P⟩
    isSimpleCycle := by
      rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
      refine ⟨(subtypeIncl P).obj v, (subtypeIncl P).mapPath c,
        ⟨by rw [Prefunctor.length_mapPath]; exact hc.1, ?_⟩, fun e ↦ ?_⟩
      · rw [Prefunctor.vertices_mapPath, ← List.map_dropLast]
        exact hc.2.map Subtype.val_injective
      · rw [Finset.mem_map, toTotalList_mapPath_subtypeIncl, List.mem_map]
        simp only [Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, hae⟩ ↦ ⟨a, (hmem a).mp ha, hae⟩,
          fun ⟨a, ha, hae⟩ ↦ ⟨a, (hmem a).mpr ha, hae⟩⟩ }

/-- An arrow of `V` belongs to `pushSimpleCycle P w` iff it is the image of an arrow of `w`. -/
@[grind =] theorem mem_arrows_pushSimpleCycle (P : V → Prop)
    (w : SimpleCycle {z : V // P z}) (e : Total V) :
    e ∈ (pushSimpleCycle P w).arrows ↔
      ∃ a ∈ w.arrows, (subtypeIncl P).mapTotal a = e := by
  dsimp only [pushSimpleCycle]; rw [Finset.mem_map]; rfl

/-- Pushing simple cycles forward along `subtypeIncl P` is injective. -/
theorem pushSimpleCycle_injective (P : V → Prop) :
    Function.Injective (pushSimpleCycle P) := by
  intro w₁ w₂ heq; ext a
  have hm := Finset.ext_iff.mp (SimpleCycle.ext_iff.mp heq) ((subtypeIncl P).mapTotal a)
  rw [mem_arrows_pushSimpleCycle, mem_arrows_pushSimpleCycle] at hm
  exact ⟨fun ha ↦ by obtain ⟨a', ha', h'⟩ := hm.mp ⟨a, ha, rfl⟩
                     exact mapTotal_subtypeIncl_injective P h' ▸ ha',
    fun ha ↦ by obtain ⟨a', ha', h'⟩ := hm.mpr ⟨a, ha, rfl⟩
                exact mapTotal_subtypeIncl_injective P h' ▸ ha'⟩

/-- On a loopless quiver, every simple oriented cycle `w : SimpleCycle V` has all its arrows
contained in a unique biconnected component (Appendix A.2). -/
theorem existsUnique_block_of_simpleCycle (hloop : IsLoopless V)
    (w : SimpleCycle V) :
    ∃! b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
      ∀ a ∈ w.arrows, a.left ∈ b.val ∧ a.right ∈ b.val := by
  let C : Set V := {x : V | ∃ a ∈ w.arrows, a.left = x}
  have hmem_right : ∀ a ∈ w.arrows, a.right ∈ C := by
    intro a ha
    rcases w.isSimpleCycle with ⟨_, c, _, hmem⟩
    have hr_in : a.right ∈ c.toTotalList.map Total.left := by
      rw [map_left_toTotalList]
      exact (perm_map_right_dropLast c).subset (List.mem_map_of_mem ((hmem a).mp ha))
    obtain ⟨e', he', he'l⟩ := List.mem_map.mp hr_in
    exact ⟨e', (hmem e').mpr he', he'l⟩
  have hpath_avoid : ∀ x : C, ∃ (u z : V) (r : Path u z),
      (TauCeti.Quiver.underlyingGraph V).Adj x.1 u ∧ r.vertices.Nodup ∧ x.1 ∉ r.vertices ∧
      ∀ y : V, y ∈ C ↔ y = x.1 ∨ y ∈ r.vertices := by
    rintro ⟨x, a_x, ha_x, rfl⟩
    obtain ⟨q, ⟨hqc, hqmem⟩, -⟩ := w.existsUnique_complPath ha_x
    have hq_ne : q.length ≠ 0 := fun h0 ↦ hloop.left_ne_right a_x (q.eq_of_length_zero h0).symm
    obtain ⟨z, r, e_last, rfl⟩ := (Path.length_ne_zero_iff_eq_cons q).mp hq_ne
    have hdrop : (a_x.hom.toPath.comp (r.cons e_last)).vertices.dropLast =
        a_x.left :: r.vertices := by
      rw [Path.vertices_comp, Path.vertices_toPath, Path.vertices_cons]
      change (a_x.left :: r.vertices.concat a_x.left).dropLast = a_x.left :: r.vertices
      rw [List.dropLast_cons_of_ne_nil (by simp), List.concat_eq_append, List.dropLast_concat]
    have hnodup : (a_x.left :: r.vertices).Nodup := hdrop ▸ hqc.2
    rw [List.nodup_cons] at hnodup
    refine ⟨a_x.right, z, r, hloop.underlyingGraph_adj_of_total a_x,
      hnodup.2, hnodup.1, fun y ↦ ?_⟩
    have hleft_eq : (a_x.hom.toPath.comp (r.cons e_last)).toTotalList.map Total.left =
        a_x.left :: r.vertices := by rw [map_left_toTotalList, hdrop]
    simp only [C, Set.mem_ofPred_eq, ← List.mem_cons]
    rw [← hleft_eq, List.mem_map]
    exact ⟨fun ⟨a, ha, hal⟩ ↦ ⟨a, (hqmem a).mp ha, hal⟩,
      fun ⟨a, ha, hal⟩ ↦ ⟨a, (hqmem a).mpr ha, hal⟩⟩
  obtain ⟨a₀, ha₀⟩ := w.arrows_nonempty
  have hC_ne : Nonempty C := ⟨⟨a₀.left, a₀, ha₀, rfl⟩⟩
  have hC_conn : ((TauCeti.Quiver.underlyingGraph V).induce C).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    let _ : DecidableEq C := Classical.decEq C
    by_cases hxy : x = y
    · subst hxy; exact .rfl
    · obtain ⟨u, z, r, hadj_xu, hr_nodup, -, hC_iff⟩ := hpath_avoid x
      obtain ⟨wr, hwr⟩ := walk_of_nodup_path r hr_nodup
      have hwr_mem : ∀ t ∈ wr.support, t ∈ C := fun t ht ↦ (hC_iff t).mpr (Or.inr (hwr ▸ ht))
      let uC : C := ⟨u, hwr_mem u wr.start_mem_support⟩
      let wrC := wr.induce C hwr_mem
      have hy_wrC : y ∈ wrC.support := by
        rw [SimpleGraph.Walk.support_induce, List.mem_attachWith, hwr]
        exact ((hC_iff y.1).mp y.2).resolve_left fun h ↦ hxy (Subtype.ext h.symm)
      have hadjC : ((TauCeti.Quiver.underlyingGraph V).induce C).Adj x uC := hadj_xu
      exact hadjC.reachable.trans (wrC.takeUntil y hy_wrC).reachable
  have hC_cut : ∀ x : C, ¬ ((TauCeti.Quiver.underlyingGraph V).induce C).IsCutVertex x := by
    intro x
    rw [hC_conn.isCutVertex_iff_not_preconnected, not_not]
    intro y₁ y₂
    let _ : DecidableEq ({x}ᶜ : Set C) := Classical.decEq _
    obtain ⟨u, z, r, -, hr_nodup, hx_not, hC_iff⟩ := hpath_avoid x
    obtain ⟨wr, hwr⟩ := walk_of_nodup_path r hr_nodup
    have hwr_C : ∀ t ∈ wr.support, t ∈ C := fun t ht ↦ (hC_iff t).mpr (Or.inr (hwr ▸ ht))
    let wrC := wr.induce C hwr_C
    have hwrC_not : ∀ t ∈ wrC.support, t ∈ ({x}ᶜ : Set C) := by
      intro t ht htx
      rw [Set.mem_singleton_iff] at htx; subst htx
      rw [SimpleGraph.Walk.support_induce, List.mem_attachWith, hwr] at ht
      exact hx_not ht
    let wrCC := wrC.induce {x}ᶜ hwrC_not
    have hmem_wrCC : ∀ y : ({x}ᶜ : Set C), y ∈ wrCC.support := by
      intro y
      rw [SimpleGraph.Walk.support_induce, List.mem_attachWith,
        SimpleGraph.Walk.support_induce, List.mem_attachWith, hwr]
      exact ((hC_iff y.1.1).mp y.1.2).resolve_left fun h ↦ y.2 (Subtype.ext h)
    exact (wrCC.takeUntil y₁ (hmem_wrCC y₁)).reachable.symm.trans
      (wrCC.takeUntil y₂ (hmem_wrCC y₂)).reachable
  obtain ⟨B, hB, hCB⟩ :=
    (TauCeti.Quiver.underlyingGraph V).exists_isBlock_superset hC_conn hC_cut
  let b₀ : (TauCeti.Quiver.underlyingGraph V).BlockVertex := ⟨B, hB⟩
  refine ⟨b₀, fun a ha ↦ ⟨hCB ⟨a, ha, rfl⟩, hCB (hmem_right a ha)⟩, fun b' hb' ↦ ?_⟩
  have hb₁ := eq_arrowBlock_of_mem hloop (a := a₀) (b := b₀)
    (hCB ⟨a₀, ha₀, rfl⟩) (hCB (hmem_right a₀ ha₀))
  have hb₂ := eq_arrowBlock_of_mem hloop (a := a₀) (b := b') (hb' a₀ ha₀).1 (hb' a₀ ha₀).2
  exact hb₂.trans hb₁.symm

/-- The unique biconnected component containing all arrows of a simple oriented cycle `w`. -/
noncomputable def simpleCycleBlock (hloop : IsLoopless V) (w : SimpleCycle V) :
    (TauCeti.Quiver.underlyingGraph V).BlockVertex :=
  (existsUnique_block_of_simpleCycle hloop w).choose

/-- Every arrow of `w` has both endpoints in `(simpleCycleBlock hloop w).val`. -/
theorem simpleCycleBlock_spec (hloop : IsLoopless V) (w : SimpleCycle V)
    {a : Total V} (ha : a ∈ w.arrows) :
    a.left ∈ (simpleCycleBlock hloop w).val ∧ a.right ∈ (simpleCycleBlock hloop w).val :=
  (existsUnique_block_of_simpleCycle hloop w).choose_spec.1 a ha

/-- Any block containing all arrows of `w` equals `simpleCycleBlock hloop w`. -/
theorem eq_simpleCycleBlock_of_mem (hloop : IsLoopless V) (w : SimpleCycle V)
    {b : (TauCeti.Quiver.underlyingGraph V).BlockVertex}
    (hb : ∀ a ∈ w.arrows, a.left ∈ b.val ∧ a.right ∈ b.val) :
    b = simpleCycleBlock hloop w :=
  (existsUnique_block_of_simpleCycle hloop w).choose_spec.2 b hb

/-- Every arrow `a ∈ w.arrows` has `arrowBlock hloop a = simpleCycleBlock hloop w`. -/
theorem arrowBlock_eq_simpleCycleBlock (hloop : IsLoopless V) {w : SimpleCycle V}
    {a : Total V} (ha : a ∈ w.arrows) :
    arrowBlock hloop a = simpleCycleBlock hloop w :=
  (eq_arrowBlock_of_mem hloop (simpleCycleBlock_spec hloop w ha).1
    (simpleCycleBlock_spec hloop w ha).2).symm

/-- The preimage of `w.arrows` in `(simpleCycleBlock hloop w).val` forms a simple cycle. -/
theorem isSimpleCycleArrowSet_preimage_block (hloop : IsLoopless V)
    (w : SimpleCycle V) :
    IsSimpleCycleArrowSet (simpleCycleBlock hloop w).val
      (w.arrows.preimage (subtypeIncl (· ∈ (simpleCycleBlock hloop w).val)).mapTotal
        (mapTotal_subtypeIncl_injective _).injOn) := by
  let b := simpleCycleBlock hloop w
  rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
  have hv_verts : ∀ z ∈ c.vertices, z ∈ b.val := by
    intro z hz
    rw [← c.dropLast_append_end_eq, ← map_left_toTotalList, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | hzv
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      exact (simpleCycleBlock_spec hloop w ((hmem e).mpr he)).1
    · subst hzv
      have hstart : z ∈ c.toTotalList.map Total.left := by
        rw [map_left_toTotalList]
        cases hdl : c.vertices.dropLast with
        | nil =>
          have hlen := congrArg List.length hdl
          rw [List.length_dropLast, Path.vertices_length, List.length_nil] at hlen
          have := hc.1; omega
        | cons x tl =>
          have hh := c.vertices_head?
          rw [← c.dropLast_append_end_eq, hdl, List.cons_append, List.head?_cons,
            Option.some.injEq] at hh
          subst hh; exact List.mem_cons_self
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hstart
      exact (simpleCycleBlock_spec hloop w ((hmem e₀).mpr he₀)).1
  let cb := liftPathToSet c hv_verts
  have hmap_cb : (subtypeIncl (· ∈ b.val)).mapPath cb = c := mapPath_liftPathToSet c hv_verts
  have hcb_cycle : cb.IsCycle := by
    refine ⟨by rw [← (subtypeIncl (· ∈ b.val)).length_mapPath cb, hmap_cb]; exact hc.1, ?_⟩
    have hverts : cb.vertices.map Subtype.val = c.vertices := by
      have h := Prefunctor.vertices_mapPath (subtypeIncl (· ∈ b.val)) cb
      rw [hmap_cb] at h; exact h.symm
    have hnd : ((cb.vertices.dropLast).map Subtype.val).Nodup := by
      rw [List.map_dropLast, hverts]; exact hc.2
    exact List.Nodup.of_map Subtype.val hnd
  have htot : c.toTotalList = cb.toTotalList.map (subtypeIncl (· ∈ b.val)).mapTotal :=
    (congrArg Path.toTotalList hmap_cb).symm.trans (toTotalList_mapPath_subtypeIncl _ cb)
  refine ⟨⟨v, hv_verts v c.start_mem_vertices⟩, cb, hcb_cycle, fun e ↦ ?_⟩
  rw [Finset.mem_preimage, hmem, htot, List.mem_map_of_injective (mapTotal_subtypeIncl_injective _)]

/-- Canonical bijection decomposing the simple oriented cycles $Q_2$ of a loopless quiver across
its biconnected components (Appendix A.2). -/
noncomputable def simpleCycleEquivSigmaBlockCycles (hloop : IsLoopless V) :
    SimpleCycle V ≃ Σ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, SimpleCycle b.val where
  toFun w := ⟨simpleCycleBlock hloop w,
    ⟨w.arrows.preimage (subtypeIncl (· ∈ (simpleCycleBlock hloop w).val)).mapTotal
      (mapTotal_subtypeIncl_injective _).injOn,
      isSimpleCycleArrowSet_preimage_block hloop w⟩⟩
  invFun s := pushSimpleCycle (· ∈ s.1.val) s.2
  left_inv w := by
    ext e; rw [mem_arrows_pushSimpleCycle]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩; dsimp only at ha; rw [Finset.mem_preimage] at ha; exact ha
    · have hb := simpleCycleBlock_spec hloop w he
      exact ⟨⟨⟨e.left, hb.1⟩, ⟨e.right, hb.2⟩, e.hom⟩,
        by dsimp only; rw [Finset.mem_preimage]; exact he, rfl⟩
  right_inv s := by
    rcases s with ⟨b, wb⟩
    let wV := pushSimpleCycle (· ∈ b.val) wb
    have hb_eq : simpleCycleBlock hloop wV = b := by
      refine (eq_simpleCycleBlock_of_mem hloop wV fun e he ↦ ?_).symm
      rcases (mem_arrows_pushSimpleCycle _ _ _).mp he with ⟨a, -, rfl⟩
      exact ⟨a.left.2, a.right.2⟩
    have h_ext : ∀ {b₁ b₂ : (TauCeti.Quiver.underlyingGraph V).BlockVertex}
        {w₁ : SimpleCycle b₁.val} {w₂ : SimpleCycle b₂.val}, b₁ = b₂ →
        pushSimpleCycle (· ∈ b₁.val) w₁ = pushSimpleCycle (· ∈ b₂.val) w₂ →
        (⟨b₁, w₁⟩ : Σ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, SimpleCycle b.val) =
          ⟨b₂, w₂⟩ := by
      rintro b₁ b₂ w₁ w₂ rfl hw; exact congrArg (Sigma.mk b₁) (pushSimpleCycle_injective _ hw)
    refine h_ext hb_eq ?_; ext e; rw [mem_arrows_pushSimpleCycle]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩; dsimp only at ha; rw [Finset.mem_preimage] at ha; exact ha
    · have hb := simpleCycleBlock_spec hloop wV he
      exact ⟨⟨⟨e.left, hb.1⟩, ⟨e.right, hb.2⟩, e.hom⟩,
        by dsimp only; rw [Finset.mem_preimage]; exact he, rfl⟩

@[simp, grind =] theorem simpleCycleEquivSigmaBlockCycles_fst (hloop : IsLoopless V)
    (w : SimpleCycle V) :
    (simpleCycleEquivSigmaBlockCycles hloop w).1 = simpleCycleBlock hloop w := by rfl

@[simp, grind =] theorem simpleCycleEquivSigmaBlockCycles_symm_apply (hloop : IsLoopless V)
    (s : Σ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, SimpleCycle b.val) :
    (simpleCycleEquivSigmaBlockCycles hloop).symm s =
      pushSimpleCycle (· ∈ s.1.val) s.2 := by rfl

/-- **Lemma A.2(ii) (Appendix A.2)**: For any quiver `V`, its block-cut incidence graph
$K$ is a connected tree if and only if `V` is weakly connected. -/
theorem blockCutGraph_isTree_iff_isWeaklyConnected :
    (TauCeti.Quiver.underlyingGraph V).blockCutGraph.IsTree ↔ IsWeaklyConnected V := by
  rw [SimpleGraph.blockCutGraph_isTree_iff, isWeaklyConnected_def]

/-- **Lemma A.2(ii) (Appendix A.2)**: The block-cut incidence graph $K$ of a weakly
connected quiver is a connected tree. -/
theorem IsWeaklyConnected.blockCutGraph_isTree (h : IsWeaklyConnected V) :
    (TauCeti.Quiver.underlyingGraph V).blockCutGraph.IsTree :=
  blockCutGraph_isTree_iff_isWeaklyConnected.mpr h

end BiconnectedAndBlocks

/-! ### 3. Strongly Connected Component Condensation Poset (Section 2.2) -/

section CondensationPoset

variable {V : Type u} [Quiver.{v} V]

/-- A nonempty quiver `V` is strongly connected iff `Quiver.StronglyConnectedComponent V` is a
subsingleton (Section 2.2). -/
theorem isStronglyConnected_iff_subsingleton_scc [Nonempty V] :
    IsStronglyConnected V ↔ Subsingleton (Quiver.StronglyConnectedComponent V) := by
  rw [isStronglyConnected_def]
  constructor
  · rintro ⟨-, hpath⟩
    refine ⟨fun C₁ C₂ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Quiver.StronglyConnectedComponent.mk_surjective C₁
    obtain ⟨b, rfl⟩ := Quiver.StronglyConnectedComponent.mk_surjective C₂
    exact le_antisymm
      (Quiver.StronglyConnectedComponent.mk_le_mk.mpr (hpath a b))
      (Quiver.StronglyConnectedComponent.mk_le_mk.mpr (hpath b a))
  · intro hsub
    refine ⟨‹Nonempty V›, fun i j ↦ ?_⟩
    rw [← Quiver.StronglyConnectedComponent.mk_le_mk]
    exact le_of_eq (Subsingleton.elim _ _)

variable (V) in
/-- Directed condensation relation $\Gamma$ on `Quiver.StronglyConnectedComponent V`: there is an
edge from distinct component `C₁` to `C₂` if `V` has an arrow from a vertex in `C₁` to a vertex in
`C₂` (Section 2.2, Figure 2). -/
def CondensationRel (C₁ C₂ : Quiver.StronglyConnectedComponent V) : Prop :=
  C₁ ≠ C₂ ∧ ∃ u v : V, Quiver.StronglyConnectedComponent.mk u = C₁ ∧
    Quiver.StronglyConnectedComponent.mk v = C₂ ∧ Nonempty (u ⟶ v)

/-- Definitional unfolding of `CondensationRel`. -/
theorem condensationRel_def (C₁ C₂ : Quiver.StronglyConnectedComponent V) :
    CondensationRel V C₁ C₂ = (C₁ ≠ C₂ ∧ ∃ u v : V,
      Quiver.StronglyConnectedComponent.mk u = C₁ ∧
      Quiver.StronglyConnectedComponent.mk v = C₂ ∧ Nonempty (u ⟶ v)) := by rfl

/-- Every condensation edge strictly increases in the reachability partial order on strongly
connected components. -/
theorem CondensationRel.lt {C₁ C₂ : Quiver.StronglyConnectedComponent V}
    (h : CondensationRel V C₁ C₂) : C₁ < C₂ := by
  rcases h with ⟨hne, u, v, rfl, rfl, ⟨e⟩⟩
  exact lt_of_le_of_ne (Quiver.StronglyConnectedComponent.mk_le_mk.mpr ⟨e.toPath⟩) hne

/-- Transitive condensation chains strictly increase in the reachability partial order. -/
theorem transGen_condensationRel_lt {C₁ C₂ : Quiver.StronglyConnectedComponent V}
    (h : Relation.TransGen (CondensationRel V) C₁ C₂) : C₁ < C₂ := by
  induction h with
  | single h => exact h.lt
  | tail _ h ih => exact ih.trans h.lt

/-- The condensation graph $\Gamma$ of strongly connected components has no directed cycles
(Section 2.2). -/
theorem not_transGen_condensationRel_self (C : Quiver.StronglyConnectedComponent V) :
    ¬ Relation.TransGen (CondensationRel V) C C :=
  fun h ↦ lt_irrefl C (transGen_condensationRel_lt h)

end CondensationPoset

/-! ### 4. Current Conservation Across Biconnected Components (Appendix A.2) -/

section BlockCurrentConservation

variable {V : Type u} [Quiver.{v} V]

/-- Restriction of an arrow current $\lambda \in \mathbb{R}^{Q_1}$ to a biconnected component
`b : (TauCeti.Quiver.underlyingGraph V).BlockVertex`. -/
@[expose] def restrictCurrent (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (lam : Total V → ℝ) : Total b.val → ℝ :=
  fun a ↦ lam ((subtypeIncl (· ∈ b.val)).mapTotal a)

/-- Definitional unfolding of `restrictCurrent`. -/
theorem restrictCurrent_def (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (lam : Total V → ℝ) :
    restrictCurrent b lam = fun a ↦ lam ((subtypeIncl (· ∈ b.val)).mapTotal a) := rfl

/-- Pointwise evaluation of `restrictCurrent`. -/
@[grind =] theorem restrictCurrent_apply (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (lam : Total V → ℝ) (a : Total b.val) :
    restrictCurrent b lam a = lam ⟨a.left.1, a.right.1, a.hom⟩ := rfl

@[simp] theorem restrictCurrent_zero (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) :
    restrictCurrent b (0 : Total V → ℝ) = 0 := rfl

@[simp] theorem restrictCurrent_add (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (lam₁ lam₂ : Total V → ℝ) :
    restrictCurrent b (lam₁ + lam₂) = restrictCurrent b lam₁ + restrictCurrent b lam₂ := rfl

@[simp] theorem restrictCurrent_sub (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (lam₁ lam₂ : Total V → ℝ) :
    restrictCurrent b (lam₁ - lam₂) = restrictCurrent b lam₁ - restrictCurrent b lam₂ := rfl

@[simp] theorem restrictCurrent_smul (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) (c : ℝ)
    (lam : Total V → ℝ) : restrictCurrent b (c • lam) = c • restrictCurrent b lam := rfl

@[simp] theorem restrictCurrent_const (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (c : ℝ) : restrictCurrent b (fun _ ↦ c) = fun _ ↦ c := rfl

/-- Decomposition of the vertex boundary $\partial_1 \lambda$ across biconnected components
(Appendix A.2). -/
theorem boundaryMap₁_eq_sum_blocks [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hloop : IsLoopless V) (lam : Total V → ℝ) (i : V) :
    let _ : DecidablePred (fun b : (TauCeti.Quiver.underlyingGraph V).BlockVertex ↦ i ∈ b.val) :=
      Classical.decPred _
    boundaryMap₁ V lam i =
      ∑ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
        if hi : i ∈ b.val then boundaryMap₁ b.val (restrictCurrent b lam) ⟨i, hi⟩ else 0 := by
  intro _
  let _ : DecidableEq V := Classical.decEq V
  rw [boundaryMap₁_apply]
  have hsum (f : Total V → ℝ) : (∑ a : Total V, f a) =
      ∑ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
        ∑ a : Total b.val, f ((subtypeIncl (· ∈ b.val)).mapTotal a) := by
    rw [← Equiv.sum_comp (totalEquivSigmaBlockArrows hloop).symm, ← Finset.univ_sigma_univ,
      Finset.sum_sigma]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ rfl
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hi : i ∈ b.val
  · simp only [hi, ↓reduceDIte, boundaryMap₁_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by simp [Subtype.ext_iff]; rfl
  · simp only [hi, ↓reduceDIte]
    have hR0 : (∑ a : Total b.val, if a.right.1 = i then restrictCurrent b lam a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ (hi (h ▸ a.right.2)).elim
    have hL0 : (∑ a : Total b.val, if a.left.1 = i then restrictCurrent b lam a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ (hi (h ▸ a.left.2)).elim
    exact sub_eq_zero.mpr (hR0.trans hL0.symm)

/-- **Lemma A.3 (Appendix A.2)**: On a finite loopless quiver, a current is conserved iff
its restriction to each biconnected component is conserved. -/
theorem isConservedCurrent_iff_forall_block [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hloop : IsLoopless V) {lam : Total V → ℝ} :
    IsConservedCurrent lam ↔
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
        IsConservedCurrent (restrictCurrent b lam) := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ x y : V, DecidableEq (x ⟶ y) := fun x y ↦ Classical.decEq (x ⟶ y)
  constructor
  · intro hcons b
    rw [isConservedCurrent_iff] at hcons ⊢
    ext ⟨i, hi⟩; rw [Pi.zero_apply, boundaryMap₁_apply]
    let G := TauCeti.Quiver.underlyingGraph V
    let Gdel : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ ¬ (u ∈ b.val ∧ v ∈ b.val)
        symm := ⟨fun _ _ ⟨hadj, hnot⟩ ↦ ⟨hadj.symm, fun ⟨hv, hu⟩ ↦ hnot ⟨hu, hv⟩⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩ }
    have hGdel_le : Gdel ≤ G := fun _ _ h ↦ h.1
    let decReach : DecidablePred (fun u : V ↦ Gdel.Reachable i u) := Classical.decPred _
    let S : Finset V := @Finset.filter V (fun u ↦ Gdel.Reachable i u) decReach Finset.univ
    have memS_iff : ∀ u : V, u ∈ S ↔ Gdel.Reachable i u := fun u ↦ by simp [S]
    have hi_inter : ∀ u ∈ b.val, u ∈ S ↔ u = i := by
      intro u hu; rw [memS_iff]
      refine ⟨fun hreach ↦ ?_, fun h ↦ h ▸ .rfl⟩
      by_contra hui; rcases hreach with ⟨p₀⟩
      let p := p₀.bypass
      have hp_path : p.IsPath := p₀.bypass_isPath
      cases hp_eq : p with
      | nil => exact hui rfl
      | @cons _ w _ hadj q =>
        rw [hp_eq, SimpleGraph.Walk.cons_isPath_iff] at hp_path
        obtain ⟨C, hC, hiwC⟩ := hadj.1.exists_isBlock_superset_pair
        have hCb : C ≠ b.val := fun heq ↦ hadj.2 ⟨hi, heq ▸ hiwC (by simp)⟩
        have hi_q := hC.mem_support_of_ne b.2 hCb (hiwC (by simp)) hi (hiwC (by simp)) hu
          (q.mapLe hGdel_le)
        rw [q.support_mapLe_eq_support] at hi_q; exact hp_path.2 hi_q
    have hnonblock_same : ∀ a : Total V, ¬ (a.left ∈ b.val ∧ a.right ∈ b.val) →
        (a.left ∈ S ↔ a.right ∈ S) := by
      intro a hnot
      have hadj_del : Gdel.Adj a.left a.right := ⟨hloop.underlyingGraph_adj_of_total a, hnot⟩
      rw [memS_iff, memS_iff]
      exact ⟨fun hl ↦ hl.trans hadj_del.reachable, fun hr ↦ hr.trans hadj_del.symm.reachable⟩
    have hsum_zero : (∑ x ∈ S, boundaryMap₁ V lam x) = 0 := by rw [hcons]; simp
    rw [sum_boundaryMap₁_subset V lam S] at hsum_zero
    have h_cross : ∀ (P : Total V → Prop) [DecidablePred P] (Pb : Total b.val → Prop)
        [DecidablePred Pb],
        (∀ a : Total b.val, P ((subtypeIncl (· ∈ b.val)).mapTotal a) ↔ Pb a) →
        (∀ b' : G.BlockVertex, b' ≠ b → ∀ a : Total b'.val,
          ¬ P ((subtypeIncl (· ∈ b'.val)).mapTotal a)) →
        (∑ a : Total V, if P a then lam a else 0) =
          ∑ a : Total b.val, if Pb a then restrictCurrent b lam a else 0 := by
      intro P _ Pb _ hPb hPnot
      rw [← Equiv.sum_comp (totalEquivSigmaBlockArrows hloop).symm, ← Finset.univ_sigma_univ,
        Finset.sum_sigma, Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [totalEquivSigmaBlockArrows_symm_apply]
        by_cases hc : Pb a
        · simp only [(hPb a).mpr hc, hc, ↓reduceIte]; rfl
        · simp only [mt (hPb a).mp hc, hc, ↓reduceIte]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp only [totalEquivSigmaBlockArrows_symm_apply, hPnot b' hb' a, ↓reduceIte]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have hnot_mem : ∀ (b' : G.BlockVertex), b' ≠ b → ∀ a : Total b'.val,
        ¬ (((subtypeIncl (· ∈ b'.val)).mapTotal a).left ∈ b.val ∧
          ((subtypeIncl (· ∈ b'.val)).mapTotal a).right ∈ b.val) := fun b' hb' a hmem ↦
      hb' ((eq_arrowBlock_of_mem hloop (a := (subtypeIncl (· ∈ b'.val)).mapTotal a)
        (b := b') a.left.2 a.right.2).trans
        (eq_arrowBlock_of_mem hloop (b := b) hmem.1 hmem.2).symm)
    have h_in := h_cross (fun a ↦ a.left ∉ S ∧ a.right ∈ S) (fun a ↦ a.right = ⟨i, hi⟩)
      (fun a ↦ by
        rw [mapTotal_subtypeIncl, hi_inter a.left.1 a.left.2, hi_inter a.right.1 a.right.2,
          Subtype.ext_iff]
        have hne_lr := hloop.left_ne_right ((subtypeIncl (· ∈ b.val)).mapTotal a)
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hl ↦ hne_lr (hl.trans h.symm), h⟩⟩)
      (fun b' hb' a h ↦ h.1 ((hnonblock_same _ (hnot_mem b' hb' a)).mpr h.2))
    have h_out := h_cross (fun a ↦ a.left ∈ S ∧ a.right ∉ S) (fun a ↦ a.left = ⟨i, hi⟩)
      (fun a ↦ by
        rw [mapTotal_subtypeIncl, hi_inter a.left.1 a.left.2, hi_inter a.right.1 a.right.2,
          Subtype.ext_iff]
        have hne_lr := hloop.left_ne_right ((subtypeIncl (· ∈ b.val)).mapTotal a)
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hr ↦ hne_lr (h.trans hr.symm)⟩⟩)
      (fun b' hb' a h ↦ h.2 ((hnonblock_same _ (hnot_mem b' hb' a)).mp h.1))
    rw [h_in, h_out] at hsum_zero; exact hsum_zero
  · intro hall
    rw [isConservedCurrent_iff]; ext i
    rw [Pi.zero_apply, boundaryMap₁_eq_sum_blocks hloop lam i]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with hi
    · rw [(isConservedCurrent_iff _).mp (hall b), Pi.zero_apply]
    · rfl

/-- On a finite loopless quiver, a current is a strictly positive conserved current iff its
restriction to every biconnected component is a strictly positive conserved current. -/
theorem isPosConservedCurrent_iff_forall_block [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hloop : IsLoopless V) {lam : Total V → ℝ} :
    IsPosConservedCurrent lam ↔
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
        IsPosConservedCurrent (restrictCurrent b lam) := by
  simp only [isPosConservedCurrent_iff]
  rw [forall_and, isConservedCurrent_iff_forall_block hloop]
  refine and_congr_right fun _ ↦ ⟨fun hpos b a ↦ hpos _, fun hpos a ↦ ?_⟩
  let s := totalEquivSigmaBlockArrows hloop a
  rw [← (totalEquivSigmaBlockArrows hloop).symm_apply_apply a,
    totalEquivSigmaBlockArrows_symm_apply]
  exact hpos s.1 s.2

end BlockCurrentConservation

/-! ### 5. Strong Connectivity and Simple-Cycle Equivalences (Appendix A.2, Appendix A.4) -/

section StrongConnectivityAndCycleEquiv

variable {V : Type u} [Quiver.{v} V]

/-- On any strongly connected quiver, every bundled arrow belongs to a simple oriented cycle. -/
theorem IsStronglyConnected.exists_simpleCycle_mem (hsc : IsStronglyConnected V)
    (a : Total V) : ∃ w : SimpleCycle V, a ∈ w.arrows := by
  rcases a with ⟨u, v, e⟩
  obtain ⟨p₀⟩ := (isStronglyConnected_def V ▸ hsc).2 v u
  obtain ⟨q, hq_nodup, -, -⟩ := exists_nodup_path_subset p₀
  let c : Path u u := e.toPath.comp q
  have hc : c.IsCycle := by
    refine ⟨by simp [c], ?_⟩
    have hdrop : c.vertices.dropLast = u :: q.vertices.dropLast := by
      simp only [c, Path.vertices_comp, Path.vertices_toPath]
      rw [List.dropLast_append_of_ne_nil q.vertices_ne_nil]; simp
    rw [hdrop, List.nodup_cons]
    rw [← q.dropLast_append_end_eq, List.nodup_append] at hq_nodup
    exact ⟨fun hu ↦ hq_nodup.2.2 u hu u (List.mem_singleton_self u) rfl, hq_nodup.1⟩
  exact ⟨SimpleCycle.ofPath c hc, by simp [c]⟩

/-- Every finite strongly connected quiver admits a strictly positive conserved current. -/
theorem IsStronglyConnected.exists_isPosConservedCurrent [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (hsc : IsStronglyConnected V) :
    ∃ lam : Total V → ℝ, IsPosConservedCurrent lam := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : ∀ x y : V, DecidableEq (x ⟶ y) := fun x y ↦ Classical.decEq (x ⟶ y)
  refine ⟨boundaryMap₂ V (fun _ ↦ 1), ?_⟩
  rw [isPosConservedCurrent_iff, isConservedCurrent_iff]
  refine ⟨boundaryMap₁_boundaryMap₂ V (fun _ ↦ 1), fun a ↦ ?_⟩
  rw [boundaryMap₂_apply]
  obtain ⟨w₀, hw₀⟩ := hsc.exists_simpleCycle_mem a
  exact Finset.sum_pos' (fun w _ ↦ by split_ifs <;> simp)
    ⟨w₀, Finset.mem_univ w₀, by simp [hw₀]⟩

/-- For a finite weakly connected quiver, strong connectivity is equivalent to the existence of a
strictly positive conserved current (Lemma A.1). -/
theorem isStronglyConnected_iff_exists_isPosConservedCurrent [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (hconn : IsWeaklyConnected V) :
    IsStronglyConnected V ↔ ∃ lam : Total V → ℝ, IsPosConservedCurrent lam :=
  ⟨fun hsc ↦ hsc.exists_isPosConservedCurrent,
    fun ⟨_, hlam⟩ ↦ isStronglyConnected_of_isPosConservedCurrent hconn hlam⟩

/-- Every biconnected component of a strongly connected quiver is strongly connected. -/
theorem IsStronglyConnected.block (hsc : IsStronglyConnected V)
    (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) :
    IsStronglyConnected b.val := by
  rw [isStronglyConnected_def] at hsc ⊢
  refine ⟨b.2.nonempty.to_subtype, fun x y ↦ ?_⟩
  obtain ⟨p₀⟩ := hsc.2 x.1 y.1
  obtain ⟨q, hq_nodup, -, -⟩ := exists_nodup_path_subset p₀
  obtain ⟨wq, hwq⟩ := walk_of_nodup_path q hq_nodup
  have hwq_path : wq.IsPath := SimpleGraph.Walk.IsPath.mk' (hwq ▸ hq_nodup)
  have hconn_union :
      ((TauCeti.Quiver.underlyingGraph V).induce (b.val ∪ {z | z ∈ wq.support})).Connected :=
    SimpleGraph.induce_union_connected b.2.connected.preconnected
      wq.connected_induce_support.preconnected ⟨x.1, x.2, wq.start_mem_support⟩
  have hcut_union := hwq_path.not_isCutVertex_induce_union_support
    b.2.connected b.2.not_isCutVertex x.2 y.2
  have hb_eq := b.2.eq_of_subset hconn_union hcut_union Set.subset_union_left
  exact ⟨liftPathToSet q fun z hz ↦ hb_eq ▸ Or.inr (hwq ▸ hz)⟩

/-- **Lemma A.4(i) (Appendix A.2)**: A weakly connected quiver is strongly connected
if and only if all of its biconnected components are strongly connected. -/
theorem isStronglyConnected_iff_forall_block (hconn : IsWeaklyConnected V) :
    IsStronglyConnected V ↔
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, IsStronglyConnected b.val := by
  refine ⟨fun hsc b ↦ hsc.block b, fun hall ↦ ?_⟩
  rw [isWeaklyConnected_def] at hconn
  rw [isStronglyConnected_def]
  refine ⟨hconn.nonempty, fun i j ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected i j
  induction w with
  | nil => exact ⟨Path.nil⟩
  | @cons x y z hadj _ ih =>
    obtain ⟨p₂⟩ := ih
    obtain ⟨B, hB, hxyB⟩ := hadj.exists_isBlock_superset_pair
    let b : (TauCeti.Quiver.underlyingGraph V).BlockVertex := ⟨B, hB⟩
    obtain ⟨p_xy⟩ := ((isStronglyConnected_def b.val).mp (hall b)).2
      ⟨x, hxyB (by simp)⟩ ⟨y, hxyB (by simp)⟩
    exact ⟨((subtypeIncl (· ∈ b.val)).mapPath p_xy).comp p₂⟩

variable (V) in
/-- Subtype of bundled arrows of `V` incident (with source or target) to a given vertex `i : V`. -/
abbrev IncidentArrow (i : V) : Type (max u v) :=
  {a : Total V // a.left = i ∨ a.right = i}

variable (V) in
/-- Elementary simple-cycle relation at vertex `i` between an outgoing arrow `a` and an incoming
arrow `b` belonging to a common simple oriented cycle $w \in Q_2$ (Appendix A.4). -/
def IncidentCycleStep (i : V) (a b : IncidentArrow V i) : Prop :=
  a.1.left = i ∧ b.1.right = i ∧ ∃ w : SimpleCycle V, a.1 ∈ w.arrows ∧ b.1 ∈ w.arrows

/-- Definitional unfolding of `IncidentCycleStep`. -/
theorem incidentCycleStep_def (i : V) (a b : IncidentArrow V i) :
    IncidentCycleStep V i a b =
      (a.1.left = i ∧ b.1.right = i ∧ ∃ w : SimpleCycle V, a.1 ∈ w.arrows ∧ b.1 ∈ w.arrows) := by
  rfl

/-- On a loopless quiver, `IncidentCycleStep V i a b` holds iff `a` has source `i`, `b` has target
`i`, and there is a vertex-simple path avoiding `i` from `a.1.right` to `b.1.left`. -/
theorem incidentCycleStep_iff_exists_path_avoiding (hloop : IsLoopless V) {i : V}
    {a b : IncidentArrow V i} :
    IncidentCycleStep V i a b ↔
      a.1.left = i ∧ b.1.right = i ∧
        ∃ p : Path a.1.right b.1.left, p.vertices.Nodup ∧ i ∉ p.vertices := by
  rcases a with ⟨⟨al, ar, ahom⟩, _⟩
  rcases b with ⟨⟨bl, br, bhom⟩, _⟩
  rw [incidentCycleStep_def]; dsimp only
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ?_
  subst al; subst br
  constructor
  · rintro ⟨w, ha_w, hb_w⟩
    obtain ⟨q, ⟨hqc, hqmem⟩, -⟩ := w.existsUnique_complPath ha_w
    have hab_ne : (⟨bl, i, bhom⟩ : Total V) ≠ ⟨i, ar, ahom⟩ := fun heq ↦
      hloop.ne_of_hom ahom (congrArg Total.right heq)
    have hb_q : (⟨bl, i, bhom⟩ : Total V) ∈ q.toTotalList := by
      have hb_comp := (hqmem ⟨bl, i, bhom⟩).mp hb_w
      rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append,
        List.mem_cons] at hb_comp
      exact hb_comp.resolve_left hab_ne
    obtain ⟨p₁, p₂, hq_eq⟩ := exists_path_split_of_mem_toTotalList hb_q
    dsimp only at p₁ p₂ hq_eq
    have hdrop_c : (ahom.toPath.comp q).vertices.dropLast = i :: q.vertices.dropLast := by
      rw [Path.vertices_comp, Path.vertices_toPath, List.dropLast_append_of_ne_nil
        q.vertices_ne_nil]; rfl
    have hnd_c : (i :: q.vertices.dropLast).Nodup := hdrop_c ▸ hqc.2
    rw [List.nodup_cons] at hnd_c
    have hp₂0 : p₂ = Path.nil := by
      by_contra hp₂_ne
      have hi_p₂ : i ∈ p₂.vertices.dropLast := by
        cases p₂ with
        | nil => exact (hp₂_ne rfl).elim
        | cons r _ =>
          rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
          exact r.start_mem_vertices
      have hi_q : i ∈ q.vertices.dropLast := by
        rw [hq_eq, Path.vertices_comp, Path.vertices_comp, Path.vertices_toPath,
          List.dropLast_append_of_ne_nil (by simp), List.mem_append]
        right
        change i ∈ (bl :: p₂.vertices).dropLast
        rw [List.dropLast_cons_of_ne_nil p₂.vertices_ne_nil, List.mem_cons]
        exact Or.inr hi_p₂
      exact hnd_c.1 hi_q
    subst hp₂0
    rw [Path.comp_nil] at hq_eq
    have hq_cons : q = p₁.cons bhom := by simpa using hq_eq
    have hdl : q.vertices.dropLast = p₁.vertices := by
      rw [hq_cons, Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    rw [hdl] at hnd_c
    exact ⟨p₁, hnd_c.2, hnd_c.1⟩
  · rintro ⟨p, hp_nodup, hi_not⟩
    let c : Path i i := ahom.toPath.comp (p.cons bhom)
    have hc : c.IsCycle := by
      refine ⟨by simp [c], ?_⟩
      have hdrop : c.vertices.dropLast = i :: p.vertices := by
        simp only [c, Path.vertices_comp, Path.vertices_toPath, Path.vertices_cons]
        change (i :: p.vertices.concat i).dropLast = i :: p.vertices
        rw [List.dropLast_cons_of_ne_nil (by simp), List.concat_eq_append, List.dropLast_concat]
      rw [hdrop, List.nodup_cons]
      exact ⟨hi_not, hp_nodup⟩
    exact ⟨SimpleCycle.ofPath c hc, by simp [c], by simp [c]⟩

variable (V) in
/-- Equivalence relation $\sim$ on `IncidentArrow V i` generated by `IncidentCycleStep V i`
(Appendix A.4). -/
def IncidentCycleEquiv (i : V) : IncidentArrow V i → IncidentArrow V i → Prop :=
  Relation.EqvGen (IncidentCycleStep V i)

/-- Definitional unfolding of `IncidentCycleEquiv`. -/
theorem incidentCycleEquiv_def (i : V) :
    IncidentCycleEquiv V i = Relation.EqvGen (IncidentCycleStep V i) := by rfl

/-- `IncidentCycleEquiv V i` is an equivalence relation on `IncidentArrow V i`. -/
theorem IncidentCycleEquiv.equivalence (i : V) : Equivalence (IncidentCycleEquiv V i) :=
  Relation.EqvGen.is_equivalence _

/-- **Appendix A.4 Incident-Arrow Equivalence**: On a loopless biconnected strongly connected
quiver `V`, at every vertex `i : V`, all arrows incident to `i` lie in a single equivalence class
under `IncidentCycleEquiv V i`. -/
theorem incidentCycleEquiv_of_isBiconnected_of_isStronglyConnected
    (hloop : IsLoopless V) (hbi : IsBiconnectedQuiver V) (hsc : IsStronglyConnected V)
    (i : V) (a b : IncidentArrow V i) :
    IncidentCycleEquiv V i a b := by
  let ReachesIn (j : {z : V // z ≠ i}) (x : IncidentArrow V i) : Prop :=
    x.1.right = i ∧ ∃ p : Path j.1 x.1.left, i ∉ p.vertices
  have h_exists_reaches : ∀ j : {z : V // z ≠ i}, ∃ x : IncidentArrow V i, ReachesIn j x := by
    intro j
    obtain ⟨q₀⟩ := (isStronglyConnected_def V ▸ hsc).2 j.1 i
    obtain ⟨q, hq_nodup, -, -⟩ := exists_nodup_path_subset q₀
    have hq_ne : q.length ≠ 0 := fun h0 ↦ j.2 (q.eq_of_length_zero h0)
    obtain ⟨y, p, e, rfl⟩ := (Path.length_ne_zero_iff_eq_cons q).mp hq_ne
    rw [Path.vertices_cons, List.nodup_concat] at hq_nodup
    exact ⟨⟨⟨y, i, e⟩, Or.inr rfl⟩, rfl, p, hq_nodup.1⟩
  have h_same_j : ∀ (j : {z : V // z ≠ i}) {x₁ x₂ : IncidentArrow V i},
      ReachesIn j x₁ → ReachesIn j x₂ → IncidentCycleEquiv V i x₁ x₂ := by
    intro j x₁ x₂ ⟨hx₁r, p₁, hp₁⟩ ⟨hx₂r, p₂, hp₂⟩
    obtain ⟨q₀⟩ := (isStronglyConnected_def V ▸ hsc).2 i j.1
    obtain ⟨q, hq_nodup, -, -⟩ := exists_nodup_path_subset q₀
    rcases eq_nil_or_toPath_comp q with ⟨hij, -⟩ | ⟨u, e_out, r, rfl⟩
    · exact (j.2 hij.symm).elim
    · have hr_not : i ∉ r.vertices := by
        have hverts : (e_out.toPath.comp r).vertices = i :: r.vertices := by
          rw [Path.vertices_comp, Path.vertices_toPath]; rfl
        exact (List.nodup_cons.mp (hverts ▸ hq_nodup)).1
      let a_out : IncidentArrow V i := ⟨⟨i, u, e_out⟩, Or.inl rfl⟩
      have mkStep : ∀ {x : IncidentArrow V i}, x.1.right = i →
          (∃ p : Path j.1 x.1.left, i ∉ p.vertices) → IncidentCycleStep V i a_out x := by
        intro x hxr ⟨p, hp⟩
        obtain ⟨v, hv_nodup, hv_sub, -⟩ := exists_nodup_path_subset (r.comp p)
        have hi_not_v : i ∉ v.vertices := fun hi_v ↦ by
          have hi_rp := hv_sub i hi_v
          rw [Path.vertices_comp, List.mem_append] at hi_rp
          exact hi_rp.elim (fun hi_r ↦ hr_not (List.dropLast_subset _ hi_r)) hp
        exact (incidentCycleStep_iff_exists_path_avoiding hloop).mpr ⟨rfl, hxr, v, hv_nodup,
          hi_not_v⟩
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (mkStep hx₁r ⟨p₁, hp₁⟩)))
        (Relation.EqvGen.rel _ _ (mkStep hx₂r ⟨p₂, hp₂⟩))
  have h_adj_j : ∀ {j₁ j₂ : {z : V // z ≠ i}},
      (TauCeti.Quiver.underlyingGraph {z : V // z ≠ i}).Adj j₁ j₂ →
      ∀ {x₁ x₂ : IncidentArrow V i}, ReachesIn j₁ x₁ → ReachesIn j₂ x₂ →
      IncidentCycleEquiv V i x₁ x₂ := by
    intro j₁ j₂ hadj x₁ x₂ hx₁ hx₂
    rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
    rcases hadj.2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · rcases hx₂ with ⟨hx₂r, p₂, hp₂⟩
      let e' : j₁.1 ⟶ j₂.1 := e
      have hx₂_j₁ : ReachesIn j₁ x₂ := ⟨hx₂r, e'.toPath.comp p₂, fun hi_mem ↦ by
        rw [Path.vertices_comp, Path.vertices_toPath] at hi_mem
        exact (List.mem_cons.mp hi_mem).elim (fun h ↦ j₁.2 h.symm) hp₂⟩
      exact h_same_j j₁ hx₁ hx₂_j₁
    · rcases hx₁ with ⟨hx₁r, p₁, hp₁⟩
      let e' : j₂.1 ⟶ j₁.1 := e
      have hx₁_j₂ : ReachesIn j₂ x₁ := ⟨hx₁r, e'.toPath.comp p₁, fun hi_mem ↦ by
        rw [Path.vertices_comp, Path.vertices_toPath] at hi_mem
        exact (List.mem_cons.mp hi_mem).elim (fun h ↦ j₂.2 h.symm) hp₁⟩
      exact h_same_j j₂ hx₁_j₂ hx₂
  have h_walk : ∀ {u₁ u₂ : {z : V // z ≠ i}}
      (w : (TauCeti.Quiver.underlyingGraph {z : V // z ≠ i}).Walk u₁ u₂)
      {x₁ x₂ : IncidentArrow V i},
      ReachesIn u₁ x₁ → ReachesIn u₂ x₂ → IncidentCycleEquiv V i x₁ x₂ := by
    intro u₁ u₂ w
    induction w with
    | nil => exact fun hr₁ hr₂ ↦ h_same_j _ hr₁ hr₂
    | @cons v₁ v₂ _ hadj _ ih =>
      intro x₁ x₂ hr₁ hr₂
      obtain ⟨xm, hxm⟩ := h_exists_reaches v₂
      exact Relation.EqvGen.trans _ _ _ (h_adj_j hadj hr₁ hxm) (ih hxm hr₂)
  have h_in_in : ∀ {x₁ x₂ : IncidentArrow V i}, x₁.1.right = i → x₂.1.right = i →
      IncidentCycleEquiv V i x₁ x₂ := by
    intro x₁ x₂ hx₁r hx₂r
    let j₁ : {z : V // z ≠ i} := ⟨x₁.1.left, fun h ↦ hloop.left_ne_right x₁.1 (h.trans hx₁r.symm)⟩
    let j₂ : {z : V // z ≠ i} := ⟨x₂.1.left, fun h ↦ hloop.left_ne_right x₂.1 (h.trans hx₂r.symm)⟩
    obtain ⟨w⟩ := (isBiconnectedQuiver_iff_preconnected_compl.mp hbi).2 i j₁ j₂
    exact h_walk w ⟨hx₁r, Path.nil, by simp [j₁.2.symm]⟩ ⟨hx₂r, Path.nil, by simp [j₂.2.symm]⟩
  have to_in : ∀ x : IncidentArrow V i, ∃ xin : IncidentArrow V i,
      xin.1.right = i ∧ IncidentCycleEquiv V i x xin := by
    intro x
    rcases x.2 with hxl | hxr
    · obtain ⟨w, hw⟩ := hsc.exists_simpleCycle_mem x.1
      rcases w.isSimpleCycle with ⟨_, c, _, hmem⟩
      have hi_right : i ∈ c.toTotalList.map Total.right := by
        refine (perm_map_right_dropLast c).symm.subset ?_
        rw [← map_left_toTotalList]
        exact hxl ▸ List.mem_map_of_mem ((hmem x.1).mp hw)
      obtain ⟨bin, hbin_c, hbin_r⟩ := List.mem_map.mp hi_right
      exact ⟨⟨bin, Or.inr hbin_r⟩, hbin_r,
        Relation.EqvGen.rel _ _ ⟨hxl, hbin_r, w, hw, (hmem bin).mpr hbin_c⟩⟩
    · exact ⟨x, hxr, Relation.EqvGen.refl x⟩
  obtain ⟨a_in, ha_in, ha_eq⟩ := to_in a
  obtain ⟨b_in, hb_in, hb_eq⟩ := to_in b
  exact Relation.EqvGen.trans _ _ _ ha_eq
    (Relation.EqvGen.trans _ _ _ (h_in_in ha_in hb_in) (Relation.EqvGen.symm _ _ hb_eq))

variable (V) in
/-- Elementary cycle-sharing relation on bundled arrows `Total V`. -/
@[expose] def SharesSimpleCycle (a b : Total V) : Prop :=
  ∃ w : SimpleCycle V, a ∈ w.arrows ∧ b ∈ w.arrows

/-- Definitional unfolding of `SharesSimpleCycle`. -/
theorem sharesSimpleCycle_def (a b : Total V) :
    SharesSimpleCycle V a b = (∃ w : SimpleCycle V, a ∈ w.arrows ∧ b ∈ w.arrows) := rfl

variable (V) in
/-- Equivalence relation $\sim$ on bundled arrows `Total V` generated by sharing a simple oriented
cycle $w \in Q_2$ (Lemma A.4(ii)). -/
@[expose] def CycleShareEquiv : Total V → Total V → Prop :=
  Relation.EqvGen (SharesSimpleCycle V)

/-- Definitional unfolding of `CycleShareEquiv`. -/
theorem cycleShareEquiv_def : CycleShareEquiv V = Relation.EqvGen (SharesSimpleCycle V) := rfl

/-- `CycleShareEquiv V` is an equivalence relation on `Total V`. -/
theorem CycleShareEquiv.equivalence : Equivalence (CycleShareEquiv V) :=
  Relation.EqvGen.is_equivalence _

variable (V) in
/-- Setoid of bundled arrows `Total V` under `CycleShareEquiv V`. -/
def cycleShareEquivSetoid : Setoid (Total V) where
  r := CycleShareEquiv V
  iseqv := CycleShareEquiv.equivalence

/-- Every `IncidentCycleEquiv V i` equivalence implies `CycleShareEquiv V` on underlying arrows. -/
theorem IncidentCycleEquiv.cycleShareEquiv {i : V} {a b : IncidentArrow V i}
    (h : IncidentCycleEquiv V i a b) : CycleShareEquiv V a.1 b.1 := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy.2.2
  | refl x => exact Relation.EqvGen.refl x.1
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- On a loopless biconnected strongly connected quiver, any two bundled arrows are connected by a
chain of simple oriented cycles (Lemma A.4(ii), Appendix A.2). -/
theorem cycleShareEquiv_of_isBiconnected_of_isStronglyConnected
    (hloop : IsLoopless V) (hbi : IsBiconnectedQuiver V) (hsc : IsStronglyConnected V)
    (a b : Total V) : CycleShareEquiv V a b := by
  have hinc : ∀ (u : V) {x y : Total V}, (x.left = u ∨ x.right = u) →
      (y.left = u ∨ y.right = u) → CycleShareEquiv V x y := fun u x y hx hy ↦
    (incidentCycleEquiv_of_isBiconnected_of_isStronglyConnected hloop hbi hsc u
      ⟨x, hx⟩ ⟨y, hy⟩).cycleShareEquiv
  have hconn := hbi.isWeaklyConnected
  rw [isWeaklyConnected_def] at hconn
  obtain ⟨w⟩ := hconn.preconnected a.right b.left
  have hwalk : ∀ {u v₀ : V} (w : (TauCeti.Quiver.underlyingGraph V).Walk u v₀) (x y : Total V),
      (x.left = u ∨ x.right = u) → (y.left = v₀ ∨ y.right = v₀) → CycleShareEquiv V x y := by
    intro u v₀ w
    induction w with
    | nil => exact fun x y hx hy ↦ hinc _ hx hy
    | @cons u₁ u₂ _ hadj _ ih =>
      intro x y hx hy
      rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
      rcases hadj.2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact Relation.EqvGen.trans _ _ _
          (hinc u₁ hx (Or.inl rfl)) (ih ⟨u₁, u₂, e⟩ y (Or.inr rfl) hy)
      · exact Relation.EqvGen.trans _ _ _
          (hinc u₁ hx (Or.inr rfl)) (ih ⟨u₂, u₁, e⟩ y (Or.inl rfl) hy)
  exact hwalk w a b (Or.inr rfl) (Or.inl rfl)

private theorem cycleShareEquiv_mapTotal_subtypeIncl (P : V → Prop)
    {a b : Total {z : V // P z}} (h : CycleShareEquiv {z : V // P z} a b) :
    CycleShareEquiv V ((subtypeIncl P).mapTotal a) ((subtypeIncl P).mapTotal b) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨w, hx, hy⟩
    refine Relation.EqvGen.rel _ _ ⟨pushSimpleCycle P w, ?_, ?_⟩ <;>
      rw [mem_arrows_pushSimpleCycle]
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, rfl⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Lemma A.4(ii) (Appendix A.2)**: On a loopless strongly connected quiver, two
bundled arrows lie in the same biconnected component iff they are equivalent under
`CycleShareEquiv V`. -/
theorem arrowBlock_eq_iff_cycleShareEquiv (hloop : IsLoopless V)
    (hsc : IsStronglyConnected V) {a b : Total V} :
    arrowBlock hloop a = arrowBlock hloop b ↔ CycleShareEquiv V a b := by
  constructor
  · intro heq
    let b₀ := arrowBlock hloop a
    have ha_b₀ : a.left ∈ b₀.val ∧ a.right ∈ b₀.val := arrowBlock_spec hloop a
    have hb_b₀ : b.left ∈ b₀.val ∧ b.right ∈ b₀.val := by
      dsimp only [b₀]; rw [heq]; exact arrowBlock_spec hloop b
    exact cycleShareEquiv_mapTotal_subtypeIncl (· ∈ b₀.val)
      (cycleShareEquiv_of_isBiconnected_of_isStronglyConnected
        (hloop.subtype _) (isBiconnectedQuiver_block b₀) (hsc.block b₀)
        ⟨⟨a.left, ha_b₀.1⟩, ⟨a.right, ha_b₀.2⟩, a.hom⟩
        ⟨⟨b.left, hb_b₀.1⟩, ⟨b.right, hb_b₀.2⟩, b.hom⟩)
  · intro heqv; induction heqv with
    | rel x y hxy =>
      rcases hxy with ⟨w, hx, hy⟩
      exact (arrowBlock_eq_simpleCycleBlock hloop hx).trans
        (arrowBlock_eq_simpleCycleBlock hloop hy).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Section 2.2 Characterization (Lemma A.4(ii))**: A loopless strongly connected quiver is
biconnected iff all of its arrows lie in a single `CycleShareEquiv V` class. -/
theorem isBiconnectedQuiver_iff_forall_cycleShareEquiv (hloop : IsLoopless V)
    (hsc : IsStronglyConnected V) :
    IsBiconnectedQuiver V ↔ ∀ a b : Total V, CycleShareEquiv V a b := by
  refine ⟨(cycleShareEquiv_of_isBiconnected_of_isStronglyConnected hloop · hsc), fun hall ↦ ?_⟩
  rw [isBiconnectedQuiver_iff]; refine ⟨hsc.isWeaklyConnected, fun v hv ↦ ?_⟩
  obtain ⟨B, C, hB, hC, hBC, hvB, hvC⟩ := hv.exists_isBlock_ne
  obtain ⟨u₁, hu₁B, hadj₁⟩ := hB.exists_adj_of_ne hC hBC hvB hvC
  obtain ⟨u₂, hu₂C, hadj₂⟩ := hC.exists_adj_of_ne hB hBC.symm hvC hvB
  have hex_arrow : ∀ {x y : V} {D : Set V}, (TauCeti.Quiver.underlyingGraph V).Adj x y →
      (hD : (TauCeti.Quiver.underlyingGraph V).IsBlock D) → x ∈ D → y ∈ D →
      ∃ a : Total V, arrowBlock hloop a = ⟨D, hD⟩ := fun {x y D} hadj hD hxD hyD ↦
    (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2.elim
      (fun ⟨e⟩ ↦ ⟨⟨_, _, e⟩, (eq_arrowBlock_of_mem hloop (b := ⟨D, hD⟩) hxD hyD).symm⟩)
      (fun ⟨e⟩ ↦ ⟨⟨_, _, e⟩, (eq_arrowBlock_of_mem hloop (b := ⟨D, hD⟩) hyD hxD).symm⟩)
  obtain ⟨a₁, ha₁⟩ := hex_arrow hadj₁ hB hvB hu₁B
  obtain ⟨a₂, ha₂⟩ := hex_arrow hadj₂ hC hvC hu₂C
  exact hBC (congrArg Subtype.val
    (ha₁.symm.trans (((arrowBlock_eq_iff_cycleShareEquiv hloop hsc).mpr (hall a₁ a₂)).trans ha₂)))

end StrongConnectivityAndCycleEquiv
end Papers.arxiv_2110_06652
