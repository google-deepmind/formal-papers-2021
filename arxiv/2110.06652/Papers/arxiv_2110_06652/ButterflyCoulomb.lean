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

public import Papers.arxiv_2110_06652.LiftedCycleDecomposition
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Butterfly Quiver and Non-Abelian Coulomb Branch Counterexamples

This module formalizes the 5-node butterfly quiver (Section 2.5) with dimension vector
$d = (2, 1, 1, 1, 1)$, its non-biconnectedness vs. biconnectedness of its Abelianization $Q^d$,
the figure-eight non-lifted simple cycle obstructing lifted-cycle current decomposition, and the
rectangular non-Abelian scaling and attractor solutions (Eq. 2.17) violating the
dimension-weighted weak-cut inequality Eq. (2.20) from Section 2.5 of Pierre Descombes
and Boris Pioline, *On the existence of scaling multi-centered black holes* (`arXiv:2110.06652v3`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06652.ButterflyNode`, `Papers.arxiv_2110_06652.butterflyDim`,
  `Papers.arxiv_2110_06652.butterflyCut`: the butterfly quiver (Section 2.5), dimension
  vector $d = (2, 1, 1, 1, 1)$, and cut $I = \{2 \to 3, 4 \to 5\}$ of weighted size $2p$.
* `Papers.arxiv_2110_06652.not_isBiconnectedQuiver_butterflyNode`,
  `Papers.arxiv_2110_06652.isBiconnectedQuiver_abelianized_butterfly`: `ButterflyNode p` is not
  biconnected, whereas `AbelianizedNode (ButterflyNode p) (butterflyDim p)` is biconnected for
  $p \ge 1$ (Section 2.5, line 1163).
* `Papers.arxiv_2110_06652.butterflyFigureEightCycle`,
  `Papers.arxiv_2110_06652.not_isLiftedSimpleCycle_butterflyFigureEight`,
  `Papers.arxiv_2110_06652.butterflyFigureEight_not_mem_liftedCycleSpan`: explicit figure-eight
  simple cycle in $Q^d$ whose projection visits the central node twice and whose current lies
  outside $\partial_2(\mathbb{R}^{p^{-1}(Q_2)})$ (Section 2.5, line 1311).
* `Papers.arxiv_2110_06652.butterflyRectPos`,
  `Papers.arxiv_2110_06652.isScalingSolution_butterflyRectPos_iff`,
  `Papers.arxiv_2110_06652.isAttractorSolution_butterflyRectPos_iff`,
  `Papers.arxiv_2110_06652.exists_butterfly_isScalingSolution`,
  `Papers.arxiv_2110_06652.exists_butterfly_isAttractorSolution`,
  `Papers.arxiv_2110_06652.exists_butterfly_scaling_violating_weighted_cut`,
  `Papers.arxiv_2110_06652.exists_butterfly_attractor_violating_weighted_cut`: rectangular
  Coulomb scaling and attractor solutions (Section 2.5, lines 1311–1321) for all $p \ge 1$,
  refuting Eq. (2.20) for $p \ge 5$.

## Source correspondence

* Section 2.5 (Figure 7, Figure 8, Eq. (2.20), lines 1163,
  1191–1323).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver
open scoped BigOperators

/-! ### 1. The Butterfly Quiver, Simple Cycles, and Cut Sums (Section 2.5) -/

/-- Vertices of the 5-node butterfly quiver (Figure 7) with multiplicity parameter
`p : ℕ`, indexed by `Fin 5` corresponding to paper nodes `1, 2, 3, 4, 5` (`⟨0⟩` is the central
node `1`, `⟨0⟩ → ⟨1⟩ → ⟨2⟩ → ⟨0⟩` is the right wing with `p` arrows `⟨1⟩ → ⟨2⟩`, and
`⟨0⟩ → ⟨3⟩ → ⟨4⟩ → ⟨0⟩` is the left wing with `p` arrows `⟨3⟩ → ⟨4⟩`). -/
@[ext]
structure ButterflyNode (p : ℕ) : Type where
  /-- Underlying vertex index in `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

namespace ButterflyNode

/-- Equivalence between `ButterflyNode p` and `Fin 5`. -/
@[expose] def equiv (p : ℕ) : ButterflyNode p ≃ Fin 5 :=
  ⟨ButterflyNode.val, ButterflyNode.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Central vertex `1` (`⟨0⟩`) of `ButterflyNode p`. -/
abbrev v1 (p : ℕ) : ButterflyNode p := ⟨0⟩
/-- Top-right vertex `2` (`⟨1⟩`) of `ButterflyNode p`. -/
abbrev v2 (p : ℕ) : ButterflyNode p := ⟨1⟩
/-- Bottom-right vertex `3` (`⟨2⟩`) of `ButterflyNode p`. -/
abbrev v3 (p : ℕ) : ButterflyNode p := ⟨2⟩
/-- Bottom-left vertex `4` (`⟨3⟩`) of `ButterflyNode p`. -/
abbrev v4 (p : ℕ) : ButterflyNode p := ⟨3⟩
/-- Top-left vertex `5` (`⟨4⟩`) of `ButterflyNode p`. -/
abbrev v5 (p : ℕ) : ButterflyNode p := ⟨4⟩

/-- Arrow multiplicity between vertices of `ButterflyNode p`. -/
@[expose] def arrowCount (p : ℕ) (i j : ButterflyNode p) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 1 | 1, 2 => p | 2, 0 => 1
  | 0, 3 => 1 | 3, 4 => p | 4, 0 => 1
  | _, _ => 0

end ButterflyNode

/-- Finiteness of `ButterflyNode p`. -/
@[expose, instance_reducible]
def ButterflyNode.instFintype (p : ℕ) : Fintype (ButterflyNode p) :=
  Fintype.ofEquiv (Fin 5) (ButterflyNode.equiv p).symm

/-- Nonemptiness of `ButterflyNode p`. -/
theorem ButterflyNode.instNonempty (p : ℕ) : Nonempty (ButterflyNode p) := ⟨⟨0⟩⟩

/-- Quiver structure on `ButterflyNode p`. -/
@[expose, instance_reducible]
def ButterflyNode.instQuiver (p : ℕ) : Quiver.{0} (ButterflyNode p) where
  Hom i j := Fin (ButterflyNode.arrowCount p i j)

scoped[Papers.arxiv_2110_06652] attribute [instance]
  ButterflyNode.instFintype ButterflyNode.instNonempty ButterflyNode.instQuiver

/-- Finiteness of hom-types on `ButterflyNode p`. -/
@[expose, instance_reducible]
def ButterflyNode.instFintypeHom (p : ℕ) (i j : ButterflyNode p) : Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype (Fin (ButterflyNode.arrowCount p i j)))

/-- Decidable equality on hom-types of `ButterflyNode p`. -/
@[expose, instance_reducible]
def ButterflyNode.instDecidableEqHom (p : ℕ) (i j : ButterflyNode p) : DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq (Fin (ButterflyNode.arrowCount p i j)))

scoped[Papers.arxiv_2110_06652] attribute [instance]
  ButterflyNode.instFintypeHom ButterflyNode.instDecidableEqHom

namespace ButterflyNode

/-- Number of arrows from `i` to `j` in `ButterflyNode p` equals `arrowCount p i j`. -/
@[simp] theorem card_hom (p : ℕ) (i j : ButterflyNode p) :
    Fintype.card (i ⟶ j) = arrowCount p i j :=
  Fintype.card_fin _

/-- Constructor injectivity for `ButterflyNode p`. -/
theorem mk_eq_mk {p : ℕ} {a b : Fin 5} :
    (⟨a⟩ : ButterflyNode p) = ⟨b⟩ ↔ a = b :=
  ButterflyNode.ext_iff

/-- Unique arrow `1 → 2` in `ButterflyNode p`. -/
abbrev hom12 (p : ℕ) : v1 p ⟶ v2 p := ⟨0, Nat.one_pos⟩
/-- `k`-th arrow `2 → 3` in `ButterflyNode p`. -/
abbrev hom23 {p : ℕ} (k : Fin p) : v2 p ⟶ v3 p := k
/-- Unique arrow `3 → 1` in `ButterflyNode p`. -/
abbrev hom31 (p : ℕ) : v3 p ⟶ v1 p := ⟨0, Nat.one_pos⟩
/-- Unique arrow `1 → 4` in `ButterflyNode p`. -/
abbrev hom14 (p : ℕ) : v1 p ⟶ v4 p := ⟨0, Nat.one_pos⟩
/-- `k`-th arrow `4 → 5` in `ButterflyNode p`. -/
abbrev hom45 {p : ℕ} (k : Fin p) : v4 p ⟶ v5 p := k
/-- Unique arrow `5 → 1` in `ButterflyNode p`. -/
abbrev hom51 (p : ℕ) : v5 p ⟶ v1 p := ⟨0, Nat.one_pos⟩

/-- Uniqueness of the arrow `1 → 2` in `ButterflyNode p`. -/
theorem eq_hom12 {p : ℕ} (e : v1 p ⟶ v2 p) : e = hom12 p :=
  Fin.ext (Nat.lt_one_iff.mp e.isLt)

/-- Uniqueness of the arrow `3 → 1` in `ButterflyNode p`. -/
theorem eq_hom31 {p : ℕ} (e : v3 p ⟶ v1 p) : e = hom31 p :=
  Fin.ext (Nat.lt_one_iff.mp e.isLt)

/-- Uniqueness of the arrow `1 → 4` in `ButterflyNode p`. -/
theorem eq_hom14 {p : ℕ} (e : v1 p ⟶ v4 p) : e = hom14 p :=
  Fin.ext (Nat.lt_one_iff.mp e.isLt)

/-- Uniqueness of the arrow `5 → 1` in `ButterflyNode p`. -/
theorem eq_hom51 {p : ℕ} (e : v5 p ⟶ v1 p) : e = hom51 p :=
  Fin.ext (Nat.lt_one_iff.mp e.isLt)

/-- Number of vertices of `ButterflyNode p` is `5`. -/
@[simp] theorem card_eq (p : ℕ) : Fintype.card (ButterflyNode p) = 5 :=
  Fintype.card_congr (equiv p)

/-- Right-wing simple cycle `1 → 2 →[k] 3 → 1` in `ButterflyNode p`. -/
def rightCycle {p : ℕ} (k : Fin p) : SimpleCycle (ButterflyNode p) where
  arrows := {⟨v1 p, v2 p, hom12 p⟩, ⟨v2 p, v3 p, hom23 k⟩, ⟨v3 p, v1 p, hom31 p⟩}
  isSimpleCycle := by
    let c : Path (v1 p) (v1 p) := ((hom12 p).toPath.cons (hom23 k)).cons (hom31 p)
    refine ⟨v1 p, c, ⟨by simp [c], ?_⟩, fun a ↦ ?_⟩
    · rw [← map_left_toTotalList]
      have hlist : c.toTotalList.map Total.left = [v1 p, v2 p, v3 p] := by
        simp [c, Path.toTotalList_cons, Path.toTotalList_toPath]
      rw [hlist]; simp
    · simp only [c, Path.toTotalList_cons, Path.toTotalList_toPath, List.mem_append,
        List.mem_singleton, Finset.mem_insert, Finset.mem_singleton, or_assoc]

/-- Left-wing simple cycle `1 → 4 →[k] 5 → 1` in `ButterflyNode p`. -/
def leftCycle {p : ℕ} (k : Fin p) : SimpleCycle (ButterflyNode p) where
  arrows := {⟨v1 p, v4 p, hom14 p⟩, ⟨v4 p, v5 p, hom45 k⟩, ⟨v5 p, v1 p, hom51 p⟩}
  isSimpleCycle := by
    let c : Path (v1 p) (v1 p) := ((hom14 p).toPath.cons (hom45 k)).cons (hom51 p)
    refine ⟨v1 p, c, ⟨by simp [c], ?_⟩, fun a ↦ ?_⟩
    · rw [← map_left_toTotalList]
      have hlist : c.toTotalList.map Total.left = [v1 p, v4 p, v5 p] := by
        simp [c, Path.toTotalList_cons, Path.toTotalList_toPath]
      rw [hlist]; simp
    · simp only [c, Path.toTotalList_cons, Path.toTotalList_toPath, List.mem_append,
        List.mem_singleton, Finset.mem_insert, Finset.mem_singleton, or_assoc]

@[simp] theorem rightCycle_arrows {p : ℕ} (k : Fin p) :
    (rightCycle k).arrows =
      {⟨v1 p, v2 p, hom12 p⟩, ⟨v2 p, v3 p, hom23 k⟩, ⟨v3 p, v1 p, hom31 p⟩} := by rfl

@[simp] theorem leftCycle_arrows {p : ℕ} (k : Fin p) :
    (leftCycle k).arrows =
      {⟨v1 p, v4 p, hom14 p⟩, ⟨v4 p, v5 p, hom45 k⟩, ⟨v5 p, v1 p, hom51 p⟩} := by rfl

private theorem val_lt_of_right_ne_v1 {p : ℕ} (a : Total (ButterflyNode p))
    (hr : a.right ≠ v1 p) : a.left.val.val < a.right.val.val := by
  rcases a with ⟨⟨⟨_ | _ | _ | _ | _ | ni, hi⟩⟩, ⟨⟨_ | _ | _ | _ | _ | nj, hj⟩⟩, e⟩
  all_goals dsimp at *
  all_goals try omega
  all_goals try exact Fin.elim0 e
  all_goals exact (hr rfl).elim

private theorem sum_path_val_diff {p : ℕ} {x y : ButterflyNode p} (q : Path x y) :
    (q.toTotalList.map fun a : Total (ButterflyNode p) ↦
      (a.right.val.val : ℤ) - (a.left.val.val : ℤ)).sum =
      (y.val.val : ℤ) - (x.val.val : ℤ) := by
  induction q with
  | nil => simp
  | cons r e ih =>
    rw [Path.toTotalList_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih]
    ring

private theorem exists_arrow_left_eq_right_aux {W : Type*} [Quiver W] (w : SimpleCycle W)
    {e : Total W} (he : e ∈ w.arrows) : ∃ f ∈ w.arrows, f.left = e.right := by
  obtain ⟨q, ⟨_, hmem⟩, -⟩ := w.existsUnique_complPath he
  by_cases hlr : e.right = e.left
  · exact ⟨e, he, hlr.symm⟩
  · have hqlen : 0 < q.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hlr (q.eq_of_length_zero h0)
    have hqne : 0 < q.toTotalList.length := by rw [Path.length_toTotalList]; exact hqlen
    have hhead : q.toTotalList.head (List.ne_nil_of_length_pos hqne) ∈ q.toTotalList :=
      List.head_mem _
    refine ⟨q.toTotalList.head (List.ne_nil_of_length_pos hqne),
      (hmem _).mpr (by rw [Path.toTotalList_comp]; exact List.mem_append_right _ hhead), ?_⟩
    have hmap := map_left_toTotalList q
    have h0 : (q.toTotalList.map Total.left)[0]'(by simp [hqlen]) =
        q.vertices.dropLast[0]'(by rw [← hmap]; simp [hqlen]) := by simp [hmap]
    rw [List.getElem_map, List.getElem_zero, List.getElem_dropLast] at h0
    exact h0.trans q.getElem_vertices_zero

private theorem path_v2_to_v1_avoiding_v1 {p : ℕ} (q : Path (v2 p) (v1 p))
    (hq_no_v1 : ∀ e ∈ q.toTotalList, e.left ≠ v1 p) :
    ∃ k : Fin p, q = (hom23 k).toPath.cons (hom31 p) := by
  cases q with
  | @cons u _ q₁ e₂ =>
    rcases u with ⟨⟨_ | _ | _ | _ | _ | nu, hu⟩⟩
    · exact Fin.elim0 e₂
    · exact Fin.elim0 e₂
    · rw [eq_hom31 e₂] at hq_no_v1 ⊢
      cases q₁ with
      | @cons z _ q₀ e₁ =>
        rcases z with ⟨⟨_ | _ | _ | _ | _ | nz, hz⟩⟩
        · exact Fin.elim0 e₁
        · cases q₀ with
          | nil => exact ⟨e₁, rfl⟩
          | @cons w₀ _ q00 e₀ =>
            rcases w₀ with ⟨⟨_ | _ | _ | _ | _ | nw, hw⟩⟩
            · exfalso
              refine hq_no_v1 ⟨v1 p, v2 p, e₀⟩ ?_ rfl
              simp [Path.toTotalList_cons]
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · omega
        · exact Fin.elim0 e₁
        · exact Fin.elim0 e₁
        · exact Fin.elim0 e₁
        · omega
    · exact Fin.elim0 e₂
    · exfalso
      cases q₁ with
      | @cons z _ q₀ e₁ =>
        rcases z with ⟨⟨_ | _ | _ | _ | _ | nz, hz⟩⟩
        · exact Fin.elim0 e₁
        · exact Fin.elim0 e₁
        · exact Fin.elim0 e₁
        · cases q₀ with
          | @cons w₀ _ q00 e₀ =>
            rcases w₀ with ⟨⟨_ | _ | _ | _ | _ | nw, hw⟩⟩
            · refine hq_no_v1 ⟨v1 p, v4 p, e₀⟩ ?_ rfl
              simp [Path.toTotalList_cons]
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · omega
        · exact Fin.elim0 e₁
        · omega
    · omega

private theorem path_v4_to_v1_avoiding_v1 {p : ℕ} (q : Path (v4 p) (v1 p))
    (hq_no_v1 : ∀ e ∈ q.toTotalList, e.left ≠ v1 p) :
    ∃ k : Fin p, q = (hom45 k).toPath.cons (hom51 p) := by
  cases q with
  | @cons u _ q₁ e₂ =>
    rcases u with ⟨⟨_ | _ | _ | _ | _ | nu, hu⟩⟩
    · exact Fin.elim0 e₂
    · exact Fin.elim0 e₂
    · exfalso
      cases q₁ with
      | @cons z _ q₀ e₁ =>
        rcases z with ⟨⟨_ | _ | _ | _ | _ | nz, hz⟩⟩
        · exact Fin.elim0 e₁
        · cases q₀ with
          | @cons w₀ _ q00 e₀ =>
            rcases w₀ with ⟨⟨_ | _ | _ | _ | _ | nw, hw⟩⟩
            · refine hq_no_v1 ⟨v1 p, v2 p, e₀⟩ ?_ rfl
              simp [Path.toTotalList_cons]
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · omega
        · exact Fin.elim0 e₁
        · exact Fin.elim0 e₁
        · exact Fin.elim0 e₁
        · omega
    · exact Fin.elim0 e₂
    · rw [eq_hom51 e₂] at hq_no_v1 ⊢
      cases q₁ with
      | @cons z _ q₀ e₁ =>
        rcases z with ⟨⟨_ | _ | _ | _ | _ | nz, hz⟩⟩
        · exact Fin.elim0 e₁
        · exact Fin.elim0 e₁
        · exact Fin.elim0 e₁
        · cases q₀ with
          | nil => exact ⟨e₁, rfl⟩
          | @cons w₀ _ q00 e₀ =>
            rcases w₀ with ⟨⟨_ | _ | _ | _ | _ | nw, hw⟩⟩
            · exfalso
              refine hq_no_v1 ⟨v1 p, v4 p, e₀⟩ ?_ rfl
              simp [Path.toTotalList_cons]
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · exact Fin.elim0 e₀
            · omega
        · exact Fin.elim0 e₁
        · omega
    · omega

/-- Classification of simple oriented cycles on `ButterflyNode p`: every simple cycle is uniquely
either `rightCycle k` or `leftCycle k` for some `k : Fin p`. -/
theorem existsUnique_sum_of_simpleCycle {p : ℕ} (w : SimpleCycle (ButterflyNode p)) :
    ∃! s : Fin p ⊕ Fin p, Sum.elim rightCycle leftCycle s = w := by
  have hex_v1_right : ∃ a ∈ w.arrows, a.right = v1 p := by
    by_contra hnone; push Not at hnone
    rcases w.isSimpleCycle with ⟨x, c, hc, hmem⟩
    have hsum := sum_path_val_diff c
    rw [sub_self] at hsum
    have hpos_list : ∀ a ∈ c.toTotalList,
        (1 : ℤ) ≤ (a.right.val.val : ℤ) - (a.left.val.val : ℤ) := fun a ha ↦ by
      have := val_lt_of_right_ne_v1 a (hnone a ((hmem a).mpr ha)); omega
    cases htl : c.toTotalList with
    | nil =>
      have := Path.length_toTotalList c; rw [htl, List.length_nil] at this
      have := hc.1; omega
    | cons a₀ tl =>
      rw [htl, List.map_cons, List.sum_cons] at hsum
      have ha₀ : (1 : ℤ) ≤ (a₀.right.val.val : ℤ) - (a₀.left.val.val : ℤ) :=
        hpos_list a₀ (htl ▸ List.mem_cons_self)
      have htl_nonneg : 0 ≤ (tl.map fun a : Total (ButterflyNode p) ↦
          (a.right.val.val : ℤ) - (a.left.val.val : ℤ)).sum :=
        List.sum_nonneg fun z hz ↦ by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
          have := hpos_list a (htl ▸ List.mem_cons_of_mem a₀ ha); omega
      omega
  obtain ⟨a_in, ha_in, har_v1⟩ := hex_v1_right
  obtain ⟨a_out, ha_out, hal_eq⟩ := exists_arrow_left_eq_right_aux w ha_in
  have hal_v1 : a_out.left = v1 p := hal_eq.trans har_v1
  obtain ⟨q, hspec, -⟩ := w.existsUnique_complPath ha_out
  have hq_no_v1 : ∀ e ∈ q.toTotalList, e.left ≠ v1 p := fun e he hl ↦ by
    have hnd := nodup_toTotalList_of_isCycle hspec.1
    rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append,
      List.nodup_cons] at hnd
    have hew : e ∈ w.arrows := (hspec.2 e).mpr
      (by rw [Path.toTotalList_comp]; exact List.mem_append_right _ he)
    have hne : e ≠ a_out := fun h ↦ hnd.1 (h ▸ he)
    exact hne (w.left_injOn hew ha_out (hl.trans hal_v1.symm))
  rcases a_out with ⟨al, ⟨⟨_ | _ | _ | _ | _ | nar, har⟩⟩, ah⟩
  · dsimp at hal_v1; subst hal_v1; exact Fin.elim0 ah
  · dsimp at hal_v1; subst hal_v1
    have hah : ah = hom12 p := eq_hom12 ah; subst hah
    dsimp at q hspec hq_no_v1
    obtain ⟨k, hk⟩ := path_v2_to_v1_avoiding_v1 q hq_no_v1
    have hwk : rightCycle k = w := by
      ext e; rw [hspec.2 e, hk]
      simp only [rightCycle_arrows, Path.toTotalList_comp, Path.toTotalList_cons,
        Path.toTotalList_toPath, List.mem_append, List.mem_singleton, Finset.mem_insert,
        Finset.mem_singleton]
    refine ⟨Sum.inl k, hwk, ?_⟩
    rintro (k' | k') heq <;> dsimp at heq
    · have hm := Finset.ext_iff.mp (SimpleCycle.ext_iff.mp (heq.trans hwk.symm))
        ⟨v2 p, v3 p, hom23 k'⟩
      simp only [rightCycle_arrows, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
        true_iff] at hm
      rcases hm with h | h | h
      · cases h
      · exact congrArg Sum.inl (eq_of_heq (Total.mk.inj h).2.2)
      · cases h
    · have hm := Finset.ext_iff.mp (SimpleCycle.ext_iff.mp (heq.trans hwk.symm))
        ⟨v1 p, v4 p, hom14 p⟩
      simp only [leftCycle_arrows, rightCycle_arrows, Finset.mem_insert, Finset.mem_singleton,
        true_or, true_iff] at hm
      rcases hm with h | h | h <;> cases h
  · dsimp at hal_v1; subst hal_v1; exact Fin.elim0 ah
  · dsimp at hal_v1; subst hal_v1
    have hah : ah = hom14 p := eq_hom14 ah; subst hah
    dsimp at q hspec hq_no_v1
    obtain ⟨k, hk⟩ := path_v4_to_v1_avoiding_v1 q hq_no_v1
    have hwk : leftCycle k = w := by
      ext e; rw [hspec.2 e, hk]
      simp only [leftCycle_arrows, Path.toTotalList_comp, Path.toTotalList_cons,
        Path.toTotalList_toPath, List.mem_append, List.mem_singleton, Finset.mem_insert,
        Finset.mem_singleton]
    refine ⟨Sum.inr k, hwk, ?_⟩
    rintro (k' | k') heq <;> dsimp at heq
    · have hm := Finset.ext_iff.mp (SimpleCycle.ext_iff.mp (heq.trans hwk.symm))
        ⟨v1 p, v2 p, hom12 p⟩
      simp only [leftCycle_arrows, rightCycle_arrows, Finset.mem_insert, Finset.mem_singleton,
        true_or, true_iff] at hm
      rcases hm with h | h | h <;> cases h
    · have hm := Finset.ext_iff.mp (SimpleCycle.ext_iff.mp (heq.trans hwk.symm))
        ⟨v4 p, v5 p, hom45 k'⟩
      simp only [leftCycle_arrows, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
        true_iff] at hm
      rcases hm with h | h | h
      · cases h
      · exact congrArg Sum.inr (eq_of_heq (Total.mk.inj h).2.2)
      · cases h
  · dsimp at hal_v1; subst hal_v1; exact Fin.elim0 ah
  · omega

/-- Equivalence `(Fin p ⊕ Fin p) ≃ SimpleCycle (ButterflyNode p)` sending `inl k` to `rightCycle k`
and `inr k` to `leftCycle k`. -/
noncomputable def sumEquivSimpleCycle (p : ℕ) :
    (Fin p ⊕ Fin p) ≃ SimpleCycle (ButterflyNode p) where
  toFun := Sum.elim rightCycle leftCycle
  invFun w := (existsUnique_sum_of_simpleCycle w).choose
  left_inv s := ((existsUnique_sum_of_simpleCycle _).choose_spec.2 s rfl).symm
  right_inv w := (existsUnique_sum_of_simpleCycle w).choose_spec.1

@[simp] theorem sumEquivSimpleCycle_inl {p : ℕ} (k : Fin p) :
    sumEquivSimpleCycle p (Sum.inl k) = rightCycle k := by rfl

@[simp] theorem sumEquivSimpleCycle_inr {p : ℕ} (k : Fin p) :
    sumEquivSimpleCycle p (Sum.inr k) = leftCycle k := by rfl

end ButterflyNode

/-- Dimension vector $d = (2, 1, 1, 1, 1)$ on `ButterflyNode p` (Section 2.5,
line 1311). -/
@[expose] def butterflyDim (p : ℕ) (i : ButterflyNode p) : ℕ :=
  if i.val = 0 then 2 else 1

@[simp] theorem butterflyDim_mk (p : ℕ) (i : Fin 5) :
    butterflyDim p ⟨i⟩ = if i = 0 then 2 else 1 := rfl

/-- Every entry of `butterflyDim p` is at least `1`. -/
theorem one_le_butterflyDim (p : ℕ) (i : ButterflyNode p) : 1 ≤ butterflyDim p i := by
  dsimp [butterflyDim]; split_ifs <;> omega

/-- Sum of squared dimensions $\sum_{i \in Q_0} d_i^2 = 8$ for `butterflyDim p`. -/
theorem sum_sq_butterflyDim (p : ℕ) : (∑ i : ButterflyNode p, butterflyDim p i ^ 2) = 8 := by
  rw [← Equiv.sum_comp (ButterflyNode.equiv p).symm]
  simp [ButterflyNode.equiv, Fin.sum_univ_five]

/-- The cut $I = \{2 \to 3, 4 \to 5\}$ on `ButterflyNode p` consisting of all $2p$ wing arrows. -/
def butterflyCut (p : ℕ) : Finset (Total (ButterflyNode p)) :=
  Finset.univ.filter fun a ↦
    (a.left = ButterflyNode.v2 p ∧ a.right = ButterflyNode.v3 p) ∨
      (a.left = ButterflyNode.v4 p ∧ a.right = ButterflyNode.v5 p)

@[simp] theorem mem_butterflyCut {p : ℕ} {a : Total (ButterflyNode p)} :
    a ∈ butterflyCut p ↔
      (a.left = ButterflyNode.v2 p ∧ a.right = ButterflyNode.v3 p) ∨
        (a.left = ButterflyNode.v4 p ∧ a.right = ButterflyNode.v5 p) := by
  simp [butterflyCut]

/-- `butterflyCut p` is a cut (hence a weak cut) of `ButterflyNode p`. -/
theorem isCut_butterflyCut (p : ℕ) : IsCut (butterflyCut p) := by
  intro w
  obtain ⟨k | k, rfl, _⟩ := ButterflyNode.existsUnique_sum_of_simpleCycle w
  · refine ⟨⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 k⟩,
      ⟨by simp, by simp⟩, ?_⟩
    rintro a ⟨haw, haI⟩
    rw [mem_butterflyCut] at haI
    simp only [Sum.elim_inl, ButterflyNode.rightCycle_arrows,
      Finset.mem_insert, Finset.mem_singleton] at haw
    rcases haw with rfl | rfl | rfl
    · simp at haI
    · rfl
    · simp at haI
  · refine ⟨⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 k⟩,
      ⟨by simp, by simp⟩, ?_⟩
    rintro a ⟨haw, haI⟩
    rw [mem_butterflyCut] at haI
    simp only [Sum.elim_inr, ButterflyNode.leftCycle_arrows,
      Finset.mem_insert, Finset.mem_singleton] at haw
    rcases haw with rfl | rfl | rfl
    · simp at haI
    · rfl
    · simp at haI

/-- Explicit expansion of a sum over all bundled arrows of `ButterflyNode p` into the four central
arrows and the two `p`-arrow wing families. -/
theorem ButterflyNode.sum_total {p : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Total (ButterflyNode p) → M) :
    (∑ a : Total (ButterflyNode p), F a) =
      F ⟨ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.hom12 p⟩ +
      (∑ k : Fin p, F ⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 k⟩) +
      F ⟨ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.hom31 p⟩ +
      F ⟨ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.hom14 p⟩ +
      (∑ k : Fin p, F ⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 k⟩) +
      F ⟨ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.hom51 p⟩ := by
  let sigEquiv : (Σ (i : Fin 5) (j : Fin 5), (⟨i⟩ : ButterflyNode p) ⟶ ⟨j⟩) ≃
      Total (ButterflyNode p) :=
    ⟨fun s ↦ ⟨⟨s.1⟩, ⟨s.2.1⟩, s.2.2⟩, fun a ↦ ⟨a.left.val, a.right.val, a.hom⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp sigEquiv, ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_five]
  have h0 : (∑ x : Σ j : Fin 5, (⟨0⟩ : ButterflyNode p) ⟶ ⟨j⟩, F (sigEquiv ⟨0, x⟩)) =
      F ⟨ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.hom12 p⟩ +
        F ⟨ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.hom14 p⟩ := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_five]
    change (∑ f : Fin 0, _) + (∑ f : Fin 1, _) + (∑ f : Fin 0, _) +
      (∑ f : Fin 1, _) + (∑ f : Fin 0, _) = _
    simp only [Fin.sum_univ_zero, Fin.sum_univ_one, zero_add, add_zero, sigEquiv]; rfl
  have h1 : (∑ x : Σ j : Fin 5, (⟨1⟩ : ButterflyNode p) ⟶ ⟨j⟩, F (sigEquiv ⟨1, x⟩)) =
      ∑ k : Fin p, F ⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 k⟩ := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_five]
    change (∑ f : Fin 0, _) + (∑ f : Fin 0, _) + (∑ f : Fin p, _) +
      (∑ f : Fin 0, _) + (∑ f : Fin 0, _) = _
    simp only [Fin.sum_univ_zero, zero_add, add_zero, sigEquiv]; rfl
  have h2 : (∑ x : Σ j : Fin 5, (⟨2⟩ : ButterflyNode p) ⟶ ⟨j⟩, F (sigEquiv ⟨2, x⟩)) =
      F ⟨ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.hom31 p⟩ := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_five]
    change (∑ f : Fin 1, _) + (∑ f : Fin 0, _) + (∑ f : Fin 0, _) +
      (∑ f : Fin 0, _) + (∑ f : Fin 0, _) = _
    simp only [Fin.sum_univ_zero, Fin.sum_univ_one, add_zero, sigEquiv]; rfl
  have h3 : (∑ x : Σ j : Fin 5, (⟨3⟩ : ButterflyNode p) ⟶ ⟨j⟩, F (sigEquiv ⟨3, x⟩)) =
      ∑ k : Fin p, F ⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 k⟩ := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_five]
    change (∑ f : Fin 0, _) + (∑ f : Fin 0, _) + (∑ f : Fin 0, _) +
      (∑ f : Fin 0, _) + (∑ f : Fin p, _) = _
    simp only [Fin.sum_univ_zero, zero_add, sigEquiv]; rfl
  have h4 : (∑ x : Σ j : Fin 5, (⟨4⟩ : ButterflyNode p) ⟶ ⟨j⟩, F (sigEquiv ⟨4, x⟩)) =
      F ⟨ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.hom51 p⟩ := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_five]
    change (∑ f : Fin 1, _) + (∑ f : Fin 0, _) + (∑ f : Fin 0, _) +
      (∑ f : Fin 0, _) + (∑ f : Fin 0, _) = _
    simp only [Fin.sum_univ_zero, Fin.sum_univ_one, add_zero, sigEquiv]; rfl
  rw [h0, h1, h2, h3, h4]
  abel

/-- Dimension-weighted sum $\sum_{a \in I} d_{s(a)} d_{t(a)} = 2p$ on `butterflyCut p`
(Eq. 2.17). -/
theorem sum_butterflyCut_dim (p : ℕ) :
    (∑ a ∈ butterflyCut p, butterflyDim p a.left * butterflyDim p a.right) = 2 * p := by
  rw [butterflyCut, Finset.sum_filter, ButterflyNode.sum_total]
  simp
  omega

/-- Dimension-weighted sum $\sum_{a \in Q_1 \setminus I} d_{s(a)} d_{t(a)} = 8$ outside
`butterflyCut p` (Eq. 2.17). -/
theorem sum_compl_butterflyCut_dim (p : ℕ) :
    (∑ a ∈ Finset.univ \ butterflyCut p, butterflyDim p a.left * butterflyDim p a.right) = 8 := by
  have hpart := Finset.sum_sdiff
    (f := fun a : Total (ButterflyNode p) ↦ butterflyDim p a.left * butterflyDim p a.right)
    (Finset.subset_univ (butterflyCut p))
  have htot : (∑ a : Total (ButterflyNode p), butterflyDim p a.left * butterflyDim p a.right) =
      2 * p + 8 := by
    rw [ButterflyNode.sum_total]
    simp
    omega
  rw [sum_butterflyCut_dim, htot] at hpart; omega

/-! ### 2. Connectivity, Non-Biconnectedness of $Q$, and Biconnectedness of $Q^d$ -/

/-- `ButterflyNode p` is an antisymmetric quiver. -/
theorem isAntisymmetricQuiver_butterflyNode (p : ℕ) : IsAntisymmetricQuiver (ButterflyNode p) := by
  rintro ⟨i⟩ ⟨j⟩ ⟨f⟩
  refine ⟨fun g ↦ ?_⟩
  have hf := f.isLt; have hg := g.isLt
  fin_cases i <;> fin_cases j <;> simp [ButterflyNode.arrowCount] at hf hg

/-- `ButterflyNode p` is loopless. -/
theorem isLoopless_butterflyNode (p : ℕ) : IsLoopless (ButterflyNode p) :=
  (isAntisymmetricQuiver_butterflyNode p).isLoopless

/-- For `1 ≤ p`, `ButterflyNode p` is strongly connected. -/
theorem isStronglyConnected_butterflyNode {p : ℕ} (hp : 1 ≤ p) :
    IsStronglyConnected (ButterflyNode p) := by
  rw [isStronglyConnected_def]
  have kto0 : ∀ u : ButterflyNode p, Nonempty (Path u (ButterflyNode.v1 p)) := by
    rintro ⟨u⟩; fin_cases u
    · exact ⟨Path.nil⟩
    · exact ⟨((ButterflyNode.hom23 ⟨0, hp⟩).toPath).cons (ButterflyNode.hom31 p)⟩
    · exact ⟨(ButterflyNode.hom31 p).toPath⟩
    · exact ⟨((ButterflyNode.hom45 ⟨0, hp⟩).toPath).cons (ButterflyNode.hom51 p)⟩
    · exact ⟨(ButterflyNode.hom51 p).toPath⟩
  have kfrom0 : ∀ v : ButterflyNode p, Nonempty (Path (ButterflyNode.v1 p) v) := by
    rintro ⟨v⟩; fin_cases v
    · exact ⟨Path.nil⟩
    · exact ⟨(ButterflyNode.hom12 p).toPath⟩
    · exact ⟨((ButterflyNode.hom12 p).toPath).cons (ButterflyNode.hom23 ⟨0, hp⟩)⟩
    · exact ⟨(ButterflyNode.hom14 p).toPath⟩
    · exact ⟨((ButterflyNode.hom14 p).toPath).cons (ButterflyNode.hom45 ⟨0, hp⟩)⟩
  exact ⟨⟨ButterflyNode.v1 p⟩, fun u v ↦
    let ⟨p₁⟩ := kto0 u; let ⟨p₂⟩ := kfrom0 v; ⟨p₁.comp p₂⟩⟩

/-- `ButterflyNode p` is not biconnected: removing the central vertex `v1` disconnects the right
wing `{v2, v3}` from the left wing `{v4, v5}` (Section 2.5). -/
theorem not_isBiconnectedQuiver_butterflyNode (p : ℕ) :
    ¬ IsBiconnectedQuiver (ButterflyNode p) := by
  intro hbi
  rw [isBiconnectedQuiver_iff_preconnected_compl] at hbi
  let U := {y : ButterflyNode p // y ≠ ButterflyNode.v1 p}
  let y₂ : U := ⟨ButterflyNode.v2 p, by simp [ButterflyNode.v1, ButterflyNode.v2]⟩
  let y₄ : U := ⟨ButterflyNode.v4 p, by simp [ButterflyNode.v1, ButterflyNode.v4]⟩
  let inRight (u : U) : Prop := u.1.val = 1 ∨ u.1.val = 2
  have hstep : ∀ {u v : U}, (TauCeti.Quiver.underlyingGraph U).Adj u v →
      inRight u → inRight v := by
    rintro ⟨⟨u⟩, hu⟩ ⟨⟨v⟩, hv⟩ hadj hur
    have hu0 : u ≠ 0 := fun h ↦ hu (ButterflyNode.ext h)
    have hv0 : v ≠ 0 := fun h ↦ hv (ButterflyNode.ext h)
    rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · have hf := f.isLt
      fin_cases u <;> fin_cases v <;>
        simp [inRight, ButterflyNode.arrowCount] at hu0 hv0 hur hf ⊢
    · have hf := f.isLt
      fin_cases u <;> fin_cases v <;>
        simp [inRight, ButterflyNode.arrowCount] at hu0 hv0 hur hf ⊢
  have hwalk : ∀ {u v : U}, (TauCeti.Quiver.underlyingGraph U).Walk u v →
      inRight u → inRight v := by
    intro u v wk h0; induction wk with
    | nil => exact h0
    | cons hadj _ ih => exact ih (hstep hadj h0)
  obtain ⟨wk⟩ := hbi.2 (ButterflyNode.v1 p) y₂ y₄
  have h4 : inRight y₄ := hwalk wk (Or.inl rfl)
  simp [inRight, y₄, ButterflyNode.v4] at h4

/-- Enumeration of the 6 vertices `(1, 0), (2, 0), (3, 0), (1, 1), (4, 0), (5, 0)` of
`AbelianizedNode (ButterflyNode p) (butterflyDim p)` along its Hamiltonian cycle. -/
def butterflyHamNode (p : ℕ) : Fin 6 → AbelianizedNode (ButterflyNode p) (butterflyDim p)
  | 0 => ⟨ButterflyNode.v1 p, ⟨0, Nat.zero_lt_two⟩⟩
  | 1 => ⟨ButterflyNode.v2 p, ⟨0, Nat.one_pos⟩⟩
  | 2 => ⟨ButterflyNode.v3 p, ⟨0, Nat.one_pos⟩⟩
  | 3 => ⟨ButterflyNode.v1 p, ⟨1, Nat.lt_succ_self 1⟩⟩
  | 4 => ⟨ButterflyNode.v4 p, ⟨0, Nat.one_pos⟩⟩
  | 5 => ⟨ButterflyNode.v5 p, ⟨0, Nat.one_pos⟩⟩

private theorem butterflyHamNode_surjective (p : ℕ) :
    Function.Surjective (butterflyHamNode p) := by
  rintro ⟨⟨i⟩, ⟨c, hc⟩⟩
  fin_cases i
  · have hc2 : c = 0 ∨ c = 1 := by simp [butterflyDim] at hc; omega
    rcases hc2 with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
  · have hc0 : c = 0 := by simp [butterflyDim] at hc; omega
    subst hc0; exact ⟨1, rfl⟩
  · have hc0 : c = 0 := by simp [butterflyDim] at hc; omega
    subst hc0; exact ⟨2, rfl⟩
  · have hc0 : c = 0 := by simp [butterflyDim] at hc; omega
    subst hc0; exact ⟨4, rfl⟩
  · have hc0 : c = 0 := by simp [butterflyDim] at hc; omega
    subst hc0; exact ⟨5, rfl⟩

private theorem butterflyHamNode_injective (p : ℕ) :
    Function.Injective (butterflyHamNode p) := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | cases h

@[simp] private theorem butterflyHamNode_inj {p : ℕ} {a b : Fin 6} :
    butterflyHamNode p a = butterflyHamNode p b ↔ a = b :=
  (butterflyHamNode_injective p).eq_iff

/-- For `1 ≤ p`, the totally Abelianized quiver `AbelianizedNode (ButterflyNode p) (butterflyDim p)`
is biconnected, demonstrating that $Q^d$ can be biconnected even when $Q$ is not (Section 2.5,
line 1163). -/
theorem isBiconnectedQuiver_abelianized_butterfly {p : ℕ} (hp : 1 ≤ p) :
    IsBiconnectedQuiver (AbelianizedNode (ButterflyNode p) (butterflyDim p)) := by
  let W := AbelianizedNode (ButterflyNode p) (butterflyDim p)
  have hstep : ∀ m : Fin 6,
      Nonempty (butterflyHamNode p m ⟶ butterflyHamNode p ⟨(m.val + 1) % 6, by omega⟩) := by
    intro m; fin_cases m
    · exact ⟨ButterflyNode.hom12 p⟩
    · exact ⟨ButterflyNode.hom23 ⟨0, hp⟩⟩
    · exact ⟨ButterflyNode.hom31 p⟩
    · exact ⟨ButterflyNode.hom14 p⟩
    · exact ⟨ButterflyNode.hom45 ⟨0, hp⟩⟩
    · exact ⟨ButterflyNode.hom51 p⟩
  have hnt : Nontrivial (ButterflyNode p) := ⟨⟨⟨0⟩, ⟨1⟩, by simp⟩⟩
  rw [isBiconnectedQuiver_iff_preconnected_compl]
  refine ⟨(isWeaklyConnected_abelianized_iff (one_le_butterflyDim p)).mpr
    (isStronglyConnected_butterflyNode hp).isWeaklyConnected, fun x₀ ↦ ?_⟩
  obtain ⟨m₀, rfl⟩ := butterflyHamNode_surjective p x₀
  let U := {y : W // y ≠ butterflyHamNode p m₀}
  let GU := TauCeti.Quiver.underlyingGraph U
  let pathNode (t : ℕ) (ht : t ≤ 4) : U :=
    ⟨butterflyHamNode p ⟨(m₀.val + 1 + t) % 6, by omega⟩, fun heq ↦ by
      have hm := congrArg Fin.val (butterflyHamNode_injective p heq)
      dsimp at hm; omega⟩
  have hadj_step : ∀ (t : ℕ) (ht : t < 4),
      GU.Adj (pathNode t (by omega)) (pathNode (t + 1) (by omega)) := by
    intro t ht
    let idx₁ : Fin 6 := ⟨(m₀.val + 1 + t) % 6, by omega⟩
    let idx₂ : Fin 6 := ⟨(idx₁.val + 1) % 6, by omega⟩
    have hidx₂ : idx₂ = ⟨(m₀.val + 1 + (t + 1)) % 6, by omega⟩ :=
      Fin.ext (by dsimp [idx₂, idx₁]; omega)
    have hnode : butterflyHamNode p idx₂ = (pathNode (t + 1) (by omega)).1 :=
      congrArg (butterflyHamNode p) hidx₂
    obtain ⟨f⟩ := hstep idx₁
    have hf' : pathNode t (by omega) ⟶ pathNode (t + 1) (by omega) :=
      show butterflyHamNode p idx₁ ⟶ (pathNode (t + 1) (by omega)).1 from hnode ▸ f
    rw [TauCeti.Quiver.underlyingGraph_adj]
    refine ⟨fun heq ↦ ?_, Or.inl ⟨hf'⟩⟩
    have hm := congrArg Fin.val (butterflyHamNode_injective p (congrArg Subtype.val heq))
    dsimp [pathNode] at hm; omega
  have hreach_from0 : ∀ (t : ℕ) (ht : t ≤ 4),
      GU.Reachable (pathNode 0 (by omega)) (pathNode t ht) := by
    intro t ht; induction t with
    | zero => exact .rfl
    | succ s ih => exact (ih (by omega)).trans (hadj_step s ht).reachable
  intro u v
  obtain ⟨mu, hmu⟩ := butterflyHamNode_surjective p u.1
  obtain ⟨mv, hmv⟩ := butterflyHamNode_surjective p v.1
  have htu : ∃ (tu : ℕ) (htu : tu ≤ 4), u = pathNode tu htu := by
    have hne : mu ≠ m₀ := fun h ↦ u.2 (hmu.symm.trans (congrArg (butterflyHamNode p) h))
    have hval_ne : mu.val ≠ m₀.val := fun h ↦ hne (Fin.ext h)
    refine ⟨(mu.val + 5 - m₀.val) % 6, by omega, Subtype.ext ?_⟩
    rw [← hmu]
    exact congrArg (butterflyHamNode p) (Fin.ext (by
      have := mu.isLt; have := m₀.isLt; dsimp; omega))
  have htv : ∃ (tv : ℕ) (htv : tv ≤ 4), v = pathNode tv htv := by
    have hne : mv ≠ m₀ := fun h ↦ v.2 (hmv.symm.trans (congrArg (butterflyHamNode p) h))
    have hval_ne : mv.val ≠ m₀.val := fun h ↦ hne (Fin.ext h)
    refine ⟨(mv.val + 5 - m₀.val) % 6, by omega, Subtype.ext ?_⟩
    rw [← hmv]
    exact congrArg (butterflyHamNode p) (Fin.ext (by
      have := mv.isLt; have := m₀.isLt; dsimp; omega))
  obtain ⟨tu, htu, rfl⟩ := htu
  obtain ⟨tv, htv, rfl⟩ := htv
  exact (hreach_from0 tu htu).symm.trans (hreach_from0 tv htv)

/-! ### 3. The Figure-Eight Non-Lifted Cycle in $Q^d$ (Section 2.5, line 1311) -/

/-- The figure-eight simple cycle
`(1, 0) → (2, 0) → (3, 0) → (1, 1) → (4, 0) → (5, 0) → (1, 0)` in
`AbelianizedNode (ButterflyNode p) (butterflyDim p)` (`1 ≤ p`, Section 2.5, line 1311). -/
def butterflyFigureEightCycle {p : ℕ} (hp : 1 ≤ p) :
    SimpleCycle (AbelianizedNode (ButterflyNode p) (butterflyDim p)) where
  arrows :=
    {⟨butterflyHamNode p 0, butterflyHamNode p 1, ButterflyNode.hom12 p⟩,
     ⟨butterflyHamNode p 1, butterflyHamNode p 2, ButterflyNode.hom23 ⟨0, hp⟩⟩,
     ⟨butterflyHamNode p 2, butterflyHamNode p 3, ButterflyNode.hom31 p⟩,
     ⟨butterflyHamNode p 3, butterflyHamNode p 4, ButterflyNode.hom14 p⟩,
     ⟨butterflyHamNode p 4, butterflyHamNode p 5, ButterflyNode.hom45 ⟨0, hp⟩⟩,
     ⟨butterflyHamNode p 5, butterflyHamNode p 0, ButterflyNode.hom51 p⟩}
  isSimpleCycle := by
    let e0 : butterflyHamNode p 0 ⟶ butterflyHamNode p 1 := ButterflyNode.hom12 p
    let e1 : butterflyHamNode p 1 ⟶ butterflyHamNode p 2 := ButterflyNode.hom23 ⟨0, hp⟩
    let e2 : butterflyHamNode p 2 ⟶ butterflyHamNode p 3 := ButterflyNode.hom31 p
    let e3 : butterflyHamNode p 3 ⟶ butterflyHamNode p 4 := ButterflyNode.hom14 p
    let e4 : butterflyHamNode p 4 ⟶ butterflyHamNode p 5 := ButterflyNode.hom45 ⟨0, hp⟩
    let e5 : butterflyHamNode p 5 ⟶ butterflyHamNode p 0 := ButterflyNode.hom51 p
    let c : Path (butterflyHamNode p 0) (butterflyHamNode p 0) :=
      ((((e0.toPath.cons e1).cons e2).cons e3).cons e4).cons e5
    have htl : c.toTotalList =
        [⟨butterflyHamNode p 0, butterflyHamNode p 1, ButterflyNode.hom12 p⟩,
         ⟨butterflyHamNode p 1, butterflyHamNode p 2, ButterflyNode.hom23 ⟨0, hp⟩⟩,
         ⟨butterflyHamNode p 2, butterflyHamNode p 3, ButterflyNode.hom31 p⟩,
         ⟨butterflyHamNode p 3, butterflyHamNode p 4, ButterflyNode.hom14 p⟩,
         ⟨butterflyHamNode p 4, butterflyHamNode p 5, ButterflyNode.hom45 ⟨0, hp⟩⟩,
         ⟨butterflyHamNode p 5, butterflyHamNode p 0, ButterflyNode.hom51 p⟩] := by
      dsimp [c]
      repeat rw [Path.toTotalList_cons]
      rw [Path.toTotalList_toPath]
      rfl
    refine ⟨butterflyHamNode p 0, c, ⟨by simp [c], ?_⟩, fun a ↦ ?_⟩
    · rw [← map_left_toTotalList, htl]
      have hmap : ([⟨butterflyHamNode p 0, butterflyHamNode p 1, ButterflyNode.hom12 p⟩,
          ⟨butterflyHamNode p 1, butterflyHamNode p 2, ButterflyNode.hom23 ⟨0, hp⟩⟩,
          ⟨butterflyHamNode p 2, butterflyHamNode p 3, ButterflyNode.hom31 p⟩,
          ⟨butterflyHamNode p 3, butterflyHamNode p 4, ButterflyNode.hom14 p⟩,
          ⟨butterflyHamNode p 4, butterflyHamNode p 5, ButterflyNode.hom45 ⟨0, hp⟩⟩,
          ⟨butterflyHamNode p 5, butterflyHamNode p 0, ButterflyNode.hom51 p⟩] :
          List (Total (AbelianizedNode (ButterflyNode p) (butterflyDim p)))).map Total.left =
          [0, 1, 2, 3, 4, 5].map (butterflyHamNode p) := rfl
      rw [hmap]
      exact (by decide : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Nodup).map
        (butterflyHamNode_injective p)
    · rw [htl]
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]

/-- `butterflyFigureEightCycle hp` is not a lifted simple cycle: its projection to
`ButterflyNode p` traverses the central vertex `v1` twice. -/
theorem not_isLiftedSimpleCycle_butterflyFigureEight {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsLiftedSimpleCycle (butterflyFigureEightCycle hp) := by
  intro hlift
  have hinj := (isLiftedSimpleCycle_iff_left_node_injOn _).mp hlift
  let W := AbelianizedNode (ButterflyNode p) (butterflyDim p)
  let a₁ : Total W := ⟨butterflyHamNode p 0, butterflyHamNode p 1, ButterflyNode.hom12 p⟩
  let a₂ : Total W := ⟨butterflyHamNode p 3, butterflyHamNode p 4, ButterflyNode.hom14 p⟩
  have ha₁ : a₁ ∈ (butterflyFigureEightCycle hp).arrows := by
    simp [butterflyFigureEightCycle, a₁]
  have ha₂ : a₂ ∈ (butterflyFigureEightCycle hp).arrows := by
    simp [butterflyFigureEightCycle, a₂]
  have heq := hinj ha₁ ha₂ rfl
  have hcopy := congrArg (fun e : Total W ↦ e.left.copy.val) heq
  simp [a₁, a₂, butterflyHamNode] at hcopy

/-- The current of `butterflyFigureEightCycle hp` does not lie in
`liftedCycleSpan (ButterflyNode p) (butterflyDim p)`, showing that Lemma A.7 (Appendix A.4)
fails without biconnectedness of $Q$. -/
theorem butterflyFigureEight_not_mem_liftedCycleSpan {p : ℕ} (hp : 1 ≤ p) :
    cycleCurrent (AbelianizedNode (ButterflyNode p) (butterflyDim p))
      (butterflyFigureEightCycle hp) ∉ liftedCycleSpan (ButterflyNode p) (butterflyDim p) := by
  let W := AbelianizedNode (ButterflyNode p) (butterflyDim p)
  let e12 : Total W := ⟨butterflyHamNode p 0, butterflyHamNode p 1, ButterflyNode.hom12 p⟩
  let e31 : Total W := ⟨butterflyHamNode p 2, butterflyHamNode p 0, ButterflyNode.hom31 p⟩
  have hlifted_eq : ∀ w : SimpleCycle W, IsLiftedSimpleCycle w →
      cycleCurrent W w e12 = cycleCurrent W w e31 := by
    intro w hw
    have hinj := (isLiftedSimpleCycle_iff_left_node_injOn w).mp hw
    have heqv : e12 ∈ w.arrows ↔ e31 ∈ w.arrows := by
      constructor
      · intro he12
        obtain ⟨f₁, hf₁w, hf₁l⟩ := ButterflyNode.exists_arrow_left_eq_right_aux w he12
        have hf₁_r : f₁.right = butterflyHamNode p 2 := by
          rcases f₁ with ⟨fl₁, ⟨⟨⟨_ | _ | _ | _ | _ | nr₁, hr₁⟩⟩, ⟨rc₁, hrc₁⟩⟩, fh₁⟩
          · dsimp [e12] at hf₁l; subst hf₁l; exact Fin.elim0 fh₁
          · dsimp [e12] at hf₁l; subst hf₁l; exact Fin.elim0 fh₁
          · dsimp [e12] at hf₁l; subst hf₁l
            have hc0 : rc₁ = 0 := Nat.lt_one_iff.mp hrc₁; subst hc0; rfl
          · dsimp [e12] at hf₁l; subst hf₁l; exact Fin.elim0 fh₁
          · dsimp [e12] at hf₁l; subst hf₁l; exact Fin.elim0 fh₁
          · omega
        obtain ⟨f₂, hf₂w, hf₂l⟩ := ButterflyNode.exists_arrow_left_eq_right_aux w hf₁w
        have hf₂l_eq : f₂.left = butterflyHamNode p 2 := hf₂l.trans hf₁_r
        rcases f₂ with ⟨fl₂, ⟨⟨⟨_ | _ | _ | _ | _ | nr₂, hr₂⟩⟩, ⟨rc₂, hrc₂⟩⟩, fh₂⟩
        · dsimp at hf₂l_eq; subst hf₂l_eq
          have hfh₂ : fh₂ = ButterflyNode.hom31 p := ButterflyNode.eq_hom31 fh₂; subst hfh₂
          have hrc₂' : rc₂ = 0 ∨ rc₂ = 1 := by change rc₂ < 2 at hrc₂; omega
          rcases hrc₂' with rfl | rfl
          · exact hf₂w
          · exfalso
            obtain ⟨f₃, hf₃w, hf₃l⟩ := ButterflyNode.exists_arrow_left_eq_right_aux w hf₂w
            have heq3 : f₃ = e12 := hinj hf₃w he12 (by dsimp; rw [hf₃l]; rfl)
            have hcp := congrArg (fun a : Total W ↦ a.left.copy.val) heq3
            rw [hf₃l] at hcp; simp [e12, butterflyHamNode] at hcp
        · dsimp at hf₂l_eq; subst hf₂l_eq; exact Fin.elim0 fh₂
        · dsimp at hf₂l_eq; subst hf₂l_eq; exact Fin.elim0 fh₂
        · dsimp at hf₂l_eq; subst hf₂l_eq; exact Fin.elim0 fh₂
        · dsimp at hf₂l_eq; subst hf₂l_eq; exact Fin.elim0 fh₂
        · omega
      · intro he31
        obtain ⟨f₁, hf₁w, hf₁l⟩ := ButterflyNode.exists_arrow_left_eq_right_aux w he31
        rcases f₁ with ⟨fl₁, ⟨⟨⟨_ | _ | _ | _ | _ | nr₁, hr₁⟩⟩, ⟨rc₁, hrc₁⟩⟩, fh₁⟩
        · dsimp [e31] at hf₁l; subst hf₁l; exact Fin.elim0 fh₁
        · dsimp [e31] at hf₁l; subst hf₁l
          have hfh₁ : fh₁ = ButterflyNode.hom12 p := ButterflyNode.eq_hom12 fh₁; subst hfh₁
          have hc0 : rc₁ = 0 := Nat.lt_one_iff.mp hrc₁; subst hc0
          exact hf₁w
        · dsimp [e31] at hf₁l; subst hf₁l; exact Fin.elim0 fh₁
        · exfalso
          dsimp [e31] at hf₁l; subst hf₁l
          have hc0 : rc₁ = 0 := Nat.lt_one_iff.mp hrc₁; subst hc0
          obtain ⟨f₂, hf₂w, hf₂l⟩ := ButterflyNode.exists_arrow_left_eq_right_aux w hf₁w
          have hf₂_r : f₂.right = butterflyHamNode p 5 := by
            rcases f₂ with ⟨fl₂, ⟨⟨⟨_ | _ | _ | _ | _ | nr₂, hr₂⟩⟩, ⟨rc₂, hrc₂⟩⟩, fh₂⟩
            · dsimp at hf₂l; subst hf₂l; exact Fin.elim0 fh₂
            · dsimp at hf₂l; subst hf₂l; exact Fin.elim0 fh₂
            · dsimp at hf₂l; subst hf₂l; exact Fin.elim0 fh₂
            · dsimp at hf₂l; subst hf₂l; exact Fin.elim0 fh₂
            · dsimp at hf₂l; subst hf₂l
              have hc₂ : rc₂ = 0 := Nat.lt_one_iff.mp hrc₂; subst hc₂; rfl
            · omega
          obtain ⟨f₃, hf₃w, hf₃l⟩ := ButterflyNode.exists_arrow_left_eq_right_aux w hf₂w
          have hf₃l_eq : f₃.left = butterflyHamNode p 5 := hf₃l.trans hf₂_r
          rcases f₃ with ⟨fl₃, ⟨⟨⟨_ | _ | _ | _ | _ | nr₃, hr₃⟩⟩, ⟨rc₃, hrc₃⟩⟩, fh₃⟩
          · dsimp at hf₃l_eq; subst hf₃l_eq
            have hrc₃' : rc₃ = 0 ∨ rc₃ = 1 := by change rc₃ < 2 at hrc₃; omega
            rcases hrc₃' with rfl | rfl
            · have heq3 : _ = e31 := w.right_injOn hf₃w he31 rfl
              have hl3 := congrArg (fun a : Total W ↦ a.left.node.val.val) heq3
              simp [e31, butterflyHamNode] at hl3
            · obtain ⟨f₄, hf₄w, hf₄l⟩ := ButterflyNode.exists_arrow_left_eq_right_aux w hf₃w
              have heq4 := hinj hf₄w hf₁w (by dsimp; rw [hf₄l]; rfl)
              have hcp := congrArg (fun a : Total W ↦ a.left.copy.val) heq4
              rw [hf₄l] at hcp; simp [butterflyHamNode] at hcp
          · dsimp at hf₃l_eq; subst hf₃l_eq; exact Fin.elim0 fh₃
          · dsimp at hf₃l_eq; subst hf₃l_eq; exact Fin.elim0 fh₃
          · dsimp at hf₃l_eq; subst hf₃l_eq; exact Fin.elim0 fh₃
          · dsimp at hf₃l_eq; subst hf₃l_eq; exact Fin.elim0 fh₃
          · omega
        · dsimp [e31] at hf₁l; subst hf₁l; exact Fin.elim0 fh₁
        · omega
    simp [cycleCurrent_apply, heqv]
  rw [mem_liftedCycleSpan_iff]
  rintro ⟨μ, hμ_supp, hμ_eq⟩
  have heq_eval : boundaryMap₂ W μ e12 = boundaryMap₂ W μ e31 := by
    rw [boundaryMap₂_eq_sum_cycleCurrent, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw0 : μ w = 0
    · simp [hw0]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hlifted_eq w (hμ_supp w hw0)]
  rw [hμ_eq] at heq_eval
  have he12_mem : e12 ∈ (butterflyFigureEightCycle hp).arrows := by
    simp [butterflyFigureEightCycle, e12]
  have he31_not : e31 ∉ (butterflyFigureEightCycle hp).arrows := by
    simp only [butterflyFigureEightCycle, e31, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h | h)
    · exact absurd (butterflyHamNode_injective p (Total.mk.inj h).1) (by decide)
    · exact absurd (butterflyHamNode_injective p (Total.mk.inj h).1) (by decide)
    · exact absurd (butterflyHamNode_injective p (Total.mk.inj h).2.1) (by decide)
    · exact absurd (butterflyHamNode_injective p (Total.mk.inj h).1) (by decide)
    · exact absurd (butterflyHamNode_injective p (Total.mk.inj h).1) (by decide)
    · exact absurd (butterflyHamNode_injective p (Total.mk.inj h).1) (by decide)
  simp [cycleCurrent_apply, he12_mem, he31_not] at heq_eval

/-! ### 4. Rectangular Non-Abelian Scaling and Attractor Solutions (Section 2.5) -/

/-- Planar point `(x, y, 0)` in `Space3`. -/
noncomputable def butterflyPlanePt (x y : ℝ) : Space3 :=
  x • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 (1 : ℝ)

private theorem norm_planePt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖butterflyPlanePt x₁ y₁ - butterflyPlanePt x₂ y₂‖ =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have hdiff : butterflyPlanePt x₁ y₁ - butterflyPlanePt x₂ y₂ =
      (x₁ - x₂) • EuclideanSpace.single 0 (1 : ℝ) +
        (y₁ - y₂) • EuclideanSpace.single 1 (1 : ℝ) := by
    dsimp [butterflyPlanePt]; rw [sub_smul, sub_smul]; abel
  have hsq : ‖butterflyPlanePt x₁ y₁ - butterflyPlanePt x₂ y₂‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      horth.1 0, horth.1 1, mul_one, mul_one, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, horth.2 (by decide : (0 : Fin 3) ≠ 1)]
    simp
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (by rw [hsq])

/-- Rectangular center configuration in `Space3` for `AbelianizedNode (ButterflyNode p)
(butterflyDim p)` with width `2x` and height `y` (Figure 8). -/
noncomputable def butterflyRectPos (p : ℕ) (x y : ℝ)
    (z : AbelianizedNode (ButterflyNode p) (butterflyDim p)) : Space3 :=
  match z.node.val with
  | 0 => if z.copy.val = 0 then butterflyPlanePt 0 y else butterflyPlanePt 0 0
  | 1 => butterflyPlanePt x y
  | 2 => butterflyPlanePt x 0
  | 3 => butterflyPlanePt (-x) 0
  | 4 => butterflyPlanePt (-x) y

private theorem isSeparatedOnArrows_butterflyRectPos {p : ℕ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    IsSeparatedOnArrows (butterflyRectPos p x y) := by
  have hinj : Function.Injective (butterflyRectPos p x y) := by
    intro u v huv
    obtain ⟨mu, rfl⟩ := butterflyHamNode_surjective p u
    obtain ⟨mv, rfl⟩ := butterflyHamNode_surjective p v
    have hnorm0 : ‖butterflyRectPos p x y (butterflyHamNode p mu) -
        butterflyRectPos p x y (butterflyHamNode p mv)‖ = 0 := by rw [huv, sub_self, norm_zero]
    fin_cases mu <;> fin_cases mv <;> try rfl
    all_goals
      dsimp [butterflyRectPos, butterflyHamNode] at hnorm0
      rw [norm_planePt_sub] at hnorm0
      have hsq0 := (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hnorm0
      nlinarith
  exact Function.Injective.isSeparatedOnArrows hinj (isLoopless_butterflyNode p).abelianized

private theorem sum_total_left_eq_aux {W : Type*} [Quiver W] [Fintype W] [DecidableEq W]
    [∀ a b : W, Fintype (a ⟶ b)] (z : W) (f : W → W → ℝ) :
    (∑ a : Total W, if a.left = z then f a.left a.right else 0) =
      ∑ w : W, (Fintype.card (z ⟶ w) : ℝ) * f z w := by
  let sig : (Σ a b : W, a ⟶ b) ≃ Total W :=
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, fun e ↦ ⟨e.left, e.right, e.hom⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp sig, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single z]
  · rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [sig, Finset.card_univ, nsmul_eq_mul]
  · intro u _ huz; rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [sig, huz]
  · intro hz; exact (hz (Finset.mem_univ z)).elim

private theorem sum_total_right_eq_aux {W : Type*} [Quiver W] [Fintype W] [DecidableEq W]
    [∀ a b : W, Fintype (a ⟶ b)] (z : W) (f : W → W → ℝ) :
    (∑ a : Total W, if a.right = z then f a.left a.right else 0) =
      ∑ w : W, (Fintype.card (w ⟶ z) : ℝ) * f w z := by
  let sig : (Σ a b : W, a ⟶ b) ≃ Total W :=
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, fun e ↦ ⟨e.left, e.right, e.hom⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp sig, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single z]
  · simp [sig, Finset.card_univ, nsmul_eq_mul]
  · intro v _ hvz; exact Finset.sum_eq_zero fun _ _ ↦ by simp [sig, hvz]
  · intro hz; exact (hz (Finset.mem_univ z)).elim

private def butterflyHamEquiv (p : ℕ) :
    Fin 6 ≃ AbelianizedNode (ButterflyNode p) (butterflyDim p) where
  toFun := butterflyHamNode p
  invFun z := match z.node.val with
    | 0 => if z.copy.val = 0 then 0 else 3
    | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5
  left_inv m := by
    fin_cases m <;> rfl
  right_inv z := by
    obtain ⟨m, rfl⟩ := butterflyHamNode_surjective p z
    fin_cases m <;> rfl

private theorem card_hom_abelianized_butterfly (p : ℕ)
    (u v : AbelianizedNode (ButterflyNode p) (butterflyDim p))
    {inst : Fintype (u ⟶ v)} :
    @Fintype.card (u ⟶ v) inst = ButterflyNode.arrowCount p u.node v.node := by
  rw [Subsingleton.elim inst (AbelianizedNode.instFintypeHom _ u v)]
  exact Fintype.card_fin _

private theorem sum_out_invDist_butterflyRectPos (p : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (m : Fin 6) :
    (∑ a : Total (AbelianizedNode (ButterflyNode p) (butterflyDim p)),
      if a.left = butterflyHamNode p m then
        1 / ‖butterflyRectPos p x y a.left - butterflyRectPos p x y a.right‖ else 0) =
    match m with
    | 0 => 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2)
    | 1 => (p : ℝ) / y
    | 2 => 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2)
    | 3 => 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2)
    | 4 => (p : ℝ) / y
    | 5 => 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2) := by
  have hsqx : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx.le
  have hsqy : Real.sqrt (y ^ 2) = y := Real.sqrt_sq hy.le
  rw [sum_total_left_eq_aux (butterflyHamNode p m)
      (fun u v ↦ 1 / ‖butterflyRectPos p x y u - butterflyRectPos p x y v‖)]
  have hcongr : (∑ w : AbelianizedNode (ButterflyNode p) (butterflyDim p),
        (Fintype.card (butterflyHamNode p m ⟶ w) : ℝ) *
          (1 / ‖butterflyRectPos p x y (butterflyHamNode p m) - butterflyRectPos p x y w‖)) =
      ∑ w : AbelianizedNode (ButterflyNode p) (butterflyDim p),
        (ButterflyNode.arrowCount p (butterflyHamNode p m).node w.node : ℝ) *
          (1 / ‖butterflyRectPos p x y (butterflyHamNode p m) - butterflyRectPos p x y w‖) :=
    Finset.sum_congr rfl fun w _ ↦ by rw [card_hom_abelianized_butterfly p]
  rw [hcongr, ← Equiv.sum_comp (butterflyHamEquiv p)]
  simp only [butterflyHamEquiv, Equiv.coe_fn_mk, Fin.sum_univ_six]
  fin_cases m <;>
  · dsimp [butterflyRectPos, butterflyHamNode, ButterflyNode.arrowCount]
    simp only [norm_planePt_sub]
    simp only [sub_self, zero_pow two_ne_zero, add_zero, zero_add, sub_zero, zero_sub,
      sub_neg_eq_add, neg_sq, Real.sqrt_zero, div_zero, mul_zero, hsqx, hsqy]
    ring

private theorem sum_in_invDist_butterflyRectPos (p : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (m : Fin 6) :
    (∑ a : Total (AbelianizedNode (ButterflyNode p) (butterflyDim p)),
      if a.right = butterflyHamNode p m then
        1 / ‖butterflyRectPos p x y a.left - butterflyRectPos p x y a.right‖ else 0) =
    match m with
    | 0 => 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2)
    | 1 => 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2)
    | 2 => (p : ℝ) / y
    | 3 => 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2)
    | 4 => 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2)
    | 5 => (p : ℝ) / y := by
  have hsqx : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx.le
  have hsqy : Real.sqrt (y ^ 2) = y := Real.sqrt_sq hy.le
  rw [sum_total_right_eq_aux (butterflyHamNode p m)
      (fun u v ↦ 1 / ‖butterflyRectPos p x y u - butterflyRectPos p x y v‖)]
  have hcongr : (∑ w : AbelianizedNode (ButterflyNode p) (butterflyDim p),
        (Fintype.card (w ⟶ butterflyHamNode p m) : ℝ) *
          (1 / ‖butterflyRectPos p x y w - butterflyRectPos p x y (butterflyHamNode p m)‖)) =
      ∑ w : AbelianizedNode (ButterflyNode p) (butterflyDim p),
        (ButterflyNode.arrowCount p w.node (butterflyHamNode p m).node : ℝ) *
          (1 / ‖butterflyRectPos p x y w - butterflyRectPos p x y (butterflyHamNode p m)‖) :=
    Finset.sum_congr rfl fun w _ ↦ by rw [card_hom_abelianized_butterfly p]
  rw [hcongr, ← Equiv.sum_comp (butterflyHamEquiv p)]
  simp only [butterflyHamEquiv, Equiv.coe_fn_mk, Fin.sum_univ_six]
  fin_cases m <;>
  · dsimp [butterflyRectPos, butterflyHamNode, ButterflyNode.arrowCount]
    simp only [norm_planePt_sub]
    simp only [sub_self, zero_pow two_ne_zero, add_zero, zero_add, sub_zero, zero_sub,
      sub_neg_eq_add, neg_sq, Real.sqrt_zero, div_zero, mul_zero, hsqx, hsqy]
    ring

private theorem attractorZeta_butterfly (p : ℕ) (m : Fin 6) :
    attractorZeta (AbelianizedNode (ButterflyNode p) (butterflyDim p)) (butterflyHamNode p m) =
      match m with
      | 0 => 0 | 1 => 2 - (p : ℝ) | 2 => (p : ℝ) - 2
      | 3 => 0 | 4 => 2 - (p : ℝ) | 5 => (p : ℝ) - 2 := by
  rw [attractorZeta_abelianized, ButterflyNode.sum_total, ButterflyNode.sum_total]
  fin_cases m <;> simp [butterflyHamNode]

/-- Characterization of rectangular non-Abelian scaling solutions on the butterfly quiver
(Section 2.5, lines 1312–1316): for `0 < x` and `0 < y`, `butterflyRectPos p x y` solves
`IsScalingSolution` iff $p / y = 1 / x + 1 / \sqrt{x^2 + y^2}$. -/
theorem isScalingSolution_butterflyRectPos_iff (p : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsScalingSolution (butterflyRectPos p x y) ↔
      (p : ℝ) / y = 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [isScalingSolution_iff, isDenefSolution_iff_sum,
    and_iff_right (isSeparatedOnArrows_butterflyRectPos hx hy)]
  have hsurj : ∀ P : AbelianizedNode (ButterflyNode p) (butterflyDim p) → Prop,
      (∀ z, P z) ↔ ∀ m : Fin 6, P (butterflyHamNode p m) :=
    fun _ ↦ ⟨fun h m ↦ h _, fun h z ↦ let ⟨m, hm⟩ := butterflyHamNode_surjective p z; hm ▸ h m⟩
  rw [hsurj]
  constructor
  · intro h
    have h1 := h 1
    rw [sum_out_invDist_butterflyRectPos p hx hy 1, sum_in_invDist_butterflyRectPos p hx hy 1,
      Pi.zero_apply] at h1
    linarith
  · intro heq m
    rw [sum_out_invDist_butterflyRectPos p hx hy m, sum_in_invDist_butterflyRectPos p hx hy m,
      Pi.zero_apply]
    fin_cases m <;> dsimp <;> linarith

/-- Characterization of rectangular non-Abelian attractor solutions on the butterfly quiver
(Section 2.5, lines 1312–1316): for `0 < x` and `0 < y`, `butterflyRectPos p x y` solves
`IsAttractorSolution` iff $p (1 + 1 / y) = 2 + 1 / x + 1 / \sqrt{x^2 + y^2}$. -/
theorem isAttractorSolution_butterflyRectPos_iff (p : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsAttractorSolution (butterflyRectPos p x y) ↔
      (p : ℝ) * (1 + 1 / y) = 2 + 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [isAttractorSolution_iff, isDenefSolution_iff_sum,
    and_iff_right (isSeparatedOnArrows_butterflyRectPos hx hy)]
  have hsurj : ∀ P : AbelianizedNode (ButterflyNode p) (butterflyDim p) → Prop,
      (∀ z, P z) ↔ ∀ m : Fin 6, P (butterflyHamNode p m) :=
    fun _ ↦ ⟨fun h m ↦ h _, fun h z ↦ let ⟨m, hm⟩ := butterflyHamNode_surjective p z; hm ▸ h m⟩
  rw [hsurj]
  constructor
  · intro h
    have h1 := h 1
    rw [sum_out_invDist_butterflyRectPos p hx hy 1, sum_in_invDist_butterflyRectPos p hx hy 1,
      attractorZeta_butterfly p 1] at h1
    dsimp at h1
    have hpy : (p : ℝ) * (1 + 1 / y) = (p : ℝ) + (p : ℝ) / y := by ring
    linarith
  · intro heq m
    rw [sum_out_invDist_butterflyRectPos p hx hy m, sum_in_invDist_butterflyRectPos p hx hy m,
      attractorZeta_butterfly p m]
    have hpy : (p : ℝ) * (1 + 1 / y) = (p : ℝ) + (p : ℝ) / y := by ring
    fin_cases m <;> dsimp <;> linarith

private theorem exists_pos_inv_add_inv_sqrt_eq {c y : ℝ} (hc : 1 ≤ c) (hy : 0 < y) :
    ∃ x : ℝ, 0 < x ∧ 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2) = c := by
  let f : ℝ → ℝ := fun x ↦ 1 / x + 1 / Real.sqrt (x ^ 2 + y ^ 2)
  have hc_pos : 0 < c := by linarith
  have ha_pos : 0 < 1 / c := one_div_pos.mpr hc_pos
  have ha_le : 1 / c ≤ 3 := by
    have : 1 / c ≤ 1 := div_le_one_of_le₀ hc hc_pos.le
    linarith
  have hcont : ContinuousOn f (Set.Icc (1 / c) 3) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hrad_pos : 0 < x ^ 2 + y ^ 2 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.div continuousAt_id hx_pos.ne').add
      (continuousAt_const.div
        ((continuous_pow 2 |>.add continuous_const).sqrt.continuousAt)
        (Real.sqrt_pos.mpr hrad_pos).ne')
  have hfa : c ≤ f (1 / c) := by
    dsimp [f]
    rw [one_div_one_div]
    have hpos : 0 < 1 / Real.sqrt ((1 / c) ^ 2 + y ^ 2) :=
      one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    linarith
  have hfb : f 3 ≤ c := by
    dsimp [f]
    have hsq3 : (3 : ℝ) ≤ Real.sqrt (3 ^ 2 + y ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
    have hinv : 1 / Real.sqrt (3 ^ 2 + y ^ 2) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hsq3
    linarith
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' ha_le hcont ⟨hfb, hfa⟩
  exact ⟨x, lt_of_lt_of_le ha_pos hx_mem.1, hfx⟩

/-- For every `1 ≤ p`, the butterfly quiver with dimension vector `d = (2, 1, 1, 1, 1)` admits a
rectangular non-Abelian scaling solution (Section 2.5). -/
theorem exists_butterfly_isScalingSolution {p : ℕ} (hp : 1 ≤ p) :
    ∃ r : AbelianizedNode (ButterflyNode p) (butterflyDim p) → Space3, IsScalingSolution r := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  obtain ⟨x, hx, heq⟩ := exists_pos_inv_add_inv_sqrt_eq hpR zero_lt_one
  refine ⟨butterflyRectPos p x 1, (isScalingSolution_butterflyRectPos_iff p hx zero_lt_one).mpr ?_⟩
  rw [div_one]; exact heq.symm

/-- For every `1 ≤ p`, the butterfly quiver with dimension vector `d = (2, 1, 1, 1, 1)` admits a
rectangular non-Abelian attractor solution (Section 2.5). -/
theorem exists_butterfly_isAttractorSolution {p : ℕ} (hp : 1 ≤ p) :
    ∃ r : AbelianizedNode (ButterflyNode p) (butterflyDim p) → Space3, IsAttractorSolution r := by
  have hpR : (1 : ℝ) ≤ 3 * (p : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  obtain ⟨x, hx, heq⟩ := exists_pos_inv_add_inv_sqrt_eq (y := 1 / 2) hpR (by norm_num)
  refine ⟨butterflyRectPos p x (1 / 2),
    (isAttractorSolution_butterflyRectPos_iff p hx (by norm_num)).mpr ?_⟩
  linarith

/-- Non-biconnected counterexample to the non-Abelian Coulomb weak-cut inequality
Eq. (2.20) (Section 2.5, lines 1317–1321): for every `5 ≤ p`, `ButterflyNode p` admits
a non-Abelian scaling solution at `d = (2, 1, 1, 1, 1)` while the cut `butterflyCut p` violates
$\sum_{a \in I} d_{s(a)} d_{t(a)} \le \sum_{a \in Q_1 \setminus I} d_{s(a)} d_{t(a)}$. -/
theorem exists_butterfly_scaling_violating_weighted_cut {p : ℕ} (hp : 5 ≤ p) :
    ¬ IsBiconnectedQuiver (ButterflyNode p) ∧
    IsCut (butterflyCut p) ∧
    (∃ r : AbelianizedNode (ButterflyNode p) (butterflyDim p) → Space3, IsScalingSolution r) ∧
    (∑ a ∈ Finset.univ \ butterflyCut p, butterflyDim p a.left * butterflyDim p a.right) <
      ∑ a ∈ butterflyCut p, butterflyDim p a.left * butterflyDim p a.right := by
  refine ⟨not_isBiconnectedQuiver_butterflyNode p, isCut_butterflyCut p,
    exists_butterfly_isScalingSolution (by omega), ?_⟩
  rw [sum_compl_butterflyCut_dim, sum_butterflyCut_dim]; omega

/-- Non-biconnected attractor counterexample to Eq. (2.20) (Section 2.5,
lines 1317–1321): for every `5 ≤ p`, `ButterflyNode p` admits a non-Abelian attractor solution at
`d = (2, 1, 1, 1, 1)` while the cut `butterflyCut p` violates
$\sum_{a \in I} d_{s(a)} d_{t(a)} \le \sum_{a \in Q_1 \setminus I} d_{s(a)} d_{t(a)}$. -/
theorem exists_butterfly_attractor_violating_weighted_cut {p : ℕ} (hp : 5 ≤ p) :
    ¬ IsBiconnectedQuiver (ButterflyNode p) ∧
    IsCut (butterflyCut p) ∧
    (∃ r : AbelianizedNode (ButterflyNode p) (butterflyDim p) → Space3, IsAttractorSolution r) ∧
    (∑ a ∈ Finset.univ \ butterflyCut p, butterflyDim p a.left * butterflyDim p a.right) <
      ∑ a ∈ butterflyCut p, butterflyDim p a.left * butterflyDim p a.right := by
  refine ⟨not_isBiconnectedQuiver_butterflyNode p, isCut_butterflyCut p,
    exists_butterfly_isAttractorSolution (by omega), ?_⟩
  rw [sum_compl_butterflyCut_dim, sum_butterflyCut_dim]; omega

private example :
    (if (⟨(0 : Fin 5)⟩ : DSZCenter (fun _ _ : Fin 5 ↦ 0)) = ⟨1⟩ then (1 : ℕ) else 2) = 2 := by
  dsimp

end Papers.arxiv_2110_06652
