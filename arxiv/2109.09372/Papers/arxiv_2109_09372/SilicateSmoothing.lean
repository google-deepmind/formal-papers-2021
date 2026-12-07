module

public import PaperLib.Combinatorics.SimpleGraph.DegreeTwoSmoothing
public import Papers.arxiv_2109_09372.LeafAttachment

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Subdivided Matching-Controlled Leaf Attachment and Smoothing Invariance

This module develops the unsmoothed subdivided counterpart `matchingSubdivLeafAttach G M` of
Section 4's matching-controlled leaf-attachment graph `matchingLeafAttach G M`, establishing the
degree-two smoothing invariance of geodesic packing and transversal numbers used in Section 5
(Theorem 5.2, lines 330–339 of `geodesic_transversal_problem_on_networks.tex`) of:

* Paul Manuel, Boštjan Brešar, and Sandi Klavžar,
  *The geodesic transversal problem on some networks*,
  `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`),
  dedicated to the public domain under `CC0 1.0 Universal`
  (`https://creativecommons.org/publicdomain/zero/1.0/`).

Specifically, we formalize:

1. **Subdivided matching-controlled leaf attachment (`matchingSubdivLeafAttach G M`)**:
   subdivide every edge of `G` (`G.oneSubdivision`), then attach `1` pendant leaf to each vertex
   covered by `M`, `2` pendant leaves to each vertex outside `edgeMatchingVerts M`, and `0`
   pendant leaves to edge midpoints.
2. **Exact geodesic packing and transversal numbers**:
   for every finite simple graph `G` and matching `M` of `G`,
   `(matchingSubdivLeafAttach G M).geodesicPackingNum = Fintype.card V - M.card`
   (`geodesicPackingNum_matchingSubdivLeafAttach`); whenever `M` admits an independent transversal
   `M' ⊆ edgeMatchingVerts M` meeting every edge of `M` in a unique endpoint, the base vertices
   outside `M'` form a geodesic transversal
   (`isGeodesicTransversal_matchingSubdivLeafAttach_of_isIndepSet`) and
   `(matchingSubdivLeafAttach G M).geodesicTransversalNum = Fintype.card V - M.card`
   (`geodesicTransversalNum_matchingSubdivLeafAttach`).
3. **Degree-`2` smoothing invariance (`smoothDegTwo`)**:
   whenever `∀ v, G.degree v + matchingLeafCount M v ≠ 2`, smoothing all degree-`2` vertices of
   `matchingSubdivLeafAttach G M` preserves both `geodesicPackingNum` and `geodesicTransversalNum`
   (`geodesicPackingNum_matchingSubdivLeafAttach_eq_smoothDegTwo`,
   `geodesicTransversalNum_matchingSubdivLeafAttach_eq_smoothDegTwo`), witnessed on `cycleGraph 4`
   with a `1`-edge matching and `cycleGraph 6` with empty matching.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2109_09372`:

* `matchingSubdivLeafAttach`, `matchingSubdivLeafAttach_def`,
  `instDecidableRelMatchingSubdivLeafAttach`,
  `card_sub_le_geodesicPackingNum_matchingSubdivLeafAttach`,
  `isGeodesicTransversal_matchingSubdivLeafAttach_of_isIndepSet`,
  `geodesicPackingNum_matchingSubdivLeafAttach`,
  `geodesicTransversalNum_matchingSubdivLeafAttach`,
  `geodesicPackingNum_matchingSubdivLeafAttach_eq_smoothDegTwo`,
  `geodesicTransversalNum_matchingSubdivLeafAttach_eq_smoothDegTwo`.
* `matchingSubdivLeafAttach_cycleGraph_four_witness`,
  `matchingSubdivLeafAttach_cycleGraph_six_witness`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Section 5, Theorem 5.2, lines 330–339):
* `matchingSubdivLeafAttach`, `geodesicPackingNum_matchingSubdivLeafAttach`,
  `isGeodesicTransversal_matchingSubdivLeafAttach_of_isIndepSet`,
  `geodesicTransversalNum_matchingSubdivLeafAttach`,
  `geodesicPackingNum_matchingSubdivLeafAttach_eq_smoothDegTwo`,
  `geodesicTransversalNum_matchingSubdivLeafAttach_eq_smoothDegTwo`.
-/

@[expose] public section

namespace Papers.arxiv_2109_09372

open SimpleGraph

/-! ### 1. Subdivided Matching-Controlled Leaf Attachment and Smoothing Invariance -/

section SubdivMatchingLeafAttach

variable {V : Type*}

private lemma isPath_getVert_ne {W : Type*} {G : SimpleGraph W} {u v : W} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i < j) (hj : j ≤ p.length) :
    p.getVert i ≠ p.getVert j := by
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
  intro heq
  have hi_eq : p.support[i]'(by omega) = p.getVert i :=
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  have hj_eq : p.support[j]'(by omega) = p.getVert j :=
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  have hidx : (⟨i, by omega⟩ : Fin p.support.length) = ⟨j, by omega⟩ :=
    hinj (by dsimp; rw [hi_eq, hj_eq, heq])
  simp only [Fin.ext_iff] at hidx
  omega

private lemma sym2_eq_of_mem_of_ne {α : Type*} {a b u v : α}
    (hu : u ∈ s(a, b)) (hv : v ∈ s(a, b)) (huv : u ≠ v) : s(a, b) = s(u, v) := by
  simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (huv rfl).elim

/-- Subdivided matching-controlled leaf attachment: subdivide every edge of `G`, then attach `1`
pendant leaf to each vertex covered by `M`, `2` pendant leaves to each vertex outside
`edgeMatchingVerts M`, and `0` pendant leaves to edge midpoints. -/
def matchingSubdivLeafAttach [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    SimpleGraph (OneSubdivVertex G ⊕
      Σ x : OneSubdivVertex G, Fin (Sum.elim (matchingLeafCount M) (fun _ ↦ 0) x)) :=
  G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))

/-- Definitional expansion of `Papers.arxiv_2109_09372.matchingSubdivLeafAttach`. -/
theorem matchingSubdivLeafAttach_def [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    matchingSubdivLeafAttach G M =
      G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0)) := rfl

/-- Computable decidability of adjacency on `matchingSubdivLeafAttach G M`. -/
instance instDecidableRelMatchingSubdivLeafAttach [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) : DecidableRel (matchingSubdivLeafAttach G M).Adj :=
  G.oneSubdivision.instDecidableRelAttachPendants _

/-- Lower bound: for any finite simple graph `G` and any matching `M` of `G`,
`Fintype.card V - M.card ≤ (matchingSubdivLeafAttach G M).geodesicPackingNum`. -/
theorem card_sub_le_geodesicPackingNum_matchingSubdivLeafAttach [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    Fintype.card V - M.card ≤ (matchingSubdivLeafAttach G M).geodesicPackingNum := by
  classical
  rw [matchingSubdivLeafAttach_def]
  let cnt : OneSubdivVertex G → ℕ := Sum.elim (matchingLeafCount M) (fun _ ↦ 0)
  let H := G.oneSubdivision.attachPendants cnt
  let N : Finset V := Finset.univ \ edgeMatchingVerts M
  have hM_end : ∀ e ∈ M, ∃ u v : V, G.Adj u v ∧ u ∈ e ∧ v ∈ e := fun e he ↦ by
    have heG := hM.1 he
    induction e using Sym2.ind with | _ u v =>
    exact ⟨u, v, G.mem_edgeSet.mp heG, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  choose eu ev huv hue hve using hM_end
  let edgeWalk (e : {e // e ∈ M}) :
      Σ a b : OneSubdivVertex G ⊕ Σ x : OneSubdivVertex G, Fin (cnt x), H.Walk a b :=
    let p : Σ x : OneSubdivVertex G, Fin (cnt x) := ⟨.inl (eu e.1 e.2),
      ⟨0, one_le_matchingLeafCount M _⟩⟩
    let q : Σ x : OneSubdivVertex G, Fin (cnt x) := ⟨.inl (ev e.1 e.2),
      ⟨0, one_le_matchingLeafCount M _⟩⟩
    let mid : OneSubdivVertex G := .inr ⟨e.1, hM.1 e.2⟩
    let hadj₁ : G.oneSubdivision.Adj (.inl (eu e.1 e.2)) mid :=
      oneSubdivision_adj_inl_inr.mpr (hue e.1 e.2)
    let hadj₂ : G.oneSubdivision.Adj mid (.inl (ev e.1 e.2)) :=
      oneSubdivision_adj_inr_inl.mpr (hve e.1 e.2)
    ⟨Sum.inr p, Sum.inr q, liftAttachPendantsWalk p q (Walk.cons hadj₁ (Walk.cons hadj₂ .nil))⟩
  let nonMatchWalk (u : {u // u ∈ N}) :
      Σ a b : OneSubdivVertex G ⊕ Σ x : OneSubdivVertex G, Fin (cnt x), H.Walk a b :=
    have hcnt : matchingLeafCount M u.1 = 2 :=
      matchingLeafCount_of_notMem (Finset.mem_sdiff.mp u.2).2
    let p₀ : Σ x : OneSubdivVertex G, Fin (cnt x) := ⟨.inl u.1, ⟨0, by dsimp [cnt]; omega⟩⟩
    let p₁ : Σ x : OneSubdivVertex G, Fin (cnt x) := ⟨.inl u.1, ⟨1, by dsimp [cnt]; omega⟩⟩
    ⟨Sum.inr p₀, Sum.inr p₁, liftAttachPendantsWalk p₀ p₁ .nil⟩
  let edgeProj : (OneSubdivVertex G ⊕ Σ x : OneSubdivVertex G, Fin (cnt x)) → Option V
    | .inl (.inl v) => some v
    | .inl (.inr _) => none
    | .inr ⟨.inl v, _⟩ => some v
    | .inr ⟨.inr _, i⟩ => Fin.elim0 i
  have hedge_proj : ∀ (e : {e // e ∈ M}) (z), z ∈ (edgeWalk e).2.2.support →
      (∃ v ∈ e.1, edgeProj z = some v) ∨ z = .inl (.inr ⟨e.1, hM.1 e.2⟩) := fun e z hz ↦ by
    dsimp only [edgeWalk] at hz
    rw [support_liftAttachPendantsWalk] at hz
    simp only [Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨eu e.1 e.2, hue e.1 e.2, rfl⟩
    · exact Or.inl ⟨eu e.1 e.2, hue e.1 e.2, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨ev e.1 e.2, hve e.1 e.2, rfl⟩
    · exact Or.inl ⟨ev e.1 e.2, hve e.1 e.2, rfl⟩
  have hnon_proj : ∀ (u : {u // u ∈ N}) (z), z ∈ (nonMatchWalk u).2.2.support →
      edgeProj z = some u.1 := fun u z hz ↦ by
    dsimp only [nonMatchWalk] at hz
    rw [support_liftAttachPendantsWalk] at hz
    simp only [Walk.support_nil, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> rfl
  have hedge_inj : Function.Injective edgeWalk := fun e₁ e₂ h ↦ by
    have hu : eu e₁.1 e₁.2 = eu e₂.1 e₂.2 := by
      simpa [edgeWalk] using Sum.inl.inj (congrArg Sigma.fst (Sum.inr.inj (congrArg Sigma.fst h)))
    exact Subtype.ext (hM.eq_of_mem e₁.2 e₂.2 (hue e₁.1 e₁.2) (hu ▸ hue e₂.1 e₂.2))
  have hnon_inj : Function.Injective nonMatchWalk := fun u₁ u₂ h ↦ Subtype.ext <| by
    simpa [nonMatchWalk] using Sum.inl.inj (congrArg Sigma.fst (Sum.inr.inj (congrArg Sigma.fst h)))
  let ℱ₁ := M.attach.map ⟨edgeWalk, hedge_inj⟩
  let ℱ₂ := N.attach.map ⟨nonMatchWalk, hnon_inj⟩
  have hdisj : Disjoint ℱ₁ ℱ₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp hp₁
    obtain ⟨u, -, hpeq⟩ := Finset.mem_map.mp hp₂
    have hmem := hedge_proj e (edgeWalk e).1 (edgeWalk e).2.2.start_mem_support
    have hstart : (edgeWalk e).1 ∈ (nonMatchWalk u).2.2.support := by
      have hpeq' : nonMatchWalk u = edgeWalk e := hpeq
      rw [hpeq']; exact (edgeWalk e).2.2.start_mem_support
    have hnon := hnon_proj u (edgeWalk e).1 hstart
    rcases hmem with ⟨v, hv, hev⟩ | hmid
    · have hveq : v = u.1 := Option.some.inj (hev.symm.trans hnon)
      exact (Finset.mem_sdiff.mp u.2).2 (hveq ▸ mem_edgeMatchingVerts_iff.mpr ⟨e.1, e.2, hv⟩)
    · simp [edgeWalk] at hmid
  let ℱ := ℱ₁ ∪ ℱ₂
  have hℱ : H.IsGeodesicPacking (ℱ : Set _) := by
    rw [isGeodesicPacking_def]
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq z hzp hzq ↦ ?_⟩
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp₁ | hp₂
      · obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp hp₁
        have hpne : (⟨.inl (eu e.1 e.2), ⟨0, one_le_matchingLeafCount M _⟩⟩ :
            Σ x : OneSubdivVertex G, Fin (cnt x)) ≠
            ⟨.inl (ev e.1 e.2), ⟨0, one_le_matchingLeafCount M _⟩⟩ := fun h ↦
          (huv e.1 e.2).ne (Sum.inl.inj (congrArg Sigma.fst h))
        refine isMaximalGeodesic_liftAttachPendantsWalk hpne ?_
        rw [Walk.isGeodesic_iff, Walk.length_cons, Walk.length_cons, Walk.length_nil,
          dist_oneSubdivision_inl_inl, dist_eq_one_iff_adj.mpr (huv e.1 e.2)]
      · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hp₂
        have hcnt : matchingLeafCount M u.1 = 2 :=
          matchingLeafCount_of_notMem (Finset.mem_sdiff.mp u.2).2
        have hpne : (⟨.inl u.1, ⟨0, by dsimp [cnt]; omega⟩⟩ :
            Σ x : OneSubdivVertex G, Fin (cnt x)) ≠
            ⟨.inl u.1, ⟨1, by dsimp [cnt]; omega⟩⟩ := fun h ↦ by
          simpa using congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h).2)
        exact isMaximalGeodesic_liftAttachPendantsWalk hpne Walk.isGeodesic_nil
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp' | hp' <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq' | hq'
      · obtain ⟨e₁, -, rfl⟩ := Finset.mem_map.mp hp'
        obtain ⟨e₂, -, rfl⟩ := Finset.mem_map.mp hq'
        have hene : e₁.1 ≠ e₂.1 := fun h ↦ hpq (congrArg edgeWalk (Subtype.ext h))
        rcases hedge_proj e₁ z hzp with ⟨v₁, hv₁, hzv₁⟩ | rfl
        · rcases hedge_proj e₂ z hzq with ⟨v₂, hv₂, hzv₂⟩ | rfl
          · have hv : v₁ = v₂ := Option.some.inj (hzv₁.symm.trans hzv₂)
            exact Set.disjoint_left.mp (hM.2 e₁.2 e₂.2 hene) hv₁ (hv ▸ hv₂)
          · simp [edgeProj] at hzv₁
        · rcases hedge_proj e₂ _ hzq with ⟨_, _, hzv₂⟩ | hmid
          · simp [edgeProj] at hzv₂
          · have hmid' : (⟨e₁.1, hM.1 e₁.2⟩ : {e : Sym2 V // e ∈ G.edgeSet}) =
                ⟨e₂.1, hM.1 e₂.2⟩ := Sum.inr.inj (Sum.inl.inj hmid)
            exact hene (Subtype.mk.inj hmid')
      · obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp hp'
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hq'
        have hnon := hnon_proj u z hzq
        rcases hedge_proj e z hzp with ⟨v, hv, hzv⟩ | rfl
        · have hv_eq : v = u.1 := Option.some.inj (hzv.symm.trans hnon)
          exact (Finset.mem_sdiff.mp u.2).2 (hv_eq ▸ mem_edgeMatchingVerts_iff.mpr ⟨e.1, e.2, hv⟩)
        · simp [edgeProj] at hnon
      · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hp'
        obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp hq'
        have hnon := hnon_proj u z hzp
        rcases hedge_proj e z hzq with ⟨v, hv, hzv⟩ | rfl
        · have hv_eq : v = u.1 := Option.some.inj (hzv.symm.trans hnon)
          exact (Finset.mem_sdiff.mp u.2).2 (hv_eq ▸ mem_edgeMatchingVerts_iff.mpr ⟨e.1, e.2, hv⟩)
        · simp [edgeProj] at hnon
      · obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp hp'
        obtain ⟨u₂, -, rfl⟩ := Finset.mem_map.mp hq'
        have h1 := hnon_proj u₁ z hzp; have h2 := hnon_proj u₂ z hzq
        exact hpq (congrArg nonMatchWalk (Subtype.ext (Option.some.inj (h1.symm.trans h2))))
  have hcard_eq : ℱ.card = Fintype.card V - M.card := by
    have hcardVM : (edgeMatchingVerts M).card = 2 * M.card := hM.card_edgeMatchingVerts
    have h2Mle : 2 * M.card ≤ Fintype.card V := hM.two_mul_card_le_card
    have hNcard : N.card = Fintype.card V - 2 * M.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardVM]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_attach,
      Finset.card_attach, hNcard]
    omega
  exact hcard_eq ▸ H.card_le_geodesicPackingNum hℱ

private lemma adj_subdivLeafAttach_exists_inl_inl [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)}
    {a b : OneSubdivVertex G ⊕
      Σ x : OneSubdivVertex G, Fin (Sum.elim (matchingLeafCount M) (fun _ ↦ 0) x)}
    (h : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Adj a b) :
    (∃ v : V, a = .inl (.inl v)) ∨ (∃ v : V, b = .inl (.inl v)) := by
  rcases a with (u | e) | ⟨u | e, i⟩ <;> rcases b with (v | e') | ⟨v | e', j⟩
  · exact absurd h (by simp [oneSubdivision_adj_inl_inl])
  · exact Or.inl ⟨u, rfl⟩
  · exact Or.inl ⟨u, rfl⟩
  · exact Fin.elim0 j
  · exact Or.inr ⟨v, rfl⟩
  · exact absurd h (by simp [oneSubdivision_adj_inr_inr])
  · exact absurd h (by simp)
  · exact Fin.elim0 j
  · exact Or.inr ⟨v, rfl⟩
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact Fin.elim0 j
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · exact Fin.elim0 i

private lemma subdivLeafAttach_common_neighbor_adj [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {u v : V} (huv : u ≠ v)
    {mid : OneSubdivVertex G ⊕
      Σ x : OneSubdivVertex G, Fin (Sum.elim (matchingLeafCount M) (fun _ ↦ 0) x)}
    (h₁ : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Adj
      (.inl (.inl u)) mid)
    (h₂ : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Adj
      mid (.inl (.inl v))) :
    G.Adj u v := by
  rcases mid with (w | ⟨e, he⟩) | ⟨w | e, i⟩
  · exact absurd ((attachPendants_adj_inl_inl _ _ _ _).mp h₁) oneSubdivision_adj_inl_inl
  · have hu : u ∈ e := oneSubdivision_adj_inl_inr.mp
      ((attachPendants_adj_inl_inl _ _ _ _).mp h₁)
    have hv : v ∈ e := oneSubdivision_adj_inr_inl.mp
      ((attachPendants_adj_inl_inl _ _ _ _).mp h₂)
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hab
    · exact hab.symm
    · exact (huv rfl).elim
  · have huw : (Sum.inl u : OneSubdivVertex G) = .inl w :=
      (attachPendants_adj_inl_inr _ _ _ _).mp h₁
    have hvw : (Sum.inl v : OneSubdivVertex G) = .inl w :=
      (attachPendants_adj_inr_inl _ _ _ _).mp h₂
    exact (huv (Sum.inl.inj (huw.trans hvw.symm))).elim
  · exact Fin.elim0 i

private lemma subdivLeafAttach_len0_false [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {x : OneSubdivVertex G ⊕
      Σ x : OneSubdivVertex G, Fin (Sum.elim (matchingLeafCount M) (fun _ ↦ 0) x)}
    (q : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Walk x x)
    (hq0 : q.length = 0) (hq : q.IsMaximalGeodesic) : False := by
  classical
  let cnt : OneSubdivVertex G → ℕ := Sum.elim (matchingLeafCount M) (fun _ ↦ 0)
  let H := G.oneSubdivision.attachPendants cnt
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj q).mp hq
  have hlen_dist : H.dist x x = 0 := SimpleGraph.dist_self
  rcases x with (v | ⟨e, he⟩) | ⟨v | e, i⟩
  · have hadj : H.Adj (.inl (.inl v)) (.inr ⟨.inl v, ⟨0, one_le_matchingLeafCount M v⟩⟩) := by
      simp [H]
    have hle := hfa.2.2 _ hadj
    rw [dist_eq_one_iff_adj.mpr hadj, hlen_dist] at hle
    omega
  · induction e using Sym2.ind with | _ a b =>
    have hadj : H.Adj (.inl (.inl a)) (.inl (.inr ⟨s(a, b), he⟩)) := by simp [H]
    have hle := hfa.2.1 _ hadj
    rw [dist_eq_one_iff_adj.mpr hadj, hlen_dist] at hle
    omega
  · have hadj : H.Adj (.inl (.inl v)) (.inr ⟨.inl v, i⟩) := by simp [H]
    have hle := hfa.2.1 _ hadj
    rw [dist_eq_one_iff_adj.mpr hadj, hlen_dist] at hle
    omega
  · exact Fin.elim0 i

private lemma subdivLeafAttach_len1_false [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) {v : V}
    (hvM : v ∈ edgeMatchingVerts M)
    {y : OneSubdivVertex G ⊕
      Σ x : OneSubdivVertex G, Fin (Sum.elim (matchingLeafCount M) (fun _ ↦ 0) x)}
    (q : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Walk
      (.inl (.inl v)) y)
    (hlen : q.length = 1) (hq : q.IsMaximalGeodesic) : False := by
  classical
  let cnt : OneSubdivVertex G → ℕ := Sum.elim (matchingLeafCount M) (fun _ ↦ 0)
  let H := G.oneSubdivision.attachPendants cnt
  have hqfa := (Walk.isMaximalGeodesic_iff_forall_adj q).mp hq
  cases q with
  | nil => simp at hlen
  | @cons _ _ _ hadj r =>
    cases r with
    | cons _ _ => simp at hlen
    | nil =>
      rcases y with (u | e) | ⟨u | e, i⟩
      · exact absurd ((attachPendants_adj_inl_inl _ _ _ _).mp hadj) oneSubdivision_adj_inl_inl
      · have hue : v ∈ e.1 := oneSubdivision_adj_inl_inr.mp
          ((attachPendants_adj_inl_inl _ _ _ _).mp hadj)
        let p₀ : Σ x : OneSubdivVertex G, Fin (cnt x) :=
          ⟨.inl v, ⟨0, one_le_matchingLeafCount M v⟩⟩
        have hadj' : H.Adj (.inr p₀) (.inl (.inl v)) := by simp [H, p₀]
        have hle := hqfa.2.1 (.inr p₀) hadj'
        have hr : G.oneSubdivision.Reachable (.inl v) (.inr e) :=
          Adj.reachable (oneSubdivision_adj_inl_inr.mpr hue)
        rw [dist_attachPendants_inr_inl _ _ p₀ (.inr e) hr,
          dist_eq_one_iff_adj.mpr (oneSubdivision_adj_inl_inr.mpr hue),
          dist_eq_one_iff_adj.mpr hadj] at hle
        omega
      · have huv : (Sum.inl v : OneSubdivVertex G) = .inl u :=
          (attachPendants_adj_inl_inr _ _ _ _).mp hadj
        cases huv
        obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp hvM
        let e' : {e : Sym2 V // e ∈ G.edgeSet} := ⟨e, hM.1 heM⟩
        have hadj' : H.Adj (.inl (.inr e')) (.inl (.inl v)) := by simp [H, e', hve]
        have hle := hqfa.2.1 (.inl (.inr e')) hadj'
        have hr : G.oneSubdivision.Reachable (.inr e') (.inl v) :=
          Adj.reachable (oneSubdivision_adj_inr_inl.mpr hve)
        rw [dist_attachPendants_inl_inr G.oneSubdivision _ (Sum.inr e')
            ⟨(Sum.inl v : OneSubdivVertex G), i⟩ hr,
          dist_eq_one_iff_adj.mpr (oneSubdivision_adj_inr_inl.mpr hve),
          dist_eq_one_iff_adj.mpr hadj] at hle
        omega
      · exact Fin.elim0 i

private lemma isMaximalGeodesic_subdivLeafAttach_mid_false [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {y : OneSubdivVertex G ⊕
      Σ x : OneSubdivVertex G, Fin (Sum.elim (matchingLeafCount M) (fun _ ↦ 0) x)}
    {u : V} (e : {e : Sym2 V // e ∈ G.edgeSet}) (hue : u ∈ e.1)
    (q : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Walk
      (.inl (.inr e)) y)
    (hlen : q.length = 2)
    (huy : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Adj
      (.inl (.inl u)) y)
    (hq : q.IsMaximalGeodesic) : False := by
  classical
  let cnt : OneSubdivVertex G → ℕ := Sum.elim (matchingLeafCount M) (fun _ ↦ 0)
  let H := G.oneSubdivision.attachPendants cnt
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a₀ b₀ =>
  have hab₀ : G.Adj a₀ b₀ := G.mem_edgeSet.mp he
  obtain ⟨w, hw_mem, hwu, hwe⟩ : ∃ w : V, w ∈ s(a₀, b₀) ∧ w ≠ u ∧ s(u, w) = s(a₀, b₀) := by
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact ⟨b₀, Sym2.mem_mk_right _ _, hab₀.ne.symm, rfl⟩
    · exact ⟨a₀, Sym2.mem_mk_left _ _, hab₀.ne, Sym2.eq_swap⟩
  have hadjw : H.Adj (.inl (.inl w)) (.inl (.inr ⟨s(a₀, b₀), he⟩)) := by simp [H, hw_mem]
  have hqfa := (Walk.isMaximalGeodesic_iff_forall_adj q).mp hq
  have hle := hqfa.2.1 (.inl (.inl w)) hadjw
  have hdist_q : H.dist (.inl (.inr ⟨s(a₀, b₀), he⟩)) y = 2 := by
    rw [← Walk.isGeodesic_iff.mp hq.isGeodesic, hlen]
  rw [hdist_q] at hle
  rcases y with (v | e') | ⟨v | e', j⟩
  · exact absurd ((attachPendants_adj_inl_inl _ _ _ _).mp huy) oneSubdivision_adj_inl_inl
  · have hue' : u ∈ e'.1 := oneSubdivision_adj_inl_inr.mp
      ((attachPendants_adj_inl_inl _ _ _ _).mp huy)
    have hne_e : e' ≠ ⟨s(a₀, b₀), he⟩ := fun h ↦ by
      subst h
      rw [SimpleGraph.dist_self] at hdist_q
      omega
    have hw_nmem : w ∉ e'.1 := fun hwe' ↦ by
      rcases e' with ⟨e', he'⟩
      induction e' using Sym2.ind with | _ c d =>
      have heq : s(c, d) = s(a₀, b₀) := by
        rw [← hwe]
        exact sym2_eq_of_mem_of_ne hue' hwe' hwu.symm
      exact hne_e (Subtype.ext heq)
    have hreach : G.oneSubdivision.Reachable (.inl w) (.inr e') :=
      (Adj.reachable (oneSubdivision_adj_inl_inr.mpr hw_mem)).trans
        ((Adj.reachable (oneSubdivision_adj_inr_inl.mpr hue)).trans
          (Adj.reachable (oneSubdivision_adj_inl_inr.mpr hue')))
    have h3 := three_le_dist_oneSubdivision_inl_inr G hw_nmem hreach
    rw [dist_attachPendants_inl_inl] at hle
    omega
  · have huv : (Sum.inl u : OneSubdivVertex G) = .inl v :=
      (attachPendants_adj_inl_inr _ _ _ _).mp huy
    cases huv
    have hwa : G.Adj w u := G.mem_edgeSet.mp (by rw [Sym2.eq_swap, hwe]; exact he)
    have hr : G.oneSubdivision.Reachable (.inl w) (.inl u) :=
      (reachable_oneSubdivision_inl_inl G w u).mpr hwa.reachable
    rw [dist_attachPendants_inl_inr G.oneSubdivision _ (Sum.inl w)
        ⟨(Sum.inl u : OneSubdivVertex G), j⟩ hr,
      dist_oneSubdivision_inl_inl, dist_eq_one_iff_adj.mpr hwa] at hle
    omega
  · exact Fin.elim0 j

private lemma subdivLeafAttach_two_step_mid_inl_false [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {a b : OneSubdivVertex G ⊕
      Σ x : OneSubdivVertex G, Fin (Sum.elim (matchingLeafCount M) (fun _ ↦ 0) x)}
    {v : V} (hvM : v ∈ edgeMatchingVerts M)
    {h₁ : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Adj
      a (.inl (.inl v))}
    {h₂ : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Adj
      (.inl (.inl v)) b}
    (hq : (Walk.cons h₁ (Walk.cons h₂ .nil)).IsMaximalGeodesic) : False := by
  let cnt : OneSubdivVertex G → ℕ := Sum.elim (matchingLeafCount M) (fun _ ↦ 0)
  let H := G.oneSubdivision.attachPendants cnt
  have hleaf_or_mid : ∀ {z}, H.Adj (.inl (.inl v)) z →
      (∃ j, z = .inr ⟨.inl v, j⟩) ∨
        (∃ e : {e : Sym2 V // e ∈ G.edgeSet}, v ∈ e.1 ∧ z = .inl (.inr e)) := by
    rintro ((z | e') | ⟨z | e', j⟩) hz
    · exact absurd ((attachPendants_adj_inl_inl _ _ _ _).mp hz) oneSubdivision_adj_inl_inl
    · exact Or.inr ⟨e', oneSubdivision_adj_inl_inr.mp
        ((attachPendants_adj_inl_inl _ _ _ _).mp hz), rfl⟩
    · have hvz : (Sum.inl v : OneSubdivVertex G) = .inl z :=
        (attachPendants_adj_inl_inr _ _ _ _).mp hz
      cases hvz
      exact Or.inl ⟨j, rfl⟩
    · exact Fin.elim0 j
  rcases hleaf_or_mid h₁.symm with ⟨i, rfl⟩ | ⟨e, hve, rfl⟩
  · rcases hleaf_or_mid h₂ with ⟨j, rfl⟩ | ⟨e', hve', rfl⟩
    · have hcnt : matchingLeafCount M v = 1 := matchingLeafCount_of_mem hvM
      have hij : i = j := Fin.ext (by
        have hi := i.isLt; have hj := j.isLt; dsimp [cnt] at hi hj; omega)
      subst hij
      exact absurd hq.isPath.support_nodup (by simp)
    · exact isMaximalGeodesic_subdivLeafAttach_mid_false e' hve' _ (by simp) h₁.symm hq.reverse
  · exact isMaximalGeodesic_subdivLeafAttach_mid_false e hve _ (by simp) h₂ hq

private lemma exists_adj_of_isMaximalGeodesic_subdivLeafAttach [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    {x y : OneSubdivVertex G ⊕
      Σ x : OneSubdivVertex G, Fin (Sum.elim (matchingLeafCount M) (fun _ ↦ 0) x)}
    {q : (G.oneSubdivision.attachPendants (Sum.elim (matchingLeafCount M) (fun _ ↦ 0))).Walk x y}
    (hq : q.IsMaximalGeodesic)
    (hqM : ∀ v : V, Sum.inl (Sum.inl v) ∈ q.support → v ∈ edgeMatchingVerts M) :
    ∃ u₁ u₂ : V, G.Adj u₁ u₂ ∧
      Sum.inl (Sum.inl u₁) ∈ q.support ∧ Sum.inl (Sum.inl u₂) ∈ q.support := by
  classical
  cases hqlen : q.length with
  | zero =>
    obtain rfl : x = y := Walk.eq_of_length_eq_zero hqlen
    exact (subdivLeafAttach_len0_false q hqlen hq).elim
  | succ k =>
    cases k with
    | zero =>
      cases q with
      | nil => simp at hqlen
      | @cons _ _ _ hadj r =>
        cases r with
        | cons _ _ => simp at hqlen
        | nil =>
          rcases adj_subdivLeafAttach_exists_inl_inl hadj with ⟨v, rfl⟩ | ⟨v, rfl⟩
          · exact (subdivLeafAttach_len1_false hM (hqM v (by simp))
              (Walk.cons hadj .nil) rfl hq).elim
          · exact (subdivLeafAttach_len1_false hM (hqM v (by simp))
              (Walk.cons hadj .nil).reverse (by simp) hq.reverse).elim
    | succ m =>
      cases m with
      | zero =>
        cases q with
        | nil => simp at hqlen
        | @cons _ mid _ h₁ q₁ =>
          cases q₁ with
          | nil => simp at hqlen
          | @cons _ b _ h₂ r =>
            cases r with
            | cons _ _ => simp at hqlen
            | nil =>
              by_cases hmid : ∃ v : V, mid = .inl (.inl v)
              · obtain ⟨v, rfl⟩ := hmid
                exact (subdivLeafAttach_two_step_mid_inl_false (hqM v (by simp)) hq).elim
              · obtain ⟨u₁, rfl⟩ := (adj_subdivLeafAttach_exists_inl_inl h₁).resolve_right
                  (fun ⟨v, hv⟩ ↦ hmid ⟨v, hv⟩)
                obtain ⟨u₂, rfl⟩ := (adj_subdivLeafAttach_exists_inl_inl h₂).resolve_left
                  (fun ⟨v, hv⟩ ↦ hmid ⟨v, hv⟩)
                have hne : u₁ ≠ u₂ := fun h ↦ by
                  subst h; exact absurd hq.isPath.support_nodup (by simp)
                exact ⟨u₁, u₂, subdivLeafAttach_common_neighbor_adj hne h₁ h₂, by simp, by simp⟩
      | succ _ =>
        have hlen3 : 3 ≤ q.length := by rw [hqlen]; omega
        have h02 : q.getVert 0 ≠ q.getVert 2 := isPath_getVert_ne hq.isPath (by decide) (by omega)
        have h13 : q.getVert 1 ≠ q.getVert 3 := isPath_getVert_ne hq.isPath (by decide) (by omega)
        rcases adj_subdivLeafAttach_exists_inl_inl (q.adj_getVert_succ (by omega : 0 < q.length))
            with ⟨u₀, hu₀⟩ | ⟨u₁, hu₁⟩
        · rcases adj_subdivLeafAttach_exists_inl_inl (q.adj_getVert_succ (by omega : 1 < q.length))
              with ⟨u₁, hu₁⟩ | ⟨u₂, hu₂⟩
          · have hadj := q.adj_getVert_succ (by omega : 0 < q.length)
            rw [hu₀, hu₁] at hadj
            exact absurd ((attachPendants_adj_inl_inl _ _ _ _).mp hadj) oneSubdivision_adj_inl_inl
          · have hne : u₀ ≠ u₂ := fun h ↦ h02 (by rw [hu₀, hu₂, h])
            have h₀ := q.adj_getVert_succ (by omega : 0 < q.length)
            have h₁ := q.adj_getVert_succ (by omega : 1 < q.length)
            rw [hu₀] at h₀; rw [hu₂] at h₁
            exact ⟨u₀, u₂, subdivLeafAttach_common_neighbor_adj hne h₀ h₁,
              hu₀ ▸ q.getVert_mem_support 0, hu₂ ▸ q.getVert_mem_support 2⟩
        · rcases adj_subdivLeafAttach_exists_inl_inl (q.adj_getVert_succ (by omega : 2 < q.length))
              with ⟨u₂, hu₂⟩ | ⟨u₃, hu₃⟩
          · have hadj := q.adj_getVert_succ (by omega : 1 < q.length)
            rw [hu₁, hu₂] at hadj
            exact absurd ((attachPendants_adj_inl_inl _ _ _ _).mp hadj) oneSubdivision_adj_inl_inl
          · have hne : u₁ ≠ u₃ := fun h ↦ h13 (by rw [hu₁, hu₃, h])
            have h₁ := q.adj_getVert_succ (by omega : 1 < q.length)
            have h₂ := q.adj_getVert_succ (by omega : 2 < q.length)
            rw [hu₁] at h₁; rw [hu₃] at h₂
            exact ⟨u₁, u₃, subdivLeafAttach_common_neighbor_adj hne h₁ h₂,
              hu₁ ▸ q.getVert_mem_support 1, hu₃ ▸ q.getVert_mem_support 3⟩

/-- If `M' ⊆ edgeMatchingVerts M` is an independent set in `G`, then the base vertices outside
`M'` form a geodesic transversal of `matchingSubdivLeafAttach G M`. -/
theorem isGeodesicTransversal_matchingSubdivLeafAttach_of_isIndepSet [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {M' : Finset V}
    (hsub : M' ⊆ edgeMatchingVerts M) (hind : G.IsIndepSet (M' : Set V)) :
    (matchingSubdivLeafAttach G M).IsGeodesicTransversal
      ((fun v ↦ Sum.inl (Sum.inl v)) '' ((Finset.univ \ M' : Finset V) : Set V)) := by
  rw [matchingSubdivLeafAttach_def]
  intro a b p hp
  by_contra hno
  push Not at hno
  have hM' : ∀ v : V, Sum.inl (Sum.inl v) ∈ p.support → v ∈ M' := fun v hv ↦ by
    by_contra hnv
    exact hno _ hv ⟨v, by simp [hnv], rfl⟩
  obtain ⟨u₁, u₂, hadj, hu₁, hu₂⟩ := exists_adj_of_isMaximalGeodesic_subdivLeafAttach hM hp
    (fun v hv ↦ hsub (hM' v hv))
  exact hind (hM' u₁ hu₁) (hM' u₂ hu₂) hadj.ne hadj

/-- For every finite simple graph `G` and every matching `M` of `G`,
`(matchingSubdivLeafAttach G M).geodesicPackingNum = Fintype.card V - M.card`. -/
theorem geodesicPackingNum_matchingSubdivLeafAttach [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    (matchingSubdivLeafAttach G M).geodesicPackingNum = Fintype.card V - M.card := by
  classical
  refine le_antisymm ?_ (card_sub_le_geodesicPackingNum_matchingSubdivLeafAttach hM)
  rw [matchingSubdivLeafAttach_def]
  let cnt : OneSubdivVertex G → ℕ := Sum.elim (matchingLeafCount M) (fun _ ↦ 0)
  let H := G.oneSubdivision.attachPendants cnt
  obtain ⟨ℱ, hℱcard, hℱ⟩ := H.exists_finset_card_eq_geodesicPackingNum
  dsimp only [H] at hℱcard
  rw [← hℱcard]
  let N : Finset V := Finset.univ \ edgeMatchingVerts M
  let hasN : (Σ x y : OneSubdivVertex G ⊕ Σ x : OneSubdivVertex G, Fin (cnt x),
      H.Walk x y) → Prop :=
    fun p ↦ ∃ u ∈ N, Sum.inl (Sum.inl u) ∈ p.2.2.support
  let ℱ₁ := ℱ.filter hasN
  let ℱ₂ := ℱ.filter fun p ↦ ¬ hasN p
  have hsplit : ℱ.card = ℱ₁.card + ℱ₂.card := (Finset.card_filter_add_card_filter_not hasN).symm
  have hℱ₁_le : ℱ₁.card ≤ N.card := by
    choose f hfN hfmem using fun p (hp : p ∈ ℱ₁) ↦ (Finset.mem_filter.mp hp).2
    let g : {p // p ∈ ℱ₁} ↪ V :=
      ⟨fun p ↦ f p.1 p.2, fun p q heq ↦ Subtype.ext <| by
        have hfeq : f p.1 p.2 = f q.1 q.2 := heq
        by_contra hpq
        exact hℱ.2 (Finset.mem_filter.mp p.2).1 (Finset.mem_filter.mp q.2).1 hpq
          (Sum.inl (Sum.inl (f p.1 p.2))) (hfmem p.1 p.2) (hfeq ▸ hfmem q.1 q.2)⟩
    have hsub : ℱ₁.attach.map g ⊆ N := fun v hv ↦ by
      obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hv
      exact hfN p.1 p.2
    calc ℱ₁.card = (ℱ₁.attach.map g).card := by rw [Finset.card_map, Finset.card_attach]
      _ ≤ N.card := Finset.card_le_card hsub
  have hℱ₂_le : ℱ₂.card ≤ M.card := by
    have hex₂ : ∀ p ∈ ℱ₂, ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ u₁ ∈ edgeMatchingVerts M ∧
        u₂ ∈ edgeMatchingVerts M ∧ Sum.inl (Sum.inl u₁) ∈ p.2.2.support ∧
        Sum.inl (Sum.inl u₂) ∈ p.2.2.support := fun p hp ↦ by
      obtain ⟨hpℱ, hnotN⟩ := Finset.mem_filter.mp hp
      have hpM : ∀ v : V, Sum.inl (Sum.inl v) ∈ p.2.2.support → v ∈ edgeMatchingVerts M :=
        fun v hv ↦ by
          by_contra hnv
          exact hnotN ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnv⟩, hv⟩
      obtain ⟨u₁, u₂, hadj, h₁, h₂⟩ :=
        exists_adj_of_isMaximalGeodesic_subdivLeafAttach hM (hℱ.1 p hpℱ) hpM
      exact ⟨u₁, u₂, hadj.ne, hpM u₁ h₁, hpM u₂ h₂, h₁, h₂⟩
    choose u₁ u₂ hne hu₁M hu₂M hsupp₁ hsupp₂ using hex₂
    let pairVerts : (Σ x y : OneSubdivVertex G ⊕ Σ x : OneSubdivVertex G, Fin (cnt x),
        H.Walk x y) → Finset V :=
      fun p ↦ if hp : p ∈ ℱ₂ then {u₁ p hp, u₂ p hp} else ∅
    have hpair_card : ∀ p ∈ ℱ₂, (pairVerts p).card = 2 := fun p hp ↦ by
      simp only [pairVerts, hp, ↓reduceDIte]
      exact Finset.card_pair (hne p hp)
    have hdisj : (ℱ₂ : Set _).PairwiseDisjoint pairVerts := fun p hp q hq hpq ↦
      Finset.disjoint_left.mpr fun v hvp hvq ↦ by
        simp only [pairVerts, Finset.mem_coe.mp hp, Finset.mem_coe.mp hq, ↓reduceDIte,
          Finset.mem_insert, Finset.mem_singleton] at hvp hvq
        have hp_mem : Sum.inl (Sum.inl v) ∈ p.2.2.support := by
          rcases hvp with rfl | rfl <;> [exact hsupp₁ p hp; exact hsupp₂ p hp]
        have hq_mem : Sum.inl (Sum.inl v) ∈ q.2.2.support := by
          rcases hvq with rfl | rfl <;> [exact hsupp₁ q hq; exact hsupp₂ q hq]
        exact hℱ.2 (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq
          (Sum.inl (Sum.inl v)) hp_mem hq_mem
    have hsub : ℱ₂.biUnion pairVerts ⊆ edgeMatchingVerts M := by
      intro v hv
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
      simp only [pairVerts, hp, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl <;> [exact hu₁M p hp; exact hu₂M p hp]
    have hmul : 2 * ℱ₂.card ≤ (edgeMatchingVerts M).card := by
      calc 2 * ℱ₂.card = ∑ p ∈ ℱ₂, (pairVerts p).card := by
            rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = (ℱ₂.biUnion pairVerts).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (edgeMatchingVerts M).card := Finset.card_le_card hsub
    have hcardVM := hM.card_edgeMatchingVerts
    omega
  have hcardVM := hM.card_edgeMatchingVerts
  have h2Mle := hM.two_mul_card_le_card
  have hNcard : N.card = Fintype.card V - 2 * M.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardVM]
  omega

/-- If a matching `M` of a finite simple graph `G` admits an independent transversal `M'` of its
edges (`M' ⊆ edgeMatchingVerts M`, `(e.toFinset ∩ M').card = 1` for all `e ∈ M`, and `M'`
independent in `G`), then
`(matchingSubdivLeafAttach G M).geodesicTransversalNum = Fintype.card V - M.card`. -/
theorem geodesicTransversalNum_matchingSubdivLeafAttach [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    {M' : Finset V} (hsub : M' ⊆ edgeMatchingVerts M)
    (huniq : ∀ e ∈ M, (e.toFinset ∩ M').card = 1) (hind : G.IsIndepSet (M' : Set V)) :
    (matchingSubdivLeafAttach G M).geodesicTransversalNum = Fintype.card V - M.card := by
  classical
  refine le_antisymm ?_ ?_
  · let cnt : OneSubdivVertex G → ℕ := Sum.elim (matchingLeafCount M) (fun _ ↦ 0)
    let S : Finset (OneSubdivVertex G ⊕ Σ x : OneSubdivVertex G, Fin (cnt x)) :=
      (Finset.univ \ M').image (fun v ↦ Sum.inl (Sum.inl v))
    have hScoe : (S : Set (OneSubdivVertex G ⊕ Σ x : OneSubdivVertex G, Fin (cnt x))) =
        (fun v ↦ Sum.inl (Sum.inl v)) '' ((Finset.univ \ M' : Finset V) : Set V) := by
      simp [S]
    have hS : (matchingSubdivLeafAttach G M).IsGeodesicTransversal
        (S : Set (OneSubdivVertex G ⊕ Σ x : OneSubdivVertex G, Fin (cnt x))) :=
      hScoe ▸ isGeodesicTransversal_matchingSubdivLeafAttach_of_isIndepSet hM hsub hind
    calc (matchingSubdivLeafAttach G M).geodesicTransversalNum ≤ S.card :=
          geodesicTransversalNum_le_of_isGeodesicTransversal hS
      _ ≤ (Finset.univ \ M').card := Finset.card_image_le
      _ = Fintype.card V - M'.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      _ = Fintype.card V - M.card := by rw [card_eq_of_forall_card_inter_eq_one hM hsub huniq]
  · exact (geodesicPackingNum_matchingSubdivLeafAttach hM).symm.trans_le
      (geodesicPackingNum_le_geodesicTransversalNum _)

/-- Whenever `∀ v, G.degree v + matchingLeafCount M v ≠ 2`, smoothing all degree-`2` vertices of
`matchingSubdivLeafAttach G M` preserves `geodesicPackingNum`. -/
theorem geodesicPackingNum_matchingSubdivLeafAttach_eq_smoothDegTwo [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hdeg : ∀ v : V, G.degree v + matchingLeafCount M v ≠ 2) :
    (matchingSubdivLeafAttach G M).geodesicPackingNum =
      ((matchingSubdivLeafAttach G M).smoothDegTwo).geodesicPackingNum := by
  have heq :=
    (smoothDegTwoAttachPendantsOneSubdivisionIso G (matchingLeafCount M) hdeg).geodesicPackingNum_eq
  change ((matchingSubdivLeafAttach G M).smoothDegTwo).geodesicPackingNum =
      (matchingLeafAttach G M).geodesicPackingNum at heq
  rw [geodesicPackingNum_matchingSubdivLeafAttach hM, heq, prp_gpackGM_gpack hM]

/-- Under the hypotheses of `geodesicTransversalNum_matchingSubdivLeafAttach` together with
`∀ v, G.degree v + matchingLeafCount M v ≠ 2`, smoothing all degree-`2` vertices of
`matchingSubdivLeafAttach G M` preserves `geodesicTransversalNum`. -/
theorem geodesicTransversalNum_matchingSubdivLeafAttach_eq_smoothDegTwo [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hdeg : ∀ v : V, G.degree v + matchingLeafCount M v ≠ 2) {M' : Finset V}
    (hsub : M' ⊆ edgeMatchingVerts M) (huniq : ∀ e ∈ M, (e.toFinset ∩ M').card = 1)
    (hind : G.IsIndepSet (M' : Set V)) :
    (matchingSubdivLeafAttach G M).geodesicTransversalNum =
      ((matchingSubdivLeafAttach G M).smoothDegTwo).geodesicTransversalNum := by
  have heq := (smoothDegTwoAttachPendantsOneSubdivisionIso G
    (matchingLeafCount M) hdeg).geodesicTransversalNum_eq
  change ((matchingSubdivLeafAttach G M).smoothDegTwo).geodesicTransversalNum =
      (matchingLeafAttach G M).geodesicTransversalNum at heq
  rw [geodesicTransversalNum_matchingSubdivLeafAttach hM hsub huniq hind, heq,
    prp_gpackGM_gt hM hsub huniq hind]

end SubdivMatchingLeafAttach

/-! ### 2. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `matchingSubdivLeafAttach (cycleGraph 4) {s(0, 1)}`: both `gpack` and
`gt` equal `3`, matching `matchingLeafAttach (cycleGraph 4) {s(0, 1)}`. -/
theorem matchingSubdivLeafAttach_cycleGraph_four_witness :
    (matchingSubdivLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).geodesicPackingNum = 3 ∧
      (matchingSubdivLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).geodesicTransversalNum = 3 ∧
      (matchingSubdivLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).geodesicPackingNum =
        (matchingSubdivLeafAttach (cycleGraph 4)
          {s((0 : Fin 4), 1)}).smoothDegTwo.geodesicPackingNum ∧
      (matchingSubdivLeafAttach (cycleGraph 4) {s((0 : Fin 4), 1)}).geodesicTransversalNum =
        (matchingSubdivLeafAttach (cycleGraph 4)
          {s((0 : Fin 4), 1)}).smoothDegTwo.geodesicTransversalNum := by
  let M : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 1)}
  have hM : (cycleGraph 4).IsMatchingSet (M : Set (Sym2 (Fin 4))) := by
    rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, by simp [M]⟩
    have heq : e = s((0 : Fin 4), 1) := by simpa [M] using he
    exact heq ▸ (cycleGraph 4).mem_edgeSet.mpr (by decide)
  let M' : Finset (Fin 4) := {0}
  have hsub : M' ⊆ edgeMatchingVerts M := fun v hv ↦ by
    rw [Finset.mem_singleton.mp hv]
    exact mem_edgeMatchingVerts_iff.mpr ⟨s(0, 1), Finset.mem_singleton_self _, by simp⟩
  have huniq : ∀ e ∈ M, (e.toFinset ∩ M').card = 1 := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]; decide
  have hind : (cycleGraph 4).IsIndepSet (M' : Set (Fin 4)) := fun a ha b hb hab ↦
    (hab ((by simpa [M'] using ha : a = 0).trans (by simpa [M'] using hb : b = 0).symm)).elim
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v + matchingLeafCount M v ≠ 2 := fun v ↦ by
    fin_cases v <;> decide
  have hgpack : (matchingSubdivLeafAttach (cycleGraph 4) M).geodesicPackingNum = 3 := by
    rw [geodesicPackingNum_matchingSubdivLeafAttach hM, Fintype.card_fin]; rfl
  have hgt : (matchingSubdivLeafAttach (cycleGraph 4) M).geodesicTransversalNum = 3 := by
    rw [geodesicTransversalNum_matchingSubdivLeafAttach hM hsub huniq hind, Fintype.card_fin]; rfl
  exact ⟨hgpack, hgt, geodesicPackingNum_matchingSubdivLeafAttach_eq_smoothDegTwo hM hdeg,
    geodesicTransversalNum_matchingSubdivLeafAttach_eq_smoothDegTwo hM hdeg hsub huniq hind⟩

/-- Non-vacuity witness on `matchingSubdivLeafAttach (cycleGraph 6) ∅`: empty matching yields
`gpack = 6 = gt` (modelling the `1`-layer hexagonal silicate sheet). -/
theorem matchingSubdivLeafAttach_cycleGraph_six_witness :
    (matchingSubdivLeafAttach (cycleGraph 6) ∅).geodesicPackingNum = 6 ∧
      (matchingSubdivLeafAttach (cycleGraph 6) ∅).geodesicTransversalNum = 6 ∧
      (matchingSubdivLeafAttach (cycleGraph 6) ∅).geodesicPackingNum =
        (matchingSubdivLeafAttach (cycleGraph 6) ∅).geodesicTransversalNum := by
  have hM : (cycleGraph 6).IsMatchingSet ((∅ : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) := by
    rw [isMatchingSet_iff]; simp
  have hsub : (∅ : Finset (Fin 6)) ⊆ edgeMatchingVerts (∅ : Finset (Sym2 (Fin 6))) :=
    Finset.empty_subset _
  have huniq : ∀ e ∈ (∅ : Finset (Sym2 (Fin 6))), (e.toFinset ∩ (∅ : Finset (Fin 6))).card = 1 :=
    fun _ he ↦ absurd he (Finset.notMem_empty _)
  have hind : (cycleGraph 6).IsIndepSet ((∅ : Finset (Fin 6)) : Set (Fin 6)) := fun _ ha ↦ by
    simp at ha
  have hgpack : (matchingSubdivLeafAttach (cycleGraph 6) ∅).geodesicPackingNum = 6 := by
    rw [geodesicPackingNum_matchingSubdivLeafAttach hM, Fintype.card_fin]; rfl
  have hgt : (matchingSubdivLeafAttach (cycleGraph 6) ∅).geodesicTransversalNum = 6 := by
    rw [geodesicTransversalNum_matchingSubdivLeafAttach hM hsub huniq hind, Fintype.card_fin]; rfl
  exact ⟨hgpack, hgt, hgpack.trans hgt.symm⟩

end Witnesses

end Papers.arxiv_2109_09372
