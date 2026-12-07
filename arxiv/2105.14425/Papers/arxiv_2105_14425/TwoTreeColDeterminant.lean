module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.SymanzikUnimodularity

import PaperLib.Combinatorics.Graph.Tree
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Augmented-Graph 2-Tree Column Determinant Identity

Combinatorial graph-augmentation proof evaluating the squared determinant of an `(m + 1) × (m + 1)`
reduced-incidence matrix augmented by a column of external momenta `q` as the squared 2-tree
momentum sum (`arXiv:2105.14425v2`, Section 2).

## Main declarations

- `Papers.arxiv_2105_14425.snocCastSucc`, `Papers.arxiv_2105_14425.snocCastSucc_def`,
  `Papers.arxiv_2105_14425.snocCastSucc_castSucc`,
  `Papers.arxiv_2105_14425.snocCastSucc_last`,
  `Papers.arxiv_2105_14425.snocCastSucc_injective`,
  `Papers.arxiv_2105_14425.image_snocCastSucc`
- `Papers.arxiv_2105_14425.det_twoTree_col_sq`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 2 (``): auxiliary determinant evaluation used in proving
  `` = `` for `V(q; u)`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators Graph

namespace Papers.arxiv_2105_14425

section TwoTreeColumn

private lemma det_updateCol_sum_linear {m : ℕ} {ι : Type*} (A : Matrix (Fin m) (Fin m) ℝ)
    (j₀ : Fin m) (s : Finset ι) (c : ι → ℝ) (b : ι → Fin m → ℝ) :
    (A.updateCol j₀ (∑ i ∈ s, c i • b i)).det =
      ∑ i ∈ s, c i * (A.updateCol j₀ (b i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [← Matrix.det_transpose, ← Matrix.updateRow_transpose]
    exact Matrix.det_eq_zero_of_row_eq_zero j₀ fun k ↦ by simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, ← Matrix.det_transpose, ← Matrix.updateRow_transpose,
      Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_transpose,
      Matrix.det_transpose, Matrix.updateRow_transpose, Matrix.det_transpose, ih,
      Finset.sum_insert ha]

private def augmentGraph {m I : ℕ} (G : DirectedMultigraph (Fin (m + 2)) (Fin I))
    (v : Fin (m + 1)) : DirectedMultigraph (Fin (m + 2)) (Fin (I + 1)) where
  src := Fin.lastCases v.castSucc G.src
  tgt := Fin.lastCases (Fin.last (m + 1)) G.tgt

@[simp]
private lemma augmentGraph_src_castSucc {m I : ℕ}
    (G : DirectedMultigraph (Fin (m + 2)) (Fin I)) (v : Fin (m + 1)) (i : Fin I) :
    (augmentGraph G v).src i.castSucc = G.src i := by
  simp [augmentGraph]

@[simp]
private lemma augmentGraph_tgt_castSucc {m I : ℕ}
    (G : DirectedMultigraph (Fin (m + 2)) (Fin I)) (v : Fin (m + 1)) (i : Fin I) :
    (augmentGraph G v).tgt i.castSucc = G.tgt i := by
  simp [augmentGraph]

private noncomputable def restrictGraphDeleteLastIso {m I : ℕ}
    (G : DirectedMultigraph (Fin (m + 2)) (Fin I)) (K : Finset (Fin I))
    (v : Fin (m + 1)) :
    Graph.Iso (G.restrictGraph K)
      (((augmentGraph G v).restrictGraph
        (insert (Fin.last I) (K.image Fin.castSucc))).deleteEdges {Fin.last I}) :=
  let S : Finset (Fin (I + 1)) := insert (Fin.last I) (K.image Fin.castSucc)
  let H : Graph (Fin (m + 2)) (Fin I) := G.restrictGraph K
  let Hv : Graph (Fin (m + 2)) (Fin (I + 1)) := (augmentGraph G v).restrictGraph S
  let vEquiv : V(H) ≃ V(Hv.deleteEdges {Fin.last I}) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eEquiv : E(H) ≃ E(Hv.deleteEdges {Fin.last I}) :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by
        rw [DirectedMultigraph.restrictGraph_edgeSet, Finset.mem_coe] at hi
        rw [Graph.edgeSet_deleteEdges, Set.mem_sdiff, DirectedMultigraph.restrictGraph_edgeSet,
          Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi),
          Fin.castSucc_ne_last i⟩⟩
      invFun := fun ⟨j, hj⟩ ↦ by
        rw [Graph.edgeSet_deleteEdges, Set.mem_sdiff, DirectedMultigraph.restrictGraph_edgeSet,
          Finset.mem_coe, Set.mem_singleton_iff] at hj
        refine ⟨Classical.choose (Fin.exists_castSucc_eq.mpr hj.2), ?_⟩
        have hi : (Classical.choose (Fin.exists_castSucc_eq.mpr hj.2)).castSucc = j :=
          Classical.choose_spec (Fin.exists_castSucc_eq.mpr hj.2)
        rw [DirectedMultigraph.restrictGraph_edgeSet, Finset.mem_coe]
        rcases Finset.mem_insert.mp hj.1 with hlast | hjK
        · exact absurd hlast hj.2
        · obtain ⟨i', hi', hii'⟩ := Finset.mem_image.mp hjK
          exact (Fin.castSucc_inj.mp (hi.trans hii'.symm)) ▸ hi'
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.castSucc_inj.mp
        (Classical.choose_spec (Fin.exists_castSucc_eq.mpr (Fin.castSucc_ne_last i))))
      right_inv := fun ⟨j, hj⟩ ↦ by
        rw [Graph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hj
        exact Subtype.ext (Classical.choose_spec (Fin.exists_castSucc_eq.mpr hj.2)) }
  { vertexEquiv := vEquiv
    edgeEquiv := eEquiv
    map_isLink_iff := fun ⟨i, hi⟩ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      have he : (eEquiv ⟨i, hi⟩ : Fin (I + 1)) = i.castSucc := rfl
      have hvx : (vEquiv ⟨x, hx⟩ : Fin (m + 2)) = x := rfl
      have hvy : (vEquiv ⟨y, hy⟩ : Fin (m + 2)) = y := rfl
      rw [he, hvx, hvy]
      rw [DirectedMultigraph.restrictGraph_edgeSet, Finset.mem_coe] at hi
      rw [Graph.deleteEdges_isLink, DirectedMultigraph.restrictGraph_isLink,
        DirectedMultigraph.restrictGraph_isLink]
      simp only [Set.mem_singleton_iff, augmentGraph_src_castSucc, augmentGraph_tgt_castSucc]
      have hne : i.castSucc ≠ Fin.last I := Fin.castSucc_ne_last i
      exact ⟨fun ⟨⟨_, hxy⟩, _⟩ ↦ ⟨hi, hxy⟩,
        fun ⟨_, hxy⟩ ↦ ⟨⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), hxy⟩, hne⟩⟩ }

private lemma augmentGraph_isTree_iff {m I : ℕ}
    (G : DirectedMultigraph (Fin (m + 2)) (Fin I)) (K : Finset (Fin I))
    (hK : K.card = m) (v : Fin (m + 1)) :
    ((augmentGraph G v).restrictGraph
        (insert (Fin.last I) (K.image Fin.castSucc))).IsTree ↔
      K ∈ twoTreeFinset G ∧ v ∈ twoTreeComponent G K := by
  classical
  let S : Finset (Fin (I + 1)) := insert (Fin.last I) (K.image Fin.castSucc)
  let H : Graph (Fin (m + 2)) (Fin I) := G.restrictGraph K
  let Hv : Graph (Fin (m + 2)) (Fin (I + 1)) := (augmentGraph G v).restrictGraph S
  have hlast_not : Fin.last I ∉ K.image Fin.castSucc := by
    simp [Fin.castSucc_ne_last]
  have hScard : S.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hlast_not,
      Finset.card_image_of_injective K (Fin.castSucc_injective I), hK]
  have hVfin : Finite V(Hv) := Set.finite_univ
  have hEfin : Finite E(Hv) := by
    rw [DirectedMultigraph.restrictGraph_edgeSet]
    exact Finset.finite_toSet S
  have hVHfin : Finite V(H) := Set.finite_univ
  have hEHfin : Finite E(H) := by
    rw [DirectedMultigraph.restrictGraph_edgeSet]
    exact Finset.finite_toSet K
  let isoDel := restrictGraphDeleteLastIso G K v
  constructor
  · intro hHv
    have hDelF : (Hv.deleteEdges {Fin.last I}).IsForest :=
      hHv.isForest.anti Graph.deleteEdges_le
    have hHF : H.IsForest := isoDel.isForest_iff.mp hDelF
    have hHcard : H.componentCount = 2 := by
      have hid := hHF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
      have hV : V(H).ncard = m + 2 := by
        rw [DirectedMultigraph.restrictGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
      have hE : E(H).ncard = m := by
        rw [DirectedMultigraph.restrictGraph_edgeSet, Set.ncard_coe_finset, hK]
      omega
    refine ⟨(mem_twoTreeFinset G K).mpr ⟨hHF, hHcard⟩, (mem_twoTreeComponent G K v).mpr ?_⟩
    intro hreach
    have hreachDel : (Hv.deleteEdges {Fin.last I}).Reachable v.castSucc (Fin.last (m + 1)) :=
      (isoDel.reachable_iff ⟨v.castSucc, Set.mem_univ _⟩ ⟨Fin.last (m + 1), Set.mem_univ _⟩).mpr
        hreach
    have hlink : Hv.IsLink (Fin.last I) v.castSucc (Fin.last (m + 1)) :=
      (DirectedMultigraph.restrictGraph_isLink (augmentGraph G v) S (Fin.last I) _ _).mpr
        ⟨Finset.mem_insert_self _ _, Or.inl ⟨by simp [augmentGraph], by simp [augmentGraph]⟩⟩
    have hbr : Hv.IsBridge (Fin.last I) :=
      hHv.isForest.isBridge ((DirectedMultigraph.restrictGraph_edgeSet (augmentGraph G v) S).symm ▸
        Finset.mem_insert_self _ _)
    exact (hlink.isBridge_iff_not_reachable_deleteEdges.mp hbr) hreachDel
  · intro ⟨hK2, hv2⟩
    have hHF : H.IsForest := ((mem_twoTreeFinset G K).mp hK2).1
    have hHC : H.componentCount = 2 := ((mem_twoTreeFinset G K).mp hK2).2
    have hnreach : ¬ H.Reachable v.castSucc (Fin.last (m + 1)) :=
      (mem_twoTreeComponent G K v).mp hv2
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨Graph.connected_iff_forall_reachable.mpr ⟨⟨Fin.last (m + 1), Set.mem_univ _⟩,
      fun x y _ _ ↦ ?_⟩, ?_⟩
    · have hcardC : Nat.card H.toSimpleGraph.ConnectedComponent = 2 := by
        rw [← Graph.componentCount_eq_natCard_toSimpleGraph, hHC]
      let _ : Finite H.toSimpleGraph.ConnectedComponent :=
        Nat.finite_of_card_ne_zero (by omega)
      let _ : Fintype H.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
      have hfc : Fintype.card H.toSimpleGraph.ConnectedComponent = 2 := by
        rwa [← Nat.card_eq_fintype_card]
      let c₀ := H.toSimpleGraph.connectedComponentMk ⟨Fin.last (m + 1), Set.mem_univ _⟩
      let c₁ := H.toSimpleGraph.connectedComponentMk ⟨v.castSucc, Set.mem_univ _⟩
      have hc10 : c₁ ≠ c₀ := fun h ↦
        hnreach (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp h)
      have hunivC : ({c₀, c₁} : Finset H.toSimpleGraph.ConnectedComponent) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp [hc10.symm, hfc])
      have hlink : Hv.IsLink (Fin.last I) v.castSucc (Fin.last (m + 1)) :=
        (DirectedMultigraph.restrictGraph_isLink (augmentGraph G v) S (Fin.last I) _ _).mpr
          ⟨Finset.mem_insert_self _ _, Or.inl ⟨by simp [augmentGraph], by simp [augmentGraph]⟩⟩
      have hv_eq : ∀ u : V(H), (isoDel.vertexEquiv u : Fin (m + 2)) = u.1 := fun _ ↦ rfl
      have hreach_last : ∀ z : Fin (m + 2), Hv.Reachable z (Fin.last (m + 1)) := by
        intro z
        have hzmem : H.toSimpleGraph.connectedComponentMk ⟨z, Set.mem_univ _⟩ ∈
            ({c₀, c₁} : Finset H.toSimpleGraph.ConnectedComponent) :=
          hunivC ▸ Finset.mem_univ _
        rcases Finset.mem_insert.mp hzmem with hz0 | hz1
        · have hzH : H.Reachable z (Fin.last (m + 1)) :=
            Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp hz0
          have hzDel := (isoDel.reachable_iff ⟨z, Set.mem_univ _⟩
            ⟨Fin.last (m + 1), Set.mem_univ _⟩).mpr hzH
          rw [hv_eq, hv_eq] at hzDel
          exact hzDel.mono Graph.deleteEdges_le
        · have hz1' : H.toSimpleGraph.connectedComponentMk ⟨z, Set.mem_univ _⟩ = c₁ :=
            Finset.mem_singleton.mp hz1
          have hzH : H.Reachable z v.castSucc :=
            Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp hz1'
          have hzDel := (isoDel.reachable_iff ⟨z, Set.mem_univ _⟩
            ⟨v.castSucc, Set.mem_univ _⟩).mpr hzH
          rw [hv_eq, hv_eq] at hzDel
          exact (hzDel.mono Graph.deleteEdges_le).trans hlink.reachable
      exact (hreach_last x).trans (hreach_last y).symm
    · rw [DirectedMultigraph.restrictGraph_vertexSet, Set.ncard_univ, Nat.card_fin,
        DirectedMultigraph.restrictGraph_edgeSet, Set.ncard_coe_finset, hScard]

private lemma twoTreeComponent_reach {m I : ℕ}
    (G : DirectedMultigraph (Fin (m + 2)) (Fin I)) {K : Finset (Fin I)}
    (hK : K ∈ twoTreeFinset G) {v₁ v₂ : Fin (m + 1)}
    (hv₁ : v₁ ∈ twoTreeComponent G K) (hv₂ : v₂ ∈ twoTreeComponent G K) :
    (G.restrictGraph K).Reachable v₁.castSucc v₂.castSucc := by
  classical
  let H : Graph (Fin (m + 2)) (Fin I) := G.restrictGraph K
  have hHC : H.componentCount = 2 := ((mem_twoTreeFinset G K).mp hK).2
  have hn₁ : ¬ H.Reachable v₁.castSucc (Fin.last (m + 1)) :=
    (mem_twoTreeComponent G K v₁).mp hv₁
  have hn₂ : ¬ H.Reachable v₂.castSucc (Fin.last (m + 1)) :=
    (mem_twoTreeComponent G K v₂).mp hv₂
  have hcardC : Nat.card H.toSimpleGraph.ConnectedComponent = 2 := by
    rw [← Graph.componentCount_eq_natCard_toSimpleGraph, hHC]
  let _ : Finite H.toSimpleGraph.ConnectedComponent := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  have hfc : Fintype.card H.toSimpleGraph.ConnectedComponent = 2 := by
    rwa [← Nat.card_eq_fintype_card]
  let c₀ := H.toSimpleGraph.connectedComponentMk ⟨Fin.last (m + 1), Set.mem_univ _⟩
  let c₁ := H.toSimpleGraph.connectedComponentMk ⟨v₁.castSucc, Set.mem_univ _⟩
  have hc10 : c₁ ≠ c₀ := fun h ↦
    hn₁ (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp h)
  have hunivC : ({c₀, c₁} : Finset H.toSimpleGraph.ConnectedComponent) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hc10.symm, hfc])
  have h2mem : H.toSimpleGraph.connectedComponentMk ⟨v₂.castSucc, Set.mem_univ _⟩ ∈
      ({c₀, c₁} : Finset H.toSimpleGraph.ConnectedComponent) :=
    hunivC ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp h2mem with h20 | h21
  · exact absurd (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp h20) hn₂
  · exact (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp (Finset.mem_singleton.mp h21)).symm

/-- Appends the synthetic bridge edge `Fin.last I` to an edge embedding `Fin.castSucc ∘ fK`. -/
def snocCastSucc {m I : ℕ} (fK : Fin m → Fin I) : Fin (m + 1) → Fin (I + 1) :=
  Fin.snoc (fun j ↦ (fK j).castSucc) (Fin.last I)

/-- Definitional expansion of `Papers.arxiv_2105_14425.snocCastSucc`. -/
theorem snocCastSucc_def {m I : ℕ} (fK : Fin m → Fin I) :
    snocCastSucc fK = Fin.snoc (fun j ↦ (fK j).castSucc) (Fin.last I) := by rfl

@[simp, grind =]
theorem snocCastSucc_castSucc {m I : ℕ} (fK : Fin m → Fin I) (j : Fin m) :
    snocCastSucc fK j.castSucc = (fK j).castSucc := by
  simp [snocCastSucc]

@[simp, grind =]
theorem snocCastSucc_last {m I : ℕ} (fK : Fin m → Fin I) :
    snocCastSucc fK (Fin.last m) = Fin.last I := by
  simp [snocCastSucc]

/-- Injectivity of `snocCastSucc fK` from injectivity of `fK`. -/
theorem snocCastSucc_injective {m I : ℕ} {fK : Fin m → Fin I}
    (hfK : Function.Injective fK) : Function.Injective (snocCastSucc fK) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun ja ↦ ?_) a <;> refine Fin.lastCases ?_ (fun jb ↦ ?_) b
  · intro _; rfl
  · intro h
    simp only [snocCastSucc_last, snocCastSucc_castSucc] at h
    exact absurd h.symm (Fin.castSucc_ne_last _)
  · intro h
    simp only [snocCastSucc_castSucc, snocCastSucc_last] at h
    exact absurd h (Fin.castSucc_ne_last _)
  · intro h
    simp only [snocCastSucc_castSucc, Fin.castSucc_inj] at h
    exact congrArg Fin.castSucc (hfK h)

/-- Image of `Fin.univ` under `snocCastSucc fK` equals `insert (Fin.last I) (K.image Fin.castSucc)`
when `Finset.univ.image fK = K`. -/
theorem image_snocCastSucc {m I : ℕ} {fK : Fin m → Fin I} {K : Finset (Fin I)}
    (hfK_img : Finset.univ.image fK = K) :
    Finset.univ.image (snocCastSucc fK) = insert (Fin.last I) (K.image Fin.castSucc) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨a, rfl⟩
    refine Fin.lastCases (Or.inl (snocCastSucc_last fK))
      (fun j ↦ Or.inr ⟨fK j, ?_, (snocCastSucc_castSucc fK j).symm⟩) a
    exact hfK_img ▸ Finset.mem_image_of_mem fK (Finset.mem_univ j)
  · rintro (rfl | ⟨i, hiK, rfl⟩)
    · exact ⟨Fin.last m, snocCastSucc_last fK⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hfK_img ▸ hiK)
      exact ⟨j.castSucc, snocCastSucc_castSucc fK j⟩

/-- Squared determinant of the `m × m` reduced-incidence submatrix indexed by `fK` augmented with
last column `q`: equals `twoTreeMomentum G K q ^ 2` when `K ∈ twoTreeFinset G`, and `0`
otherwise. -/
theorem det_twoTree_col_sq {m I : ℕ} (G : DirectedMultigraph (Fin (m + 2)) (Fin I))
    (K : Finset (Fin I)) (hK : K.card = m) (fK : Fin m → Fin I)
    (hfK_inj : Function.Injective fK) (hfK_img : Finset.univ.image fK = K)
    (q : Fin (m + 1) → ℝ) :
    (Matrix.of fun (u : Fin (m + 1)) (k : Fin (m + 1)) ↦
        Fin.lastCases (q u) (fun j ↦ reducedIncidence G u (fK j)) k).det ^ 2 =
      @ite ℝ (K ∈ twoTreeFinset G) (Classical.propDecidable _)
        (twoTreeMomentum G K q ^ 2) 0 := by
  classical
  let colMat : (Fin (m + 1) → ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun z ↦
    Matrix.of fun u k ↦ Fin.lastCases (z u) (fun j ↦ reducedIncidence G u (fK j)) k
  change (colMat q).det ^ 2 = _
  have hcol_upd : ∀ z : Fin (m + 1) → ℝ,
      colMat z = (colMat 0).updateCol (Fin.last m) z := by
    intro z
    ext u k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [colMat]
    · simp [colMat, Fin.castSucc_ne_last]
  have hq_exp : q = ∑ v : Fin (m + 1), q v • Pi.single v (1 : ℝ) := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply]
  have hdet_lin :
      (colMat q).det = ∑ v : Fin (m + 1), q v * (colMat (Pi.single v (1 : ℝ))).det := by
    rw [hcol_upd q]
    conv_lhs => rw [hq_exp]
    rw [det_updateCol_sum_linear]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← hcol_upd (Pi.single v (1 : ℝ))]
  let e : Fin (m + 1) → Fin (I + 1) := snocCastSucc fK
  have he_inj : Function.Injective e := snocCastSucc_injective hfK_inj
  have he_img : Finset.univ.image e = insert (Fin.last I) (K.image Fin.castSucc) :=
    image_snocCastSucc hfK_img
  have hbasis_sq : ∀ v : Fin (m + 1),
      (colMat (Pi.single v (1 : ℝ))).det ^ 2 =
        @ite ℝ (K ∈ twoTreeFinset G ∧ v ∈ twoTreeComponent G K)
          (Classical.propDecidable _) 1 0 := by
    intro v
    have hsub : colMat (Pi.single v (1 : ℝ)) =
        (reducedIncidence (augmentGraph G v)).submatrix id e := by
      ext u k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [colMat, e, reducedIncidence_apply, incidenceMatrix_apply, augmentGraph,
          Pi.single_apply, Fin.castSucc_inj, (Fin.castSucc_ne_last u).symm, eq_comm]
      · simp [colMat, e, reducedIncidence_apply, incidenceMatrix_apply, augmentGraph]
    rw [hsub, det_submatrix_reducedIncidence_sq, he_img]
    have hiff := augmentGraph_isTree_iff G K hK v
    by_cases hcond : K ∈ twoTreeFinset G ∧ v ∈ twoTreeComponent G K
    · have h1 : Function.Injective e ∧
          ((augmentGraph G v).restrictGraph (insert (Fin.last I) (K.image Fin.castSucc))).IsTree :=
        ⟨he_inj, hiff.mpr hcond⟩
      have h1' : (Function.Injective e ∧
          ((augmentGraph G v).restrictGraph
            (insert (Fin.last I) (K.image Fin.castSucc))).IsTree) ↔ True :=
        iff_true_intro h1
      have hcond' : (K ∈ twoTreeFinset G ∧ v ∈ twoTreeComponent G K) ↔ True :=
        iff_true_intro hcond
      simp only [h1', ↓reduceIte, hcond']
    · have h0 : ¬ (Function.Injective e ∧
          ((augmentGraph G v).restrictGraph (insert (Fin.last I) (K.image Fin.castSucc))).IsTree) :=
        fun ⟨_, hT⟩ ↦ hcond (hiff.mp hT)
      have hcond' : (K ∈ twoTreeFinset G ∧ v ∈ twoTreeComponent G K) ↔ False :=
        iff_false_intro hcond
      simp only [h0, ↓reduceIte, hcond']
  by_cases hK2 : K ∈ twoTreeFinset G
  · simp only [hK2, ↓reduceIte]
    by_cases hne : (twoTreeComponent G K).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hsame : ∀ v ∈ twoTreeComponent G K,
          (colMat (Pi.single v (1 : ℝ))).det = (colMat (Pi.single v₀ (1 : ℝ))).det := by
        intro v hv
        obtain ⟨w, -⟩ := (twoTreeComponent_reach G hK2 hv₀ hv).exists_isPath
        let c : Fin m → ℝ := fun j ↦ (walkFlow w (fK j) : ℝ)
        have hsum_col :
            (∑ j : Fin m, c j • (colMat (Pi.single v₀ (1 : ℝ)))ᵀ j.castSucc) =
              Pi.single v₀ (1 : ℝ) - Pi.single v (1 : ℝ) := by
          ext u
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.transpose_apply, colMat,
            Matrix.of_apply, Fin.lastCases_castSucc, smul_eq_mul, Pi.sub_apply,
            reducedIncidence_apply, c]
          have hsum_K :
              (∑ j : Fin m, (walkFlow w (fK j) : ℝ) * (incidenceMatrix G u.castSucc (fK j) : ℝ)) =
                ∑ x ∈ K, (walkFlow w x : ℝ) * (incidenceMatrix G u.castSucc x : ℝ) := by
            simpa [hfK_img] using (Finset.sum_image (f := fun x ↦ (walkFlow w x : ℝ) *
              (incidenceMatrix G u.castSucc x : ℝ)) (g := fK) (s := Finset.univ)
              (fun a _ b _ h ↦ hfK_inj h)).symm
          have hflow : (∑ x ∈ K, walkFlow w x * incidenceMatrix G u.castSucc x) =
              (if v₀.castSucc = u.castSucc then (1 : ℤ) else 0) -
                (if v.castSucc = u.castSucc then 1 else 0) :=
            sum_walkFlow_mul_incidence w u.castSucc
          have hflowR : (∑ x ∈ K, (walkFlow w x : ℝ) * (incidenceMatrix G u.castSucc x : ℝ)) =
              (if v₀ = u then (1 : ℝ) else 0) - (if v = u then 1 else 0) := by
            have hcast := congrArg (Int.cast : ℤ → ℝ) hflow
            push_cast at hcast
            simpa [Fin.castSucc_inj] using hcast
          rw [hsum_K, hflowR]
          simp [Pi.single_apply, eq_comm]
        have hupd_eq :
            (colMat (Pi.single v (1 : ℝ)))ᵀ =
              (colMat (Pi.single v₀ (1 : ℝ)))ᵀ.updateRow (Fin.last m)
                ((colMat (Pi.single v₀ (1 : ℝ)))ᵀ (Fin.last m) -
                  ∑ j : Fin m, c j • (colMat (Pi.single v₀ (1 : ℝ)))ᵀ j.castSucc) := by
          ext k u
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · have hu_eq := congrFun hsum_col u
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply] at hu_eq
            have hL1 :
                (colMat (Pi.single v (1 : ℝ)))ᵀ (Fin.last m) u =
                  (Pi.single v 1 : Fin (m + 1) → ℝ) u := by
              simp [colMat]
            have hL0 :
                (colMat (Pi.single v₀ (1 : ℝ)))ᵀ (Fin.last m) u =
                  (Pi.single v₀ 1 : Fin (m + 1) → ℝ) u := by
              simp [colMat]
            simp only [Matrix.updateRow_self, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
            rw [hL1, hL0, hu_eq, sub_sub_cancel]
          · simp [Fin.castSucc_ne_last, colMat, Function.swap]
        rw [← Matrix.det_transpose (colMat (Pi.single v (1 : ℝ))),
          ← Matrix.det_transpose (colMat (Pi.single v₀ (1 : ℝ))), hupd_eq]
        have hadd_sum :
            ∀ s : Finset (Fin m),
              ((colMat (Pi.single v₀ (1 : ℝ)))ᵀ.updateRow (Fin.last m)
                ((colMat (Pi.single v₀ (1 : ℝ)))ᵀ (Fin.last m) -
                  ∑ j ∈ s, c j • (colMat (Pi.single v₀ (1 : ℝ)))ᵀ j.castSucc)).det =
                (colMat (Pi.single v₀ (1 : ℝ)))ᵀ.det := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert j t hj iht =>
            rw [Finset.sum_insert hj, add_comm (c j • _), sub_add_eq_sub_sub, sub_eq_add_neg,
              ← neg_smul, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
            have hzero :
                ((colMat (Pi.single v₀ (1 : ℝ)))ᵀ.updateRow (Fin.last m)
                  ((colMat (Pi.single v₀ (1 : ℝ)))ᵀ j.castSucc)).det = 0 := by
              have hrow :
                  (((colMat (Pi.single v₀ (1 : ℝ)))ᵀ.updateRow (Fin.last m)
                    ((colMat (Pi.single v₀ (1 : ℝ)))ᵀ j.castSucc)) (Fin.last m)) =
                  (((colMat (Pi.single v₀ (1 : ℝ)))ᵀ.updateRow (Fin.last m)
                    ((colMat (Pi.single v₀ (1 : ℝ)))ᵀ j.castSucc)) j.castSucc) := by
                ext u
                simp [Fin.castSucc_ne_last]
              exact Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last j).symm hrow
            rw [hzero, mul_zero, add_zero, iht]
        exact hadd_sum Finset.univ
      have hzero_out : ∀ v : Fin (m + 1), v ∉ twoTreeComponent G K →
          (colMat (Pi.single v (1 : ℝ))).det = 0 := by
        intro v hv
        have hsq := hbasis_sq v
        simp only [hv, and_false, ↓reduceIte] at hsq
        exact sq_eq_zero_iff.mp hsq
      have hsum_comp :
          (∑ v : Fin (m + 1), q v * (colMat (Pi.single v (1 : ℝ))).det) =
            (colMat (Pi.single v₀ (1 : ℝ))).det * twoTreeMomentum G K q := by
        rw [twoTreeMomentum_def, Finset.mul_sum,
          ← Finset.sum_subset (Finset.subset_univ (twoTreeComponent G K))]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [hsame v hv, mul_comm]
        · intro v _ hv
          simp [hzero_out v hv]
      have hv₀_sq : (colMat (Pi.single v₀ (1 : ℝ))).det ^ 2 = 1 := by
        have hsq := hbasis_sq v₀
        simp only [hK2, hv₀, and_self, ↓reduceIte] at hsq
        exact hsq
      rw [hdet_lin, hsum_comp, mul_pow, hv₀_sq, one_mul]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero_all : ∀ v : Fin (m + 1), (colMat (Pi.single v (1 : ℝ))).det = 0 := by
        intro v
        have hsq := hbasis_sq v
        have hv : v ∉ twoTreeComponent G K := by simp [hne]
        simp only [hv, and_false, ↓reduceIte] at hsq
        exact sq_eq_zero_iff.mp hsq
      simp [hdet_lin, hzero_all, twoTreeMomentum_def, hne]
  · simp only [hK2, ↓reduceIte]
    have hzero_all : ∀ v : Fin (m + 1), (colMat (Pi.single v (1 : ℝ))).det = 0 := by
      intro v
      have hsq := hbasis_sq v
      simp only [hK2, false_and, ↓reduceIte] at hsq
      exact sq_eq_zero_iff.mp hsq
    simp [hdet_lin, hzero_all]

end TwoTreeColumn

end Papers.arxiv_2105_14425
