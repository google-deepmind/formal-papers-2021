module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00966.EdgeRupture

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

import all Papers.arxiv_2101_00966.CombinatorialFoam
import all Papers.arxiv_2101_00966.EdgeRupture
import all Papers.arxiv_2101_00966.EdgeRuptureOuter
import all Papers.arxiv_2101_00966.EdgeRuptureRealizability
import all Papers.arxiv_2101_00966.EdgeRuptureSurgery
import all Papers.arxiv_2101_00966.SimpleFoam

/-!
# Post-Rupture Face Structure and Side Counts (`arXiv:2101.00966v2`, §2.3)

Establishes the face-level correspondence between `S.𝒢.M` and `S.toCombinatorialFoam.M`:

1. Face equivalence and `faceSize` preservation under graph isomorphism (`isoFaceEquiv`,
   `faceSize_ofIso`).
2. Boundary classification of the two vertex-neighbor faces `f₁`, `f₂`, pairwise distinctness of
   `{f₃, f₄, f₁, f₂}`, and partition of surviving vs. non-surviving darts per face.
3. Exact side-count formulas `faceSize_f3'`, `faceSize_f1'`, `faceSize_f2'` and outer-face
   identification (`innerFaceSizes_eq_planar`).

## Source correspondence

- `manuscript.tex:664-696` (Definition 7 `rupdef2`, Lemma 2 `reacttypes`): `faceSize_f3'`,
  `faceSize_f1'`, `faceSize_f2'`, `innerFaceSizes_eq_planar`.
-/

public section

namespace Papers.arxiv_2101_00966

open Equiv Function SimpleGraph TauCeti

/-! ### 1. Iso Face Transport and Boundary Face Analysis -/

section IsoFaces

theorem ofIso_sameFace_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) (d₁ d₂ : G.Dart) :
    (M.ofIso e).SameFace (PlanarMap.dartEquivOfIso e d₁) (PlanarMap.dartEquivOfIso e d₂) ↔
      M.SameFace d₁ d₂ :=
  PlanarMap.ofIso_sameFace_iff e M d₁ d₂

/-- Equivalence of face quotients induced by a graph isomorphism. -/
def isoFaceEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) : FaceId M ≃ FaceId (M.ofIso e) where
  toFun := Quotient.lift (fun d ↦ Quotient.mk _ (PlanarMap.dartEquivOfIso e d))
    fun _ _ h ↦ Quotient.sound ((ofIso_sameFace_iff e M _ _).mpr h)
  invFun := Quotient.lift (fun d ↦ Quotient.mk _ ((PlanarMap.dartEquivOfIso e).symm d))
    fun d₁ d₂ h ↦ Quotient.sound <| by
      obtain ⟨x₁, rfl⟩ := (PlanarMap.dartEquivOfIso e).surjective d₁
      obtain ⟨x₂, rfl⟩ := (PlanarMap.dartEquivOfIso e).surjective d₂
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (ofIso_sameFace_iff e M x₁ x₂).mp h
  left_inv q := by
    induction q using Quotient.inductionOn with | _ d =>
    simp [Equiv.symm_apply_apply]
  right_inv q := by
    induction q using Quotient.inductionOn with | _ d =>
    obtain ⟨x, rfl⟩ := (PlanarMap.dartEquivOfIso e).surjective d
    simp

@[simp]
theorem isoFaceEquiv_mk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) (d : G.Dart) :
    isoFaceEquiv e M (Quotient.mk _ d) = Quotient.mk _ (PlanarMap.dartEquivOfIso e d) := by
  rfl

theorem faceSize_ofIso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (M : PlanarMap G) (f : FaceId M) :
    faceSize (M.ofIso e) (isoFaceEquiv e M f) = faceSize M f := by
  have _ : Finite G.Dart := M.finite_dart
  have _ : Finite H.Dart := (M.ofIso e).finite_dart
  induction f using Quotient.inductionOn with | _ d =>
  rw [faceSize_def, faceSize_def]
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (PlanarMap.dartEquivOfIso e).symm fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (PlanarMap.dartEquivOfIso e).surjective x
  rw [isoFaceEquiv_mk, Equiv.symm_apply_apply, Quotient.eq, Quotient.eq]
  exact ofIso_sameFace_iff e M y d

end IsoFaces

namespace RuptureSite

private lemma yu1_fst_priv (S : RuptureSite) : S.yu1.1.fst = S.u1'.1 := rfl
private lemma yu1_snd_priv (S : RuptureSite) : S.yu1.1.snd = S.d.fst := rfl
private lemma yu2_fst_priv (S : RuptureSite) : S.yu2.1.fst = S.u2'.1 := rfl
private lemma yu2_snd_priv (S : RuptureSite) : S.yu2.1.snd = S.d.fst := rfl
private lemma yv1_fst_priv (S : RuptureSite) : S.yv1.1.fst = S.v1'.1 := rfl
private lemma yv1_snd_priv (S : RuptureSite) : S.yv1.1.snd = S.d.snd := rfl
private lemma yv2_fst_priv (S : RuptureSite) : S.yv2.1.fst = S.v2'.1 := rfl
private lemma yv2_snd_priv (S : RuptureSite) : S.yv2.1.snd = S.d.snd := rfl

theorem yu1_fst_eq (S : RuptureSite) : S.yu1.1.fst = S.u1'.1 := S.yu1_fst_priv
theorem yu1_snd_eq (S : RuptureSite) : S.yu1.1.snd = S.d.fst := S.yu1_snd_priv
theorem yu2_fst_eq (S : RuptureSite) : S.yu2.1.fst = S.u2'.1 := S.yu2_fst_priv
theorem yu2_snd_eq (S : RuptureSite) : S.yu2.1.snd = S.d.fst := S.yu2_snd_priv
theorem yv1_fst_eq (S : RuptureSite) : S.yv1.1.fst = S.v1'.1 := S.yv1_fst_priv
theorem yv1_snd_eq (S : RuptureSite) : S.yv1.1.snd = S.d.snd := S.yv1_snd_priv
theorem yv2_fst_eq (S : RuptureSite) : S.yv2.1.fst = S.v2'.1 := S.yv2_fst_priv
theorem yv2_snd_eq (S : RuptureSite) : S.yv2.1.snd = S.d.snd := S.yv2_snd_priv

private lemma yu2_dart_eq (S : RuptureSite) :
    S.yu2.1 = ⟨(u2OfDart S.𝒢.M S.d, S.d.fst), (adj_u2OfDart S.𝒢.M S.d).symm⟩ := rfl

private lemma yv1_dart_eq (S : RuptureSite) :
    S.yv1.1 = ⟨(u2OfDart S.𝒢.M S.d.symm, S.d.symm.fst), (adj_u2OfDart S.𝒢.M S.d.symm).symm⟩ :=
  rfl

theorem d_not_outerFace (S : RuptureSite) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.d ≠ S.𝒢.outerFace :=
  (CombinatorialFoam.mem_innerFaces_iff _ _).mp
    ((isRupturable_def _ _).mp S.rupturable).1.edgeNeighbors_two.2.1

theorem d_symm_not_outerFace (S : RuptureSite) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.d.symm ≠ S.𝒢.outerFace :=
  (CombinatorialFoam.mem_innerFaces_iff _ _).mp
    ((isRupturable_def _ _).mp S.rupturable).1.edgeNeighbors_two.2.2.1

theorem f1_eq_outerFace_iff (S : RuptureSite) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.yu2.1 = S.𝒢.outerFace ↔
      S.d.fst ∈ S.𝒢.outer := by
  constructor
  · intro heq
    rw [CombinatorialFoam.outerFace_def] at heq
    have hsf : S.𝒢.M.SameFace S.yu2.1 S.𝒢.outerDart0 := Quotient.exact heq
    have hsf' : S.𝒢.M.SameFace (S.𝒢.M.facePerm S.yu2.1) S.𝒢.outerDart0 :=
      (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩).trans hsf
    have hfst : (S.𝒢.M.facePerm S.yu2.1).fst = S.d.fst := by
      rw [S.𝒢.M.facePerm_fst, S.yu2_snd_eq]
    exact (S.𝒢.mem_outer_iff_sameFace S.d.fst).mpr ⟨_, hfst, hsf'⟩
  · intro hu
    obtain ⟨i, j, _, hci, -⟩ :=
      outer_neighbors_of_dart hu S.d_not_outerFace S.d_symm_not_outerFace
    have hcy : S.yu2.1 = cycleDart S.𝒢.outerCycle i := by
      rw [hci]
      apply Dart.ext; refine Prod.ext ?_ S.yu2_snd_eq
      change S.yu2.1.fst = u2OfDart S.𝒢.M S.d
      rw [S.yu2_fst_eq, S.u2'_val]
    exact (S.𝒢.eq_outerFace_iff S.yu2.1).mpr ⟨i, hcy⟩

private lemma f2_eq_outerFace_iff_priv (S : RuptureSite) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.yv1.1 = S.𝒢.outerFace ↔
      S.d.snd ∈ S.𝒢.outer := by
  have heq : S.yv1.1 = S.symmSite.yu2.1 := by
    apply Dart.ext; refine Prod.ext rfl rfl
  rw [heq]
  exact S.symmSite.f1_eq_outerFace_iff

theorem f2_eq_outerFace_iff (S : RuptureSite) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.yv1.1 = S.𝒢.outerFace ↔
      S.d.snd ∈ S.𝒢.outer :=
  S.f2_eq_outerFace_iff_priv

private lemma u1_eq_rot_inv_snd (S : RuptureSite) : (S.𝒢.M.rot⁻¹ S.d).snd = S.u1'.1 := rfl

theorem f1_mem_vertexNeighbors (S : RuptureSite) (hnot : S.d.fst ∉ S.𝒢.outer) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.yu2.1 ∈
      vertexNeighbors S.𝒢 s(S.d.fst, S.d.snd) := by
  refine (mem_vertexNeighbors_iff _ _ _).mpr ⟨?_, S.yu2.1, Sym2.mem_mk_left _ _, ?_, ?_, rfl⟩
  · rw [CombinatorialFoam.mem_innerFaces_iff, ne_eq, S.f1_eq_outerFace_iff]; exact hnot
  · rw [S.yu2_fst_eq]
    intro hm
    rcases Sym2.mem_iff.mp hm with h1 | h2
    · exact S.u2'.2.1 h1
    · exact S.u2'.2.2 h2
  · have hfp : S.𝒢.M.facePerm S.yu2.1 = S.𝒢.M.rot⁻¹ S.d := by
      rw [S.yu2_dart_eq]
      exact facePerm_u2_eq_of_cubic S.𝒢.cubic S.𝒢.M S.d
    rw [hfp, S.u1_eq_rot_inv_snd]
    intro hm
    rcases Sym2.mem_iff.mp hm with h1 | h2
    · exact S.u1'.2.1 h1
    · exact S.u1'.2.2 h2

private lemma f2_mem_vertexNeighbors_priv (S : RuptureSite) (hnot : S.d.snd ∉ S.𝒢.outer) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.yv1.1 ∈
      vertexNeighbors S.𝒢 s(S.d.fst, S.d.snd) := by
  have heq : S.yv1.1 = S.symmSite.yu2.1 := by
    apply Dart.ext; refine Prod.ext rfl rfl
  rw [heq]
  have h := S.symmSite.f1_mem_vertexNeighbors hnot
  change Quotient.mk _ S.symmSite.yu2.1 ∈ vertexNeighbors S.𝒢 s(S.d.snd, S.d.fst) at h
  rwa [Sym2.eq_swap] at h

theorem f2_mem_vertexNeighbors (S : RuptureSite) (hnot : S.d.snd ∉ S.𝒢.outer) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.yv1.1 ∈
      vertexNeighbors S.𝒢 s(S.d.fst, S.d.snd) :=
  S.f2_mem_vertexNeighbors_priv hnot

private lemma disj_edge_vertex_priv (S : RuptureSite)
    (h : S.d.fst ∉ S.𝒢.outer ∨ S.d.snd ∉ S.𝒢.outer) :
    Disjoint (edgeNeighbors S.𝒢 s(S.d.fst, S.d.snd))
      (vertexNeighbors S.𝒢 s(S.d.fst, S.d.snd)) := by
  have htyp := ((isRupturable_def _ _).mp S.rupturable).1
  rw [isTypicalEdge_def, isTypicalInteriorEdge_def, isTypicalBoundaryEdge_def] at htyp
  rcases htyp with ⟨d', hd', _, _, h4⟩ | ⟨d', hd', hc⟩
  · rw [← hd'] at h4 ⊢
    exact (lemma_one_neighbors S.𝒢 (d := d')).2.2.2 h4 |>.2.2
  · rcases hc with ⟨_, _, _, hdisj⟩ | ⟨hb1, hb2, _, _⟩
    · exact hdisj
    · exfalso
      rw [CombinatorialFoam.isBoundaryVertex_def] at hb1 hb2
      rcases Sym2.eq_iff.mp hd' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h with hn1 | hn2
      · exact hn1 (a1 ▸ hb1)
      · exact hn2 (a2 ▸ hb2)
      · exact hn1 (a2 ▸ hb2)
      · exact hn2 (a1 ▸ hb1)

theorem disj_edge_vertex_of_not_both_bdry (S : RuptureSite)
    (h : S.d.fst ∉ S.𝒢.outer ∨ S.d.snd ∉ S.𝒢.outer) :
    Disjoint (edgeNeighbors S.𝒢 s(S.d.fst, S.d.snd))
      (vertexNeighbors S.𝒢 s(S.d.fst, S.d.snd)) :=
  S.disj_edge_vertex_priv h

private lemma four_faces_distinct_info_priv (S : RuptureSite) :
    let f₁ : FaceId S.𝒢.M := Quotient.mk _ S.yu2.1
    let f₂ : FaceId S.𝒢.M := Quotient.mk _ S.yv1.1
    let f₃ : FaceId S.𝒢.M := Quotient.mk _ S.d
    let f₄ : FaceId S.𝒢.M := Quotient.mk _ S.d.symm
    f₃ ≠ f₄ ∧ f₃ ≠ S.𝒢.outerFace ∧ f₄ ≠ S.𝒢.outerFace ∧
    f₁ ≠ f₃ ∧ f₁ ≠ f₄ ∧ f₂ ≠ f₃ ∧ f₂ ≠ f₄ ∧
    (S.d.fst ∉ S.𝒢.outer → S.d.snd ∉ S.𝒢.outer → f₁ ≠ f₂) := by
  classical
  intro f₁ f₂ f₃ f₄
  have ht := ((isRupturable_def _ _).mp S.rupturable).1.edgeNeighbors_two
  have hf3_in : f₃ ∈ edgeNeighbors S.𝒢 s(S.d.fst, S.d.snd) :=
    (mem_edgeNeighbors_iff _ _ _).mpr ⟨ht.2.1, S.d, rfl, rfl⟩
  have hf4_in : f₄ ∈ edgeNeighbors S.𝒢 s(S.d.fst, S.d.snd) :=
    (mem_edgeNeighbors_iff _ _ _).mpr ⟨ht.2.2.1, S.d.symm, Sym2.eq_swap, rfl⟩
  have hf34 : f₃ ≠ f₄ := fun h ↦ ht.2.2.2 (Quotient.exact h)
  have hf3_out : f₃ ≠ S.𝒢.outerFace := (CombinatorialFoam.mem_innerFaces_iff _ _).mp ht.2.1
  have hf4_out : f₄ ≠ S.𝒢.outerFace := (CombinatorialFoam.mem_innerFaces_iff _ _).mp ht.2.2.1
  have hf1_ne : f₁ ≠ f₃ ∧ f₁ ≠ f₄ := by
    by_cases h1 : S.d.fst ∈ S.𝒢.outer
    · have ho : f₁ = S.𝒢.outerFace := S.f1_eq_outerFace_iff.mpr h1
      exact ⟨ho ▸ hf3_out.symm, ho ▸ hf4_out.symm⟩
    · have hdisj := S.disj_edge_vertex_of_not_both_bdry (Or.inl h1)
      have hm := S.f1_mem_vertexNeighbors h1
      exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj hf3_in (h ▸ hm),
        fun h ↦ Finset.disjoint_left.mp hdisj hf4_in (h ▸ hm)⟩
  have hf2_ne : f₂ ≠ f₃ ∧ f₂ ≠ f₄ := by
    by_cases h2 : S.d.snd ∈ S.𝒢.outer
    · have ho : f₂ = S.𝒢.outerFace := S.f2_eq_outerFace_iff.mpr h2
      exact ⟨ho ▸ hf3_out.symm, ho ▸ hf4_out.symm⟩
    · have hdisj := S.disj_edge_vertex_of_not_both_bdry (Or.inr h2)
      have hm := S.f2_mem_vertexNeighbors h2
      exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj hf3_in (h ▸ hm),
        fun h ↦ Finset.disjoint_left.mp hdisj hf4_in (h ▸ hm)⟩
  refine ⟨hf34, hf3_out, hf4_out, hf1_ne.1, hf1_ne.2, hf2_ne.1, hf2_ne.2, fun h1 h2 heq ↦ ?_⟩
  have htyp := ((isRupturable_def _ _).mp S.rupturable).1
  rw [isTypicalEdge_def, isTypicalInteriorEdge_def, isTypicalBoundaryEdge_def] at htyp
  rcases htyp with ⟨d', hd', _, _, h4⟩ | ⟨d', hd', hc⟩
  · rw [← hd'] at h4
    have h2v := ((lemma_one_neighbors S.𝒢 (d := d')).2.2.2 h4).2.1
    rw [hd'] at h2v
    have hsub : vertexNeighbors S.𝒢 s(S.d.fst, S.d.snd) ⊆
        ({f₁, f₂} : Finset (FaceId S.𝒢.M)) := by
      intro f hf
      rw [mem_vertexNeighbors_iff] at hf
      rcases hf.2 with ⟨z, hzs, hzf, hfp, rfl⟩
      rcases Sym2.mem_iff.mp hzs with hz1 | hz2
      · rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M (d := S.d) (d' := z.symm) hz1 with
          h | h | h
        · have hz_eq : z = S.d.symm := by simpa using congrArg Dart.symm h
          rw [hz_eq] at hzf
          exact (hzf (Sym2.mem_mk_right _ _)).elim
        · have hz_eq : z = S.yu2.1 := by
            apply Dart.ext; refine Prod.ext ?_ hz1
            change z.symm.snd = S.u2'.1
            rw [h]; exact S.u2'_val.symm
          rw [hz_eq]; exact Finset.mem_insert_self _ _
        · have hrot : S.𝒢.M.rot z.symm = S.d := by simpa using congrArg S.𝒢.M.rot h
          rw [PlanarMap.facePerm_apply, hrot] at hfp
          exact (hfp (Sym2.mem_mk_right _ _)).elim
      · rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M (d := S.d.symm) (d' := z.symm) hz2 with
          h | h | h
        · have hz_eq : z = S.d := by simpa using congrArg Dart.symm h
          rw [hz_eq] at hzf
          exact (hzf (Sym2.mem_mk_left _ _)).elim
        · have hz_eq : z = S.yv1.1 := by
            apply Dart.ext; refine Prod.ext ?_ hz2
            change z.symm.snd = S.v1'.1
            rw [h]; exact S.v1'_val.symm
          rw [hz_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · have hrot : S.𝒢.M.rot z.symm = S.d.symm := by simpa using congrArg S.𝒢.M.rot h
          rw [PlanarMap.facePerm_apply, hrot] at hfp
          exact (hfp (Sym2.mem_mk_left _ _)).elim
    have hcard_le : (vertexNeighbors S.𝒢 s(S.d.fst, S.d.snd)).card ≤ 1 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [heq, Finset.pair_eq_singleton, Finset.card_singleton]
    omega
  · rcases hc with ⟨hne, _, _, _⟩ | ⟨hb1, _, _, _⟩
    · rw [CombinatorialFoam.isBoundaryVertex_def, CombinatorialFoam.isBoundaryVertex_def] at hne
      rcases Sym2.eq_iff.mp hd' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        exact hne (by simp [a1, a2, h1, h2])
    · rw [CombinatorialFoam.isBoundaryVertex_def] at hb1
      rcases Sym2.eq_iff.mp hd' with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact h1 (a1 ▸ hb1)
      · exact h2 (a1 ▸ hb1)

theorem four_faces_distinct_info (S : RuptureSite) :
    let f₁ : FaceId S.𝒢.M := Quotient.mk _ S.yu2.1
    let f₂ : FaceId S.𝒢.M := Quotient.mk _ S.yv1.1
    let f₃ : FaceId S.𝒢.M := Quotient.mk _ S.d
    let f₄ : FaceId S.𝒢.M := Quotient.mk _ S.d.symm
    f₃ ≠ f₄ ∧ f₃ ≠ S.𝒢.outerFace ∧ f₄ ≠ S.𝒢.outerFace ∧
    f₁ ≠ f₃ ∧ f₁ ≠ f₄ ∧ f₂ ≠ f₃ ∧ f₂ ≠ f₄ ∧
    (S.d.fst ∉ S.𝒢.outer → S.d.snd ∉ S.𝒢.outer → f₁ ≠ f₂) :=
  S.four_faces_distinct_info_priv

/-- Non-surviving darts of `S.𝒢.G` lying in face `f`. -/
noncomputable def nonSurvDartsInFace (S : RuptureSite) (f : FaceId S.𝒢.M) :
    Finset S.𝒢.G.Dart :=
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Fintype S.𝒢.G.Dart := Fintype.ofFinite S.𝒢.G.Dart
  have _ := Classical.propDecidable
  Finset.univ.filter fun z ↦ (z.fst = S.d.fst ∨ z.fst = S.d.snd) ∧ Quotient.mk _ z = f

theorem nonSurv_partition (S : RuptureSite) (f : FaceId S.𝒢.M) :
    let _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
    let _ : Fintype S.𝒢.G.Dart := Fintype.ofFinite S.𝒢.G.Dart
    have _ := Classical.propDecidable
    (S.nonSurvDartsInFace f) =
      ({S.d, S.𝒢.M.rot S.d.symm, S.d.symm, S.𝒢.M.rot S.d, S.𝒢.M.rot⁻¹ S.d,
          S.𝒢.M.rot⁻¹ S.d.symm} : Finset S.𝒢.G.Dart).filter (fun z ↦ Quotient.mk _ z = f) := by
  classical
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Fintype S.𝒢.G.Dart := Fintype.ofFinite S.𝒢.G.Dart
  ext z
  simp only [nonSurvDartsInFace, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, rfl⟩
    refine ⟨?_, rfl⟩
    rcases hz with h | h
    · rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M h with rfl | rfl | rfl <;> simp
    · rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M (d := S.d.symm) h with rfl | rfl | rfl <;> simp
  · rintro ⟨hz, rfl⟩
    refine ⟨?_, rfl⟩
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (S.𝒢.M.rot_fst _)
    · exact Or.inr rfl
    · exact Or.inl (S.𝒢.M.rot_fst _)
    · exact Or.inl (by simpa using (S.𝒢.M.rot_fst (S.𝒢.M.rot⁻¹ S.d)).symm)
    · exact Or.inr (by simpa using (S.𝒢.M.rot_fst (S.𝒢.M.rot⁻¹ S.d.symm)).symm)

theorem nonSurv_quots (S : RuptureSite) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.𝒢.M.rot S.d.symm) =
      Quotient.mk _ S.d ∧
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.𝒢.M.rot S.d) =
      Quotient.mk _ S.d.symm ∧
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.𝒢.M.rot⁻¹ S.d) =
      Quotient.mk _ S.yu2.1 ∧
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.𝒢.M.rot⁻¹ S.d.symm) =
      Quotient.mk _ S.yv1.1 := by
  have h1 : S.𝒢.M.facePerm S.d = S.𝒢.M.rot S.d.symm := PlanarMap.facePerm_apply S.𝒢.M S.d
  have h2 : S.𝒢.M.facePerm S.d.symm = S.𝒢.M.rot S.d := PlanarMap.facePerm_apply S.𝒢.M S.d.symm
  have h3 : S.𝒢.M.facePerm S.yu2.1 = S.𝒢.M.rot⁻¹ S.d := by
    rw [S.yu2_dart_eq]
    exact facePerm_u2_eq_of_cubic S.𝒢.cubic S.𝒢.M S.d
  have h4 : S.𝒢.M.facePerm S.yv1.1 = S.𝒢.M.rot⁻¹ S.d.symm := by
    rw [S.yv1_dart_eq]
    exact facePerm_u2_eq_of_cubic S.𝒢.cubic S.𝒢.M S.d.symm
  exact ⟨Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, h1]⟩),
    Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, h2]⟩),
    Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, h3]⟩),
    Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, h4]⟩)⟩

private lemma nonSurv_six_distinct (S : RuptureSite) :
    S.d ≠ S.𝒢.M.rot S.d.symm ∧
    S.d.symm ≠ S.𝒢.M.rot S.d ∧
    S.d.fst ≠ S.d.snd :=
  ⟨fun h ↦ S.d.adj.ne ((congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) h).trans (S.𝒢.M.rot_fst _)),
   fun h ↦ S.d.adj.ne.symm ((congrArg (fun x : S.𝒢.G.Dart ↦ x.fst) h).trans (S.𝒢.M.rot_fst _)),
   S.d.adj.ne⟩

private lemma finite_graph_dart (S : RuptureSite) : Finite S.graph.Dart :=
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Finite S.SurvDart := Subtype.finite
  Finite.of_injective _ S.dartEquiv.injective

theorem survCard_add_nonSurv (S : RuptureSite) (f : FaceId S.𝒢.M) :
    Nat.card {x : S.graph.Dart // Quotient.mk _ (S.inDart x).1 = f} +
      (S.nonSurvDartsInFace f).card = faceSize S.𝒢.M f := by
  classical
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Fintype S.𝒢.G.Dart := Fintype.ofFinite S.𝒢.G.Dart
  have _ := S.finite_graph_dart
  have _ : Fintype S.graph.Dart := Fintype.ofFinite S.graph.Dart
  induction f using Quotient.inductionOn with | _ d₀ =>
  rw [faceSize_eq_card_sameFace]
  let A : Finset S.𝒢.G.Dart := Finset.univ.filter fun z ↦ S.𝒢.M.SameFace d₀ z
  let S₀ : Finset S.𝒢.G.Dart := A.filter fun z ↦ z.fst ≠ S.d.fst ∧ z.fst ≠ S.d.snd
  let N₀ : Finset S.𝒢.G.Dart := A.filter fun z ↦ ¬ (z.fst ≠ S.d.fst ∧ z.fst ≠ S.d.snd)
  have hpart : S₀.card + N₀.card = A.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h)]
    congr 1; ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hN : N₀ = S.nonSurvDartsInFace (Quotient.mk _ d₀) := by
    ext z
    simp only [N₀, A, nonSurvDartsInFace, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_not]
    constructor
    · rintro ⟨hs, hz⟩
      refine ⟨if h1 : z.fst = S.d.fst then Or.inl h1 else Or.inr (hz h1),
        Quotient.sound hs.symm⟩
    · rintro ⟨hz, hq⟩
      exact ⟨(Quotient.exact hq).symm, fun h1 ↦ hz.elim (fun h ↦ (h1 h).elim) id⟩
  have hS : Nat.card {x : S.graph.Dart //
      Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 =
        Quotient.mk _ d₀} = S₀.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun x _ ↦ (S.inDart x).1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Quotient.exact hx.2).symm⟩, (S.inDart x).2⟩
    · intro x₁ _ x₂ _ heq
      exact S.dartEquiv.injective (Subtype.ext heq)
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_filter] at hz
      have hin : S.inDart (S.outDart ⟨z, hz.2⟩) = ⟨z, hz.2⟩ := by
        rw [← S.dartEquiv_apply, ← S.dartEquiv_symm_apply, S.dartEquiv.apply_symm_apply]
      refine ⟨S.outDart ⟨z, hz.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        congrArg Subtype.val hin⟩
      rw [congrArg Subtype.val hin]
      exact Quotient.sound hz.1.2.symm
  rw [hS, ← hN]; exact hpart

/-! ### 2. Post-Rupture Face Sizes (`f₃'`, `f₁'`, `f₂'`) and Outer Face Identification -/

/-- Size of the merged edge-neighbor face `f₃' = [u₁, u₂, A₄, v₂, v₁, A₂]` (`Lemma 2 / reacttypes`).
-/
theorem faceSize_f3' (S : RuptureSite) :
    faceSize S.planarMap (Quotient.mk _ (S.outDart S.yu1)) + 4 =
      faceSize S.𝒢.M (Quotient.mk _ S.d) + faceSize S.𝒢.M (Quotient.mk _ S.d.symm) := by
  classical
  have _ := S.finite_graph_dart
  have _ : Fintype S.graph.Dart := Fintype.ofFinite S.graph.Dart
  let f₃ : FaceId S.𝒢.M := Quotient.mk _ S.d
  let f₄ : FaceId S.𝒢.M := Quotient.mk _ S.d.symm
  have info := S.four_faces_distinct_info
  have hqu := S.nonSurv_quots
  have hns3 : (S.nonSurvDartsInFace f₃).card = 2 := by
    have heq : S.nonSurvDartsInFace f₃ = {S.d, S.𝒢.M.rot S.d.symm} := by
      rw [S.nonSurv_partition]; ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hq⟩
        · left; rfl
        · right; rfl
        · exact (info.1 hq.symm).elim
        · exact (info.1 (hqu.2.1.symm.trans hq).symm).elim
        · exact (info.2.2.2.1 (hqu.2.2.1.symm.trans hq)).elim
        · exact (info.2.2.2.2.2.1 (hqu.2.2.2.symm.trans hq)).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), hqu.1⟩
    rw [heq, Finset.card_pair S.nonSurv_six_distinct.1]
  have hns4 : (S.nonSurvDartsInFace f₄).card = 2 := by
    have heq : S.nonSurvDartsInFace f₄ = {S.d.symm, S.𝒢.M.rot S.d} := by
      rw [S.nonSurv_partition]; ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hq⟩
        · exact (info.1 hq).elim
        · exact (info.1 (hqu.1.symm.trans hq)).elim
        · left; rfl
        · right; rfl
        · exact (info.2.2.2.2.1 (hqu.2.2.1.symm.trans hq)).elim
        · exact (info.2.2.2.2.2.2.1 (hqu.2.2.2.symm.trans hq)).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hqu.2.1⟩
    rw [heq, Finset.card_pair S.nonSurv_six_distinct.2.1]
  have hc3 := S.survCard_add_nonSurv f₃
  have hc4 := S.survCard_add_nonSurv f₄
  rw [hns3] at hc3
  rw [hns4] at hc4
  have hin_yu1 : S.inDart (S.outDart S.yu1) = S.yu1 := by
    rw [← S.dartEquiv_apply, ← S.dartEquiv_symm_apply, S.dartEquiv.apply_symm_apply]
  have hyu1 : S.yu1.1 = ⟨(u1OfDart S.𝒢.M S.d, S.d.fst), (adj_u1OfDart S.𝒢.M S.d).symm⟩ := by
    apply Dart.ext; refine Prod.ext ?_ S.yu1_snd_eq
    rw [S.yu1_fst_eq, S.u1'_val]
  have h1 : S.𝒢.M.SameFace S.yu1.1 S.d :=
    ⟨1, by rw [zpow_one, hyu1, facePerm_u1_eq]⟩
  have hq1 : Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) S.yu1.1 = f₃ :=
    Quotient.sound h1
  have hs_eq : faceSize S.planarMap (Quotient.mk _ (S.outDart S.yu1)) =
      Nat.card {x : S.graph.Dart // Quotient.mk _ (S.inDart x).1 = f₃} +
      Nat.card {x : S.graph.Dart // Quotient.mk _ (S.inDart x).1 = f₄} := by
    rw [faceSize_eq_card_sameFace, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [S.sameFace_planarMap_iff_orig, congrArg Subtype.val hin_yu1]
      constructor
      · rintro (h | ⟨-, h2 | h2⟩)
        · exact Or.inl ((Quotient.sound h).symm.trans hq1)
        · exact Or.inl (Quotient.sound h2)
        · exact Or.inr (Quotient.sound h2)
      · rintro (hx | hx)
        · exact Or.inl (Quotient.exact (hq1.trans hx.symm))
        · exact Or.inr ⟨Or.inl h1, Or.inr (Quotient.exact hx)⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact info.1 (hx1.2.symm.trans hx2.2)
  dsimp only [f₃, f₄] at hc3 hc4 hs_eq
  omega

/-- Size of the updated vertex-neighbor face `f₁' = [u₂, u₁, A₁]` when `u₀ ∉ ∂S`
(`Lemma 2 / reacttypes`). -/
theorem faceSize_f1' (S : RuptureSite) (hnot : S.d.fst ∉ S.𝒢.outer) :
    faceSize S.planarMap (Quotient.mk _ (S.outDart S.yu2)) + 1 =
      faceSize S.𝒢.M (Quotient.mk _ S.yu2.1) := by
  classical
  have _ := S.finite_graph_dart
  have _ : Fintype S.graph.Dart := Fintype.ofFinite S.graph.Dart
  let f₁ : FaceId S.𝒢.M := Quotient.mk _ S.yu2.1
  have info := S.four_faces_distinct_info
  have hqu := S.nonSurv_quots
  have hf12 : f₁ ≠ Quotient.mk _ S.yv1.1 := by
    by_cases h2 : S.d.snd ∈ S.𝒢.outer
    · have ho1 : f₁ ≠ S.𝒢.outerFace := fun h ↦ hnot (S.f1_eq_outerFace_iff.mp h)
      have ho2 : Quotient.mk _ S.yv1.1 = S.𝒢.outerFace := S.f2_eq_outerFace_iff.mpr h2
      exact ho2 ▸ ho1
    · exact info.2.2.2.2.2.2.2 hnot h2
  have hns1 : (S.nonSurvDartsInFace f₁).card = 1 := by
    have heq : S.nonSurvDartsInFace f₁ = {S.𝒢.M.rot⁻¹ S.d} := by
      rw [S.nonSurv_partition]; ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hq⟩
        · exact (info.2.2.2.1 hq.symm).elim
        · exact (info.2.2.2.1 (hq.symm.trans hqu.1)).elim
        · exact (info.2.2.2.2.1 hq.symm).elim
        · exact (info.2.2.2.2.1 (hq.symm.trans hqu.2.1)).elim
        · rfl
        · exact (hf12 (hq.symm.trans hqu.2.2.2)).elim
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hqu.2.2.1⟩
    rw [heq, Finset.card_singleton]
  have hc1 := S.survCard_add_nonSurv f₁
  rw [hns1] at hc1
  have hin_yu2 : S.inDart (S.outDart S.yu2) = S.yu2 := by
    rw [← S.dartEquiv_apply, ← S.dartEquiv_symm_apply, S.dartEquiv.apply_symm_apply]
  have hs_eq : faceSize S.planarMap (Quotient.mk _ (S.outDart S.yu2)) =
      Nat.card {x : S.graph.Dart // Quotient.mk _ (S.inDart x).1 = f₁} := by
    rw [faceSize_eq_card_sameFace, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [S.sameFace_planarMap_iff_orig, congrArg Subtype.val hin_yu2]
    have hnot_sf : ¬ (S.𝒢.M.SameFace S.yu2.1 S.d ∨ S.𝒢.M.SameFace S.yu2.1 S.d.symm) := by
      rintro (h | h)
      · exact info.2.2.2.1 (Quotient.sound h)
      · exact info.2.2.2.2.1 (Quotient.sound h)
    constructor
    · intro h
      rcases h with h | ⟨h_no, -⟩
      · exact Quotient.sound h.symm
      · exact (hnot_sf h_no).elim
    · intro hq
      exact Or.inl (Quotient.exact hq.symm)
  rw [hs_eq]
  dsimp only [f₁] at hc1
  exact hc1

/-- Size of the updated vertex-neighbor face `f₂' = [v₁, v₂, A₃]` when `v₀ ∉ ∂S`
(`Lemma 2 / reacttypes`). -/
theorem faceSize_f2' (S : RuptureSite) (hnot : S.d.snd ∉ S.𝒢.outer) :
    faceSize S.planarMap (Quotient.mk _ (S.outDart S.yv1)) + 1 =
      faceSize S.𝒢.M (Quotient.mk _ S.yv1.1) := by
  classical
  have _ := S.finite_graph_dart
  have _ : Fintype S.graph.Dart := Fintype.ofFinite S.graph.Dart
  let f₂ : FaceId S.𝒢.M := Quotient.mk _ S.yv1.1
  have info := S.four_faces_distinct_info
  have hqu := S.nonSurv_quots
  have hf12 : Quotient.mk _ S.yu2.1 ≠ f₂ := by
    by_cases h1 : S.d.fst ∈ S.𝒢.outer
    · have ho1 : Quotient.mk _ S.yu2.1 = S.𝒢.outerFace := S.f1_eq_outerFace_iff.mpr h1
      have ho2 : f₂ ≠ S.𝒢.outerFace := fun h ↦ hnot (S.f2_eq_outerFace_iff.mp h)
      exact ho1 ▸ ho2.symm
    · exact info.2.2.2.2.2.2.2 h1 hnot
  have hns2 : (S.nonSurvDartsInFace f₂).card = 1 := by
    have heq : S.nonSurvDartsInFace f₂ = {S.𝒢.M.rot⁻¹ S.d.symm} := by
      rw [S.nonSurv_partition]; ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hq⟩
        · exact (info.2.2.2.2.2.1 hq.symm).elim
        · exact (info.2.2.2.2.2.1 (hq.symm.trans hqu.1)).elim
        · exact (info.2.2.2.2.2.2.1 hq.symm).elim
        · exact (info.2.2.2.2.2.2.1 (hq.symm.trans hqu.2.1)).elim
        · exact (hf12 (hqu.2.2.1.symm.trans hq)).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hqu.2.2.2⟩
    rw [heq, Finset.card_singleton]
  have hc2 := S.survCard_add_nonSurv f₂
  rw [hns2] at hc2
  have hin_yv1 : S.inDart (S.outDart S.yv1) = S.yv1 := by
    rw [← S.dartEquiv_apply, ← S.dartEquiv_symm_apply, S.dartEquiv.apply_symm_apply]
  have hs_eq : faceSize S.planarMap (Quotient.mk _ (S.outDart S.yv1)) =
      Nat.card {x : S.graph.Dart // Quotient.mk _ (S.inDart x).1 = f₂} := by
    rw [faceSize_eq_card_sameFace, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [S.sameFace_planarMap_iff_orig, congrArg Subtype.val hin_yv1]
    have hnot_sf : ¬ (S.𝒢.M.SameFace S.yv1.1 S.d ∨ S.𝒢.M.SameFace S.yv1.1 S.d.symm) := by
      rintro (h | h)
      · exact info.2.2.2.2.2.1 (Quotient.sound h)
      · exact info.2.2.2.2.2.2.1 (Quotient.sound h)
    constructor
    · intro h
      rcases h with h | ⟨h_no, -⟩
      · exact Quotient.sound h.symm
      · exact (hnot_sf h_no).elim
    · intro hq
      exact Or.inl (Quotient.exact hq.symm)
  rw [hs_eq]
  dsimp only [f₂] at hc2
  exact hc2

/-- Leading outer-cycle dart of `S.planarMap`. -/
def outerDartPlanar (S : RuptureSite) : S.graph.Dart :=
  cycleDart S.outerVertList_isSimpleCycle ⟨0, S.outerVertList_isSimpleCycle.length_pos⟩

theorem outerDartPlanar_def (S : RuptureSite) :
    S.outerDartPlanar =
      cycleDart S.outerVertList_isSimpleCycle ⟨0, S.outerVertList_isSimpleCycle.length_pos⟩ := by
  rfl

private lemma outerDartPlanar_fst_eq (S : RuptureSite) :
    S.outerDartPlanar.fst = S.outerVertList[0]'S.outerVertList_isSimpleCycle.length_pos := by
  rw [outerDartPlanar_def, cycleDart_def]

private lemma outerDartPlanar_snd_eq (S : RuptureSite) :
    S.outerDartPlanar.snd =
      S.outerVertList[(0 + 1) % S.outerVertList.length]'
        (Nat.mod_lt _ S.outerVertList_isSimpleCycle.length_pos) := by
  rw [outerDartPlanar_def, cycleDart_def]

private lemma inDart_outerDartPlanar_mem_outerFace (S : RuptureSite) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm)
      (S.inDart S.outerDartPlanar).1 = S.𝒢.outerFace := by
  have hlen_pos : 0 < S.outerVertList.length := S.outerVertList_isSimpleCycle.length_pos
  rcases S.outerVertList_step_cases ⟨0, hlen_pos⟩ with ⟨k, hk, h1 | h2 | h3⟩
  · have hG : S.𝒢.G.Adj S.outerDartPlanar.fst.1 S.outerDartPlanar.snd.1 := by
      rw [S.outerDartPlanar_fst_eq, S.outerDartPlanar_snd_eq]; exact h1.2
    have hc : (S.inDart S.outerDartPlanar).1 = cycleDart S.𝒢.outerCycle k := by
      rw [S.inDart_of_adj hG]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · rw [cycleDart_def]; dsimp only; rw [hk]
        exact congrArg Subtype.val S.outerDartPlanar_fst_eq
      · rw [cycleDart_def]; dsimp only; rw [h1.1]
        exact congrArg Subtype.val S.outerDartPlanar_snd_eq
    rw [hc]
    exact (S.𝒢.eq_outerFace_iff _).mpr ⟨k, rfl⟩
  · rcases h2 with ⟨hk1, hu2, hu1, -⟩
    have hc : S.outerDartPlanar = S.outDart S.yu2 := by
      apply Dart.ext; rw [S.outDart_yu2]
      refine Prod.ext ?_ ?_
      · exact S.outerDartPlanar_fst_eq.trans hu2
      · exact S.outerDartPlanar_snd_eq.trans hu1
    have hin : S.inDart S.outerDartPlanar = S.yu2 := by
      rw [hc, ← S.dartEquiv_apply, ← S.dartEquiv_symm_apply, S.dartEquiv.apply_symm_apply]
    rw [hin]
    exact S.f1_eq_outerFace_iff.mpr (hk1 ▸ List.getElem_mem _)
  · rcases h3 with ⟨hk1, hv1, hv2, -⟩
    have hc : S.outerDartPlanar = S.outDart S.yv1 := by
      apply Dart.ext; rw [S.outDart_yv1]
      refine Prod.ext ?_ ?_
      · exact S.outerDartPlanar_fst_eq.trans hv1
      · exact S.outerDartPlanar_snd_eq.trans hv2
    have hin : S.inDart S.outerDartPlanar = S.yv1 := by
      rw [hc, ← S.dartEquiv_apply, ← S.dartEquiv_symm_apply, S.dartEquiv.apply_symm_apply]
    rw [hin]
    exact S.f2_eq_outerFace_iff.mpr (hk1 ▸ List.getElem_mem _)

theorem sameFace_outerDartPlanar_iff (S : RuptureSite) (x : S.graph.Dart) :
    S.planarMap.SameFace x S.outerDartPlanar ↔
      Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 = S.𝒢.outerFace := by
  have hout := S.inDart_outerDartPlanar_mem_outerFace
  have hnot : ¬ (S.𝒢.M.SameFace (S.inDart S.outerDartPlanar).1 S.d ∨
      S.𝒢.M.SameFace (S.inDart S.outerDartPlanar).1 S.d.symm) := by
    rintro (h | h)
    · exact S.d_not_outerFace ((Quotient.sound h).symm.trans hout)
    · exact S.d_symm_not_outerFace ((Quotient.sound h).symm.trans hout)
  rw [S.sameFace_planarMap_iff_orig]
  constructor
  · rintro (h | ⟨-, hno⟩)
    · exact (Quotient.sound h).trans hout
    · exact (hnot hno).elim
  · intro hq
    exact Or.inl (Quotient.exact (hq.trans hout.symm))

private lemma list_getElem_eq_of_eq {α : Type*} {L : List α} {i j : ℕ}
    {hi : i < L.length} {hj : j < L.length} (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma list_getElem_congr {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂)
    {i : ℕ} (h1 : i < L₁.length) (h2 : i < L₂.length) : L₁[i]'h1 = L₂[i]'h2 := by
  subst hL; rfl

private lemma isoFaceEquiv_outerFacePlanar (S : RuptureSite) :
    isoFaceEquiv S.ruptureGraphIso S.planarMap (Quotient.mk _ S.outerDartPlanar) =
      S.toCombinatorialFoam.outerFace := by
  have hcd : PlanarMap.dartEquivOfIso S.ruptureGraphIso S.outerDartPlanar =
      S.toCombinatorialFoam.outerDart0 := by
    have hpos := S.outerVertList_isSimpleCycle.length_pos
    have hpos2 := S.toCombinatorialFoam.outerCycle.length_pos
    apply Dart.ext; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (S.ruptureGraphIso S.outerDartPlanar.fst).1 =
        S.toCombinatorialFoam.outerDart0.fst.1
      have h1 : S.outerDartPlanar.fst = S.outerVertList[0]'hpos := S.outerDartPlanar_fst_eq
      have h2 : S.toCombinatorialFoam.outerDart0.fst =
          S.toCombinatorialFoam.outer[0]'hpos2 := by
        rw [CombinatorialFoam.outerDart0_def, cycleDart_def]
      rw [h1, h2]
      have h3 : S.toCombinatorialFoam.outer[0]'hpos2 =
          (S.outerVertList.map S.ruptureGraphIso)[0]'(by rw [List.length_map]; exact hpos) :=
        list_getElem_congr rfl _ _
      rw [h3, List.getElem_map]
    · change (S.ruptureGraphIso S.outerDartPlanar.snd).1 =
        S.toCombinatorialFoam.outerDart0.snd.1
      have h1 : S.outerDartPlanar.snd =
          S.outerVertList[(0 + 1) % S.outerVertList.length]'(Nat.mod_lt _ hpos) :=
        S.outerDartPlanar_snd_eq
      have h2 : S.toCombinatorialFoam.outerDart0.snd =
          S.toCombinatorialFoam.outer[(0 + 1) % S.toCombinatorialFoam.outer.length]'
            (Nat.mod_lt _ hpos2) := by
        rw [CombinatorialFoam.outerDart0_def, cycleDart_def]
      rw [h1, h2]
      have hlen : S.toCombinatorialFoam.outer.length = S.outerVertList.length := by
        change (S.outerVertList.map S.ruptureGraphIso).length = _
        rw [List.length_map]
      have hmod : (0 + 1) % S.toCombinatorialFoam.outer.length =
          (0 + 1) % S.outerVertList.length := congrArg ((0 + 1) % ·) hlen
      have heq1 : S.toCombinatorialFoam.outer[(0 + 1) % S.toCombinatorialFoam.outer.length]'
          (Nat.mod_lt _ hpos2) =
          S.toCombinatorialFoam.outer[(0 + 1) % S.outerVertList.length]'
            (by rw [hlen]; exact Nat.mod_lt _ hpos) := list_getElem_eq_of_eq hmod
      have heq2 : S.toCombinatorialFoam.outer[(0 + 1) % S.outerVertList.length]'
          (by rw [hlen]; exact Nat.mod_lt _ hpos) =
          (S.outerVertList.map S.ruptureGraphIso)[(0 + 1) % S.outerVertList.length]'
            (by rw [List.length_map]; exact Nat.mod_lt _ hpos) :=
        list_getElem_congr rfl _ _
      rw [heq1, heq2, List.getElem_map]
  change Quotient.mk (Equiv.Perm.SameCycle.setoid S.toCombinatorialFoam.M.facePerm)
      (PlanarMap.dartEquivOfIso S.ruptureGraphIso S.outerDartPlanar) =
    S.toCombinatorialFoam.outerFace
  rw [hcd, CombinatorialFoam.outerFace_def]

/-- Finite set of inner faces of `S.planarMap` (all faces other than the outer face). -/
noncomputable def innerFacesP (S : RuptureSite) : Finset (FaceId S.planarMap) :=
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Finite S.SurvDart := Subtype.finite
  have _ : Finite S.graph.Dart := Finite.of_injective _ S.dartEquiv.injective
  have _ : Finite (FaceId S.planarMap) := Finite.of_surjective _ Quotient.exists_rep
  have _ : Fintype (FaceId S.planarMap) := Fintype.ofFinite (FaceId S.planarMap)
  have _ := Classical.propDecidable
  Finset.univ.filter fun f ↦ f ≠ Quotient.mk _ S.outerDartPlanar

theorem mem_innerFacesP_iff (S : RuptureSite) (f : FaceId S.planarMap) :
    f ∈ S.innerFacesP ↔ f ≠ Quotient.mk _ S.outerDartPlanar := by
  classical
  simp only [innerFacesP, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma innerFaceSizes_eq_planar_priv (S : RuptureSite) :
    S.toCombinatorialFoam.innerFaceSizes = S.innerFacesP.val.map (faceSize S.planarMap) := by
  classical
  have _ : Fintype S.VertSet := Fintype.ofEquiv _ S.vertEquivFinset.symm
  have _ : Finite S.VertSet := Finite.of_fintype _
  have _ : Finite S.vertsFinset := Finset.finite_toSet _
  have _ : Finite S.SurvDart := Subtype.finite
  have _ : Finite S.graph.Dart := Finite.of_injective _ S.dartEquiv.injective
  have _ : Finite S.ruptureGraph.Dart := S.rupturePlanarMap.finite_dart
  let e : FaceId S.planarMap ≃ FaceId S.toCombinatorialFoam.M :=
    isoFaceEquiv S.ruptureGraphIso S.planarMap
  have hmap : S.toCombinatorialFoam.innerFaces = S.innerFacesP.map e.toEmbedding := by
    ext q
    simp only [CombinatorialFoam.mem_innerFaces_iff, Finset.mem_map, Equiv.coe_toEmbedding,
      mem_innerFacesP_iff]
    constructor
    · intro hq
      refine ⟨e.symm q, fun heq ↦ hq ?_, e.apply_symm_apply q⟩
      rw [← S.isoFaceEquiv_outerFacePlanar, ← heq]
      exact (e.apply_symm_apply q).symm
    · rintro ⟨f, hf, rfl⟩ heq
      exact hf (e.injective (heq.trans S.isoFaceEquiv_outerFacePlanar.symm))
  change S.toCombinatorialFoam.innerFaces.val.map (faceSize S.toCombinatorialFoam.M) = _
  rw [hmap, Finset.map_val, Multiset.map_map]
  congr 1; funext f
  exact faceSize_ofIso S.ruptureGraphIso S.planarMap f

theorem innerFaceSizes_eq_planar (S : RuptureSite) :
    S.toCombinatorialFoam.innerFaceSizes = S.innerFacesP.val.map (faceSize S.planarMap) :=
  S.innerFaceSizes_eq_planar_priv

end RuptureSite

end Papers.arxiv_2101_00966
