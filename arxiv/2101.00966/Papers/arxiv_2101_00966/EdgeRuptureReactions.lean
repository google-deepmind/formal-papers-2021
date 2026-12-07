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

public import Papers.arxiv_2101_00966.EdgeRuptureFaces

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

import all Papers.arxiv_2101_00966.CombinatorialFoam
import all Papers.arxiv_2101_00966.EdgeRupture
import all Papers.arxiv_2101_00966.EdgeRuptureFaces
import all Papers.arxiv_2101_00966.EdgeRuptureOuter
import all Papers.arxiv_2101_00966.EdgeRuptureRealizability
import all Papers.arxiv_2101_00966.EdgeRuptureSurgery
import all Papers.arxiv_2101_00966.SimpleFoam

/-!
# Edge-Rupture Reaction Classification and Figure 3(b) Orientation (`arXiv:2101.00966v2`, §2.3)

Completes the face-multiset analysis of `edgeRupture`:

1. **Remaining-face bijection**: `remFaceEquiv` and `remPost_faceSizes_eq_remOrig` identifying all
   non-neighbor inner faces of `edgeRupture 𝒢 e` with unchanged side counts.
2. **Lemma 2 (`reacttypes`) and boundary side-sum law**: exact decomposition of `innerFaceSizes`
   across the three boundary regimes (`b = 0, 1, 2` endpoints on `∂S`) and the universal side-sum
   identity `ΔS = b - 6` (`edgeRupture_sideSumFoam_diff`).
3. **Figure 3(b) orientation alignment**: proves `(v₁ → v₂)` lies in `f₂'` (`yv1_mem_f2'`) and
   `(v₂ → v₁)` lies in `f₃'` (`yv2_mem_f3'`, `edgeRupture_fig3b_darts`), refuting the reversed
   printed cycle `[v₂, v₁, A₃]` in Eq. (`facerepend`).

## Source correspondence

- `manuscript.tex:664-696` (Definition 7 `rupdef2`, `facerepend`, Lemma 2 `reacttypes`, Eq.
  (`intreact`)–(`twobdryreact`)): `edgeRupture_reacttypes`, `edgeRupture_sideSumFoam_diff`,
  `edgeRupture_fig3b_darts`.

## Formalization notes

- `manuscript.tex:664` (`facerepend`) prints `f₂' = [v₂, v₁, A₃]` whereas Figure 3(b)
  (`configs3.eps`) has `[v₁, v₂, A₃]` (`edgeRupture_fig3b_darts`).
-/

public section

namespace Papers.arxiv_2101_00966

open Equiv Function SimpleGraph TauCeti

/-! ### 1. Remaining-Face Bijection -/

namespace RuptureSite

private abbrev f3Orig (S : RuptureSite) : FaceId S.𝒢.M := Quotient.mk _ S.d
private abbrev f4Orig (S : RuptureSite) : FaceId S.𝒢.M := Quotient.mk _ S.d.symm
private abbrev f1Orig (S : RuptureSite) : FaceId S.𝒢.M := Quotient.mk _ S.yu2.1
private abbrev f2Orig (S : RuptureSite) : FaceId S.𝒢.M := Quotient.mk _ S.yv1.1

private noncomputable abbrev f3Post (S : RuptureSite) : FaceId S.planarMap :=
  Quotient.mk _ (S.outDart S.yu1)
private noncomputable abbrev f1Post (S : RuptureSite) : FaceId S.planarMap :=
  Quotient.mk _ (S.outDart S.yu2)
private noncomputable abbrev f2Post (S : RuptureSite) : FaceId S.planarMap :=
  Quotient.mk _ (S.outDart S.yv1)

private lemma finite_graph_dart (S : RuptureSite) : Finite S.graph.Dart :=
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Finite S.SurvDart := Subtype.finite
  Finite.of_injective _ S.dartEquiv.injective

private lemma inDart_outDart_val (S : RuptureSite) (y : S.SurvDart) :
    (S.inDart (S.outDart y)).1 = y.1 := by
  have h : S.inDart (S.outDart y) = y := by
    rw [← S.dartEquiv_apply, ← S.dartEquiv_symm_apply, S.dartEquiv.apply_symm_apply]
  exact congrArg Subtype.val h

private lemma sameFace_yu1_d (S : RuptureSite) : S.𝒢.M.SameFace S.yu1.1 S.d := by
  have hyu1 : S.yu1.1 = ⟨(u1OfDart S.𝒢.M S.d, S.d.fst), (adj_u1OfDart S.𝒢.M S.d).symm⟩ := by
    apply Dart.ext; refine Prod.ext ?_ S.yu1_snd_eq
    rw [S.yu1_fst_eq, S.u1'_val]
  exact ⟨1, by rw [zpow_one, hyu1, facePerm_u1_eq]⟩

private lemma sameFace_yv2_d_symm (S : RuptureSite) : S.𝒢.M.SameFace S.yv2.1 S.d.symm := by
  have h1 := S.symmSite.sameFace_yu1_d
  have hy : S.yv2.1 = S.symmSite.yu1.1 := Dart.ext _ _ (Prod.ext rfl rfl)
  rw [hy]
  exact h1

private lemma f3Post_mem_innerFacesP (S : RuptureSite) : S.f3Post ∈ S.innerFacesP := by
  rw [mem_innerFacesP_iff]
  intro heq
  have hsf := (S.sameFace_outerDartPlanar_iff (S.outDart S.yu1)).mp (Quotient.exact heq)
  rw [S.inDart_outDart_val] at hsf
  exact S.d_not_outerFace ((Quotient.sound S.sameFace_yu1_d).symm.trans hsf)

private lemma f1Post_mem_innerFacesP_iff (S : RuptureSite) :
    S.f1Post ∈ S.innerFacesP ↔ S.d.fst ∉ S.𝒢.outer := by
  rw [mem_innerFacesP_iff, not_iff_not]
  change Quotient.mk _ (S.outDart S.yu2) = Quotient.mk _ S.outerDartPlanar ↔ _
  rw [Quotient.eq]
  change S.planarMap.SameFace (S.outDart S.yu2) S.outerDartPlanar ↔ _
  rw [S.sameFace_outerDartPlanar_iff, S.inDart_outDart_val, S.f1_eq_outerFace_iff]

private lemma f2Post_mem_innerFacesP_iff (S : RuptureSite) :
    S.f2Post ∈ S.innerFacesP ↔ S.d.snd ∉ S.𝒢.outer := by
  rw [mem_innerFacesP_iff, not_iff_not]
  change Quotient.mk _ (S.outDart S.yv1) = Quotient.mk _ S.outerDartPlanar ↔ _
  rw [Quotient.eq]
  change S.planarMap.SameFace (S.outDart S.yv1) S.outerDartPlanar ↔ _
  rw [S.sameFace_outerDartPlanar_iff, S.inDart_outDart_val, S.f2_eq_outerFace_iff]

private lemma f3Post_ne_f1Post (S : RuptureSite) : S.f3Post ≠ S.f1Post := by
  intro heq
  have hsf := (S.sameFace_planarMap_iff_orig (S.outDart S.yu1) (S.outDart S.yu2)).mp
    (Quotient.exact heq)
  rw [S.inDart_outDart_val, S.inDart_outDart_val] at hsf
  have info := S.four_faces_distinct_info
  rcases hsf with h | ⟨-, h2 | h2⟩
  · exact info.2.2.2.1 ((Quotient.sound h).symm.trans (Quotient.sound S.sameFace_yu1_d))
  · exact info.2.2.2.1 (Quotient.sound h2)
  · exact info.2.2.2.2.1 (Quotient.sound h2)

private lemma f3Post_ne_f2Post (S : RuptureSite) : S.f3Post ≠ S.f2Post := by
  intro heq
  have hsf := (S.sameFace_planarMap_iff_orig (S.outDart S.yu1) (S.outDart S.yv1)).mp
    (Quotient.exact heq)
  rw [S.inDart_outDart_val, S.inDart_outDart_val] at hsf
  have info := S.four_faces_distinct_info
  rcases hsf with h | ⟨-, h2 | h2⟩
  · exact info.2.2.2.2.2.1 ((Quotient.sound h).symm.trans (Quotient.sound S.sameFace_yu1_d))
  · exact info.2.2.2.2.2.1 (Quotient.sound h2)
  · exact info.2.2.2.2.2.2.1 (Quotient.sound h2)

private lemma f1Post_ne_f2Post (S : RuptureSite) (h1 : S.d.fst ∉ S.𝒢.outer)
    (h2 : S.d.snd ∉ S.𝒢.outer) : S.f1Post ≠ S.f2Post := by
  intro heq
  have hsf := (S.sameFace_planarMap_iff_orig (S.outDart S.yu2) (S.outDart S.yv1)).mp
    (Quotient.exact heq)
  rw [S.inDart_outDart_val, S.inDart_outDart_val] at hsf
  have info := S.four_faces_distinct_info
  rcases hsf with h | ⟨h1a | h1b, -⟩
  · exact info.2.2.2.2.2.2.2 h1 h2 (Quotient.sound h)
  · exact info.2.2.2.1 (Quotient.sound h1a)
  · exact info.2.2.2.2.1 (Quotient.sound h1b)

private noncomputable def remOrig (S : RuptureSite) : Finset (FaceId S.𝒢.M) :=
  have _ := Classical.propDecidable
  S.𝒢.innerFaces.filter fun f ↦ f ≠ S.f3Orig ∧ f ≠ S.f4Orig ∧ f ≠ S.f1Orig ∧ f ≠ S.f2Orig

private noncomputable def remPost (S : RuptureSite) : Finset (FaceId S.planarMap) :=
  have _ := Classical.propDecidable
  S.innerFacesP.filter fun q ↦ q ≠ S.f3Post ∧ q ≠ S.f1Post ∧ q ≠ S.f2Post

private lemma mem_remOrig_iff (S : RuptureSite) (f : FaceId S.𝒢.M) :
    f ∈ S.remOrig ↔
      f ∈ S.𝒢.innerFaces ∧ f ≠ S.f3Orig ∧ f ≠ S.f4Orig ∧ f ≠ S.f1Orig ∧ f ≠ S.f2Orig := by
  classical
  simp only [remOrig, Finset.mem_filter]

private lemma mem_remPost_iff (S : RuptureSite) (q : FaceId S.planarMap) :
    q ∈ S.remPost ↔
      q ∈ S.innerFacesP ∧ q ≠ S.f3Post ∧ q ≠ S.f1Post ∧ q ≠ S.f2Post := by
  classical
  simp only [remPost, Finset.mem_filter]

private lemma nonSurvDartsInFace_eq_empty_of_mem_remOrig {S : RuptureSite} {f : FaceId S.𝒢.M}
    (hf : f ∈ S.remOrig) : S.nonSurvDartsInFace f = ∅ := by
  classical
  rw [mem_remOrig_iff] at hf
  rw [S.nonSurv_partition]
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  intro hz hq
  have hqu := S.nonSurv_quots
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hf.2.1 hq.symm
  · exact hf.2.1 (hq.symm.trans hqu.1)
  · exact hf.2.2.1 hq.symm
  · exact hf.2.2.1 (hq.symm.trans hqu.2.1)
  · exact hf.2.2.2.1 (hq.symm.trans hqu.2.2.1)
  · exact hf.2.2.2.2 (hq.symm.trans hqu.2.2.2)

private lemma remOrig_exists_dart {S : RuptureSite} {f : FaceId S.𝒢.M} (hf : f ∈ S.remOrig) :
    ∃ x : S.graph.Dart,
      Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 = f := by
  have hc := S.survCard_add_nonSurv f
  rw [S.nonSurvDartsInFace_eq_empty_of_mem_remOrig hf, Finset.card_empty, add_zero] at hc
  have hpos : 0 < Nat.card {x : S.graph.Dart //
      Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 = f} := by
    rw [hc]; exact faceSize_pos S.𝒢.M f
  obtain ⟨⟨x, hx⟩, _⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨x, hx⟩

private lemma inDart_mem_remOrig_of_mem_remPost {S : RuptureSite} {q : FaceId S.planarMap}
    (hq : q ∈ S.remPost) {x : S.graph.Dart}
    (hx : Quotient.mk (Equiv.Perm.SameCycle.setoid S.planarMap.facePerm) x = q) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 ∈ S.remOrig := by
  rw [mem_remPost_iff, mem_innerFacesP_iff] at hq
  rw [mem_remOrig_iff, CombinatorialFoam.mem_innerFaces_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hsf := (S.sameFace_outerDartPlanar_iff x).mpr heq
    exact hq.1 (hx.symm.trans (Quotient.sound hsf))
  · intro heq
    have h1 : S.𝒢.M.SameFace (S.inDart x).1 S.d := Quotient.exact heq
    have h2 : S.𝒢.M.SameFace (S.inDart (S.outDart S.yu1)).1 S.d := by
      rw [S.inDart_outDart_val]; exact S.sameFace_yu1_d
    have hsf := (S.sameFace_planarMap_iff_orig x (S.outDart S.yu1)).mpr
      (Or.inr ⟨Or.inl h1, Or.inl h2⟩)
    exact hq.2.1 (hx.symm.trans (Quotient.sound hsf))
  · intro heq
    have h1 : S.𝒢.M.SameFace (S.inDart x).1 S.d.symm := Quotient.exact heq
    have h2 : S.𝒢.M.SameFace (S.inDart (S.outDart S.yu1)).1 S.d := by
      rw [S.inDart_outDart_val]; exact S.sameFace_yu1_d
    have hsf := (S.sameFace_planarMap_iff_orig x (S.outDart S.yu1)).mpr
      (Or.inr ⟨Or.inr h1, Or.inl h2⟩)
    exact hq.2.1 (hx.symm.trans (Quotient.sound hsf))
  · intro heq
    have h1 : S.𝒢.M.SameFace (S.inDart x).1 (S.inDart (S.outDart S.yu2)).1 := by
      rw [S.inDart_outDart_val]; exact Quotient.exact heq
    have hsf := (S.sameFace_planarMap_iff_orig x (S.outDart S.yu2)).mpr (Or.inl h1)
    exact hq.2.2.1 (hx.symm.trans (Quotient.sound hsf))
  · intro heq
    have h1 : S.𝒢.M.SameFace (S.inDart x).1 (S.inDart (S.outDart S.yv1)).1 := by
      rw [S.inDart_outDart_val]; exact Quotient.exact heq
    have hsf := (S.sameFace_planarMap_iff_orig x (S.outDart S.yv1)).mpr (Or.inl h1)
    exact hq.2.2.2 (hx.symm.trans (Quotient.sound hsf))

private lemma mk_planar_mem_remPost_of_mem_remOrig {S : RuptureSite} {f : FaceId S.𝒢.M}
    (hf : f ∈ S.remOrig) {x : S.graph.Dart}
    (hx : Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 = f) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid S.planarMap.facePerm) x ∈ S.remPost := by
  rw [mem_remOrig_iff, CombinatorialFoam.mem_innerFaces_iff] at hf
  rw [mem_remPost_iff, mem_innerFacesP_iff]
  have hnot : ¬ (S.𝒢.M.SameFace (S.inDart x).1 S.d ∨
      S.𝒢.M.SameFace (S.inDart x).1 S.d.symm) := by
    rintro (h | h)
    · exact hf.2.1 (hx.symm.trans (Quotient.sound h))
    · exact hf.2.2.1 (hx.symm.trans (Quotient.sound h))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hsf := (S.sameFace_outerDartPlanar_iff x).mp (Quotient.exact heq)
    exact hf.1 (hx.symm.trans hsf)
  · intro heq
    rcases (S.sameFace_planarMap_iff_orig x (S.outDart S.yu1)).mp (Quotient.exact heq) with
      h | ⟨hno, -⟩
    · rw [S.inDart_outDart_val] at h
      exact hf.2.1 (hx.symm.trans ((Quotient.sound h).trans (Quotient.sound S.sameFace_yu1_d)))
    · exact hnot hno
  · intro heq
    rcases (S.sameFace_planarMap_iff_orig x (S.outDart S.yu2)).mp (Quotient.exact heq) with
      h | ⟨hno, -⟩
    · rw [S.inDart_outDart_val] at h
      exact hf.2.2.2.1 (hx.symm.trans (Quotient.sound h))
    · exact hnot hno
  · intro heq
    rcases (S.sameFace_planarMap_iff_orig x (S.outDart S.yv1)).mp (Quotient.exact heq) with
      h | ⟨hno, -⟩
    · rw [S.inDart_outDart_val] at h
      exact hf.2.2.2.2 (hx.symm.trans (Quotient.sound h))
    · exact hnot hno

private noncomputable def remFaceEquiv (S : RuptureSite) : S.remOrig ≃ S.remPost where
  toFun f :=
    let x := Classical.choose (S.remOrig_exists_dart f.2)
    ⟨Quotient.mk _ x, S.mk_planar_mem_remPost_of_mem_remOrig f.2
      (Classical.choose_spec (S.remOrig_exists_dart f.2))⟩
  invFun q :=
    let x := Classical.choose (Quotient.exists_rep q.1)
    ⟨Quotient.mk _ (S.inDart x).1, S.inDart_mem_remOrig_of_mem_remPost q.2
      (Classical.choose_spec (Quotient.exists_rep q.1))⟩
  left_inv f := by
    apply Subtype.ext
    set x := Classical.choose (S.remOrig_exists_dart f.2)
    have hx : Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 = f.1 :=
      Classical.choose_spec (S.remOrig_exists_dart f.2)
    set q : S.remPost := ⟨Quotient.mk _ x,
      S.mk_planar_mem_remPost_of_mem_remOrig f.2 hx⟩
    set y := Classical.choose (Quotient.exists_rep q.1)
    have hy : Quotient.mk (Equiv.Perm.SameCycle.setoid S.planarMap.facePerm) y = q.1 :=
      Classical.choose_spec (Quotient.exists_rep q.1)
    have hsfP : S.planarMap.SameFace y x := Quotient.exact hy
    rcases (S.sameFace_planarMap_iff_orig y x).mp hsfP with h | ⟨-, hxno⟩
    · exact (Quotient.sound h).trans hx
    · have hf := (S.mem_remOrig_iff f.1).mp f.2
      rcases hxno with h | h
      · exact (hf.2.1 (hx.symm.trans (Quotient.sound h))).elim
      · exact (hf.2.2.1 (hx.symm.trans (Quotient.sound h))).elim
  right_inv q := by
    apply Subtype.ext
    set y := Classical.choose (Quotient.exists_rep q.1)
    have hy : Quotient.mk (Equiv.Perm.SameCycle.setoid S.planarMap.facePerm) y = q.1 :=
      Classical.choose_spec (Quotient.exists_rep q.1)
    set f : S.remOrig := ⟨Quotient.mk _ (S.inDart y).1,
      S.inDart_mem_remOrig_of_mem_remPost q.2 hy⟩
    set x := Classical.choose (S.remOrig_exists_dart f.2)
    have hx : Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 = f.1 :=
      Classical.choose_spec (S.remOrig_exists_dart f.2)
    have hsfG : S.𝒢.M.SameFace (S.inDart x).1 (S.inDart y).1 := Quotient.exact hx
    exact (Quotient.sound ((S.sameFace_planarMap_iff_orig x y).mpr (Or.inl hsfG))).trans hy

private lemma faceSize_remFaceEquiv (S : RuptureSite) (f : S.remOrig) :
    faceSize S.planarMap (S.remFaceEquiv f).1 = faceSize S.𝒢.M f.1 := by
  classical
  have _ := S.finite_graph_dart
  have _ : Fintype S.graph.Dart := Fintype.ofFinite S.graph.Dart
  set x := Classical.choose (S.remOrig_exists_dart f.2)
  have hx : Quotient.mk (Equiv.Perm.SameCycle.setoid S.𝒢.M.facePerm) (S.inDart x).1 = f.1 :=
    Classical.choose_spec (S.remOrig_exists_dart f.2)
  have hf := (S.mem_remOrig_iff f.1).mp f.2
  have hxno : ¬ (S.𝒢.M.SameFace (S.inDart x).1 S.d ∨
      S.𝒢.M.SameFace (S.inDart x).1 S.d.symm) := by
    rintro (h | h)
    · exact hf.2.1 (hx.symm.trans (Quotient.sound h))
    · exact hf.2.2.1 (hx.symm.trans (Quotient.sound h))
  have hc := S.survCard_add_nonSurv f.1
  rw [S.nonSurvDartsInFace_eq_empty_of_mem_remOrig f.2, Finset.card_empty, add_zero] at hc
  change faceSize S.planarMap (Quotient.mk _ x) = faceSize S.𝒢.M f.1
  rw [faceSize_eq_card_sameFace, ← hc, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [S.sameFace_planarMap_iff_orig]
  constructor
  · rintro (h | ⟨hno, -⟩)
    · exact (Quotient.sound h.symm).trans hx
    · exact (hxno hno).elim
  · intro hz
    exact Or.inl (Quotient.exact (hx.trans hz.symm))

private lemma remPost_faceSizes_eq_remOrig (S : RuptureSite) :
    S.remPost.val.map (faceSize S.planarMap) = S.remOrig.val.map (faceSize S.𝒢.M) := by
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ := S.finite_graph_dart
  let emb : S.remOrig ↪ FaceId S.planarMap :=
    ⟨fun a ↦ (S.remFaceEquiv a).1, fun a b h ↦ S.remFaceEquiv.injective (Subtype.ext h)⟩
  have hmap : S.remOrig.attach.map emb = S.remPost := by
    ext q
    simp only [Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact (S.remFaceEquiv a).2
    · intro hq
      refine ⟨S.remFaceEquiv.symm ⟨q, hq⟩, ?_⟩
      exact congrArg Subtype.val (S.remFaceEquiv.apply_symm_apply ⟨q, hq⟩)
  rw [← hmap, Finset.map_val, Multiset.map_map]
  have hfun : (faceSize S.planarMap ∘ emb) = fun a : S.remOrig ↦ faceSize S.𝒢.M a.1 :=
    funext fun a ↦ S.faceSize_remFaceEquiv a
  rw [hfun]
  have hsrc : S.remOrig.val.map (faceSize S.𝒢.M) =
      S.remOrig.attach.val.map (fun a : S.remOrig ↦ faceSize S.𝒢.M a.1) := by
    conv_lhs => rw [← Finset.attach_map_val (s := S.remOrig), Finset.map_val, Multiset.map_map]
    rfl
  rw [hsrc]

private lemma four_lt_sum_edge_of_rupturable (S : RuptureSite) :
    3 ≤ faceSize S.𝒢.M S.f3Orig ∧ 3 ≤ faceSize S.𝒢.M S.f4Orig ∧
      (4 ≤ faceSize S.𝒢.M S.f3Orig ∨ 4 ≤ faceSize S.𝒢.M S.f4Orig) := by
  have h3 := three_le_faceSize_of_cubic S.𝒢.cubic S.𝒢.M S.f3Orig
  have h4 := three_le_faceSize_of_cubic S.𝒢.cubic S.𝒢.M S.f4Orig
  obtain ⟨f, hfE, hf4⟩ := ((isRupturable_def _ _).mp S.rupturable).2.2.1
  rw [mem_edgeNeighbors_iff] at hfE
  obtain ⟨d', hd', rfl⟩ := hfE.2
  rcases Sym2.eq_iff.mp hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : d' = S.d := Dart.ext _ _ (Prod.ext h1 h2)
    exact ⟨h3, h4, Or.inl (by change 4 ≤ faceSize S.𝒢.M (Quotient.mk _ S.d); rw [← hd]; exact hf4)⟩
  · have hd : d' = S.d.symm := Dart.ext _ _ (Prod.ext h1 h2)
    exact ⟨h3, h4, Or.inr
      (by change 4 ≤ faceSize S.𝒢.M (Quotient.mk _ S.d.symm); rw [← hd]; exact hf4)⟩

private lemma four_le_f1_of_not_outer (S : RuptureSite) (h : S.d.fst ∉ S.𝒢.outer) :
    4 ≤ faceSize S.𝒢.M S.f1Orig :=
  ((isRupturable_def _ _).mp S.rupturable).2.1 S.f1Orig (S.f1_mem_vertexNeighbors h)

private lemma four_le_f2_of_not_outer (S : RuptureSite) (h : S.d.snd ∉ S.𝒢.outer) :
    4 ≤ faceSize S.𝒢.M S.f2Orig :=
  ((isRupturable_def _ _).mp S.rupturable).2.1 S.f2Orig (S.f2_mem_vertexNeighbors h)

private lemma f3Orig_mem_innerFaces (S : RuptureSite) : S.f3Orig ∈ S.𝒢.innerFaces :=
  (CombinatorialFoam.mem_innerFaces_iff _ _).mpr S.four_faces_distinct_info.2.1

private lemma f4Orig_mem_innerFaces (S : RuptureSite) : S.f4Orig ∈ S.𝒢.innerFaces :=
  (CombinatorialFoam.mem_innerFaces_iff _ _).mpr S.four_faces_distinct_info.2.2.1

private lemma innerFaces_eq_interior (S : RuptureSite)
    [DecidableEq (FaceId S.𝒢.M)] [DecidableEq (FaceId S.planarMap)]
    (h1 : S.d.fst ∉ S.𝒢.outer) (h2 : S.d.snd ∉ S.𝒢.outer) :
    S.𝒢.innerFaces =
      insert S.f3Orig (insert S.f4Orig (insert S.f1Orig (insert S.f2Orig S.remOrig))) ∧
    S.innerFacesP = insert S.f3Post (insert S.f1Post (insert S.f2Post S.remPost)) := by
  have hf1_in : S.f1Orig ∈ S.𝒢.innerFaces :=
    (CombinatorialFoam.mem_innerFaces_iff _ _).mpr (S.f1_eq_outerFace_iff.not.mpr h1)
  have hf2_in : S.f2Orig ∈ S.𝒢.innerFaces :=
    (CombinatorialFoam.mem_innerFaces_iff _ _).mpr (S.f2_eq_outerFace_iff.not.mpr h2)
  refine ⟨?_, ?_⟩
  · ext f
    simp only [Finset.mem_insert, mem_remOrig_iff]
    constructor
    · intro hf
      by_cases c3 : f = S.f3Orig
      · exact Or.inl c3
      · by_cases c4 : f = S.f4Orig
        · exact Or.inr (Or.inl c4)
        · by_cases c1 : f = S.f1Orig
          · exact Or.inr (Or.inr (Or.inl c1))
          · by_cases c2 : f = S.f2Orig
            · exact Or.inr (Or.inr (Or.inr (Or.inl c2)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, c3, c4, c1, c2⟩)))
    · rintro (rfl | rfl | rfl | rfl | ⟨hf, -⟩)
      · exact S.f3Orig_mem_innerFaces
      · exact S.f4Orig_mem_innerFaces
      · exact hf1_in
      · exact hf2_in
      · exact hf
  · ext q
    simp only [Finset.mem_insert, mem_remPost_iff]
    constructor
    · intro hq
      by_cases c3 : q = S.f3Post
      · exact Or.inl c3
      · by_cases c1 : q = S.f1Post
        · exact Or.inr (Or.inl c1)
        · by_cases c2 : q = S.f2Post
          · exact Or.inr (Or.inr (Or.inl c2))
          · exact Or.inr (Or.inr (Or.inr ⟨hq, c3, c1, c2⟩))
    · rintro (rfl | rfl | rfl | ⟨hq, -⟩)
      · exact S.f3Post_mem_innerFacesP
      · exact S.f1Post_mem_innerFacesP_iff.mpr h1
      · exact S.f2Post_mem_innerFacesP_iff.mpr h2
      · exact hq

private lemma innerFaces_eq_fst_bdry (S : RuptureSite)
    [DecidableEq (FaceId S.𝒢.M)] [DecidableEq (FaceId S.planarMap)]
    (h1 : S.d.fst ∈ S.𝒢.outer) (h2 : S.d.snd ∉ S.𝒢.outer) :
    S.𝒢.innerFaces = insert S.f3Orig (insert S.f4Orig (insert S.f2Orig S.remOrig)) ∧
    S.innerFacesP = insert S.f3Post (insert S.f2Post S.remPost) := by
  have hf1_out : S.f1Orig = S.𝒢.outerFace := S.f1_eq_outerFace_iff.mpr h1
  have hf1p_out : S.f1Post ∉ S.innerFacesP :=
    (S.f1Post_mem_innerFacesP_iff).not.mpr (not_not.mpr h1)
  have hf2_in : S.f2Orig ∈ S.𝒢.innerFaces :=
    (CombinatorialFoam.mem_innerFaces_iff _ _).mpr (S.f2_eq_outerFace_iff.not.mpr h2)
  refine ⟨?_, ?_⟩
  · ext f
    simp only [Finset.mem_insert, mem_remOrig_iff]
    constructor
    · intro hf
      have hf1 : f ≠ S.f1Orig := by
        rw [hf1_out]; exact (CombinatorialFoam.mem_innerFaces_iff _ _).mp hf
      by_cases c3 : f = S.f3Orig
      · exact Or.inl c3
      · by_cases c4 : f = S.f4Orig
        · exact Or.inr (Or.inl c4)
        · by_cases c2 : f = S.f2Orig
          · exact Or.inr (Or.inr (Or.inl c2))
          · exact Or.inr (Or.inr (Or.inr ⟨hf, c3, c4, hf1, c2⟩))
    · rintro (rfl | rfl | rfl | ⟨hf, -⟩)
      · exact S.f3Orig_mem_innerFaces
      · exact S.f4Orig_mem_innerFaces
      · exact hf2_in
      · exact hf
  · ext q
    simp only [Finset.mem_insert, mem_remPost_iff]
    constructor
    · intro hq
      have hq1 : q ≠ S.f1Post := fun heq ↦ hf1p_out (heq ▸ hq)
      by_cases c3 : q = S.f3Post
      · exact Or.inl c3
      · by_cases c2 : q = S.f2Post
        · exact Or.inr (Or.inl c2)
        · exact Or.inr (Or.inr ⟨hq, c3, hq1, c2⟩)
    · rintro (rfl | rfl | ⟨hq, -⟩)
      · exact S.f3Post_mem_innerFacesP
      · exact S.f2Post_mem_innerFacesP_iff.mpr h2
      · exact hq

private lemma innerFaces_eq_both_bdry (S : RuptureSite)
    [DecidableEq (FaceId S.𝒢.M)] [DecidableEq (FaceId S.planarMap)]
    (h1 : S.d.fst ∈ S.𝒢.outer) (h2 : S.d.snd ∈ S.𝒢.outer) :
    S.𝒢.innerFaces = insert S.f3Orig (insert S.f4Orig S.remOrig) ∧
    S.innerFacesP = insert S.f3Post S.remPost := by
  have hf1_out : S.f1Orig = S.𝒢.outerFace := S.f1_eq_outerFace_iff.mpr h1
  have hf2_out : S.f2Orig = S.𝒢.outerFace := S.f2_eq_outerFace_iff.mpr h2
  have hf1p_out : S.f1Post ∉ S.innerFacesP :=
    (S.f1Post_mem_innerFacesP_iff).not.mpr (not_not.mpr h1)
  have hf2p_out : S.f2Post ∉ S.innerFacesP :=
    (S.f2Post_mem_innerFacesP_iff).not.mpr (not_not.mpr h2)
  refine ⟨?_, ?_⟩
  · ext f
    simp only [Finset.mem_insert, mem_remOrig_iff]
    constructor
    · intro hf
      have hf1 : f ≠ S.f1Orig := by
        rw [hf1_out]; exact (CombinatorialFoam.mem_innerFaces_iff _ _).mp hf
      have hf2 : f ≠ S.f2Orig := by
        rw [hf2_out]; exact (CombinatorialFoam.mem_innerFaces_iff _ _).mp hf
      by_cases c3 : f = S.f3Orig
      · exact Or.inl c3
      · by_cases c4 : f = S.f4Orig
        · exact Or.inr (Or.inl c4)
        · exact Or.inr (Or.inr ⟨hf, c3, c4, hf1, hf2⟩)
    · rintro (rfl | rfl | ⟨hf, -⟩)
      · exact S.f3Orig_mem_innerFaces
      · exact S.f4Orig_mem_innerFaces
      · exact hf
  · ext q
    simp only [Finset.mem_insert, mem_remPost_iff]
    constructor
    · intro hq
      have hq1 : q ≠ S.f1Post := fun heq ↦ hf1p_out (heq ▸ hq)
      have hq2 : q ≠ S.f2Post := fun heq ↦ hf2p_out (heq ▸ hq)
      by_cases c3 : q = S.f3Post
      · exact Or.inl c3
      · exact Or.inr ⟨hq, c3, hq1, hq2⟩
    · rintro (rfl | ⟨hq, -⟩)
      · exact S.f3Post_mem_innerFacesP
      · exact hq

end RuptureSite

/-! ### 2. Lemma 2 (`reacttypes`) and Boundary Side-Sum Law -/

section Lemma2AndSideSum

private lemma exists_dart_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ∃ d : G.Dart, s(d.fst, d.snd) = e := by
  rcases e with ⟨a, b⟩
  exact ⟨⟨(a, b), he⟩, rfl⟩

/-- Number of boundary endpoints (`∈ ∂S`) of an edge `e` (`0`, `1`, or `2`). -/
noncomputable def bdryEndpointCount (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) : ℕ :=
  have _ : Fintype 𝒢.verts := Finset.fintypeCoeSort 𝒢.verts
  have _ := Classical.propDecidable
  (Finset.univ.filter fun v : 𝒢.verts ↦ v ∈ e ∧ 𝒢.isBoundaryVertex v).card

theorem bdryEndpointCount_eq (𝒢 : CombinatorialFoam) (d : 𝒢.G.Dart) :
    let _ := Classical.propDecidable
    bdryEndpointCount 𝒢 s(d.fst, d.snd) =
      (if 𝒢.isBoundaryVertex d.fst then 1 else 0) +
      (if 𝒢.isBoundaryVertex d.snd then 1 else 0) := by
  classical
  have _ : Fintype 𝒢.verts := Finset.fintypeCoeSort 𝒢.verts
  let A₁ : Finset 𝒢.verts := if 𝒢.isBoundaryVertex d.fst then {d.fst} else ∅
  let A₂ : Finset 𝒢.verts := if 𝒢.isBoundaryVertex d.snd then {d.snd} else ∅
  have hcard : bdryEndpointCount 𝒢 s(d.fst, d.snd) = (A₁ ∪ A₂).card := by
    rw [bdryEndpointCount]
    congr 1; ext v
    simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
      Finset.mem_union]
    constructor
    · rintro ⟨rfl | rfl, hb⟩
      · left; simp [hb]
      · right; simp [hb]
    · rintro (h | h) <;> split_ifs at h with hb
      · rw [Finset.mem_singleton] at h; exact ⟨Or.inl h, h ▸ hb⟩
      · exact (Finset.notMem_empty _ h).elim
      · rw [Finset.mem_singleton] at h; exact ⟨Or.inr h, h ▸ hb⟩
      · exact (Finset.notMem_empty _ h).elim
  rw [hcard, Finset.card_union_of_disjoint]
  · dsimp only [A₁, A₂]; split_ifs <;> simp
  · dsimp only [A₁, A₂]
    by_cases h1 : 𝒢.isBoundaryVertex d.fst <;> by_cases h2 : 𝒢.isBoundaryVertex d.snd <;>
      simp [h1, h2, d.adj.ne]

private lemma map_insert_of_notMem {α β : Type*} [DecidableEq α] (s : Finset α)
    (a : α) (ha : a ∉ s) (g : α → β) :
    (insert a s).val.map g = g a ::ₘ s.val.map g := by
  rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]

/-- **Lemma 2 (`reacttypes`, `manuscript.tex:677-696`)**: edge rupture decomposes `innerFaceSizes`
according to the three boundary regimes (`b = 0, 1, 2` endpoints on `∂S`):
1. `b = 0` (`intreact`): `Cᵢ + Cⱼ ⇀ Cᵢ₊ⱼ₋₄`, `Cₖ ⇀ Cₖ₋₁`, `Cₗ ⇀ Cₗ₋₁`.
2. `b = 1` (`bdryreact`): `Cᵢ + Cⱼ ⇀ Cᵢ₊ⱼ₋₄`, `Cₖ ⇀ Cₖ₋₁`.
3. `b = 2` (`twobdryreact`): `Cᵢ + Cⱼ ⇀ Cᵢ₊ⱼ₋₄`. -/
theorem edgeRupture_reacttypes {𝒢 : CombinatorialFoam} {e : Sym2 𝒢.verts}
    (hmem : e ∈ rupturableEdges 𝒢) :
    bdryEndpointCount 𝒢 e ≤ 2 ∧
    (bdryEndpointCount 𝒢 e = 0 →
      ∃ i j k l : ℕ, ∃ R : Multiset ℕ,
        3 ≤ i ∧ 3 ≤ j ∧ (4 ≤ i ∨ 4 ≤ j) ∧ 4 ≤ k ∧ 4 ≤ l ∧
        𝒢.innerFaceSizes = {i, j, k, l} + R ∧
        (edgeRupture 𝒢 e).innerFaceSizes = {i + j - 4, k - 1, l - 1} + R) ∧
    (bdryEndpointCount 𝒢 e = 1 →
      ∃ i j k : ℕ, ∃ R : Multiset ℕ,
        3 ≤ i ∧ 3 ≤ j ∧ (4 ≤ i ∨ 4 ≤ j) ∧ 4 ≤ k ∧
        𝒢.innerFaceSizes = {i, j, k} + R ∧
        (edgeRupture 𝒢 e).innerFaceSizes = {i + j - 4, k - 1} + R) ∧
    (bdryEndpointCount 𝒢 e = 2 →
      ∃ i j : ℕ, ∃ R : Multiset ℕ,
        3 ≤ i ∧ 3 ≤ j ∧ (4 ≤ i ∨ 4 ≤ j) ∧
        𝒢.innerFaceSizes = {i, j} + R ∧
        (edgeRupture 𝒢 e).innerFaceSizes = {i + j - 4} + R) := by
  classical
  rw [mem_rupturableEdges_iff] at hmem
  obtain ⟨d₀, rfl⟩ := exists_dart_of_mem_edgeSet hmem.1
  have hbc : bdryEndpointCount 𝒢 s(d₀.fst, d₀.snd) =
      (if d₀.fst ∈ 𝒢.outer then 1 else 0) + (if d₀.snd ∈ 𝒢.outer then 1 else 0) := by
    rw [bdryEndpointCount_eq]
    by_cases h1 : d₀.fst ∈ 𝒢.outer <;> by_cases h2 : d₀.snd ∈ 𝒢.outer <;>
      simp [CombinatorialFoam.isBoundaryVertex_def, h1, h2]
  have hle2 : bdryEndpointCount 𝒢 s(d₀.fst, d₀.snd) ≤ 2 := by
    rw [hbc]; split_ifs <;> omega
  refine ⟨hle2, fun hb0 ↦ ?_, fun hb1 ↦ ?_, fun hb2 ↦ ?_⟩
  · have hno1 : d₀.fst ∉ 𝒢.outer := by
      intro h; rw [hbc] at hb0; simp [h] at hb0
    have hno2 : d₀.snd ∉ 𝒢.outer := by
      intro h; rw [hbc] at hb0; simp [h] at hb0
    let S : RuptureSite := ⟨𝒢, d₀, hmem.2⟩
    have info := S.four_faces_distinct_info
    have hpart := S.innerFaces_eq_interior hno1 hno2
    have hsz := S.four_lt_sum_edge_of_rupturable
    have hk4 := S.four_le_f1_of_not_outer hno1
    have hl4 := S.four_le_f2_of_not_outer hno2
    refine ⟨faceSize 𝒢.M S.f3Orig, faceSize 𝒢.M S.f4Orig,
      faceSize 𝒢.M S.f1Orig, faceSize 𝒢.M S.f2Orig,
      S.remOrig.val.map (faceSize 𝒢.M), hsz.1, hsz.2.1, hsz.2.2, hk4, hl4, ?_, ?_⟩
    · change S.𝒢.innerFaces.val.map (faceSize S.𝒢.M) = _
      rw [hpart.1,
        map_insert_of_notMem _ S.f3Orig (by simp [RuptureSite.mem_remOrig_iff, info.1,
          info.2.2.2.1.symm, info.2.2.2.2.2.1.symm]),
        map_insert_of_notMem _ S.f4Orig (by simp [RuptureSite.mem_remOrig_iff,
          info.2.2.2.2.1.symm, info.2.2.2.2.2.2.1.symm]),
        map_insert_of_notMem _ S.f1Orig (by simp [RuptureSite.mem_remOrig_iff,
          info.2.2.2.2.2.2.2 hno1 hno2]),
        map_insert_of_notMem _ S.f2Orig (by simp [RuptureSite.mem_remOrig_iff])]
      simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      dsimp only [S]
    · rw [edgeRupture_eq_toCombinatorialFoam hmem.2, S.innerFaceSizes_eq_planar, hpart.2,
        map_insert_of_notMem _ S.f3Post (by simp [RuptureSite.mem_remPost_iff,
          S.f3Post_ne_f1Post, S.f3Post_ne_f2Post]),
        map_insert_of_notMem _ S.f1Post (by simp [RuptureSite.mem_remPost_iff,
          S.f1Post_ne_f2Post hno1 hno2]),
        map_insert_of_notMem _ S.f2Post (by simp [RuptureSite.mem_remPost_iff])]
      have h3 : faceSize S.planarMap S.f3Post + 4 =
          faceSize 𝒢.M S.f3Orig + faceSize 𝒢.M S.f4Orig := S.faceSize_f3'
      have h1 : faceSize S.planarMap S.f1Post + 1 = faceSize 𝒢.M S.f1Orig := S.faceSize_f1' hno1
      have h2 : faceSize S.planarMap S.f2Post + 1 = faceSize 𝒢.M S.f2Orig := S.faceSize_f2' hno2
      rw [S.remPost_faceSizes_eq_remOrig]
      have ha : faceSize S.planarMap S.f3Post =
          faceSize 𝒢.M S.f3Orig + faceSize 𝒢.M S.f4Orig - 4 := by omega
      have hb' : faceSize S.planarMap S.f1Post = faceSize 𝒢.M S.f1Orig - 1 := by omega
      have hc' : faceSize S.planarMap S.f2Post = faceSize 𝒢.M S.f2Orig - 1 := by omega
      rw [ha, hb', hc']
      simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      dsimp only [S]
  · have hcases : (d₀.fst ∈ 𝒢.outer ∧ d₀.snd ∉ 𝒢.outer) ∨
        (d₀.fst ∉ 𝒢.outer ∧ d₀.snd ∈ 𝒢.outer) := by
      rw [hbc] at hb1
      by_cases ha : d₀.fst ∈ 𝒢.outer <;> by_cases hb : d₀.snd ∈ 𝒢.outer <;>
        simp [ha, hb] at hb1 ⊢
    suffices ∀ (d : 𝒢.G.Dart) (hrup : IsRupturable 𝒢 s(d.fst, d.snd)),
        d.fst ∈ 𝒢.outer → d.snd ∉ 𝒢.outer →
        ∃ i j k : ℕ, ∃ R : Multiset ℕ,
          3 ≤ i ∧ 3 ≤ j ∧ (4 ≤ i ∨ 4 ≤ j) ∧ 4 ≤ k ∧
          𝒢.innerFaceSizes = {i, j, k} + R ∧
          (edgeRupture 𝒢 s(d.fst, d.snd)).innerFaceSizes = {i + j - 4, k - 1} + R by
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact this d₀ hmem.2 ha hb
      · rw [show s(d₀.fst, d₀.snd) = s(d₀.symm.fst, d₀.symm.snd) from Sym2.eq_swap] at hmem ⊢
        exact this d₀.symm hmem.2 hb ha
    intro d hrup hd1 hd2
    let S : RuptureSite := ⟨𝒢, d, hrup⟩
    have info := S.four_faces_distinct_info
    have hpart := S.innerFaces_eq_fst_bdry hd1 hd2
    have hsz := S.four_lt_sum_edge_of_rupturable
    have hk4 := S.four_le_f2_of_not_outer hd2
    refine ⟨faceSize 𝒢.M S.f3Orig, faceSize 𝒢.M S.f4Orig, faceSize 𝒢.M S.f2Orig,
      S.remOrig.val.map (faceSize 𝒢.M), hsz.1, hsz.2.1, hsz.2.2, hk4, ?_, ?_⟩
    · change S.𝒢.innerFaces.val.map (faceSize S.𝒢.M) = _
      rw [hpart.1,
        map_insert_of_notMem _ S.f3Orig (by simp [RuptureSite.mem_remOrig_iff, info.1,
          info.2.2.2.2.2.1.symm]),
        map_insert_of_notMem _ S.f4Orig (by simp [RuptureSite.mem_remOrig_iff,
          info.2.2.2.2.2.2.1.symm]),
        map_insert_of_notMem _ S.f2Orig (by simp [RuptureSite.mem_remOrig_iff])]
      simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      dsimp only [S]
    · rw [edgeRupture_eq_toCombinatorialFoam hrup, S.innerFaceSizes_eq_planar, hpart.2,
        map_insert_of_notMem _ S.f3Post (by simp [RuptureSite.mem_remPost_iff, S.f3Post_ne_f2Post]),
        map_insert_of_notMem _ S.f2Post (by simp [RuptureSite.mem_remPost_iff])]
      have h3 : faceSize S.planarMap S.f3Post + 4 =
          faceSize 𝒢.M S.f3Orig + faceSize 𝒢.M S.f4Orig := S.faceSize_f3'
      have h2 : faceSize S.planarMap S.f2Post + 1 = faceSize 𝒢.M S.f2Orig := S.faceSize_f2' hd2
      rw [S.remPost_faceSizes_eq_remOrig]
      have ha : faceSize S.planarMap S.f3Post =
          faceSize 𝒢.M S.f3Orig + faceSize 𝒢.M S.f4Orig - 4 := by omega
      have hb' : faceSize S.planarMap S.f2Post = faceSize 𝒢.M S.f2Orig - 1 := by omega
      rw [ha, hb']
      simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      dsimp only [S]
  · have hb_1 : d₀.fst ∈ 𝒢.outer := by rw [hbc] at hb2; split_ifs at hb2 <;> simp_all
    have hb_2 : d₀.snd ∈ 𝒢.outer := by rw [hbc] at hb2; split_ifs at hb2 <;> simp_all
    let S : RuptureSite := ⟨𝒢, d₀, hmem.2⟩
    have info := S.four_faces_distinct_info
    have hpart := S.innerFaces_eq_both_bdry hb_1 hb_2
    have hsz := S.four_lt_sum_edge_of_rupturable
    refine ⟨faceSize 𝒢.M S.f3Orig, faceSize 𝒢.M S.f4Orig,
      S.remOrig.val.map (faceSize 𝒢.M), hsz.1, hsz.2.1, hsz.2.2, ?_, ?_⟩
    · change S.𝒢.innerFaces.val.map (faceSize S.𝒢.M) = _
      rw [hpart.1,
        map_insert_of_notMem _ S.f3Orig (by simp [RuptureSite.mem_remOrig_iff, info.1]),
        map_insert_of_notMem _ S.f4Orig (by simp [RuptureSite.mem_remOrig_iff])]
      simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      dsimp only [S]
    · rw [edgeRupture_eq_toCombinatorialFoam hmem.2, S.innerFaceSizes_eq_planar, hpart.2,
        map_insert_of_notMem _ S.f3Post (by simp [RuptureSite.mem_remPost_iff])]
      have h3 : faceSize S.planarMap S.f3Post + 4 =
          faceSize 𝒢.M S.f3Orig + faceSize 𝒢.M S.f4Orig := S.faceSize_f3'
      rw [S.remPost_faceSizes_eq_remOrig]
      have ha : faceSize S.planarMap S.f3Post =
          faceSize 𝒢.M S.f3Orig + faceSize 𝒢.M S.f4Orig - 4 := by omega
      rw [ha]
      simp only [Multiset.singleton_add]
      dsimp only [S]

private lemma sideSumFoam_of_sizes_eq {𝒢 : CombinatorialFoam} {m : Multiset ℕ}
    (h : 𝒢.innerFaceSizes = m) : 𝒢.sideSumFoam = m.sum := by
  rw [← 𝒢.innerFaceSizes_sum, h]

/-- Universal boundary-adjusted side-sum identity: rupturing a rupturable edge `e` changes total
inner-face sides by `b - 6`, where `b = bdryEndpointCount 𝒢 e ∈ {0, 1, 2}`. -/
theorem edgeRupture_sideSumFoam_diff {𝒢 : CombinatorialFoam} {e : Sym2 𝒢.verts}
    (hmem : e ∈ rupturableEdges 𝒢) :
    ((edgeRupture 𝒢 e).sideSumFoam : ℤ) - (𝒢.sideSumFoam : ℤ) =
      (bdryEndpointCount 𝒢 e : ℤ) - 6 := by
  obtain ⟨hle2, h0, h1, h2⟩ := edgeRupture_reacttypes hmem
  rcases (by omega : bdryEndpointCount 𝒢 e = 0 ∨ bdryEndpointCount 𝒢 e = 1 ∨
      bdryEndpointCount 𝒢 e = 2) with hb | hb | hb
  · obtain ⟨i, j, k, l, R, hi, hj, hij, hk, hl, hpre, hpost⟩ := h0 hb
    have s1 := sideSumFoam_of_sizes_eq hpre
    have s2 := sideSumFoam_of_sizes_eq hpost
    simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton] at s1 s2
    rw [hb]; omega
  · obtain ⟨i, j, k, R, hi, hj, hij, hk, hpre, hpost⟩ := h1 hb
    have s1 := sideSumFoam_of_sizes_eq hpre
    have s2 := sideSumFoam_of_sizes_eq hpost
    simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton] at s1 s2
    rw [hb]; omega
  · obtain ⟨i, j, R, hi, hj, hij, hpre, hpost⟩ := h2 hb
    have s1 := sideSumFoam_of_sizes_eq hpre
    have s2 := sideSumFoam_of_sizes_eq hpost
    simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton] at s1 s2
    rw [hb]; omega

end Lemma2AndSideSum

/-! ### 3. Figure 3(b) Orientation Alignment (`v₁ → v₂` in `f₂'`, `v₂ → v₁` in `f₃'`) -/

namespace RuptureSite

/-- In the post-rupture planar map `S.planarMap`, dart `(v₁ → v₂)` (`S.outDart S.yv1`) belongs to
`f₂' = [v₁, v₂, A₃]` (not `f₃'`), confirming Figure 3(b) (`configs3.eps`) against the reversed
print `[v₂, v₁, A₃]` in Eq. (`facerepend`, `manuscript.tex:664`). -/
theorem yv1_mem_f2' (S : RuptureSite) :
    (S.outDart S.yv1).fst = S.v1' ∧
    (S.outDart S.yv1).snd = S.v2' ∧
    ¬ S.planarMap.SameFace (S.outDart S.yv1) (S.outDart S.yu1) ∧
    ¬ S.planarMap.SameFace (S.outDart S.yv1) (S.outDart S.yv2) ∧
    S.planarMap.SameFace (S.outDart S.yv1) (S.planarMap.facePerm (S.outDart S.yv1)) := by
  refine ⟨by rw [S.outDart_yv1], by rw [S.outDart_yv1], ?_, ?_, ?_⟩
  · exact fun h ↦ S.f3Post_ne_f2Post (Quotient.sound h.symm)
  · intro h
    have hsf := (S.sameFace_planarMap_iff_orig (S.outDart S.yv1) (S.outDart S.yv2)).mp h
    rw [S.inDart_outDart_val, S.inDart_outDart_val] at hsf
    have info := S.four_faces_distinct_info
    rcases hsf with h0 | ⟨hno1, -⟩
    · exact info.2.2.2.2.2.2.1 ((Quotient.sound h0).trans (Quotient.sound S.sameFace_yv2_d_symm))
    · rcases hno1 with h0 | h0
      · exact info.2.2.2.2.2.1 (Quotient.sound h0)
      · exact info.2.2.2.2.2.2.1 (Quotient.sound h0)
  · exact ⟨1, by rw [zpow_one]⟩

/-- In `S.planarMap`, dart `(v₂ → v₁)` (`S.outDart S.yv2`) lies in the merged face
`f₃' = [u₁, u₂, A₄, v₂, v₁, A₂]` (Figure 3(b)). -/
theorem yv2_mem_f3' (S : RuptureSite) :
    (S.outDart S.yv2).fst = S.v2' ∧
    (S.outDart S.yv2).snd = S.v1' ∧
    S.planarMap.SameFace (S.outDart S.yv2) (S.outDart S.yu1) := by
  refine ⟨by rw [S.outDart_yv2], by rw [S.outDart_yv2], ?_⟩
  rw [S.sameFace_planarMap_iff_orig, S.inDart_outDart_val, S.inDart_outDart_val]
  exact Or.inr ⟨Or.inr S.sameFace_yv2_d_symm, Or.inl S.sameFace_yu1_d⟩

end RuptureSite

private lemma edgeRupture_fig3b_darts_priv {𝒢 : CombinatorialFoam} {d : 𝒢.G.Dart}
    (hrup : IsRupturable 𝒢 s(d.fst, d.snd)) :
    let 𝒢' := edgeRupture 𝒢 s(d.fst, d.snd)
    ∃ dv12 dv21 du12 : 𝒢'.G.Dart,
      dv12.fst.1 = (v1OfDart 𝒢.M d).1 ∧
      dv12.snd.1 = (v2OfDart 𝒢.M d).1 ∧
      dv21 = dv12.symm ∧
      du12.fst.1 = (u1OfDart 𝒢.M d).1 ∧
      du12.snd.1 = (u2OfDart 𝒢.M d).1 ∧
      𝒢'.M.SameFace dv21 du12 ∧
      ¬ 𝒢'.M.SameFace dv12 dv21 ∧
      faceSize 𝒢'.M (Quotient.mk _ du12) + 4 =
        faceSize 𝒢.M (Quotient.mk _ d) + faceSize 𝒢.M (Quotient.mk _ d.symm) ∧
      (¬ 𝒢.isBoundaryVertex d.snd →
        faceSize 𝒢'.M (Quotient.mk _ dv12) + 1 =
          faceSize 𝒢.M (Quotient.mk _ ⟨(v1OfDart 𝒢.M d, d.snd), (adj_v1OfDart 𝒢.M d).symm⟩)) := by
  intro 𝒢'
  let S : RuptureSite := ⟨𝒢, d, hrup⟩
  have hG' : 𝒢' = S.toCombinatorialFoam := edgeRupture_eq_toCombinatorialFoam hrup
  change ∃ dv12 dv21 du12 : 𝒢'.G.Dart,
    dv12.fst.1 = (v1OfDart 𝒢.M d).1 ∧
    dv12.snd.1 = (v2OfDart 𝒢.M d).1 ∧
    dv21 = dv12.symm ∧
    du12.fst.1 = (u1OfDart 𝒢.M d).1 ∧
    du12.snd.1 = (u2OfDart 𝒢.M d).1 ∧
    𝒢'.M.SameFace dv21 du12 ∧
    ¬ 𝒢'.M.SameFace dv12 dv21 ∧
    faceSize 𝒢'.M (Quotient.mk _ du12) + 4 =
      faceSize 𝒢.M (Quotient.mk _ d) + faceSize 𝒢.M (Quotient.mk _ d.symm) ∧
    (¬ 𝒢.isBoundaryVertex d.snd →
      faceSize 𝒢'.M (Quotient.mk _ dv12) + 1 =
        faceSize 𝒢.M (Quotient.mk _ ⟨(v1OfDart 𝒢.M d, d.snd), (adj_v1OfDart 𝒢.M d).symm⟩))
  rw [hG']
  let eqD := PlanarMap.dartEquivOfIso S.ruptureGraphIso
  let dv12 : S.toCombinatorialFoam.G.Dart := eqD (S.outDart S.yv1)
  let dv21 : S.toCombinatorialFoam.G.Dart := eqD (S.outDart S.yv2)
  let du12 : S.toCombinatorialFoam.G.Dart := eqD (S.outDart S.yu1)
  have _ : Fintype S.VertSet := Fintype.ofEquiv _ S.vertEquivFinset.symm
  have _ : Finite S.VertSet := Finite.of_fintype S.VertSet
  have _ : Finite S.vertsFinset := Finset.finite_toSet _
  refine ⟨dv12, dv21, du12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (S.ruptureGraphIso (S.outDart S.yv1).fst).1 = (v1OfDart 𝒢.M d).1
    rw [S.outDart_yv1]; exact congrArg Subtype.val S.v1'_val
  · change (S.ruptureGraphIso (S.outDart S.yv1).snd).1 = (v2OfDart 𝒢.M d).1
    rw [S.outDart_yv1]; exact congrArg Subtype.val S.v2'_val
  · apply Dart.ext; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (S.ruptureGraphIso (S.outDart S.yv2).fst).1 =
        (S.ruptureGraphIso (S.outDart S.yv1).snd).1
      rw [S.outDart_yv2, S.outDart_yv1]
    · change (S.ruptureGraphIso (S.outDart S.yv2).snd).1 =
        (S.ruptureGraphIso (S.outDart S.yv1).fst).1
      rw [S.outDart_yv2, S.outDart_yv1]
  · change (S.ruptureGraphIso (S.outDart S.yu1).fst).1 = (u1OfDart 𝒢.M d).1
    rw [S.outDart_yu1]; exact congrArg Subtype.val S.u1'_val
  · change (S.ruptureGraphIso (S.outDart S.yu1).snd).1 = (u2OfDart 𝒢.M d).1
    rw [S.outDart_yu1]; exact congrArg Subtype.val S.u2'_val
  · change (S.planarMap.ofIso S.ruptureGraphIso).SameFace dv21 du12
    rw [ofIso_sameFace_iff]
    exact S.yv2_mem_f3'.2.2
  · change ¬ (S.planarMap.ofIso S.ruptureGraphIso).SameFace dv12 dv21
    rw [ofIso_sameFace_iff]
    exact S.yv1_mem_f2'.2.2.2.1
  · change faceSize (S.planarMap.ofIso S.ruptureGraphIso) (Quotient.mk _ du12) + 4 = _
    have hq : (Quotient.mk (Equiv.Perm.SameCycle.setoid
        (S.planarMap.ofIso S.ruptureGraphIso).facePerm) du12) =
        isoFaceEquiv S.ruptureGraphIso S.planarMap S.f3Post := rfl
    rw [hq, faceSize_ofIso]
    exact S.faceSize_f3'
  · intro hnot
    change faceSize (S.planarMap.ofIso S.ruptureGraphIso) (Quotient.mk _ dv12) + 1 = _
    have hq : (Quotient.mk (Equiv.Perm.SameCycle.setoid
        (S.planarMap.ofIso S.ruptureGraphIso).facePerm) dv12) =
        isoFaceEquiv S.ruptureGraphIso S.planarMap S.f2Post := rfl
    rw [hq, faceSize_ofIso]
    have hy : (⟨(v1OfDart 𝒢.M d, d.snd), (adj_v1OfDart 𝒢.M d).symm⟩ : 𝒢.G.Dart) = S.yv1.1 := by
      apply Dart.ext; refine Prod.ext ?_ S.yv1_snd_eq.symm
      rw [S.yv1_fst_eq, S.v1'_val]
    rw [hy]
    exact S.faceSize_f2' ((𝒢.isBoundaryVertex_def _).not.mp hnot)

/-- Standalone Figure 3(b) dart characterization directly on `edgeRupture 𝒢 s(d.fst, d.snd)`:
dart `(v₁ → v₂)` lies in `f₂'` (`faceSize = faceSize f₂ - 1` when `v₀ ∉ ∂S`) whereas opposite
dart `(v₂ → v₁)` lies in the merged face `f₃'` together with `(u₁ → u₂)`
(`faceSize = faceSize f₃ + faceSize f₄ - 4`). -/
theorem edgeRupture_fig3b_darts {𝒢 : CombinatorialFoam} {d : 𝒢.G.Dart}
    (hrup : IsRupturable 𝒢 s(d.fst, d.snd)) :
    let 𝒢' := edgeRupture 𝒢 s(d.fst, d.snd)
    ∃ dv12 dv21 du12 : 𝒢'.G.Dart,
      dv12.fst.1 = (v1OfDart 𝒢.M d).1 ∧
      dv12.snd.1 = (v2OfDart 𝒢.M d).1 ∧
      dv21 = dv12.symm ∧
      du12.fst.1 = (u1OfDart 𝒢.M d).1 ∧
      du12.snd.1 = (u2OfDart 𝒢.M d).1 ∧
      𝒢'.M.SameFace dv21 du12 ∧
      ¬ 𝒢'.M.SameFace dv12 dv21 ∧
      faceSize 𝒢'.M (Quotient.mk _ du12) + 4 =
        faceSize 𝒢.M (Quotient.mk _ d) + faceSize 𝒢.M (Quotient.mk _ d.symm) ∧
      (¬ 𝒢.isBoundaryVertex d.snd →
        faceSize 𝒢'.M (Quotient.mk _ dv12) + 1 =
          faceSize 𝒢.M (Quotient.mk _ ⟨(v1OfDart 𝒢.M d, d.snd), (adj_v1OfDart 𝒢.M d).symm⟩)) :=
  edgeRupture_fig3b_darts_priv hrup

end Papers.arxiv_2101_00966
