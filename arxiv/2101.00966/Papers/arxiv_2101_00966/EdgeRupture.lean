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

public import Papers.arxiv_2101_00966.EdgeRuptureRealizability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

import all Papers.arxiv_2101_00966.EdgeRuptureOuter
import all Papers.arxiv_2101_00966.EdgeRuptureRealizability
import all Papers.arxiv_2101_00966.EdgeRuptureSurgery

/-!
# Edge Rupture Operator and Closure Theorem 1 (`arXiv:2101.00966v2`, §2.3)

Assembles the post-rupture combinatorial foam `edgeRupture` ($\Phi_e$, Definition 7) on
`CombinatorialFoam` ($\mathcal{C}(S)$), proves canonical dart-orientation independence
(`d` vs `d.symm`), and proves **Theorem 1 (`closelemma`)**: closure in $\mathcal{C}(S)$,
$|V'| = |V| - 2$, $|F'| = |F| - 1$, and every inner face has $\ge 3$ sides. Reaction-type side
counts (`Lemma 2 / reacttypes`), $\Delta S = b - 6$, and Figure 3(b) orientation live in
`EdgeRuptureReactions.lean`.

## Main declarations

* `CombinatorialFoam.sideSumFoam`, `CombinatorialFoam.innerFaceSizes`: total inner-face side sum
  and face-size multiset.
* `RuptureSite.toCombinatorialFoam`, `RuptureSite.toCombinatorialFoam_symm`: post-rupture
  `CombinatorialFoam` and invariance under dart reversal.
* `edgeRupture`: Definition 7 operator $\Phi_e(\mathcal{G})$ on `CombinatorialFoam`.
* `edgeRupture_verts_card`, `edgeRupture_innerFaces_card`, `three_le_faceSize_of_edgeRupture`:
  **Theorem 1 (`closelemma`)** closure invariants on $\mathcal{C}(S)$.

## Source correspondence

- `manuscript.tex:647-670` (Definition 7 `rupdef2`, `configs3.eps`):
  `RuptureSite.toCombinatorialFoam`, `edgeRupture`.
- `manuscript.tex:721-733` (Theorem 1 `closelemma`): `edgeRupture_verts_card`,
  `edgeRupture_innerFaces_card`, `three_le_faceSize_of_edgeRupture`.

## Formalization notes

None in this module (see `EdgeRuptureReactions.lean` and `ErrataCounterexamples.lean` for
`manuscript.tex:664` `facerepend` vs Figure 3(b)).
-/

public section

namespace Papers.arxiv_2101_00966

open Equiv Function SimpleGraph TauCeti

/-! ### 1. Face-Size Multiset, Side Sum, and Structural Equality -/

section FoamInvariants

/-- Total number of inner-face sides `∑ f ∈ 𝒢.innerFaces, faceSize 𝒢.M f`. -/
noncomputable def CombinatorialFoam.sideSumFoam (𝒢 : CombinatorialFoam) : ℕ :=
  ∑ f ∈ 𝒢.innerFaces, faceSize 𝒢.M f

/-- Explicit unfolding of `CombinatorialFoam.sideSumFoam`. -/
theorem CombinatorialFoam.sideSumFoam_def (𝒢 : CombinatorialFoam) :
    𝒢.sideSumFoam = ∑ f ∈ 𝒢.innerFaces, faceSize 𝒢.M f := by rfl

/-- Multiset of side counts of the inner faces in `𝒢.innerFaces`. -/
noncomputable def CombinatorialFoam.innerFaceSizes (𝒢 : CombinatorialFoam) : Multiset ℕ :=
  𝒢.innerFaces.val.map (faceSize 𝒢.M)

theorem CombinatorialFoam.innerFaceSizes_sum (𝒢 : CombinatorialFoam) :
    𝒢.innerFaceSizes.sum = 𝒢.sideSumFoam := by
  rfl

private lemma combinatorialFoam_eq {𝒢₁ 𝒢₂ : CombinatorialFoam}
    (hV : 𝒢₁.verts = 𝒢₂.verts)
    (hG : ∀ a ha₁ ha₂ b hb₁ hb₂,
      𝒢₁.G.Adj ⟨a, ha₁⟩ ⟨b, hb₁⟩ ↔ 𝒢₂.G.Adj ⟨a, ha₂⟩ ⟨b, hb₂⟩)
    (hrot : ∀ (d₁ : 𝒢₁.G.Dart) (d₂ : 𝒢₂.G.Dart),
      d₁.fst.1 = d₂.fst.1 → d₁.snd.1 = d₂.snd.1 →
        (𝒢₁.M.rot d₁).snd.1 = (𝒢₂.M.rot d₂).snd.1)
    (hout : 𝒢₁.outer.map Subtype.val = 𝒢₂.outer.map Subtype.val) :
    𝒢₁ = 𝒢₂ := by
  rcases 𝒢₁ with ⟨V₁, G₁, conn₁, cub₁, M₁, out₁, real₁⟩
  rcases 𝒢₂ with ⟨V₂, G₂, conn₂, cub₂, M₂, out₂, real₂⟩
  dsimp only at hV hG hrot hout
  subst hV
  have hG_eq : G₁ = G₂ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    exact hG a ha ha b hb hb
  subst hG_eq
  have hrot_eq : M₁.rot = M₂.rot := by
    apply Equiv.ext; intro d
    apply Dart.ext; refine Prod.ext ?_ ?_
    · rw [M₁.rot_fst, M₂.rot_fst]
    · exact Subtype.ext (hrot d d rfl rfl)
  have hM_eq : M₁ = M₂ := by cases M₁; cases M₂; congr 1
  subst hM_eq
  have hout_eq : out₁ = out₂ := List.map_injective_iff.mpr Subtype.val_injective hout
  subst hout_eq
  rfl

end FoamInvariants

/-! ### 2. `RuptureSite.toCombinatorialFoam` and Dart-Orientation Invariance -/

namespace RuptureSite

private lemma yu1_fst_eq (S : RuptureSite) : S.yu1.1.fst = S.u1'.1 := rfl
private lemma yu1_snd_eq (S : RuptureSite) : S.yu1.1.snd = S.d.fst := rfl
private lemma yu2_fst_eq (S : RuptureSite) : S.yu2.1.fst = S.u2'.1 := rfl
private lemma yu2_snd_eq (S : RuptureSite) : S.yu2.1.snd = S.d.fst := rfl
private lemma yv1_fst_eq (S : RuptureSite) : S.yv1.1.fst = S.v1'.1 := rfl
private lemma yv1_snd_eq (S : RuptureSite) : S.yv1.1.snd = S.d.snd := rfl
private lemma yv2_fst_eq (S : RuptureSite) : S.yv2.1.fst = S.v2'.1 := rfl
private lemma yv2_snd_eq (S : RuptureSite) : S.yv2.1.snd = S.d.snd := rfl

/-- Package the post-rupture planar map on `S.vertsFinset` into `CombinatorialFoam`
(Theorem 1 `closelemma`). -/
noncomputable def toCombinatorialFoam (S : RuptureSite) : CombinatorialFoam where
  verts := S.vertsFinset
  G := S.ruptureGraph
  connected := S.ruptureGraph_connected
  cubic := S.ruptureGraph_isCubic
  M := S.rupturePlanarMap
  outer := S.ruptureOuter
  realizable := S.rupture_realizable

@[simp]
theorem toCombinatorialFoam_verts (S : RuptureSite) :
    S.toCombinatorialFoam.verts = S.vertsFinset := by rfl

/-- The `RuptureSite` obtained by reversing the chosen dart `S.d ↦ S.d.symm`. -/
def symmSite (S : RuptureSite) : RuptureSite where
  𝒢 := S.𝒢
  d := S.d.symm
  rupturable := by
    change IsRupturable S.𝒢 s(S.d.snd, S.d.fst)
    rw [Sym2.eq_swap]
    exact S.rupturable

private lemma symmSite_u1' (S : RuptureSite) : S.symmSite.u1'.1 = S.v2'.1 := by
  rw [u1'_val, v2'_val, u1OfDart_def, v2OfDart_def]; rfl

private lemma symmSite_u2' (S : RuptureSite) : S.symmSite.u2'.1 = S.v1'.1 := by
  rw [u2'_val, v1'_val, u2OfDart_def, v1OfDart_def]; rfl

private lemma symmSite_v1' (S : RuptureSite) : S.symmSite.v1'.1 = S.u2'.1 := by
  rw [v1'_val, u2'_val, v1OfDart_def, u2OfDart_def]; rfl

private lemma symmSite_v2' (S : RuptureSite) : S.symmSite.v2'.1 = S.u1'.1 := by
  rw [v2'_val, u1'_val, v2OfDart_def, u1OfDart_def]; rfl

private lemma symmSite_inDart (S : RuptureSite) (x₁ : S.graph.Dart)
    (x₂ : S.symmSite.graph.Dart) (h1 : x₁.fst.1.1 = x₂.fst.1.1) (h2 : x₁.snd.1.1 = x₂.snd.1.1) :
    (S.inDart x₁).1 = (S.symmSite.inDart x₂).1 := by
  have hu1 : S.symmSite.u1'.1.1 = S.v2'.1.1 := congrArg Subtype.val S.symmSite_u1'
  have hu2 : S.symmSite.u2'.1.1 = S.v1'.1.1 := congrArg Subtype.val S.symmSite_u2'
  have hv1 : S.symmSite.v1'.1.1 = S.u2'.1.1 := congrArg Subtype.val S.symmSite_v1'
  have hv2 : S.symmSite.v2'.1.1 = S.u1'.1.1 := congrArg Subtype.val S.symmSite_v2'
  by_cases c1 : x₁.fst = S.u1' ∧ x₁.snd = S.u2'
  · have hx1 : x₁ = S.outDart S.yu1 := by
      apply Dart.ext; rw [S.outDart_yu1]; exact Prod.ext c1.1 c1.2
    have c4 : x₂.fst = S.symmSite.v2' ∧ x₂.snd = S.symmSite.v1' := by
      refine ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩
      · exact h1.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) c1.1).trans hv2.symm)
      · exact h2.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) c1.2).trans hv1.symm)
    have hx2 : x₂ = S.symmSite.outDart S.symmSite.yv2 := by
      apply Dart.ext; rw [S.symmSite.outDart_yv2]; exact Prod.ext c4.1 c4.2
    rw [hx1, ← S.dartEquiv_symm_apply, ← S.dartEquiv_apply, S.dartEquiv.apply_symm_apply,
      hx2, ← S.symmSite.dartEquiv_symm_apply, ← S.symmSite.dartEquiv_apply,
      S.symmSite.dartEquiv.apply_symm_apply]
    apply Dart.ext; refine Prod.ext ?_ rfl
    change S.u1'.1 = S.symmSite.v2'.1; exact S.symmSite_v2'.symm
  · by_cases c2 : x₁.fst = S.u2' ∧ x₁.snd = S.u1'
    · have hx1 : x₁ = S.outDart S.yu2 := by
        apply Dart.ext; rw [S.outDart_yu2]; exact Prod.ext c2.1 c2.2
      have c3 : x₂.fst = S.symmSite.v1' ∧ x₂.snd = S.symmSite.v2' := by
        refine ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩
        · exact h1.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) c2.1).trans hv1.symm)
        · exact h2.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) c2.2).trans hv2.symm)
      have hx2 : x₂ = S.symmSite.outDart S.symmSite.yv1 := by
        apply Dart.ext; rw [S.symmSite.outDart_yv1]; exact Prod.ext c3.1 c3.2
      rw [hx1, ← S.dartEquiv_symm_apply, ← S.dartEquiv_apply, S.dartEquiv.apply_symm_apply,
        hx2, ← S.symmSite.dartEquiv_symm_apply, ← S.symmSite.dartEquiv_apply,
        S.symmSite.dartEquiv.apply_symm_apply]
      apply Dart.ext; refine Prod.ext ?_ rfl
      change S.u2'.1 = S.symmSite.v1'.1; exact S.symmSite_v1'.symm
    · by_cases c3 : x₁.fst = S.v1' ∧ x₁.snd = S.v2'
      · have hx1 : x₁ = S.outDart S.yv1 := by
          apply Dart.ext; rw [S.outDart_yv1]; exact Prod.ext c3.1 c3.2
        have c2' : x₂.fst = S.symmSite.u2' ∧ x₂.snd = S.symmSite.u1' := by
          refine ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩
          · exact h1.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) c3.1).trans hu2.symm)
          · exact h2.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) c3.2).trans hu1.symm)
        have hx2 : x₂ = S.symmSite.outDart S.symmSite.yu2 := by
          apply Dart.ext; rw [S.symmSite.outDart_yu2]; exact Prod.ext c2'.1 c2'.2
        rw [hx1, ← S.dartEquiv_symm_apply, ← S.dartEquiv_apply, S.dartEquiv.apply_symm_apply,
          hx2, ← S.symmSite.dartEquiv_symm_apply, ← S.symmSite.dartEquiv_apply,
          S.symmSite.dartEquiv.apply_symm_apply]
        apply Dart.ext; refine Prod.ext ?_ rfl
        change S.v1'.1 = S.symmSite.u2'.1; exact S.symmSite_u2'.symm
      · by_cases c4 : x₁.fst = S.v2' ∧ x₁.snd = S.v1'
        · have hx1 : x₁ = S.outDart S.yv2 := by
            apply Dart.ext; rw [S.outDart_yv2]; exact Prod.ext c4.1 c4.2
          have c1' : x₂.fst = S.symmSite.u1' ∧ x₂.snd = S.symmSite.u2' := by
            refine ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩
            · exact h1.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) c4.1).trans hu1.symm)
            · exact h2.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) c4.2).trans hu2.symm)
          have hx2 : x₂ = S.symmSite.outDart S.symmSite.yu1 := by
            apply Dart.ext; rw [S.symmSite.outDart_yu1]; exact Prod.ext c1'.1 c1'.2
          rw [hx1, ← S.dartEquiv_symm_apply, ← S.dartEquiv_apply, S.dartEquiv.apply_symm_apply,
            hx2, ← S.symmSite.dartEquiv_symm_apply, ← S.symmSite.dartEquiv_apply,
            S.symmSite.dartEquiv.apply_symm_apply]
          apply Dart.ext; refine Prod.ext ?_ rfl
          change S.v2'.1 = S.symmSite.u1'.1; exact S.symmSite_u1'.symm
        · have hG1 : S.𝒢.G.Adj x₁.fst.1 x₁.snd.1 := by
            rcases S.graph_adj_iff.mp x₁.adj with hadj | ⟨heq, -⟩ | ⟨heq, -⟩
            · exact hadj
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact c1 ⟨ha, hb⟩
              · exact c2 ⟨ha, hb⟩
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact c3 ⟨ha, hb⟩
              · exact c4 ⟨ha, hb⟩
          have hf_eq : x₁.fst.1 = x₂.fst.1 := Subtype.ext h1
          have hs_eq : x₁.snd.1 = x₂.snd.1 := Subtype.ext h2
          have hG2 : S.symmSite.𝒢.G.Adj x₂.fst.1 x₂.snd.1 := by
            change S.𝒢.G.Adj x₂.fst.1 x₂.snd.1
            rw [← hf_eq, ← hs_eq]; exact hG1
          rw [S.inDart_of_adj hG1, S.symmSite.inDart_of_adj hG2]
          apply Dart.ext; exact Prod.ext hf_eq hs_eq

private lemma symmSite_outDart_snd (S : RuptureSite) (y₁ : S.SurvDart) (y₂ : S.symmSite.SurvDart)
    (hy : y₁.1 = y₂.1) : (S.outDart y₁).snd.1.1 = (S.symmSite.outDart y₂).snd.1.1 := by
  have hu1 : S.symmSite.u1'.1 = S.v2'.1 := S.symmSite_u1'
  have hu2 : S.symmSite.u2'.1 = S.v1'.1 := S.symmSite_u2'
  have hv1 : S.symmSite.v1'.1 = S.u2'.1 := S.symmSite_v1'
  have hv2 : S.symmSite.v2'.1 = S.u1'.1 := S.symmSite_v2'
  have hy_f : y₂.1.fst = y₁.1.fst := congrArg (fun z : S.𝒢.G.Dart ↦ z.fst) hy.symm
  have hy_s : y₂.1.snd = y₁.1.snd := congrArg (fun z : S.𝒢.G.Dart ↦ z.snd) hy.symm
  by_cases c1 : y₁.1.fst = S.u1'.1 ∧ y₁.1.snd = S.d.fst
  · have hy1 : y₁ = S.yu1 :=
      Subtype.ext (Dart.ext _ _ (Prod.ext (c1.1.trans S.yu1_fst_eq.symm)
        (c1.2.trans S.yu1_snd_eq.symm)))
    have hy2 : y₂ = S.symmSite.yv2 :=
      Subtype.ext (Dart.ext _ _ (Prod.ext
        ((hy_f.trans c1.1 |>.trans hv2.symm).trans S.symmSite.yv2_fst_eq.symm)
        ((hy_s.trans c1.2).trans S.symmSite.yv2_snd_eq.symm)))
    rw [hy1, S.outDart_yu1, hy2, S.symmSite.outDart_yv2]
    exact congrArg Subtype.val hv1.symm
  · by_cases c2 : y₁.1.fst = S.u2'.1 ∧ y₁.1.snd = S.d.fst
    · have hy1 : y₁ = S.yu2 :=
        Subtype.ext (Dart.ext _ _ (Prod.ext (c2.1.trans S.yu2_fst_eq.symm)
          (c2.2.trans S.yu2_snd_eq.symm)))
      have hy2 : y₂ = S.symmSite.yv1 :=
        Subtype.ext (Dart.ext _ _ (Prod.ext
          ((hy_f.trans c2.1 |>.trans hv1.symm).trans S.symmSite.yv1_fst_eq.symm)
          ((hy_s.trans c2.2).trans S.symmSite.yv1_snd_eq.symm)))
      rw [hy1, S.outDart_yu2, hy2, S.symmSite.outDart_yv1]
      exact congrArg Subtype.val hv2.symm
    · by_cases c3 : y₁.1.fst = S.v1'.1 ∧ y₁.1.snd = S.d.snd
      · have hy1 : y₁ = S.yv1 :=
          Subtype.ext (Dart.ext _ _ (Prod.ext (c3.1.trans S.yv1_fst_eq.symm)
            (c3.2.trans S.yv1_snd_eq.symm)))
        have hy2 : y₂ = S.symmSite.yu2 :=
          Subtype.ext (Dart.ext _ _ (Prod.ext
            ((hy_f.trans c3.1 |>.trans hu2.symm).trans S.symmSite.yu2_fst_eq.symm)
            ((hy_s.trans c3.2).trans S.symmSite.yu2_snd_eq.symm)))
        rw [hy1, S.outDart_yv1, hy2, S.symmSite.outDart_yu2]
        exact congrArg Subtype.val hu1.symm
      · by_cases c4 : y₁.1.fst = S.v2'.1 ∧ y₁.1.snd = S.d.snd
        · have hy1 : y₁ = S.yv2 :=
            Subtype.ext (Dart.ext _ _ (Prod.ext (c4.1.trans S.yv2_fst_eq.symm)
              (c4.2.trans S.yv2_snd_eq.symm)))
          have hy2 : y₂ = S.symmSite.yu1 :=
            Subtype.ext (Dart.ext _ _ (Prod.ext
              ((hy_f.trans c4.1 |>.trans hu1.symm).trans S.symmSite.yu1_fst_eq.symm)
              ((hy_s.trans c4.2).trans S.symmSite.yu1_snd_eq.symm)))
          rw [hy1, S.outDart_yv2, hy2, S.symmSite.outDart_yu1]
          exact congrArg Subtype.val hu2.symm
        · have hsnd1 : y₁.1.snd ≠ S.d.fst ∧ y₁.1.snd ≠ S.d.snd := by
            rcases y₁ with ⟨z, hz⟩; dsimp only at c1 c2 c3 c4 ⊢
            refine ⟨fun hu0 ↦ ?_, fun hv0 ↦ ?_⟩
            · have : z.fst = S.u1'.1 ∨ z.fst = S.u2'.1 := by
                let w := (⟨(S.d.fst, z.fst), (hu0 ▸ z.adj).symm⟩ : S.𝒢.G.Dart)
                rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M (d := S.d) (d' := w) rfl with
                  h | h | h
                · exact (hz.2 (congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) h)).elim
                · exact Or.inr ((congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) h).trans
                    ((u2OfDart_def S.𝒢.M S.d).symm.trans S.u2'_val.symm))
                · exact Or.inl ((congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) h).trans
                    ((u1OfDart_def S.𝒢.M S.d).symm.trans S.u1'_val.symm))
              rcases this with h | h <;> [exact c1 ⟨h, hu0⟩; exact c2 ⟨h, hu0⟩]
            · have : z.fst = S.v1'.1 ∨ z.fst = S.v2'.1 := by
                let w := (⟨(S.d.snd, z.fst), (hv0 ▸ z.adj).symm⟩ : S.𝒢.G.Dart)
                rcases rot_orbit_of_cubic S.𝒢.cubic S.𝒢.M (d := S.d.symm) (d' := w) rfl with
                  h | h | h
                · exact (hz.1 (congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) h)).elim
                · exact Or.inl ((congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) h).trans
                    ((v1OfDart_def S.𝒢.M S.d).symm.trans S.v1'_val.symm))
                · exact Or.inr ((congrArg (fun x : S.𝒢.G.Dart ↦ x.snd) h).trans
                    ((v2OfDart_def S.𝒢.M S.d).symm.trans S.v2'_val.symm))
              rcases this with h | h <;> [exact c3 ⟨h, hv0⟩; exact c4 ⟨h, hv0⟩]
          have hsnd2 : y₂.1.snd ≠ S.symmSite.d.fst ∧ y₂.1.snd ≠ S.symmSite.d.snd := by
            rw [hy_s]; exact ⟨hsnd1.2, hsnd1.1⟩
          rw [S.outDart_of_snd_ne hsnd1.1 hsnd1.2,
            S.symmSite.outDart_of_snd_ne hsnd2.1 hsnd2.2]
          exact congrArg Subtype.val hy_s.symm

private lemma toCombinatorialFoam_eq_of {S₁ S₂ : RuptureSite}
    (hV : S₁.vertsFinset = S₂.vertsFinset)
    (hG : ∀ a ha₁ ha₂ b hb₁ hb₂,
      S₁.ruptureGraph.Adj ⟨a, ha₁⟩ ⟨b, hb₁⟩ ↔ S₂.ruptureGraph.Adj ⟨a, ha₂⟩ ⟨b, hb₂⟩)
    (hrot : ∀ (d₁ : S₁.ruptureGraph.Dart) (d₂ : S₂.ruptureGraph.Dart),
      d₁.fst.1 = d₂.fst.1 → d₁.snd.1 = d₂.snd.1 →
        (S₁.rupturePlanarMap.rot d₁).snd.1 = (S₂.rupturePlanarMap.rot d₂).snd.1)
    (hout : S₁.ruptureOuter.map Subtype.val = S₂.ruptureOuter.map Subtype.val) :
    S₁.toCombinatorialFoam = S₂.toCombinatorialFoam :=
  combinatorialFoam_eq hV hG hrot hout

/-- Reversing the chosen dart `S.d ↦ S.d.symm` yields the identical `CombinatorialFoam`. -/
theorem toCombinatorialFoam_symm (S : RuptureSite) :
    S.toCombinatorialFoam = S.symmSite.toCombinatorialFoam := by
  refine toCombinatorialFoam_eq_of ?_ ?_ ?_ ?_
  · change (S.𝒢.verts.erase S.d.fst.1).erase S.d.snd.1 =
      (S.𝒢.verts.erase S.d.snd.1).erase S.d.fst.1
    ext x; simp [Finset.mem_erase]; tauto
  · intro a ha₁ ha₂ b hb₁ hb₂
    have hadj₁ : S.ruptureGraph.Adj ⟨a, ha₁⟩ ⟨b, hb₁⟩ ↔
        S.graph.Adj (S.ruptureGraphIso.symm ⟨a, ha₁⟩) (S.ruptureGraphIso.symm ⟨b, hb₁⟩) :=
      (S.ruptureGraphIso.symm.map_rel_iff).symm
    have hadj₂ : S.symmSite.ruptureGraph.Adj ⟨a, ha₂⟩ ⟨b, hb₂⟩ ↔
        S.symmSite.graph.Adj (S.symmSite.ruptureGraphIso.symm ⟨a, ha₂⟩)
          (S.symmSite.ruptureGraphIso.symm ⟨b, hb₂⟩) :=
      (S.symmSite.ruptureGraphIso.symm.map_rel_iff).symm
    rw [hadj₁, hadj₂, S.graph_adj_iff, S.symmSite.graph_adj_iff]
    set p₁ := S.ruptureGraphIso.symm ⟨a, ha₁⟩
    set q₁ := S.ruptureGraphIso.symm ⟨b, hb₁⟩
    set p₂ := S.symmSite.ruptureGraphIso.symm ⟨a, ha₂⟩
    set q₂ := S.symmSite.ruptureGraphIso.symm ⟨b, hb₂⟩
    have hp1 : p₁.1.1 = a := rfl
    have hq1 : q₁.1.1 = b := rfl
    have hp2 : p₂.1.1 = a := rfl
    have hq2 : q₂.1.1 = b := rfl
    have hG_iff : S.𝒢.G.Adj p₁.1 q₁.1 ↔ S.symmSite.𝒢.G.Adj p₂.1 q₂.1 := by
      have he1 : p₁.1 = p₂.1 := Subtype.ext (hp1.trans hp2.symm)
      have he2 : q₁.1 = q₂.1 := Subtype.ext (hq1.trans hq2.symm)
      change S.𝒢.G.Adj p₁.1 q₁.1 ↔ S.𝒢.G.Adj p₂.1 q₂.1
      rw [he1, he2]
    have hne_iff : (p₁ ≠ q₁) ↔ (p₂ ≠ q₂) := by
      have ha_ne : p₁ ≠ q₁ ↔ a ≠ b :=
        ⟨fun h heq ↦ h (Subtype.ext (Subtype.ext (hp1.trans (heq.trans hq1.symm)))),
         fun h heq ↦ h (hp1.symm.trans ((congrArg (fun w : S.VertSet ↦ w.1.1) heq).trans hq1))⟩
      have hb_ne : p₂ ≠ q₂ ↔ a ≠ b :=
        ⟨fun h heq ↦ h (Subtype.ext (Subtype.ext (hp2.trans (heq.trans hq2.symm)))),
         fun h heq ↦ h (hp2.symm.trans
           ((congrArg (fun w : S.symmSite.VertSet ↦ w.1.1) heq).trans hq2))⟩
      exact ha_ne.trans hb_ne.symm
    have hv1 : S.symmSite.v1'.1.1 = S.u2'.1.1 := congrArg Subtype.val S.symmSite_v1'
    have hv2 : S.symmSite.v2'.1.1 = S.u1'.1.1 := congrArg Subtype.val S.symmSite_v2'
    have hu1 : S.symmSite.u1'.1.1 = S.v2'.1.1 := congrArg Subtype.val S.symmSite_u1'
    have hu2 : S.symmSite.u2'.1.1 = S.v1'.1.1 := congrArg Subtype.val S.symmSite_u2'
    have hinj₁ : Function.Injective (fun w : S.VertSet ↦ w.1.1) :=
      Subtype.val_injective.comp Subtype.val_injective
    have hinj₂ : Function.Injective (fun w : S.symmSite.VertSet ↦ w.1.1) :=
      Subtype.val_injective.comp Subtype.val_injective
    have hu_eq : s(p₁, q₁) = s(S.u1', S.u2') ↔
        s(p₂, q₂) = s(S.symmSite.v1', S.symmSite.v2') := by
      have hl : s(p₁, q₁) = s(S.u1', S.u2') ↔ s(a, b) = s(S.u1'.1.1, S.u2'.1.1) := by
        rw [← (Sym2.map.injective hinj₁).eq_iff, Sym2.map_mk, Sym2.map_mk, hp1, hq1]
      have hr : s(p₂, q₂) = s(S.symmSite.v1', S.symmSite.v2') ↔
          s(a, b) = s(S.u1'.1.1, S.u2'.1.1) := by
        rw [← (Sym2.map.injective hinj₂).eq_iff, Sym2.map_mk, Sym2.map_mk,
          hp2, hq2, hv1, hv2, Sym2.eq_swap (a := S.u2'.1.1)]
      exact hl.trans hr.symm
    have hv_eq : s(p₁, q₁) = s(S.v1', S.v2') ↔
        s(p₂, q₂) = s(S.symmSite.u1', S.symmSite.u2') := by
      have hl : s(p₁, q₁) = s(S.v1', S.v2') ↔ s(a, b) = s(S.v1'.1.1, S.v2'.1.1) := by
        rw [← (Sym2.map.injective hinj₁).eq_iff, Sym2.map_mk, Sym2.map_mk, hp1, hq1]
      have hr : s(p₂, q₂) = s(S.symmSite.u1', S.symmSite.u2') ↔
          s(a, b) = s(S.v1'.1.1, S.v2'.1.1) := by
        rw [← (Sym2.map.injective hinj₂).eq_iff, Sym2.map_mk, Sym2.map_mk,
          hp2, hq2, hu1, hu2, Sym2.eq_swap (a := S.v2'.1.1)]
      exact hl.trans hr.symm
    exact ⟨fun h ↦ by
      rcases h with h | ⟨h, hne⟩ | ⟨h, hne⟩
      · exact Or.inl (hG_iff.mp h)
      · exact Or.inr (Or.inr ⟨hu_eq.mp h, hne_iff.mp hne⟩)
      · exact Or.inr (Or.inl ⟨hv_eq.mp h, hne_iff.mp hne⟩),
      fun h ↦ by
      rcases h with h | ⟨h, hne⟩ | ⟨h, hne⟩
      · exact Or.inl (hG_iff.mpr h)
      · exact Or.inr (Or.inr ⟨hv_eq.mpr h, hne_iff.mpr hne⟩)
      · exact Or.inr (Or.inl ⟨hu_eq.mpr h, hne_iff.mpr hne⟩)⟩
  · intro d₁ d₂ hfst hsnd
    let x₁ : S.graph.Dart := (PlanarMap.dartEquivOfIso S.ruptureGraphIso).symm d₁
    let x₂ : S.symmSite.graph.Dart := (PlanarMap.dartEquivOfIso S.symmSite.ruptureGraphIso).symm d₂
    have hx1_f : x₁.fst.1.1 = d₁.fst.1 := rfl
    have hx2_f : x₂.fst.1.1 = d₂.fst.1 := rfl
    have hx1_s : x₁.snd.1.1 = d₁.snd.1 := rfl
    have hx2_s : x₂.snd.1.1 = d₂.snd.1 := rfl
    have hin : (S.inDart x₁).1 = (S.symmSite.inDart x₂).1 := S.symmSite_inDart x₁ x₂
      (hx1_f.trans (hfst.trans hx2_f.symm)) (hx1_s.trans (hsnd.trans hx2_s.symm))
    have hrot1 : (S.rupturePlanarMap.rot d₁).snd.1 =
        (S.outDart (S.survRot (S.inDart x₁))).snd.1.1 := rfl
    have hrot2 : (S.symmSite.rupturePlanarMap.rot d₂).snd.1 =
        (S.symmSite.outDart (S.symmSite.survRot (S.symmSite.inDart x₂))).snd.1.1 := rfl
    rw [hrot1, hrot2]
    exact S.symmSite_outDart_snd _ _ (by
      change S.𝒢.M.rot (S.inDart x₁).1 = S.𝒢.M.rot (S.symmSite.inDart x₂).1
      rw [hin])
  · have hmap : ∀ (T : RuptureSite), T.ruptureOuter.map Subtype.val =
        (T.outerVertList.map Subtype.val).map Subtype.val := fun T ↦ by
      change (T.outerVertList.map T.ruptureGraphIso).map Subtype.val =
        (T.outerVertList.map Subtype.val).map Subtype.val
      rw [List.map_map, List.map_map]
      rfl
    rw [hmap S, hmap S.symmSite, S.outerVertList_map_val, S.symmSite.outerVertList_map_val]
    congr 1; congr 1; funext w
    change decide (w ≠ S.d.fst ∧ w ≠ S.d.snd) = decide (w ≠ S.d.snd ∧ w ≠ S.d.fst)
    exact decide_eq_decide.mpr and_comm

theorem toCombinatorialFoam_eq_of_dart_eq_edge {𝒢 : CombinatorialFoam} {d₁ d₂ : 𝒢.G.Dart}
    (hr₁ : IsRupturable 𝒢 s(d₁.fst, d₁.snd)) (hr₂ : IsRupturable 𝒢 s(d₂.fst, d₂.snd))
    (he : s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd)) :
    (⟨𝒢, d₁, hr₁⟩ : RuptureSite).toCombinatorialFoam =
      (⟨𝒢, d₂, hr₂⟩ : RuptureSite).toCombinatorialFoam := by
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : d₁ = d₂ := Dart.ext _ _ (Prod.ext h1 h2)
    subst hd; rfl
  · have hd : d₂ = d₁.symm := Dart.ext _ _ (Prod.ext h2.symm h1.symm)
    subst hd
    exact toCombinatorialFoam_symm ⟨𝒢, d₁, hr₁⟩

end RuptureSite

/-! ### 3. Definition 7 (`edgeRupture`) and Theorem 1 (`closelemma`) -/

section EdgeRuptureDef

private lemma exists_dart_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ∃ d : G.Dart, s(d.fst, d.snd) = e := by
  rcases e with ⟨a, b⟩
  exact ⟨⟨(a, b), he⟩, rfl⟩

/-- **Definition 7 (`manuscript.tex:647-670`, `rupdef2`)**: edge rupture $\Phi_e(\mathcal{G})$ on
`CombinatorialFoam`, totalized to $\mathcal{G}$ when `e` is not a rupturable edge of `𝒢`. -/
noncomputable def edgeRupture (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) : CombinatorialFoam :=
  have _ := Classical.propDecidable
  if h : e ∈ 𝒢.G.edgeSet ∧ IsRupturable 𝒢 e then
    let d := Classical.choose (exists_dart_of_mem_edgeSet h.1)
    let hd : s(d.fst, d.snd) = e := Classical.choose_spec (exists_dart_of_mem_edgeSet h.1)
    RuptureSite.toCombinatorialFoam ⟨𝒢, d, hd ▸ h.2⟩
  else 𝒢

theorem edgeRupture_eq_toCombinatorialFoam {𝒢 : CombinatorialFoam} {d : 𝒢.G.Dart}
    (hrup : IsRupturable 𝒢 s(d.fst, d.snd)) :
    edgeRupture 𝒢 s(d.fst, d.snd) = RuptureSite.toCombinatorialFoam ⟨𝒢, d, hrup⟩ := by
  classical
  have hmem : s(d.fst, d.snd) ∈ 𝒢.G.edgeSet := d.adj
  dsimp only [edgeRupture]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hmem, hrup⟩)]
  exact RuptureSite.toCombinatorialFoam_eq_of_dart_eq_edge _ hrup
    (Classical.choose_spec (exists_dart_of_mem_edgeSet hmem))

theorem edgeRupture_eq_self_of_not_mem {𝒢 : CombinatorialFoam} {e : Sym2 𝒢.verts}
    (hnot : e ∉ rupturableEdges 𝒢) : edgeRupture 𝒢 e = 𝒢 := by
  classical
  rw [mem_rupturableEdges_iff] at hnot
  dsimp only [edgeRupture]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- Vertex set identity for `edgeRupture 𝒢 s(d.fst, d.snd)`. -/
theorem edgeRupture_verts {𝒢 : CombinatorialFoam} {d : 𝒢.G.Dart}
    (hrup : IsRupturable 𝒢 s(d.fst, d.snd)) :
    (edgeRupture 𝒢 s(d.fst, d.snd)).verts = (𝒢.verts.erase d.fst.1).erase d.snd.1 := by
  rw [edgeRupture_eq_toCombinatorialFoam hrup, RuptureSite.toCombinatorialFoam_verts]

/-- **Theorem 1 (`closelemma`) vertex count**: rupturing a rupturable edge removes `2` vertices. -/
theorem edgeRupture_verts_card {𝒢 : CombinatorialFoam} {e : Sym2 𝒢.verts}
    (hmem : e ∈ rupturableEdges 𝒢) :
    (edgeRupture 𝒢 e).verts.card + 2 = 𝒢.verts.card := by
  rw [mem_rupturableEdges_iff] at hmem
  obtain ⟨d, rfl⟩ := exists_dart_of_mem_edgeSet hmem.1
  rw [edgeRupture_verts hmem.2]
  have hne : d.snd.1 ≠ d.fst.1 := fun h ↦ d.adj.ne (Subtype.ext h.symm)
  have hd2 : d.snd.1 ∈ 𝒢.verts.erase d.fst.1 := Finset.mem_erase.mpr ⟨hne, d.snd.2⟩
  rw [Finset.card_erase_of_mem hd2, Finset.card_erase_of_mem d.fst.2]
  have h2 : 2 ≤ 𝒢.verts.card := by
    have hsub : {d.fst.1, d.snd.1} ⊆ 𝒢.verts := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact d.fst.2
      · exact (Finset.mem_singleton.mp hz) ▸ d.snd.2
    calc 2 = ({d.fst.1, d.snd.1} : Finset ℕ).card := (Finset.card_pair hne.symm).symm
      _ ≤ 𝒢.verts.card := Finset.card_le_card hsub
  omega

private lemma innerFaces_card_add_one (𝒢 : CombinatorialFoam) :
    𝒢.innerFaces.card + 1 = TauCeti.orbitCount 𝒢.M.facePerm := by
  classical
  have _ : Finite 𝒢.G.Dart := 𝒢.M.finite_dart
  have _ : Finite (FaceId 𝒢.M) := Finite.of_surjective _ Quotient.exists_rep
  have heq : 𝒢.innerFaces = Finset.univ.erase 𝒢.outerFace := by
    ext f; simp [CombinatorialFoam.mem_innerFaces_iff]
  have hpos : 0 < Nat.card (FaceId 𝒢.M) := Nat.card_pos_iff.mpr ⟨⟨𝒢.outerFace⟩, inferInstance⟩
  have hcard : 𝒢.innerFaces.card + 1 = Nat.card (FaceId 𝒢.M) := by
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_eq_nat_card]
    omega
  rw [hcard, TauCeti.orbitCount_def]

private lemma orbitCount_toCombinatorialFoam (S : RuptureSite) :
    TauCeti.orbitCount S.toCombinatorialFoam.M.facePerm =
      TauCeti.orbitCount (S.rotPerm * S.graph.dartSymmPerm) := by
  have _ : Finite S.𝒢.G.Dart := S.𝒢.M.finite_dart
  have _ : Finite S.SurvDart := Subtype.finite
  have _ : Finite S.ruptureGraph.Dart := S.rupturePlanarMap.finite_dart
  have _ : Finite S.graph.Dart := Finite.of_injective _ S.dartEquiv.injective
  have h_iso_perm : S.rupturePlanarMap.facePerm =
      (PlanarMap.dartEquivOfIso S.ruptureGraphIso).permCongr S.planarMap.facePerm := by
    apply Equiv.ext; intro x
    obtain ⟨y, rfl⟩ := (PlanarMap.dartEquivOfIso S.ruptureGraphIso).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact PlanarMap.ofIso_facePerm S.ruptureGraphIso S.planarMap y
  change TauCeti.orbitCount S.rupturePlanarMap.facePerm = _
  rw [h_iso_perm, Equiv.orbitCount_permCongr]; rfl

/-- **Theorem 1 (`closelemma`, `manuscript.tex:721-733`)**: `edgeRupture 𝒢 e` belongs to
`CombinatorialFoam`, reduces inner face count by `1`, and every inner face has `≥ 3` sides. -/
theorem edgeRupture_innerFaces_card {𝒢 : CombinatorialFoam} {e : Sym2 𝒢.verts}
    (hmem : e ∈ rupturableEdges 𝒢) :
    (edgeRupture 𝒢 e).innerFaces.card + 1 = 𝒢.innerFaces.card := by
  rw [mem_rupturableEdges_iff] at hmem
  obtain ⟨d, rfl⟩ := exists_dart_of_mem_edgeSet hmem.1
  rw [edgeRupture_eq_toCombinatorialFoam hmem.2]
  have hc1 := innerFaces_card_add_one (⟨𝒢, d, hmem.2⟩ : RuptureSite).toCombinatorialFoam
  have h1 := orbitCount_toCombinatorialFoam ⟨𝒢, d, hmem.2⟩
  have hc2 := innerFaces_card_add_one 𝒢
  have h_add := RuptureSite.orbitCount_facePermRaw_add_one ⟨𝒢, d, hmem.2⟩
  dsimp only at h_add
  omega

/-- Every inner face of `edgeRupture 𝒢 e` has at least `3` sides (`Theorem 1 / closelemma`). -/
theorem three_le_faceSize_of_edgeRupture (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts)
    {f : FaceId (edgeRupture 𝒢 e).M} :
    3 ≤ faceSize (edgeRupture 𝒢 e).M f :=
  three_le_faceSize_of_cubic (edgeRupture 𝒢 e).cubic (edgeRupture 𝒢 e).M f

end EdgeRuptureDef

end Papers.arxiv_2101_00966
