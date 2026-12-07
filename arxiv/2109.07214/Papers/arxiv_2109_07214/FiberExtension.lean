/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import PaperLib.Topology.Dimension.MichaelSelection
import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Homeomorph.KnasterReichbach
import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Fiberwise Homeomorphism Extension over Zero-Dimensional Bases (Lemma 4.2)

Fiberwise extension of homeomorphisms between closed fiberwise nowhere dense subsets over
zero-dimensional paracompact Hausdorff bases, combining the Knaster–Reichbach extension theorem,
Arens's bilateral compact-open embedding, and Michael's zero-dimensional selection theorem.

## Main declarations

- `Papers.arxiv_2109_07214.isCompletelyMetrizableSpace_homeomorph_of_compact_metric`
- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_cantor`
- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_cantor_of_compact`
- `Papers.arxiv_2109_07214.exists_nontrivial_fiberwise_homeomorph_extend_cantor`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 4,
  Lemma 4.2 (lines 393–422).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Topology

namespace Papers.arxiv_2109_07214

section HomeomorphCantorTopology

/-- For any compact metric space $Z$, the autohomeomorphism group $Z \simeqₜ Z$ equipped with
Arens's bilateral compact-open topology is completely metrizable. -/
theorem isCompletelyMetrizableSpace_homeomorph_of_compact_metric
    (Z : Type*) [MetricSpace Z] [CompactSpace Z] :
    IsCompletelyMetrizableSpace (Z ≃ₜ Z) := by
  have _ : CompleteSpace Z := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have _ : IsCompletelyMetrizableSpace C(Z, Z) :=
    (ContinuousMap.isometryEquivBoundedOfCompact Z Z).toHomeomorph
      |>.isClosedEmbedding.IsCompletelyMetrizableSpace
  exact Homeomorph.isClosedEmbedding_bilateralEmbedding.IsCompletelyMetrizableSpace

private lemma isCompletelyMetrizableSpace_homeomorph_cantor :
    IsCompletelyMetrizableSpace ((ℕ → Bool) ≃ₜ (ℕ → Bool)) := by
  have _ : CompactSpace ↥cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have _ : CompleteSpace ↥cantorSet := isClosed_cantorSet.completeSpace_coe
  have _ : IsCompletelyMetrizableSpace C(ℕ → Bool, ↥cantorSet) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (ℕ → Bool) ↥cantorSet).toHomeomorph
      |>.isClosedEmbedding.IsCompletelyMetrizableSpace
  have _ : IsCompletelyMetrizableSpace C(ℕ → Bool, ℕ → Bool) :=
    ((Homeomorph.refl (ℕ → Bool)).arrowCongr
      cantorSetHomeomorphNatToBool).symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  exact Homeomorph.isClosedEmbedding_bilateralEmbedding.IsCompletelyMetrizableSpace

private def cantorCyl (N : ℕ) (w : Fin N → Bool) : Set (ℕ → Bool) :=
  {c : ℕ → Bool | ∀ i : Fin N, c i.1 = w i}

private lemma cantorCyl_isClopen (N : ℕ) (w : Fin N → Bool) : IsClopen (cantorCyl N w) := by
  have heq : cantorCyl N w = ⋂ i : Fin N, (fun c : ℕ → Bool ↦ c i.1) ⁻¹' ({w i} : Set Bool) := by
    ext c
    simp [cantorCyl]
  rw [heq]
  exact isClopen_iInter_of_finite fun i ↦
    (isClopen_discrete ({w i} : Set Bool)).preimage (continuous_apply i.1)

private lemma cantorCyl_nonempty (N : ℕ) (w : Fin N → Bool) : (cantorCyl N w).Nonempty := by
  refine ⟨fun m ↦ if hm : m < N then w ⟨m, hm⟩ else false, fun i ↦ ?_⟩
  simp [i.isLt]

private lemma cantorCyl_pairwise_disjoint (N : ℕ) : Pairwise (Disjoint on cantorCyl N) := by
  intro w₁ w₂ hne
  dsimp only [onFun]
  rw [disjoint_left]
  intro c hc₁ hc₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact hi ((hc₁ i).symm.trans (hc₂ i))

private lemma iUnion_cantorCyl (N : ℕ) : (⋃ w : Fin N → Bool, cantorCyl N w) = univ :=
  eq_univ_of_forall fun c ↦ mem_iUnion.mpr ⟨fun i : Fin N ↦ c i.1, fun _ ↦ rfl⟩

private lemma exists_clopen_partition_nhds_homeomorph_cantor
    (h₀ : (ℕ → Bool) ≃ₜ (ℕ → Bool)) {W : Set ((ℕ → Bool) ≃ₜ (ℕ → Bool))}
    (hWo : IsOpen W) (hh₀W : h₀ ∈ W) :
    ∃ N : ℕ, {h : (ℕ → Bool) ≃ₜ (ℕ → Bool) |
        ∀ w : Fin N → Bool, MapsTo h (h₀.symm '' cantorCyl N w) (cantorCyl N w)} ⊆ W := by
  have hW_fwd : IsOpen[Homeomorph.forwardCompactOpen] W := by
    rw [← Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2]
    exact hWo
  obtain ⟨W_cm, hW_cm_open, hW_cm_eq⟩ := Homeomorph.isOpen_forwardCompactOpen_iff.mp hW_fwd
  have hh₀_cm : h₀.toContinuousMap ∈ W_cm := by
    rw [← mem_preimage, hW_cm_eq]
    exact hh₀W
  let m : MetricSpace (ℕ → Bool) := PiNat.metricSpaceOfDiscreteUniformity (fun _ ↦ rfl)
  let e := @ContinuousMap.isometryEquivBoundedOfCompact
    (ℕ → Bool) (ℕ → Bool) _ _ m.toPseudoMetricSpace
  have hW_img : IsOpen (e.toHomeomorph '' W_cm) := e.toHomeomorph.isOpen_image.mpr hW_cm_open
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp hW_img (e h₀.toContinuousMap) (mem_image_of_mem _ hh₀_cm)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  refine ⟨N, fun h hh ↦ ?_⟩
  rw [← hW_cm_eq, mem_preimage]
  have hdist_cm :
      @dist C(ℕ → Bool, ℕ → Bool)
        (@ContinuousMap.instPseudoMetricSpace (ℕ → Bool) (ℕ → Bool)
          _ _ m.toPseudoMetricSpace).toDist
        h.toContinuousMap h₀.toContinuousMap < ε := by
    refine (@ContinuousMap.dist_lt_iff (ℕ → Bool) (ℕ → Bool) _ _ m.toPseudoMetricSpace
      h.toContinuousMap h₀.toContinuousMap ε hε).mpr fun c ↦ ?_
    obtain ⟨w, hw⟩ := mem_iUnion.mp (iUnion_cantorCyl N ▸ mem_univ (h₀ c))
    have hc_img : c ∈ h₀.symm '' cantorCyl N w := ⟨h₀ c, hw, h₀.symm_apply_apply c⟩
    have hhc : h c ∈ cantorCyl N w := hh w hc_img
    have hdist_le : @dist (ℕ → Bool) m.toDist (h.toContinuousMap c) (h₀.toContinuousMap c) ≤
        (1 / 2 : ℝ) ^ N := by
      rw [Homeomorph.toContinuousMap_apply, Homeomorph.toContinuousMap_apply]
      exact (@PiNat.mem_cylinder_iff_dist_le (fun _ : ℕ ↦ Bool) _ _ _).mp
        fun i hi ↦ (hhc ⟨i, hi⟩).trans (hw ⟨i, hi⟩).symm
    exact hdist_le.trans_lt hN
  obtain ⟨g, hgW, hge⟩ :=
    hball (Metric.mem_ball.mpr ((e.dist_eq h.toContinuousMap h₀.toContinuousMap).trans_lt hdist_cm))
  exact e.toHomeomorph.injective hge ▸ hgW

private noncomputable def glueClopenPartitionHomeomorph {Z ι : Type*} [TopologicalSpace Z]
    (U V : ι → Set Z) (hUo : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ)
    (hUdisj : Pairwise (Disjoint on U)) (hVo : ∀ i, IsOpen (V i)) (hVcov : (⋃ i, V i) = univ)
    (hVdisj : Pairwise (Disjoint on V)) (h : ∀ i, U i ≃ₜ V i) : Z ≃ₜ Z := by
  classical
  let iU : Z → ι := fun c ↦ (mem_iUnion.mp (hUcov ▸ mem_univ c)).choose
  have hiU (c : Z) : c ∈ U (iU c) := (mem_iUnion.mp (hUcov ▸ mem_univ c)).choose_spec
  let iV : Z → ι := fun d ↦ (mem_iUnion.mp (hVcov ▸ mem_univ d)).choose
  have hiV (d : Z) : d ∈ V (iV d) := (mem_iUnion.mp (hVcov ▸ mem_univ d)).choose_spec
  have iU_eq {i : ι} {c : Z} (hc : c ∈ U i) : iU c = i := by
    by_contra hne
    exact disjoint_left.mp (hUdisj hne) (hiU c) hc
  have iV_eq {i : ι} {d : Z} (hd : d ∈ V i) : iV d = i := by
    by_contra hne
    exact disjoint_left.mp (hVdisj hne) (hiV d) hd
  let toFun : Z → Z := fun c ↦ (h (iU c) ⟨c, hiU c⟩ : Z)
  let invFun : Z → Z := fun d ↦ ((h (iV d)).symm ⟨d, hiV d⟩ : Z)
  have toFun_eq {i : ι} {c : Z} (hc : c ∈ U i) : toFun c = (h i ⟨c, hc⟩ : Z) := by
    have hi : iU c = i := iU_eq hc
    have hmem {j₁ j₂ : ι} (hj : j₁ = j₂) (h₁ : c ∈ U j₁) (h₂ : c ∈ U j₂) :
        (h j₁ ⟨c, h₁⟩ : Z) = (h j₂ ⟨c, h₂⟩ : Z) := by
      subst hj
      rfl
    exact hmem hi (hiU c) hc
  have invFun_eq {i : ι} {d : Z} (hd : d ∈ V i) : invFun d = ((h i).symm ⟨d, hd⟩ : Z) := by
    have hi : iV d = i := iV_eq hd
    have hmem {j₁ j₂ : ι} (hj : j₁ = j₂) (h₁ : d ∈ V j₁) (h₂ : d ∈ V j₂) :
        ((h j₁).symm ⟨d, h₁⟩ : Z) = ((h j₂).symm ⟨d, h₂⟩ : Z) := by
      subst hj
      rfl
    exact hmem hi (hiV d) hd
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun c ↦ ?_
      right_inv := fun d ↦ ?_
      continuous_toFun := continuous_iff_continuousAt.mpr fun c ↦ ?_
      continuous_invFun := continuous_iff_continuousAt.mpr fun d ↦ ?_ }
  · have hmem : toFun c ∈ V (iU c) := (h (iU c) ⟨c, hiU c⟩).2
    rw [invFun_eq hmem]
    have hval : (⟨toFun c, hmem⟩ : V (iU c)) = h (iU c) ⟨c, hiU c⟩ := Subtype.ext rfl
    rw [hval, (h (iU c)).symm_apply_apply]
  · have hmem : invFun d ∈ U (iV d) := ((h (iV d)).symm ⟨d, hiV d⟩).2
    rw [toFun_eq hmem]
    have hval : (⟨invFun d, hmem⟩ : U (iV d)) = (h (iV d)).symm ⟨d, hiV d⟩ := Subtype.ext rfl
    rw [hval, (h (iV d)).apply_symm_apply]
  · have hcon : ContinuousOn toFun (U (iU c)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : (U (iU c)).domRestrict toFun = fun x : U (iU c) ↦ (h (iU c) x : Z) := by
        ext x
        exact toFun_eq x.2
      rw [hres]
      exact continuous_subtype_val.comp (h (iU c)).continuous
    exact hcon.continuousAt ((hUo (iU c)).mem_nhds (hiU c))
  · have hcon : ContinuousOn invFun (V (iV d)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : (V (iV d)).domRestrict invFun = fun y : V (iV d) ↦ ((h (iV d)).symm y : Z) := by
        ext y
        exact invFun_eq y.2
      rw [hres]
      exact continuous_subtype_val.comp (h (iV d)).symm.continuous
    exact hcon.continuousAt ((hVo (iV d)).mem_nhds (hiV d))

end HomeomorphCantorTopology

section FiberExtensionMain

private noncomputable def restrictFiberHomeomorph {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {P' : Set (X × Z)} {K' : Set (Y × Z)}
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1)
    (x : X) {U V : Set Z}
    (hUV : ∀ c : Z, (hxc : (x, c) ∈ P') → c ∈ U → (f ⟨(x, c), hxc⟩).1.2 ∈ V)
    (hVU : ∀ d : Z, (hyd : (g x, d) ∈ K') → d ∈ V → (f.symm ⟨(g x, d), hyd⟩).1.2 ∈ U) :
    ↥(U ∩ {c : Z | (x, c) ∈ P'}) ≃ₜ ↥(V ∩ {d : Z | (g x, d) ∈ K'}) where
  toFun c := ⟨(f ⟨(x, c.1), c.2.2⟩).1.2,
    hUV c.1 c.2.2 c.2.1,
    by
      change (g x, (f ⟨(x, c.1), c.2.2⟩).1.2) ∈ K'
      rw [hfg ⟨(x, c.1), c.2.2⟩]
      exact (f ⟨(x, c.1), c.2.2⟩).2⟩
  invFun d :=
    let p := f.symm ⟨(g x, d.1), d.2.2⟩
    ⟨p.1.2, hVU d.1 d.2.2 d.2.1, by
      have hfst : p.1.1 = x := by
        apply g.injective
        have h := hfg p
        dsimp only [p] at h ⊢
        rw [f.apply_symm_apply] at h
        exact h
      change (x, p.1.2) ∈ P'
      rw [show (x, p.1.2) = p.1 from Prod.ext hfst.symm rfl]
      exact p.2⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    have hq : (⟨(g x, (f ⟨(x, c.1), c.2.2⟩).1.2), by
        change (g x, (f ⟨(x, c.1), c.2.2⟩).1.2) ∈ K'
        rw [hfg ⟨(x, c.1), c.2.2⟩]
        exact (f ⟨(x, c.1), c.2.2⟩).2⟩ : K') = f ⟨(x, c.1), c.2.2⟩ :=
      Subtype.ext (Prod.ext (hfg ⟨(x, c.1), c.2.2⟩) rfl)
    rw [hq, f.symm_apply_apply]
  right_inv d := by
    apply Subtype.ext
    dsimp only
    let p := f.symm ⟨(g x, d.1), d.2.2⟩
    have hfst : p.1.1 = x := by
      apply g.injective
      have h := hfg p
      dsimp only [p] at h ⊢
      rw [f.apply_symm_apply] at h
      exact h
    have hp : (⟨(x, p.1.2), by
        change (x, p.1.2) ∈ P'
        rw [show (x, p.1.2) = p.1 from Prod.ext hfst.symm rfl]
        exact p.2⟩ : P') = p :=
      Subtype.ext (Prod.ext hfst.symm rfl)
    change (f ⟨(x, p.1.2), _⟩).1.2 = d.1
    rw [hp]
    simp [p]
  continuous_toFun :=
    ((continuous_subtype_val.comp f.continuous).comp
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).snd.subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp f.symm.continuous).comp
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).snd.subtype_mk _

private def fiberExtensionMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P' : Set (X × (ℕ → Bool))} {K' : Set (Y × (ℕ → Bool))}
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (x : X) : Set ((ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
  {h | ∀ c : ℕ → Bool, (hxc : (x, c) ∈ P') → (g x, h c) = (f ⟨(x, c), hxc⟩).1}

private lemma fiberExtensionMap_nonempty {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P' : Set (X × (ℕ → Bool))} {K' : Set (Y × (ℕ → Bool))}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {c : ℕ → Bool | (x, c) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {c : ℕ → Bool | (y, c) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) (x : X) :
    (fiberExtensionMap f g x).Nonempty := by
  let Px : Set (ℕ → Bool) := {c | (x, c) ∈ P'}
  let Ky : Set (ℕ → Bool) := {d | (g x, d) ∈ K'}
  have hPx_closed : IsClosed Px := hP'c.preimage (continuous_const.prodMk continuous_id)
  have hKy_closed : IsClosed Ky := hK'c.preimage (continuous_const.prodMk continuous_id)
  have hPx_eq : univ ∩ Px = Px := univ_inter Px
  have hKy_eq : univ ∩ Ky = Ky := univ_inter Ky
  let fx₀ := restrictFiberHomeomorph f g hfg x (U := univ) (V := univ)
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
  let fx : Px ≃ₜ Ky :=
    ((Homeomorph.setCongr hPx_eq).symm.trans fx₀).trans (Homeomorph.setCongr hKy_eq)
  obtain ⟨h, hh⟩ := exists_homeomorph_cantor_extend_of_isNowhereDense
    hPx_closed (hP'nd x) hKy_closed (hK'nd (g x)) fx
  refine ⟨h, fun c hxc ↦ ?_⟩
  exact Prod.ext (hfg ⟨(x, c), hxc⟩) (hh ⟨c, hxc⟩)

private lemma fiberExtensionMap_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P' : Set (X × (ℕ → Bool))} {K' : Set (Y × (ℕ → Bool))}
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) (x : X) :
    IsClosed (fiberExtensionMap f g x) := by
  have heq : fiberExtensionMap f g x = ⋂ p : {c : ℕ → Bool // (x, c) ∈ P'},
      {h : (ℕ → Bool) ≃ₜ (ℕ → Bool) | h p.1 = (f ⟨(x, p.1), p.2⟩).1.2} := by
    ext h
    simp only [fiberExtensionMap, mem_ofPred_eq, mem_iInter, Subtype.forall]
    refine ⟨fun hh c hxc ↦ congrArg Prod.snd (hh c hxc), fun hh c hxc ↦ ?_⟩
    exact Prod.ext (hfg ⟨(x, c), hxc⟩) (hh c hxc)
  rw [heq]
  exact isClosed_iInter fun p ↦ isClosed_eq (continuous_eval_const p.1) continuous_const

private lemma fiberExtensionMap_isLowerSemicontinuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {P' : Set (X × (ℕ → Bool))} {K' : Set (Y × (ℕ → Bool))}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {c : ℕ → Bool | (x, c) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {c : ℕ → Bool | (y, c) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    IsLowerSemicontinuousSetValued (fiberExtensionMap f g) := by
  rw [isLowerSemicontinuousSetValued_iff_forall]
  intro x₀ h₀ hh₀ W hWo hh₀W
  obtain ⟨N, hN_sub⟩ := exists_clopen_partition_nhds_homeomorph_cantor h₀ hWo hh₀W
  let V : (Fin N → Bool) → Set (ℕ → Bool) := cantorCyl N
  let U : (Fin N → Bool) → Set (ℕ → Bool) := fun w ↦ h₀.symm '' V w
  have hV_clopen (w : Fin N → Bool) : IsClopen (V w) := cantorCyl_isClopen N w
  have hV_ne (w : Fin N → Bool) : (V w).Nonempty := cantorCyl_nonempty N w
  have hV_disj : Pairwise (Disjoint on V) := cantorCyl_pairwise_disjoint N
  have hV_cov : (⋃ w, V w) = univ := iUnion_cantorCyl N
  have hU_clopen (w : Fin N → Bool) : IsClopen (U w) :=
    ⟨h₀.symm.isClosed_image.mpr (hV_clopen w).isClosed,
      h₀.symm.isOpenMap _ (hV_clopen w).isOpen⟩
  have hU_ne (w : Fin N → Bool) : (U w).Nonempty := (hV_ne w).image h₀.symm
  have hU_disj : Pairwise (Disjoint on U) := fun w₁ w₂ hne ↦ by
    dsimp only [onFun]
    rw [disjoint_left]
    rintro c ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, hd_eq⟩
    have hd : d₂ = d₁ := h₀.symm.injective hd_eq
    exact disjoint_left.mp (hV_disj hne) hd₁ (hd ▸ hd₂)
  have hU_cov : (⋃ w, U w) = univ := eq_univ_of_forall fun c ↦ by
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hV_cov ▸ mem_univ (h₀ c))
    exact mem_iUnion.mpr ⟨w, h₀ c, hw, h₀.symm_apply_apply c⟩
  let B (w : Fin N → Bool) : Set (X × (ℕ → Bool)) :=
    Subtype.val '' {p : P' | p.1.2 ∈ U w ∧ (f p).1.2 ∉ V w}
  have hB_closed (w : Fin N → Bool) : IsClosed (B w) := by
    have hS_closed : IsClosed {p : P' | p.1.2 ∈ U w ∧ (f p).1.2 ∉ V w} :=
      ((hU_clopen w).isClosed.preimage (continuous_snd.comp continuous_subtype_val)).inter
        ((hV_clopen w).isOpen.isClosed_compl.preimage
          (continuous_snd.comp (continuous_subtype_val.comp f.continuous)))
    exact hP'c.isClosedEmbedding_subtypeVal.isClosedMap _ hS_closed
  let O : Set X := ⋂ w : Fin N → Bool, (Prod.fst '' B w)ᶜ
  have hO_open : IsOpen O := isOpen_iInter_of_finite fun w ↦
    (isClosedMap_fst_of_compactSpace (B w) (hB_closed w)).isOpen_compl
  have hx₀O : x₀ ∈ O := by
    rw [mem_iInter]
    intro w hmem
    obtain ⟨z, ⟨p, ⟨hpU, hpV⟩, rfl⟩, hzx₀⟩ := hmem
    have hx₀c : (x₀, p.1.2) ∈ P' := by
      rw [← hzx₀]
      exact p.2
    have hh₀p := hh₀ p.1.2 hx₀c
    have hpeq : p = ⟨(x₀, p.1.2), hx₀c⟩ := Subtype.ext (Prod.ext hzx₀ rfl)
    have hf_snd : (f p).1.2 = h₀ p.1.2 := by
      rw [hpeq]
      exact (congrArg Prod.snd hh₀p).symm
    obtain ⟨d, hdV, hdc⟩ := hpU
    have hh₀d : h₀ p.1.2 ∈ V w := by
      rw [← hdc, h₀.apply_symm_apply]
      exact hdV
    exact hpV (hf_snd ▸ hh₀d)
  refine ⟨O, hO_open, hx₀O, fun x hxO ↦ ?_⟩
  have hUV (w : Fin N → Bool) (c : ℕ → Bool) (hxc : (x, c) ∈ P') (hcU : c ∈ U w) :
      (f ⟨(x, c), hxc⟩).1.2 ∈ V w := by
    by_contra hnotV
    have hmem : x ∈ Prod.fst '' B w :=
      ⟨(x, c), ⟨⟨(x, c), hxc⟩, ⟨hcU, hnotV⟩, rfl⟩, rfl⟩
    exact (mem_iInter.mp hxO w) hmem
  have hVU (w : Fin N → Bool) (d : ℕ → Bool) (hgd : (g x, d) ∈ K') (hdV : d ∈ V w) :
      (f.symm ⟨(g x, d), hgd⟩).1.2 ∈ U w := by
    let p := f.symm ⟨(g x, d), hgd⟩
    obtain ⟨w', hw'⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ p.1.2)
    have hp_fst : p.1.1 = x := by
      apply g.injective
      have h := hfg p
      dsimp only [p] at h ⊢
      rw [f.apply_symm_apply] at h
      exact h
    have hpxc : (x, p.1.2) ∈ P' := by
      rw [← hp_fst]
      exact p.2
    have hpeq : p = ⟨(x, p.1.2), hpxc⟩ := Subtype.ext (Prod.ext hp_fst rfl)
    have hV' : (f ⟨(x, p.1.2), hpxc⟩).1.2 ∈ V w' := hUV w' p.1.2 hpxc hw'
    have hf_snd : (f ⟨(x, p.1.2), hpxc⟩).1.2 = d := by
      rw [← hpeq]
      simp [p]
    have hww' : w' = w := by
      by_contra hne
      exact disjoint_left.mp (hV_disj hne) (hf_snd ▸ hV') hdV
    exact hww' ▸ hw'
  have hex_w (w : Fin N → Bool) :
      ∃ h_w : U w ≃ₜ V w,
        ∀ p : ↥(U w ∩ {c : ℕ → Bool | (x, c) ∈ P'}),
          (h_w ⟨p.1, p.2.1⟩ : ℕ → Bool) = (f ⟨(x, p.1), p.2.2⟩).1.2 := by
    let Px_w : Set (ℕ → Bool) := U w ∩ {c | (x, c) ∈ P'}
    let Ky_w : Set (ℕ → Bool) := V w ∩ {d | (g x, d) ∈ K'}
    have hPx_closed : IsClosed Px_w :=
      (hU_clopen w).isClosed.inter (hP'c.preimage (continuous_const.prodMk continuous_id))
    have hKy_closed : IsClosed Ky_w :=
      (hV_clopen w).isClosed.inter (hK'c.preimage (continuous_const.prodMk continuous_id))
    have hPx_nd : IsNowhereDense Px_w := (hP'nd x).mono inter_subset_right
    have hKy_nd : IsNowhereDense Ky_w := (hK'nd (g x)).mono inter_subset_right
    let fx_w := restrictFiberHomeomorph f g hfg x (U := U w) (V := V w) (hUV w) (hVU w)
    obtain ⟨h_w, hh_w⟩ := exists_homeomorph_clopen_cantor_extend
      (hU_clopen w) (hU_ne w) (hV_clopen w) (hV_ne w) inter_subset_left inter_subset_left
      hPx_closed hPx_nd hKy_closed hKy_nd fx_w
    exact ⟨h_w, fun p ↦ hh_w p⟩
  choose hw hhw using hex_w
  let hx : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    glueClopenPartitionHomeomorph U V
      (fun w ↦ (hU_clopen w).isOpen) hU_cov hU_disj
      (fun w ↦ (hV_clopen w).isOpen) hV_cov hV_disj hw
  have hx_apply {w : Fin N → Bool} {c : ℕ → Bool} (hc : c ∈ U w) :
      hx c = (hw w ⟨c, hc⟩ : ℕ → Bool) := by
    have hiU_eq : (mem_iUnion.mp (hU_cov ▸ mem_univ c)).choose = w := by
      by_contra hne
      exact disjoint_left.mp (hU_disj hne)
        (mem_iUnion.mp (hU_cov ▸ mem_univ c)).choose_spec hc
    change ((hw (mem_iUnion.mp (hU_cov ▸ mem_univ c)).choose)
      ⟨c, (mem_iUnion.mp (hU_cov ▸ mem_univ c)).choose_spec⟩ : ℕ → Bool) =
      (hw w ⟨c, hc⟩ : ℕ → Bool)
    have hsubst {w₁ w₂ : Fin N → Bool} (heq : w₁ = w₂) (h₁ : c ∈ U w₁) (h₂ : c ∈ U w₂) :
        (hw w₁ ⟨c, h₁⟩ : ℕ → Bool) = (hw w₂ ⟨c, h₂⟩ : ℕ → Bool) := by
      subst heq
      rfl
    exact hsubst hiU_eq _ hc
  refine ⟨hx, fun c hxc ↦ ?_, hN_sub fun w c hc ↦ ?_⟩
  · obtain ⟨w, hcw⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ c)
    rw [hx_apply hcw, hhw w ⟨c, hcw, hxc⟩]
    exact Prod.ext (hfg ⟨(x, c), hxc⟩) rfl
  · rw [hx_apply hc]
    exact (hw w ⟨c, hc⟩).2

/-- **Fiberwise homeomorphism extension over zero-dimensional paracompact Hausdorff bases**. -/
theorem exists_fiberwise_homeomorph_extend_cantor
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hX : HasCoveringDimLE X 0) [TopologicalSpace Y]
    {P' : Set (X × (ℕ → Bool))} {K' : Set (Y × (ℕ → Bool))}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {c : ℕ → Bool | (x, c) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {c : ℕ → Bool | (y, c) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × (ℕ → Bool)) ≃ₜ (Y × (ℕ → Bool)),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x c, (F (x, c)).1 = g x) := by
  have _ : IsCompletelyMetrizableSpace ((ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
    isCompletelyMetrizableSpace_homeomorph_cantor
  obtain ⟨φ, hφ⟩ := exists_continuous_selection_of_isCompletelyMetrizableSpace hX
    (fiberExtensionMap_isLowerSemicontinuous hP'c hK'c hP'nd hK'nd f g hfg)
    (fiberExtensionMap_nonempty hP'c hK'c hP'nd hK'nd f g hfg)
    (fiberExtensionMap_isClosed f g hfg)
  let F : (X × (ℕ → Bool)) ≃ₜ (Y × (ℕ → Bool)) :=
    { toFun := fun z ↦ (g z.1, φ z.1 z.2)
      invFun := fun w ↦ (g.symm w.1, (φ (g.symm w.1)).symm w.2)
      left_inv := fun z ↦ by simp
      right_inv := fun w ↦ by simp
      continuous_toFun :=
        (g.continuous.comp continuous_fst).prodMk
          (continuous_eval.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd))
      continuous_invFun :=
        (g.symm.continuous.comp continuous_fst).prodMk
          (continuous_eval.comp
            (((Homeomorph.continuous_symm_bilateral.comp φ.continuous).comp
              (g.symm.continuous.comp continuous_fst)).prodMk continuous_snd)) }
  exact ⟨F, fun p ↦ hφ p.1.1 p.1.2 p.2, fun x c ↦ rfl⟩

/-- Compact Hausdorff zero-dimensional specialization of fiberwise homeomorphism extension over
$\mathbb{N} \to \mathrm{Bool}$. -/
theorem exists_fiberwise_homeomorph_extend_cantor_of_compact
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [TopologicalSpace Y] {P' : Set (X × (ℕ → Bool))} {K' : Set (Y × (ℕ → Bool))}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {c : ℕ → Bool | (x, c) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {c : ℕ → Bool | (y, c) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × (ℕ → Bool)) ≃ₜ (Y × (ℕ → Bool)),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x c, (F (x, c)).1 = g x) :=
  exists_fiberwise_homeomorph_extend_cantor
    (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace X)
    hP'c hK'c hP'nd hK'nd f g hfg

private lemma isNowhereDense_singleton_cantor (c₀ : ℕ → Bool) :
    IsNowhereDense ({c₀} : Set (ℕ → Bool)) := by
  rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro c hc
  have hce : c = c₀ := interior_subset hc
  have hsing : ({c₀} : Set (ℕ → Bool)) = interior ({c₀} : Set (ℕ → Bool)) :=
    Subset.antisymm (singleton_subset_iff.mpr (hce ▸ hc)) interior_subset
  exact not_isOpen_singleton_nat_bool c₀ (hsing ▸ isOpen_interior)

/-- Positive non-vacuity witness for `exists_fiberwise_homeomorph_extend_cantor_of_compact` on
$(\mathbb{N} \to \mathrm{Bool}) \times (\mathbb{N} \to \mathrm{Bool})$. -/
theorem exists_nontrivial_fiberwise_homeomorph_extend_cantor :
    let c₀ : ℕ → Bool := fun _ ↦ false
    let P' : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | p.2 = c₀}
    let K' : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | p.1 = p.2}
    ∃ (f : P' ≃ₜ K') (F : ((ℕ → Bool) × (ℕ → Bool)) ≃ₜ ((ℕ → Bool) × (ℕ → Bool))),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x : ℕ → Bool, F (x, c₀) = (x, x)) ∧
        (∀ x c, (F (x, c)).1 = x) := by
  let c₀ : ℕ → Bool := fun _ ↦ false
  let P' : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | p.2 = c₀}
  let K' : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | p.1 = p.2}
  have hP'c : IsClosed P' := isClosed_eq continuous_snd continuous_const
  have hK'c : IsClosed K' := isClosed_eq continuous_fst continuous_snd
  have hP'nd (x : ℕ → Bool) : IsNowhereDense {c : ℕ → Bool | (x, c) ∈ P'} := by
    simpa [P'] using isNowhereDense_singleton_cantor c₀
  have hK'nd (y : ℕ → Bool) : IsNowhereDense {c : ℕ → Bool | (y, c) ∈ K'} := by
    have heq : {c : ℕ → Bool | (y, c) ∈ K'} = {y} := by
      ext c
      simp [K', eq_comm]
    rw [heq]
    exact isNowhereDense_singleton_cantor y
  let f : P' ≃ₜ K' :=
    { toFun := fun p ↦ ⟨(p.1.1, p.1.1), rfl⟩
      invFun := fun q ↦ ⟨(q.1.1, c₀), rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2.symm)
      right_inv := fun q ↦ Subtype.ext (Prod.ext rfl q.2)
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _ }
  obtain ⟨F, hF_ext, hF_fst⟩ := exists_fiberwise_homeomorph_extend_cantor_of_compact
    hP'c hK'c hP'nd hK'nd f (Homeomorph.refl (ℕ → Bool)) fun _ ↦ rfl
  refine ⟨f, F, hF_ext, fun x ↦ ?_, hF_fst⟩
  exact hF_ext ⟨(x, c₀), rfl⟩

end FiberExtensionMain

end Papers.arxiv_2109_07214
