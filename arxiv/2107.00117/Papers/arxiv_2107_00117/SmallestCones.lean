module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.Scalarization

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Smallest Cones for Closed Convex Vector-Valued Maps

This module formalizes Section 3.5 of `arXiv:2107.00117v1` under
standard Lean axioms: non-existence of $\hat{K}_F$ for $\delta_{(0, 1]}$, Lemma 26 on cones of
closed scalarizations, Pennanen's relative-interior lower-semicontinuity criterion, Proposition 27
characterizing the dual cone $-\hat{K}_F^\circ$, Corollary 29 giving sufficient and necessary
conditions to omit closures, and Proposition 30 characterizing $K_F = \hat{K}_F$.

## Main declarations

- Non-existence witness: `kEpigraph_extendFromDom_Ioc_zero`,
  `not_isKClosed_extendFromDom_Ioc_zero`, `not_hasHatKF_extendFromDom_Ioc_zero`.
- Closed scalarization cones: `closure_scalarize_gamma0Set_empty_or_cone`,
  `isCone_scalarize_gamma0OnSet`, `convex_scalarize_gamma0OnSet`.
- Pennanen Corollary 7.4(ii): `scalarize_mem_gamma0Set_of_mem_intrinsicInterior_dualCone`.
- Dual cone of $\hat{K}_F$:
  `dualCone_hatKFCone_eq_closure_gamma0Set`, `dualCone_hatKFCone_eq_closure_gamma0OnSet`.
- Closure-removal criteria:
  `dualCone_hatKFCone_eq_gamma0OnSet_iff`, `isClosed_gamma0OnSet_of_seq_not_tendsto_top`,
  `isClosed_gamma0OnSet_of_local_continuous_kMajorant`,
  `dualCone_hatKFCone_eq_gamma0OnSet_of_intrinsicInterior_eq`.
- Coincidence of $K_F$ and $\hat{K}_F$:
  `hasHatKF_and_kFCone_eq_hatKFCone_iff`, `kFCone_eq_hatKFCone_iff`.

## Source correspondence

- Section 3.5 (lines 924–1084 of `arXiv:2107.00117v1`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Non-existence of $\hat{K}_F$ for $\delta_{(0, 1]}$ -/

section NonExistenceWitness

/-- For any cone/set `K : Set ℝ`, the $K$-epigraph of the indicator map
`extendFromDom (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (0 : ℝ))` equals `Set.Ioc 0 1 ×ˢ K`. -/
theorem kEpigraph_extendFromDom_Ioc_zero (K : Set ℝ) :
    kEpigraph K (extendFromDom (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (0 : ℝ))) =
      Set.Ioc (0 : ℝ) 1 ×ˢ K := by
  ext ⟨x, y⟩
  rw [mem_kEpigraph_extendFromDom_iff]
  simp [coneLE_iff]

/-- For any cone `K : Set ℝ`, `extendFromDom (Set.Ioc (0 : ℝ) 1) (fun _ ↦ 0)` is not
$K$-closed. -/
theorem not_isKClosed_extendFromDom_Ioc_zero {K : Set ℝ} (hK : IsCone K) :
    ¬ IsKClosed K (extendFromDom (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (0 : ℝ))) := by
  intro hcl
  rw [isKClosed_iff, kEpigraph_extendFromDom_Ioc_zero] at hcl
  let seq : ℕ → ℝ × ℝ := fun k ↦ (1 / ((k : ℝ) + 2), 0)
  have hmem : ∀ k : ℕ, seq k ∈ Set.Ioc (0 : ℝ) 1 ×ˢ K := fun k ↦
    ⟨⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩, hK.zero_mem⟩
  have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto seq atTop (𝓝 ((0 : ℝ), 0)) := ht0.prodMk_nhds tendsto_const_nhds
  have h0_mem := hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)
  exact (lt_self_iff_false (0 : ℝ)).mp h0_mem.1.1

/-- `extendFromDom (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (0 : ℝ))` admits no closed convex cone `K`
making it $K$-convex and $K$-closed (Section 3.5, line 927). -/
theorem not_hasHatKF_extendFromDom_Ioc_zero :
    ¬ HasHatKF (extendFromDom (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (0 : ℝ))) := by
  intro hhat
  obtain ⟨K, hK, _, _, _, hcl⟩ := hasHatKF_iff.mp hhat
  exact not_isKClosed_extendFromDom_Ioc_zero hK hcl

end NonExistenceWitness

/-! ### Lemma 26: cones of scalarizations in $\Gamma_0(E_1)$ and $\Gamma_0(D)$ -/

section Lemma26

private theorem isClosedFun_scalarize_smul_pos {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {t : ℝ} (ht : 0 < t) {u : E₂}
    {F : E₁ → WithTop E₂} (hu : IsClosedFun (scalarize u F)) :
    IsClosedFun (scalarize (t • u) F) := by
  let L : E₁ × ℝ → E₁ × ℝ := fun p ↦ (p.1, t⁻¹ * p.2)
  have hL_cont : Continuous L := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hpre : epigraph (scalarize (t • u) F) = L ⁻¹' epigraph (scalarize u F) := by
    ext ⟨x, r⟩
    simp only [Set.mem_preimage, mem_epigraph_iff, scalarize_smul_pos ht, L]
    cases hFx : scalarize u F x with
    | top => simp [EReal.coe_mul_top_of_pos ht, -EReal.coe_mul]
    | bot => exact absurd hFx (scalarize_ne_bot u F x)
    | coe s =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ ht.ne'] using
          mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le,
        fun h ↦ by simpa [mul_inv_cancel_left₀ ht.ne'] using
          mul_le_mul_of_nonneg_left h ht.le⟩
  rw [isClosedFun_iff, hpre]
  exact (isClosedFun_iff.mp hu).preimage hL_cont

private theorem isRelClosedFun_scalarize_smul_pos {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {D : Set E₁} {t : ℝ} (ht : 0 < t) {u : E₂}
    {F : E₁ → WithTop E₂} (hu : IsRelClosedFun D (scalarize u F)) :
    IsRelClosedFun D (scalarize (t • u) F) := by
  rw [isRelClosedFun_iff_exists_closed] at hu ⊢
  obtain ⟨C, hC_cl, hC_eq⟩ := hu
  let L : E₁ × ℝ → E₁ × ℝ := fun p ↦ (p.1, t⁻¹ * p.2)
  have hL_cont : Continuous L := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  refine ⟨L ⁻¹' C, hC_cl.preimage hL_cont, ?_⟩
  ext ⟨x, r⟩
  have hmem_epi : (x, r) ∈ epigraph (scalarize (t • u) F) ↔
      L (x, r) ∈ epigraph (scalarize u F) := by
    simp only [mem_epigraph_iff, scalarize_smul_pos ht, L]
    cases hFx : scalarize u F x with
    | top => simp [EReal.coe_mul_top_of_pos ht, -EReal.coe_mul]
    | bot => exact absurd hFx (scalarize_ne_bot u F x)
    | coe s =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ ht.ne'] using
          mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le,
        fun h ↦ by simpa [mul_inv_cancel_left₀ ht.ne'] using
          mul_le_mul_of_nonneg_left h ht.le⟩
  have hmem_D : (x, r) ∈ D ×ˢ (Set.univ : Set ℝ) ↔ L (x, r) ∈ D ×ˢ (Set.univ : Set ℝ) := by
    simp [L]
  have hsub := Set.ext_iff.mp hC_eq (L (x, r))
  simp only [Set.mem_inter_iff] at hsub
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩
    have hL1 := hsub.mp ⟨hmem_epi.mp h1, hmem_D.mp h2⟩
    exact ⟨hL1.1, h2⟩
  · rintro ⟨h1, h2⟩
    have hL2 := hsub.mpr ⟨h1, hmem_D.mp h2⟩
    exact ⟨hmem_epi.mpr hL2.1, h2⟩

private theorem isConvexFun_scalarize_add {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {u v : E₂} {F : E₁ → WithTop E₂}
    (hdom : Convex ℝ (domMap F)) (hu : IsConvexFun (scalarize u F))
    (hv : IsConvexFun (scalarize v F)) : IsConvexFun (scalarize (u + v) F) := by
  rw [isConvexFun_iff_secant (scalarize_ne_bot _ F), effDom_scalarize]
  have hu_sec := ((isConvexFun_iff_secant (scalarize_ne_bot u F)).mp hu).2
  have hv_sec := ((isConvexFun_iff_secant (scalarize_ne_bot v F)).mp hv).2
  rw [effDom_scalarize] at hu_sec hv_sec
  refine ⟨hdom, fun x hx y hy α hα ↦ ?_⟩
  obtain ⟨yx, hyx⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hx)
  obtain ⟨yy, hyy⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hy)
  have hz : α • x + (1 - α) • y ∈ domMap F :=
    hdom hx hy hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)
  obtain ⟨yz, hyz⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hz)
  have h1 := hu_sec x hx y hy α hα
  have h2 := hv_sec x hx y hy α hα
  rw [scalarize_of_eq_coe hyx.symm, scalarize_of_eq_coe hyy.symm, scalarize_of_eq_coe hyz.symm,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2 ⊢
  simp only [inner_add_left]
  nlinarith

private theorem isConvexFun_scalarize_convex_comb {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {u v : E₂} {F : E₁ → WithTop E₂}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : IsConvexFun (scalarize u F)) (hv : IsConvexFun (scalarize v F)) :
    IsConvexFun (scalarize (a • u + b • v) F) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hv
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hu
    · have hdom : Convex ℝ (domMap F) := by
        rw [← effDom_scalarize u F]
        exact ((isConvexFun_iff_secant (scalarize_ne_bot u F)).mp hu).1
      exact isConvexFun_scalarize_add hdom (isConvexFun_scalarize_smul_pos ha_pos hu)
        (isConvexFun_scalarize_smul_pos hb_pos hv)

private theorem isClosedFun_scalarize_add {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {u v : E₂} {F : E₁ → WithTop E₂}
    (hu : IsClosedFun (scalarize u F)) (hv : IsClosedFun (scalarize v F)) :
    IsClosedFun (scalarize (u + v) F) := by
  rw [isClosedFun_iff_lowerSemicontinuous] at hu hv ⊢
  intro x y hxy
  have hf_sum : scalarize (u + v) F = scalarize u F + scalarize v F :=
    funext fun z ↦ scalarize_add u v F z
  rw [hf_sum] at hxy ⊢
  exact (hu.add' hv (fun z ↦
    EReal.continuousAt_add (Or.inr (scalarize_ne_bot v F z))
      (Or.inl (scalarize_ne_bot u F z)))) x y hxy

/-- Lemma 26a: the closure of `{u | scalarize u F ∈ gamma0Set E₁}` is
either empty or a closed convex cone. -/
theorem closure_scalarize_gamma0Set_empty_or_cone {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [TopologicalSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (F : E₁ → WithTop E₂) :
    let S := {u : E₂ | scalarize u F ∈ gamma0Set E₁}
    closure S = ∅ ∨ (IsCone (closure S) ∧ IsClosed (closure S) ∧ Convex ℝ (closure S)) := by
  intro S
  by_cases hne : (closure S).Nonempty
  · right
    have hSne : S.Nonempty := closure_nonempty_iff.mp hne
    have hSconv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦ by
      rw [Set.mem_ofPred_eq, mem_gamma0Set_iff, mem_gammaSet_iff] at hu hv ⊢
      refine ⟨⟨isProperFun_scalarize_iff.mpr (isProperFun_scalarize_iff.mp hu.1.1),
        isConvexFun_scalarize_convex_comb ha hb hab hu.1.2 hv.1.2⟩, ?_⟩
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hv.2
      · rcases hb.eq_or_lt with rfl | hb_pos
        · rw [add_zero] at hab; subst hab; simpa using hu.2
        · exact isClosedFun_scalarize_add (isClosedFun_scalarize_smul_pos ha_pos hu.2)
            (isClosedFun_scalarize_smul_pos hb_pos hv.2)
    have hcl_conv : Convex ℝ (closure S) := hSconv.closure
    have hcl_cone : IsCone (closure S) := by
      refine isCone_iff.mpr ⟨hne, fun u hu t ht ↦ ?_⟩
      rw [Metric.mem_closure_iff] at hu ⊢
      intro ε hε
      rcases ht.eq_or_lt with rfl | ht_pos
      · obtain ⟨u₀, hu₀⟩ := hSne
        have hpos : (0 : ℝ) < ε / (2 * (‖u₀‖ + 1)) := div_pos hε (by positivity)
        have hsmul : (ε / (2 * (‖u₀‖ + 1))) • u₀ ∈ S := by
          rw [Set.mem_ofPred_eq, mem_gamma0Set_iff, mem_gammaSet_iff] at hu₀ ⊢
          exact ⟨⟨isProperFun_scalarize_iff.mpr (isProperFun_scalarize_iff.mp hu₀.1.1),
            isConvexFun_scalarize_smul_pos hpos hu₀.1.2⟩,
            isClosedFun_scalarize_smul_pos hpos hu₀.2⟩
        refine ⟨_, hsmul, ?_⟩
        rw [zero_smul, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
          div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg u₀]
      · obtain ⟨w, hwS, hw_dist⟩ := hu (ε / t) (div_pos hε ht_pos)
        have hw_smul : t • w ∈ S := by
          rw [Set.mem_ofPred_eq, mem_gamma0Set_iff, mem_gammaSet_iff] at hwS ⊢
          exact ⟨⟨isProperFun_scalarize_iff.mpr (isProperFun_scalarize_iff.mp hwS.1.1),
            isConvexFun_scalarize_smul_pos ht_pos hwS.1.2⟩,
            isClosedFun_scalarize_smul_pos ht_pos hwS.2⟩
        refine ⟨t • w, hw_smul, ?_⟩
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact (mul_lt_mul_of_pos_left hw_dist ht_pos).trans_eq (mul_div_cancel₀ ε ht_pos.ne')
    exact ⟨hcl_cone, isClosed_closure, hcl_conv⟩
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- Lemma 26b (cone property): when `F` is proper with convex effective domain,
`{u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}` is a cone. -/
theorem isCone_scalarize_gamma0OnSet {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {F : E₁ → WithTop E₂} (hprop : IsProperMap F)
    (hdom : Convex ℝ (domMap F)) :
    IsCone {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)} := by
  have h0 : scalarize (0 : E₂) F ∈ gamma0OnSet (domMap F) := by
    rw [mem_gamma0OnSet_iff, mem_gammaSet_iff, scalarize_zero]
    refine ⟨⟨isProperFun_iff.mpr ?_, ?_⟩, ?_⟩
    · refine ⟨?_, VariationalAnalysis.charIndicator_ne_bot (domMap F)⟩
      obtain ⟨x₀, hx₀⟩ := isProperMap_iff.mp hprop
      exact ⟨x₀, by
        rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_mem hx₀]
        exact EReal.coe_lt_top 0⟩
    · rw [isConvexFun_iff, epigraph_def, VariationalAnalysis.convex_epigraph_charIndicator_iff]
      exact hdom
    · rw [isRelClosedFun_def]
      have hEq : (Subtype.val : domMap F ×ˢ (Set.univ : Set ℝ) → E₁ × ℝ) ⁻¹'
          epigraph (VariationalAnalysis.charIndicator (domMap F)) =
          (fun q : domMap F ×ˢ (Set.univ : Set ℝ) ↦ q.1.2) ⁻¹' Set.Ici (0 : ℝ) := by
        ext ⟨⟨x, r⟩, hx, _⟩
        simp [VariationalAnalysis.charIndicator_of_mem hx]
      rw [hEq]
      exact isClosed_Ici.preimage (continuous_snd.comp continuous_subtype_val)
  refine isCone_iff.mpr ⟨⟨0, h0⟩, fun u hu t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul]; exact h0
  · rw [Set.mem_ofPred_eq, mem_gamma0OnSet_iff, mem_gammaSet_iff] at hu ⊢
    exact ⟨⟨isProperFun_scalarize_iff.mpr hprop, isConvexFun_scalarize_smul_pos ht_pos hu.1.2⟩,
      isRelClosedFun_scalarize_smul_pos ht_pos hu.2⟩

/-- Lemma 26b (convexity property): when `F` is proper with convex effective
domain, `{u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}` is convex. -/
theorem convex_scalarize_gamma0OnSet {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {F : E₁ → WithTop E₂} (hprop : IsProperMap F)
    (hdom : Convex ℝ (domMap F)) :
    Convex ℝ {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)} := by
  have hcone := isCone_scalarize_gamma0OnSet hprop hdom
  intro u hu v hv a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hv
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hu
    · have hu' := hcone.smul_mem hu ha_pos.le
      have hv' := hcone.smul_mem hv hb_pos.le
      rw [Set.mem_ofPred_eq, mem_gamma0OnSet_iff, mem_gammaSet_iff] at hu' hv' ⊢
      refine ⟨⟨isProperFun_scalarize_iff.mpr hprop,
        isConvexFun_scalarize_add hdom hu'.1.2 hv'.1.2⟩, ?_⟩
      rw [isRelClosedFun_iff_seq_liminf]
      intro xseq x hxseq hxD hlim
      have hu_lim := (isRelClosedFun_iff_seq_liminf.mp hu'.2) xseq x hxseq hxD hlim
      have hv_lim := (isRelClosedFun_iff_seq_liminf.mp hv'.2) xseq x hxseq hxD hlim
      have hadd_le : scalarize (a • u) F x + scalarize (b • v) F x ≤
          liminf (fun k ↦ scalarize (a • u) F (xseq k)) atTop +
            liminf (fun k ↦ scalarize (b • v) F (xseq k)) atTop :=
        add_le_add hu_lim hv_lim
      have hlim_add := EReal.le_liminf_add (f := atTop)
        (u := fun k ↦ scalarize (a • u) F (xseq k)) (v := fun k ↦ scalarize (b • v) F (xseq k))
      have hsum_eq : (fun k ↦ scalarize (a • u) F (xseq k)) +
          (fun k ↦ scalarize (b • v) F (xseq k)) =
          fun k ↦ scalarize (a • u + b • v) F (xseq k) :=
        funext fun k ↦ (scalarize_add (a • u) (b • v) F (xseq k)).symm
      rw [scalarize_add]
      exact hadd_le.trans (by simpa only [hsum_eq] using hlim_add)

end Lemma26

/-! ### Pennanen Corollary 7.4(ii) and Proposition 27 -/

section PennanenAndProp27

private lemma mem_orthogonal_span_dualCone_iff {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] {K : Set E₂} (hK : IsCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : E₂) :
    z ∈ (Submodule.span ℝ (dualCone K))ᗮ ↔ z ∈ K ∩ -K := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hz
    have hfor : ∀ v ∈ dualCone K, inner ℝ v 0 ≤ inner ℝ v z := fun v hv ↦ by
      rw [inner_zero_right, hz v (Submodule.subset_span hv)]
    have hfor' : ∀ v ∈ dualCone K, inner ℝ v z ≤ inner ℝ v 0 := fun v hv ↦ by
      rw [inner_zero_right, hz v (Submodule.subset_span hv)]
    have h1 : coneLE K 0 z := (coneLE_iff_forall_dualCone hK hcl hconv).mpr hfor
    have h2 : coneLE K z 0 := (coneLE_iff_forall_dualCone hK hcl hconv).mpr hfor'
    rw [coneLE_iff, sub_zero] at h1
    rw [coneLE_iff, zero_sub] at h2
    exact ⟨h1, Set.mem_neg.mpr h2⟩
  · rintro ⟨hzK, hznK⟩ v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      have h0_1 : 0 ≤ inner ℝ x z := by
        rw [real_inner_comm]; exact (mem_dualCone_iff.mp hx) z hzK
      have h0_2 : 0 ≤ inner ℝ x (-z) := by
        rw [real_inner_comm]; exact (mem_dualCone_iff.mp hx) (-z) (Set.mem_neg.mp hznK)
      rw [inner_neg_right, neg_nonneg] at h0_2
      exact le_antisymm h0_2 h0_1
    | zero => exact inner_zero_left z
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]

/-- Pennanen [Pen 99, Corollary 7.4(ii)]: in finite dimension, if `F` is proper, $K$-convex,
and $K$-closed for a closed convex cone `K`, then `scalarize u F ∈ gamma0Set E₁` for every
`u ∈ intrinsicInterior ℝ (dualCone K)`. -/
theorem scalarize_mem_gamma0Set_of_mem_intrinsicInterior_dualCone {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {K : Set E₂} (hK : IsCone K) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {F : E₁ → WithTop E₂} (hprop : IsProperMap F) (hFconv : IsKConvex K F) (hFcl : IsKClosed K F)
    {u : E₂} (hu : u ∈ intrinsicInterior ℝ (dualCone K)) :
    scalarize u F ∈ gamma0Set E₁ := by
  have hu_dual : u ∈ dualCone K := intrinsicInterior_subset hu
  have hconv_scal : IsConvexFun (scalarize u F) :=
    (isKConvex_iff_forall_dualCone hK hcl hconv).mp hFconv u hu_dual
  refine mem_gamma0Set_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨isProperFun_scalarize_iff.mpr hprop,
    hconv_scal⟩, ?_⟩
  rw [isClosedFun_iff, ← isSeqClosed_iff_isClosed]
  intro seq p hp_epi hp_lim
  let V : Submodule ℝ E₂ := Submodule.span ℝ (dualCone K)
  have h0_dual : (0 : E₂) ∈ dualCone K := (isCone_dualCone K).zero_mem
  have h0_aff : (0 : E₂) ∈ affineSpan ℝ (dualCone K) := subset_affineSpan ℝ (dualCone K) h0_dual
  have haff_eq : affineSpan ℝ (dualCone K) = V.toAffineSubspace := by
    rw [AffineSubspace.eq_iff_direction_eq_of_mem h0_aff (V.zero_mem)]
    rw [Submodule.toAffineSubspace_direction, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_left ℝ h0_dual]
    have himg : ((fun x : E₂ ↦ (0 : E₂) -ᵥ x) '' dualCone K) = -dualCone K := by
      ext y; simp [Set.mem_neg]
    rw [himg, Submodule.span_neg]
  have hmem_pair : ∀ k, ∃ w : E₂, F (seq k).1 = (w : WithTop E₂) ∧ inner ℝ u w ≤ (seq k).2 :=
      fun k ↦ by
    have hk := mem_epigraph_iff.mp (hp_epi k)
    cases hFk : F (seq k).1 with
    | top =>
      rw [scalarize_of_eq_top hFk] at hk
      exact absurd (top_le_iff.mp hk) (EReal.coe_ne_top _)
    | coe w =>
      rw [scalarize_of_eq_coe hFk, EReal.coe_le_coe_iff] at hk
      exact ⟨w, rfl, hk⟩
  choose w hw_eq hw_le using hmem_pair
  let y : ℕ → E₂ := fun k ↦ V.starProjection (w k)
  have hy_memV : ∀ k, y k ∈ V := fun k ↦ V.starProjection_apply_mem (w k)
  have hy_kepi : ∀ k, ((seq k).1, y k) ∈ kEpigraph K F := fun k ↦ by
    rw [mem_kEpigraph_iff]
    refine ⟨w k, hw_eq k, coneLE_iff.mpr ?_⟩
    have hsub : w k - y k ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (w k)
    have hneg : y k - w k ∈ Vᗮ := by
      simpa only [neg_sub] using Vᗮ.neg_mem hsub
    exact ((mem_orthogonal_span_dualCone_iff hK hcl hconv (y k - w k)).mp hneg).1
  have hy_inner : ∀ v ∈ V, ∀ k, inner ℝ v (y k) = inner ℝ v (w k) := fun v hv k ↦ by
    have hsub : w k - y k ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (w k)
    have h0 : inner ℝ v (w k - y k) = 0 := (Submodule.mem_orthogonal V (w k - y k)).mp hsub v hv
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0.symm
  have huV : u ∈ V := Submodule.subset_span hu_dual
  let e := stdOrthonormalBasis ℝ V
  have hpert : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, u + t • ((e i : V) : E₂) ∈ dualCone K := fun i ↦ by
    have hdir : ((e i : V) : E₂) ∈ (affineSpan ℝ (dualCone K)).direction := by
      rw [haff_eq, Submodule.toAffineSubspace_direction]
      exact (e i).2
    exact TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hu hdir
  have hall_ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, u + t • ((e i : V) : E₂) ∈ dualCone K ∧
      u - t • ((e i : V) : E₂) ∈ dualCone K := by
    have hpos := Filter.eventually_all.mpr hpert
    have hneg := Filter.eventually_all.mpr fun i ↦
      ((continuous_neg (G := ℝ)).tendsto' 0 0 neg_zero).eventually (hpert i)
    filter_upwards [hpos, hneg] with t ht_pos ht_neg i
    refine ⟨ht_pos i, ?_⟩
    simpa only [neg_smul, sub_eq_add_neg] using ht_neg i
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_lt : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact half_lt_self hδ_pos
  have hplus_mem : ∀ i, u + ε • ((e i : V) : E₂) ∈ dualCone K := fun i ↦ (hδ_ball hε_lt i).1
  have hminus_mem : ∀ i, u - ε • ((e i : V) : E₂) ∈ dualCone K := fun i ↦ (hδ_ball hε_lt i).2
  have hminor : ∀ v ∈ dualCone K, ∃ C : ℝ, ∀ k, C ≤ inner ℝ v (w k) := fun v hv ↦ by
    have hv_conv : IsConvexFun (scalarize v F) :=
      (isKConvex_iff_forall_dualCone hK hcl hconv).mp hFconv v hv
    have hv_gamma : scalarize v F ∈ gammaSet E₁ :=
      mem_gammaSet_iff.mpr ⟨isProperFun_scalarize_iff.mpr hprop, hv_conv⟩
    obtain ⟨a, β, haβ⟩ := exists_affine_minorant_of_mem_gammaSet hv_gamma
    have hx_lim : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hp_lim
    have hax_lim : Tendsto (fun k ↦ inner ℝ a (seq k).1 + β) atTop (𝓝 (inner ℝ a p.1 + β)) :=
      ((continuous_const.inner continuous_id).add continuous_const).tendsto p.1 |>.comp hx_lim
    obtain ⟨M, hM⟩ :=
      (Metric.isBounded_range_of_tendsto _ hax_lim).subset_closedBall (0 : ℝ)
    refine ⟨-M, fun k ↦ ?_⟩
    have hbound : inner ℝ a (seq k).1 + β ∈ Metric.closedBall (0 : ℝ) M := hM ⟨k, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hbound
    have hle_k := haβ (seq k).1
    rw [scalarize_of_eq_coe (hw_eq k), EReal.coe_le_coe_iff] at hle_k
    exact hbound.1.trans hle_k
  have hr_lim : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hp_lim
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hr_lim).subset_closedBall (0 : ℝ)
  have hu_upper : ∀ k, inner ℝ u (y k) ≤ R := fun k ↦ by
    have hk_ball : (seq k).2 ∈ Metric.closedBall (0 : ℝ) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hk_ball
    rw [hy_inner u huV k]
    exact (hw_le k).trans hk_ball.2
  have he_bdd : ∀ i, ∃ B : ℝ, ∀ k, |inner ℝ ((e i : V) : E₂) (y k)| ≤ B := fun i ↦ by
    obtain ⟨Cp, hCp⟩ := hminor _ (hplus_mem i)
    obtain ⟨Cm, hCm⟩ := hminor _ (hminus_mem i)
    have hpV : u + ε • ((e i : V) : E₂) ∈ V := V.add_mem huV (V.smul_mem ε (e i).2)
    have hmV : u - ε • ((e i : V) : E₂) ∈ V := V.sub_mem huV (V.smul_mem ε (e i).2)
    refine ⟨(|2 * R - Cm - Cp| + |Cp - Cm|) / (2 * ε), fun k ↦ ?_⟩
    have hp_lo : Cp ≤ inner ℝ (u + ε • ((e i : V) : E₂)) (y k) := by
      rw [hy_inner _ hpV k]; exact hCp k
    have hm_lo : Cm ≤ inner ℝ (u - ε • ((e i : V) : E₂)) (y k) := by
      rw [hy_inner _ hmV k]; exact hCm k
    have hsplit_p : inner ℝ (u + ε • ((e i : V) : E₂)) (y k) =
        inner ℝ u (y k) + ε * inner ℝ ((e i : V) : E₂) (y k) := by
      rw [inner_add_left, real_inner_smul_left]
    have hsplit_m : inner ℝ (u - ε • ((e i : V) : E₂)) (y k) =
        inner ℝ u (y k) - ε * inner ℝ ((e i : V) : E₂) (y k) := by
      rw [inner_sub_left, real_inner_smul_left]
    rw [hsplit_p] at hp_lo
    rw [hsplit_m] at hm_lo
    have hu_k := hu_upper k
    have hlo_e : Cp - R ≤ ε * inner ℝ ((e i : V) : E₂) (y k) := by linarith
    have hhi_e : ε * inner ℝ ((e i : V) : E₂) (y k) ≤ R - Cm := by linarith
    have habs_e : |2 * ε * inner ℝ ((e i : V) : E₂) (y k)| ≤
        |2 * R - Cm - Cp| + |Cp - Cm| := by
      rw [abs_le]
      have hsum_lo : (Cp - R) + (Cp - R) ≤ 2 * ε * inner ℝ ((e i : V) : E₂) (y k) := by linarith
      have hsum_hi : 2 * ε * inner ℝ ((e i : V) : E₂) (y k) ≤ (R - Cm) + (R - Cm) := by linarith
      have h1 := neg_le_abs (Cp - Cm)
      have h2 := neg_le_abs (2 * R - Cm - Cp)
      have h3 := le_abs_self (2 * R - Cm - Cp)
      have h4 := le_abs_self (Cp - Cm)
      refine ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)] at habs_e
    exact (le_div_iff₀' (by positivity : 0 < 2 * ε)).mpr habs_e
  choose B hB using he_bdd
  let M_y : ℝ := ∑ i, |B i|
  have hy_norm : ∀ k, ‖y k‖ ≤ M_y := fun k ↦ by
    let yV : V := ⟨y k, hy_memV k⟩
    have hnorm_eq : ‖y k‖ = ‖yV‖ := rfl
    rw [hnorm_eq]
    have hrepr := e.sum_repr' yV
    have htri : ‖yV‖ ≤ ∑ i, ‖inner ℝ (e i) yV • e i‖ := by
      calc ‖yV‖ = ‖∑ i, inner ℝ (e i) yV • e i‖ := by rw [hrepr]
        _ ≤ ∑ i, ‖inner ℝ (e i) yV • e i‖ := norm_sum_le _ _
    refine htri.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one, Submodule.coe_inner]
    exact (hB i k).trans (le_abs_self (B i))
  have hy_ball : ∀ k, y k ∈ Metric.closedBall (0 : E₂) M_y := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm k
  obtain ⟨y₀, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : E₂) M_y).tendsto_subseq hy_ball
  have hx_sub : Tendsto (fun k ↦ ((seq (φ k)).1, y (φ k))) atTop (𝓝 (p.1, y₀)) :=
    ((continuous_fst.tendsto p).comp (hp_lim.comp hφ_mono.tendsto_atTop)).prodMk_nhds hφ_lim
  have hp_kepi : (p.1, y₀) ∈ kEpigraph K F :=
    (isKClosed_iff.mp hFcl).mem_of_tendsto hx_sub
      (Filter.Eventually.of_forall fun k ↦ hy_kepi (φ k))
  obtain ⟨z₀, hz₀_eq, hz₀_le⟩ := mem_kEpigraph_iff.mp hp_kepi
  have hinner_z₀_le : inner ℝ u z₀ ≤ inner ℝ u y₀ :=
    (coneLE_iff_forall_dualCone hK hcl hconv).mp hz₀_le u hu_dual
  have hinner_y_lim : Tendsto (fun k ↦ inner ℝ u (y (φ k))) atTop (𝓝 (inner ℝ u y₀)) :=
    (continuous_const.inner continuous_id).tendsto y₀ |>.comp hφ_lim
  have hr_sub_lim : Tendsto (fun k ↦ (seq (φ k)).2) atTop (𝓝 p.2) :=
    hr_lim.comp hφ_mono.tendsto_atTop
  have hinner_y_le : ∀ k, inner ℝ u (y (φ k)) ≤ (seq (φ k)).2 := fun k ↦ by
    rw [hy_inner u huV (φ k)]; exact hw_le (φ k)
  have hinner_y₀_le : inner ℝ u y₀ ≤ p.2 :=
    le_of_tendsto_of_tendsto hinner_y_lim hr_sub_lim (Filter.Eventually.of_forall hinner_y_le)
  rw [mem_epigraph_iff, scalarize_of_eq_coe hz₀_eq, EReal.coe_le_coe_iff]
  exact hinner_z₀_le.trans hinner_y₀_le

private lemma isKClosed_and_isKConvex_halfSpace {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [AddCommGroup E₁] [Module ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] {u₀ : E₂} (hu₀ : u₀ ≠ 0) {F : E₁ → WithTop E₂}
    (hu₀_mem : scalarize u₀ F ∈ gamma0Set E₁) :
    let L : Set E₂ := {y : E₂ | 0 ≤ inner ℝ u₀ y}
    IsCone L ∧ IsClosed L ∧ Convex ℝ L ∧ IsKClosed L F ∧ IsKConvex L F := by
  intro L
  have hL_cone : IsCone L := isCone_iff.mpr ⟨⟨0, by simp [L]⟩, fun y hy t ht ↦ by
    change 0 ≤ inner ℝ u₀ (t • y)
    rw [real_inner_smul_right]
    exact mul_nonneg ht hy⟩
  have hL_cl : IsClosed L := isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hL_conv : Convex ℝ L := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ inner ℝ u₀ (a • x + b • y)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hL_ne : L ≠ Set.univ := by
    intro huniv
    have hneg_mem : -u₀ ∈ L := huniv ▸ Set.mem_univ _
    have hle : 0 ≤ inner ℝ u₀ (-u₀) := hneg_mem
    rw [inner_neg_right, neg_nonneg, real_inner_self_eq_norm_sq] at hle
    have hnorm0 : ‖u₀‖ = 0 := by nlinarith [sq_nonneg ‖u₀‖]
    exact hu₀ (norm_eq_zero.mp hnorm0)
  have hdual_sub : dualCone L \ {0} ⊆ {u : E₂ | ∃ t : ℝ, 0 < t ∧ u = t • u₀} := by
    intro u ⟨huL, hu0⟩
    have huL' : ∀ y : E₂, 0 ≤ inner ℝ u₀ y → 0 ≤ inner ℝ y u := fun y hy ↦
      mem_dualCone_iff.mp huL y hy
    have hker : ∀ y : E₂, inner ℝ u₀ y = 0 → inner ℝ u y = 0 := fun y hy ↦ by
      have h1 : 0 ≤ inner ℝ y u := huL' y hy.ge
      have h2 : 0 ≤ inner ℝ (-y) u := huL' (-y) (by rw [inner_neg_right, hy, neg_zero])
      rw [inner_neg_left, neg_nonneg] at h2
      rw [real_inner_comm]
      exact le_antisymm h2 h1
    let c : ℝ := inner ℝ u u₀ / inner ℝ u₀ u₀
    have hu0_pos : 0 < inner ℝ u₀ u₀ := real_inner_self_pos.mpr hu₀
    have hu_eq : u = c • u₀ := by
      let y : E₂ := u - c • u₀
      have hy0 : inner ℝ u₀ y = 0 := by
        dsimp only [y, c]
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm u₀ u,
          div_mul_cancel₀ _ hu0_pos.ne', sub_self]
      have hy_perp := hker y hy0
      have hy_self : inner ℝ y y = 0 := by
        dsimp only [y]
        rw [inner_sub_left, hy_perp, real_inner_smul_left, hy0, mul_zero, sub_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hy_self)
    have hc_pos : 0 < c := by
      have hu0_memL : u₀ ∈ L := real_inner_self_nonneg
      have hnonneg : 0 ≤ inner ℝ u₀ u := (mem_dualCone_iff.mp huL) u₀ hu0_memL
      rw [hu_eq, real_inner_smul_right] at hnonneg
      have hc_nn : 0 ≤ c := nonneg_of_mul_nonneg_left hnonneg hu0_pos
      rcases hc_nn.eq_or_lt with hc_zero | hc_gt
      · exfalso; apply hu0; rw [hu_eq, ← hc_zero, zero_smul]; rfl
      · exact hc_gt
    exact ⟨c, hc_pos, hu_eq⟩
  have hγ : ∀ u ∈ dualCone L \ {0}, scalarize u F ∈ gamma0Set E₁ := fun u hu ↦ by
    obtain ⟨t, ht, rfl⟩ := hdual_sub hu
    rw [mem_gamma0Set_iff, mem_gammaSet_iff] at hu₀_mem ⊢
    exact ⟨⟨isProperFun_scalarize_iff.mpr (isProperFun_scalarize_iff.mp hu₀_mem.1.1),
      isConvexFun_scalarize_smul_pos ht hu₀_mem.1.2⟩,
      isClosedFun_scalarize_smul_pos ht hu₀_mem.2⟩
  have hF := isKClosed_and_isKConvex_of_mem_gamma0Set hL_cone hL_cl hL_conv hL_ne hγ
  exact ⟨hL_cone, hL_cl, hL_conv, hF.1, hF.2⟩

/-- Proposition 27, first equality: when `hatKFCone F` exists,
`dualCone (hatKFCone F) = closure {u : E₂ | scalarize u F ∈ gamma0Set E₁}`. -/
theorem dualCone_hatKFCone_eq_closure_gamma0Set {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] {F : E₁ → WithTop E₂} (hprop : IsProperMap F)
    (hhat : HasHatKF F) :
    dualCone (hatKFCone F) = closure {u : E₂ | scalarize u F ∈ gamma0Set E₁} := by
  set S : Set E₂ := {u : E₂ | scalarize u F ∈ gamma0Set E₁}
  have hsub1 : dualCone (hatKFCone F) ⊆ closure S := by
    have hri_sub : intrinsicInterior ℝ (dualCone (hatKFCone F)) ⊆ S := fun u hu ↦
      scalarize_mem_gamma0Set_of_mem_intrinsicInterior_dualCone (isCone_hatKFCone F)
        (isClosed_hatKFCone F) (convex_hatKFCone F) hprop (isKConvex_hatKFCone hhat)
        (isKClosed_hatKFCone hhat) hu
    have hcl_eq : closure (intrinsicInterior ℝ (dualCone (hatKFCone F))) =
        dualCone (hatKFCone F) := by
      rw [closure_intrinsicInterior_eq_closure (convex_dualCone _),
        (isClosed_dualCone _).closure_eq]
    rw [← hcl_eq]
    exact closure_mono hri_sub
  refine hsub1.antisymm (closure_minimal (fun u₀ hu₀_mem ↦ ?_) (isClosed_dualCone _))
  by_contra hu₀_notMem
  have hu₀_ne : u₀ ≠ 0 := by
    rintro rfl
    exact hu₀_notMem (isCone_dualCone (hatKFCone F)).zero_mem
  obtain ⟨hL_cone, hL_cl, hL_conv, hL_Fcl, hL_Fconv⟩ :=
    isKClosed_and_isKConvex_halfSpace hu₀_ne hu₀_mem
  have hhat_sub : hatKFCone F ⊆ {y : E₂ | 0 ≤ inner ℝ u₀ y} :=
    hatKFCone_subset hL_cone hL_cl hL_conv hL_Fconv hL_Fcl
  have hu₀_dual : u₀ ∈ dualCone (hatKFCone F) :=
    mem_dualCone_iff.mpr fun y hy ↦ by rw [real_inner_comm]; exact hhat_sub hy
  exact hu₀_notMem hu₀_dual

/-- Proposition 27, second equality: when `F` is proper with
convex effective domain and `hatKFCone F` exists,
`dualCone (hatKFCone F) = closure {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}`. -/
theorem dualCone_hatKFCone_eq_closure_gamma0OnSet {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] {F : E₁ → WithTop E₂} (hprop : IsProperMap F)
    (hdom : Convex ℝ (domMap F)) (hhat : HasHatKF F) :
    dualCone (hatKFCone F) = closure {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)} := by
  set S_D : Set E₂ := {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}
  have hsub1 : dualCone (hatKFCone F) ⊆ closure S_D := by
    rw [dualCone_hatKFCone_eq_closure_gamma0Set hprop hhat]
    exact closure_mono fun u hu ↦ mem_gamma0OnSet_of_mem_gamma0Set (domMap F) hu
  let K : Set E₂ := dualCone S_D
  have hK_cone : IsCone K := isCone_dualCone S_D
  have hK_cl : IsClosed K := isClosed_dualCone S_D
  have hK_conv : Convex ℝ K := convex_dualCone S_D
  have hSD_cone : IsCone S_D := isCone_scalarize_gamma0OnSet hprop hdom
  have hSD_conv : Convex ℝ S_D := convex_scalarize_gamma0OnSet hprop hdom
  have hdualK : dualCone K = closure S_D := by
    dsimp only [K]
    rw [dualCone_dualCone_eq_polarCone_polarCone,
      bipolarCone_eq_closure_convexHull hSD_cone.isPreCone, hSD_conv.convexHull_eq]
  have hri_sub : intrinsicInterior ℝ (dualCone K) ⊆ S_D := by
    rw [hdualK, intrinsicInterior_closure_eq_intrinsicInterior hSD_conv]
    exact intrinsicInterior_subset
  have hK_sub_hat : K ⊆ hatKFCone F := by
    have hK_eq : K = dualCone (dualCone K) := (dualCone_dualCone_eq_self hK_cone hK_cl hK_conv).symm
    have hdual_sub : dualCone (hatKFCone F) ⊆ dualCone K := by
      rw [hdualK]; exact hsub1
    have := dualCone_anti hdual_sub
    rwa [dualCone_dualCone_eq_self (isCone_hatKFCone F) (isClosed_hatKFCone F)
      (convex_hatKFCone F), ← hK_eq] at this
  have hFK_conv : IsKConvex K F := by
    rw [isKConvex_iff_forall_intrinsicInterior_dualCone hK_cone hK_cl hK_conv]
    intro u hu
    exact (mem_gammaSet_iff.mp (mem_gamma0OnSet_iff.mp (hri_sub hu)).1).2
  have hFK_cl : IsKClosed K F := by
    rw [isKClosed_iff, ← isSeqClosed_iff_isClosed]
    intro seq p hp_kepi hp_lim
    have hp_hat : p ∈ kEpigraph (hatKFCone F) F :=
      (isKClosed_iff.mp (isKClosed_hatKFCone hhat)).mem_of_tendsto hp_lim
        (Filter.Eventually.of_forall fun k ↦ kEpigraph_mono hK_sub_hat F (hp_kepi k))
    obtain ⟨y₀, hy₀_eq, -⟩ := mem_kEpigraph_iff.mp hp_hat
    have hxD : p.1 ∈ domMap F := mem_domMap_iff.mpr (by rw [hy₀_eq]; exact WithTop.coe_ne_top)
    have hmem_seq : ∀ k, ∃ yk : E₂, F (seq k).1 = (yk : WithTop E₂) ∧ (seq k).2 - yk ∈ K :=
        fun k ↦ by
      obtain ⟨yk, hyk_eq, hyk_le⟩ := mem_kEpigraph_iff.mp (hp_kepi k)
      exact ⟨yk, hyk_eq, coneLE_iff.mp hyk_le⟩
    choose yk hyk_eq hyk_mem using hmem_seq
    have hxseqD : ∀ k, (seq k).1 ∈ domMap F := fun k ↦
      mem_domMap_iff.mpr (by rw [hyk_eq k]; exact WithTop.coe_ne_top)
    have hx_lim : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hp_lim
    have hy_lim : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hp_lim
    have hri_le : ∀ u ∈ intrinsicInterior ℝ (dualCone K), inner ℝ u y₀ ≤ inner ℝ u p.2 := by
      intro u hu
      have hu_rel : IsRelClosedFun (domMap F) (scalarize u F) :=
        (mem_gamma0OnSet_iff.mp (hri_sub hu)).2
      have hliminf_le := (isRelClosedFun_iff_seq_liminf.mp hu_rel) (fun k ↦ (seq k).1) p.1
        hxseqD hxD hx_lim
      have hu_y_lim : Tendsto (fun k ↦ ((inner ℝ u (seq k).2 : ℝ) : EReal)) atTop
          (𝓝 ((inner ℝ u p.2 : ℝ) : EReal)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp
          ((continuous_const.inner continuous_id).tendsto p.2 |>.comp hy_lim)
      have hpt_le : ∀ k, scalarize u F (seq k).1 ≤ ((inner ℝ u (seq k).2 : ℝ) : EReal) := fun k ↦ by
        rw [scalarize_of_eq_coe (hyk_eq k), EReal.coe_le_coe_iff]
        have hk_nn : 0 ≤ inner ℝ u ((seq k).2 - yk k) := by
          have := (mem_dualCone_iff.mp (intrinsicInterior_subset hu)) ((seq k).2 - yk k) (hyk_mem k)
          rwa [real_inner_comm] at this
        linarith [inner_sub_right (𝕜 := ℝ) u (seq k).2 (yk k)]
      have hlim_le : liminf (fun k ↦ scalarize u F (seq k).1) atTop ≤
          ((inner ℝ u p.2 : ℝ) : EReal) :=
        (Filter.liminf_le_liminf (Filter.Eventually.of_forall hpt_le)).trans_eq hu_y_lim.liminf_eq
      have htot := hliminf_le.trans hlim_le
      rwa [scalarize_of_eq_coe hy₀_eq, EReal.coe_le_coe_iff] at htot
    have hdual_le : ∀ u ∈ dualCone K, inner ℝ u y₀ ≤ inner ℝ u p.2 := by
      intro u hu
      have hu_cl : u ∈ closure (intrinsicInterior ℝ (dualCone K)) := by
        rw [closure_intrinsicInterior_eq_closure (convex_dualCone K),
          (isClosed_dualCone K).closure_eq]
        exact hu
      obtain ⟨useq, huseq_mem, huseq_lim⟩ := mem_closure_iff_seq_limit.mp hu_cl
      have hlim_l : Tendsto (fun k ↦ inner ℝ (useq k) y₀) atTop (𝓝 (inner ℝ u y₀)) :=
        (continuous_id.inner continuous_const).tendsto u |>.comp huseq_lim
      have hlim_r : Tendsto (fun k ↦ inner ℝ (useq k) p.2) atTop (𝓝 (inner ℝ u p.2)) :=
        (continuous_id.inner continuous_const).tendsto u |>.comp huseq_lim
      exact le_of_tendsto_of_tendsto hlim_l hlim_r
        (Filter.Eventually.of_forall fun k ↦ hri_le (useq k) (huseq_mem k))
    exact mem_kEpigraph_iff.mpr
      ⟨y₀, hy₀_eq, (coneLE_iff_forall_dualCone hK_cone hK_cl hK_conv).mpr hdual_le⟩
  have hhat_sub_K : hatKFCone F ⊆ K := hatKFCone_subset hK_cone hK_cl hK_conv hFK_conv hFK_cl
  have hhat_eq_K : hatKFCone F = K := hhat_sub_K.antisymm hK_sub_hat
  rw [hhat_eq_K, hdualK]

end PennanenAndProp27

/-! ### Corollary 29 and Proposition 30 -/

section Corollary29AndProp30

private lemma extraction_subseq_tendsto_liminf {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [FirstCountableTopology α] (u : ℕ → α)
    (hc : Filter.IsCoboundedUnder (fun x1 x2 ↦ x1 ≥ x2) atTop u := by isBoundedDefault)
    (hb : Filter.IsBoundedUnder (fun x1 x2 ↦ x1 ≥ x2) atTop u := by isBoundedDefault) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 (liminf u atTop)) := by
  obtain ⟨ξ, hξ_lim, hξ_atTop⟩ := exists_seq_tendsto_liminf (u := u) (f := atTop) hc hb
  have hstep : ∀ p : ℕ × ℕ, ∃ m' : ℕ, p.1 < m' ∧ p.2 < ξ m' := fun p ↦ by
    obtain ⟨M, hM⟩ := Filter.Eventually.exists_forall_of_atTop (hξ_atTop.eventually_gt_atTop p.2)
    refine ⟨max M (p.1 + 1), ?_, hM _ (le_max_left _ _)⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self p.1) (le_max_right M (p.1 + 1))
  let next : ℕ → ℕ × ℕ :=
    Nat.rec (0, ξ 0) (fun _ prev ↦ let m' := Classical.choose (hstep prev); (m', ξ m'))
  have hnext_succ : ∀ n, (next n).1 < (next (n + 1)).1 ∧ (next n).2 < (next (n + 1)).2 :=
      fun n ↦ by
    change (next n).1 < Classical.choose (hstep (next n)) ∧
      (next n).2 < ξ (Classical.choose (hstep (next n)))
    exact Classical.choose_spec (hstep (next n))
  have h_eq : ∀ n, (next n).2 = ξ (next n).1 := by
    intro n; cases n <;> rfl
  have h1_mono : StrictMono (fun n ↦ (next n).1) :=
    strictMono_nat_of_lt_succ fun n ↦ (hnext_succ n).1
  have h2_mono : StrictMono (fun n ↦ (next n).2) :=
    strictMono_nat_of_lt_succ fun n ↦ (hnext_succ n).2
  have hφ_mono : StrictMono (fun n ↦ ξ (next n).1) := by
    simpa only [← h_eq] using h2_mono
  exact ⟨fun n ↦ ξ (next n).1, hφ_mono, hξ_lim.comp h1_mono.tendsto_atTop⟩

/-- Corollary 29a: equality holds without closures iff
`{u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}` is closed. -/
theorem dualCone_hatKFCone_eq_gamma0OnSet_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] {F : E₁ → WithTop E₂} (hprop : IsProperMap F)
    (hdom : Convex ℝ (domMap F)) (hhat : HasHatKF F) :
    dualCone (hatKFCone F) = {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)} ↔
      IsClosed {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)} := by
  rw [dualCone_hatKFCone_eq_closure_gamma0OnSet hprop hdom hhat]
  exact ⟨fun h ↦ h ▸ isClosed_closure, fun h ↦ h.closure_eq⟩

/-- Corollary 29b: if for every `x ∈ domMap F` and every
sequence `xseq k ∈ domMap F` converging to `x`, there exists
`v ∈ intrinsicInterior ℝ (dualCone (hatKFCone F))` such that `scalarize v F (xseq k)` does not
tend to `⊤`, then `{u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}` is closed. -/
theorem isClosed_gamma0OnSet_of_seq_not_tendsto_top {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] {F : E₁ → WithTop E₂} (hprop : IsProperMap F)
    (hdom : Convex ℝ (domMap F)) (hhat : HasHatKF F)
    (hseq : ∀ x ∈ domMap F, ∀ xseq : ℕ → E₁, (∀ k, xseq k ∈ domMap F) →
      Tendsto xseq atTop (𝓝 x) →
      ∃ v ∈ intrinsicInterior ℝ (dualCone (hatKFCone F)),
        ¬ Tendsto (fun k ↦ scalarize v F (xseq k)) atTop (𝓝 (⊤ : EReal))) :
    IsClosed {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)} := by
  set S_D : Set E₂ := {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}
  have hSD_cone : IsCone S_D := isCone_scalarize_gamma0OnSet hprop hdom
  have hSD_conv : Convex ℝ S_D := convex_scalarize_gamma0OnSet hprop hdom
  have hdual_eq : dualCone (hatKFCone F) = closure S_D :=
    dualCone_hatKFCone_eq_closure_gamma0OnSet hprop hdom hhat
  have hri_eq : intrinsicInterior ℝ (dualCone (hatKFCone F)) = intrinsicInterior ℝ S_D := by
    rw [hdual_eq, intrinsicInterior_closure_eq_intrinsicInterior hSD_conv]
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm ?_ subset_closure
  intro u hu_cl
  have hu_dual : u ∈ dualCone (hatKFCone F) := hdual_eq ▸ hu_cl
  have hu_conv : IsConvexFun (scalarize u F) :=
    (isKConvex_iff_forall_dualCone (isCone_hatKFCone F) (isClosed_hatKFCone F)
      (convex_hatKFCone F)).mp (isKConvex_hatKFCone hhat) u hu_dual
  have hu_gamma : scalarize u F ∈ gammaSet E₁ :=
    mem_gammaSet_iff.mpr ⟨isProperFun_scalarize_iff.mpr hprop, hu_conv⟩
  refine mem_gamma0OnSet_iff.mpr ⟨hu_gamma, ?_⟩
  rw [isRelClosedFun_iff_seq_liminf]
  intro xseq x hxseq hxD hx_lim
  obtain ⟨ξ, hξ_mono, hξ_lim⟩ :=
    extraction_subseq_tendsto_liminf (fun k ↦ scalarize u F (xseq k))
  let xseq' : ℕ → E₁ := xseq ∘ ξ
  have hxseq' : ∀ k, xseq' k ∈ domMap F := fun k ↦ hxseq (ξ k)
  have hx'_lim : Tendsto xseq' atTop (𝓝 x) := hx_lim.comp hξ_mono.tendsto_atTop
  obtain ⟨v, hv_ri, hv_ntop⟩ := hseq x hxD xseq' hxseq' hx'_lim
  have hv_SD : v ∈ S_D := intrinsicInterior_subset (hri_eq ▸ hv_ri)
  have hnot_top : ∃ (M : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ k, scalarize v F (xseq' (φ k)) ≤ (M : EReal) := by
    have hfreq_bdd : ∃ M : ℝ, ∃ᶠ k in atTop, scalarize v F (xseq' k) ≤ (M : EReal) := by
      by_contra hnot
      push Not at hnot
      refine hv_ntop (EReal.tendsto_nhds_top_iff_real.mpr fun M ↦ ?_)
      have hm := hnot M
      simpa only [Filter.not_frequently, not_le] using hm
    obtain ⟨M, hM_freq⟩ := hfreq_bdd
    obtain ⟨φ, hφ_mono, hφ_le⟩ := Filter.extraction_of_frequently_atTop hM_freq
    exact ⟨M, φ, hφ_mono, hφ_le⟩
  obtain ⟨M, φ, hφ_mono, hφ_le⟩ := hnot_top
  have hv_gamma : scalarize v F ∈ gammaSet E₁ := (mem_gamma0OnSet_iff.mp hv_SD).1
  obtain ⟨a, β, haβ⟩ := exists_affine_minorant_of_mem_gammaSet hv_gamma
  have hax_lim : Tendsto (fun k ↦ inner ℝ a (xseq' (φ k)) + β) atTop (𝓝 (inner ℝ a x + β)) :=
    ((continuous_const.inner continuous_id).add continuous_const).tendsto x |>.comp
      (hx'_lim.comp hφ_mono.tendsto_atTop)
  obtain ⟨C_lo, hC_lo⟩ :=
    (Metric.isBounded_range_of_tendsto _ hax_lim).subset_closedBall (0 : ℝ)
  set R_v : ℝ := max |C_lo| |M|
  have hv_ball : ∀ k, (scalarize v F (xseq' (φ k))).toReal ∈ Metric.closedBall (0 : ℝ) R_v := by
    intro k
    have hxk_ball : inner ℝ a (xseq' (φ k)) + β ∈ Metric.closedBall (0 : ℝ) C_lo :=
      hC_lo ⟨k, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hxk_ball
    have hfv_lt_top : scalarize v F (xseq' (φ k)) < ⊤ := (hφ_le k).trans_lt (EReal.coe_lt_top M)
    have hfv_eq : scalarize v F (xseq' (φ k)) = ((scalarize v F (xseq' (φ k))).toReal : EReal) :=
      (EReal.coe_toReal hfv_lt_top.ne (scalarize_ne_bot v F _)).symm
    have hlo : -C_lo ≤ (scalarize v F (xseq' (φ k))).toReal := by
      have h1 := haβ (xseq' (φ k))
      rw [hfv_eq, EReal.coe_le_coe_iff] at h1
      exact hxk_ball.1.trans h1
    have hhi : (scalarize v F (xseq' (φ k))).toReal ≤ M := by
      have h1 := hφ_le k; rwa [hfv_eq, EReal.coe_le_coe_iff] at h1
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    have h_l : -R_v ≤ -C_lo := by
      have h1 : C_lo ≤ |C_lo| := le_abs_self C_lo
      have h2 : |C_lo| ≤ R_v := le_max_left |C_lo| |M|
      linarith
    have h_u : M ≤ R_v := (le_abs_self M).trans (le_max_right |C_lo| |M|)
    exact ⟨h_l.trans hlo, hhi.trans h_u⟩
  obtain ⟨r, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : ℝ) R_v).tendsto_subseq hv_ball
  let χ : ℕ → ℕ := φ ∘ ψ
  have hχ_mono : StrictMono χ := hφ_mono.comp hψ_mono
  have hxχ_lim : Tendsto (fun k ↦ xseq' (χ k)) atTop (𝓝 x) := hx'_lim.comp hχ_mono.tendsto_atTop
  have hvχ_eq : ∀ k, scalarize v F (xseq' (χ k)) =
      ((scalarize v F (xseq' (χ k))).toReal : EReal) := fun k ↦ by
    have hlt : scalarize v F (xseq' (χ k)) < ⊤ := (hφ_le (ψ k)).trans_lt (EReal.coe_lt_top M)
    exact (EReal.coe_toReal hlt.ne (scalarize_ne_bot v F _)).symm
  have huχ_lim : Tendsto (fun k ↦ scalarize u F (xseq' (χ k))) atTop
      (𝓝 (liminf (fun k ↦ scalarize u F (xseq k)) atTop)) :=
    hξ_lim.comp hχ_mono.tendsto_atTop
  obtain ⟨y₀, hy₀⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hxD)
  have hstep : ∀ t : ℝ, 0 < t →
      ((inner ℝ u y₀ + t * inner ℝ v y₀ - t * r : ℝ) : EReal) ≤
        liminf (fun k ↦ scalarize u F (xseq k)) atTop := by
    intro t ht
    have hutv_mem : u + t • v ∈ intrinsicInterior ℝ S_D := by
      have hadd := closure_add_intrinsicInterior_subset hSD_cone hSD_conv
      have ht_v : t • v ∈ intrinsicInterior ℝ S_D :=
        (isPreCone_intrinsicInterior_of_isCone hSD_cone hSD_conv).smul_mem (hri_eq ▸ hv_ri) ht
      exact hadd ⟨u, hu_cl, t • v, ht_v, rfl⟩
    have hutv_SD : u + t • v ∈ S_D := intrinsicInterior_subset hutv_mem
    have hutv_lim := (isRelClosedFun_iff_seq_liminf.mp (mem_gamma0OnSet_iff.mp hutv_SD).2)
      (fun k ↦ xseq' (χ k)) x (fun k ↦ hxseq' (χ k)) hxD hxχ_lim
    have htv_lim : Tendsto (fun k ↦ ((t : EReal) * scalarize v F (xseq' (χ k)))) atTop
        (𝓝 ((t * r : ℝ) : EReal)) := by
      refine (EReal.tendsto_coe.mpr (tendsto_const_nhds.mul hψ_lim)).congr fun k ↦ ?_
      change ((t * (scalarize v F (xseq' (χ k))).toReal : ℝ) : EReal) =
        (t : EReal) * scalarize v F (xseq' (χ k))
      rw [EReal.coe_mul, ← hvχ_eq k]
    have hsplit : (fun k ↦ scalarize (u + t • v) F (xseq' (χ k))) =
        (fun k ↦ scalarize u F (xseq' (χ k))) +
          (fun k ↦ (t : EReal) * scalarize v F (xseq' (χ k))) := funext fun k ↦ by
      rw [Pi.add_apply, scalarize_add, scalarize_smul_pos ht]
    have hlim_eq : liminf (fun k ↦ scalarize (u + t • v) F (xseq' (χ k))) atTop =
        liminf (fun k ↦ scalarize u F (xseq k)) atTop + ((t * r : ℝ) : EReal) := by
      rw [hsplit]
      have h_le1 : liminf (fun k ↦ scalarize u F (xseq k)) atTop + ((t * r : ℝ) : EReal) ≤
          liminf ((fun k ↦ scalarize u F (xseq' (χ k))) +
            (fun k ↦ (t : EReal) * scalarize v F (xseq' (χ k)))) atTop := by
        simpa only [huχ_lim.liminf_eq, htv_lim.liminf_eq] using EReal.le_liminf_add (f := atTop)
          (u := fun k ↦ scalarize u F (xseq' (χ k)))
          (v := fun k ↦ (t : EReal) * scalarize v F (xseq' (χ k)))
      have h_le2 : liminf ((fun k ↦ scalarize u F (xseq' (χ k))) +
            (fun k ↦ (t : EReal) * scalarize v F (xseq' (χ k)))) atTop ≤
          liminf (fun k ↦ scalarize u F (xseq k)) atTop + ((t * r : ℝ) : EReal) := by
        rw [add_comm ((fun k ↦ scalarize u F (xseq' (χ k)))) _]
        simpa only [htv_lim.limsup_eq, huχ_lim.liminf_eq, add_comm ((t * r : ℝ) : EReal)] using
          EReal.liminf_add_le (f := atTop)
            (u := fun k ↦ (t : EReal) * scalarize v F (xseq' (χ k)))
            (v := fun k ↦ scalarize u F (xseq' (χ k)))
            (by left; rw [htv_lim.limsup_eq]; exact EReal.coe_ne_bot _)
            (by left; rw [htv_lim.limsup_eq]; exact EReal.coe_ne_top _)
      exact le_antisymm h_le2 h_le1
    have hutv_le : scalarize (u + t • v) F x ≤
        liminf (fun k ↦ scalarize u F (xseq k)) atTop + ((t * r : ℝ) : EReal) :=
      hutv_lim.trans_eq hlim_eq
    rw [scalarize_add, scalarize_smul_pos ht, scalarize_of_eq_coe hy₀.symm,
      scalarize_of_eq_coe hy₀.symm] at hutv_le
    have htv_eq : (t : EReal) * ((inner ℝ v y₀ : ℝ) : EReal) = ((t * inner ℝ v y₀ : ℝ) : EReal) :=
      (EReal.coe_mul t (inner ℝ v y₀)).symm
    rw [htv_eq, ← EReal.coe_add] at hutv_le
    cases hlim_u : liminf (fun k ↦ scalarize u F (xseq k)) atTop with
    | top => exact le_top
    | bot =>
      rw [hlim_u] at hutv_le
      have hle_bot : ((inner ℝ u y₀ + t * inner ℝ v y₀ : ℝ) : EReal) ≤ ⊥ := by
        simpa using hutv_le
      exact absurd (le_bot_iff.mp hle_bot) (EReal.coe_ne_bot _)
    | coe L =>
      rw [hlim_u, ← EReal.coe_add, EReal.coe_le_coe_iff] at hutv_le
      rw [EReal.coe_le_coe_iff]
      linarith
  have hlim_tend : Tendsto
      (fun k : ℕ ↦ ((inner ℝ u y₀ + (1 / ((k : ℝ) + 1)) * inner ℝ v y₀ -
        (1 / ((k : ℝ) + 1)) * r : ℝ) : EReal)) atTop (𝓝 ((inner ℝ u y₀ : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((tendsto_const_nhds (x := inner ℝ u y₀)).add (ht0.mul_const _)).sub
      (ht0.mul_const r)
  have hle_res : ((inner ℝ u y₀ : ℝ) : EReal) ≤ liminf (fun k ↦ scalarize u F (xseq k)) atTop :=
    le_of_tendsto hlim_tend (Filter.Eventually.of_forall fun k ↦ hstep _ (by positivity))
  rwa [scalarize_of_eq_coe hy₀.symm]

/-- Corollary 29c: if around every boundary point
`x ∈ domMap F \ intrinsicInterior ℝ (domMap F)` there is a neighborhood `N` of `x` and a
continuous `(hatKFCone F)`-majorant `G` of `F` on `N ∩ domMap F`, then
`{u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}` is closed. -/
theorem isClosed_gamma0OnSet_of_local_continuous_kMajorant {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {F : E₁ → WithTop E₂} (hprop : IsProperMap F) (hdom : Convex ℝ (domMap F)) (hhat : HasHatKF F)
    (hmaj : ∀ x ∈ domMap F \ intrinsicInterior ℝ (domMap F),
      ∃ N ∈ 𝓝 x, ∃ G : E₁ → E₂, Continuous G ∧ IsKMajorantOn (hatKFCone F) F (N ∩ domMap F) G) :
    IsClosed {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)} := by
  refine isClosed_gamma0OnSet_of_seq_not_tendsto_top hprop hdom hhat fun x hxD xseq hxseq hx_lim ↦
    ?_
  have hdual_ne : (dualCone (hatKFCone F)).Nonempty := (isCone_dualCone (hatKFCone F)).nonempty
  obtain ⟨v, hv_ri⟩ := hdual_ne.intrinsicInterior (convex_dualCone (hatKFCone F))
  have hv_dual : v ∈ dualCone (hatKFCone F) := intrinsicInterior_subset hv_ri
  refine ⟨v, hv_ri, ?_⟩
  by_cases hx_ri : x ∈ intrinsicInterior ℝ (domMap F)
  · have hv_conv : IsConvexFun (scalarize v F) :=
      (isKConvex_iff_forall_dualCone (isCone_hatKFCone F) (isClosed_hatKFCone F)
        (convex_hatKFCone F)).mp (isKConvex_hatKFCone hhat) v hv_dual
    set A : AffineSubspace ℝ E₁ := affineSpan ℝ (domMap F)
    by_cases hrank : Module.finrank ℝ A.direction = 0
    · have hsub : A.direction = ⊥ := Submodule.finrank_eq_zero.mp hrank
      have hconst : ∀ k, xseq k = x := fun k ↦ by
        have hmem : xseq k - x ∈ A.direction := by
          simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ (domMap F) (hxseq k)) (subset_affineSpan ℝ (domMap F) hxD)
        rw [hsub, Submodule.mem_bot, sub_eq_zero] at hmem
        exact hmem
      obtain ⟨y₀, hy₀⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hxD)
      intro ht
      have hlim_c : Tendsto (fun k ↦ scalarize v F (xseq k)) atTop
          (𝓝 ((inner ℝ v y₀ : ℝ) : EReal)) := by
        simp_rw [hconst, scalarize_of_eq_coe hy₀.symm]
        exact tendsto_const_nhds
      exact EReal.coe_ne_top _ (tendsto_nhds_unique hlim_c ht)
    · have hn_pos : 0 < Module.finrank ℝ A.direction := Nat.pos_of_ne_zero hrank
      let e0 := stdOrthonormalBasis ℝ A.direction
      let e : Fin (Module.finrank ℝ A.direction) → E₁ := fun i ↦ (e0 i : E₁)
      have he_orth : Orthonormal ℝ e :=
        e0.orthonormal.comp_linearIsometry A.direction.subtypeₗᵢ
      have hA_span : A.direction = Submodule.span ℝ (Set.range e) := by
        have hrange : Set.range e = ((A.direction.subtype) '' Set.range e0) := by
          ext z; simp [e]
        rw [hrange, ← LinearMap.map_span, ← e0.coe_toBasis, e0.toBasis.span_eq, Submodule.map_top,
          Submodule.range_subtype]
      have hall_ev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i,
          x + ε • e i ∈ domMap F ∧ x - ε • e i ∈ domMap F := by
        have hpert : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, x + t • e i ∈ domMap F := fun i ↦
          TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_ri (e0 i).2
        have hpos := Filter.eventually_all.mpr hpert
        have hneg := Filter.eventually_all.mpr fun i ↦
          ((continuous_neg (G := ℝ)).tendsto' 0 0 neg_zero).eventually (hpert i)
        filter_upwards [hpos, hneg] with ε hε_pos hε_neg i
        refine ⟨hε_pos i, ?_⟩
        simpa only [neg_smul, sub_eq_add_neg] using hε_neg i
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hall_ev
      set ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hε_lt : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos
      have hx_pm : ∀ i, x + ε • e i ∈ domMap F ∧ x - ε • e i ∈ domMap F := hδ_ball hε_lt
      let S_pts : Set E₁ := {y | ∃ i, y = x + ε • e i ∨ y = x - ε • e i}
      have hS_sub : S_pts ⊆ domMap F := by
        rintro y ⟨i, rfl | rfl⟩
        · exact (hx_pm i).1
        · exact (hx_pm i).2
      have hball_sub := ball_inter_affine_subset_convexHull hn_pos he_orth hA_span hε_pos
        (subset_affineSpan ℝ (domMap F) hxD)
      have hev_ball : ∀ᶠ k in atTop,
          xseq k ∈ Metric.ball x (ε / Module.finrank ℝ A.direction) :=
        hx_lim.eventually (Metric.ball_mem_nhds x (div_pos hε_pos (Nat.cast_pos.mpr hn_pos)))
      have hconvOn := (isConvexFun_iff_convexOn_toReal (scalarize_ne_bot v F)).mp hv_conv
      rw [effDom_scalarize] at hconvOn
      let f_val : Fin (Module.finrank ℝ A.direction) → ℝ := fun i ↦
        max (scalarize v F (x + ε • e i)).toReal (scalarize v F (x - ε • e i)).toReal
      let M_hi : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩) f_val
      have hS_le : ∀ y ∈ S_pts, (scalarize v F y).toReal ≤ M_hi := by
        rintro y ⟨i, rfl | rfl⟩
        · exact (le_max_left _ _).trans (Finset.le_sup' f_val (Finset.mem_univ i))
        · exact (le_max_right _ _).trans (Finset.le_sup' f_val (Finset.mem_univ i))
      have hco_le : ∀ y ∈ convexHull ℝ S_pts, (scalarize v F y).toReal ≤ M_hi := by
        intro y hy
        rw [mem_convexHull_iff_exists_fintype] at hy
        obtain ⟨ι, _, w, z, hw0, hw1, hzS, rfl⟩ := hy
        have hzD : ∀ j, z j ∈ domMap F := fun j ↦ hS_sub (hzS j)
        have hmap := hconvOn.map_sum_le (t := Finset.univ) (fun j _ ↦ hw0 j) hw1 (fun j _ ↦ hzD j)
        calc (scalarize v F (∑ j, w j • z j)).toReal
            ≤ ∑ j, w j • (scalarize v F (z j)).toReal := hmap
          _ ≤ ∑ j, w j * M_hi := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hS_le (z j) (hzS j)) (hw0 j)
          _ = M_hi := by rw [← Finset.sum_mul, hw1, one_mul]
      have hev_le : ∀ᶠ k in atTop, scalarize v F (xseq k) ≤ (M_hi : EReal) := by
        filter_upwards [hev_ball] with k hk_ball
        have hk_co : xseq k ∈ convexHull ℝ S_pts :=
          hball_sub ⟨hk_ball, subset_affineSpan ℝ (domMap F) (hxseq k)⟩
        have hk_lt_top : scalarize v F (xseq k) < ⊤ := by
          rw [← mem_effDom_iff, effDom_scalarize]; exact hxseq k
        rw [← EReal.coe_toReal hk_lt_top.ne (scalarize_ne_bot v F _), EReal.coe_le_coe_iff]
        exact hco_le (xseq k) hk_co
      intro htop
      obtain ⟨k, hk_le, hk_gt⟩ :=
        (hev_le.and (htop.eventually (Ioi_mem_nhds (EReal.coe_lt_top M_hi)))).exists
      exact (lt_self_iff_false _).mp (hk_gt.trans_le hk_le)
  · obtain ⟨N, hN_nhds, G, hG_cont, hG_maj⟩ := hmaj x ⟨hxD, hx_ri⟩
    have hev_N : ∀ᶠ k in atTop, xseq k ∈ N := hx_lim.eventually hN_nhds
    have hGx_lim : Tendsto (fun k ↦ ((inner ℝ v (G (xseq k)) : ℝ) : EReal)) atTop
        (𝓝 ((inner ℝ v (G x) : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr (((continuous_const.inner hG_cont).tendsto x).comp hx_lim)
    have hle_G : ∀ᶠ k in atTop, scalarize v F (xseq k) ≤
        ((inner ℝ v (G (xseq k)) : ℝ) : EReal) := by
      filter_upwards [hev_N] with k hkN
      obtain ⟨yk, hyk_eq, hyk_le⟩ := (isKMajorantOn_iff.mp hG_maj).2 (xseq k) ⟨hkN, hxseq k⟩
      rw [scalarize_of_eq_coe hyk_eq, EReal.coe_le_coe_iff]
      exact (coneLE_iff_forall_dualCone (isCone_hatKFCone F) (isClosed_hatKFCone F)
        (convex_hatKFCone F)).mp hyk_le v hv_dual
    intro htop
    have hlim_gt := htop.eventually (Ioi_mem_nhds (EReal.coe_lt_top (inner ℝ v (G x) + 1)))
    have hlim_lt := hGx_lim.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_one _)))
    obtain ⟨k, hk1, hk2, hk3⟩ := (hle_G.and (hlim_gt.and hlim_lt)).exists
    exact (lt_self_iff_false _).mp ((hk1.trans_lt hk3).trans hk2)

/-- Corollary 29 addendum (line 1046): if `domMap F` is
relatively open (`intrinsicInterior ℝ (domMap F) = domMap F`), then
`dualCone (hatKFCone F) = {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)}`. -/
theorem dualCone_hatKFCone_eq_gamma0OnSet_of_intrinsicInterior_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {F : E₁ → WithTop E₂} (hprop : IsProperMap F) (hdom : Convex ℝ (domMap F)) (hhat : HasHatKF F)
    (hri : intrinsicInterior ℝ (domMap F) = domMap F) :
    dualCone (hatKFCone F) = {u : E₂ | scalarize u F ∈ gamma0OnSet (domMap F)} := by
  rw [dualCone_hatKFCone_eq_gamma0OnSet_iff hprop hdom hhat]
  refine isClosed_gamma0OnSet_of_local_continuous_kMajorant hprop hdom hhat fun x hx ↦ ?_
  exfalso
  rw [hri, Set.sdiff_self] at hx
  exact hx

/-- Proposition 30, joint characterization: when `F` has convex effective
domain, `HasHatKF F ∧ kFCone F = hatKFCone F ↔ IsKClosed (kFCone F) F`. -/
theorem hasHatKF_and_kFCone_eq_hatKFCone_iff {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [AddCommGroup E₁] [Module ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {F : E₁ → WithTop E₂} (hdom : Convex ℝ (domMap F)) :
    (HasHatKF F ∧ kFCone F = hatKFCone F) ↔ IsKClosed (kFCone F) F := by
  constructor
  · rintro ⟨hhat, hEq⟩
    rw [hEq]
    exact isKClosed_hatKFCone hhat
  · intro hcl
    have hhat : HasHatKF F := hasHatKF_iff.mpr
      ⟨kFCone F, isCone_kFCone F, isClosed_kFCone F, convex_kFCone F, isKConvex_kFCone hdom, hcl⟩
    refine ⟨hhat, (kFCone_subset_hatKFCone F).antisymm ?_⟩
    exact hatKFCone_subset (isCone_kFCone F) (isClosed_kFCone F) (convex_kFCone F)
      (isKConvex_kFCone hdom) hcl

/-- Proposition 30: assuming `HasHatKF F` and `Convex ℝ (domMap F)`,
`kFCone F = hatKFCone F ↔ IsKClosed (kFCone F) F`. -/
theorem kFCone_eq_hatKFCone_iff {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [AddCommGroup E₁] [Module ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {F : E₁ → WithTop E₂} (hdom : Convex ℝ (domMap F)) (hhat : HasHatKF F) :
    kFCone F = hatKFCone F ↔ IsKClosed (kFCone F) F :=
  ⟨fun hEq ↦ hEq ▸ isKClosed_hatKFCone hhat,
    fun hcl ↦ ((hasHatKF_and_kFCone_eq_hatKFCone_iff hdom).mpr hcl).2⟩

end Corollary29AndProp30

end Papers.arxiv_2107_00117

end
