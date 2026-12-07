module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2104_10494.Defs

import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Ordinal
import Papers.arxiv_2104_10494.GoodLpTrees
import Papers.arxiv_2104_10494.MidpointConvexity
import Papers.arxiv_2104_10494.RenormingSummary
import Papers.arxiv_2104_10494.SzlenkAsymptotic
import Papers.arxiv_2104_10494.WcgQuotient

/-!
# Sections 4.1–4.2, Section 5.1, and Introduction Theorems A & B (`arXiv:2104.10494v1`)

Formalization of the good $\ell_p$-tree corollaries (Section 4.1), bundle-graph embeddability and
metric characterization theorems (Introduction Theorems A & B and Section 4.2), and non-separable
extensions to WCG and reflexive Banach spaces (Section 5.1) from Yoël Perreau, *On the
embeddability of countably branching bundle graphs into dual spaces* (`arXiv:2104.10494v1`).

## Main declarations

- **Section 4.1 Corollaries**:
  - `hasAlmostIsometricGoodLpTrees_top_strongDual_of_omega_lt_szlenkIndex`
  - `hasAlmostIsometricGoodLpTrees_one_of_omega_lt_szlenkIndex`
- **Introduction Theorems A & B and Section 4.2**:
  - `theorem_A_embed_bundleGraph_strongDual`
  - `section42_tfae`
  - `theorem_B_iff`
  - `hasEquivAUC_strongDual_of_coarseLipschitzEmbedding`
  - `embed_bundleGraph_strongDual_of_hasPropertyStar`
- **Section 5.1**:
  - `section51_wcg_full_tfae`
  - `section51_wcg_tfae`
  - `section51_reflexive_tfae`

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Introduction Theorem A (`L38–42`) & Section 4.2 Corollary 4.7 (`L811–816`):
    `theorem_A_embed_bundleGraph_strongDual`.
  - Introduction Theorem B (`L46–58`): `theorem_B_iff`.
  - Section 4.1 Corollaries (`L759–771`):
    `hasAlmostIsometricGoodLpTrees_top_strongDual_of_omega_lt_szlenkIndex`,
    `hasAlmostIsometricGoodLpTrees_one_of_omega_lt_szlenkIndex`.
  - Section 4.2 Theorem (`L820–835`): `section42_tfae`.
  - Section 4.2 Corollary (`L839–844`): `hasEquivAUC_strongDual_of_coarseLipschitzEmbedding`.
  - Section 4.2 Corollary (`L848–853`): `embed_bundleGraph_strongDual_of_hasPropertyStar`.
  - Section 5.1 Theorems (`L929–963`): `section51_wcg_tfae`, `section51_wcg_full_tfae`,
    `section51_reflexive_tfae`.

## Formalization notes

None beyond the canonical non-triviality definition (`G.IsNonTrivial`) noted in `GoodLpTrees.lean`
and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

universe u

open AsymptoticConvexity NormedSpace

/-! ### Private Transport & Embedding Helpers -/

section PrivateHelpers

private def dualEquiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) :
    StrongDual ℝ X ≃L[ℝ] StrongDual ℝ Y :=
  let fwd : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.comp e.symm.toContinuousLinearMap
        map_add' := fun _ _ ↦ ContinuousLinearMap.add_comp _ _ _
        map_smul' := fun _ _ ↦ ContinuousLinearMap.smul_comp _ _ _ }
      ‖e.symm.toContinuousLinearMap‖
      fun f ↦ by
        change ‖f.comp e.symm.toContinuousLinearMap‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖f‖
        rw [mul_comm]
        exact ContinuousLinearMap.opNorm_comp_le f e.symm.toContinuousLinearMap
  let bwd : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g.comp e.toContinuousLinearMap
        map_add' := fun _ _ ↦ ContinuousLinearMap.add_comp _ _ _
        map_smul' := fun _ _ ↦ ContinuousLinearMap.smul_comp _ _ _ }
      ‖e.toContinuousLinearMap‖
      fun g ↦ by
        change ‖g.comp e.toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ * ‖g‖
        rw [mul_comm]
        exact ContinuousLinearMap.opNorm_comp_le g e.toContinuousLinearMap
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun f ↦ by ext x; change f (e.symm (e x)) = f x; simp)
    (fun g ↦ by ext y; change g (e (e.symm y)) = g y; simp)

private theorem isBiLipschitzDistortion_mono {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) {f : M → N}
    (hf : Metric.IsBiLipschitzDistortion D₁ f) :
    Metric.IsBiLipschitzDistortion D₂ f := by
  rw [Metric.isBiLipschitzDistortion_iff] at hf ⊢
  obtain ⟨c, hc, hbd⟩ := hf
  refine ⟨c, hc, fun x y ↦ ⟨(hbd x y).1, (hbd x y).2.trans ?_⟩⟩
  have hmul : D₁ * c ≤ D₂ * c := mul_le_mul_of_nonneg_right hD hc.le
  exact mul_le_mul_of_nonneg_right hmul dist_nonneg

private theorem exists_isBiLipschitzDistortion_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) :
    ∃ D : ℝ, Metric.IsBiLipschitzDistortion D e := by
  let A : ℝ := max 1 ‖e.toContinuousLinearMap‖
  let B : ℝ := max 1 ‖e.symm.toContinuousLinearMap‖
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨A * B, Metric.isBiLipschitzDistortion_iff.mpr ⟨B⁻¹, inv_pos.mpr hB_pos, fun x y ↦ ?_⟩⟩
  constructor
  · rw [inv_mul_le_iff₀ hB_pos, dist_eq_norm, dist_eq_norm]
    have hxy : x - y = e.symm (e x - e y) := by simp [map_sub]
    calc ‖x - y‖ = ‖e.symm.toContinuousLinearMap (e x - e y)‖ := by rw [hxy]; rfl
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x - e y‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ B * ‖e x - e y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have hAB : A * B * B⁻¹ = A := by field_simp [hB_pos.ne']
    rw [hAB, dist_eq_norm, dist_eq_norm]
    calc ‖e x - e y‖ = ‖e.toContinuousLinearMap (x - y)‖ := by rw [← map_sub]; rfl
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖x - y‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ A * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem equiBiLipschitzEmbeds_of_continuousLinearEquiv {ι : Type*} {M : ι → Type*}
    [∀ i, PseudoMetricSpace (M i)] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (hEmb : EquiBiLipschitzEmbeds M E) :
    EquiBiLipschitzEmbeds M F := by
  obtain ⟨D₁, hD₁⟩ := equiBiLipschitzEmbeds_iff.mp hEmb
  obtain ⟨D₂, hD₂⟩ := exists_isBiLipschitzDistortion_continuousLinearEquiv e
  rw [equiBiLipschitzEmbeds_iff]
  refine ⟨D₁ * D₂, fun i ↦ ?_⟩
  obtain ⟨f, hf⟩ := hD₁ i
  exact ⟨e ∘ f, hD₂.comp hf⟩

private theorem equiBiLipschitzEmbeds_of_isometry {ι : Type*} {M : ι → Type*}
    [∀ i, PseudoMetricSpace (M i)] {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {J : E → F} (hJ : Isometry J) (hEmb : EquiBiLipschitzEmbeds M E) :
    EquiBiLipschitzEmbeds M F := by
  obtain ⟨D, hD⟩ := equiBiLipschitzEmbeds_iff.mp hEmb
  rw [equiBiLipschitzEmbeds_iff]
  refine ⟨D * 1, fun i ↦ ?_⟩
  obtain ⟨f, hf⟩ := hD i
  exact ⟨J ∘ f, hJ.isBiLipschitzDistortion.comp hf⟩

private theorem equiBiLipschitzEmbeds_iterated_of_coarseLipschitzEmbedding
    (G : SimpleGraph.BundleGraph) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] {f : E → F}
    (hf : IsCoarseLipschitzEmbedding f)
    (hEmb : EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) E) :
    EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) F := by
  obtain ⟨A, B, hA, hB, hf_bd⟩ := isCoarseLipschitzEmbedding_iff.mp hf
  obtain ⟨D, hD⟩ := equiBiLipschitzEmbeds_iff.mp hEmb
  let D₀ : ℝ := max D 1
  have hD₀_ge : D ≤ D₀ := le_max_left D 1
  let s : ℝ := 2 * A * B + 1
  have hs_pos : 0 < s := by positivity
  let D' : ℝ := A * (A * D₀ * s + B)
  rw [equiBiLipschitzEmbeds_iff]
  refine ⟨D', fun n ↦ ?_⟩
  obtain ⟨g, hg⟩ := hD n
  obtain ⟨c, hc, hg_bd⟩ := Metric.isBiLipschitzDistortion_iff.mp hg
  have hsc_pos : 0 < s / c := div_pos hs_pos hc
  let g' : (G.iterated n).Vert → E := fun x ↦ (s / c) • g x
  refine ⟨f ∘ g', Metric.isBiLipschitzDistortion_iff.mpr ⟨A⁻¹, inv_pos.mpr hA, fun x y ↦ ?_⟩⟩
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hdist_ge : 1 ≤ dist x y := SimpleGraph.BundleGraph.dist_ge_one_of_ne hxy
    have hdist_pos : 0 < dist x y := lt_of_lt_of_le zero_lt_one hdist_ge
    have hg'_dist : dist (g' x) (g' y) = (s / c) * dist (g x) (g y) := by
      simp only [g', dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hsc_pos.le]
    have hg'_lo : s * dist x y ≤ dist (g' x) (g' y) := by
      rw [hg'_dist]
      calc s * dist x y = (s / c) * (c * dist x y) := by field_simp [hc.ne']
        _ ≤ (s / c) * dist (g x) (g y) := mul_le_mul_of_nonneg_left (hg_bd x y).1 hsc_pos.le
    have hg'_hi : dist (g' x) (g' y) ≤ D₀ * s * dist x y := by
      rw [hg'_dist]
      have hupper : dist (g x) (g y) ≤ D₀ * c * dist x y :=
        (hg_bd x y).2.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₀_ge hc.le) hdist_pos.le)
      calc (s / c) * dist (g x) (g y)
          ≤ (s / c) * (D₀ * c * dist x y) := mul_le_mul_of_nonneg_left hupper hsc_pos.le
        _ = D₀ * s * dist x y := by field_simp [hc.ne']
    dsimp only [Function.comp_apply]
    constructor
    · have hf_lo := (hf_bd (g' x) (g' y)).1
      have h1 : A⁻¹ * (s * dist x y) - B ≤ A⁻¹ * dist (g' x) (g' y) - B :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hg'_lo (inv_nonneg.mpr hA.le)) B
      have h2 : A⁻¹ * (s * dist x y) - B = A⁻¹ * dist x y + B * (2 * dist x y - 1) := by
        dsimp only [s]
        field_simp [hA.ne']
        ring
      have h3 : 0 ≤ B * (2 * dist x y - 1) := mul_nonneg hB (by linarith)
      linarith
    · have hf_hi := (hf_bd (g' x) (g' y)).2
      have h1 : A * dist (g' x) (g' y) + B ≤ A * (D₀ * s * dist x y) + B * dist x y := by
        have ha := mul_le_mul_of_nonneg_left hg'_hi hA.le
        have hb : B ≤ B * dist x y := by nlinarith
        linarith
      have h2 : D' * A⁻¹ * dist x y = A * (D₀ * s * dist x y) + B * dist x y := by
        dsimp only [D']
        field_simp [hA.ne']
      linarith

private theorem isAMUC_of_weakStarAMUC_equiv {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : StrongDual ℝ X ≃L[ℝ] Y)
    (he : ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖e xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces ℝ X,
        ∀ zStar : Z, ‖e (zStar : StrongDual ℝ X)‖ = 1 →
          1 + δ ≤ max ‖e (xStar + t • (zStar : StrongDual ℝ X))‖
            ‖e (xStar - t • (zStar : StrongDual ℝ X))‖) :
    IsAMUC ℝ Y := by
  rw [isAMUC_iff]
  intro t ht
  obtain ⟨δ, hδ, hmod⟩ := he t ht
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hx_norm : ‖e (e.symm y)‖ = 1 := by simpa using hy
  obtain ⟨Z, hZ, hz⟩ := hmod (e.symm y) hx_norm
  have hZ_cof : Z ∈ cofSubspaces ℝ (StrongDual ℝ X) :=
    weakStarCofSubspaces_subset_cofSubspaces ℝ X hZ
  obtain ⟨hZ_closed, hZ_fin⟩ := (mem_cofSubspaces_iff ℝ (StrongDual ℝ X)).mp hZ_cof
  let W : Submodule ℝ Y := Z.map e.toLinearMap
  have hW_mem : W ∈ cofSubspaces ℝ Y := by
    rw [mem_cofSubspaces_iff]
    refine ⟨?_, ?_⟩
    · have hpre : (W : Set Y) = e.symm ⁻¹' (Z : Set (StrongDual ℝ X)) := by
        ext u
        constructor
        · rintro ⟨v, hv, rfl⟩
          simpa using hv
        · intro hu
          exact ⟨e.symm u, hu, e.apply_symm_apply u⟩
      rw [hpre]
      exact hZ_closed.preimage e.symm.continuous
    · have : FiniteDimensional ℝ (StrongDual ℝ X ⧸ Z) := hZ_fin
      let eqv : (StrongDual ℝ X ⧸ Z) ≃ₗ[ℝ] (Y ⧸ W) :=
        Submodule.Quotient.equiv Z W e.toLinearEquiv rfl
      exact LinearEquiv.finiteDimensional eqv
  refine ⟨W, hW_mem, fun w hw ↦ ?_⟩
  obtain ⟨zStar, hzZ, hzw⟩ := w.2
  have hz_norm : ‖e zStar‖ = 1 := by
    have : e zStar = (w : Y) := hzw
    rwa [this]
  have hbound := hz ⟨zStar, hzZ⟩ hz_norm
  have hadd : e (e.symm y + t • zStar) = y + (t : ℝ) • (w : Y) := by
    rw [map_add, map_smul, e.apply_symm_apply]
    exact congrArg (y + t • ·) hzw
  have hsub : e (e.symm y - t • zStar) = y - (t : ℝ) • (w : Y) := by
    rw [map_sub, map_smul, e.apply_symm_apply]
    exact congrArg (y - t • ·) hzw
  simpa only [RCLike.ofReal_real_eq_id, id_eq, hadd, hsub] using hbound

private theorem not_equiBiLipschitz_strongDual_of_hasEquivWeakStarAMUC {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (h : HasEquivWeakStarAMUC X)
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial) :
    ¬ EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) (StrongDual ℝ X) := by
  obtain ⟨Y, _, _, _, e, he⟩ := hasEquivWeakStarAMUC_iff.mp h
  have hAMUC : IsAMUC ℝ Y := isAMUC_of_weakStarAMUC_equiv e he
  intro hEmb
  exact SimpleGraph.BundleGraph.not_equiBiLipschitz_iterated_of_isAMUC hAMUC G hG
    (equiBiLipschitzEmbeds_of_continuousLinearEquiv e hEmb)

end PrivateHelpers

/-! ### 1. Section 4.1 Corollaries -/

section Section41

/-- If `X` is a separable normed space with `Sz(X) > ω` whose dual has a weak$^*$ unconditional
asymptotic structure, then `StrongDual ℝ X` contains good $\ell_\infty$-trees of arbitrary height
almost isometrically. -/
theorem hasAlmostIsometricGoodLpTrees_top_strongDual_of_omega_lt_szlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X)
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    NormedSpace.HasAlmostIsometricGoodLpTrees ⊤ (StrongDual ℝ X) :=
  hasAlmostIsometricGoodLpTrees_strongDual_of_asymptotic ⊤
    (inWeakStarAsymptoticStructureExact_ellInfty_of_omega_lt_szlenkIndex hSz hUAS)

/-- If `X` is a normed space with separable dual `StrongDual ℝ X`, an unconditional asymptotic
structure, and `Sz(X) > ω`, then `X` contains good $\ell_1$-trees of arbitrary height almost
isometrically. -/
theorem hasAlmostIsometricGoodLpTrees_one_of_omega_lt_szlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)]
    (hUAS : HasWeakUncondAsymptoticStructure X)
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X) :
    NormedSpace.HasAlmostIsometricGoodLpTrees 1 X :=
  hasAlmostIsometricGoodLpTrees_of_weakAsymptotic 1
    (inWeakAsymptoticStructureExact_ellOne_of_omega_lt_szlenkIndex hUAS hSz)

end Section41

/-! ### 2. Section 4.2 Embeddability & Introduction Theorems A and B -/

section Section42

/-- If `X` is a separable normed space with `Sz(X) > ω` whose dual has a weak$^*$ unconditional
asymptotic structure, then every non-trivial countably branching bundle graph bi-Lipschitz embeds
into `StrongDual ℝ X` with distortion `< 6 + ε`. -/
theorem theorem_A_embed_bundleGraph_strongDual
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X)
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    ∀ (G : SimpleGraph.BundleGraph), G.IsNonTrivial → ∀ {ε : ℝ}, 0 < ε →
      ∃ (D : ℝ) (f : G.Vert → StrongDual ℝ X),
        D < 6 + ε ∧ Metric.IsBiLipschitzDistortion D f :=
  fun G hG _ hε ↦
    SimpleGraph.BundleGraph.exists_biLipschitz_lt_six_add_of_hasAlmostIsometricGoodLpTrees_top
      (hasAlmostIsometricGoodLpTrees_top_strongDual_of_omega_lt_szlenkIndex hSz hUAS) G hG hε

/-- For a separable Banach space `X` whose dual has a weak$^*$ unconditional asymptotic structure
and any non-trivial countably branching bundle graph `G`, `Sz(X) ≤ ω`, existence of an equivalent
norm on `X` with `AUC^*` dual norm, existence of an equivalent norm on `X` with `AMUC^*` dual
norm, and non-equi-bi-Lipschitz embeddability of `(G^{\oslash n})` into `StrongDual ℝ X` are
equivalent. -/
theorem section42_tfae
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (hUAS : HasWeakStarUncondAsymptoticStructure X)
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial) :
    List.TFAE
      [ szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}),
        HasEquivDualWeakStarAUC X,
        HasEquivDualWeakStarAMUC X,
        ¬ NormedSpace.EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert)
          (StrongDual ℝ X) ] := by
  have hren := renorming_tfae_of_weakStarUncond hUAS
  tfae_have 1 ↔ 2 := hren.out 1 2
  tfae_have 1 ↔ 3 := hren.out 1 3
  tfae_have 3 → 4 := fun h ↦ by
    obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := hasEquivDualWeakStarAMUC_iff.mp h
    have hAMUC : IsAMUC ℝ (StrongDual ℝ Y) := isWeakStarAMUC_to_isAMUC_dual hY
    intro hEmb
    exact SimpleGraph.BundleGraph.not_equiBiLipschitz_iterated_of_isAMUC hAMUC G hG
      (equiBiLipschitzEmbeds_of_continuousLinearEquiv (dualEquiv e) hEmb)
  tfae_have 4 → 1 := fun hnotEmb ↦ by
    by_contra hnot
    have hgt : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X := lt_of_not_ge hnot
    apply hnotEmb
    rw [equiBiLipschitzEmbeds_iff]
    refine ⟨7, fun n ↦ ?_⟩
    obtain ⟨D, f, hD, hf⟩ :=
      theorem_A_embed_bundleGraph_strongDual hgt hUAS (G.iterated n) (hG.iterated n) one_pos
    exact ⟨f, isBiLipschitzDistortion_mono (by linarith) hf⟩
  tfae_finish

/-- For a separable Banach space `X` whose dual has a weak$^*$ unconditional asymptotic structure
and any non-trivial countably branching bundle graph `G`, `X` admits an equivalent norm whose dual
norm is `AUC^*` if and only if `(G^{\oslash n})` does not equi-bi-Lipschitz embed into
`StrongDual ℝ X`. -/
theorem theorem_B_iff
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (hUAS : HasWeakStarUncondAsymptoticStructure X)
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial) :
    HasEquivDualWeakStarAUC X ↔
      ¬ NormedSpace.EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) (StrongDual ℝ X) :=
  (section42_tfae hUAS G hG).out 2 4

/-- The class of `AUC`-renormable spaces is stable under coarse-Lipschitz embeddings inside the
class of duals of separable Banach spaces with a weak$^*$ unconditional asymptotic structure. -/
theorem hasEquivAUC_strongDual_of_coarseLipschitzEmbedding
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    (hX : HasWeakStarUncondAsymptoticStructure X)
    (hY : HasWeakStarUncondAsymptoticStructure Y)
    {f : StrongDual ℝ X → StrongDual ℝ Y}
    (hf : IsCoarseLipschitzEmbedding f)
    (hAUC : HasEquivAUC (StrongDual ℝ Y)) :
    HasEquivAUC (StrongDual ℝ X) := by
  let G : SimpleGraph.BundleGraph := SimpleGraph.BundleGraph.diamondGraph
  have hG : G.IsNonTrivial := SimpleGraph.BundleGraph.isNonTrivial_diamondGraph
  have hSzY : szlenkIndex ℝ Y ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) :=
    (hasEquivAUC_strongDual_iff_szlenkIndex_le_omega hY).mp hAUC
  have hnotY : ¬ EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) (StrongDual ℝ Y) :=
    ((section42_tfae hY G hG).out 1 4).mp hSzY
  have hnotX : ¬ EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) (StrongDual ℝ X) :=
    fun hEmbX ↦ hnotY (equiBiLipschitzEmbeds_iterated_of_coarseLipschitzEmbedding G hf hEmbX)
  have hSzX : szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) :=
    ((section42_tfae hX G hG).out 4 1).mp hnotX
  exact (hasEquivAUC_strongDual_iff_szlenkIndex_le_omega hX).mpr hSzX

/-- If `X` is a separable normed space whose dual satisfies property `(*)`, then every non-trivial
countably branching bundle graph bi-Lipschitz embeds into `StrongDual ℝ X` with distortion
`< 6 + ε`. -/
theorem embed_bundleGraph_strongDual_of_hasPropertyStar
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hStar : HasPropertyStar X) :
    ∀ (G : SimpleGraph.BundleGraph), G.IsNonTrivial → ∀ {ε : ℝ}, 0 < ε →
      ∃ (D : ℝ) (f : G.Vert → StrongDual ℝ X),
        D < 6 + ε ∧ Metric.IsBiLipschitzDistortion D f :=
  fun G hG _ hε ↦
    SimpleGraph.BundleGraph.exists_biLipschitz_lt_six_add_of_hasAlmostIsometricGoodLpTrees_top
      (hasAlmostIsometricGoodLpTrees_strongDual_of_asymptotic ⊤
        (inWeakStarAsymptoticStructureExact_ellInfty_of_hasPropertyStar hStar)) G hG hε

end Section42

/-! ### 3. Section 5.1: Non-Separable Extensions to WCG and Reflexive Spaces -/

section Section51

/-- For a WCG Banach space `X` whose dual has a weak$^*$ unconditional asymptotic structure and
any non-trivial countably branching bundle graph `G`, `Sz(X) ≤ ω`, dual-norm `AUC^*`/`AMUC^*`
renormability, weak$^*$-`AUC^*`/`AMUC^*` renormability of `StrongDual ℝ X`, and
non-equi-bi-Lipschitz embeddability of `(G^{\oslash n})` into `StrongDual ℝ X` are all
equivalent. -/
theorem section51_wcg_full_tfae
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hWCG : NormedSpace.IsWCG ℝ X)
    (hUAS : HasWeakStarUncondAsymptoticStructure X)
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial) :
    List.TFAE
      [ szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}),
        HasEquivDualWeakStarAUC X,
        HasEquivDualWeakStarAMUC X,
        HasEquivWeakStarAUC X,
        HasEquivWeakStarAMUC X,
        ¬ NormedSpace.EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert)
          (StrongDual ℝ X) ] := by
  tfae_have 1 → 2 := (szlenkIndex_le_omega_tfae.out 1 2).mp
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := hasEquivDualWeakStarAUC_iff.mp h
    rw [hasEquivDualWeakStarAMUC_iff]
    exact ⟨Y, inferInstance, inferInstance, inferInstance, ⟨e⟩,
      isWeakStarAUC_to_isWeakStarAMUC hY⟩
  tfae_have 2 → 4 := hasEquivWeakStarAUC_of_hasEquivDualWeakStarAUC
  tfae_have 3 → 5 := hasEquivWeakStarAMUC_of_hasEquivDualWeakStarAMUC
  tfae_have 4 → 5 := fun h ↦ by
    obtain ⟨Y, _, _, _, e, he⟩ := hasEquivWeakStarAUC_iff.mp h
    rw [hasEquivWeakStarAMUC_iff]
    refine ⟨Y, inferInstance, inferInstance, inferInstance, e, fun t ht ↦ ?_⟩
    obtain ⟨δ, hδ, hmod⟩ := he t ht
    refine ⟨δ, hδ, fun xStar hxStar ↦ ?_⟩
    obtain ⟨Z, hZ, hz⟩ := hmod xStar hxStar
    exact ⟨Z, hZ, fun zStar hzStar ↦ (hz zStar hzStar).trans (le_max_left _ _)⟩
  tfae_have 5 → 6 := fun h ↦
    not_equiBiLipschitz_strongDual_of_hasEquivWeakStarAMUC h G hG
  tfae_have 6 → 1 := fun hnotEmb ↦ by
    by_contra hnot
    have hgt : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X := lt_of_not_ge hnot
    have hcard : (Ordinal.omega0 : Ordinal.{u}).card ≤ Cardinal.aleph0 := by
      rw [Ordinal.card_omega0]
    obtain ⟨Y, hY_closed, hsep, hSzQ⟩ :=
      exists_separable_quotient_lt_szlenkIndex_of_isWCG hWCG hcard hgt
    have : IsClosed (Y : Set X) := hY_closed
    have hUASQ : HasWeakStarUncondAsymptoticStructure (X ⧸ Y) :=
      hasWeakStarUncondAsymptoticStructure_quotient Y hUAS
    have hEmbQ : EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) (StrongDual ℝ (X ⧸ Y)) :=
      by
        rw [equiBiLipschitzEmbeds_iff]
        refine ⟨7, fun n ↦ ?_⟩
        obtain ⟨D, f, hD, hf⟩ :=
          theorem_A_embed_bundleGraph_strongDual hSzQ hUASQ (G.iterated n) (hG.iterated n) one_pos
        exact ⟨f, isBiLipschitzDistortion_mono (by linarith) hf⟩
    obtain ⟨J, _⟩ := exists_linearIsometry_quotientDual Y
    exact hnotEmb (equiBiLipschitzEmbeds_of_isometry J.isometry hEmbQ)
  tfae_finish

/-- For a WCG Banach space `X` whose dual has a weak$^*$ unconditional asymptotic structure and
any non-trivial countably branching bundle graph `G`, `Sz(X) ≤ ω`, existence of an equivalent
`AUC^*` norm on `StrongDual ℝ X`, existence of an equivalent `AMUC^*` norm on `StrongDual ℝ X`,
and non-equi-bi-Lipschitz embeddability of `(G^{\oslash n})` into `StrongDual ℝ X` are
equivalent. -/
theorem section51_wcg_tfae
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hWCG : NormedSpace.IsWCG ℝ X)
    (hUAS : HasWeakStarUncondAsymptoticStructure X)
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial) :
    List.TFAE
      [ szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}),
        HasEquivWeakStarAUC X,
        HasEquivWeakStarAMUC X,
        ¬ NormedSpace.EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert)
          (StrongDual ℝ X) ] := by
  have hfull := section51_wcg_full_tfae hWCG hUAS G hG
  tfae_have 1 ↔ 2 := hfull.out 1 4
  tfae_have 1 ↔ 3 := hfull.out 1 5
  tfae_have 1 ↔ 4 := hfull.out 1 6
  tfae_finish

/-- For a reflexive normed space `X` with an unconditional asymptotic structure and any
non-trivial countably branching bundle graph `G`, `Sz(X^*) ≤ ω`, existence of an equivalent `AUC`
norm on `X`, and non-equi-bi-Lipschitz embeddability of `(G^{\oslash n})` into `X` are
equivalent. -/
theorem section51_reflexive_tfae
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hUAS : HasWeakUncondAsymptoticStructure X)
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial) :
    List.TFAE
      [ szlenkIndex ℝ (StrongDual ℝ X) ≤ (Ordinal.omega0 : WithTop Ordinal.{u}),
        HasEquivAUC X,
        ¬ NormedSpace.EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) X ] := by
  have hReflDual : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X)) :=
    surjective_inclusionInDoubleDual_strongDual hRefl
  have hWCG : NormedSpace.IsWCG ℝ (StrongDual ℝ X) :=
    NormedSpace.isWCG_of_surjective_inclusionInDoubleDual hReflDual
  have hUASDual : HasWeakStarUncondAsymptoticStructure (StrongDual ℝ X) :=
    hasWeakStarUncondAsymptoticStructure_strongDual_of_reflexive hRefl hUAS
  let e : X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ) hRefl
  have hfull := section51_wcg_full_tfae hWCG hUASDual G hG
  tfae_have 1 → 2 := fun hSz ↦ by
    have hDualAUC : HasEquivDualWeakStarAUC (StrongDual ℝ X) := (hfull.out 1 2).mp hSz
    have hAUC_dd : HasEquivAUC (StrongDual ℝ (StrongDual ℝ X)) :=
      hasEquivAUC_strongDual_of_hasEquivDualWeakStarAUC hDualAUC
    obtain ⟨Y, _, _, _, ⟨eY⟩, hY⟩ := hasEquivAUC_iff.mp hAUC_dd
    rw [hasEquivAUC_iff]
    exact ⟨Y, inferInstance, inferInstance, inferInstance,
      ⟨e.toContinuousLinearEquiv.trans eY⟩, hY⟩
  tfae_have 2 → 3 := fun hAUC ↦ by
    have hAMUC : HasEquivAMUC X := hasEquivAMUC_of_hasEquivAUC hAUC
    obtain ⟨Y, _, _, _, ⟨eY⟩, hY⟩ := hasEquivAMUC_iff.mp hAMUC
    intro hEmb
    exact SimpleGraph.BundleGraph.not_equiBiLipschitz_iterated_of_isAMUC hY G hG
      (equiBiLipschitzEmbeds_of_continuousLinearEquiv eY hEmb)
  tfae_have 3 → 1 := fun hnotEmb ↦ by
    have hnotEmb_dd :
        ¬ EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert)
            (StrongDual ℝ (StrongDual ℝ X)) :=
      fun hEmb_dd ↦ hnotEmb (equiBiLipschitzEmbeds_of_isometry e.symm.isometry hEmb_dd)
    exact (hfull.out 6 1).mp hnotEmb_dd
  tfae_finish

end Section51

end Papers.arxiv_2104_10494

end
