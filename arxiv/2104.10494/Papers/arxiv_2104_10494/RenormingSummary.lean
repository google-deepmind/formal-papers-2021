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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2104_10494.Defs

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Papers.arxiv_2104_10494.AsymptoticTrees
import Papers.arxiv_2104_10494.MidpointConvexity
import Papers.arxiv_2104_10494.MidpointMeasures
import Papers.arxiv_2104_10494.SzlenkAsymptotic
import Papers.arxiv_2104_10494.SzlenkTrees

/-!
# Section 3 Renorming Summary, Theorem C, and `AMUC`/PCP Corollaries (`arXiv:2104.10494v1`)

Formalization of the renorming equivalence theorems in Section 3 and the Introduction of
Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*
(`arXiv:2104.10494v1`), proved under standard Lean axioms (building on the Szlenk renorming
theorem proved in `PaperLib.Analysis.BanachLocalTheory.SzlenkRenorming`).

## Main declarations

- Transport helpers:
  `hasEquivWeakStarAUC_of_hasEquivDualWeakStarAUC`,
  `hasEquivWeakStarAMUC_of_hasEquivDualWeakStarAMUC`,
  `hasEquivAUC_strongDual_of_hasEquivDualWeakStarAUC`,
  `hasEquivAMUC_of_hasEquivAUC`,
  `not_hasPropertyStar_of_hasPropertyNotStar`.
- Section 3.1 Theorem 3.8 (`L591–605`): `renorming_tfae_of_weakStarUncond`.
- Introduction Theorem C (`L72–88`): `theorem_C_tfae`, `renorming_full_tfae_of_weakStarUncond`.
- Section 3.3 Corollary 3.13 (`L698–702`, standard Lean axioms):
  `weakSzlenkIndex_le_omega_and_hasPCP_of_isAMUC`.
- Section 3.3 Proposition 3.14 (`L706–711`):
  `hasEquivAUC_strongDual_iff_szlenkIndex_le_omega`,
  `hasEquivAMUC_strongDual_iff_hasEquivAUC_strongDual`.

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Introduction Theorem C (`L72–88`): `theorem_C_tfae`.
  - Section 3.1 Theorem 3.8 (`L591–605`): `renorming_tfae_of_weakStarUncond`.
  - Section 3.3 Corollary 3.13 (`L698–702`): `weakSzlenkIndex_le_omega_and_hasPCP_of_isAMUC`.
  - Section 3.3 Proposition 3.14 (`L706–711`):
    `hasEquivAMUC_strongDual_iff_hasEquivAUC_strongDual`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

universe u

open AsymptoticConvexity NormedSpace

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

private lemma dualEquiv_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) (f : StrongDual ℝ X) (y : Y) :
    dualEquiv e f y = f (e.symm y) := rfl

private lemma comap_dualEquiv_mem_weakStarCofSubspaces
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    {Z : Submodule ℝ (StrongDual ℝ Y)} (hZ : Z ∈ weakStarCofSubspaces ℝ Y) :
    Z.comap (dualEquiv e).toLinearMap ∈ weakStarCofSubspaces ℝ X := by
  obtain ⟨hZ_closed, hZ_fin⟩ := (mem_weakStarCofSubspaces_iff ℝ Y).mp hZ
  rw [mem_weakStarCofSubspaces_iff]
  refine ⟨?_, ?_⟩
  · let ψ : WeakDual ℝ X → WeakDual ℝ Y :=
      fun w ↦ StrongDual.toWeakDual (𝕜 := ℝ) (E := Y) (dualEquiv e (WeakDual.toStrongDual w))
    have hψ_cont : Continuous ψ := by
      refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ Y) fun y ↦ ?_
      change Continuous fun w : WeakDual ℝ X ↦ w (e.symm y)
      exact WeakDual.eval_continuous (e.symm y)
    have hpre : (StrongDual.toWeakDual (𝕜 := ℝ) (E := X)) ''
        ((Z.comap (dualEquiv e).toLinearMap : Submodule ℝ (StrongDual ℝ X)) :
          Set (StrongDual ℝ X)) =
        ψ ⁻¹' ((StrongDual.toWeakDual (𝕜 := ℝ) (E := Y)) '' (Z : Set (StrongDual ℝ Y))) := by
      ext w
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨dualEquiv e f, hf, rfl⟩
      · rintro ⟨g, hg, hgw⟩
        refine ⟨WeakDual.toStrongDual w, ?_, WeakDual.toWeakDual_toStrongDual w⟩
        have heq : dualEquiv e (WeakDual.toStrongDual w) = g := by
          have h1 := congrArg (WeakDual.toStrongDual (𝕜 := ℝ) (E := Y)) hgw
          exact h1.symm
        change dualEquiv e (WeakDual.toStrongDual w) ∈ Z
        rw [heq]
        exact hg
    rw [hpre]
    exact hZ_closed.preimage hψ_cont
  · let q : (StrongDual ℝ X ⧸ Z.comap (dualEquiv e).toLinearMap) →ₗ[ℝ] (StrongDual ℝ Y ⧸ Z) :=
      Submodule.liftQ _ (Z.mkQ.comp (dualEquiv e).toLinearMap) fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hf
    have hq_inj : Function.Injective q := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ]
      refine le_antisymm (fun x hx ↦ ?_) bot_le
      obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hf
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hf
    exact FiniteDimensional.of_injective q hq_inj

private lemma isWeakNullUnrootedTree_normalize {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ε : ℝ} (hε : 0 < ε)
    {x : CountableTreeSeq n → X} (hx_null : IsWeakNullTree x)
    (hx_sep : ∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → ε ≤ ‖x s‖) :
    IsWeakNullUnrootedTree (fun s : NonRootTreeSeq n ↦ ‖x s.1‖⁻¹ • x s.1) := by
  rw [isWeakNullUnrootedTree_iff]
  intro t ht f
  have hf := (isWeakNullTree_iff.mp hx_null) t ht f
  rw [Metric.tendsto_atTop] at hf ⊢
  intro η hη
  obtain ⟨K, hK⟩ := hf (ε * η) (mul_pos hε hη)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 := hK k hk
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  have hne : childTreeSeq t k ht ≠ rootTreeSeq n := childTreeSeq_ne_root t k ht
  have hnorm_ge : ε ≤ ‖x (childTreeSeq t k ht)‖ := hx_sep _ hne
  have hnorm_pos : 0 < ‖x (childTreeSeq t k ht)‖ := lt_of_lt_of_le hε hnorm_ge
  have hinv_le : ‖x (childTreeSeq t k ht)‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hnorm_ge
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
  calc ‖x (childTreeSeq t k ht)‖⁻¹ * |f (x (childTreeSeq t k ht))|
      ≤ ε⁻¹ * |f (x (childTreeSeq t k ht))| :=
        mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
    _ < ε⁻¹ * (ε * η) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hε)
    _ = η := by field_simp [hε.ne']

private lemma isUnconditionalTuple_smul {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ} {x : Fin n → E}
    (hx : IsUnconditionalTuple C x) (c : Fin n → ℝ) :
    IsUnconditionalTuple C (fun i ↦ c i • x i) := by
  rw [isUnconditionalTuple_iff] at hx ⊢
  intro a ε hε
  have h1 := hx (fun i ↦ a i * c i) ε hε
  have hlhs : (∑ i : Fin n, (ε i * a i) • (c i • x i)) =
      ∑ i : Fin n, (ε i * (a i * c i)) • x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_assoc]
  have hrhs : (∑ i : Fin n, a i • (c i • x i)) = ∑ i : Fin n, (a i * c i) • x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  rw [hlhs, hrhs]
  exact h1

end PrivateHelpers

/-! ### Transport Helpers -/

section TransportHelpers

/-- If `X` admits an equivalent norm whose dual norm is `AUC^*`, then `StrongDual ℝ X` admits an
equivalent norm that is `AUC^*` with respect to the weak$^*$ topology from `X`. -/
theorem hasEquivWeakStarAUC_of_hasEquivDualWeakStarAUC
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasEquivDualWeakStarAUC X) :
    HasEquivWeakStarAUC X := by
  obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := hasEquivDualWeakStarAUC_iff.mp h
  rw [hasEquivWeakStarAUC_iff]
  refine ⟨StrongDual ℝ Y, inferInstance, inferInstance, inferInstance, dualEquiv e, fun t ht ↦ ?_⟩
  obtain ⟨δ, hδ, hmod⟩ := isWeakStarAUC_iff.mp hY t ht
  refine ⟨δ, hδ, fun xStar hxStar ↦ ?_⟩
  obtain ⟨Z, hZ, hz⟩ := hmod (dualEquiv e xStar) hxStar
  refine ⟨Z.comap (dualEquiv e).toLinearMap, comap_dualEquiv_mem_weakStarCofSubspaces e hZ,
    fun zStar hzStar ↦ ?_⟩
  have hbound := hz ⟨dualEquiv e (zStar : StrongDual ℝ X), zStar.2⟩ hzStar
  simpa only [map_add, map_smul, RCLike.ofReal_real_eq_id, id_eq] using hbound

/-- If `X` admits an equivalent norm whose dual norm is `AMUC^*`, then `StrongDual ℝ X` admits an
equivalent norm that is `AMUC^*` with respect to the weak$^*$ topology from `X`. -/
theorem hasEquivWeakStarAMUC_of_hasEquivDualWeakStarAMUC
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasEquivDualWeakStarAMUC X) :
    HasEquivWeakStarAMUC X := by
  obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := hasEquivDualWeakStarAMUC_iff.mp h
  rw [hasEquivWeakStarAMUC_iff]
  refine ⟨StrongDual ℝ Y, inferInstance, inferInstance, inferInstance, dualEquiv e, fun t ht ↦ ?_⟩
  obtain ⟨δ, hδ, hmod⟩ := isWeakStarAMUC_iff.mp hY t ht
  refine ⟨δ, hδ, fun xStar hxStar ↦ ?_⟩
  obtain ⟨Z, hZ, hz⟩ := hmod (dualEquiv e xStar) hxStar
  refine ⟨Z.comap (dualEquiv e).toLinearMap, comap_dualEquiv_mem_weakStarCofSubspaces e hZ,
    fun zStar hzStar ↦ ?_⟩
  have hbound := hz ⟨dualEquiv e (zStar : StrongDual ℝ X), zStar.2⟩ hzStar
  simpa only [map_add, map_sub, map_smul, RCLike.ofReal_real_eq_id, id_eq] using hbound

/-- If `X` admits an equivalent norm whose dual norm is `AUC^*`, then `StrongDual ℝ X` admits an
equivalent `AUC` norm. -/
theorem hasEquivAUC_strongDual_of_hasEquivDualWeakStarAUC
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasEquivDualWeakStarAUC X) :
    HasEquivAUC (StrongDual ℝ X) := by
  obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := hasEquivDualWeakStarAUC_iff.mp h
  rw [hasEquivAUC_iff]
  exact ⟨StrongDual ℝ Y, inferInstance, inferInstance, inferInstance, ⟨dualEquiv e⟩,
    isWeakStarAUC_to_isAUC_dual hY⟩

/-- Every space admitting an equivalent `AUC` norm admits an equivalent `AMUC` norm. -/
theorem hasEquivAMUC_of_hasEquivAUC
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasEquivAUC X) :
    HasEquivAMUC X := by
  obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := hasEquivAUC_iff.mp h
  rw [hasEquivAMUC_iff]
  exact ⟨Y, inferInstance, inferInstance, inferInstance, ⟨e⟩, isAUC_to_isAMUC hY⟩

/-- Property `¬(*)` implies the negation of property `(*)`. -/
theorem not_hasPropertyStar_of_hasPropertyNotStar
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasPropertyNotStar X) :
    ¬ HasPropertyStar X := by
  intro hStar
  obtain ⟨ε, hε, htrees⟩ := hasPropertyStar_iff.mp hStar
  obtain ⟨N, hN1, hnot⟩ := hasPropertyNotStar_iff.mp h ε hε
  obtain ⟨xStar, hnull, hroot, hsep, hsign⟩ := htrees N hN1
  obtain ⟨s, hs, sign, hsign_abs, hgt⟩ := hnot N le_rfl xStar hnull hroot hsep
  linarith [hsign s hs sign hsign_abs]

end TransportHelpers

/-! ### Section 3.1 Renorming Theorem & Introduction Theorem C -/

section RenormingAndTheoremC

/-- **Section 3.1 Theorem 3.8** (`cbbg_in_dual_spaces.tex:591–605`): for a separable Banach
space `X`
whose dual has a weak$^*$ unconditional asymptotic structure, `Sz(X) ≤ ω`, existence of an
equivalent norm on `X` with `AUC^*` dual norm, and existence of an equivalent norm on `X` with
`AMUC^*` dual norm are equivalent. -/
theorem renorming_tfae_of_weakStarUncond
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    List.TFAE
      [ szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}),
        HasEquivDualWeakStarAUC X,
        HasEquivDualWeakStarAMUC X ] := by
  tfae_have 1 → 2 := (szlenkIndex_le_omega_tfae.out 1 2).mp
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := hasEquivDualWeakStarAUC_iff.mp h
    rw [hasEquivDualWeakStarAMUC_iff]
    exact ⟨Y, inferInstance, inferInstance, inferInstance, ⟨e⟩,
      isWeakStarAUC_to_isWeakStarAMUC hY⟩
  tfae_have 3 → 1 := fun h ↦ by
    have hAMUC : HasEquivWeakStarAMUC X := hasEquivWeakStarAMUC_of_hasEquivDualWeakStarAMUC h
    have hNotStar : HasPropertyNotStar X := hasPropertyNotStar_of_hasEquivWeakStarAMUC hAMUC
    have hNot : ¬ HasPropertyStar X := not_hasPropertyStar_of_hasPropertyNotStar hNotStar
    have hNotGt : ¬ ((Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X) :=
      fun hgt ↦ hNot ((hasPropertyStar_iff_omega_lt_szlenkIndex_of_uncond hUAS).mpr hgt)
    exact le_of_not_gt hNotGt
  tfae_finish

/-- **Introduction Theorem C** (`cbbg_in_dual_spaces.tex:72–88`): for a separable
Banach space `X` whose dual has a weak$^*$ unconditional asymptotic structure, `Sz(X) ≤ ω`,
existence of an equivalent `AUC^*` norm on `StrongDual ℝ X`, existence of an equivalent `AMUC^*`
norm on `StrongDual ℝ X`, and property `¬(*)` are equivalent. -/
theorem theorem_C_tfae
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    List.TFAE
      [ szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}),
        HasEquivWeakStarAUC X,
        HasEquivWeakStarAMUC X,
        HasPropertyNotStar X ] := by
  tfae_have 1 → 2 := fun h ↦
    hasEquivWeakStarAUC_of_hasEquivDualWeakStarAUC ((szlenkIndex_le_omega_tfae.out 1 2).mp h)
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨Y, _, _, _, e, he⟩ := hasEquivWeakStarAUC_iff.mp h
    rw [hasEquivWeakStarAMUC_iff]
    refine ⟨Y, inferInstance, inferInstance, inferInstance, e, fun t ht ↦ ?_⟩
    obtain ⟨δ, hδ, hmod⟩ := he t ht
    refine ⟨δ, hδ, fun xStar hxStar ↦ ?_⟩
    obtain ⟨Z, hZ, hz⟩ := hmod xStar hxStar
    exact ⟨Z, hZ, fun zStar hzStar ↦ (hz zStar hzStar).trans (le_max_left _ _)⟩
  tfae_have 3 → 4 := hasPropertyNotStar_of_hasEquivWeakStarAMUC
  tfae_have 4 → 1 := fun hNotStar ↦ by
    have hNot : ¬ HasPropertyStar X := not_hasPropertyStar_of_hasPropertyNotStar hNotStar
    have hNotGt : ¬ ((Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X) :=
      fun hgt ↦ hNot ((hasPropertyStar_iff_omega_lt_szlenkIndex_of_uncond hUAS).mpr hgt)
    exact le_of_not_gt hNotGt
  tfae_finish

/-- Combined 6-item equivalence merging Section 3.1 Theorem (`renorming_tfae_of_weakStarUncond`)
and Introduction Theorem C (`theorem_C_tfae`): both dual-renorming (`HasEquivDualWeakStar*`) and
dual-space renorming (`HasEquivWeakStar*`) are equivalent to `Sz(X) ≤ ω` and
`HasPropertyNotStar X`. -/
theorem renorming_full_tfae_of_weakStarUncond
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    List.TFAE
      [ szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}),
        HasEquivDualWeakStarAUC X,
        HasEquivDualWeakStarAMUC X,
        HasEquivWeakStarAUC X,
        HasEquivWeakStarAMUC X,
        HasPropertyNotStar X ] := by
  have h1 := renorming_tfae_of_weakStarUncond hUAS
  have h2 := theorem_C_tfae hUAS
  tfae_have 1 ↔ 2 := h1.out 1 2
  tfae_have 1 ↔ 3 := h1.out 1 3
  tfae_have 1 ↔ 4 := h2.out 1 2
  tfae_have 1 ↔ 5 := h2.out 1 3
  tfae_have 1 ↔ 6 := h2.out 1 4
  tfae_finish

end RenormingAndTheoremC

/-! ### Section 3.3: Weak Szlenk Index, PCP, and `AMUC`/`AUC` Equivalence -/

section Section33

/-- **Section 3.3 Corollary 3.13** (`cbbg_in_dual_spaces.tex:698–702`, proved under standard Lean
axioms): if `X` is a normed space with separable dual and an unconditional asymptotic structure
that is `AMUC`, then `w-Sz(X) ≤ ω`, and in particular `X` has the point of continuity property
(`HasPCP ℝ X`). -/
theorem weakSzlenkIndex_le_omega_and_hasPCP_of_isAMUC
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeparableSpace (StrongDual ℝ X)]
    (hUAS : HasWeakUncondAsymptoticStructure X)
    (hAMUC : IsAMUC ℝ X) :
    weakSzlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) ∧ HasPCP ℝ X := by
  have hSz : weakSzlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) := by
    by_contra hnot
    have hgt : (Ordinal.omega0 : WithTop Ordinal.{u}) < weakSzlenkIndex ℝ X := lt_of_not_ge hnot
    obtain ⟨ε, hε, htrees⟩ := exists_weakNull_tree_of_omega_lt_weakSzlenkIndex hgt
    obtain ⟨C₀, hC₀⟩ := hasWeakUncondAsymptoticStructure_iff.mp hUAS
    have hFTP : HasWeakUncondFiniteTreePropertyWith X (C₀ + 1) :=
      hasWeakUncondFiniteTreePropertyWith_of_asymptoticStructureWith hC₀ one_pos
    set C : ℝ := C₀ + 1
    have hC1 : 1 ≤ C := (hasWeakUncondFiniteTreePropertyWith_iff.mp hFTP).1
    have h2C_pos : 0 < 2 * C := by linarith
    obtain ⟨N, hN1, hAMUC_tree⟩ :=
      exists_branch_norm_gt_one_of_isAMUC hAMUC (ε / (2 * C)) (div_pos hε h2C_pos)
    obtain ⟨x, hx_null, hx_root, hx_sep, hx_sum⟩ := htrees N hN1
    let u : NonRootTreeSeq N → X := fun s ↦ ‖x s.1‖⁻¹ • x s.1
    have hu_null : IsWeakNullUnrootedTree u := isWeakNullUnrootedTree_normalize hε hx_null hx_sep
    have hu_norm : ∀ s : NonRootTreeSeq N, ‖u s‖ = 1 := fun s ↦ by
      have hpos : 0 < ‖x s.1‖ := lt_of_lt_of_le hε (hx_sep s.1 s.2)
      simp [u, norm_smul, norm_inv, inv_mul_cancel₀ hpos.ne']
    obtain ⟨T, _hT, φ, hφ_unc⟩ := exists_fullSubtreeEmb_uncond_weak hFTP hN1 hu_null hu_norm
    classical
    let y : CountableTreeSeq N → X :=
      fun s ↦ if s = rootTreeSeq N then 0 else (2 * C)⁻¹ • x (φ.toFun s)
    have hy_null : IsWeakNullTree y := by
      rw [isWeakNullTree_iff]
      intro t ht f
      have hfun : (fun k : ℕ ↦ f (y (childTreeSeq t k ht))) =
          fun k : ℕ ↦ (2 * C)⁻¹ * f (x (φ.toFun (childTreeSeq t k ht))) := by
        ext k
        simp [y, childTreeSeq_ne_root t k ht]
      rw [hfun]
      simpa only [mul_zero] using
        ((isWeakNullTree_iff.mp (φ.isWeakNullTree_comp hx_null)) t ht f).const_mul (2 * C)⁻¹
    have hy_root : ‖y (rootTreeSeq N)‖ ≤ 1 := by simp [y]
    have hy_sep : ∀ s : CountableTreeSeq N, s ≠ rootTreeSeq N → ε / (2 * C) ≤ ‖y s‖ := by
      intro s hs
      have hφ_ne : φ.toFun s ≠ rootTreeSeq N :=
        fun h ↦ hs (φ.injective (h.trans φ.map_root.symm))
      simp only [y, ite_eq_right_iff.mpr (fun h ↦ absurd h hs), norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h2C_pos)]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hx_sep _ hφ_ne) (inv_nonneg.mpr h2C_pos.le)
    obtain ⟨s, hs, sign, hsign, hgt1⟩ := hAMUC_tree N le_rfl y hy_null hy_root hy_sep
    have hy0 : y (rootTreeSeq N) = 0 := by simp [y]
    have hsum_eq : y (rootTreeSeq N) + ∑ i : Fin N, sign i • y (truncTreeSeq s (i.1 + 1)) =
        (2 * C)⁻¹ • ∑ i : Fin N, sign i • x (truncTreeSeq (φ.toFun s) (i.1 + 1)) := by
      rw [hy0, zero_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : truncTreeSeq s (i.1 + 1) ≠ rootTreeSeq N :=
        truncTreeSeq_succ_ne_root (by omega)
      simp only [y, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), φ.map_trunc]
      rw [smul_comm]
    let v : Fin N → X := fun i ↦ x (truncTreeSeq (φ.toFun s) (i.1 + 1))
    have hv_unc : IsUnconditionalTuple C v := by
      have h1 := isUnconditionalTuple_smul (hφ_unc s hs) (fun i ↦ ‖v i‖)
      convert h1 using 1
      funext i
      have hpos : 0 < ‖v i‖ := lt_of_lt_of_le hε
        (hx_sep _ (truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)))
      dsimp only [u, v]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hunc := (isUnconditionalTuple_iff.mp hv_unc) (fun _ ↦ 1) sign hsign
    simp only [mul_one, one_smul] at hunc
    have hsum_le2 : ‖∑ i : Fin N, v i‖ ≤ 2 := by
      have h1 := hx_sum (φ.toFun s) (by rw [φ.length_eq]; exact hs)
      have hdiff : (∑ i : Fin N, v i) =
          (x (rootTreeSeq N) + ∑ i : Fin N, v i) - x (rootTreeSeq N) := by abel
      rw [hdiff]
      linarith [norm_sub_le (x (rootTreeSeq N) + ∑ i : Fin N, v i) (x (rootTreeSeq N))]
    have hle_2C : ‖∑ i : Fin N, sign i • v i‖ ≤ 2 * C := by
      calc ‖∑ i : Fin N, sign i • v i‖ ≤ C * ‖∑ i : Fin N, v i‖ := hunc
        _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum_le2 (by linarith)
        _ = 2 * C := mul_comm C 2
    have hle1 : ‖y (rootTreeSeq N) + ∑ i : Fin N, sign i • y (truncTreeSeq s (i.1 + 1))‖ ≤ 1 := by
      rw [hsum_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2C_pos),
        inv_mul_le_iff₀ h2C_pos, mul_one]
      exact hle_2C
    linarith
  exact ⟨hSz, hasPCP_of_weakSzlenkIndex_lt_top (lt_of_le_of_lt hSz (WithTop.coe_lt_top _))⟩

/-- For a separable Banach space `X` whose dual has a weak$^*$ unconditional asymptotic structure,
`StrongDual ℝ X` admits an equivalent `AUC` norm if and only if `Sz(X) ≤ ω`. -/
theorem hasEquivAUC_strongDual_iff_szlenkIndex_le_omega
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    HasEquivAUC (StrongDual ℝ X) ↔ szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) := by
  constructor
  · intro hAUC
    have hAMUC : HasEquivAMUC (StrongDual ℝ X) := hasEquivAMUC_of_hasEquivAUC hAUC
    have hWStarAMUC : HasEquivWeakStarAMUC X :=
      hasEquivWeakStarAMUC_of_hasEquivAMUC_strongDual hAMUC
    exact ((theorem_C_tfae hUAS).out 3 1).mp hWStarAMUC
  · intro hSz
    exact hasEquivAUC_strongDual_of_hasEquivDualWeakStarAUC
      ((szlenkIndex_le_omega_tfae.out 1 2).mp hSz)

/-- **Section 3.3 Proposition 3.14** (`cbbg_in_dual_spaces.tex:706–711`): for a separable Banach
space
`X` whose dual has a weak$^*$ unconditional asymptotic structure, `StrongDual ℝ X` admits an
equivalent `AMUC` norm if and only if it admits an equivalent `AUC` norm. -/
theorem hasEquivAMUC_strongDual_iff_hasEquivAUC_strongDual
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    HasEquivAMUC (StrongDual ℝ X) ↔ HasEquivAUC (StrongDual ℝ X) := by
  constructor
  · intro hAMUC
    have hWStarAMUC : HasEquivWeakStarAMUC X :=
      hasEquivWeakStarAMUC_of_hasEquivAMUC_strongDual hAMUC
    have hSz : szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) :=
      ((theorem_C_tfae hUAS).out 3 1).mp hWStarAMUC
    exact (hasEquivAUC_strongDual_iff_szlenkIndex_le_omega hUAS).mpr hSz
  · exact hasEquivAMUC_of_hasEquivAUC

end Section33

end Papers.arxiv_2104_10494

end
