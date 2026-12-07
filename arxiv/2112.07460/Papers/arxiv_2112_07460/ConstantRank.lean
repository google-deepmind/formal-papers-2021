module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07460.SubsetBasis
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Predual Sections, Constant Rank Conditions (`CRC`, `CRC+`), and `RCRCQ+` (`arXiv:2112.07460v5`)

This module formalizes Condition (C) (`HasSubsetDualSection`), Fact 3.1, the Constant Rank Condition
(`CRC`, Definition 3.1), Constant Rank Condition Plus (`CRC+`, Definition 3.5), and Relaxed Constant
Rank Constraint Qualification Plus (`RCRCQ+`, Definition 6.1) from Sections 3 and 6 of
Bednarczuk–Leśniewski–Rutkowski (`arXiv:2112.07460v5`):

1. **Predual sections (`HasSubsetDualSection`, Condition (C) / 6)**:
   continuous linear realization of `StrongDual ℝ X₁` inside `E`, proved automatically for
   finite-dimensional `X₁`, closed dual subspaces of Hilbert spaces, and closed dual subspaces of
   reflexive Banach spaces whose preannihilator is complemented.
2. **Albiac–Kalton basis equivalence on subsets (`subset_basis_equiv_iff_condSummable`, Fact 3.1)**:
   two subset bases `(u_i)_{i ∈ J}` and `(v_i)_{i ∈ J}` are topologically equivalent via an
   isomorphism sending `u_i ↦ v_i` if and only if they admit the exact same conditionally
   convergent scalar sequences `a : J → ℝ`.
3. **`HoldsCRC` (Definition 3.1), `HoldsCRCPlus` (Definition 3.5), and `HoldsRCRCQPlus`
   (Definition 6.1)**:
   finite-rank equivalence (`holdsCRC_iff_constant_finrank_of_finite`, Remark 3.2), finite
   automaticity (`holdsCRCPlus_iff_holdsCRC_of_finite`, Remark 3.6 & Remark 6.3), equality-only
   equivalence (`holdsRCRCQPlus_empty_right_iff`, Remark 6.1), Hilbert-space simplification
   (`holdsRCRCQPlus_of_hilbert`, Remark 6.2), and the sharp reflexive Banach space theorem when the
   joint kernel is complemented (`holdsRCRCQPlus_of_reflexive_isCompl`).

## Main declarations

- `Papers.«arxiv-2112.07460».HasSubsetDualSection`,
  `Papers.«arxiv-2112.07460».hasSubsetDualSection_of_finiteDimensional`,
  `Papers.«arxiv-2112.07460».hasSubsetDualSection_of_hilbert`,
  `Papers.«arxiv-2112.07460».hasSubsetDualSection_of_reflexive_isCompl`
- `Papers.«arxiv-2112.07460».subset_basis_equiv_iff_condSummable`
- `Papers.«arxiv-2112.07460».HoldsCRC`,
  `Papers.«arxiv-2112.07460».holdsCRC_iff_constant_finrank_of_finite`
- `Papers.«arxiv-2112.07460».HoldsCRCPlus`,
  `Papers.«arxiv-2112.07460».holdsCRCPlus_iff_holdsCRC_of_finite`
- `Papers.«arxiv-2112.07460».HoldsRCRCQPlus`,
  `Papers.«arxiv-2112.07460».holdsRCRCQPlus_empty_right_iff`,
  `Papers.«arxiv-2112.07460».holdsRCRCQPlus_of_hilbert`,
  `Papers.«arxiv-2112.07460».holdsRCRCQPlus_of_reflexive_isCompl`

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- `\label{definition:crc}` (L943–964): `HoldsCRC`.
- Remark 3.2 (L1022–1031): `holdsCRC_iff_constant_finrank_of_finite`.
- Fact 3.1 (`\label{fact}`, L1041–1048): `subset_basis_equiv_iff_condSummable`.
- `\label{definition:crcplus}` (L1053–1082): `HasSubsetDualSection`, `HoldsCRCPlus`.
- Remark 3.6 & Remark 6.3 (L1086–1088, L2042): `holdsCRCPlus_iff_holdsCRC_of_finite`.
- `\label{rcrcq_condition}` (L1944–1974): `HoldsRCRCQPlus`.
- Remark 6.1 (L2006–2008): `holdsRCRCQPlus_empty_right_iff`.
- Remark 6.2 (L2011–2040): `holdsRCRCQPlus_of_hilbert`, `holdsRCRCQPlus_of_reflexive_isCompl`.

## Formalization notes

Remark 6.3 (L2011–2040) omits condition 6 (`Dg_i(x₀)* ∈ E`) on general reflexive Banach spaces `E`.
Condition 4 (shrinking + boundedly-complete) holds on every reflexive Banach space, and condition 6
holds automatically on Hilbert spaces (`holdsRCRCQPlus_of_hilbert`) or whenever `ker Dg_J(x₀)` is
complemented (`holdsRCRCQPlus_of_reflexive_isCompl`), whereas `Counterexamples.lean`
(`README.md#formalization-notes`
Item 2) exhibits a reflexive Banach space where `ker Dg_J(x₀)` is uncomplemented and condition 6
fails.
-/

@[expose] public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal NormedSpace.SeriesCoeffSpace Topology lp

/-! ### 1. Predual Section Condition (`HasSubsetDualSection`, Condition (C) / 6) -/

section PredualSection

/-- **Condition (C) / CRC+ Condition 6 (`Df_i(x₀)* ∈ E`, `\label{assumption:Cplus}`, L1079)**:
existence of a continuous linear section `ι : StrongDual ℝ X₁ →L[ℝ] E` realizing `X₁*` inside `E`
so that `(u : StrongDual ℝ E) (ι ψ) = ψ u` for all `ψ ∈ StrongDual ℝ X₁` and `u ∈ X₁`. -/
def HasSubsetDualSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X₁ : Submodule ℝ (StrongDual ℝ E)) : Prop :=
  ∃ ι : StrongDual ℝ X₁ →L[ℝ] E,
    ∀ (ψ : StrongDual ℝ X₁) (u : X₁), (u : StrongDual ℝ E) (ι ψ) = ψ u

theorem norm_le_of_dualSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X₁ : Submodule ℝ (StrongDual ℝ E)} {ι : StrongDual ℝ X₁ →L[ℝ] E}
    (hι : ∀ (ψ : StrongDual ℝ X₁) (u : X₁), (u : StrongDual ℝ E) (ι ψ) = ψ u)
    (ψ : StrongDual ℝ X₁) :
    ‖ψ‖ ≤ ‖ι ψ‖ :=
  ψ.opNorm_le_bound (norm_nonneg (ι ψ)) fun u ↦ by
    calc ‖ψ u‖ = ‖(u : StrongDual ℝ E) (ι ψ)‖ := by rw [hι ψ u]
      _ ≤ ‖(u : StrongDual ℝ E)‖ * ‖ι ψ‖ := (u : StrongDual ℝ E).le_opNorm (ι ψ)
      _ = ‖ι ψ‖ * ‖u‖ := mul_comm _ _

/-- Every real Hilbert space is reflexive (`Surjective (inclusionInDoubleDual ℝ H)`). -/
theorem hilbert_surjective_inclusionInDoubleDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let riesz := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H := Φ.comp riesz.toLinearIsometry.toContinuousLinearMap
  refine ⟨riesz.symm ψ, ?_⟩
  ext φ
  let y : H := riesz.symm φ
  have hy : riesz y = φ := riesz.apply_symm_apply φ
  rw [← hy, NormedSpace.dual_def, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  exact congrArg (fun f : StrongDual ℝ H ↦ f y) (riesz.apply_symm_apply ψ)

/-- Every finite-dimensional subspace `X₁ ≤ StrongDual ℝ E` admits a continuous linear predual
section `StrongDual ℝ X₁ →L[ℝ] E` (Remark 3.6(6)). -/
theorem hasSubsetDualSection_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (X₁ : Submodule ℝ (StrongDual ℝ E)) [FiniteDimensional ℝ X₁] :
    HasSubsetDualSection X₁ := by
  let res : E →ₗ[ℝ] StrongDual ℝ X₁ :=
    { toFun := fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).comp X₁.subtypeL
      map_add' := fun _ _ ↦ by ext u; simp
      map_smul' := fun _ _ ↦ by ext u; simp }
  let R := LinearMap.range res
  have hsurj : R = ⊤ := by
    obtain ⟨K, hRK⟩ := R.exists_isCompl
    have hK0 : K = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro ψ hψK
      by_contra hψ_ne
      obtain ⟨f, _, hf_eq⟩ := exists_dual_vector ℝ ψ (norm_ne_zero_iff.mpr hψ_ne)
      let P : StrongDual ℝ X₁ →ₗ[ℝ] StrongDual ℝ X₁ :=
        K.subtype.comp (K.projectionOnto R hRK.symm)
      let Φ : StrongDual ℝ (StrongDual ℝ X₁) :=
        (f.toLinearMap.comp P).toContinuousLinearMap
      obtain ⟨u, hu⟩ := TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional Φ
      have hu0 : u = 0 := Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
        have hx := congrArg (fun Ψ ↦ Ψ (res x)) hu
        have hP0 : P (res x) = 0 := by
          have hr : K.projectionOnto R hRK.symm (res x) = 0 :=
            (Submodule.projectionOnto_apply_eq_zero_iff hRK.symm).mpr
              (LinearMap.mem_range_self res x)
          simpa [P] using congrArg Subtype.val hr
        change (u : StrongDual ℝ E) x = f (P (res x)) at hx
        rw [hP0, map_zero] at hx
        exact hx
      have hψ0 := congrArg (fun Ψ ↦ Ψ ψ) hu
      have hPψ : P ψ = ψ := by
        have hk := Submodule.projectionOnto_apply_of_mem_left hRK.symm hψK
        simpa [P] using congrArg Subtype.val hk
      have hnorm0 : ‖ψ‖ = 0 := by
        have h1 : (0 : ℝ) = f ψ := by simpa [hu0, Φ, hPψ] using hψ0
        exact hf_eq.symm.trans h1.symm
      exact (norm_ne_zero_iff.mpr hψ_ne) hnorm0
    rw [hK0] at hRK
    simpa using hRK.sup_eq_top
  obtain ⟨s, hs⟩ := res.exists_rightInverse_of_surjective hsurj
  refine ⟨s.toContinuousLinearMap, fun ψ u ↦ ?_⟩
  have h1 := congrArg (fun f : StrongDual ℝ X₁ ↦ f u) (LinearMap.ext_iff.mp hs ψ)
  simpa [res] using h1

/-- Every closed subspace `X₁ ≤ StrongDual ℝ H` of a real Hilbert space `H` admits a continuous
linear predual section `StrongDual ℝ X₁ →L[ℝ] H` via Riesz representation. -/
theorem hasSubsetDualSection_of_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (X₁ : Submodule ℝ (StrongDual ℝ H))
    (hX₁ : IsClosed (X₁ : Set (StrongDual ℝ H))) :
    HasSubsetDualSection X₁ := by
  let _ : CompleteSpace X₁ := hX₁.completeSpace_coe
  let rieszH := InnerProductSpace.toDual ℝ H
  let M : Submodule ℝ H := X₁.comap rieszH.toLinearEquiv.toLinearMap
  have hM_closed : IsClosed (M : Set H) := hX₁.preimage rieszH.continuous
  let _ : CompleteSpace M := hM_closed.completeSpace_coe
  let eMX : M ≃ₗᵢ[ℝ] X₁ :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap :=
          { toFun := fun m ↦ ⟨rieszH m.1, m.2⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add rieszH _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul rieszH _ _) }
        norm_map' := fun m ↦ rieszH.norm_map m.1 }
      (fun u ↦ ⟨⟨rieszH.symm u.1, by simp [M, u.2]⟩, Subtype.ext (rieszH.apply_symm_apply u.1)⟩)
  let rieszM := InnerProductSpace.toDual ℝ M
  let ιM : StrongDual ℝ X₁ →L[ℝ] M :=
    rieszM.symm.toLinearIsometry.toContinuousLinearMap.comp
      (ContinuousLinearMap.precomp ℝ eMX.toLinearIsometry.toContinuousLinearMap)
  refine ⟨M.subtypeL.comp ιM, fun ψ u ↦ ?_⟩
  let m : M := eMX.symm u
  have hm : rieszH m.1 = u.1 := congrArg Subtype.val (eMX.apply_symm_apply u)
  change (u : StrongDual ℝ H) (ιM ψ).1 = ψ u
  rw [← hm, InnerProductSpace.toDual_apply_apply]
  have hM : ⟪m, ιM ψ⟫_ℝ = (ψ.comp eMX.toLinearIsometry.toContinuousLinearMap) m := by
    rw [real_inner_comm]
    exact congrArg (fun f : StrongDual ℝ M ↦ f m)
      (rieszM.apply_symm_apply (ψ.comp eMX.toLinearIsometry.toContinuousLinearMap))
  simpa [Submodule.coe_inner, m, eMX.apply_symm_apply u] using hM

/-- On a reflexive Banach space `E`, if the preannihilator `E₂ = {v : E | ∀ u ∈ X₁, u v = 0}` of
`X₁ ≤ StrongDual ℝ E` admits a closed algebraic complement `E₁` (`IsCompl E₁ E₂`), then
`HasSubsetDualSection X₁` holds (repaired Corollary 4.3 & Remark 6.2; see
`README.md#formalization-notes` Item 2). -/
theorem hasSubsetDualSection_of_reflexive_isCompl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (X₁ : Submodule ℝ (StrongDual ℝ E))
    {E₁ E₂ : Submodule ℝ E} (hE₁ : IsClosed (E₁ : Set E))
    (hE₂ : E₂ = ⨅ u : X₁, LinearMap.ker (u : StrongDual ℝ E).toLinearMap)
    (hCompl : IsCompl E₁ E₂) :
    HasSubsetDualSection X₁ := by
  let _ : CompleteSpace E₁ := hE₁.completeSpace_coe
  let resE : E →L[ℝ] StrongDual ℝ X₁ :=
    (ContinuousLinearMap.precomp ℝ X₁.subtypeL).comp (NormedSpace.inclusionInDoubleDual ℝ E)
  let res : E₁ →L[ℝ] StrongDual ℝ X₁ := resE.comp E₁.subtypeL
  have hbij_ker : LinearMap.ker res.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr fun e₁ e₂ h ↦ by
    apply Subtype.ext
    have hdiff : (e₁ - e₂ : E₁).1 ∈ E₁ ⊓ E₂ := by
      refine ⟨(e₁ - e₂).2, ?_⟩
      rw [hE₂]
      exact Submodule.mem_iInf _ |>.mpr fun u ↦ by
        have hu := congrArg (fun f : StrongDual ℝ X₁ ↦ f u) (sub_eq_zero.mpr h)
        simpa [res, resE, NormedSpace.dual_def, sub_eq_zero] using hu
    rw [hCompl.inf_eq_bot, Submodule.mem_bot ℝ] at hdiff
    exact sub_eq_zero.mp hdiff
  have hbij_range : LinearMap.range res.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr fun ψ ↦ by
    obtain ⟨Φ, rfl⟩ := X₁.surjective_precomp_subtypeL ψ
    obtain ⟨x, hx⟩ := hRefl Φ
    have hx_top : x ∈ E₁ ⊔ E₂ := by rw [hCompl.sup_eq_top]; trivial
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Submodule.mem_sup.mp hx_top
    refine ⟨⟨e₁, he₁⟩, ?_⟩
    ext u
    have he₂0 : (u : StrongDual ℝ E) e₂ = 0 := by
      rw [hE₂] at he₂
      exact (Submodule.mem_iInf _).mp he₂ u
    have hx_app := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ E) ↦ Ψ u.1) hx
    simpa [res, resE, NormedSpace.dual_def, map_add, he₂0] using hx_app
  let ev := ContinuousLinearEquiv.ofBijective res hbij_ker hbij_range
  refine ⟨E₁.subtypeL.comp ev.symm.toContinuousLinearMap, fun ψ u ↦ ?_⟩
  exact congrArg (fun f : StrongDual ℝ X₁ ↦ f u) (ev.apply_symm_apply ψ)

end PredualSection

/-! ### 2. Constant Rank Condition (`CRC`), `CRC+`, and `RCRCQ+` (§3 & §6) -/

section ConstantRankConditions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasSum_zeroExtend_kronecker {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    {J : Set ℕ} [DecidableEq J] (w : ℕ → Z') (i : J) :
    HasSum (fun n ↦ zeroExtend J (fun j : J ↦ if j = i then (1 : ℝ) else 0) n • w n) (w i.1)
      (SummationFilter.conditional ℕ) := by
  have heq : (fun n ↦ zeroExtend J (fun j : J ↦ if j = i then (1 : ℝ) else 0) n • w n) =
      Pi.single i.1 (w i.1) := by
    ext n
    by_cases hn : n = i.1
    · subst hn; simp [i.2]
    · by_cases hnJ : n ∈ J
      · have hne : (⟨n, hnJ⟩ : J) ≠ i := fun h ↦ hn (congrArg Subtype.val h)
        simp [hnJ, hne, Pi.single_eq_of_ne hn]
      · simp [hnJ, Pi.single_eq_of_ne hn]
  rw [heq]
  exact (hasSum_pi_single i.1 (w i.1)).mono_left SummationFilter.le_atTop

/-- **Fact 3.1 (`\label{fact}`, Albiac–Kalton Theorem 1.3.2 on subsets, L1041–1048)**:
two subset bases `(u_i)_{i ∈ J}` of `W₁ ≤ X` and `(v_i)_{i ∈ J}` of `W₂ ≤ Y` in real Banach spaces
are equivalent via a topological isomorphism `T : W₁ ≃L[ℝ] W₂` sending `u_i ↦ v_i` if and only if
they have the exact same conditionally convergent coefficient sequences `a : J → ℝ`. -/
theorem subset_basis_equiv_iff_condSummable {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {u : ℕ → X} {v : ℕ → Y} {J : Set ℕ} {W₁ : Submodule ℝ X} {W₂ : Submodule ℝ Y}
    (hB₁ : IsSubsetBasis u J W₁) (hW₁ : IsClosed (W₁ : Set X))
    (hB₂ : IsSubsetBasis v J W₂) (hW₂ : IsClosed (W₂ : Set Y)) :
    (∃ T : W₁ ≃L[ℝ] W₂, ∀ i : J, (T ⟨u i.1, hB₁.mem_submodule i.2⟩ : Y) = v i.1) ↔
      ∀ a : J → ℝ,
        (∃ x : W₁, HasSum (fun n ↦ zeroExtend J a n • u n) (x : X)
          (SummationFilter.conditional ℕ)) ↔
        (∃ y : W₂, HasSum (fun n ↦ zeroExtend J a n • v n) (y : Y)
          (SummationFilter.conditional ℕ)) := by
  let _ : CompleteSpace W₁ := hW₁.completeSpace_coe
  let _ : CompleteSpace W₂ := hW₂.completeSpace_coe
  constructor
  · rintro ⟨T, hT⟩ a
    let uTerm : ℕ → W₁ := fun n ↦ ⟨zeroExtend J a n • u n, by
      by_cases hn : n ∈ J
      · exact Submodule.smul_mem _ _ (hB₁.mem_submodule hn)
      · simp [hn]⟩
    let vTerm : ℕ → W₂ := fun n ↦ ⟨zeroExtend J a n • v n, by
      by_cases hn : n ∈ J
      · exact Submodule.smul_mem _ _ (hB₂.mem_submodule hn)
      · simp [hn]⟩
    have hTu : ∀ n : ℕ, T (uTerm n) = vTerm n := fun n ↦ by
      apply Subtype.ext
      by_cases hn : n ∈ J
      · have hsmul : uTerm n = a ⟨n, hn⟩ • (⟨u n, hB₁.mem_submodule hn⟩ : W₁) :=
          Subtype.ext (by simp [uTerm, hn])
        rw [hsmul, map_smul]; simp [vTerm, hn, hT ⟨n, hn⟩]
      · have h0 : uTerm n = 0 := Subtype.ext (by simp [uTerm, hn])
        rw [h0, map_zero]; simp [vTerm, hn]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨T x, ?_⟩
      simp only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
        Function.comp_def] at hx ⊢
      have hxW : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, uTerm n) atTop (𝓝 x) :=
        tendsto_subtype_rng.mpr (hx.congr fun N ↦ by simp [uTerm])
      refine (tendsto_subtype_rng.mp ((T.continuous.tendsto x).comp hxW)).congr fun N ↦ ?_
      simp only [Function.comp_def, map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun n _ ↦ congrArg Subtype.val (hTu n)
    · rintro ⟨y, hy⟩
      refine ⟨T.symm y, ?_⟩
      simp only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
        Function.comp_def] at hy ⊢
      have hyW : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, vTerm n) atTop (𝓝 y) :=
        tendsto_subtype_rng.mpr (hy.congr fun N ↦ by simp [vTerm])
      refine (tendsto_subtype_rng.mp ((T.symm.continuous.tendsto y).comp hyW)).congr fun N ↦ ?_
      simp only [Function.comp_def, map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsymm := T.symm_apply_apply (uTerm n)
      rw [hTu n] at hsymm
      exact congrArg Subtype.val hsymm
  · intro hiff
    by_cases hne : J.Nonempty
    · obtain ⟨i₀⟩ := hne.to_subtype
      let _ : Fact (∀ n, hB₁.modSeq i₀ n ≠ 0) := ⟨hB₁.modSeq_ne_zero i₀⟩
      let _ : Fact (∀ n, hB₂.modSeq i₀ n ≠ 0) := ⟨hB₂.modSeq_ne_zero i₀⟩
      let e₁ := hB₁.equivSubsetCoeff hW₁ i₀
      let e₂ := hB₂.equivSubsetCoeff hW₂ i₀
      have hiff' : ∀ a : J → ℝ,
          (∃ x : W₁, HasSum (fun n ↦ zeroExtend J a n • hB₁.modSeq i₀ n) x
            (SummationFilter.conditional ℕ)) ↔
          (∃ y : W₂, HasSum (fun n ↦ zeroExtend J a n • hB₂.modSeq i₀ n) y
            (SummationFilter.conditional ℕ)) := fun a ↦ by
        simp only [hB₁.hasSum_modSeq_iff i₀, hB₂.hasSum_modSeq_iff i₀]
        exact hiff a
      let Slin : SubsetSeriesCoeffSpace (hB₁.modSeq i₀) J →ₗ[ℝ]
          SubsetSeriesCoeffSpace (hB₂.modSeq i₀) J :=
        { toFun := fun c ↦ ⟨c, (hiff' c).mp c.summable_cond⟩
          map_add' := fun _ _ ↦ by ext j; rfl
          map_smul' := fun _ _ ↦ by ext j; rfl }
      have hcont : Continuous Slin :=
        Slin.continuous_of_seq_closed_graph fun seq c d hc hd ↦ by
          ext j
          have h1 :=
            ((SubsetSeriesCoeffSpace.evalCLM (hB₁.modSeq i₀) J j).continuous.tendsto c).comp hc
          have h2 :=
            ((SubsetSeriesCoeffSpace.evalCLM (hB₂.modSeq i₀) J j).continuous.tendsto d).comp hd
          exact tendsto_nhds_unique h2 h1
      let Sclm : SubsetSeriesCoeffSpace (hB₁.modSeq i₀) J →L[ℝ]
          SubsetSeriesCoeffSpace (hB₂.modSeq i₀) J := ⟨Slin, hcont⟩
      let Se : SubsetSeriesCoeffSpace (hB₁.modSeq i₀) J ≃L[ℝ]
          SubsetSeriesCoeffSpace (hB₂.modSeq i₀) J :=
        ContinuousLinearEquiv.ofBijective Sclm
          (LinearMap.ker_eq_bot.mpr fun c₁ c₂ h ↦ by
            ext j
            exact congrArg (fun d : SubsetSeriesCoeffSpace (hB₂.modSeq i₀) J ↦ (d : J → ℝ) j) h)
          (LinearMap.range_eq_top.mpr fun d ↦
            ⟨⟨d, (hiff' d).mpr d.summable_cond⟩, by ext j; rfl⟩)
      refine ⟨(e₁.symm.trans Se).trans e₂, fun i ↦ ?_⟩
      classical
      let δ : J → ℝ := fun j ↦ if j = i then 1 else 0
      have hδ₁ : HasSum (fun n ↦ zeroExtend J δ n • u n) (u i.1) (SummationFilter.conditional ℕ) :=
        hasSum_zeroExtend_kronecker u i
      have hδ₂ : HasSum (fun n ↦ zeroExtend J δ n • v n) (v i.1) (SummationFilter.conditional ℕ) :=
        hasSum_zeroExtend_kronecker v i
      have h1 : e₁.symm ⟨u i.1, hB₁.mem_submodule i.2⟩ =
          ⟨δ, ⟨⟨u i.1, hB₁.mem_submodule i.2⟩, (hB₁.hasSum_modSeq_iff i₀ δ _).mpr hδ₁⟩⟩ := by
        ext j
        have hw := SubsetSeriesCoeffSpace.hasSum_sumCLM (e₁.symm ⟨u i.1, hB₁.mem_submodule i.2⟩)
        rw [show SubsetSeriesCoeffSpace.sumCLM (e₁.symm ⟨u i.1, hB₁.mem_submodule i.2⟩) =
            ⟨u i.1, hB₁.mem_submodule i.2⟩ from e₁.apply_symm_apply _] at hw
        have hwZ := (hB₁.hasSum_modSeq_iff i₀ _ _).mp hw
        obtain ⟨_, _, huniq⟩ := hB₁.2 ⟨u i.1, hB₁.mem_submodule i.2⟩
        exact congrFun (huniq _ hwZ |>.trans (huniq δ hδ₁).symm) j
      change (e₂ (Se (e₁.symm ⟨u i.1, hB₁.mem_submodule i.2⟩)) : Y) = v i.1
      rw [h1]
      let c₂ : SubsetSeriesCoeffSpace (hB₂.modSeq i₀) J :=
        ⟨δ, ⟨⟨v i.1, hB₂.mem_submodule i.2⟩, (hB₂.hasSum_modSeq_iff i₀ δ _).mpr hδ₂⟩⟩
      have hSe : Se ⟨δ, ⟨⟨u i.1, hB₁.mem_submodule i.2⟩,
          (hB₁.hasSum_modSeq_iff i₀ δ _).mpr hδ₁⟩⟩ = c₂ := by ext j; rfl
      rw [hSe]
      exact ((hB₂.hasSum_modSeq_iff i₀ c₂ (e₂ c₂)).mp
        (SubsetSeriesCoeffSpace.hasSum_sumCLM c₂)).unique hδ₂
    · have hJ0 : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hJ0
      have hW₁0 : W₁ = ⊥ := isSubsetBasis_empty_iff.mp hB₁
      have hW₂0 : W₂ = ⊥ := isSubsetBasis_empty_iff.mp hB₂
      subst hW₁0 hW₂0
      exact ⟨ContinuousLinearEquiv.ofBijective (0 : (⊥ : Submodule ℝ X) →L[ℝ] (⊥ : Submodule ℝ Y))
          (LinearMap.ker_eq_bot.mpr fun a b _ ↦ Subsingleton.elim a b)
          (LinearMap.range_eq_top.mpr fun _ ↦ ⟨0, Subsingleton.elim _ _⟩),
        fun i ↦ False.elim i.2⟩

/-- **Constant Rank Condition (`CRC`, Definition 3.1, `\label{definition:crc}`, L943–964)**:
for `(g_i)_{i ∈ J₁}` at `x₀ ∈ E` with neighborhood `V` and subset `J₂ ⊆ J₁`:
1. `(Dg_i(x))_{i ∈ J₂}` forms a subset Schauder basis of `spanc{Dg_i(x) | i ∈ J₁}` for all `x ∈ V`;
2. for all `x ∈ V`, there exists a topological isomorphism
   `z_x : spanc{Dg_i(x) | i ∈ J₂} ≃L[ℝ] spanc{Dg_i(x₀) | i ∈ J₂}` sending `Dg_i(x) ↦ Dg_i(x₀)`
   for every `i ∈ J₂`. -/
def HoldsCRC (g : ℕ → E → ℝ) (J₁ : Set ℕ) (x₀ : E) (V : Set E) (J₂ : Set ℕ) : Prop :=
  V ∈ 𝓝 x₀ ∧ J₂ ⊆ J₁ ∧
  (∀ x ∈ V, IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x) J₂
    (closedFamilySpan (fun i ↦ fderiv ℝ (g i) x) J₁)) ∧
  (∀ x ∈ V, ∃ z_x :
      closedFamilySpan (fun i ↦ fderiv ℝ (g i) x) J₂ ≃L[ℝ]
        closedFamilySpan (fun i ↦ fderiv ℝ (g i) x₀) J₂,
      ∀ i : J₂, (z_x ⟨fderiv ℝ (g i.1) x, mem_closedFamilySpan_of_mem _ i.2⟩ : StrongDual ℝ E) =
        fderiv ℝ (g i.1) x₀)

/-- **Remark 3.2 (L1022–1031)**: when `J₁ ⊆ ℕ` is finite and each `Dg_i` (`i ∈ J₁`) is continuous
at `x₀`, existence of `V ∈ 𝓝 x₀` and `J₂ ⊆ J₁` satisfying `HoldsCRC g J₁ x₀ V J₂` is equivalent to
local constancy of `Module.finrank ℝ (span {Dg_i(x) | i ∈ J₁})`. -/
theorem holdsCRC_iff_constant_finrank_of_finite {g : ℕ → E → ℝ} {J₁ : Set ℕ}
    (hJ₁ : J₁.Finite) {x₀ : E} (hcont : ∀ i ∈ J₁, ContinuousAt (fderiv ℝ (g i)) x₀) :
    (∃ V J₂, HoldsCRC g J₁ x₀ V J₂) ↔
      ∃ V ∈ 𝓝 x₀, ∀ x ∈ V,
        Module.finrank ℝ (Submodule.span ℝ ((fun i ↦ fderiv ℝ (g i) x) '' J₁)) =
          Module.finrank ℝ (Submodule.span ℝ ((fun i ↦ fderiv ℝ (g i) x₀) '' J₁)) := by
  have hspan_eq : ∀ (x : E) (J : Set ℕ), J.Finite →
      closedFamilySpan (fun i ↦ fderiv ℝ (g i) x) J =
        Submodule.span ℝ ((fun i ↦ fderiv ℝ (g i) x) '' J) := fun x J hJ ↦ by
    let S := Submodule.span ℝ ((fun i ↦ fderiv ℝ (g i) x) '' J)
    have _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (hJ.image _)
    exact S.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
  constructor
  · rintro ⟨V, J₂, hV, hJ₂J₁, hB, -⟩
    have hJ₂ : J₂.Finite := hJ₁.subset hJ₂J₁
    let _ : Fintype J₂ := hJ₂.fintype
    refine ⟨V, hV, fun x hx ↦ ?_⟩
    have hx₀ : x₀ ∈ V := mem_of_mem_nhds hV
    rw [← hspan_eq x J₁ hJ₁, ← hspan_eq x₀ J₁ hJ₁,
      Module.finrank_eq_card_basis ((hB x hx).toModuleBasis hJ₂),
      Module.finrank_eq_card_basis ((hB x₀ hx₀).toModuleBasis hJ₂)]
  · rintro ⟨V₀, hV₀, hrank⟩
    let w₀ : ℕ → StrongDual ℝ E := fun i ↦ fderiv ℝ (g i) x₀
    let S₀ := Submodule.span ℝ (w₀ '' J₁)
    obtain ⟨T, hT_sub, hT_span, hT_lin⟩ := exists_linearIndependent ℝ (w₀ '' J₁)
    have hex_idx : ∀ φ : T, ∃ i ∈ J₁, w₀ i = φ.1 := fun φ ↦ hT_sub φ.2
    choose idx hidx_mem hidx_eq using hex_idx
    let J₂ : Set ℕ := range idx
    have hJ₂J₁ : J₂ ⊆ J₁ := by rintro _ ⟨φ, rfl⟩; exact hidx_mem φ
    have hJ₂ : J₂.Finite := hJ₁.subset hJ₂J₁
    let _ : Fintype J₂ := hJ₂.fintype
    have hinj_idx : Injective idx := fun φ₁ φ₂ h ↦ Subtype.ext (by
      rw [← hidx_eq φ₁, ← hidx_eq φ₂, h])
    have hlin₀ : LinearIndependent ℝ (fun j : J₂ ↦ (⟨w₀ j.1, Submodule.subset_span
        ⟨j.1, hJ₂J₁ j.2, rfl⟩⟩ : S₀)) := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have haZ : ∑ j : J₂, a j • w₀ j.1 = 0 := by simpa using congrArg Subtype.val ha
      let eTJ : T ≃ J₂ := Equiv.ofBijective (fun φ ↦ ⟨idx φ, mem_range_self φ⟩)
        ⟨fun φ₁ φ₂ h ↦ hinj_idx (congrArg Subtype.val h), fun j ↦ by
          obtain ⟨φ, hφ⟩ := j.2; exact ⟨φ, Subtype.ext hφ⟩⟩
      let _ : Fintype T := Fintype.ofEquiv J₂ eTJ.symm
      have hsumT : ∑ φ : T, a (eTJ φ) • (φ : StrongDual ℝ E) = 0 := by
        rw [← eTJ.sum_comp (fun j : J₂ ↦ a j • w₀ j.1)] at haZ
        refine (Finset.sum_congr rfl fun φ _ ↦ ?_).symm.trans haZ
        change a (eTJ φ) • w₀ (idx φ) = a (eTJ φ) • (φ : StrongDual ℝ E)
        rw [hidx_eq φ]
      have h0T := Fintype.linearIndependent_iff.mp hT_lin (fun φ ↦ a (eTJ φ)) hsumT
      exact fun j ↦ by simpa using h0T (eTJ.symm j)
    have hspan₀ : ⊤ ≤ Submodule.span ℝ (range fun j : J₂ ↦ (⟨w₀ j.1, Submodule.subset_span
        ⟨j.1, hJ₂J₁ j.2, rfl⟩⟩ : S₀)) := by
      intro z _
      have hzZ : (z : StrongDual ℝ E) ∈ Submodule.span ℝ T := hT_span.symm ▸ z.2
      have hsub_span : Submodule.span ℝ T ≤ Submodule.span ℝ (w₀ '' J₂) := by
        rw [Submodule.span_le]; intro φ hφ
        have hφ_eq : w₀ (idx ⟨φ, hφ⟩) = φ := hidx_eq ⟨φ, hφ⟩
        rw [← hφ_eq]
        exact Submodule.subset_span ⟨idx ⟨φ, hφ⟩, mem_range_self _, rfl⟩
      have hmap : Submodule.map S₀.subtype
          (Submodule.span ℝ (range fun j : J₂ ↦ (⟨w₀ j.1, Submodule.subset_span
            ⟨j.1, hJ₂J₁ j.2, rfl⟩⟩ : S₀))) = Submodule.span ℝ (w₀ '' J₂) := by
        rw [Submodule.map_span, ← image_univ, image_image]; congr 1; ext φ; simp
      have hzJ₂ : (z : StrongDual ℝ E) ∈ Submodule.map S₀.subtype
          (Submodule.span ℝ (range fun j : J₂ ↦ (⟨w₀ j.1, Submodule.subset_span
            ⟨j.1, hJ₂J₁ j.2, rfl⟩⟩ : S₀))) := by
        rw [hmap]; exact hsub_span hzZ
      obtain ⟨z', hz', heq⟩ := hzJ₂
      exact Subtype.ext heq ▸ hz'
    let B₀ : Module.Basis J₂ ℝ S₀ := Module.Basis.mk hlin₀ hspan₀
    have _ : FiniteDimensional ℝ S₀ := Module.Finite.of_basis B₀
    obtain ⟨ι, hι⟩ := hasSubsetDualSection_of_finiteDimensional S₀
    let eVec : J₂ → E := fun j ↦ ι (B₀.coord j).toContinuousLinearMap
    have heVec : ∀ i j : J₂, w₀ i.1 (eVec j) = if i = j then 1 else 0 := fun i j ↦ by
      have h1 := hι (B₀.coord j).toContinuousLinearMap ⟨w₀ i.1, Submodule.subset_span
        ⟨i.1, hJ₂J₁ i.2, rfl⟩⟩
      change w₀ i.1 (eVec j) = B₀.coord j ⟨w₀ i.1, _⟩ at h1
      have hBi : (⟨w₀ i.1, Submodule.subset_span ⟨i.1, hJ₂J₁ i.2, rfl⟩⟩ : S₀) = B₀ i := by
        simp [B₀]
      classical
      rw [h1, hBi, B₀.coord_apply, B₀.repr_self, Finsupp.single_apply, eq_comm]
    classical
    let mat : E → Matrix J₂ J₂ ℝ := fun x i j ↦ fderiv ℝ (g i.1) x (eVec j)
    have hmat₀ : mat x₀ = 1 := by ext i j; simp [mat, w₀, heVec i j, Matrix.one_apply]
    have hentry_cont : ∀ i j : J₂, ContinuousAt (fun x ↦ mat x i j) x₀ := fun i j ↦
      ((ContinuousLinearMap.apply ℝ ℝ (eVec j)).continuous.tendsto _).comp
        (hcont i.1 (hJ₂J₁ i.2))
    have hdet_cont : ContinuousAt (fun x ↦ (mat x).det) x₀ := by
      have hsum_cont : ∀ (S : Finset (Equiv.Perm J₂)),
          ContinuousAt (fun x ↦ ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i : J₂, mat x (σ i) i) x₀ := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | @insert σ S hσ ih =>
          have hprod_cont : ∀ (T' : Finset J₂),
              ContinuousAt (fun x ↦ ∏ i ∈ T', mat x (σ i) i) x₀ := by
            intro T'
            induction T' using Finset.induction_on with
            | empty => simpa using continuousAt_const
            | @insert i T' hi ihp =>
              exact ((hentry_cont (σ i) i).mul ihp).congr
                (Eventually.of_forall fun x ↦ by
                  change mat x (σ i) i * ∏ j ∈ T', mat x (σ j) j =
                    ∏ j ∈ insert i T', mat x (σ j) j
                  rw [Finset.prod_insert hi])
          exact (((hprod_cont Finset.univ).const_smul (Equiv.Perm.sign σ)).add ih).congr
            (Eventually.of_forall fun x ↦ by
              change Equiv.Perm.sign σ • (∏ i : J₂, mat x (σ i) i) +
                ∑ τ ∈ S, Equiv.Perm.sign τ • ∏ i : J₂, mat x (τ i) i =
                ∑ τ ∈ insert σ S, Equiv.Perm.sign τ • ∏ i : J₂, mat x (τ i) i
              rw [Finset.sum_insert hσ])
      exact (hsum_cont Finset.univ).congr
        (Eventually.of_forall fun x ↦ (Matrix.det_apply (mat x)).symm)
    have hdet₀ : (mat x₀).det = 1 := by rw [hmat₀, Matrix.det_one]
    let V := V₀ ∩ {x : E | (mat x).det ≠ 0}
    have hV : V ∈ 𝓝 x₀ :=
      inter_mem hV₀ (hdet_cont.eventually_ne (by rw [hdet₀]; exact one_ne_zero))
    refine ⟨V, J₂, hV, hJ₂J₁, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · let Cx := closedFamilySpan (fun i ↦ fderiv ℝ (g i) x) J₁
      have _ : FiniteDimensional ℝ Cx := by
        change FiniteDimensional ℝ (closedFamilySpan (fun i ↦ fderiv ℝ (g i) x) J₁)
        rw [hspan_eq x J₁ hJ₁]; exact FiniteDimensional.span_of_finite ℝ (hJ₁.image _)
      let vx : J₂ → Cx := fun i ↦ ⟨fderiv ℝ (g i.1) x, mem_closedFamilySpan_of_mem _ (hJ₂J₁ i.2)⟩
      have hlin_x : LinearIndependent ℝ vx := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have haZ : ∑ i : J₂, a i • fderiv ℝ (g i.1) x = 0 := by
          simpa [vx] using congrArg Subtype.val ha
        have hmul : (mat x).transpose.mulVec a = 0 := by
          ext j
          have hj := congrArg (fun φ : StrongDual ℝ E ↦ φ (eVec j)) haZ
          change ∑ i : J₂, fderiv ℝ (g i.1) x (eVec j) * a i = 0
          simpa [mul_comm] using hj
        have hdetT : (mat x).transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hx.2
        exact fun i ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul) i
      have hspan_x : ⊤ ≤ Submodule.span ℝ (range vx) := by
        have hcard : Module.finrank ℝ (Submodule.span ℝ (range vx)) = Module.finrank ℝ Cx := by
          rw [finrank_span_eq_card hlin_x]
          change _ = Module.finrank ℝ (closedFamilySpan (fun i ↦ fderiv ℝ (g i) x) J₁)
          rw [hspan_eq x J₁ hJ₁, hrank x hx.1, Module.finrank_eq_card_basis B₀]
        rw [Submodule.eq_top_of_finrank_eq hcard]
      let Bx : Module.Basis J₂ ℝ Cx := Module.Basis.mk hlin_x hspan_x
      exact isSubsetBasis_of_moduleBasis hJ₂
        (fun i hi ↦ mem_closedFamilySpan_of_mem _ (hJ₂J₁ hi)) Bx (fun i ↦ by simp [Bx, vx])
    · let Cx := closedFamilySpan (fun i ↦ fderiv ℝ (g i) x) J₂
      let Cx₀ := closedFamilySpan w₀ J₂
      have hspan_sub : ∀ (w : ℕ → StrongDual ℝ E),
          closedFamilySpan w J₂ = Submodule.span ℝ (w '' J₂) →
          ⊤ ≤ Submodule.span ℝ (range fun i : J₂ ↦ (⟨w i.1,
            mem_closedFamilySpan_of_mem w i.2⟩ : closedFamilySpan w J₂)) := by
        intro w hw z _
        have hmap : Submodule.map (closedFamilySpan w J₂).subtype
            (Submodule.span ℝ (range fun i : J₂ ↦ (⟨w i.1,
              mem_closedFamilySpan_of_mem w i.2⟩ : closedFamilySpan w J₂))) =
            Submodule.span ℝ (w '' J₂) := by
          rw [Submodule.map_span, ← image_univ, image_image]; congr 1; ext φ; simp
        have hz_mem : (z : StrongDual ℝ E) ∈ Submodule.map (closedFamilySpan w J₂).subtype
            (Submodule.span ℝ (range fun i : J₂ ↦ (⟨w i.1,
              mem_closedFamilySpan_of_mem w i.2⟩ : closedFamilySpan w J₂))) := by
          rw [hmap, ← hw]; exact z.2
        obtain ⟨z', hz', heq⟩ := hz_mem
        exact Subtype.ext heq ▸ hz'
      have hlin_x : LinearIndependent ℝ (fun i : J₂ ↦ (⟨fderiv ℝ (g i.1) x,
          mem_closedFamilySpan_of_mem _ i.2⟩ : Cx)) := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have haZ : ∑ i : J₂, a i • fderiv ℝ (g i.1) x = 0 := by simpa using congrArg Subtype.val ha
        have hmul : (mat x).transpose.mulVec a = 0 := by
          ext j
          have hj := congrArg (fun φ : StrongDual ℝ E ↦ φ (eVec j)) haZ
          change ∑ i : J₂, fderiv ℝ (g i.1) x (eVec j) * a i = 0
          simpa [mul_comm] using hj
        have hdetT : (mat x).transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hx.2
        exact fun i ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul) i
      let Bx : Module.Basis J₂ ℝ Cx :=
        Module.Basis.mk hlin_x (hspan_sub _ (hspan_eq x J₂ hJ₂))
      have hlin_x₀ : LinearIndependent ℝ (fun i : J₂ ↦ (⟨w₀ i.1,
          mem_closedFamilySpan_of_mem w₀ i.2⟩ : Cx₀)) := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have haZ : ∑ i : J₂, a i • w₀ i.1 = 0 := by simpa using congrArg Subtype.val ha
        intro j
        have hj := congrArg (fun φ : StrongDual ℝ E ↦ φ (eVec j)) haZ
        simpa [heVec, Finset.sum_ite_eq] using hj
      let Bx₀ : Module.Basis J₂ ℝ Cx₀ :=
        Module.Basis.mk hlin_x₀ (hspan_sub w₀ (hspan_eq x₀ J₂ hJ₂))
      have _ : FiniteDimensional ℝ Cx := Module.Finite.of_basis Bx
      have _ : FiniteDimensional ℝ Cx₀ := Module.Finite.of_basis Bx₀
      let eLin : Cx ≃ₗ[ℝ] Cx₀ := Bx.equiv Bx₀ (Equiv.refl J₂)
      refine ⟨eLin.toContinuousLinearEquiv, fun i ↦ ?_⟩
      have hBx : (⟨fderiv ℝ (g i.1) x, mem_closedFamilySpan_of_mem _ i.2⟩ : Cx) = Bx i := by
        simp [Bx]
      have hBx₀ : (⟨w₀ i.1, mem_closedFamilySpan_of_mem w₀ i.2⟩ : Cx₀) = Bx₀ i := by
        simp [Bx₀]
      change (eLin ⟨fderiv ℝ (g i.1) x, mem_closedFamilySpan_of_mem _ i.2⟩ : StrongDual ℝ E) =
        w₀ i.1
      rw [hBx, Module.Basis.equiv_apply, Equiv.refl_apply, ← hBx₀]

/-- **Constant Rank Condition Plus (`CRC+`, Definition 3.5, `\label{definition:crcplus}`,
L1053–1082)**:
`CRC` holds for `(g_i)_{i ∈ J₁}` at `x₀` with `V` and `J₂ ⊆ J₁`, and at `x₀` (`w₀_i := Dg_i(x₀)`,
`X₁ := spanc{w₀_i | i ∈ J₁}`):
3. `(Dg_i(x₀) e)_{i ∈ J₂}` lies in `Y(J₂)` (`SubsetSeriesCoeffSpace b J₂`) for all `e ∈ E` and its
   image `(Dg_i(x₀))_{i ∈ J₂}(E)` is closed in `Y(J₂)`;
4. `(Dg_i(x₀))_{i ∈ J₂}` is shrinking and boundedly-complete for `X₁`;
5. `(Dg_i(x₀))_{i ∈ J₂}` is Besselian for `X₁`;
6. `HasSubsetDualSection X₁` (`Dg_i(x₀)* ∈ E`, `i ∈ J₂`). -/
def HoldsCRCPlus (b : SchauderBasis ℝ F) (g : ℕ → E → ℝ) (J₁ : Set ℕ)
    (x₀ : E) (V : Set E) (J₂ : Set ℕ) : Prop :=
  let w₀ : ℕ → StrongDual ℝ E := fun i ↦ fderiv ℝ (g i) x₀
  let X₁ : Submodule ℝ (StrongDual ℝ E) := closedFamilySpan w₀ J₁
  let hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E)) := isClosed_closedFamilySpan w₀ J₁
  HoldsCRC g J₁ x₀ V J₂ ∧
  (∃ hmem : ∀ e : E, ∃ y : F,
      HasSum (fun n ↦ zeroExtend J₂ (fun i : J₂ ↦ w₀ i.1 e) n • b n) y
        (SummationFilter.conditional ℕ),
    IsClosed (range fun e : E ↦
      (⟨fun i : J₂ ↦ w₀ i.1 e, hmem e⟩ : SubsetSeriesCoeffSpace (b : ℕ → F) J₂))) ∧
  (∃ hB₀ : IsSubsetBasis w₀ J₂ X₁,
    IsSubsetShrinking hB₀ hX₁ ∧ IsSubsetBoundedlyComplete hB₀ hX₁ ∧ IsSubsetBesselian hB₀ hX₁) ∧
  HasSubsetDualSection X₁

/-- **Remark 3.6 & Remark 6.3 (L1086–1088, L2042)**:
when `J₁ ⊆ ℕ` is finite, conditions 3, 4, 5, and 6 of `CRC+` hold automatically, so `HoldsCRCPlus`
is equivalent to `HoldsCRC`. -/
theorem holdsCRCPlus_iff_holdsCRC_of_finite
    (b : SchauderBasis ℝ F) (g : ℕ → E → ℝ) {J₁ : Set ℕ} (hJ₁ : J₁.Finite) (x₀ : E) (V : Set E)
    (J₂ : Set ℕ) :
    HoldsCRCPlus b g J₁ x₀ V J₂ ↔ HoldsCRC g J₁ x₀ V J₂ := by
  refine ⟨fun h ↦ h.1, fun hCRC ↦ ?_⟩
  have ⟨hV, hJ₂J₁, hB, _⟩ := hCRC
  have hJ₂ : J₂.Finite := hJ₁.subset hJ₂J₁
  let _ : Fintype J₂ := hJ₂.fintype
  let w₀ : ℕ → StrongDual ℝ E := fun i ↦ fderiv ℝ (g i) x₀
  let X₁ := closedFamilySpan w₀ J₁
  let hX₁ := isClosed_closedFamilySpan w₀ J₁
  have hB₀ : IsSubsetBasis w₀ J₂ X₁ := hB x₀ (mem_of_mem_nhds hV)
  have _ : FiniteDimensional ℝ X₁ := hB₀.finiteDimensional_of_finite hJ₂
  have hmem : ∀ e : E, ∃ y : F,
      HasSum (fun n ↦ zeroExtend J₂ (fun i : J₂ ↦ w₀ i.1 e) n • b n) y
        (SummationFilter.conditional ℕ) := fun e ↦
    ⟨∑ i : J₂, w₀ i.1 e • b i.1,
      (hasSum_zeroExtend_of_finite (fun i : J₂ ↦ w₀ i.1 e) _).mpr rfl⟩
  let L : E →ₗ[ℝ] SubsetSeriesCoeffSpace (b : ℕ → F) J₂ :=
    { toFun := fun e ↦ ⟨fun i : J₂ ↦ w₀ i.1 e, hmem e⟩
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  have hclosed_range : IsClosed (range L) := by
    let evalPi : SubsetSeriesCoeffSpace (b : ℕ → F) J₂ →ₗ[ℝ] (J₂ → ℝ) :=
      { toFun := fun c i ↦ c i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Injective evalPi := fun c₁ c₂ h ↦ by ext i; exact congrFun h i
    have _ : FiniteDimensional ℝ (LinearMap.range L) :=
      FiniteDimensional.of_injective (evalPi.comp (LinearMap.range L).subtype)
        (hinj.comp Subtype.val_injective)
    exact (LinearMap.range L).isClosed_of_finiteDimensional
  exact ⟨hCRC, ⟨hmem, hclosed_range⟩,
    ⟨hB₀, hB₀.isSubsetShrinking_of_finite hX₁ hJ₂,
      hB₀.isSubsetBoundedlyComplete_of_finite hX₁ hJ₂,
      hB₀.isSubsetBesselian_of_finite hX₁ hJ₂⟩,
    hasSubsetDualSection_of_finiteDimensional X₁⟩

/-- **Relaxed Constant Rank Constraint Qualification Plus (`RCRCQ+`, Definition 6.1,
`\label{rcrcq_condition}`, L1944–1974)**:
there is a common neighborhood `V ∈ 𝓝 x₀` such that for every index set `J` with
`I₀ ⊆ J ⊆ I₀ ∪ I(x₀)`, there exists `J₂ ⊆ J` for which `HoldsCRCPlus b g J x₀ V J₂` holds. -/
def HoldsRCRCQPlus (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (g : ℕ → E → ℝ)
    (x₀ : E) (V : Set E) : Prop :=
  V ∈ 𝓝 x₀ ∧
  ∀ J : Set ℕ, I₀ ⊆ J → J ⊆ I₀ ∪ activeIndices I₁ g x₀ →
    ∃ J₂ : Set ℕ, HoldsCRCPlus b g J x₀ V J₂

/-- **Remark 6.1 (L2006–2008)**: when `I₁ = ∅` (equality constraints only), `RCRCQ+` at `x₀` with
neighborhood `V` is equivalent to `CRC+` for `(g_i)_{i ∈ I₀}` at `x₀` with neighborhood `V`. -/
theorem holdsRCRCQPlus_empty_right_iff (b : SchauderBasis ℝ F) (I₀ : Set ℕ)
    (g : ℕ → E → ℝ) (x₀ : E) (V : Set E) :
    HoldsRCRCQPlus b I₀ ∅ g x₀ V ↔ ∃ J₂ : Set ℕ, HoldsCRCPlus b g I₀ x₀ V J₂ := by
  constructor
  · intro ⟨_, hJ⟩
    exact hJ I₀ Subset.rfl (by simp)
  · rintro ⟨J₂, hCRC⟩
    refine ⟨hCRC.1.1, fun J hI₀J hJI₀ ↦ ?_⟩
    have hJ : J = I₀ := Subset.antisymm (by simpa using hJI₀) hI₀J
    subst hJ
    exact ⟨J₂, hCRC⟩

/-- **Remark 6.2 on Hilbert Spaces (L2011–2040; see `README.md#formalization-notes` Item 2)**:
when `E` is a real Hilbert space, conditions 4 (shrinking + boundedly-complete) and 6
(`HasSubsetDualSection`) of `RCRCQ+` hold automatically, so `RCRCQ+` reduces to `CRC` + closed
range in `Y(J₂)` + Besselianity. -/
theorem holdsRCRCQPlus_of_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (g : ℕ → H → ℝ) (x₀ : H)
    {V : Set H} (hV : V ∈ 𝓝 x₀)
    (hJ : ∀ J : Set ℕ, I₀ ⊆ J → J ⊆ I₀ ∪ activeIndices I₁ g x₀ →
      ∃ J₂ : Set ℕ,
        HoldsCRC g J x₀ V J₂ ∧
        (∃ hmem : ∀ e : H, ∃ y : F,
            HasSum (fun n ↦ zeroExtend J₂ (fun i : J₂ ↦ fderiv ℝ (g i.1) x₀ e) n • b n) y
              (SummationFilter.conditional ℕ),
          IsClosed (range fun e : H ↦
            (⟨fun i : J₂ ↦ fderiv ℝ (g i.1) x₀ e, hmem e⟩ :
              SubsetSeriesCoeffSpace (b : ℕ → F) J₂))) ∧
        (∃ hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x₀) J₂
            (closedFamilySpan (fun i ↦ fderiv ℝ (g i) x₀) J),
          IsSubsetBesselian hB₀ (isClosed_closedFamilySpan _ J))) :
    HoldsRCRCQPlus b I₀ I₁ g x₀ V := by
  refine ⟨hV, fun J h1 h2 ↦ ?_⟩
  obtain ⟨J₂, hCRC, hclosed, ⟨hB₀, hBess⟩⟩ := hJ J h1 h2
  let w₀ : ℕ → StrongDual ℝ H := fun i ↦ fderiv ℝ (g i) x₀
  let X₁ := closedFamilySpan w₀ J
  let hX₁ := isClosed_closedFamilySpan w₀ J
  have hX₁_refl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X₁) :=
    X₁.surjective_inclusionInDoubleDual hX₁
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hilbert_surjective_inclusionInDoubleDual)
  obtain ⟨hShrink, hBC⟩ := (hB₀.reflexive_iff hX₁).mp hX₁_refl
  exact ⟨J₂, hCRC, hclosed, ⟨hB₀, hShrink, hBC, hBess⟩, hasSubsetDualSection_of_hilbert X₁ hX₁⟩

/-- **Repaired Remark 6.2 on Reflexive Banach Spaces (`README.md#formalization-notes` Item 2)**:
when `E` is a reflexive Banach space and each joint kernel `⋂_{u ∈ X₁(J)} ker u` admits a closed
algebraic complement in `E`, conditions 4 and 6 of `RCRCQ+` hold automatically. -/
theorem holdsRCRCQPlus_of_reflexive_isCompl [CompleteSpace E]
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (g : ℕ → E → ℝ) (x₀ : E)
    {V : Set E} (hV : V ∈ 𝓝 x₀)
    (hJ : ∀ J : Set ℕ, I₀ ⊆ J → J ⊆ I₀ ∪ activeIndices I₁ g x₀ →
      ∃ J₂ : Set ℕ,
        HoldsCRC g J x₀ V J₂ ∧
        (∃ hmem : ∀ e : E, ∃ y : F,
            HasSum (fun n ↦ zeroExtend J₂ (fun i : J₂ ↦ fderiv ℝ (g i.1) x₀ e) n • b n) y
              (SummationFilter.conditional ℕ),
          IsClosed (range fun e : E ↦
            (⟨fun i : J₂ ↦ fderiv ℝ (g i.1) x₀ e, hmem e⟩ :
              SubsetSeriesCoeffSpace (b : ℕ → F) J₂))) ∧
        (∃ hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x₀) J₂
            (closedFamilySpan (fun i ↦ fderiv ℝ (g i) x₀) J),
          IsSubsetBesselian hB₀ (isClosed_closedFamilySpan _ J)) ∧
        (∃ E₁ : Submodule ℝ E, IsClosed (E₁ : Set E) ∧
          IsCompl E₁ (⨅ u : closedFamilySpan (fun i ↦ fderiv ℝ (g i) x₀) J,
            LinearMap.ker (u : StrongDual ℝ E).toLinearMap))) :
    HoldsRCRCQPlus b I₀ I₁ g x₀ V := by
  refine ⟨hV, fun J h1 h2 ↦ ?_⟩
  obtain ⟨J₂, hCRC, hclosed, ⟨hB₀, hBess⟩, ⟨E₁, hE₁, hCompl⟩⟩ := hJ J h1 h2
  let w₀ : ℕ → StrongDual ℝ E := fun i ↦ fderiv ℝ (g i) x₀
  let X₁ := closedFamilySpan w₀ J
  let hX₁ := isClosed_closedFamilySpan w₀ J
  have hX₁_refl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X₁) :=
    X₁.surjective_inclusionInDoubleDual hX₁
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl)
  obtain ⟨hShrink, hBC⟩ := (hB₀.reflexive_iff hX₁).mp hX₁_refl
  exact ⟨J₂, hCRC, hclosed, ⟨hB₀, hShrink, hBC, hBess⟩,
    hasSubsetDualSection_of_reflexive_isCompl hRefl X₁ hE₁ rfl hCompl⟩

end ConstantRankConditions

end

end Papers.arxiv_2112_07460
