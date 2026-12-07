module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "A sandwich in thin Lie
   algebras", arXiv:2102.12662 (v2), https://arxiv.org/abs/2102.12662 (Proc. Edinb. Math. Soc.,
   II. Ser. 65 (2022), 136-145). Original paper copyright (c) 2021 Sandro Mattarei, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2102_12662.SandwichTheory
public import TauCeti.Algebra.Lie.Graded.BaseChange
public import TauCeti.Algebra.Lie.LowerCentralSeries

import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Hom

/-!
# Base Field Extensions and Ideals in Thin Lie Algebras

Formalization of base field extension stability and failure over algebraic closures, together with
lower-central-series bounds for nonzero graded and ungraded ideals, from Sandro Mattarei,
*A sandwich in thin Lie algebras* (`arXiv:2102.12662v2` / `arXiv:2102.12662`,
`Sandwiches.tex`).

## Main declarations

- **Base field extensions**: `IsPosGradedLieAlgebra.baseChange`,
  `isDiamond_baseChange_iff`,
  `HasCoveringProperty.baseChange_of_not_isDiamond_succ`,
  `IsThinCoveringLieAlgebra.baseChange`,
  `IsThinLieAlgebra.baseChange`,
  `IsThinLieAlgebra.baseChange_of_finrank_three_eq_one`,
  `IsSecondDiamond.baseChange`, and
  `not_isThinCoveringLieAlgebra_algebraicClosure_of_isDiamond_succ`.
- **Lower central series, homogeneous ideals, and arbitrary ideals**:
  `IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff`,
  `IsThinCoveringLieAlgebra.homogeneous_ideal_between_lowerCentralSeries`,
  `hasCoveringProperty_of_homogeneous_ideal_between_lowerCentralSeries`,
  `isThinCoveringLieAlgebra_iff_homogeneous_ideal_between_lowerCentralSeries`,
  `IsThinCoveringLieAlgebra.ideal_le_and_lowerCentralSeries_le_sup`, and
  `IsThinCoveringLieAlgebra.ideal_between_lowerCentralSeries_of_lowerCentralSeries_le`.

## Source correspondence

- Abstract and Section 1 (`Sandwiches.tex`, lines 108–110 and
  123–126): `IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff`,
  `IsThinCoveringLieAlgebra.homogeneous_ideal_between_lowerCentralSeries`,
  `hasCoveringProperty_of_homogeneous_ideal_between_lowerCentralSeries`,
  `isThinCoveringLieAlgebra_iff_homogeneous_ideal_between_lowerCentralSeries`,
  `IsThinCoveringLieAlgebra.ideal_le_and_lowerCentralSeries_le_sup`,
  `IsThinCoveringLieAlgebra.ideal_between_lowerCentralSeries_of_lowerCentralSeries_le`.
- Sections 1 and 2 (`Sandwiches.tex`, lines
  275–279): `IsPosGradedLieAlgebra.baseChange`,
  `isDiamond_baseChange_iff`,
  `HasCoveringProperty.baseChange_of_not_isDiamond_succ`,
  `IsThinCoveringLieAlgebra.baseChange`,
  `IsThinLieAlgebra.baseChange`,
  `IsThinLieAlgebra.baseChange_of_finrank_three_eq_one`,
  `IsSecondDiamond.baseChange`.
- Remark 6 (`Sandwiches.tex`, lines 277–295):
  `not_isThinCoveringLieAlgebra_algebraicClosure_of_isDiamond_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2102_12662

open LieAlgebra TensorProduct

section BaseChange

private noncomputable def compBaseChangeEquiv {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] (i : ℕ) :
    K ⊗[F] ℒ i ≃ₗ[K] (ℒ i).baseChange K :=
  LinearEquiv.ofBijective ((ℒ i).toBaseChange K) (DirectSum.toBaseChange_bijective ℒ i)

private lemma finrank_baseChange_comp {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] (i : ℕ) :
    Module.finrank K ((ℒ i).baseChange K) = Module.finrank F (ℒ i) := by
  rw [← (compBaseChangeEquiv (K := K) ℒ i).finrank_eq, Module.finrank_baseChange]

/-- Scalar extension along a field extension $K / F$ preserves positive $\mathbb{N}$-grading of
a graded Lie algebra. -/
theorem IsPosGradedLieAlgebra.baseChange {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsPosGradedLieAlgebra F L ℒ] :
    IsPosGradedLieAlgebra K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) :=
  (isPosGradedLieAlgebra_def K (K ⊗[F] L) _).mpr <| by
    rw [IsPosGradedLieAlgebra.zero_eq_bot (F := F) (L := L) (ℒ := ℒ), Submodule.baseChange_bot]

/-- Over a field extension $K / F$, a homogeneous component $L_i$ is a diamond if and only if
its scalar extension $K \otimes_F L_i$ is a diamond. -/
theorem isDiamond_baseChange_iff {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] {i : ℕ} :
    IsDiamond K (K ⊗[F] L) (fun n ↦ (ℒ n).baseChange K) i ↔ IsDiamond F L ℒ i := by
  rw [isDiamond_iff, isDiamond_iff, finrank_baseChange_comp (K := K) ℒ i]

private lemma covering_of_finrank_eq_one {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank F (ℒ j) = 1) {z : K ⊗[F] L} (hz : z ∈ (ℒ j).baseChange K)
    (hzne : z ≠ 0) :
    bracketRightSubmodule K (K ⊗[F] L) z ((ℒ 1).baseChange K) = (ℒ (j + 1)).baseChange K := by
  refine le_antisymm ?_ ?_
  · simpa [Nat.add_comm] using
      bracketRightSubmodule_le_graded (ℒ := fun n ↦ (ℒ n).baseChange K) hz le_rfl
  · obtain ⟨w, hw, hwne⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ hj
    have hfdj : FiniteDimensional F (ℒ j) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ j
    have hspan_w : Submodule.span F {w} = ℒ j :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
        (by rw [finrank_span_singleton hwne, hdim])
    have hspan_base : Submodule.span K {(1 : K) ⊗ₜ[F] w} = (ℒ j).baseChange K := by
      rw [← hspan_w, Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply]
    rw [← hspan_base, Submodule.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    have hc : c ≠ 0 := by
      intro h0
      apply hzne
      rw [h0, zero_smul]
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have hcov : bracketRightSubmodule F L w (ℒ 1) = ℒ (j + 1) :=
      HasCoveringProperty.covering j hj w hw hwne
    rw [← hcov, SetLike.mem_coe, mem_bracketRightSubmodule_left_iff] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [SetLike.mem_coe, mem_bracketRightSubmodule_left_iff]
    refine ⟨c⁻¹ • ((1 : K) ⊗ₜ[F] u), Submodule.smul_mem _ _
      (Submodule.tmul_mem_baseChange_of_mem 1 hu), ?_⟩
    rw [smul_lie, lie_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, TensorProduct.mk_apply]

private lemma adRestrictionMap_baseChange_injective {F K L : Type*} [Field F] [Field K]
    [Algebra F K] [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {j : ℕ} (hj : 1 ≤ j)
    (hdimj : Module.finrank F (ℒ j) = 2) (hdimj1 : Module.finrank F (ℒ (j + 1)) = 1) :
    Function.Injective
      (adRestrictionMap K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) j) := by
  let ℒK : ℕ → Submodule K (K ⊗[F] L) := fun i ↦ (ℒ i).baseChange K
  let ι : ∀ i : ℕ, ℒ i →ₗ[F] ℒK i := fun i ↦
    ((ℒ i).toBaseChange K).restrictScalars F ∘ₗ TensorProduct.mk F K (ℒ i) 1
  have hibc : ∀ i : ℕ, IsBaseChange K (ι i) := fun i ↦
    IsBaseChange.of_equiv (compBaseChangeEquiv (K := K) ℒ i) fun _ ↦ rfl
  have hfd1 : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
  have hfdj : FiniteDimensional F (ℒ j) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ j
  have hfdj1 : FiniteDimensional F (ℒ (j + 1)) :=
    IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ (j + 1)
  let α : (ℒ 1 →ₗ[F] ℒ (j + 1)) →ₗ[F] (ℒK 1 →ₗ[K] ℒK (j + 1)) :=
    IsBaseChange.linearMapLeftRightHom (hibc 1) (ι (j + 1))
  have hibcHom : IsBaseChange K α :=
    (hibc 1).linearMapLeftRight_of_projective (hibc (j + 1))
  let ψF : ℒ j →ₗ[F] (ℒ 1 →ₗ[F] ℒ (j + 1)) := adRestrictionMap F L ℒ j
  let ψK : ℒK j →ₗ[K] (ℒK 1 →ₗ[K] ℒK (j + 1)) := adRestrictionMap K (K ⊗[F] L) ℒK j
  have hcomm : ∀ z : ℒ j, ψK (ι j z) = α (ψF z) := by
    intro z
    refine (hibc 1).algHom_ext _ _ fun w ↦ ?_
    rw [IsBaseChange.linearMapLeftRightHom_comp_apply]
    refine Subtype.ext ?_
    change ((ψK (ι j z) (ι 1 w) : ℒK (j + 1)) : K ⊗[F] L) =
      ((ι (j + 1) (ψF z w) : ℒK (j + 1)) : K ⊗[F] L)
    rw [coe_adRestrictionMap_apply_apply]
    change ⁅(1 : K) ⊗ₜ[F] (z : L), (1 : K) ⊗ₜ[F] (w : L)⁆ =
      (1 : K) ⊗ₜ[F] ((ψF z w : ℒ (j + 1)) : L)
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, coe_adRestrictionMap_apply_apply]
  have hψ_eq :
      ψK = hibcHom.equiv.toLinearMap ∘ₗ ψF.baseChange K ∘ₗ (hibc j).equiv.symm.toLinearMap := by
    refine (hibc j).algHom_ext _ _ fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, IsBaseChange.equiv_symm_apply,
      LinearMap.baseChange_tmul, IsBaseChange.equiv_tmul, one_smul]
    exact hcomm z
  have hdim_hom : Module.finrank F (ℒ 1 →ₗ[F] ℒ (j + 1)) = 2 := by
    rw [Module.finrank_linearMap, IsThinCoveringLieAlgebra.finrank_one, hdimj1, mul_one]
  let eψ : ℒ j ≃ₗ[F] (ℒ 1 →ₗ[F] ℒ (j + 1)) :=
    LinearMap.linearEquivOfInjective ψF
      (IsThinCoveringLieAlgebra.adRestrictionMap_injective ℒ hj) (by omega)
  have hψF_bc_inj : Function.Injective (ψF.baseChange K) := by
    have hleft : eψ.symm.toLinearMap ∘ₗ ψF = LinearMap.id :=
      LinearMap.ext fun z ↦ eψ.symm_apply_apply z
    have hbc_left : (eψ.symm.toLinearMap).baseChange K ∘ₗ ψF.baseChange K = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hleft, LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (DFunLike.congr_fun hbc_left)
  change Function.Injective ψK
  rw [hψ_eq]
  exact hibcHom.equiv.injective.comp (hψF_bc_inj.comp (hibc j).equiv.symm.injective)

/-- If a `IsThinCoveringLieAlgebra` has no two consecutive diamonds, then the covering property is
preserved under arbitrary base field extensions. -/
theorem HasCoveringProperty.baseChange_of_not_isDiamond_succ {F K L : Type*} [Field F] [Field K]
    [Algebra F K] [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ]
    (hnodiam : ∀ j : ℕ, IsDiamond F L ℒ j → ¬ IsDiamond F L ℒ (j + 1)) :
    HasCoveringProperty K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) := by
  refine (hasCoveringProperty_def K (K ⊗[F] L) _).mpr fun j hj z hz hzne ↦ ?_
  rcases IsThinCoveringLieAlgebra.finrank_eq_one_or_two ℒ hj with hdim1 | hdim2
  · exact covering_of_finrank_eq_one hj hdim1 hz hzne
  · have hnot2 : ¬ IsDiamond F L ℒ (j + 1) := hnodiam j (isDiamond_iff.mpr hdim2)
    have hdimj1 : Module.finrank F (ℒ (j + 1)) = 1 := by
      rcases IsThinCoveringLieAlgebra.finrank_eq_one_or_two ℒ (by omega : 1 ≤ j + 1) with
        h1 | h2
      · exact h1
      · exact absurd (isDiamond_iff.mpr h2) hnot2
    have hinj := adRestrictionMap_baseChange_injective (K := K) hj hdim2 hdimj1
    have hz_sub : (⟨z, hz⟩ : (ℒ j).baseChange K) ≠ 0 := fun h0 ↦ hzne (congrArg Subtype.val h0)
    have hmap_ne :
        adRestrictionMap K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) j ⟨z, hz⟩ ≠ 0 :=
      fun h0 ↦ hz_sub (hinj (h0.trans (map_zero _).symm))
    have hfinj1 : Module.finrank K ((ℒ (j + 1)).baseChange K) = 1 := by
      rw [finrank_baseChange_comp (K := K) ℒ (j + 1), hdimj1]
    have hsurj :
        Function.Surjective
          (adRestrictionMap K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) j ⟨z, hz⟩) :=
      surjective_of_ne_zero_of_finrank_eq_one hfinj1 hmap_ne
    refine le_antisymm ?_ fun y hy ↦ ?_
    · simpa [Nat.add_comm] using
        bracketRightSubmodule_le_graded (ℒ := fun n ↦ (ℒ n).baseChange K) hz le_rfl
    · obtain ⟨⟨w, hw⟩, hzw⟩ := hsurj ⟨y, hy⟩
      rw [mem_bracketRightSubmodule_left_iff]
      refine ⟨w, hw, ?_⟩
      have hval := congrArg Subtype.val hzw
      simpa [coe_adRestrictionMap_apply_apply] using hval

/-- If a `IsThinCoveringLieAlgebra` has no two consecutive diamonds, then its scalar extension
to any field $K$ is again a `IsThinCoveringLieAlgebra`. -/
theorem IsThinCoveringLieAlgebra.baseChange {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ]
    (hnodiam : ∀ j : ℕ, IsDiamond F L ℒ j → ¬ IsDiamond F L ℒ (j + 1)) :
    IsThinCoveringLieAlgebra K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) where
  toIsPosGradedLieAlgebra := IsPosGradedLieAlgebra.baseChange
  toHasCoveringProperty := HasCoveringProperty.baseChange_of_not_isDiamond_succ hnodiam
  finrank_one := by
    rw [finrank_baseChange_comp (K := K) ℒ 1, IsThinCoveringLieAlgebra.finrank_one]
  lieSpan_one := by
    let S : LieSubalgebra K (K ⊗[F] L) :=
      LieSubalgebra.lieSpan K (K ⊗[F] L)
        (((ℒ 1).baseChange K : Submodule K (K ⊗[F] L)) : Set (K ⊗[F] L))
    have hunit : ∀ x : L, (1 : K) ⊗ₜ[F] x ∈ S := by
      intro x
      have hx : x ∈ LieSubalgebra.lieSpan F L (ℒ 1 : Set L) := by
        rw [IsThinCoveringLieAlgebra.lieSpan_one]
        trivial
      induction hx using LieSubalgebra.lieSpan_induction with
      | mem u hu =>
        exact LieSubalgebra.subset_lieSpan (Submodule.tmul_mem_baseChange_of_mem 1 hu)
      | zero =>
        rw [TensorProduct.tmul_zero]
        exact S.zero_mem
      | add u v _ _ hu hv =>
        rw [TensorProduct.tmul_add]
        exact S.add_mem hu hv
      | smul a u _ hu =>
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K a]
        exact S.smul_mem (algebraMap F K a) hu
      | lie u v _ _ hu hv =>
        rw [← one_mul (1 : K), ← LieAlgebra.ExtendScalars.bracket_tmul]
        exact S.lie_mem hu hv
    have hall : ∀ z : K ⊗[F] L, z ∈ S := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul']
        exact S.smul_mem c (hunit x)
      | add a b ha hb => exact S.add_mem ha hb
    exact LieSubalgebra.ext S ⊤ fun z ↦ iff_of_true (hall z) trivial
  infinite_dimensional := by
    intro hfd
    obtain ⟨P, hP_fg, hP_top⟩ := TauCeti.exists_fg_baseChange_eq_top F K L
    have hP_eq : P = ⊤ := (Submodule.baseChange_inj (R := F) (A := K)).mp (by
      rw [hP_top, Submodule.baseChange_top])
    have hfin : FiniteDimensional F L := Module.Finite.of_fg_top (hP_eq ▸ hP_fg)
    exact IsThinCoveringLieAlgebra.infinite_dimensional (F := F) (L := L) (ℒ := ℒ) hfin

/-- If a thin Lie algebra has no two consecutive diamonds, then its scalar extension to any
field $K$ is again a thin Lie algebra. -/
theorem IsThinLieAlgebra.baseChange {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsThinLieAlgebra F L ℒ]
    (hnodiam : ∀ j : ℕ, IsDiamond F L ℒ j → ¬ IsDiamond F L ℒ (j + 1)) :
    IsThinLieAlgebra K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) where
  toIsThinCoveringLieAlgebra := IsThinCoveringLieAlgebra.baseChange hnodiam
  exists_diamond := by
    obtain ⟨k, hk1, hk2⟩ := IsThinLieAlgebra.exists_diamond (F := F) (L := L) (ℒ := ℒ)
    exact ⟨k, hk1, by rw [finrank_baseChange_comp (K := K) ℒ k, hk2]⟩

/-- Any thin Lie algebra with $\dim L_3 = 1$ remains a thin Lie algebra under arbitrary base field
extensions. -/
theorem IsThinLieAlgebra.baseChange_of_finrank_three_eq_one {F K L : Type*} [Field F] [Field K]
    [Algebra F K] [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsThinLieAlgebra F L ℒ] (h3 : Module.finrank F (ℒ 3) = 1) :
    IsThinLieAlgebra K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) :=
  IsThinLieAlgebra.baseChange fun _ hd ↦
    IsThinLieAlgebra.not_isDiamond_succ_of_finrank_three_eq_one h3 hd

/-- Base field extensions preserve the degree of the second diamond. -/
theorem IsSecondDiamond.baseChange {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] {k : ℕ}
    (hk : IsSecondDiamond F L ℒ k) :
    IsSecondDiamond K (K ⊗[F] L) (fun i ↦ (ℒ i).baseChange K) k := by
  rw [isSecondDiamond_iff] at hk ⊢
  refine ⟨hk.1, isDiamond_baseChange_iff.mpr hk.2.1, fun j hj1 hjk hd ↦ ?_⟩
  exact hk.2.2 j hj1 hjk (isDiamond_baseChange_iff.mp hd)

/-- If a graded Lie algebra has two consecutive diamonds $L_j, L_{j+1}$, then its scalar extension
to the algebraic closure of the base field fails to be a `IsThinCoveringLieAlgebra`. -/
theorem not_isThinCoveringLieAlgebra_algebraicClosure_of_isDiamond_succ {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    {j : ℕ} (hd : IsDiamond F L ℒ j) (hd_succ : IsDiamond F L ℒ (j + 1)) :
    ¬ IsThinCoveringLieAlgebra (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] L)
      (fun i ↦ (ℒ i).baseChange (AlgebraicClosure F)) := by
  intro hthin
  have hdK :
      IsDiamond (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] L)
        (fun i ↦ (ℒ i).baseChange (AlgebraicClosure F)) j :=
    isDiamond_baseChange_iff.mpr hd
  have hdK_succ :
      IsDiamond (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] L)
        (fun i ↦ (ℒ i).baseChange (AlgebraicClosure F)) (j + 1) :=
    isDiamond_baseChange_iff.mpr hd_succ
  have instThin :
      IsThinCoveringLieAlgebra (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] L)
        (fun i ↦ (ℒ i).baseChange (AlgebraicClosure F)) :=
    hthin
  exact IsThinCoveringLieAlgebra.not_isDiamond_succ_of_isAlgClosed
    (fun i ↦ (ℒ i).baseChange (AlgebraicClosure F)) hdK hdK_succ

end BaseChange

section IdealCharacterization

private lemma graded_mem_lowerCentralSeries_of_lt {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsPosGradedLieAlgebra F L ℒ] (hspan : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤)
    (k : ℕ) :
    ∀ m : ℕ, k < m → ∀ w ∈ ℒ m, w ∈ LieModule.lowerCentralSeries F L L k := by
  induction k with
  | zero =>
    intro m _ w _
    rw [LieModule.lowerCentralSeries_zero]
    trivial
  | succ k ih =>
    intro m hm w hw
    have hm1 : 1 ≤ m - 1 := by omega
    have hsucc : bracketSubmodule F L (ℒ (m - 1)) (ℒ 1) = ℒ m := by
      have h := bracketSubmodule_succ_eq_of_lieSpan_one ℒ hspan hm1
      have hadd : (m - 1) + 1 = m := by omega
      rwa [hadd] at h
    rw [← hsucc, bracketSubmodule_def] at hw
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [← lie_skew]
      exact Submodule.neg_mem _ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v)
        (ih (m - 1) (by omega) u hu))
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      exact Submodule.smul_mem _ c ha

private lemma decompose_sum_eq_zero {F L ι : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℒ : ℕ → Submodule F L) [DirectSum.Decomposition ℒ] (s : Finset ι) (f : ι → L) (i : ℕ)
    (h : ∀ x ∈ s, DirectSum.decompose ℒ (f x) i = 0) :
    DirectSum.decompose ℒ (∑ x ∈ s, f x) i = 0 := by
  rw [DirectSum.decompose_sum]
  exact Finset.sum_induction (fun x ↦ DirectSum.decompose ℒ (f x)) (fun y ↦ y i = 0)
    (fun _ _ ha hb ↦ by simp [ha, hb]) (by simp) h

private lemma decompose_eq_zero_of_mem_lowerCentralSeries {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsPosGradedLieAlgebra F L ℒ] (k : ℕ) :
    ∀ x ∈ LieModule.lowerCentralSeries F L L k, ∀ i ≤ k, DirectSum.decompose ℒ x i = 0 := by
  classical
  induction k with
  | zero =>
    intro x _ i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    have hsub : Subsingleton (ℒ 0) := by
      rw [IsPosGradedLieAlgebra.zero_eq_bot (F := F) (L := L) (ℒ := ℒ)]
      infer_instance
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro x hx i hi
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction
      (p := fun y _ ↦ DirectSum.decompose ℒ y i = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, -, b, hb, rfl⟩
      rw [← DirectSum.sum_support_decompose ℒ a, ← DirectSum.sum_support_decompose ℒ b,
        sum_lie]
      refine decompose_sum_eq_zero ℒ _ _ i fun m _ ↦ ?_
      rw [lie_sum]
      refine decompose_sum_eq_zero ℒ _ _ i fun n _ ↦ ?_
      by_cases hm0 : m = 0
      · subst hm0
        have hsub : Subsingleton (ℒ 0) := by
          rw [IsPosGradedLieAlgebra.zero_eq_bot (F := F) (L := L) (ℒ := ℒ)]
          infer_instance
        have ha0 : DirectSum.decompose ℒ a 0 = 0 := Subsingleton.elim _ _
        simp [ha0]
      · by_cases hnk : n ≤ k
        · have hb0 : DirectSum.decompose ℒ b n = 0 := ih b hb n hnk
          simp [hb0]
        · have hmem : ⁅(DirectSum.decompose ℒ a m : L), (DirectSum.decompose ℒ b n : L)⁆ ∈
              ℒ (m + n) :=
            SetLike.GradedBracket.bracket_mem (DirectSum.decompose ℒ a m).2
              (DirectSum.decompose ℒ b n).2
          have hne : m + n ≠ i := by omega
          exact Subtype.ext (DirectSum.decompose_of_mem_ne ℒ hmem hne)
    · simp only [DirectSum.decompose_zero, DirectSum.zero_apply]
    · intro a b _ _ ha hb
      simp only [DirectSum.decompose_add, DirectSum.add_apply, ha, hb, add_zero]
    · intro c a _ ha
      simp only [DirectSum.decompose_smul, DirectSum.smul_apply, ha, smul_zero]

/-- In a `IsThinCoveringLieAlgebra`, an element $x \in L$ lies in the $k$-th term
`LieModule.lowerCentralSeries F L L k` if and only if its homogeneous components of degree
$\le k$ all vanish. -/
theorem IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {k : ℕ} {x : L} :
    x ∈ LieModule.lowerCentralSeries F L L k ↔ ∀ i ≤ k, DirectSum.decompose ℒ x i = 0 := by
  classical
  refine ⟨decompose_eq_zero_of_mem_lowerCentralSeries k x, fun h ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose ℒ x, ← LieSubmodule.mem_toSubmodule]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hik : i ≤ k
  · simp [h i hik]
  · exact graded_mem_lowerCentralSeries_of_lt IsThinCoveringLieAlgebra.lieSpan_one k i
      (by omega) _ (DirectSum.decompose ℒ x i).2

/-- Every nonzero graded ideal $I$ of a `IsThinCoveringLieAlgebra` lies between consecutive terms
of its lower central series: there exists $k \ge 1$ such that
`LieModule.lowerCentralSeries F L L k ≤ I` and
`I ≤ LieModule.lowerCentralSeries F L L (k - 1)`. -/
theorem IsThinCoveringLieAlgebra.homogeneous_ideal_between_lowerCentralSeries {F L : Type*}
    [Field F] [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] (I : LieIdeal F L)
    (hI : ∀ x ∈ I, ∀ i : ℕ, ((DirectSum.decompose ℒ x i : ℒ i) : L) ∈ I) (hIne : I ≠ ⊥) :
    ∃ k : ℕ, 1 ≤ k ∧
      LieModule.lowerCentralSeries F L L k ≤ I ∧
      I ≤ LieModule.lowerCentralSeries F L L (k - 1) := by
  classical
  have hex : ∃ k : ℕ, ∃ y ∈ I, y ∈ ℒ k ∧ y ≠ 0 := by
    have hIne_sub : (I : Submodule F L) ≠ ⊥ := fun hbot ↦
      hIne (LieSubmodule.toSubmodule_injective (by simpa using hbot))
    obtain ⟨x, hxI, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne_sub
    by_contra hnone
    push Not at hnone
    apply hxne
    rw [← DirectSum.sum_support_decompose ℒ x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact hnone i (DirectSum.decompose ℒ x i : L) (hI x hxI i) (DirectSum.decompose ℒ x i).2
  set k := Nat.find hex
  obtain ⟨y, hyI, hyL, hyne⟩ := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    change y ∈ ℒ k at hyL
    rw [hkeq, IsPosGradedLieAlgebra.zero_eq_bot (F := F) (L := L) (ℒ := ℒ),
      Submodule.mem_bot] at hyL
    exact hyne hyL
  have hcomp_lt : ∀ m : ℕ, k < m → ∀ w ∈ ℒ m, w ∈ I := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k + 1 ≤ m)
    induction d with
    | zero =>
      rw [add_zero]
      have hcov : bracketRightSubmodule F L y (ℒ 1) = ℒ (k + 1) :=
        HasCoveringProperty.covering k hk1 y hyL hyne
      intro w hw
      rw [← hcov, mem_bracketRightSubmodule_iff] at hw
      obtain ⟨u, _, rfl⟩ := hw
      exact lie_mem_right F L I u y hyI
    | succ d ih =>
      intro w hw
      have hkd : 1 ≤ k + 1 + d := by omega
      have hsucc : bracketSubmodule F L (ℒ (k + 1 + d)) (ℒ 1) = ℒ (k + 1 + (d + 1)) := by
        simpa [Nat.add_assoc] using IsThinCoveringLieAlgebra.bracketSubmodule_succ_eq ℒ hkd
      rw [← hsucc, bracketSubmodule_def] at hw
      rw [← LieSubmodule.mem_toSubmodule]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, v, _, rfl⟩
        exact lie_mem_left F L I u v (ih (by omega) u hu)
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        exact Submodule.smul_mem _ c ha
  refine ⟨k, hk1, ?_, ?_⟩
  · intro x hx
    rw [IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff ℒ] at hx
    rw [← DirectSum.sum_support_decompose ℒ x, ← LieSubmodule.mem_toSubmodule]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hik : i ≤ k
    · simp [hx i hik]
    · exact hcomp_lt i (by omega) _ (DirectSum.decompose ℒ x i).2
  · intro x hx
    rw [IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff ℒ]
    intro i hi
    have hlt : i < k := by omega
    have hzero : ((DirectSum.decompose ℒ x i : ℒ i) : L) = 0 := by
      by_contra hne
      exact Nat.find_min hex hlt ⟨_, hI x hx i, (DirectSum.decompose ℒ x i).2, hne⟩
    exact Subtype.ext hzero

private lemma bracketSubmodule_span_singleton_left {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (z : L) (V : Submodule R L) :
    bracketSubmodule R L (Submodule.span R {z}) V = bracketRightSubmodule R L z V := by
  refine le_antisymm ?_ ?_
  · rw [bracketSubmodule_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [smul_lie]
    exact Submodule.smul_mem _ c (lie_left_mem_bracketRightSubmodule hv)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_bracketRightSubmodule_left_iff.mp hy
    exact lie_mem_bracketSubmodule (Submodule.subset_span rfl) hv

private def idealTail {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (z : L) : ℕ → Submodule F L
  | 0 => Submodule.span F {z}
  | d + 1 => bracketSubmodule F L (idealTail ℒ z d) (ℒ 1)

private def idealPiece {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (i : ℕ) (z : L) (n : ℕ) : Submodule F L :=
  if n < i then ⊥ else idealTail ℒ z (n - i)

private lemma idealTail_le {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] {i : ℕ} {z : L} (hz : z ∈ ℒ i) (d : ℕ) :
    idealTail ℒ z d ≤ ℒ (i + d) := by
  induction d with
  | zero =>
    simpa [idealTail] using Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  | succ d ih =>
    simpa [idealTail, Nat.add_assoc] using bracketSubmodule_le_graded ih le_rfl

private lemma idealPiece_le {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] {i : ℕ} {z : L} (hz : z ∈ ℒ i) (n : ℕ) :
    idealPiece ℒ i z n ≤ ℒ n := by
  dsimp [idealPiece]
  split_ifs with hlt
  · exact bot_le
  · have hadd : i + (n - i) = n := by omega
    exact (idealTail_le ℒ hz (n - i)).trans_eq (congrArg ℒ hadd)

private lemma idealPiece_self {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (i : ℕ) (z : L) :
    idealPiece ℒ i z i = Submodule.span F {z} := by
  simp [idealPiece, idealTail]

private lemma idealPiece_succ {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (i : ℕ) (z : L) :
    idealPiece ℒ i z (i + 1) = bracketRightSubmodule F L z (ℒ 1) := by
  have hnot : ¬ i + 1 < i := by omega
  have hsub : i + 1 - i = 1 := by omega
  rw [idealPiece, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hsub, idealTail, idealTail,
    bracketSubmodule_span_singleton_left]

private lemma lie_mem_idealPiece_succ {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (i : ℕ) (z : L) (n : ℕ) {u v : L}
    (hu : u ∈ idealPiece ℒ i z n) (hv : v ∈ ℒ 1) :
    ⁅u, v⁆ ∈ idealPiece ℒ i z (n + 1) := by
  by_cases hlt : n < i
  · have hpiece : idealPiece ℒ i z n = ⊥ := by simp [idealPiece, hlt]
    rw [hpiece, Submodule.mem_bot] at hu
    rw [hu, zero_lie]
    exact (idealPiece ℒ i z (n + 1)).zero_mem
  · have hpiece_n : idealPiece ℒ i z n = idealTail ℒ z (n - i) := by simp [idealPiece, hlt]
    have hlt_succ : ¬ n + 1 < i := by omega
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    have hpiece_succ : idealPiece ℒ i z (n + 1) = idealTail ℒ z ((n - i) + 1) := by
      simp [idealPiece, hlt_succ, hsub]
    rw [hpiece_n] at hu
    rw [hpiece_succ, idealTail]
    exact lie_mem_bracketSubmodule hu hv

/-- Converse of the homogeneous-ideal characterization: in a positively $\mathbb{N}$-graded Lie
algebra generated by $L_1$, if every nonzero graded ideal lies between consecutive terms of the
lower central series, then $L$ satisfies the covering property. -/
theorem hasCoveringProperty_of_homogeneous_ideal_between_lowerCentralSeries {F L : Type*}
    [Field F] [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsPosGradedLieAlgebra F L ℒ]
    (hspan : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤)
    (hideal : ∀ I : LieIdeal F L,
      (∀ x ∈ I, ∀ n : ℕ, ((DirectSum.decompose ℒ x n : ℒ n) : L) ∈ I) →
      I ≠ ⊥ →
      ∃ k : ℕ, 1 ≤ k ∧
        LieModule.lowerCentralSeries F L L k ≤ I ∧
        I ≤ LieModule.lowerCentralSeries F L L (k - 1)) :
    HasCoveringProperty F L ℒ := by
  refine (hasCoveringProperty_def F L ℒ).mpr fun i _ z hz hzne ↦ ?_
  let MSub : Submodule F L := ⨆ n : ℕ, idealPiece ℒ i z n
  let N : LieSubalgebra F L :=
    { carrier := {x : L | ∀ y ∈ MSub, ⁅x, y⁆ ∈ MSub}
      zero_mem' := fun y _ ↦ by
        rw [zero_lie]
        exact MSub.zero_mem
      add_mem' := fun {x₁ x₂} hx₁ hx₂ y hy ↦ by
        rw [add_lie]
        exact MSub.add_mem (hx₁ y hy) (hx₂ y hy)
      smul_mem' := fun c {x} hx y hy ↦ by
        rw [smul_lie]
        exact MSub.smul_mem c (hx y hy)
      lie_mem' := fun {x₁ x₂} hx₁ hx₂ y hy ↦ by
        have hleib : ⁅⁅x₁, x₂⁆, y⁆ = ⁅x₁, ⁅x₂, y⁆⁆ - ⁅x₂, ⁅x₁, y⁆⁆ :=
          eq_sub_of_add_eq (leibniz_lie x₁ x₂ y).symm
        rw [hleib]
        exact MSub.sub_mem (hx₁ _ (hx₂ y hy)) (hx₂ _ (hx₁ y hy)) }
  have hL1_le_N : (ℒ 1 : Set L) ⊆ N := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun y ↦ ⁅x, y⁆ ∈ MSub) hy ?_ ?_ ?_
    · intro n u hu
      rw [← lie_skew]
      exact MSub.neg_mem (Submodule.mem_iSup_of_mem (n + 1)
        (lie_mem_idealPiece_succ ℒ i z n hu hx))
    · rw [lie_zero]
      exact MSub.zero_mem
    · intro y₁ y₂ hy₁ hy₂
      rw [lie_add]
      exact MSub.add_mem hy₁ hy₂
  have hN_top : N = ⊤ := eq_top_iff.mpr (hspan ▸ LieSubalgebra.lieSpan_le.mpr hL1_le_N)
  let I : LieIdeal F L :=
    { MSub with
      lie_mem := fun {x y} hy ↦ by
        have hxN : x ∈ N := hN_top ▸ trivial
        exact hxN y hy }
  have hdecomp : ∀ x ∈ MSub, ∀ m : ℕ,
      ((DirectSum.decompose ℒ x m : ℒ m) : L) ∈ idealPiece ℒ i z m := by
    intro x hx m
    refine Submodule.iSup_induction _
      (motive := fun x ↦ ((DirectSum.decompose ℒ x m : ℒ m) : L) ∈ idealPiece ℒ i z m)
      hx ?_ ?_ ?_
    · intro n y hy
      by_cases hnm : n = m
      · subst hnm
        rw [DirectSum.decompose_of_mem_same ℒ (idealPiece_le ℒ hz n hy)]
        exact hy
      · rw [DirectSum.decompose_of_mem_ne ℒ (idealPiece_le ℒ hz n hy) hnm]
        exact (idealPiece ℒ i z m).zero_mem
    · simp only [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
        Submodule.zero_mem]
    · intro a b ha hb
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact (idealPiece ℒ i z m).add_mem ha hb
  have hI_graded : ∀ x ∈ I, ∀ n : ℕ, ((DirectSum.decompose ℒ x n : ℒ n) : L) ∈ I :=
    fun x hx n ↦ Submodule.mem_iSup_of_mem n (hdecomp x hx n)
  have hzI : z ∈ I :=
    Submodule.mem_iSup_of_mem i (by rw [idealPiece_self]; exact Submodule.subset_span rfl)
  have hIne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, LieSubmodule.mem_bot] at hzI
    exact hzne hzI
  obtain ⟨k, _, hlow, hhigh⟩ := hideal I hI_graded hIne
  have hki : k ≤ i := by
    by_contra hik
    have hle : i ≤ k - 1 := by omega
    have hz0 := decompose_eq_zero_of_mem_lowerCentralSeries (ℒ := ℒ) (k - 1) z (hhigh hzI) i hle
    have hval : ((DirectSum.decompose ℒ z i : ℒ i) : L) = 0 := congrArg Subtype.val hz0
    rw [DirectSum.decompose_of_mem_same ℒ hz] at hval
    exact hzne hval
  refine le_antisymm (bracketRightSubmodule_le_graded hz le_rfl) fun w hw ↦ ?_
  have hw_lcs : w ∈ LieModule.lowerCentralSeries F L L k :=
    graded_mem_lowerCentralSeries_of_lt hspan k (i + 1) (by omega) w hw
  have hwI : w ∈ I := hlow hw_lcs
  have hw_piece := hdecomp w hwI (i + 1)
  rwa [DirectSum.decompose_of_mem_same ℒ hw, idealPiece_succ] at hw_piece

/-- Equivalence between `IsThinCoveringLieAlgebra` (defined via the covering property) and the
lower-central-series characterization of nonzero graded ideals. -/
theorem isThinCoveringLieAlgebra_iff_homogeneous_ideal_between_lowerCentralSeries
    {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] :
    IsThinCoveringLieAlgebra F L ℒ ↔
      IsPosGradedLieAlgebra F L ℒ ∧
      Module.finrank F (ℒ 1) = 2 ∧
      LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤ ∧
      ¬ FiniteDimensional F L ∧
      ∀ I : LieIdeal F L,
        (∀ x ∈ I, ∀ n : ℕ, ((DirectSum.decompose ℒ x n : ℒ n) : L) ∈ I) →
        I ≠ ⊥ →
        ∃ k : ℕ, 1 ≤ k ∧
          LieModule.lowerCentralSeries F L L k ≤ I ∧
          I ≤ LieModule.lowerCentralSeries F L L (k - 1) := by
  constructor
  · intro hthin
    exact ⟨hthin.toIsPosGradedLieAlgebra, hthin.finrank_one, hthin.lieSpan_one,
      hthin.infinite_dimensional, fun I hI hIne ↦
        @IsThinCoveringLieAlgebra.homogeneous_ideal_between_lowerCentralSeries
          F L _ _ _ ℒ _ hthin I hI hIne⟩
  · rintro ⟨hpos, h1, hspan, hinf, hideal⟩
    have : IsPosGradedLieAlgebra F L ℒ := hpos
    exact
      { toIsPosGradedLieAlgebra := hpos
        toHasCoveringProperty :=
          hasCoveringProperty_of_homogeneous_ideal_between_lowerCentralSeries hspan hideal
        finrank_one := h1
        lieSpan_one := hspan
        infinite_dimensional := hinf }

/-- Every nonzero (not necessarily homogeneous) ideal $I$ of a `IsThinCoveringLieAlgebra` is
bounded above by `LieModule.lowerCentralSeries F L L (k - 1)` for some $k \ge 1$ and satisfies
`LieModule.lowerCentralSeries F L L k ≤ I ⊔ LieModule.lowerCentralSeries F L L m` for every
$m \in \mathbb{N}$ (equivalently, `LieModule.lowerCentralSeries F L L k` lies in the closure of
$I$ with respect to the lower-central-series topology). -/
theorem IsThinCoveringLieAlgebra.ideal_le_and_lowerCentralSeries_le_sup {F L : Type*}
    [Field F] [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] (I : LieIdeal F L) (hIne : I ≠ ⊥) :
    ∃ k : ℕ, 1 ≤ k ∧
      I ≤ LieModule.lowerCentralSeries F L L (k - 1) ∧
      ∀ m : ℕ, LieModule.lowerCentralSeries F L L k ≤
        I ⊔ LieModule.lowerCentralSeries F L L m := by
  classical
  have hex : ∃ k : ℕ, ∃ x ∈ I, DirectSum.decompose ℒ x k ≠ 0 := by
    have hIne_sub : (I : Submodule F L) ≠ ⊥ := fun hbot ↦
      hIne (LieSubmodule.toSubmodule_injective (by simpa using hbot))
    obtain ⟨x, hxI, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne_sub
    by_contra hnone
    push Not at hnone
    apply hxne
    rw [← DirectSum.sum_support_decompose ℒ x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hnone i x hxI, ZeroMemClass.coe_zero]
  set k := Nat.find hex
  obtain ⟨x, hxI, hx_ne⟩ := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    have hsub : Subsingleton (ℒ 0) := by
      rw [IsPosGradedLieAlgebra.zero_eq_bot (F := F) (L := L) (ℒ := ℒ)]
      infer_instance
    change DirectSum.decompose ℒ x k ≠ 0 at hx_ne
    rw [hkeq] at hx_ne
    exact hx_ne (Subsingleton.elim _ _)
  have hupper : I ≤ LieModule.lowerCentralSeries F L L (k - 1) := by
    intro z hzI
    rw [IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff ℒ]
    intro i hi
    by_contra hne
    exact Nat.find_min hex (by omega : i < k) ⟨z, hzI, hne⟩
  let y : L := (DirectSum.decompose ℒ x k : L)
  have hyL : y ∈ ℒ k := (DirectSum.decompose ℒ x k).2
  have hyne : y ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
  have hr_lcs : x - y ∈ LieModule.lowerCentralSeries F L L k := by
    rw [IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff ℒ]
    intro i hi
    rw [sub_eq_add_neg, ← neg_one_smul F y, DirectSum.decompose_add, DirectSum.decompose_smul,
      DirectSum.add_apply, DirectSum.smul_apply]
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hy_same : DirectSum.decompose ℒ y k = DirectSum.decompose ℒ x k :=
        Subtype.ext (DirectSum.decompose_of_mem_same ℒ hyL)
      rw [hy_same, neg_one_smul, add_neg_cancel]
    · have hx_i : DirectSum.decompose ℒ x i = 0 :=
        (IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff ℒ).mp (hupper hxI) i (by omega)
      have hy_i : DirectSum.decompose ℒ y i = 0 :=
        Subtype.ext (DirectSum.decompose_of_mem_ne ℒ hyL (by omega))
      rw [hx_i, hy_i, smul_zero, add_zero]
  have hcomp_sup : ∀ d : ℕ, ∀ w ∈ ℒ (k + 1 + d),
      w ∈ (I ⊔ LieModule.lowerCentralSeries F L L (k + 1 + d) : LieIdeal F L) := by
    intro d
    induction d with
    | zero =>
      rw [add_zero]
      have hcov : bracketRightSubmodule F L y (ℒ 1) = ℒ (k + 1) :=
        HasCoveringProperty.covering k hk1 y hyL hyne
      intro w hw
      rw [← hcov, mem_bracketRightSubmodule_iff] at hw
      obtain ⟨u, _, rfl⟩ := hw
      have hdecomp_lie : ⁅u, y⁆ = ⁅u, x⁆ - ⁅u, x - y⁆ := by rw [lie_sub, sub_sub_cancel]
      rw [hdecomp_lie]
      refine sub_mem ?_ ?_
      · exact LieSubmodule.mem_sup_left (lie_mem_right F L I u x hxI)
      · refine LieSubmodule.mem_sup_right ?_
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hr_lcs
    | succ d ih =>
      intro w hw
      have hkd : 1 ≤ k + 1 + d := by omega
      have hsucc : bracketSubmodule F L (ℒ (k + 1 + d)) (ℒ 1) = ℒ (k + 1 + (d + 1)) := by
        simpa [Nat.add_assoc] using IsThinCoveringLieAlgebra.bracketSubmodule_succ_eq ℒ hkd
      rw [← hsucc, bracketSubmodule_def] at hw
      rw [← LieSubmodule.mem_toSubmodule]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, v, _, rfl⟩
        have hu_sup := ih u hu
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
          Submodule.mem_sup] at hu_sup
        obtain ⟨a, haI, b, hb_lcs, rfl⟩ := hu_sup
        rw [add_lie]
        refine Submodule.add_mem _ ?_ ?_
        · exact LieSubmodule.mem_sup_left (lie_mem_left F L I a v haI)
        · rw [← lie_skew]
          refine Submodule.neg_mem _ (LieSubmodule.mem_sup_right ?_)
          rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega,
            LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v) hb_lcs
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        exact Submodule.smul_mem _ c ha
  have hlcs_step : ∀ n : ℕ,
      LieModule.lowerCentralSeries F L L (k + n) ≤
        I ⊔ LieModule.lowerCentralSeries F L L (k + n + 1) := by
    intro n v hv
    have hv_zero := (IsThinCoveringLieAlgebra.mem_lowerCentralSeries_iff ℒ).mp hv
    rw [← DirectSum.sum_support_decompose ℒ v, ← LieSubmodule.mem_toSubmodule]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases le_or_gt i (k + n) with hi_le | hi_gt
    · simp [hv_zero i hi_le]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi_gt) with rfl | hi_gt2
      · have hadd : k + n + 1 = k + 1 + n := by omega
        have hmem : ((DirectSum.decompose ℒ v (k + n + 1) : ℒ (k + n + 1)) : L) ∈
            ℒ (k + 1 + n) :=
          hadd ▸ (DirectSum.decompose ℒ v (k + n + 1)).2
        exact hadd ▸ hcomp_sup n _ hmem
      · exact LieSubmodule.mem_sup_right
          (graded_mem_lowerCentralSeries_of_lt IsThinCoveringLieAlgebra.lieSpan_one
            (k + n + 1) i hi_gt2 _ (DirectSum.decompose ℒ v i).2)
  have hlcs_add : ∀ n : ℕ,
      LieModule.lowerCentralSeries F L L k ≤
        I ⊔ LieModule.lowerCentralSeries F L L (k + n) := by
    intro n
    induction n with
    | zero =>
      rw [add_zero]
      exact le_sup_right
    | succ n ih =>
      exact ih.trans (sup_le le_sup_left (hlcs_step n))
  refine ⟨k, hk1, hupper, fun m ↦ ?_⟩
  rcases le_or_gt m k with hmk | hkm
  · exact (LieModule.antitone_lowerCentralSeries F L L hmk).trans le_sup_right
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm.le
    exact hlcs_add n

/-- Every nonzero (not necessarily homogeneous) ideal $I$ of a `IsThinCoveringLieAlgebra` that
contains some term of the lower central series (equivalently, has nilpotent quotient $L / I$)
lies between consecutive terms of the lower central series. -/
theorem IsThinCoveringLieAlgebra.ideal_between_lowerCentralSeries_of_lowerCentralSeries_le
    {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L)
    [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ] (I : LieIdeal F L) (hIne : I ≠ ⊥)
    (hnilp : ∃ m : ℕ, LieModule.lowerCentralSeries F L L m ≤ I) :
    ∃ k : ℕ, 1 ≤ k ∧
      LieModule.lowerCentralSeries F L L k ≤ I ∧
      I ≤ LieModule.lowerCentralSeries F L L (k - 1) := by
  obtain ⟨k, hk1, hupper, hlower⟩ :=
    IsThinCoveringLieAlgebra.ideal_le_and_lowerCentralSeries_le_sup ℒ I hIne
  obtain ⟨m, hm⟩ := hnilp
  exact ⟨k, hk1, (hlower m).trans (sup_le le_rfl hm), hupper⟩

end IdealCharacterization

end Papers.arxiv_2102_12662
