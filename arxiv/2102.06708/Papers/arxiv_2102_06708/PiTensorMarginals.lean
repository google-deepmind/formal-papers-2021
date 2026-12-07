module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PiTensorProduct
public import PaperLib.Analysis.OperatorDilation.CompletionTensor
public import PaperLib.Analysis.OperatorIdeal.OperatorDilation.PartialTrace
public import Papers.arxiv_2102_06708.OperatorEntropy
public import TauCeti.Analysis.Normed.Operator.Completion

import PaperLib.Analysis.OperatorIdeal.PartialTrace
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Papers.arxiv_2102_06708.EntropyDecomposition
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Finite Tensor Products of General Hilbert Spaces, Single-Slot Lifts, and Marginals

Single-slot unitary factor splittings, single-slot operator embeddings `piTensorLiftOp`,
partial-trace marginals `piTensorMarginalOp`, product Hilbert bases `piHilbertBasis`, and
finite tensor product operators `piTensorProdOp` on completed finite tensor products
`UniformSpace.Completion (⨂[ℂ] k : ι, H k)` of arbitrary complete complex Hilbert spaces,
supporting Section 5, Lemma 2 of K. R. Parthasarathy, *"A pedagogical note on the computation of
relative entropy of two $n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `completionFactorSndEquiv`, `piTensorSingleSlotEquiv`: canonical unitary equivalence splitting
  slot `k` off from the completed finite tensor product `UniformSpace.Completion (⨂[ℂ] i, H i)`.
* `piTensorLiftOp`, `piTensorLiftOp_coe_tprod`, `commute_piTensorLiftOp`: single-slot operator
  embedding `A ↦ I ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ I` on `UniformSpace.Completion (⨂[ℂ] i, H i)`.
* `piTensorMarginalOp`, `piTensorMarginalOp_mem_traceClass`,
  `operatorTrace_comp_piTensorMarginalOp`, `isDensityOp_piTensorMarginalOp`: partial-trace
  marginal `ρ_k = Tr_{-k}(ρ)` on `H k`.
* `piHilbertBasis`, `piHilbertBasis_apply`: product Hilbert basis on
  `UniformSpace.Completion (⨂[ℂ] k, H k)` induced by factorwise Hilbert bases.
* `piTensorProdOp`, `piTensorProdOp_coe_tprod`, `isSelfAdjoint_piTensorProdOp`,
  `piTensorProdOp_piHilbertBasis_apply`, `isDensityOp_piTensorProdOp`: finite tensor product
  operator `⨂ k, σ k` and preservation of `IsDensityOp`.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder ENNReal NNReal InnerProductSpace TensorProduct PiTensorProduct

namespace Papers.arxiv_2102_06708

/-! ### 1. Factor-complement completion equivalence and single-slot splitting -/

section FactorCompletion

private lemma denseRange_toComplL_tensorMkL {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (x : E₁) (w : UniformSpace.Completion E₂) :
    ((x ⊗ₜ[ℂ] w : E₁ ⊗[ℂ] UniformSpace.Completion E₂) :
        UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂)) ∈
      closure (Set.range fun y : E₂ ↦
        ((x ⊗ₜ[ℂ] (y : UniformSpace.Completion E₂) :
            E₁ ⊗[ℂ] UniformSpace.Completion E₂) :
          UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂))) := by
  let g : UniformSpace.Completion E₂ →L[ℂ]
      UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂) :=
    (UniformSpace.Completion.toComplL).comp
      ((TensorProduct.mkL ℂ E₁ (UniformSpace.Completion E₂)) x)
  have hmem : g w ∈ closure (g '' Set.range ((↑) : E₂ → UniformSpace.Completion E₂)) := by
    have hcl : w ∈ closure (Set.range ((↑) : E₂ → UniformSpace.Completion E₂)) :=
      (UniformSpace.Completion.denseRange_coe (α := E₂)).closure_range ▸ Set.mem_univ w
    exact image_closure_subset_closure_image g.continuous (Set.mem_image_of_mem g hcl)
  refine closure_mono ?_ hmem
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact ⟨y, rfl⟩

private def completionFactorSndMap (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    UniformSpace.Completion (E₁ ⊗[ℂ] E₂) →ₗᵢ[ℂ]
      UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂) :=
  ((UniformSpace.Completion.toComplₗᵢ :
    E₂ →ₗᵢ[ℂ] UniformSpace.Completion E₂).lTensor E₁).completion

private theorem surjective_completionFactorSndMap (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    Function.Surjective (completionFactorSndMap E₁ E₂) := by
  let f := completionFactorSndMap E₁ E₂
  have hf_closed : IsClosed (Set.range f) := f.isometry.isClosedEmbedding.isClosed_range
  have hf_tmul (x : E₁) (w : UniformSpace.Completion E₂) :
      ((x ⊗ₜ[ℂ] w : E₁ ⊗[ℂ] UniformSpace.Completion E₂) :
          UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂)) ∈ Set.range f := by
    rw [← hf_closed.closure_eq]
    refine closure_mono ?_ (denseRange_toComplL_tensorMkL x w)
    rintro _ ⟨y, rfl⟩
    refine ⟨((x ⊗ₜ[ℂ] y : E₁ ⊗[ℂ] E₂) : UniformSpace.Completion (E₁ ⊗[ℂ] E₂)), ?_⟩
    simp only [f, completionFactorSndMap, LinearIsometry.completion_apply_coe,
      LinearIsometry.lTensor_apply, LinearMap.lTensor_tmul]
    rfl
  have hf_coe (z : E₁ ⊗[ℂ] UniformSpace.Completion E₂) :
      (z : UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂)) ∈ Set.range f := by
    induction z using TensorProduct.inductionOn with
    | tmul x w => exact hf_tmul x w
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨u₁, hu₁⟩ := h₁
      obtain ⟨u₂, hu₂⟩ := h₂
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, UniformSpace.Completion.coe_add]⟩
  intro Ψ
  have hmem : Ψ ∈ closure (Set.range f) := by
    have hsub : Set.range ((↑) : E₁ ⊗[ℂ] UniformSpace.Completion E₂ →
        UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂)) ⊆ Set.range f := by
      rintro _ ⟨z, rfl⟩
      exact hf_coe z
    exact closure_mono hsub ((UniformSpace.Completion.denseRange_coe
      (α := E₁ ⊗[ℂ] UniformSpace.Completion E₂)).closure_range ▸ Set.mem_univ Ψ)
  rwa [hf_closed.closure_eq] at hmem

/-- Canonical unitary equivalence identifying `UniformSpace.Completion (E₁ ⊗[ℂ] E₂)` with
`UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂)`. -/
def completionFactorSndEquiv (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    UniformSpace.Completion (E₁ ⊗[ℂ] E₂) ≃ₗᵢ[ℂ]
      UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂) :=
  LinearIsometryEquiv.ofSurjective (completionFactorSndMap E₁ E₂)
    (surjective_completionFactorSndMap E₁ E₂)

theorem completionFactorSndEquiv_apply (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (Ψ : UniformSpace.Completion (E₁ ⊗[ℂ] E₂)) :
    completionFactorSndEquiv E₁ E₂ Ψ =
      (((UniformSpace.Completion.toComplₗᵢ :
        E₂ →ₗᵢ[ℂ] UniformSpace.Completion E₂).lTensor E₁).completion) Ψ := by
  rfl

@[simp]
theorem completionFactorSndEquiv_coe_tmul {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (x : E₁) (y : E₂) :
    completionFactorSndEquiv E₁ E₂
        ((x ⊗ₜ[ℂ] y : E₁ ⊗[ℂ] E₂) : UniformSpace.Completion (E₁ ⊗[ℂ] E₂)) =
      ((x ⊗ₜ[ℂ] (y : UniformSpace.Completion E₂) : E₁ ⊗[ℂ] UniformSpace.Completion E₂) :
        UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂)) := by
  rw [completionFactorSndEquiv_apply, LinearIsometry.completion_apply_coe]
  rfl

@[simp]
theorem completionFactorSndEquiv_symm_coe_tmul {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (x : E₁) (y : E₂) :
    (completionFactorSndEquiv E₁ E₂).symm
        ((x ⊗ₜ[ℂ] (y : UniformSpace.Completion E₂) : E₁ ⊗[ℂ] UniformSpace.Completion E₂) :
          UniformSpace.Completion (E₁ ⊗[ℂ] UniformSpace.Completion E₂)) =
      ((x ⊗ₜ[ℂ] y : E₁ ⊗[ℂ] E₂) : UniformSpace.Completion (E₁ ⊗[ℂ] E₂)) :=
  (completionFactorSndEquiv E₁ E₂).symm_apply_eq.mpr
    (completionFactorSndEquiv_coe_tmul x y).symm

/-- Canonical unitary splitting isolating factor `k` of a completed finite tensor product
`UniformSpace.Completion (⨂[ℂ] i, H i)` as `H k` tensored with the completed complement. -/
def piTensorSingleSlotEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] (k : ι) :
    UniformSpace.Completion
        (H k ⊗[ℂ] UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i)) ≃ₗᵢ[ℂ]
      UniformSpace.Completion (⨂[ℂ] i, H i) :=
  (completionFactorSndEquiv (H k) (⨂[ℂ] i : ({k}ᶜ : Set ι), H i)).symm.trans
    (PiTensorProduct.singleSlotInsertIsometry ℂ H k).completion

theorem piTensorSingleSlotEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] (k : ι)
    (Ψ : UniformSpace.Completion
      (H k ⊗[ℂ] UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) :
    piTensorSingleSlotEquiv (H := H) k Ψ =
      (PiTensorProduct.singleSlotInsertIsometry ℂ H k).completion
        ((completionFactorSndEquiv (H k) (⨂[ℂ] i : ({k}ᶜ : Set ι), H i)).symm Ψ) := by
  rfl

@[simp]
theorem piTensorSingleSlotEquiv_coe_tmul_tprod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (k : ι) (x : H k) (m : ∀ i : ({k}ᶜ : Set ι), H i) :
    piTensorSingleSlotEquiv (H := H) k
        (((x ⊗ₜ[ℂ] ((⨂ₜ[ℂ] i : ({k}ᶜ : Set ι), m i : ⨂[ℂ] i : ({k}ᶜ : Set ι), H i) :
            UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) :
            H k ⊗[ℂ] UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i)) :
          UniformSpace.Completion _) =
      ((⨂ₜ[ℂ] i, Function.subtypeNeLift k m x i : ⨂[ℂ] i, H i) :
        UniformSpace.Completion (⨂[ℂ] i, H i)) := by
  rw [piTensorSingleSlotEquiv_apply, completionFactorSndEquiv_symm_coe_tmul,
    LinearIsometryEquiv.completion_apply_coe, PiTensorProduct.singleSlotInsertIsometry_tmul_tprod]

@[simp]
theorem piTensorSingleSlotEquiv_symm_coe_tprod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (k : ι) (x : ∀ i, H i) :
    (piTensorSingleSlotEquiv (H := H) k).symm
        ((⨂ₜ[ℂ] i, x i : ⨂[ℂ] i, H i) : UniformSpace.Completion (⨂[ℂ] i, H i)) =
      (((x k ⊗ₜ[ℂ] ((⨂ₜ[ℂ] i : ({k}ᶜ : Set ι), x i : ⨂[ℂ] i : ({k}ᶜ : Set ι), H i) :
          UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) :
          H k ⊗[ℂ] UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i)) :
        UniformSpace.Completion _) := by
  refine (piTensorSingleSlotEquiv (H := H) k).symm_apply_eq.mpr ?_
  rw [piTensorSingleSlotEquiv_coe_tmul_tprod, Function.subtypeNeLift_restriction_eq_update,
    Function.update_eq_self]

end FactorCompletion

/-! ### 2. Single-slot operator lifts, partial-trace marginals, and product operators -/

section SingleSlotAndProduct

private abbrev tcSub' (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    Submodule ℂ (E →L[ℂ] F) :=
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule

private abbrev tcSub (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Submodule ℂ (H →L[ℂ] H) :=
  tcSub' H H

private theorem mem_tc_comp_left {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {T : E →L[ℂ] F} (hT : T ∈ tcSub' E F) :
    L ∘L T ∈ tcSub' E G := by
  have hT' : T.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hT)
  have hle : (L ∘L T ∘L ContinuousLinearMap.id ℂ E).nuclearENorm ≤
      ‖L‖ₑ * T.nuclearENorm * ‖ContinuousLinearMap.id ℂ E‖ₑ :=
    ContinuousLinearMap.nuclearENorm_comp_comp_le L T (ContinuousLinearMap.id ℂ E)
  have hlt : (L ∘L T).nuclearENorm < ∞ := by
    rw [← ContinuousLinearMap.comp_id (L ∘L T)]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) hT') (by simp))
  exact TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hlt)

private theorem mem_tc_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : A ∈ tcSub H) (B : H →L[ℂ] H) :
    B ∘L A ∈ tcSub H :=
  mem_tc_comp_left B hA

private def isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) : H₂ →L[ℂ] H₂ :=
  U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap

private theorem isoConjCLM_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (x : H₂) :
    isoConjCLM U A x = U (A (U.symm x)) := by rfl

private theorem isoConjCLM_one {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    isoConjCLM U (1 : H₁ →L[ℂ] H₁) = 1 := by
  ext x; simp [isoConjCLM_apply]

private theorem isoConjCLM_comp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A B : H₁ →L[ℂ] H₁) :
    isoConjCLM U (A ∘L B) = isoConjCLM U A ∘L isoConjCLM U B := by
  ext x; simp [isoConjCLM_apply]

private theorem isoConjCLM_isoConjCLM_symm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₂ →L[ℂ] H₂) :
    isoConjCLM U (isoConjCLM U.symm A) = A := by
  ext x; simp [isoConjCLM_apply]

private theorem adjoint_isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    (isoConjCLM U A).adjoint = isoConjCLM U A.adjoint := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, isoConjCLM_apply, isoConjCLM_apply]
  calc ⟪U (A (U.symm y)), x⟫_ℂ
      = ⟪U (A (U.symm y)), U (U.symm x)⟫_ℂ := by rw [U.apply_symm_apply]
    _ = ⟪A (U.symm y), U.symm x⟫_ℂ := U.inner_map_map _ _
    _ = ⟪U.symm y, A.adjoint (U.symm x)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right A _ _).symm
    _ = ⟪U (U.symm y), U (A.adjoint (U.symm x))⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪y, U (A.adjoint (U.symm x))⟫_ℂ := by rw [U.apply_symm_apply]

private theorem isoConjCLM_mem_traceClass {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {A : H₁ →L[ℂ] H₁} (hA : A ∈ tcSub H₁) :
    isoConjCLM U A ∈ tcSub H₂ := by
  have hA' : A.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hA)
  have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le
    U.toLinearIsometry.toContinuousLinearMap A U.symm.toLinearIsometry.toContinuousLinearMap
  have hlt : (isoConjCLM U A).nuclearENorm < ∞ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) hA') (by simp))
  exact TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hlt)

private theorem operatorTrace_isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {A : H₁ →L[ℂ] H₁} (hA : A ∈ tcSub H₁) :
    (isoConjCLM U A).operatorTrace = A.operatorTrace := by
  let T : H₁ →L[ℂ] H₂ := U.toLinearIsometry.toContinuousLinearMap ∘L A
  have hT : T ∈ tcSub' H₁ H₂ := mem_tc_comp_left U.toLinearIsometry.toContinuousLinearMap hA
  have hcomm := ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hT
    U.symm.toLinearIsometry.toContinuousLinearMap
  have hcancel :
      U.symm.toLinearIsometry.toContinuousLinearMap ∘L T = A := by
    ext x; simp [T]
  rw [hcancel] at hcomm
  exact hcomm.symm

private theorem isPositive_isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₁} (hA : A.IsPositive) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (isoConjCLM U A).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff'] at hA ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_isoConjCLM,
      ← ContinuousLinearMap.star_eq_adjoint, hA.1.star_eq]
  · rw [isoConjCLM_apply]
    have hpos := hA.2 (U.symm x)
    rwa [← U.inner_map_map, U.apply_symm_apply] at hpos

private theorem ext_completion_tprod {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {T₁ T₂ : UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ] M}
    (h : ∀ x : ∀ i, H i,
      T₁ ((⨂ₜ[ℂ] i, x i : ⨂[ℂ] i, H i) : UniformSpace.Completion (⨂[ℂ] i, H i)) =
      T₂ ((⨂ₜ[ℂ] i, x i : ⨂[ℂ] i, H i) : UniformSpace.Completion (⨂[ℂ] i, H i))) :
    T₁ = T₂ := by
  ext Ψ
  induction Ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq T₁.continuous T₂.continuous
  | ih z =>
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x => simp only [UniformSpace.Completion.coe_smul, map_smul, h x]
    | add _ _ hz₁ hz₂ => simp only [UniformSpace.Completion.coe_add, map_add, hz₁, hz₂]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- Embedding of an operator `A : H k →L[ℂ] H k` into the `k`-th tensor slot of
`UniformSpace.Completion (⨂[ℂ] i, H i)`. -/
def piTensorLiftOp (k : ι) (A : H k →L[ℂ] H k) :
    UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ] UniformSpace.Completion (⨂[ℂ] i, H i) :=
  (piTensorSingleSlotEquiv k).toLinearIsometry.toContinuousLinearMap ∘L
    (A.completionTensor
      (1 : UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i) →L[ℂ]
        UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) ∘L
    (piTensorSingleSlotEquiv k).symm.toLinearIsometry.toContinuousLinearMap

theorem piTensorLiftOp_def (k : ι) (A : H k →L[ℂ] H k) :
    piTensorLiftOp (H := H) k A =
      (piTensorSingleSlotEquiv k).toLinearIsometry.toContinuousLinearMap ∘L
        (A.completionTensor
          (1 : UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i) →L[ℂ]
            UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) ∘L
        (piTensorSingleSlotEquiv k).symm.toLinearIsometry.toContinuousLinearMap := by
  rfl

private theorem piTensorLiftOp_eq_isoConjCLM (k : ι) (A : H k →L[ℂ] H k) :
    piTensorLiftOp (H := H) k A =
      isoConjCLM (piTensorSingleSlotEquiv k)
        (A.completionTensor
          (1 : UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i) →L[ℂ]
            UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) := by
  rfl

@[simp]
theorem piTensorLiftOp_coe_tprod (k : ι) (A : H k →L[ℂ] H k) (x : ∀ i, H i) :
    piTensorLiftOp k A ((⨂ₜ[ℂ] i, x i : ⨂[ℂ] i, H i) : UniformSpace.Completion (⨂[ℂ] i, H i)) =
      ((⨂ₜ[ℂ] i, Function.update x k (A (x k)) i : ⨂[ℂ] i, H i) :
        UniformSpace.Completion (⨂[ℂ] i, H i)) := by
  rw [piTensorLiftOp_eq_isoConjCLM, isoConjCLM_apply, piTensorSingleSlotEquiv_symm_coe_tprod,
    ContinuousLinearMap.completionTensor_coe_tmul, one_apply_eq_self,
    piTensorSingleSlotEquiv_coe_tmul_tprod, Function.subtypeNeLift_restriction_eq_update]

@[simp]
theorem piTensorLiftOp_one (k : ι) :
    piTensorLiftOp (H := H) k (1 : H k →L[ℂ] H k) = 1 := by
  rw [piTensorLiftOp_eq_isoConjCLM, ContinuousLinearMap.completionTensor_one_one, isoConjCLM_one]

theorem piTensorLiftOp_comp (k : ι) (A B : H k →L[ℂ] H k) :
    piTensorLiftOp k (A ∘L B) = piTensorLiftOp k A ∘L piTensorLiftOp k B := by
  rw [piTensorLiftOp_eq_isoConjCLM, piTensorLiftOp_eq_isoConjCLM, piTensorLiftOp_eq_isoConjCLM,
    ← isoConjCLM_comp, ← ContinuousLinearMap.completionTensor_comp,
    show (1 : UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i) →L[ℂ] _) ∘L 1 = 1 from rfl]

theorem piTensorLiftOp_mul (k : ι) (A B : H k →L[ℂ] H k) :
    piTensorLiftOp k (A * B) = piTensorLiftOp k A * piTensorLiftOp k B :=
  piTensorLiftOp_comp k A B

theorem commute_piTensorLiftOp {j k : ι} (hjk : j ≠ k)
    (A : H j →L[ℂ] H j) (B : H k →L[ℂ] H k) :
    Commute (piTensorLiftOp j A) (piTensorLiftOp k B) :=
  ext_completion_tprod fun x ↦ by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      piTensorLiftOp_coe_tprod, Function.update_of_ne hjk, Function.update_of_ne hjk.symm]
    congr 2
    exact funext fun i ↦ by
      by_cases hij : i = j <;> by_cases hik : i = k
      · exact (hjk (hij.symm.trans hik)).elim
      · subst hij; simp [hjk]
      · subst hik; simp [hjk.symm]
      · simp [hij, hik]

section CompleteFactors

variable [∀ i, CompleteSpace (H i)]

@[simp]
theorem piTensorLiftOp_adjoint (k : ι) (A : H k →L[ℂ] H k) :
    (piTensorLiftOp k A).adjoint = piTensorLiftOp k A.adjoint := by
  rw [piTensorLiftOp_eq_isoConjCLM, piTensorLiftOp_eq_isoConjCLM, adjoint_isoConjCLM,
    ContinuousLinearMap.adjoint_completionTensor, ContinuousLinearMap.adjoint_one]

private def conjSymmCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₂ →L[ℂ] H₂) : H₁ →L[ℂ] H₁ :=
  U.symm.toLinearIsometry.toContinuousLinearMap ∘L A ∘L U.toLinearIsometry.toContinuousLinearMap

private theorem conjSymmCLM_eq_isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₂ →L[ℂ] H₂) :
    conjSymmCLM U A = isoConjCLM U.symm A := by
  ext x; rfl

private theorem conjSymmCLM_mem_traceClass {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {A : H₂ →L[ℂ] H₂} (hA : A ∈ tcSub H₂) :
    conjSymmCLM U A ∈ tcSub H₁ := by
  rw [conjSymmCLM_eq_isoConjCLM]
  exact isoConjCLM_mem_traceClass U.symm hA

theorem piTensorLiftOp_isSelfAdjoint {k : ι} {A : H k →L[ℂ] H k} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (piTensorLiftOp k A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', piTensorLiftOp_adjoint, hA.adjoint_eq]

omit [∀ i, CompleteSpace (H i)] in
private theorem piTensorSingleSlotConj_mem_traceClass (k : ι)
    {ρ : UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] i, H i)}
    (hρ : ρ ∈ tcSub (UniformSpace.Completion (⨂[ℂ] i, H i))) :
    conjSymmCLM (piTensorSingleSlotEquiv (H := H) k) ρ ∈
      tcSub (UniformSpace.Completion
        (H k ⊗[ℂ] UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) := by
  have hρ' : ρ.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hρ)
  have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le
    (piTensorSingleSlotEquiv (H := H) k).symm.toLinearIsometry.toContinuousLinearMap ρ
    (piTensorSingleSlotEquiv (H := H) k).toLinearIsometry.toContinuousLinearMap
  have hlt : (conjSymmCLM (piTensorSingleSlotEquiv (H := H) k) ρ).nuclearENorm < ∞ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hρ') (by simp))
  exact TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hlt)

/-- Partial-trace marginal `ρ_k = Tr_{-k}(ρ) : H k →L[ℂ] H k` for a trace-class operator `ρ`
on `UniformSpace.Completion (⨂[ℂ] i, H i)` (returning `0` outside the trace-class ideal). -/
def piTensorMarginalOp (k : ι)
    (ρ : UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] i, H i)) : H k →L[ℂ] H k :=
  @dite _ (ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (UniformSpace.Completion (⨂[ℂ] i, H i))
      (UniformSpace.Completion (⨂[ℂ] i, H i))).finiteSubmodule)
    (Classical.propDecidable _)
    (fun hρ ↦
      (PaperLib.OperatorDilation.partialTraceFirstCLM
        ⟨conjSymmCLM (piTensorSingleSlotEquiv k) ρ,
          piTensorSingleSlotConj_mem_traceClass k hρ⟩).toContinuousLinearMap)
    (fun _ ↦ 0)

theorem piTensorMarginalOp_eq_zero_of_not_mem_traceClass (k : ι)
    {ρ : UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] i, H i)}
    (hρ : ρ ∉ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (UniformSpace.Completion (⨂[ℂ] i, H i))
      (UniformSpace.Completion (⨂[ℂ] i, H i))).finiteSubmodule) :
    piTensorMarginalOp k ρ = 0 := by
  dsimp only [piTensorMarginalOp]
  exact dite_eq_right hρ

private theorem piTensorMarginalOp_eq_of_mem_traceClass_aux (k : ι)
    {ρ : UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] i, H i)}
    (hρ : ρ ∈ tcSub (UniformSpace.Completion (⨂[ℂ] i, H i))) :
    piTensorMarginalOp k ρ =
      (PaperLib.OperatorDilation.partialTraceFirstCLM
        ⟨conjSymmCLM (piTensorSingleSlotEquiv k) ρ,
          piTensorSingleSlotConj_mem_traceClass k hρ⟩).toContinuousLinearMap := by
  dsimp only [piTensorMarginalOp]
  exact dite_eq_left hρ

theorem piTensorMarginalOp_mem_traceClass (k : ι)
    {ρ : UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] i, H i)}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (UniformSpace.Completion (⨂[ℂ] i, H i))
      (UniformSpace.Completion (⨂[ℂ] i, H i))).finiteSubmodule) :
    piTensorMarginalOp k ρ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (H k) (H k)).finiteSubmodule := by
  rw [piTensorMarginalOp_eq_of_mem_traceClass_aux k hρ]
  exact TauCeti.OperatorGauge.Carrier.mem_finiteSubmodule _

theorem operatorTrace_comp_piTensorMarginalOp (k : ι)
    {ρ : UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] i, H i)}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (UniformSpace.Completion (⨂[ℂ] i, H i))
      (UniformSpace.Completion (⨂[ℂ] i, H i))).finiteSubmodule)
    (A : H k →L[ℂ] H k) :
    (A ∘L piTensorMarginalOp k ρ).operatorTrace = (piTensorLiftOp k A ∘L ρ).operatorTrace := by
  let U := piTensorSingleSlotEquiv (H := H) k
  let ρ' : PaperLib.OperatorIdeal.TraceClassEnd
      (UniformSpace.Completion
        (H k ⊗[ℂ] UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) :=
    ⟨conjSymmCLM U ρ, conjSymmCLM_mem_traceClass U hρ⟩
  rw [piTensorMarginalOp_eq_of_mem_traceClass_aux k hρ,
    ← PaperLib.OperatorIdeal.toContinuousLinearMap_mulLeftCLM A
      (PaperLib.OperatorDilation.partialTraceFirstCLM ρ'),
    ← TauCeti.traceClassTraceCLM_apply,
    PaperLib.OperatorDilation.traceClassTraceCLM_mulLeft_partialTraceFirstCLM,
    TauCeti.traceClassTraceCLM_apply, PaperLib.OperatorIdeal.toContinuousLinearMap_mulLeftCLM]
  change (A.completionTensor 1 ∘L conjSymmCLM U ρ).operatorTrace = _
  rw [conjSymmCLM_eq_isoConjCLM,
    ← operatorTrace_isoConjCLM U (mem_tc_left (isoConjCLM_mem_traceClass U.symm hρ) _),
    isoConjCLM_comp, isoConjCLM_isoConjCLM_symm]
  rfl

omit [∀ i, CompleteSpace (H i)] in
private theorem isDensityState_isoConj_symm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {ρ : H₂ →L[ℂ] H₂} (hρ : IsDensityOp ρ)
    (hmem : conjSymmCLM U ρ ∈ tcSub H₁) :
    PaperLib.OperatorIdeal.IsDensityState
      (⟨conjSymmCLM U ρ, hmem⟩ : PaperLib.OperatorIdeal.TraceClassEnd H₁) := by
  rw [PaperLib.OperatorIdeal.isDensityState_iff, PaperLib.OperatorIdeal.isTraceClassPositive_iff,
    TauCeti.traceClassTraceCLM_apply]
  have hρ'_eq : conjSymmCLM U ρ = isoConjCLM U.symm ρ := conjSymmCLM_eq_isoConjCLM U ρ
  refine ⟨?_, ?_⟩
  · change (conjSymmCLM U ρ).IsPositive
    rw [hρ'_eq]
    exact isPositive_isoConjCLM hρ.isPositive U.symm
  · change (conjSymmCLM U ρ).operatorTrace = 1
    rw [hρ'_eq]
    exact (operatorTrace_isoConjCLM U.symm hρ.mem_traceClass).trans hρ.operatorTrace

theorem isDensityOp_piTensorMarginalOp (k : ι)
    {ρ : UniformSpace.Completion (⨂[ℂ] i, H i) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] i, H i)}
    (hρ : IsDensityOp ρ) : IsDensityOp (piTensorMarginalOp k ρ) := by
  let ρ' : PaperLib.OperatorIdeal.TraceClassEnd
      (UniformSpace.Completion
        (H k ⊗[ℂ] UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))) :=
    ⟨conjSymmCLM (piTensorSingleSlotEquiv (H := H) k) ρ,
      piTensorSingleSlotConj_mem_traceClass k hρ.mem_traceClass⟩
  have hmarg_ds := PaperLib.OperatorDilation.isDensityState_partialTraceFirstCLM
    (isDensityState_isoConj_symm (piTensorSingleSlotEquiv (H := H) k) hρ
      (piTensorSingleSlotConj_mem_traceClass k hρ.mem_traceClass))
  rw [PaperLib.OperatorIdeal.isDensityState_iff, PaperLib.OperatorIdeal.isTraceClassPositive_iff,
    TauCeti.traceClassTraceCLM_apply] at hmarg_ds
  have hmarg_eq : piTensorMarginalOp k ρ =
      (PaperLib.OperatorDilation.partialTraceFirstCLM ρ').toContinuousLinearMap :=
    piTensorMarginalOp_eq_of_mem_traceClass_aux k hρ.mem_traceClass
  rw [isDensityOp_def, hmarg_eq]
  exact ⟨hmarg_ds.1, TauCeti.OperatorGauge.Carrier.mem_finiteSubmodule _, hmarg_ds.2⟩

end CompleteFactors

/-- Finite tensor product operator `⨂ k, σ k = ∏ k, piTensorLiftOp k (σ k)` on
`UniformSpace.Completion (⨂[ℂ] k, H k)`. -/
def piTensorProdOp (σ : ∀ k : ι, H k →L[ℂ] H k) :
    UniformSpace.Completion (⨂[ℂ] k, H k) →L[ℂ] UniformSpace.Completion (⨂[ℂ] k, H k) :=
  Finset.univ.noncommProd (fun k ↦ piTensorLiftOp k (σ k))
    (fun j _ k _ hjk ↦ commute_piTensorLiftOp hjk (σ j) (σ k))

theorem piTensorProdOp_def (σ : ∀ k : ι, H k →L[ℂ] H k) :
    piTensorProdOp σ =
      Finset.univ.noncommProd (fun k ↦ piTensorLiftOp k (σ k))
        (fun j _ k _ hjk ↦ commute_piTensorLiftOp hjk (σ j) (σ k)) := by
  rfl

private theorem finset_noncommProd_piTensorLiftOp_coe_tprod (s : Finset ι)
    (σ : ∀ k : ι, H k →L[ℂ] H k) (x : ∀ k : ι, H k) :
    s.noncommProd (fun k ↦ piTensorLiftOp k (σ k))
        (fun j _ k _ hjk ↦ commute_piTensorLiftOp hjk (σ j) (σ k))
        ((⨂ₜ[ℂ] k, x k : ⨂[ℂ] k, H k) : UniformSpace.Completion (⨂[ℂ] k, H k)) =
      ((⨂ₜ[ℂ] k, if k ∈ s then σ k (x k) else x k : ⨂[ℂ] k, H k) :
        UniformSpace.Completion (⨂[ℂ] k, H k)) := by
  induction s using Finset.induction with
  | empty =>
    have h0 : (∅ : Finset ι).noncommProd (fun k ↦ piTensorLiftOp k (σ k))
        (fun j _ k _ hjk ↦ commute_piTensorLiftOp hjk (σ j) (σ k)) = 1 :=
      Finset.noncommProd_empty _ _
    rw [h0, one_apply_eq_self]
    simp only [Finset.notMem_empty, ↓reduceIte]
  | @insert k s hk ih =>
    have hcomm : (↑(insert k s) : Set ι).Pairwise
        (Function.onFun Commute fun j ↦ piTensorLiftOp j (σ j)) :=
      fun a _ b _ hab ↦ commute_piTensorLiftOp hab (σ a) (σ b)
    rw [Finset.noncommProd_insert_of_notMem s k _ hcomm hk, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ih, piTensorLiftOp_coe_tprod]
    congr 2
    refine funext fun i ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik]

@[simp]
theorem piTensorProdOp_coe_tprod (σ : ∀ k : ι, H k →L[ℂ] H k) (x : ∀ k : ι, H k) :
    piTensorProdOp σ ((⨂ₜ[ℂ] k, x k : ⨂[ℂ] k, H k) : UniformSpace.Completion (⨂[ℂ] k, H k)) =
      ((⨂ₜ[ℂ] k, σ k (x k) : ⨂[ℂ] k, H k) : UniformSpace.Completion (⨂[ℂ] k, H k)) := by
  simpa [piTensorProdOp_def] using finset_noncommProd_piTensorLiftOp_coe_tprod Finset.univ σ x

theorem isSelfAdjoint_piTensorProdOp [∀ k, CompleteSpace (H k)]
    {σ : ∀ k : ι, H k →L[ℂ] H k} (hσ : ∀ k, IsSelfAdjoint (σ k)) :
    IsSelfAdjoint (piTensorProdOp σ) := by
  rw [piTensorProdOp_def]
  have haux : ∀ s : Finset ι,
      IsSelfAdjoint (s.noncommProd (fun k ↦ piTensorLiftOp k (σ k))
        (fun j _ k _ hjk ↦ commute_piTensorLiftOp hjk (σ j) (σ k))) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h0 : (∅ : Finset ι).noncommProd (fun k ↦ piTensorLiftOp k (σ k))
          (fun j _ k _ hjk ↦ commute_piTensorLiftOp hjk (σ j) (σ k)) = 1 :=
        Finset.noncommProd_empty _ _
      rw [h0]
      exact IsSelfAdjoint.one _
    | @insert k s hk ih =>
      have hcomm1 : (↑(insert k s) : Set ι).Pairwise
          (Function.onFun Commute fun j ↦ piTensorLiftOp j (σ j)) :=
        fun a _ b _ hab ↦ commute_piTensorLiftOp hab (σ a) (σ b)
      have hcomm : Commute (piTensorLiftOp k (σ k))
          (s.noncommProd (fun j ↦ piTensorLiftOp j (σ j))
            (fun j _ l _ hjl ↦ commute_piTensorLiftOp hjl (σ j) (σ l))) := by
        clear ih hcomm1
        induction s using Finset.induction with
        | empty =>
          have h0 : (∅ : Finset ι).noncommProd (fun j ↦ piTensorLiftOp j (σ j))
              (fun j _ l _ hjl ↦ commute_piTensorLiftOp hjl (σ j) (σ l)) = 1 :=
            Finset.noncommProd_empty _ _
          rw [h0]; exact Commute.one_right _
        | @insert j s' hj ih' =>
          have hcomm2 : (↑(insert j s') : Set ι).Pairwise
              (Function.onFun Commute fun l ↦ piTensorLiftOp l (σ l)) :=
            fun a _ b _ hab ↦ commute_piTensorLiftOp hab (σ a) (σ b)
          rw [Finset.noncommProd_insert_of_notMem s' j _ hcomm2 hj]
          have hjk : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_insert_self j s')
          have hk' : k ∉ s' := fun h ↦ hk (Finset.mem_insert_of_mem h)
          exact (commute_piTensorLiftOp hjk (σ k) (σ j)).mul_right (ih' hk')
      rw [Finset.noncommProd_insert_of_notMem s k _ hcomm1 hk, IsSelfAdjoint, star_mul, ih.star_eq,
        (piTensorLiftOp_isSelfAdjoint (hσ k)).star_eq, hcomm.eq]
  exact haux Finset.univ

end SingleSlotAndProduct

/-! ### 3. Product Hilbert bases and density-operator preservation -/

section ProductBasisAndDensity

private theorem orthonormal_piTensorProduct_coe {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)] {κ : ι → Type*}
    (B : ∀ k, HilbertBasis (κ k) ℂ (H k)) :
    Orthonormal ℂ fun r : ∀ k, κ k ↦
      ((⨂ₜ[ℂ] k, B k (r k) : ⨂[ℂ] k, H k) : UniformSpace.Completion (⨂[ℂ] k, H k)) := by
  classical
  have hon := Orthonormal.piTensorProduct fun k ↦ (B k).orthonormal
  rw [orthonormal_iff_ite] at hon ⊢
  intro r s
  rw [UniformSpace.Completion.inner_coe]
  exact hon r s

private theorem orthogonal_span_range_piTensorProduct_coe_eq_bot {ι : Type*} [Fintype ι]
    {H : ι → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    {κ : ι → Type*} (B : ∀ k, HilbertBasis (κ k) ℂ (H k)) :
    (Submodule.span ℂ (Set.range fun r : ∀ k, κ k ↦
      ((⨂ₜ[ℂ] k, B k (r k) : ⨂[ℂ] k, H k) :
        UniformSpace.Completion (⨂[ℂ] k, H k))))ᗮ = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
  rw [Submodule.mem_orthogonal] at hh
  have hpure : ∀ S : Finset ι, ∀ x : ∀ k, H k,
      (∀ k ∉ S, ∃ c, x k = B k c) →
        ⟪h, ((⨂ₜ[ℂ] k, x k : ⨂[ℂ] k, H k) : UniformSpace.Completion (⨂[ℂ] k, H k))⟫_ℂ =
          0 := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro x hx
      choose r hr using fun k ↦ hx k (Finset.notMem_empty k)
      rw [show x = fun k ↦ B k (r k) from funext hr]
      exact inner_eq_zero_symm.mp (hh _ (Submodule.subset_span ⟨r, rfl⟩))
    | @insert k S hk ih =>
      intro x hx
      let w₀ : UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i) :=
        ((⨂ₜ[ℂ] i : ({k}ᶜ : Set ι), x i : ⨂[ℂ] i : ({k}ᶜ : Set ι), H i) :
          UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i))
      let slotMap : H k →L[ℂ] UniformSpace.Completion (⨂[ℂ] i, H i) :=
        (piTensorSingleSlotEquiv k).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((UniformSpace.Completion.toComplL (S := ℂ)).comp
            ((TensorProduct.mkL ℂ (H k) _).flip w₀))
      have hslot (u : H k) :
          slotMap u =
            ((⨂ₜ[ℂ] i, Function.update x k u i : ⨂[ℂ] i, H i) :
              UniformSpace.Completion (⨂[ℂ] i, H i)) := by
        change piTensorSingleSlotEquiv (H := H) k
          ((u ⊗ₜ[ℂ] w₀ : H k ⊗[ℂ] UniformSpace.Completion (⨂[ℂ] i : ({k}ᶜ : Set ι), H i)) :
            UniformSpace.Completion _) = _
        rw [piTensorSingleSlotEquiv_coe_tmul_tprod, Function.subtypeNeLift_restriction_eq_update]
      have hzero : HasSum (fun _ : κ k ↦ (0 : ℂ)) (((innerSL ℂ h).comp slotMap) (x k)) := by
        refine (((B k).hasSum_repr (x k)).mapL ((innerSL ℂ h).comp slotMap)).congr_fun fun c ↦ ?_
        have hupd : ⟪h, ((⨂ₜ[ℂ] i, Function.update x k (B k c) i : ⨂[ℂ] i, H i) :
            UniformSpace.Completion (⨂[ℂ] i, H i))⟫_ℂ = 0 := by
          refine ih _ fun i hi ↦ ?_
          rcases eq_or_ne i k with rfl | hik
          · exact ⟨c, Function.update_self ..⟩
          · simpa [hik] using hx i (by simp [hik, hi])
        simp [hslot, hupd]
      have hval := (hasSum_zero.unique hzero).symm
      simpa [hslot, Function.update_eq_self] using hval
  have hcomp : ∀ Ψ : UniformSpace.Completion (⨂[ℂ] k, H k), ⟪h, Ψ⟫_ℂ = 0 := by
    intro Ψ
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (innerSL ℂ h).continuous continuous_const
    | ih z =>
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c x =>
        rw [UniformSpace.Completion.coe_smul, inner_smul_right,
          hpure Finset.univ x (by simp), mul_zero]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [UniformSpace.Completion.coe_add, inner_add_right, hz₁, hz₂, add_zero]
  exact inner_self_eq_zero.mp (hcomp h)

/-- Product Hilbert basis of `UniformSpace.Completion (⨂[ℂ] k, H k)` induced by factorwise
Hilbert bases `B k : HilbertBasis (κ k) ℂ (H k)`. -/
def piHilbertBasis {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    {κ : ι → Type*} (B : ∀ k, HilbertBasis (κ k) ℂ (H k)) :
    HilbertBasis (∀ k, κ k) ℂ (UniformSpace.Completion (⨂[ℂ] k, H k)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_piTensorProduct_coe B)
    (orthogonal_span_range_piTensorProduct_coe_eq_bot B)

@[simp]
theorem piHilbertBasis_apply {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    {κ : ι → Type*} (B : ∀ k, HilbertBasis (κ k) ℂ (H k)) (r : ∀ k, κ k) :
    piHilbertBasis B r =
      ((⨂ₜ[ℂ] k, B k (r k) : ⨂[ℂ] k, H k) : UniformSpace.Completion (⨂[ℂ] k, H k)) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) r

@[simp]
theorem piHilbertBasis_repr_coe_tprod {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    {κ : ι → Type*} (B : ∀ k, HilbertBasis (κ k) ℂ (H k)) (x : ∀ k, H k) (r : ∀ k, κ k) :
    (piHilbertBasis B).repr
        ((⨂ₜ[ℂ] k, x k : ⨂[ℂ] k, H k) : UniformSpace.Completion (⨂[ℂ] k, H k)) r =
      ∏ k, (B k).repr (x k) (r k) := by
  rw [HilbertBasis.repr_apply_apply, piHilbertBasis_apply, UniformSpace.Completion.inner_coe,
    PiTensorProduct.inner_tprod]
  exact Finset.prod_congr rfl fun k _ ↦ (HilbertBasis.repr_apply_apply (B k) (x k) (r k)).symm

theorem piTensorProdOp_piHilbertBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    {κ : ι → Type*} (B : ∀ k, HilbertBasis (κ k) ℂ (H k))
    {σ : ∀ k, H k →L[ℂ] H k} {ν : ∀ k, κ k → ℝ}
    (hB : ∀ k m, σ k (B k m) = (ν k m : ℂ) • B k m) (r : ∀ k, κ k) :
    piTensorProdOp σ (piHilbertBasis B r) =
      ((∏ k, ν k (r k) : ℝ) : ℂ) • piHilbertBasis B r := by
  rw [piHilbertBasis_apply, piTensorProdOp_coe_tprod]
  simp_rw [hB]
  rw [show (⨂ₜ[ℂ] k, (ν k (r k) : ℂ) • B k (r k) : ⨂[ℂ] k, H k) =
      (∏ k, (ν k (r k) : ℂ)) • ⨂ₜ[ℂ] k, B k (r k) from
    (PiTensorProduct.tprod ℂ).map_smul_univ (fun k ↦ (ν k (r k) : ℂ)) (fun k ↦ B k (r k)),
    UniformSpace.Completion.coe_smul, Complex.ofReal_prod]

private theorem hasSum_fin_prod_of_nonneg : ∀ {n : ℕ} {κ : Fin n → Type*}
    {ν : ∀ k, κ k → ℝ}, (∀ k m, 0 ≤ ν k m) → (∀ k, HasSum (ν k) 1) →
      HasSum (fun r : ∀ k, κ k ↦ ∏ k, ν k (r k)) 1
  | 0, κ, _, _, _ => by
      have : Unique (∀ k : Fin 0, κ k) := Pi.uniqueOfIsEmpty _
      simp [hasSum_unique]
  | n + 1, κ, ν, h0, hsum => by
      have ih := hasSum_fin_prod_of_nonneg (fun j ↦ h0 j.succ) (fun j ↦ hsum j.succ)
      have hpair := (hsum 0).mul ih (Summable.mul_of_nonneg (hsum 0).summable ih.summable (h0 0)
        fun w ↦ Finset.prod_nonneg fun j _ ↦ h0 j.succ (w j))
      rw [mul_one, ← (Fin.consEquiv κ).hasSum_iff] at *
      exact hpair.congr_fun fun p ↦ by simp [Fin.prod_univ_succ]

private theorem hasSum_pi_prod_of_nonneg {ι : Type*} [Fintype ι] {κ : ι → Type*}
    {ν : ∀ k, κ k → ℝ} (h0 : ∀ k m, 0 ≤ ν k m) (hsum : ∀ k, HasSum (ν k) 1) :
    HasSum (fun r : ∀ k, κ k ↦ ∏ k, ν k (r k)) 1 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : (∀ k : ι, κ k) ≃ (∀ j : Fin (Fintype.card ι), κ (e.symm j)) :=
    Equiv.piCongrLeft' κ e
  have hfin := hasSum_fin_prod_of_nonneg (κ := fun j ↦ κ (e.symm j))
    (ν := fun j m ↦ ν (e.symm j) m) (fun j m ↦ h0 (e.symm j) m) (fun j ↦ hsum (e.symm j))
  have h2 := Φ.hasSum_iff.mpr hfin
  refine h2.congr_fun fun r ↦ ?_
  simp only [Function.comp_apply, Φ, Equiv.piCongrLeft'_apply]
  exact (e.symm.prod_comp fun k ↦ ν k (r k)).symm

/-- Finite tensor products of density operators on arbitrary complete complex Hilbert spaces are
density operators on `UniformSpace.Completion (⨂[ℂ] k, H k)`. -/
theorem isDensityOp_piTensorProdOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    [∀ k, CompleteSpace (H k)] {σ : ∀ k : ι, H k →L[ℂ] H k}
    (hσ : ∀ k : ι, IsDensityOp (σ k)) :
    IsDensityOp (piTensorProdOp σ) := by
  choose κ B ν hν0 _ hsum hB using fun k : ι ↦ exists_eigenbasis_of_isDensityOp (hσ k)
  let E := piHilbertBasis B
  let N (r : ∀ k : ι, κ k) := ∏ k, ν k (r k)
  have hE (r) : piTensorProdOp σ (E r) = (N r : ℂ) • E r :=
    piTensorProdOp_piHilbertBasis_apply B hB r
  have hprod_sa := isSelfAdjoint_piTensorProdOp fun k ↦ (hσ k).isSelfAdjoint
  have hprod_pos : (piTensorProdOp σ).IsPositive :=
    isPositive_of_eigenbasis hprod_sa E (fun r ↦ Finset.prod_nonneg fun k _ ↦ hν0 k (r k)) hE
  have hsum_N : HasSum N 1 := hasSum_pi_prod_of_nonneg hν0 hsum
  let S := cfc Real.sqrt (piTensorProdOp σ)
  have hSS : S ∘L S = piTensorProdOp σ := by
    change S * S = piTensorProdOp σ
    rw [← cfc_mul Real.sqrt Real.sqrt (piTensorProdOp σ) Real.continuous_sqrt.continuousOn
        Real.continuous_sqrt.continuousOn,
      cfc_congr fun x hx ↦ Real.mul_self_sqrt ((StarOrderedRing.nonneg_iff_spectrum_nonneg _
        hprod_sa).mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hprod_pos) x hx),
      cfc_id' ℝ _ hprod_sa]
  have hS_adj : S.adjoint = S := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (cfc_predicate Real.sqrt (piTensorProdOp σ)).star_eq]
  have hdiagC (r) : ⟪E r, piTensorProdOp σ (E r)⟫_ℂ = (N r : ℂ) := by
    rw [hE r, inner_smul_right, inner_self_eq_norm_sq_to_K, E.orthonormal.1 r]
    simp
  have hdiag (r) : ‖S (E r)‖ ^ 2 = N r := Complex.ofReal_injective <| by
    rw [show ((‖S (E r)‖ ^ 2 : ℝ) : ℂ) = ⟪S (E r), S (E r)⟫_ℂ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast,
      ← ContinuousLinearMap.adjoint_inner_right, hS_adj, ← ContinuousLinearMap.comp_apply,
      hSS, hdiagC]
  have hS_HS : S.IsHilbertSchmidt := (S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top E).mpr
    ((S.hilbertSchmidtEnergy_ne_top_iff_memℓp E).mpr (memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hdiag] using hsum_N.summable)))
  have hmem : piTensorProdOp σ ∈ tcSub (UniformSpace.Completion (⨂[ℂ] k, H k)) :=
    hSS ▸ hS_HS.comp_mem_traceClass hS_HS
  have htr : (piTensorProdOp σ).operatorTrace = 1 := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem E]
    simp_rw [hdiagC]
    simpa using (hsum_N.mapL Complex.ofRealCLM).tsum_eq
  rw [isDensityOp_def]
  exact ⟨hprod_pos, hmem, htr⟩

end ProductBasisAndDensity

end Papers.arxiv_2102_06708
