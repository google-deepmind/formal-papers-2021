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

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Papers.arxiv_2102_06708.CoherentStates
public import Papers.arxiv_2102_06708.ThermalStates
public import Papers.arxiv_2102_06708.WignerMoyal

import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import PaperLib.Analysis.SeipSamplingInterpolation.BargmannTransform
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Parseval

/-!
# Unitary Operator Conjugation, Eigenvalue Functional Calculus, and Fock-Diagonal Operators

This module develops unitary conjugation of bounded and trace-class operators on arbitrary complex
Hilbert spaces, continuous functional calculus evaluation on eigenvectors, and convergent diagonal
trace-class operators in the multi-mode Fock number basis `fockBasis n` on `BosonFockSpace n`,
providing operator-theoretic foundations for Sections 4–6 of K. R. Parthasarathy,
*"A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states"*,
`arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».conjCLM`, `Papers.«arxiv-2102.06708».conjStarAlgHom`,
  `Papers.«arxiv-2102.06708».cfc_conjCLM`:
  unitary conjugation $U A U^{-1}$ on a complex Hilbert space and commutation with `cfc`.
* `Papers.«arxiv-2102.06708».conjCLM_mem_traceClass`,
  `Papers.«arxiv-2102.06708».operatorTrace_conjCLM`,
  `Papers.«arxiv-2102.06708».IsPositive.conjCLM`,
  `Papers.«arxiv-2102.06708».IsDensityOp.conjCLM`:
  preservation of trace-class membership, operator trace, positivity, and `IsDensityOp` under
  unitary conjugation.
* `Papers.«arxiv-2102.06708».IsSelfAdjoint.cfc_apply_of_apply_eq_smul`:
  continuous functional calculus acts by $f(\lambda)$ on an eigenvector of a self-adjoint operator
  with real eigenvalue $\lambda$.
* `Papers.«arxiv-2102.06708».fockDiagOp`,
  `Papers.«arxiv-2102.06708».hasSum_fockDiagOp`,
  `Papers.«arxiv-2102.06708».fockDiagOp_mem_traceClass`,
  `Papers.«arxiv-2102.06708».fockDiagOp_apply_fockBasis`,
  `Papers.«arxiv-2102.06708».isSelfAdjoint_fockDiagOp`,
  `Papers.«arxiv-2102.06708».isPositive_fockDiagOp`,
  `Papers.«arxiv-2102.06708».hasSum_operatorTrace_comp_fockDiagOp`,
  `Papers.«arxiv-2102.06708».operatorTrace_fockDiagOp`,
  `Papers.«arxiv-2102.06708».cfc_fockDiagOp`:
  diagonal trace-class operators $\sum_{\mathbf{m}} w(\mathbf{m}) \vert \mathbf{m}\rangle\langle
  \mathbf{m}\vert$ on `BosonFockSpace n`, their trace expansion, and their continuous functional
  calculus.

## Source correspondence

* Section 4, Eq. (4.1), (4.3): diagonal Fock-basis series and unitary symmetries underlying
  `thermalOp`, `prodThermalOp`, and `gaussianDensityOp` in `ThermalOperators.lean`.
* Section 5, Lemma 4 (Eq. 5.11–5.15) & Section 6, Eq. (6.4), (6.9)–(6.10):
  `cfc_conjCLM`, `operatorTrace_conjCLM`, `IsDensityOp.conjCLM`, `cfc_fockDiagOp`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Unitary conjugation and eigenvalue functional calculus on Hilbert spaces -/

/-- Unitary conjugation $U A U^{-1}$ of a bounded linear operator $A : H \to_L[\mathbb{C}] H$ by a
unitary equivalence $U : H \simeq_{li}[\mathbb{C}] H$. -/
def conjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap

theorem conjCLM_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    conjCLM U A =
      U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := by rfl

@[simp]
theorem conjCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) (x : H) :
    conjCLM U A x = U (A (U.symm x)) := by rfl

@[simp]
theorem conjCLM_refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) :
    conjCLM (LinearIsometryEquiv.refl ℂ H) A = A := by
  ext x; rfl

theorem conjCLM_trans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U₁ U₂ : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    conjCLM (U₁.trans U₂) A = conjCLM U₂ (conjCLM U₁ A) := by
  ext x; rfl

@[simp]
theorem conjCLM_symm_conjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    conjCLM U.symm (conjCLM U A) = A := by
  ext x; simp

@[simp]
theorem conjCLM_conjCLM_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    conjCLM U (conjCLM U.symm A) = A := by
  ext x; simp

theorem conjCLM_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A B : H →L[ℂ] H) :
    conjCLM U (A ∘L B) = conjCLM U A ∘L conjCLM U B := by
  ext x; simp

@[simp]
theorem conjCLM_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) :
    conjCLM U (0 : H →L[ℂ] H) = 0 := by
  ext x; simp

@[simp]
theorem conjCLM_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) :
    conjCLM U (1 : H →L[ℂ] H) = 1 := by
  ext x; simp

theorem conjCLM_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A B : H →L[ℂ] H) :
    conjCLM U (A + B) = conjCLM U A + conjCLM U B := by
  ext x; simp

theorem conjCLM_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Type*} [Monoid S] [DistribMulAction S H] [SMulCommClass ℂ S H]
    [ContinuousConstSMul S H]
    (U : H ≃ₗᵢ[ℂ] H) (c : S) (A : H →L[ℂ] H)
    (hU : ∀ y : H, U (c • y) = c • U y) :
    conjCLM U (c • A) = c • conjCLM U A := by
  ext x; simp [hU]

private theorem adjoint_linearIsometryEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪U y, x⟫_ℂ = ⟪y, U.symm x⟫_ℂ
  exact U.inner_map_eq_flip y x

theorem adjoint_conjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    (conjCLM U A).adjoint = conjCLM U A.adjoint := by
  rw [conjCLM_def, conjCLM_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_linearIsometryEquiv U,
    adjoint_linearIsometryEquiv U.symm, U.symm_symm, ContinuousLinearMap.comp_assoc]

/-- Unitary conjugation as a $\mathbb{C}$-`StarAlgHom` on `H →L[ℂ] H`. -/
def conjStarAlgHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := conjCLM U
  map_one' := conjCLM_one U
  map_mul' A B := conjCLM_comp U A B
  map_zero' := conjCLM_zero U
  map_add' A B := conjCLM_add U A B
  commutes' c := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_conjCLM]

theorem conjStarAlgHom_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    conjStarAlgHom U A = conjCLM U A := by rfl

@[simp]
theorem conjStarAlgHom_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    conjStarAlgHom U A = conjCLM U A := by rfl

private theorem continuous_conjStarAlgHom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    Continuous (conjStarAlgHom U) := by
  let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.compL ℂ H H H U.toLinearIsometry.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℂ H H H).flip U.symm.toLinearIsometry.toContinuousLinearMap)
  exact L.continuous

private theorem isSelfAdjoint_conjCLM_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    IsSelfAdjoint (conjCLM U A) ↔ IsSelfAdjoint A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.map (conjStarAlgHom U.symm)
    simpa using h'
  · exact h.map (conjStarAlgHom U)

private theorem spectrum_real_conjCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    spectrum ℝ (conjCLM U A) = spectrum ℝ A := by
  let e : (H →L[ℂ] H) ≃ₐ[ℝ] (H →L[ℂ] H) :=
    AlgEquiv.ofAlgHom
      ((conjStarAlgHom U).toAlgHom.restrictScalars ℝ)
      ((conjStarAlgHom U.symm).toAlgHom.restrictScalars ℝ)
      (AlgHom.ext fun B ↦ conjCLM_conjCLM_symm U B)
      (AlgHom.ext fun B ↦ conjCLM_symm_conjCLM U B)
  exact AlgEquiv.spectrum_eq e A

/-- Unitary equivariance of the real continuous functional calculus:
$\mathrm{cfc}\,f\,(U A U^{-1}) = U\,(\mathrm{cfc}\,f\,A)\,U^{-1}$. -/
theorem cfc_conjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (f : ℝ → ℝ) (A : H →L[ℂ] H) :
    cfc f (conjCLM U A) = conjCLM U (cfc f A) := by
  by_cases hA : IsSelfAdjoint A
  · by_cases hf : ContinuousOn f (spectrum ℝ A)
    · exact ((conjStarAlgHom U).map_cfc f A hf (continuous_conjStarAlgHom U) hA
        ((isSelfAdjoint_conjCLM_iff U A).mpr hA)).symm
    · have hf' : ¬ContinuousOn f (spectrum ℝ (conjCLM U A)) := by
        rwa [spectrum_real_conjCLM]
      rw [cfc_apply_of_not_continuousOn A hf,
        cfc_apply_of_not_continuousOn (conjCLM U A) hf', conjCLM_zero]
  · have hA' : ¬IsSelfAdjoint (conjCLM U A) := by
      rwa [isSelfAdjoint_conjCLM_iff]
    rw [cfc_apply_of_not_predicate A hA,
      cfc_apply_of_not_predicate (conjCLM U A) hA', conjCLM_zero]

/-- Unitary conjugation preserves membership in the trace-class ideal. -/
theorem conjCLM_mem_traceClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) {A : H →L[ℂ] H}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    conjCLM U A ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have hfin : A.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hA)
  have hright :
      A ∘L U.symm.toLinearIsometry.toContinuousLinearMap ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _
  have hfin' : (A ∘L U.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hright)
  exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin' _

/-- Unitary invariance of the operator trace $\mathrm{Tr}(U A U^{-1}) = \mathrm{Tr}\,A$ for
trace-class $A$. -/
theorem operatorTrace_conjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) {A : H →L[ℂ] H}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (conjCLM U A).operatorTrace = A.operatorTrace := by
  have hfin : A.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hA)
  have hright :
      A ∘L U.symm.toLinearIsometry.toContinuousLinearMap ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _
  have hcancel :
      U.symm.toLinearIsometry.toContinuousLinearMap ∘L
        U.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ H := by
    ext x; simp
  rw [conjCLM_def,
    ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hright,
    ContinuousLinearMap.comp_assoc, hcancel, ContinuousLinearMap.comp_id]

/-- Unitary conjugation preserves positivity of bounded operators. -/
theorem IsPositive.conjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : A.IsPositive) (U : H ≃ₗᵢ[ℂ] H) :
    (Papers.arxiv_2102_06708.conjCLM U A).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff'] at hA ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_conjCLM,
      ← ContinuousLinearMap.star_eq_adjoint, hA.1.star_eq]
  · rw [conjCLM_apply]
    change 0 ≤ ⟪U (A (U.symm x)), x⟫_ℂ
    rw [U.inner_map_eq_flip]
    exact hA.2 (U.symm x)

/-- Unitary conjugation preserves `IsDensityOp`. -/
theorem IsDensityOp.conjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) (U : H ≃ₗᵢ[ℂ] H) :
    IsDensityOp (Papers.arxiv_2102_06708.conjCLM U ρ) := by
  rw [isDensityOp_def]
  exact ⟨IsPositive.conjCLM hρ.isPositive U, conjCLM_mem_traceClass U hρ.mem_traceClass,
    (operatorTrace_conjCLM U hρ.mem_traceClass).trans hρ.operatorTrace⟩

/-- Continuous functional calculus evaluation on an eigenvector of a self-adjoint bounded operator:
if $T v = c v$ with $c \in \mathbb{R}$, then $(\mathrm{cfc}\,f\,T)\,v = f(c)\,v$. -/
theorem IsSelfAdjoint.cfc_apply_of_apply_eq_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {c : ℝ} {v : H} (hv : T v = (c : ℂ) • v) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ T) := by cfc_cont_tac) :
    cfc f T v = (f c : ℂ) • v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    have hu_inner : ⟪u, u⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    have hTu : T u = (c : ℂ) • u := by
      simp only [u, map_smul, hv]
      exact smul_comm _ _ _
    have hc : c ∈ spectrum ℝ T := by
      rw [spectrum.mem_iff]
      intro hunit
      obtain ⟨w, hw⟩ := hunit.exists_left_inv
      have hzero : (algebraMap ℝ (H →L[ℂ] H) c - T) u = 0 := by
        simp [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, hTu]
      have hu0 : u = 0 := by
        calc u = (1 : H →L[ℂ] H) u := rfl
          _ = (w * (algebraMap ℝ (H →L[ℂ] H) c - T)) u := by rw [hw]
          _ = w ((algebraMap ℝ (H →L[ℂ] H) c - T) u) := rfl
          _ = 0 := by rw [hzero, map_zero]
      exact hu_ne hu0
    let P : H →L[ℂ] H := rankOne ℂ u u
    have hPu : P u = u := by
      simp [P, InnerProductSpace.rankOne_apply, hu_norm]
    have hT_adj : T.adjoint = T := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
    have hcomm : Commute T P := by
      ext x
      change T (P x) = P (T x)
      simp only [P, InnerProductSpace.rankOne_apply, map_smul, hTu]
      have hinner : ⟪u, T x⟫_ℂ = (c : ℂ) * ⟪u, x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hT_adj, hTu, inner_smul_left]
        simp
      rw [hinner, mul_comm (c : ℂ) ⟪u, x⟫_ℂ, mul_smul]
    have hB_eig (g : C(spectrum ℝ T, ℝ)) :
        cfcHom hT g u = (((⟪u, cfcHom hT g u⟫_ℂ).re : ℝ) : ℂ) • u := by
      let B : H →L[ℂ] H := cfcHom hT g
      have hBP : Commute B P := hT.commute_cfcHom hT hcomm g
      have hBu : B u = ⟪u, B u⟫_ℂ • u := by
        calc B u = B (P u) := by rw [hPu]
          _ = (B * P) u := rfl
          _ = (P * B) u := by rw [hBP.eq]
          _ = P (B u) := rfl
          _ = ⟪u, B u⟫_ℂ • u := by simp [P, InnerProductSpace.rankOne_apply]
      have hB_sa : IsSelfAdjoint B := (IsSelfAdjoint.all g).map (cfcHom hT)
      have hB_adj : B.adjoint = B := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hB_sa.star_eq]
      have hconj : star ⟪u, B u⟫_ℂ = ⟪u, B u⟫_ℂ := by
        rw [RCLike.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hB_adj]
      have him : (⟪u, B u⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
      have hre : (⟪u, B u⟫_ℂ : ℂ) = (((⟪u, B u⟫_ℂ).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rwa [← hre]
    let φ : C(spectrum ℝ T, ℝ) →⋆ₐ[ℝ] ℝ :=
      { toFun g := (⟪u, cfcHom hT g u⟫_ℂ).re
        map_one' := by simp [hu_norm]
        map_mul' g₁ g₂ := by
          change (⟪u, cfcHom hT (g₁ * g₂) u⟫_ℂ).re =
            (⟪u, cfcHom hT g₁ u⟫_ℂ).re * (⟪u, cfcHom hT g₂ u⟫_ℂ).re
          rw [map_mul]
          change (⟪u, cfcHom hT g₁ (cfcHom hT g₂ u)⟫_ℂ).re = _
          conv_lhs =>
            rw [hB_eig g₂, map_smul, hB_eig g₁, smul_smul, inner_smul_right, hu_inner, mul_one,
              ← Complex.ofReal_mul, Complex.ofReal_re]
          exact mul_comm _ _
        map_zero' := by simp
        map_add' g₁ g₂ := by simp [map_add, inner_add_right]
        commutes' r := by
          change (⟪u, cfcHom hT (algebraMap ℝ C(spectrum ℝ T, ℝ) r) u⟫_ℂ).re = r
          rw [AlgHomClass.commutes (cfcHom hT) r, Algebra.algebraMap_eq_smul_one, smul_apply,
            one_apply_eq_self, ← Complex.coe_smul, inner_smul_right, hu_inner, mul_one,
            Complex.ofReal_re]
        map_star' g := rfl }
    have hφ_cont : Continuous φ := by
      change Continuous (fun g : C(spectrum ℝ T, ℝ) ↦ (⟪u, cfcHom hT g u⟫_ℂ).re)
      exact Complex.continuous_re.comp <|
        (innerSL ℂ u).continuous.comp <|
          (ContinuousLinearMap.apply ℂ H u).continuous.comp (cfcHom_continuous hT)
    let ψ : C(spectrum ℝ T, ℝ) →⋆ₐ[ℝ] ℝ := ContinuousMap.evalStarAlgHom ℝ ℝ ⟨c, hc⟩
    have hψ_cont : Continuous ψ := continuous_eval_const (⟨c, hc⟩ : spectrum ℝ T)
    have hid :
        φ (ContinuousMap.restrict (spectrum ℝ T) (ContinuousMap.id ℝ)) =
          ψ (ContinuousMap.restrict (spectrum ℝ T) (ContinuousMap.id ℝ)) := by
      change (⟪u, cfcHom hT (ContinuousMap.restrict (spectrum ℝ T) (ContinuousMap.id ℝ)) u⟫_ℂ).re =
        c
      rw [cfcHom_id hT, hTu, inner_smul_right, hu_inner, mul_one, Complex.ofReal_re]
    have hφψ : φ = ψ :=
      ContinuousMap.UniqueHom.eq_of_continuous_of_map_id (spectrum ℝ T) φ ψ hφ_cont hψ_cont hid
    let g_f : C(spectrum ℝ T, ℝ) := ⟨(spectrum ℝ T).domRestrict f, hf.domRestrict⟩
    have hval : (⟪u, cfcHom hT g_f u⟫_ℂ).re = f c :=
      congrArg (fun α : C(spectrum ℝ T, ℝ) →⋆ₐ[ℝ] ℝ ↦ α g_f) hφψ
    have hcfc_u : cfc f T u = (f c : ℂ) • u := by
      rw [cfc_apply f T hT hf]
      change cfcHom hT g_f u = (f c : ℂ) • u
      rw [hB_eig g_f, hval]
    have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by
      dsimp only [u]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne',
        Complex.ofReal_one, one_smul]
    rw [hv_eq, map_smul, hcfc_u, smul_comm]

/-! ### 2. Diagonal Fock-basis trace-class operators `fockDiagOp` -/

/-- The diagonal Fock-basis operator $\sum_{\mathbf{m} \in \mathbb{N}^n} w(\mathbf{m})
\vert\mathbf{m}\rangle\langle\mathbf{m}\vert$ on `BosonFockSpace n` with real eigenvalues $w$. -/
def fockDiagOp (w : (Fin n → ℕ) → ℝ) : BosonFockSpace n →L[ℂ] BosonFockSpace n :=
  ∑' m : Fin n → ℕ, (w m : ℂ) • rankOne ℂ (fockBasis n m) (fockBasis n m)

theorem fockDiagOp_def (w : (Fin n → ℕ) → ℝ) :
    fockDiagOp w =
      ∑' m : Fin n → ℕ, (w m : ℂ) • rankOne ℂ (fockBasis n m) (fockBasis n m) := by rfl

private def leftCompTraceClassCLM (A : BosonFockSpace n →L[ℂ] BosonFockSpace n) :
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).Carrier →L[ℂ]
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).Carrier :=
  LinearMap.mkContinuous
    { toFun X := ⟨A ∘L X.toContinuousLinearMap, by
        have hx : X.toContinuousLinearMap.nuclearENorm < ∞ :=
          TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
            (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr X.mem_finiteSubmodule)
        exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hx A⟩
      map_add' X Y := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add A _ _)
      map_smul' c X := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_smulₛₗ A c _) }
    ‖A‖ fun X ↦ by
      simp only [TauCeti.OperatorGauge.Carrier.norm_def,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      have hx : X.toContinuousLinearMap.nuclearENorm < ∞ :=
        TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
          (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr X.mem_finiteSubmodule)
      have hcomp :
          (A ∘L X.toContinuousLinearMap).nuclearENorm ≤
            ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm := by
        have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le A X.toContinuousLinearMap
          (ContinuousLinearMap.id ℂ (BosonFockSpace n))
        have hid : ‖ContinuousLinearMap.id ℂ (BosonFockSpace n)‖ₑ ≤ 1 := by
          rw [← ENNReal.ofReal_one, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le
        calc
          (A ∘L X.toContinuousLinearMap).nuclearENorm
            = (A ∘L X.toContinuousLinearMap ∘L
                ContinuousLinearMap.id ℂ (BosonFockSpace n)).nuclearENorm := by
              rw [ContinuousLinearMap.comp_id]
          _ ≤ ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm *
                ‖ContinuousLinearMap.id ℂ (BosonFockSpace n)‖ₑ := h1
          _ ≤ ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm * 1 := by gcongr
          _ = ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm := mul_one _
      have htop : ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm ≠ ∞ :=
        (ENNReal.mul_lt_top eNorm_lt_top hx).ne
      have hle := ENNReal.toReal_mono htop hcomp
      rw [ENNReal.toReal_mul, toReal_eNorm] at hle
      exact hle

private def fockDiagTermCarrier (w : (Fin n → ℕ) → ℝ) (m : Fin n → ℕ) :
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).Carrier :=
  ⟨(w m : ℂ) • rankOne ℂ (fockBasis n m) (fockBasis n m),
    Submodule.smul_mem _ _
      (ContinuousLinearMap.rankOne_mem_traceClass (fockBasis n m) (fockBasis n m))⟩

private theorem norm_fockDiagTermCarrier (w : (Fin n → ℕ) → ℝ) (m : Fin n → ℕ) :
    ‖fockDiagTermCarrier w m‖ = |w m| := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  change ((w m : ℂ) • rankOne ℂ (fockBasis n m) (fockBasis n m)).nuclearENorm.toReal = |w m|
  have hnorm1 : ‖fockBasis n m‖ = 1 := (fockBasis n).orthonormal.1 m
  rw [ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne,
    ← ofReal_norm, ← ofReal_norm (fockBasis n m), hnorm1, Complex.norm_real, Real.norm_eq_abs,
    ENNReal.ofReal_one, mul_one, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem summable_fockDiagTermCarrier {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|)) :
    Summable (fockDiagTermCarrier w) :=
  .of_norm (by simpa only [norm_fockDiagTermCarrier] using hw)

/-- Operator-norm convergent expansion of `fockDiagOp w` when `∑ |w m| < ∞`. -/
theorem hasSum_fockDiagOp {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|)) :
    HasSum (fun m : Fin n → ℕ ↦ (w m : ℂ) • rankOne ℂ (fockBasis n m) (fockBasis n m))
      (fockDiagOp w) := by
  let g := (TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
    (BosonFockSpace n) (BosonFockSpace n)
  have hsum := ((summable_fockDiagTermCarrier hw).hasSum.mapL
    (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL g)).congr_fun fun m ↦
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (fockDiagTermCarrier w m)).symm
  have htsum :
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL g (∑' m, fockDiagTermCarrier w m) =
        fockDiagOp w := by
    rw [fockDiagOp_def]
    exact hsum.tsum_eq.symm
  rwa [htsum] at hsum

/-- When `∑ |w m| < ∞`, `fockDiagOp w` belongs to the trace-class ideal on `BosonFockSpace n`. -/
theorem fockDiagOp_mem_traceClass {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|)) :
    fockDiagOp w ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule := by
  let g := (TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
    (BosonFockSpace n) (BosonFockSpace n)
  let S : g.Carrier := ∑' m, fockDiagTermCarrier w m
  have hclm := ((summable_fockDiagTermCarrier hw).hasSum.mapL
    (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL g)).congr_fun fun m ↦
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (fockDiagTermCarrier w m)).symm
  have heq : S.toContinuousLinearMap = fockDiagOp w := by
    rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply S]
    exact hclm.unique (hasSum_fockDiagOp hw)
  rw [← heq]
  exact S.mem_finiteSubmodule

/-- Action of `fockDiagOp w` on the Fock basis vector `fockBasis n m`. -/
@[simp]
theorem fockDiagOp_apply_fockBasis {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|)) (m : Fin n → ℕ) :
    fockDiagOp w (fockBasis n m) = (w m : ℂ) • fockBasis n m := by
  have h := (hasSum_fockDiagOp hw).mapL (ContinuousLinearMap.apply ℂ (BosonFockSpace n)
    (fockBasis n m))
  have hterm (k : Fin n → ℕ) :
      (ContinuousLinearMap.apply ℂ (BosonFockSpace n) (fockBasis n m))
        ((w k : ℂ) • rankOne ℂ (fockBasis n k) (fockBasis n k)) =
        if k = m then (w m : ℂ) • fockBasis n m else 0 := by
    change ((w k : ℂ) • rankOne ℂ (fockBasis n k) (fockBasis n k)) (fockBasis n m) = _
    simp only [smul_apply, InnerProductSpace.rankOne_apply]
    by_cases hkm : k = m
    · subst hkm
      simp [(fockBasis n).orthonormal.1 k]
    · rw [(fockBasis n).orthonormal.2 hkm]
      simp [hkm]
  exact h.unique ((hasSum_ite_eq m ((w m : ℂ) • fockBasis n m)).congr_fun hterm)

private theorem eq_of_apply_fockBasis_eq
    {S T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (h : ∀ m : Fin n → ℕ, S (fockBasis n m) = T (fockBasis n m)) :
    S = T := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hS := ((fockBasis n).hasSum_repr ψ).mapL S
  have hT := ((fockBasis n).hasSum_repr ψ).mapL T
  refine hS.unique (hT.congr_fun fun m ↦ ?_)
  simp [h m]

/-- `fockDiagOp w` is self-adjoint when `∑ |w m| < ∞`. -/
theorem isSelfAdjoint_fockDiagOp {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|)) :
    IsSelfAdjoint (fockDiagOp w) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine eq_of_apply_fockBasis_eq fun m ↦ ext_inner_left ℂ fun ψ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fockDiagOp_apply_fockBasis hw m, inner_smul_right]
  have hψ := (((fockBasis n).hasSum_repr ψ).mapL (fockDiagOp w)).mapL
    (innerSL ℂ (fockBasis n m))
  have hψ' := ((fockBasis n).hasSum_repr ψ).mapL (innerSL ℂ ((w m : ℂ) • fockBasis n m))
  have heq : ⟪fockBasis n m, fockDiagOp w ψ⟫_ℂ = ⟪(w m : ℂ) • fockBasis n m, ψ⟫_ℂ := by
    refine hψ.unique (hψ'.congr_fun fun k ↦ ?_)
    change ⟪fockBasis n m, fockDiagOp w (((fockBasis n).repr ψ k) • fockBasis n k)⟫_ℂ =
      ⟪(w m : ℂ) • fockBasis n m, ((fockBasis n).repr ψ k) • fockBasis n k⟫_ℂ
    rw [map_smul, fockDiagOp_apply_fockBasis hw k, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_left]
    by_cases hmk : m = k
    · subst hmk; simp
    · rw [(fockBasis n).orthonormal.2 hmk]; simp
  have hconj := congrArg star heq
  rw [RCLike.star_def, inner_conj_symm, inner_conj_symm, inner_smul_right] at hconj
  exact hconj

/-- `fockDiagOp w` is a positive operator when `∑ |w m| < ∞` and `w ≥ 0`. -/
theorem isPositive_fockDiagOp {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|)) (h0 : ∀ m, 0 ≤ w m) :
    (fockDiagOp w).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  have hsa := isSelfAdjoint_fockDiagOp hw
  have hadj : (fockDiagOp w).adjoint = fockDiagOp w := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
  refine ⟨hsa, fun x ↦ ?_⟩
  have hsym : ⟪fockDiagOp w x, x⟫_ℂ = ⟪x, fockDiagOp w x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  have hconj : star ⟪x, fockDiagOp w x⟫_ℂ = ⟪x, fockDiagOp w x⟫_ℂ := by
    rw [RCLike.star_def, inner_conj_symm, hsym]
  have him : (⟪x, fockDiagOp w x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  rw [hsym, Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  have hsum := (((hasSum_fockDiagOp hw).mapL
    (ContinuousLinearMap.apply ℂ (BosonFockSpace n) x)).mapL (innerSL ℂ x)).mapL Complex.reCLM
  change 0 ≤ Complex.reCLM ((innerSL ℂ x)
    ((ContinuousLinearMap.apply ℂ (BosonFockSpace n) x) (fockDiagOp w)))
  rw [← hsum.tsum_eq]
  refine tsum_nonneg fun m ↦ ?_
  change 0 ≤ (⟪x, ((w m : ℂ) • rankOne ℂ (fockBasis n m) (fockBasis n m)) x⟫_ℂ).re
  rw [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right]
  have hterm :
      ((w m : ℂ) * (⟪fockBasis n m, x⟫_ℂ * ⟪x, fockBasis n m⟫_ℂ)).re =
        w m * ‖⟪fockBasis n m, x⟫_ℂ‖ ^ 2 := by
    have h1 : ⟪x, fockBasis n m⟫_ℂ = star ⟪fockBasis n m, x⟫_ℂ := (inner_conj_symm _ _).symm
    rw [h1, RCLike.star_def, mul_comm ⟪fockBasis n m, x⟫_ℂ _,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hterm]
  exact mul_nonneg (h0 m) (sq_nonneg _)

/-- Convergent diagonal expansion of $\mathrm{Tr}(A \circ \mathrm{fockDiagOp}\,w)$ for any bounded
operator $A$ on `BosonFockSpace n`. -/
theorem hasSum_operatorTrace_comp_fockDiagOp {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|))
    (A : BosonFockSpace n →L[ℂ] BosonFockSpace n) :
    HasSum (fun m : Fin n → ℕ ↦ (w m : ℂ) * ⟪fockBasis n m, A (fockBasis n m)⟫_ℂ)
      (A ∘L fockDiagOp w).operatorTrace := by
  let g := (TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
    (BosonFockSpace n) (BosonFockSpace n)
  have hR_sum := summable_fockDiagTermCarrier hw
  have hR_eq : (∑' m, fockDiagTermCarrier w m) = ⟨fockDiagOp w, fockDiagOp_mem_traceClass hw⟩ := by
    apply TauCeti.OperatorGauge.Carrier.ext
    have hclm := (hR_sum.hasSum.mapL
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL g)).congr_fun fun m ↦
        (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply
          (fockDiagTermCarrier w m)).symm
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply
      (∑' m, fockDiagTermCarrier w m)] at hclm
    exact hclm.unique (hasSum_fockDiagOp hw)
  have hR_hasSum : HasSum (fockDiagTermCarrier w) ⟨fockDiagOp w, fockDiagOp_mem_traceClass hw⟩ :=
    hR_eq ▸ hR_sum.hasSum
  have htr := hR_hasSum.mapL
    ((TauCeti.traceClassTraceCLM ℂ (BosonFockSpace n)).comp (leftCompTraceClassCLM A))
  have htr_val :
      ((TauCeti.traceClassTraceCLM ℂ (BosonFockSpace n)).comp (leftCompTraceClassCLM A))
        ⟨fockDiagOp w, fockDiagOp_mem_traceClass hw⟩ =
        (A ∘L fockDiagOp w).operatorTrace := by
    simp [TauCeti.traceClassTraceCLM_apply, leftCompTraceClassCLM]
  rw [htr_val] at htr
  refine htr.congr_fun fun m ↦ ?_
  rw [ContinuousLinearMap.comp_apply, TauCeti.traceClassTraceCLM_apply]
  dsimp only [leftCompTraceClassCLM, fockDiagTermCarrier, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContinuousLinearMap.comp_smul, InnerProductSpace.comp_rankOne,
    ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne]

/-- Operator trace of `fockDiagOp w` equals $\sum_{\mathbf{m}} w(\mathbf{m})$. -/
theorem operatorTrace_fockDiagOp {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|)) :
    (fockDiagOp w).operatorTrace = ∑' m : Fin n → ℕ, (w m : ℂ) := by
  have h := hasSum_operatorTrace_comp_fockDiagOp hw
    (ContinuousLinearMap.id ℂ (BosonFockSpace n))
  rw [ContinuousLinearMap.id_comp] at h
  have hterm (m : Fin n → ℕ) :
      (w m : ℂ) * ⟪fockBasis n m, (ContinuousLinearMap.id ℂ (BosonFockSpace n)) (fockBasis n m)⟫_ℂ =
        (w m : ℂ) := by
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
      (fockBasis n).orthonormal.1 m]
    simp
  simp_rw [hterm] at h
  exact h.tsum_eq.symm

/-- Continuous functional calculus of `fockDiagOp w`: when both $w$ and $f \circ w$ are absolutely
summable and $f$ is continuous on the spectrum of `fockDiagOp w`,
$\mathrm{cfc}\,f\,(\mathrm{fockDiagOp}\,w) = \mathrm{fockDiagOp}\,(f \circ w)$. -/
theorem cfc_fockDiagOp {w : (Fin n → ℕ) → ℝ} {f : ℝ → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|))
    (hfw : Summable (fun m : Fin n → ℕ ↦ |f (w m)|))
    (hf : ContinuousOn f (spectrum ℝ (fockDiagOp w)) := by cfc_cont_tac) :
    cfc f (fockDiagOp w) = fockDiagOp (fun m ↦ f (w m)) := by
  refine eq_of_apply_fockBasis_eq fun m ↦ ?_
  calc cfc f (fockDiagOp w) (fockBasis n m)
      = (f (w m) : ℂ) • fockBasis n m :=
        IsSelfAdjoint.cfc_apply_of_apply_eq_smul (isSelfAdjoint_fockDiagOp hw)
          (fockDiagOp_apply_fockBasis hw m) f hf
    _ = fockDiagOp (fun m ↦ f (w m)) (fockBasis n m) :=
        (fockDiagOp_apply_fockBasis hfw m).symm

end Papers.arxiv_2102_06708
