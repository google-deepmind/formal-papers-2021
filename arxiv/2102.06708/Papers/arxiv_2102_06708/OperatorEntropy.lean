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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Papers.arxiv_2102_06708.GaussianOperators
public import Papers.arxiv_2102_06708.ThermalStates
public import Papers.arxiv_2102_06708.WignerMoyal
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.OperatorIdeal.PartialTrace
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Parseval

/-!
# Infinite-Dimensional Operator Entropies and Lindblad–Umegaki Relative Entropy

This module develops basis-free infinite-dimensional von Neumann entropy, cross-entropy, and
Lindblad–Umegaki relative entropy for bounded operators on arbitrary complex Hilbert spaces, proves
nonnegativity, unitary conjugation invariance, and unconditional diagonal vanishing
`S(ρ ‖ ρ) = 0`, and establishes eigenbasis series formulas for von Neumann entropy and
cross-entropy, providing foundations for Section 5 of K. R. Parthasarathy,
*"A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states"*,
`arXiv:2102.06708v2`.

## Main declarations

* `Papers.arxiv_2102_06708.HasFiniteVonNeumannEntropy`,
  `Papers.arxiv_2102_06708.opVonNeumannEntropy`,
  `Papers.arxiv_2102_06708.opVonNeumannEntropyEReal`,
  `Papers.arxiv_2102_06708.opCrossEntropy`,
  `Papers.arxiv_2102_06708.IsFiniteRankCommProj`,
  `Papers.arxiv_2102_06708.opRelEntropyProj`,
  `Papers.arxiv_2102_06708.opRelativeEntropy`:
  basis-free operator entropies and Lindblad–Umegaki relative entropy on a complex Hilbert space.
* `Papers.arxiv_2102_06708.opRelativeEntropy_nonneg`,
  `Papers.arxiv_2102_06708.opRelativeEntropy_self`,
  `Papers.arxiv_2102_06708.hasFiniteVonNeumannEntropy_unitary_conj`,
  `Papers.arxiv_2102_06708.opVonNeumannEntropy_unitary_conj`,
  `Papers.arxiv_2102_06708.opCrossEntropy_unitary_conj`,
  `Papers.arxiv_2102_06708.opRelativeEntropy_unitary_conj`:
  nonnegativity, unconditional vanishing self-relative entropy, and unitary conjugation invariance
  (Section 5, Lemma 4, Eq. 5.15).
* `Papers.arxiv_2102_06708.hasFiniteVonNeumannEntropy_iff_summable_of_eigenbasis`,
  `Papers.arxiv_2102_06708.opVonNeumannEntropy_eq_tsum_of_eigenbasis`,
  `Papers.arxiv_2102_06708.exists_eigenbasis_of_isDensityOp`,
  `Papers.arxiv_2102_06708.opCrossEntropy_eq_toEReal_tsum_of_pos_eigenbasis`:
  spectral eigenbasis existence for density operators and infinite-series formulas for von Neumann
  entropy and cross-entropy.

## Source correspondence

* Section 4, Eq. (4.2), (4.6): `opVonNeumannEntropy`, `opVonNeumannEntropy_eq_tsum_of_eigenbasis`.
* Section 5, line 271 & Lemma 4 (Eq. 5.15, lines 376–379):
  `opCrossEntropy`, `opRelativeEntropy`, `opRelativeEntropy_nonneg`, `opRelativeEntropy_self`,
  `hasFiniteVonNeumannEntropy_unitary_conj`, `opVonNeumannEntropy_unitary_conj`,
  `opCrossEntropy_unitary_conj`, `opRelativeEntropy_unitary_conj`.

## Formalization notes

* On an infinite-dimensional Hilbert space, a density operator $\rho$ may satisfy $S(\rho) = \infty$
  and $-\mathrm{Tr}(\rho \log \rho) = \infty$, so the naive difference
  $-S(\rho) - \mathrm{Tr}(\rho \log \sigma)$ is of the indeterminate form $-\infty + \infty$ at
  $\sigma = \rho$; `opRelativeEntropy` uses finite-rank commuting projections (Lindblad–Umegaki) so
  that `opRelativeEntropy_self` holds unconditionally.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder MatrixOrder ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2102_06708

/-! ### 1. Basis-free infinite-dimensional operator entropies and relative entropy -/

section GeneralHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Predicate asserting that `-ρ log ρ = cfc Real.negMulLog ρ` belongs to the trace-class ideal on
`H`, ensuring finiteness of the von Neumann entropy of `ρ`. -/
def HasFiniteVonNeumannEntropy (ρ : H →L[ℂ] H) : Prop :=
  cfc Real.negMulLog ρ ∈
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

theorem hasFiniteVonNeumannEntropy_def (ρ : H →L[ℂ] H) :
    HasFiniteVonNeumannEntropy ρ =
      (cfc Real.negMulLog ρ ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) := by rfl

@[simp]
theorem hasFiniteVonNeumannEntropy_zero : HasFiniteVonNeumannEntropy (0 : H →L[ℂ] H) := by
  simp [hasFiniteVonNeumannEntropy_def]

/-- Basis-free von Neumann entropy `S(ρ) = Re Tr(-ρ log ρ)` of a bounded operator `ρ : H →L[ℂ] H`
defined via the continuous functional calculus `cfc Real.negMulLog ρ`. -/
def opVonNeumannEntropy (ρ : H →L[ℂ] H) : ℝ :=
  RCLike.re (cfc Real.negMulLog ρ).operatorTrace

theorem opVonNeumannEntropy_def (ρ : H →L[ℂ] H) :
    opVonNeumannEntropy ρ = RCLike.re (cfc Real.negMulLog ρ).operatorTrace := by rfl

@[simp]
theorem opVonNeumannEntropy_zero : opVonNeumannEntropy (0 : H →L[ℂ] H) = 0 := by
  simp [opVonNeumannEntropy_def]

/-- Extended-real basis-free von Neumann entropy `S(ρ) ∈ [0, ∞]` in `EReal`, returning
`(opVonNeumannEntropy ρ : EReal)` when `HasFiniteVonNeumannEntropy ρ` and `⊤` otherwise. -/
def opVonNeumannEntropyEReal (ρ : H →L[ℂ] H) : EReal :=
  @ite _ (HasFiniteVonNeumannEntropy ρ) (Classical.propDecidable _)
    (opVonNeumannEntropy ρ : EReal) ⊤

theorem opVonNeumannEntropyEReal_def (ρ : H →L[ℂ] H) :
    opVonNeumannEntropyEReal ρ =
      @ite _ (HasFiniteVonNeumannEntropy ρ) (Classical.propDecidable _)
        (opVonNeumannEntropy ρ : EReal) ⊤ := by rfl

@[simp]
theorem opVonNeumannEntropyEReal_of_hasFinite {ρ : H →L[ℂ] H}
    (hfin : HasFiniteVonNeumannEntropy ρ) :
    opVonNeumannEntropyEReal ρ = (opVonNeumannEntropy ρ : EReal) := by
  rw [opVonNeumannEntropyEReal_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (hn hfin).elim

@[simp]
theorem opVonNeumannEntropyEReal_of_not_hasFinite {ρ : H →L[ℂ] H}
    (hnot : ¬HasFiniteVonNeumannEntropy ρ) :
    opVonNeumannEntropyEReal ρ = ⊤ := by
  rw [opVonNeumannEntropyEReal_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hp ↦ (hnot hp).elim

theorem opVonNeumannEntropyEReal_zero : opVonNeumannEntropyEReal (0 : H →L[ℂ] H) = 0 := by
  rw [opVonNeumannEntropyEReal_of_hasFinite hasFiniteVonNeumannEntropy_zero]
  simp

/-- Basis-free regularized quantum cross-entropy
`H(ρ, σ) = sup_{ε > 0} (-Re Tr(ρ log(σ + ε I)))` in `EReal`. -/
def opCrossEntropy (ρ σ : H →L[ℂ] H) : EReal :=
  ⨆ ε : {ε : ℝ // 0 < ε},
    ((-RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1)) σ).operatorTrace : ℝ) : EReal)

theorem opCrossEntropy_def (ρ σ : H →L[ℂ] H) :
    opCrossEntropy ρ σ =
      ⨆ ε : {ε : ℝ // 0 < ε},
        ((-RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1)) σ).operatorTrace : ℝ) : EReal) := by
  rfl

@[simp]
theorem opCrossEntropy_zero_left (σ : H →L[ℂ] H) : opCrossEntropy (0 : H →L[ℂ] H) σ = 0 := by
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  simp [opCrossEntropy_def]

/-- Predicate asserting that `P : H →L[ℂ] H` is a trace-class (hence finite-rank) orthogonal
projection commuting with `ρ`. -/
def IsFiniteRankCommProj (ρ P : H →L[ℂ] H) : Prop :=
  IsStarProjection P ∧ Commute P ρ ∧
    P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

theorem isFiniteRankCommProj_def (ρ P : H →L[ℂ] H) :
    IsFiniteRankCommProj ρ P =
      (IsStarProjection P ∧ Commute P ρ ∧
        P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) := by
  rfl

@[simp]
theorem isFiniteRankCommProj_zero (ρ : H →L[ℂ] H) : IsFiniteRankCommProj ρ 0 :=
  ⟨IsStarProjection.zero (H →L[ℂ] H), Commute.zero_left ρ, Submodule.zero_mem _⟩

/-- Projected regularized Lindblad–Umegaki relative-entropy functional
`sup_{ε > 0} Re Tr(P (ρ log ρ - ρ log(σ + ε I) - ρ + σ))` in `EReal`. -/
def opRelEntropyProj (P ρ σ : H →L[ℂ] H) : EReal :=
  ⨆ ε : {ε : ℝ // 0 < ε},
    (((-RCLike.re (P ∘L cfc Real.negMulLog ρ).operatorTrace -
        RCLike.re (P ∘L ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1)) σ).operatorTrace -
        RCLike.re (P ∘L ρ).operatorTrace +
        RCLike.re (P ∘L σ).operatorTrace) : ℝ) : EReal)

theorem opRelEntropyProj_def (P ρ σ : H →L[ℂ] H) :
    opRelEntropyProj P ρ σ =
      ⨆ ε : {ε : ℝ // 0 < ε},
        (((-RCLike.re (P ∘L cfc Real.negMulLog ρ).operatorTrace -
            RCLike.re (P ∘L ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1)) σ).operatorTrace -
            RCLike.re (P ∘L ρ).operatorTrace +
            RCLike.re (P ∘L σ).operatorTrace) : ℝ) : EReal) := by rfl

@[simp]
theorem opRelEntropyProj_zero (ρ σ : H →L[ℂ] H) : opRelEntropyProj 0 ρ σ = 0 := by
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  simp [opRelEntropyProj_def]

/-- Basis-free infinite-dimensional Lindblad–Umegaki quantum relative entropy
`S(ρ ‖ σ) = sup_P opRelEntropyProj P ρ σ` over trace-class orthogonal projections `P` commuting
with `ρ`. -/
def opRelativeEntropy (ρ σ : H →L[ℂ] H) : EReal :=
  ⨆ P : {P : H →L[ℂ] H // IsFiniteRankCommProj ρ P}, opRelEntropyProj P.1 ρ σ

theorem opRelativeEntropy_def (ρ σ : H →L[ℂ] H) :
    opRelativeEntropy ρ σ =
      ⨆ P : {P : H →L[ℂ] H // IsFiniteRankCommProj ρ P}, opRelEntropyProj P.1 ρ σ := by rfl

/-- Nonnegativity of `opRelativeEntropy` for all bounded operators `ρ, σ : H →L[ℂ] H`
(witnessed by `P = 0`). -/
theorem opRelativeEntropy_nonneg (ρ σ : H →L[ℂ] H) : 0 ≤ opRelativeEntropy ρ σ := by
  rw [opRelativeEntropy_def]
  exact le_trans (opRelEntropyProj_zero ρ σ).symm.le
    (le_iSup (fun P : {P : H →L[ℂ] H // IsFiniteRankCommProj ρ P} ↦ opRelEntropyProj P.1 ρ σ)
      ⟨0, isFiniteRankCommProj_zero ρ⟩)

/-! #### Internal functional-calculus, unitary-conjugation, and trace-class helpers -/

private theorem adjoint_linearIsometryEquiv_toCLM (U : H ≃ₗᵢ[ℂ] H) :
    ContinuousLinearMap.adjoint U.toLinearIsometry.toContinuousLinearMap =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc
    ⟪x, U y⟫_ℂ = ⟪U (U.symm x), U y⟫_ℂ := by rw [U.apply_symm_apply]
    _ = ⟪U.symm x, y⟫_ℂ := U.inner_map_map _ _

private def unitaryConjStarAlgEquiv (U : H ≃ₗᵢ[ℂ] H) : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun T :=
    U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L U.symm.toLinearIsometry.toContinuousLinearMap
  invFun T :=
    U.symm.toLinearIsometry.toContinuousLinearMap ∘L T ∘L U.toLinearIsometry.toContinuousLinearMap
  left_inv T := by ext x; simp
  right_inv T := by ext x; simp
  map_mul' A B := by
    ext x
    simp [ContinuousLinearMap.mul_def]
  map_add' A B := by
    ext x
    simp
  map_smul' c T := by
    ext x
    simp
  map_star' T := by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_linearIsometryEquiv_toCLM U, adjoint_linearIsometryEquiv_toCLM U.symm,
      U.symm_symm, ContinuousLinearMap.comp_assoc]

private theorem continuous_unitaryConjStarAlgEquiv (U : H ≃ₗᵢ[ℂ] H) :
    Continuous (unitaryConjStarAlgEquiv U : (H →L[ℂ] H) → (H →L[ℂ] H)) := by
  let uL := U.toLinearIsometry.toContinuousLinearMap
  let uR := U.symm.toLinearIsometry.toContinuousLinearMap
  let φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.compL ℂ H H H uL).comp (ContinuousLinearMap.compL ℂ H H H |>.flip uR)
  exact φ.continuous

private theorem unitaryConj_cfc (U : H ≃ₗᵢ[ℂ] H) (f : ℝ → ℝ) (T : H →L[ℂ] H) :
    U.toLinearIsometry.toContinuousLinearMap ∘L cfc f T ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap =
      cfc f (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) := by
  let Φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) := (unitaryConjStarAlgEquiv U).toStarAlgHom
  have hspec : spectrum ℝ (unitaryConjStarAlgEquiv U T) = spectrum ℝ T :=
    AlgEquiv.spectrum_eq (unitaryConjStarAlgEquiv U |>.toAlgEquiv.restrictScalars ℝ) T
  have hsa : IsSelfAdjoint (unitaryConjStarAlgEquiv U T) ↔ IsSelfAdjoint T := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.map (unitaryConjStarAlgEquiv U)⟩
    have h' := h.map (unitaryConjStarAlgEquiv U).symm
    simpa using h'
  change Φ (cfc f T) = cfc f (unitaryConjStarAlgEquiv U T)
  by_cases hT : IsSelfAdjoint T
  · by_cases hf : ContinuousOn f (spectrum ℝ T)
    · exact Φ.map_cfc f T hf (continuous_unitaryConjStarAlgEquiv U) hT (hsa.mpr hT)
    · have hf' : ¬ContinuousOn f (spectrum ℝ (unitaryConjStarAlgEquiv U T)) := by rwa [hspec]
      rw [cfc_apply_of_not_continuousOn T hf, cfc_apply_of_not_continuousOn _ hf', map_zero]
  · have hT' : ¬IsSelfAdjoint (unitaryConjStarAlgEquiv U T) := mt hsa.mp hT
    rw [cfc_apply_of_not_predicate T hT, cfc_apply_of_not_predicate _ hT', map_zero]

private theorem unitaryConj_mem_traceClass_iff (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ↔
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfin :
        (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using h
    have h1 := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin
      U.symm.toLinearIsometry.toContinuousLinearMap
    have hfin1 :
        (U.symm.toLinearIsometry.toContinuousLinearMap ∘L
          (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
            U.symm.toLinearIsometry.toContinuousLinearMap)).nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using h1
    have h2 := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin1
      U.toLinearIsometry.toContinuousLinearMap
    have heq :
        (U.symm.toLinearIsometry.toContinuousLinearMap ∘L
          (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
            U.symm.toLinearIsometry.toContinuousLinearMap)) ∘L
          U.toLinearIsometry.toContinuousLinearMap = T := by
      ext x; simp
    rwa [heq] at h2
  · have hfin : T.nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using h
    have h1 := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin
      U.toLinearIsometry.toContinuousLinearMap
    have hfin1 : (U.toLinearIsometry.toContinuousLinearMap ∘L T).nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using h1
    have h2 := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin1
      U.symm.toLinearIsometry.toContinuousLinearMap
    simpa [ContinuousLinearMap.comp_assoc] using h2

private theorem operatorTrace_unitaryConj_of_mem_traceClass (U : H ≃ₗᵢ[ℂ] H) {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).operatorTrace = T.operatorTrace := by
  have hfin : T.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hT
  have h1 := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin
    U.toLinearIsometry.toContinuousLinearMap
  calc
    (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap).operatorTrace
      = ((U.toLinearIsometry.toContinuousLinearMap ∘L T) ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap).operatorTrace := by
          rw [ContinuousLinearMap.comp_assoc]
    _ = (U.symm.toLinearIsometry.toContinuousLinearMap ∘L
          (U.toLinearIsometry.toContinuousLinearMap ∘L T)).operatorTrace :=
          (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass h1 _).symm
    _ = T.operatorTrace := by
          congr 1; ext x; simp

private theorem mem_traceClass_of_isPositive_of_hasSummableDiagonalTrace {ι : Type*}
    {T : H →L[ℂ] H} (hpos : T.IsPositive) (b : HilbertBasis ι ℂ H)
    (hsum : T.HasSummableDiagonalTrace b) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have h0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos
  let S : H →L[ℂ] H := CFC.sqrt T
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hSS : S ∘L S = T := CFC.sqrt_mul_sqrt_self T h0
  have hsa' : S.adjoint = S := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hS_sa.star_eq]
  have hdiag (i : ι) : ⟪b i, T (b i)⟫_ℂ = ((‖S (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hSS, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      hsa', inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsum_sq : Summable fun i : ι ↦ ‖S (b i)‖ ^ 2 := by
    have hn : Summable fun i : ι ↦ ‖⟪b i, T (b i)⟫_ℂ‖ := hsum.norm
    refine hn.congr fun i ↦ ?_
    rw [hdiag i, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hmem : Memℓp (fun i : ι ↦ S (b i)) 2 :=
    memℓp_gen (by simpa using hsum_sq)
  have hHS : S.IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top S b]
    exact (S.hilbertSchmidtEnergy_ne_top_iff_memℓp b).mpr hmem
  rw [← hSS]
  exact hHS.comp_mem_traceClass hHS

private theorem operatorTrace_eq_zero_of_isPositive_of_not_mem_traceClass {T : H →L[ℂ] H}
    (hpos : T.IsPositive)
    (hnot : T ∉ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    T.operatorTrace = 0 := by
  let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose
  rw [ContinuousLinearMap.operatorTrace_def]
  refine tsum_eq_zero_of_not_summable fun hs ↦ hnot ?_
  exact mem_traceClass_of_isPositive_of_hasSummableDiagonalTrace hpos b₀ hs

private theorem spectrum_subset_Icc_of_isDensityOp {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    spectrum ℝ ρ ⊆ Set.Icc 0 1 := by
  have h0 : 0 ≤ ρ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hρ.isPositive
  have hspec0 : ∀ x ∈ spectrum ℝ ρ, 0 ≤ x :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg ρ hρ.isSelfAdjoint).mp h0
  have hnorm : ‖ρ‖ ≤ 1 := by
    have hnuc : ρ.nuclearENorm = 1 := by
      rw [ContinuousLinearMap.nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive
        hρ.isPositive hρ.mem_traceClass, hρ.operatorTrace]
      simp
    have he : ‖ρ‖ₑ ≤ 1 := hnuc ▸ ρ.enorm_le_nuclearENorm
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top he
    rwa [toReal_eNorm, ENNReal.toReal_one] at htr
  intro x hx
  refine ⟨hspec0 x hx, ?_⟩
  rcases subsingleton_or_nontrivial H with _ | _
  · have htr0 := hρ.operatorTrace
    rw [Subsingleton.elim ρ 0, ContinuousLinearMap.operatorTrace_zero] at htr0
    exact (zero_ne_one htr0).elim
  · have hxC : (algebraMap ℝ ℂ x) ∈ spectrum ℂ ρ := (spectrum.algebraMap_mem_iff ℂ).mpr hx
    have hle : ‖algebraMap ℝ ℂ x‖ ≤ ‖ρ‖ := spectrum.norm_le_norm_of_mem hxC
    have habs : |x| ≤ 1 := by
      calc
        |x| = ‖(x : ℂ)‖ := (Complex.norm_real x).symm
        _ ≤ ‖ρ‖ := hle
        _ ≤ 1 := hnorm
    exact (abs_le.mp habs).2

private theorem isPositive_cfc_negMulLog_of_isDensityOp {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    (cfc Real.negMulLog ρ).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive]
  refine cfc_nonneg fun x hx ↦ ?_
  have hx' := spectrum_subset_Icc_of_isDensityOp hρ hx
  exact Real.negMulLog_nonneg hx'.1 hx'.2

/-! #### Unitary conjugation invariance & `opRelativeEntropy_self` -/

/-- Unitary conjugation preserves finiteness of von Neumann entropy. -/
@[simp]
theorem hasFiniteVonNeumannEntropy_unitary_conj (U : H ≃ₗᵢ[ℂ] H) (ρ : H →L[ℂ] H) :
    HasFiniteVonNeumannEntropy
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) ↔
    HasFiniteVonNeumannEntropy ρ := by
  rw [hasFiniteVonNeumannEntropy_def, hasFiniteVonNeumannEntropy_def, ← unitaryConj_cfc]
  exact unitaryConj_mem_traceClass_iff U (cfc Real.negMulLog ρ)

/-- Unitary conjugation preserves `opVonNeumannEntropy` whenever `HasFiniteVonNeumannEntropy ρ`. -/
theorem opVonNeumannEntropy_unitary_conj_of_hasFinite (U : H ≃ₗᵢ[ℂ] H) {ρ : H →L[ℂ] H}
    (hfin : HasFiniteVonNeumannEntropy ρ) :
    opVonNeumannEntropy
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) =
    opVonNeumannEntropy ρ := by
  rw [opVonNeumannEntropy_def, opVonNeumannEntropy_def, ← unitaryConj_cfc,
    operatorTrace_unitaryConj_of_mem_traceClass U hfin]

/-- Unitary conjugation preserves `opVonNeumannEntropy` for every density operator `ρ`
(Observation 2, Section 5, line 408). -/
theorem opVonNeumannEntropy_unitary_conj (U : H ≃ₗᵢ[ℂ] H) {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    opVonNeumannEntropy
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) =
    opVonNeumannEntropy ρ := by
  by_cases hfin : HasFiniteVonNeumannEntropy ρ
  · exact opVonNeumannEntropy_unitary_conj_of_hasFinite U hfin
  · have hpos1 : (cfc Real.negMulLog ρ).IsPositive := isPositive_cfc_negMulLog_of_isDensityOp hρ
    have hρ' :
        IsDensityOp
          (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
            U.symm.toLinearIsometry.toContinuousLinearMap) := by
      rw [← conjCLM_def]
      exact hρ.conjCLM U
    have hpos2 := isPositive_cfc_negMulLog_of_isDensityOp hρ'
    have hfin' : ¬HasFiniteVonNeumannEntropy
        (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) :=
      mt (hasFiniteVonNeumannEntropy_unitary_conj U ρ).mp hfin
    rw [opVonNeumannEntropy_def, opVonNeumannEntropy_def,
      operatorTrace_eq_zero_of_isPositive_of_not_mem_traceClass hpos2 hfin',
      operatorTrace_eq_zero_of_isPositive_of_not_mem_traceClass hpos1 hfin]

/-- Nonnegativity of `opVonNeumannEntropy` for every density operator `ρ`. -/
theorem opVonNeumannEntropy_nonneg {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    0 ≤ opVonNeumannEntropy ρ := by
  have hpos := isPositive_cfc_negMulLog_of_isDensityOp hρ
  by_cases hfin : HasFiniteVonNeumannEntropy ρ
  · rw [opVonNeumannEntropy_def]
    exact ContinuousLinearMap.re_operatorTrace_nonneg_of_isPositive hpos hfin
  · rw [opVonNeumannEntropy_def,
      operatorTrace_eq_zero_of_isPositive_of_not_mem_traceClass hpos hfin, RCLike.zero_re]

/-- Nonnegativity of `opVonNeumannEntropyEReal` for every density operator `ρ`. -/
theorem opVonNeumannEntropyEReal_nonneg {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    0 ≤ opVonNeumannEntropyEReal ρ := by
  by_cases hfin : HasFiniteVonNeumannEntropy ρ
  · rw [opVonNeumannEntropyEReal_of_hasFinite hfin]
    exact EReal.coe_nonneg.mpr (opVonNeumannEntropy_nonneg hρ)
  · rw [opVonNeumannEntropyEReal_of_not_hasFinite hfin]
    exact le_top

/-- Unitary conjugation preserves `opVonNeumannEntropyEReal` for every density operator `ρ`. -/
theorem opVonNeumannEntropyEReal_unitary_conj (U : H ≃ₗᵢ[ℂ] H) {ρ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) :
    opVonNeumannEntropyEReal
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) =
    opVonNeumannEntropyEReal ρ := by
  by_cases hfin : HasFiniteVonNeumannEntropy ρ
  · have hfin' : HasFiniteVonNeumannEntropy
        (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) :=
      (hasFiniteVonNeumannEntropy_unitary_conj U ρ).mpr hfin
    rw [opVonNeumannEntropyEReal_of_hasFinite hfin', opVonNeumannEntropyEReal_of_hasFinite hfin,
      opVonNeumannEntropy_unitary_conj U hρ]
  · have hfin' : ¬HasFiniteVonNeumannEntropy
        (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) :=
      mt (hasFiniteVonNeumannEntropy_unitary_conj U ρ).mp hfin
    rw [opVonNeumannEntropyEReal_of_not_hasFinite hfin',
      opVonNeumannEntropyEReal_of_not_hasFinite hfin]

/-- Unitary conjugation preserves `opCrossEntropy` whenever `ρ` belongs to the trace-class ideal. -/
theorem opCrossEntropy_unitary_conj_of_mem_traceClass (U : H ≃ₗᵢ[ℂ] H) {ρ : H →L[ℂ] H}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (σ : H →L[ℂ] H) :
    opCrossEntropy
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap)
      (U.toLinearIsometry.toContinuousLinearMap ∘L σ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) =
    opCrossEntropy ρ σ := by
  rw [opCrossEntropy_def, opCrossEntropy_def]
  refine iSup_congr fun ε ↦ ?_
  rw [← unitaryConj_cfc]
  have hcomp :
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) ∘L
        (U.toLinearIsometry.toContinuousLinearMap ∘L
          cfc (fun x : ℝ ↦ Real.log (x + ε.1)) σ ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) =
      U.toLinearIsometry.toContinuousLinearMap ∘L
        (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1)) σ) ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := by
    ext x; simp
  have hmem :
      ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1)) σ ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    have hfin : ρ.nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hρ
    exact ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _
  rw [hcomp, operatorTrace_unitaryConj_of_mem_traceClass U hmem]

/-- Unitary conjugation preserves `opCrossEntropy` for every density operator `ρ`. -/
theorem opCrossEntropy_unitary_conj (U : H ≃ₗᵢ[ℂ] H) {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ)
    (σ : H →L[ℂ] H) :
    opCrossEntropy
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap)
      (U.toLinearIsometry.toContinuousLinearMap ∘L σ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) =
    opCrossEntropy ρ σ :=
  opCrossEntropy_unitary_conj_of_mem_traceClass U hρ.mem_traceClass σ

/-- **Equation (5.15) in Lemma 4**: Unitary conjugation invariance of
`opRelativeEntropy` for arbitrary bounded operators `ρ, σ : H →L[ℂ] H`. -/
theorem opRelativeEntropy_unitary_conj (U : H ≃ₗᵢ[ℂ] H) (ρ σ : H →L[ℂ] H) :
    opRelativeEntropy
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap)
      (U.toLinearIsometry.toContinuousLinearMap ∘L σ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) =
    opRelativeEntropy ρ σ := by
  let conj := fun (W : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) ↦
    W.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      W.symm.toLinearIsometry.toContinuousLinearMap
  have hproj_iff (W : H ≃ₗᵢ[ℂ] H) (A P : H →L[ℂ] H) :
      IsFiniteRankCommProj A P → IsFiniteRankCommProj (conj W A) (conj W P) := by
    rintro ⟨hstar, hcomm, htr⟩
    refine ⟨?_, ?_, (unitaryConj_mem_traceClass_iff W P).mpr htr⟩
    · exact ⟨hstar.isIdempotentElem.map (unitaryConjStarAlgEquiv W),
        hstar.isSelfAdjoint.map (unitaryConjStarAlgEquiv W)⟩
    · exact hcomm.map (unitaryConjStarAlgEquiv W)
  have heval (P : H →L[ℂ] H)
      (htr : P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
      opRelEntropyProj (conj U P) (conj U ρ) (conj U σ) = opRelEntropyProj P ρ σ := by
    have hfin : P.nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using htr
    rw [opRelEntropyProj_def, opRelEntropyProj_def]
    refine iSup_congr fun ε ↦ ?_
    have hc1 : conj U P ∘L cfc Real.negMulLog (conj U ρ) =
        conj U (P ∘L cfc Real.negMulLog ρ) := by
      rw [← unitaryConj_cfc]; ext x; simp [conj]
    have hc2 : conj U P ∘L conj U ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1)) (conj U σ) =
        conj U (P ∘L ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1)) σ) := by
      rw [← unitaryConj_cfc]; ext x; simp [conj]
    have hc3 : conj U P ∘L conj U ρ = conj U (P ∘L ρ) := by ext x; simp [conj]
    have hc4 : conj U P ∘L conj U σ = conj U (P ∘L σ) := by ext x; simp [conj]
    rw [hc1, hc2, hc3, hc4,
      operatorTrace_unitaryConj_of_mem_traceClass U
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _),
      operatorTrace_unitaryConj_of_mem_traceClass U
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _),
      operatorTrace_unitaryConj_of_mem_traceClass U
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _),
      operatorTrace_unitaryConj_of_mem_traceClass U
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _)]
  let e : {P : H →L[ℂ] H // IsFiniteRankCommProj ρ P} ≃
      {P' : H →L[ℂ] H // IsFiniteRankCommProj (conj U ρ) P'} :=
    { toFun := fun ⟨P, hP⟩ ↦ ⟨conj U P, hproj_iff U ρ P hP⟩
      invFun := fun ⟨P', hP'⟩ ↦ ⟨conj U.symm P', by
        have h := hproj_iff U.symm (conj U ρ) P' hP'
        have hρ_eq : conj U.symm (conj U ρ) = ρ := by ext x; simp [conj]
        rwa [hρ_eq] at h⟩
      left_inv := fun ⟨P, _⟩ ↦ Subtype.ext (by ext x; simp [conj])
      right_inv := fun ⟨P', _⟩ ↦ Subtype.ext (by ext x; simp [conj]) }
  rw [opRelativeEntropy_def, opRelativeEntropy_def, ← e.iSup_comp]
  exact iSup_congr fun ⟨P, hP⟩ ↦ heval P hP.2.2

/-- Vanishing self-relative entropy `S(ρ ‖ ρ) = 0` for **every** density operator `ρ` on `H`,
including states with infinite von Neumann entropy (`¬HasFiniteVonNeumannEntropy ρ`). -/
@[simp]
theorem opRelativeEntropy_self {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    opRelativeEntropy ρ ρ = 0 := by
  refine le_antisymm ?_ (opRelativeEntropy_nonneg ρ ρ)
  rw [opRelativeEntropy_def]
  refine iSup_le fun ⟨P, hP⟩ ↦ iSup_le fun ⟨ε, hε⟩ ↦ ?_
  have hP_fin : P.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hP.2.2
  have h0 : 0 ≤ ρ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hρ.isPositive
  have hspec0 : ∀ x ∈ spectrum ℝ ρ, 0 ≤ x :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg ρ hρ.isSelfAdjoint).mp h0
  let fε : ℝ → ℝ := fun x ↦ Real.log (x + ε)
  have hfε_cont : ContinuousOn fε (spectrum ℝ ρ) := by
    refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
    linarith [hspec0 x hx]
  let g : ℝ → ℝ := fun x ↦ Real.negMulLog x + x * fε x
  have hg_cont_mul : ContinuousOn (fun x : ℝ ↦ x * fε x) (spectrum ℝ ρ) :=
    continuousOn_id.mul hfε_cont
  have hcfc_g : cfc g ρ = cfc Real.negMulLog ρ + ρ ∘L cfc fε ρ := by
    have h1 := cfc_add ρ Real.negMulLog (fun x : ℝ ↦ x * fε x)
      Real.continuous_negMulLog.continuousOn hg_cont_mul
    have h2 := cfc_mul (fun x : ℝ ↦ x) fε ρ continuousOn_id hfε_cont
    rw [cfc_id' ℝ ρ hρ.isSelfAdjoint] at h2
    exact h1.trans (congrArg (cfc Real.negMulLog ρ + ·) h2)
  have hg_nonneg : 0 ≤ cfc g ρ := by
    refine cfc_nonneg fun x hx ↦ ?_
    dsimp only [g, fε]
    rcases eq_or_lt_of_le (hspec0 x hx) with rfl | hx_pos
    · simp
    · rw [Real.negMulLog, neg_mul]
      have hlog : Real.log x ≤ Real.log (x + ε) := Real.log_le_log hx_pos (by linarith)
      nlinarith
  have hcomm_g : Commute P (cfc g ρ) := (hP.2.1.symm.cfc_real g).symm
  have hPg_eq : P ∘L cfc g ρ = P * cfc g ρ * star P := by
    calc
      P ∘L cfc g ρ = (P * P) * cfc g ρ := by rw [hP.1.isIdempotentElem.eq]; rfl
      _ = P * (P * cfc g ρ) := mul_assoc _ _ _
      _ = P * (cfc g ρ * P) := by rw [hcomm_g.eq]
      _ = P * cfc g ρ * star P := by rw [hP.1.isSelfAdjoint.star_eq, mul_assoc]
  have hPg_pos : (P ∘L cfc g ρ).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive, hPg_eq]
    exact star_right_conjugate_nonneg hg_nonneg P
  have hPg_mem :
      P ∘L cfc g ρ ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hP_fin _
  have htr_nonneg : 0 ≤ RCLike.re (P ∘L cfc g ρ).operatorTrace :=
    ContinuousLinearMap.re_operatorTrace_nonneg_of_isPositive hPg_pos hPg_mem
  have hsplit :
      P ∘L cfc g ρ = (P ∘L cfc Real.negMulLog ρ) + (P ∘L ρ ∘L cfc fε ρ) := by
    rw [hcfc_g, ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc]
  have htr_add :
      (P ∘L cfc g ρ).operatorTrace =
        (P ∘L cfc Real.negMulLog ρ).operatorTrace + (P ∘L ρ ∘L cfc fε ρ).operatorTrace := by
    rw [hsplit]
    exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hP_fin _)
      (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hP_fin _)
  have hre_add :
      RCLike.re (P ∘L cfc Real.negMulLog ρ).operatorTrace +
          RCLike.re (P ∘L ρ ∘L cfc fε ρ).operatorTrace =
        RCLike.re (P ∘L cfc g ρ).operatorTrace := by
    rw [← map_add, htr_add]
  have hval_nonpos :
      -RCLike.re (P ∘L cfc Real.negMulLog ρ).operatorTrace -
        RCLike.re (P ∘L ρ ∘L cfc fε ρ).operatorTrace -
        RCLike.re (P ∘L ρ).operatorTrace +
        RCLike.re (P ∘L ρ).operatorTrace ≤ 0 := by
    linarith
  exact EReal.coe_nonpos.mpr hval_nonpos

/-! ### 2. Spectral evaluation helpers and entropy–cross-entropy decomposition -/

private theorem cfc_apply_of_eigenvector {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ T)) {v : H} {μ : ℝ} (hv : T v = (μ : ℂ) • v) :
    cfc f T v = (f μ : ℂ) • v :=
  IsSelfAdjoint.cfc_apply_of_apply_eq_smul hT hv f hf

/-- Eigenbasis characterization of `HasFiniteVonNeumannEntropy`: if `b : HilbertBasis ι ℂ H` is an
orthonormal eigenbasis of a self-adjoint operator `ρ` with eigenvalues `lam i ∈ [0, 1]`, then
`HasFiniteVonNeumannEntropy ρ ↔ Summable (fun i ↦ Real.negMulLog (lam i))`. -/
theorem hasFiniteVonNeumannEntropy_iff_summable_of_eigenbasis {ι : Type*} {ρ : H →L[ℂ] H}
    (hρ_sa : IsSelfAdjoint ρ) (b : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hev : ∀ i, ρ (b i) = (lam i : ℂ) • b i) :
    HasFiniteVonNeumannEntropy ρ ↔ Summable (fun i ↦ Real.negMulLog (lam i)) := by
  have hcfc_ev (i : ι) :
      cfc Real.negMulLog ρ (b i) = (Real.negMulLog (lam i) : ℂ) • b i :=
    cfc_apply_of_eigenvector hρ_sa Real.continuous_negMulLog.continuousOn (hev i)
  have hdiag (i : ι) :
      ⟪b i, cfc Real.negMulLog ρ (b i)⟫_ℂ = (Real.negMulLog (lam i) : ℂ) := by
    rw [hcfc_ev i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hpos_cfc : (cfc Real.negMulLog ρ).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    have hsa : IsSelfAdjoint (cfc Real.negMulLog ρ) := cfc_predicate Real.negMulLog ρ
    have hadj : (cfc Real.negMulLog ρ).adjoint = cfc Real.negMulLog ρ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
    refine ⟨hsa, fun x ↦ ?_⟩
    have hsym : ⟪cfc Real.negMulLog ρ x, x⟫_ℂ = ⟪x, cfc Real.negMulLog ρ x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    have hconj : star ⟪x, cfc Real.negMulLog ρ x⟫_ℂ = ⟪x, cfc Real.negMulLog ρ x⟫_ℂ := by
      rw [RCLike.star_def, inner_conj_symm, hsym]
    have him : (⟪x, cfc Real.negMulLog ρ x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    rw [hsym, Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    have hsum_x := (cfc Real.negMulLog ρ).hasSum_smul_repr_of_apply_eq_smul b
      (fun i ↦ (Real.negMulLog (lam i) : ℂ)) hcfc_ev x
    have hre := (hsum_x.mapL (innerSL ℂ x)).mapL Complex.reCLM
    change 0 ≤ Complex.reCLM ((innerSL ℂ x) (cfc Real.negMulLog ρ x))
    rw [← hre.tsum_eq]
    refine tsum_nonneg fun i ↦ ?_
    change 0 ≤ (⟪x, (Real.negMulLog (lam i) : ℂ) • b.repr x i • b i⟫_ℂ).re
    rw [b.repr_apply_apply, inner_smul_right, inner_smul_right]
    have h1 : ⟪x, b i⟫_ℂ = star ⟪b i, x⟫_ℂ := (inner_conj_symm _ _).symm
    have hmul : ⟪b i, x⟫_ℂ * ⟪x, b i⟫_ℂ = ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, RCLike.star_def, mul_comm ⟪b i, x⟫_ℂ _, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Real.negMulLog_nonneg (hlam0 i) (hlam1 i)) (sq_nonneg _)
  rw [hasFiniteVonNeumannEntropy_def]
  refine ⟨fun hmem ↦ ?_, fun hsum ↦ ?_⟩
  · have hn := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem b
    refine hn.congr fun i ↦ ?_
    rw [hdiag i, Complex.norm_real, Real.norm_of_nonneg (Real.negMulLog_nonneg (hlam0 i) (hlam1 i))]
  · refine mem_traceClass_of_isPositive_of_hasSummableDiagonalTrace hpos_cfc b ?_
    change Summable fun i ↦ ⟪b i, cfc Real.negMulLog ρ (b i)⟫_ℂ
    simp_rw [hdiag]
    exact Complex.ofRealCLM.summable hsum

/-- Eigenbasis evaluation of `opVonNeumannEntropy`: if `b : HilbertBasis ι ℂ H` is an orthonormal
eigenbasis of `ρ` with eigenvalues `lam i ∈ [0, 1]` and `Summable (Real.negMulLog ∘ lam)`, then
`opVonNeumannEntropy ρ = ∑' i, Real.negMulLog (lam i)`. -/
theorem opVonNeumannEntropy_eq_tsum_of_eigenbasis {ι : Type*} {ρ : H →L[ℂ] H}
    (hρ_sa : IsSelfAdjoint ρ) (b : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hev : ∀ i, ρ (b i) = (lam i : ℂ) • b i)
    (hsum : Summable (fun i ↦ Real.negMulLog (lam i))) :
    opVonNeumannEntropy ρ = ∑' i : ι, Real.negMulLog (lam i) := by
  have hmem : HasFiniteVonNeumannEntropy ρ :=
    (hasFiniteVonNeumannEntropy_iff_summable_of_eigenbasis hρ_sa b hlam0 hlam1 hev).mpr hsum
  have hdiag (i : ι) :
      ⟪b i, cfc Real.negMulLog ρ (b i)⟫_ℂ = (Real.negMulLog (lam i) : ℂ) := by
    rw [cfc_apply_of_eigenvector hρ_sa Real.continuous_negMulLog.continuousOn (hev i),
      inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  rw [opVonNeumannEntropy_def,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
  simp_rw [hdiag]
  have hc : HasSum (fun i : ι ↦ (Real.negMulLog (lam i) : ℂ))
      (∑' i : ι, (Real.negMulLog (lam i) : ℂ)) := (Complex.ofRealCLM.summable hsum).hasSum
  have hre := hc.mapL Complex.reCLM
  simpa [RCLike.re_to_complex] using hre.tsum_eq.symm.trans hsum.hasSum.tsum_eq

/-- Monotonicity of regularized logarithmic expectations: for positive trace-class `A`, positive
`σ`, and `0 < ε₁ ≤ ε₂`,
`-Re Tr(A ∘L cfc (log(· + ε₂)) σ) ≤ -Re Tr(A ∘L cfc (log(· + ε₁)) σ)`. -/
theorem neg_re_operatorTrace_comp_cfc_log_add_antitone {A σ : H →L[ℂ] H}
    (hA_pos : A.IsPositive)
    (hA_mem : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hσ_pos : σ.IsPositive) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) :
    -RCLike.re (A ∘L cfc (fun x : ℝ ↦ Real.log (x + ε₂)) σ).operatorTrace ≤
      -RCLike.re (A ∘L cfc (fun x : ℝ ↦ Real.log (x + ε₁)) σ).operatorTrace := by
  have h0σ : 0 ≤ σ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hσ_pos
  have hspecσ : ∀ x ∈ spectrum ℝ σ, 0 ≤ x :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg σ hσ_pos.isSelfAdjoint).mp h0σ
  have hc1 : ContinuousOn (fun x : ℝ ↦ Real.log (x + ε₁)) (spectrum ℝ σ) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hspecσ x hx]
  have hc2 : ContinuousOn (fun x : ℝ ↦ Real.log (x + ε₂)) (spectrum ℝ σ) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hspecσ x hx]
  have hmono :
      cfc (fun x : ℝ ↦ Real.log (x + ε₁)) σ ≤ cfc (fun x : ℝ ↦ Real.log (x + ε₂)) σ :=
    cfc_mono (fun x hx ↦ Real.log_le_log (by linarith [hspecσ x hx]) (by linarith)) hc1 hc2
  have hdiff_nonneg :
      0 ≤ cfc (fun x : ℝ ↦ Real.log (x + ε₂)) σ - cfc (fun x : ℝ ↦ Real.log (x + ε₁)) σ :=
    sub_nonneg.mpr hmono
  have h0A : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA_pos
  let S := CFC.sqrt A
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hSS : S ∘L S = A := CFC.sqrt_mul_sqrt_self A h0A
  let D := cfc (fun x : ℝ ↦ Real.log (x + ε₂)) σ - cfc (fun x : ℝ ↦ Real.log (x + ε₁)) σ
  have hSDS_pos : (S ∘L D ∘L S).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    have hc := star_right_conjugate_nonneg hdiff_nonneg S
    rwa [hS_sa.star_eq] at hc
  have hA_fin : A.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA_mem
  have hS_HS : S.IsHilbertSchmidt := by
    let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top S b₀]
    refine (S.hilbertSchmidtEnergy_ne_top_iff_memℓp b₀).mpr ?_
    have hdiag (i) : ⟪b₀ i, A (b₀ i)⟫_ℂ = ((‖S (b₀ i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hSS, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
      have hsa' : S.adjoint = S := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hS_sa.star_eq]
      rw [hsa', inner_self_eq_norm_sq_to_K]
      norm_cast
    have hn := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hA_mem b₀).congr
      fun i ↦ by rw [hdiag i, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact memℓp_gen (by simpa using hn)
  have hSDS_mem :
      S ∘L D ∘L S ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    (hS_HS.comp_right D).comp_mem_traceClass hS_HS
  have htr_eq : (S ∘L D ∘L S).operatorTrace = (A ∘L D).operatorTrace := by
    calc
      (S ∘L (D ∘L S)).operatorTrace = ((D ∘L S) ∘L S).operatorTrace :=
        hS_HS.operatorTrace_comp_comm (hS_HS.comp_left D)
      _ = (D ∘L A).operatorTrace := by rw [ContinuousLinearMap.comp_assoc, hSS]
      _ = (A ∘L D).operatorTrace :=
        ContinuousLinearMap.operatorTrace_comp_comm hA_fin D
  have hnonneg : 0 ≤ RCLike.re (A ∘L D).operatorTrace := by
    rw [← htr_eq]
    exact ContinuousLinearMap.re_operatorTrace_nonneg_of_isPositive hSDS_pos hSDS_mem
  have hAD :
      (A ∘L D).operatorTrace =
        (A ∘L cfc (fun x : ℝ ↦ Real.log (x + ε₂)) σ).operatorTrace -
          (A ∘L cfc (fun x : ℝ ↦ Real.log (x + ε₁)) σ).operatorTrace := by
    have hsub_eq :
        A ∘L cfc (fun x : ℝ ↦ Real.log (x + ε₂)) σ =
          A ∘L D + A ∘L cfc (fun x : ℝ ↦ Real.log (x + ε₁)) σ := by
      dsimp only [D]; rw [ContinuousLinearMap.comp_sub, sub_add_cancel]
    have hadd := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hA_fin D)
      (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hA_fin
        (cfc (fun x : ℝ ↦ Real.log (x + ε₁)) σ))
    rw [← hsub_eq] at hadd
    exact eq_sub_of_add_eq hadd.symm
  have hre :
      RCLike.re (A ∘L D).operatorTrace =
        RCLike.re (A ∘L cfc (fun x : ℝ ↦ Real.log (x + ε₂)) σ).operatorTrace -
          RCLike.re (A ∘L cfc (fun x : ℝ ↦ Real.log (x + ε₁)) σ).operatorTrace := by
    rw [← RCLike.reCLM_apply, hAD, map_sub]
  linarith

private theorem ennreal_tsum_iSup_nat {α : Type*} {f : α → ℕ → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a)) :
    (∑' a : α, ⨆ m : ℕ, f a m) = ⨆ m : ℕ, ∑' a : α, f a m := by
  calc
    (∑' a : α, ⨆ m : ℕ, f a m) = ⨆ s : Finset α, ∑ a ∈ s, ⨆ m : ℕ, f a m := tsum_eq_iSup_sum
    _ = ⨆ s : Finset α, ⨆ m : ℕ, ∑ a ∈ s, f a m := by
          simp_rw [ENNReal.finsetSum_iSup_of_monotone hf]
    _ = ⨆ m : ℕ, ⨆ s : Finset α, ∑ a ∈ s, f a m := iSup_comm
    _ = ⨆ m : ℕ, ∑' a : α, f a m := by simp_rw [← tsum_eq_iSup_sum]

private theorem log_one_add_sub_log_add_nonneg {μ δ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hδ : 0 < δ) :
    0 ≤ Real.log (1 + δ) - Real.log (μ + δ) := by
  exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))

private theorem log_one_add_sub_log_add_antitone {μ δ₁ δ₂ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) :
    Real.log (1 + δ₂) - Real.log (μ + δ₂) ≤ Real.log (1 + δ₁) - Real.log (μ + δ₁) := by
  have h1 : 0 < μ + δ₁ := by linarith
  have h2 : 0 < μ + δ₂ := by linarith
  rw [← Real.log_div (by linarith) h2.ne', ← Real.log_div (by linarith) h1.ne']
  refine Real.log_le_log (div_pos (by linarith) h2) ?_
  have hrew1 : (1 + δ₁) / (μ + δ₁) = 1 + (1 - μ) / (μ + δ₁) := by field_simp; ring
  have hrew2 : (1 + δ₂) / (μ + δ₂) = 1 + (1 - μ) / (μ + δ₂) := by field_simp; ring
  rw [hrew1, hrew2]
  exact add_le_add_right
    (div_le_div_of_nonneg_left (by linarith : 0 ≤ 1 - μ) h1 (by linarith : μ + δ₁ ≤ μ + δ₂)) 1

private theorem iSup_eps_eq_iSup_nat_antitone {g : ℝ → ℝ}
    (hg : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → g ε₂ ≤ g ε₁) :
    (⨆ ε : {ε : ℝ // 0 < ε}, ((g ε.1 : ℝ) : EReal)) =
      ⨆ m : ℕ, ((g (1 / (m + 1 : ℝ)) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun ⟨ε, hε⟩ ↦ ?_) (iSup_le fun m ↦ ?_)
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm1 : 0 < (m + 1 : ℝ) := by positivity
    have hδ_pos : 0 < 1 / (m + 1 : ℝ) := by positivity
    have hδ_le : 1 / (m + 1 : ℝ) ≤ ε := by
      rw [div_le_iff₀ hm1]
      have hlt : 1 / ε < m + 1 := lt_trans hm (lt_add_one (m : ℝ))
      have hmul := (div_lt_iff₀ hε).mp hlt
      linarith
    exact le_trans (EReal.coe_le_coe_iff.mpr (hg hδ_pos hδ_le))
      (le_iSup (fun k : ℕ ↦ ((g (1 / (k + 1 : ℝ)) : ℝ) : EReal)) m)
  · exact le_iSup (fun ε : {ε : ℝ // 0 < ε} ↦ ((g ε.1 : ℝ) : EReal))
      ⟨1 / (m + 1 : ℝ), by positivity⟩

private theorem exists_eigenbasis_of_isDensityOp {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (lam : s → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i ≤ 1) ∧ HasSum lam 1 ∧
      (∀ i, ρ (b i) = (lam i : ℂ) • b i) := by
  have hfin : ρ.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hρ.mem_traceClass
  have hcomp : IsCompactOperator ρ := ρ.isCompactOperator_of_nuclearENorm_ne_top hfin
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hcomp hρ.isPositive.isSymmetric
  let lam : s → ℝ := fun i ↦ RCLike.re (nu i)
  have hTb (i : s) : ρ (b i) = (lam i : ℂ) • b i := by
    have hconj : starRingEnd ℂ (nu i) = nu i :=
      hρ.isPositive.isSymmetric.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector (hev i))
    have hreal : ((lam i : ℝ) : ℂ) = nu i := RCLike.conj_eq_iff_re.mp hconj
    rw [hreal, hb_coe]
    exact (hev i).apply_eq_smul
  have hdiag (i : s) : ⟪b i, ρ (b i)⟫_ℂ = (lam i : ℂ) := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hlam0 (i : s) : 0 ≤ lam i := by
    have h := hρ.isPositive.re_inner_nonneg_right (b i)
    rw [hdiag i] at h
    simpa [RCLike.re_to_complex] using h
  have hsum : HasSum lam 1 := by
    have hsumC : Summable fun i : s ↦ ⟪b i, ρ (b i)⟫_ℂ :=
      ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hρ.mem_traceClass b
    have htsum := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      hρ.mem_traceClass b
    rw [hρ.operatorTrace] at htsum
    have hsumR : Summable lam := by
      simpa [hdiag] using RCLike.reCLM.summable hsumC
    refine hsumR.hasSum_iff.mpr ?_
    have hre := congrArg RCLike.reCLM htsum
    rw [RCLike.reCLM.map_tsum hsumC] at hre
    simpa [hdiag] using hre
  have hlam1 (i : s) : lam i ≤ 1 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum i fun j _ ↦ hlam0 j
  exact ⟨s, b, lam, hlam0, hlam1, hsum, hTb⟩

private theorem re_operatorTrace_comp_cfc_log_add_eq_tsum {κ : Type*} {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ_sa : IsSelfAdjoint σ) (B : HilbertBasis κ ℂ H) {ν : κ → ℝ}
    (hν0 : ∀ j, 0 ≤ ν j) (hB : ∀ j, σ (B j) = (ν j : ℂ) • B j) {ε : ℝ} (hε : 0 < ε) :
    -RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace =
      ∑' j : κ, RCLike.re ⟪B j, ρ (B j)⟫_ℂ * (-Real.log (ν j + ε)) := by
  have hspec : ∀ x ∈ spectrum ℝ σ, 0 ≤ x := by
    have hpos : σ.IsPositive := by
      rw [ContinuousLinearMap.isPositive_iff']
      have hadj : σ.adjoint = σ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hσ_sa.star_eq]
      refine ⟨hσ_sa, fun x ↦ ?_⟩
      have hsym : ⟪σ x, x⟫_ℂ = ⟪x, σ x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
      have hconj : star ⟪x, σ x⟫_ℂ = ⟪x, σ x⟫_ℂ := by
        rw [RCLike.star_def, inner_conj_symm, hsym]
      have him : (⟪x, σ x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
      rw [hsym, Complex.nonneg_iff]
      refine ⟨?_, him.symm⟩
      have hs := σ.hasSum_smul_repr_of_apply_eq_smul B (fun j ↦ (ν j : ℂ)) hB x
      have hre := (hs.mapL (innerSL ℂ x)).mapL Complex.reCLM
      change 0 ≤ Complex.reCLM ((innerSL ℂ x) (σ x))
      rw [← hre.tsum_eq]
      refine tsum_nonneg fun j ↦ ?_
      change 0 ≤ (⟪x, (ν j : ℂ) • B.repr x j • B j⟫_ℂ).re
      rw [B.repr_apply_apply, inner_smul_right, inner_smul_right]
      have h1 : ⟪x, B j⟫_ℂ = star ⟪B j, x⟫_ℂ := (inner_conj_symm _ _).symm
      have hmul : ⟪B j, x⟫_ℂ * ⟪x, B j⟫_ℂ = ((‖⟪B j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [h1, RCLike.star_def, mul_comm ⟪B j, x⟫_ℂ _, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]
      rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (hν0 j) (sq_nonneg _)
    exact (StarOrderedRing.nonneg_iff_spectrum_nonneg σ hσ_sa).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)
  have hf_cont : ContinuousOn (fun x : ℝ ↦ Real.log (x + ε)) (spectrum ℝ σ) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hspec x hx]
  let L := cfc (fun x : ℝ ↦ Real.log (x + ε)) σ
  have hL_sa : IsSelfAdjoint L := cfc_predicate _ σ
  have hLB (j : κ) : L (B j) = (Real.log (ν j + ε) : ℂ) • B j :=
    cfc_apply_of_eigenvector hσ_sa hf_cont (hB j)
  have hLρ_mem :
      L ∘L ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    have hfin : ρ.nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hρ.mem_traceClass
    exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin L
  rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hρ.mem_traceClass L |>.symm,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hLρ_mem B]
  have hsumC : Summable fun j : κ ↦ ⟪B j, (L ∘L ρ) (B j)⟫_ℂ :=
    ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hLρ_mem B
  have hterm (j : κ) :
      RCLike.re ⟪B j, (L ∘L ρ) (B j)⟫_ℂ = RCLike.re ⟪B j, ρ (B j)⟫_ℂ * Real.log (ν j + ε) := by
    have hadj : L.adjoint = L := by rw [← ContinuousLinearMap.star_eq_adjoint, hL_sa.star_eq]
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hadj, hLB j,
      inner_smul_left, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, mul_comm]
  change -RCLike.reCLM (∑' j : κ, ⟪B j, (L ∘L ρ) (B j)⟫_ℂ) = _
  rw [RCLike.reCLM.map_tsum hsumC, ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  rw [RCLike.reCLM_apply, hterm j]
  ring

/-- Spectral evaluation of `opCrossEntropy ρ σ` in an orthonormal eigenbasis `B` of `σ` with
strictly positive eigenvalues `0 < ν j ≤ 1`:
`opCrossEntropy ρ σ = (∑' j, ENNReal.ofReal (Re ⟪B j, ρ (B j)⟫ * (-log (ν j)))).toEReal`. -/
theorem opCrossEntropy_eq_toEReal_tsum_of_pos_eigenbasis {κ : Type*} {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ_sa : IsSelfAdjoint σ) (B : HilbertBasis κ ℂ H) {ν : κ → ℝ}
    (hν_pos : ∀ j, 0 < ν j) (hν1 : ∀ j, ν j ≤ 1) (hB : ∀ j, σ (B j) = (ν j : ℂ) • B j) :
    opCrossEntropy ρ σ =
      (∑' j : κ, ENNReal.ofReal (RCLike.re ⟪B j, ρ (B j)⟫_ℂ * (-Real.log (ν j)))).toEReal := by
  let p : κ → ℝ := fun j ↦ RCLike.re ⟪B j, ρ (B j)⟫_ℂ
  have hp0 (j : κ) : 0 ≤ p j := hρ.isPositive.re_inner_nonneg_right (B j)
  have hp_sum : HasSum p 1 := by
    have hsumC := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hρ.mem_traceClass B
    have htsum := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      hρ.mem_traceClass B
    rw [hρ.operatorTrace] at htsum
    have hp_summable : Summable p := RCLike.reCLM.summable hsumC
    refine hp_summable.hasSum_iff.mpr ?_
    have hre := congrArg RCLike.reCLM htsum
    rw [RCLike.reCLM.map_tsum hsumC] at hre
    simpa [p] using hre
  have hσ_pos : σ.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    have hadj : σ.adjoint = σ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hσ_sa.star_eq]
    refine ⟨hσ_sa, fun x ↦ ?_⟩
    have hsym : ⟪σ x, x⟫_ℂ = ⟪x, σ x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    have hconj : star ⟪x, σ x⟫_ℂ = ⟪x, σ x⟫_ℂ := by
      rw [RCLike.star_def, inner_conj_symm, hsym]
    have him : (⟪x, σ x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    rw [hsym, Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    have hs := σ.hasSum_smul_repr_of_apply_eq_smul B (fun j ↦ (ν j : ℂ)) hB x
    have hre := (hs.mapL (innerSL ℂ x)).mapL Complex.reCLM
    change 0 ≤ Complex.reCLM ((innerSL ℂ x) (σ x))
    rw [← hre.tsum_eq]
    refine tsum_nonneg fun j ↦ ?_
    change 0 ≤ (⟪x, (ν j : ℂ) • B.repr x j • B j⟫_ℂ).re
    rw [B.repr_apply_apply, inner_smul_right, inner_smul_right]
    have h1 : ⟪x, B j⟫_ℂ = star ⟪B j, x⟫_ℂ := (inner_conj_symm _ _).symm
    have hmul : ⟪B j, x⟫_ℂ * ⟪x, B j⟫_ℂ = ((‖⟪B j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, RCLike.star_def, mul_comm ⟪B j, x⟫_ℂ _, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hν_pos j).le (sq_nonneg _)
  let δ : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  have hδ_pos (m : ℕ) : 0 < δ m := by positivity
  let g : ℝ → ℝ := fun ε ↦ -RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace
  have hg_anti : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → g ε₂ ≤ g ε₁ :=
    fun _ _ h1 h12 ↦ neg_re_operatorTrace_comp_cfc_log_add_antitone
      hρ.isPositive hρ.mem_traceClass hσ_pos h1 h12
  rw [opCrossEntropy_def, iSup_eps_eq_iSup_nat_antitone hg_anti]
  let f : κ → ℕ → ℝ≥0∞ :=
    fun j m ↦ ENNReal.ofReal (p j * (Real.log (1 + δ m) - Real.log (ν j + δ m)))
  have hf_mono (j : κ) : Monotone (f j) := by
    intro m₁ m₂ hm
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hp0 j))
    refine log_one_add_sub_log_add_antitone (hν_pos j).le (hν1 j) (hδ_pos m₂) ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hf_sup (j : κ) :
      (⨆ m : ℕ, f j m) = ENNReal.ofReal (p j * (-Real.log (ν j))) := by
    have hδ_tend : Tendsto δ atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcont1 : Tendsto (fun m : ℕ ↦ Real.log (1 + δ m)) atTop (𝓝 (Real.log (1 + 0))) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.add hδ_tend)
    have hcont2 : Tendsto (fun m : ℕ ↦ Real.log (ν j + δ m)) atTop (𝓝 (Real.log (ν j + 0))) :=
      (Real.continuousAt_log (by linarith [hν_pos j])).tendsto.comp
        (tendsto_const_nhds.add hδ_tend)
    have hlim_real :
        Tendsto (fun m : ℕ ↦ p j * (Real.log (1 + δ m) - Real.log (ν j + δ m)))
          atTop (𝓝 (p j * (-Real.log (ν j)))) := by
      simpa using tendsto_const_nhds.mul (hcont1.sub hcont2)
    have hlim : Tendsto (f j) atTop (𝓝 (ENNReal.ofReal (p j * (-Real.log (ν j))))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
    exact iSup_eq_of_tendsto (hf_mono j) hlim
  have htsum_m (m : ℕ) :
      (∑' j : κ, f j m) = ENNReal.ofReal (Real.log (1 + δ m) + g (δ m)) := by
    have hg_eq := re_operatorTrace_comp_cfc_log_add_eq_tsum hρ hσ_sa B
      (fun j ↦ (hν_pos j).le) hB (hδ_pos m)
    have hsum_neglog : Summable fun j : κ ↦ p j * (-Real.log (ν j + δ m)) := by
      have hL_mem :
          cfc (fun x : ℝ ↦ Real.log (x + δ m)) σ ∘L ρ ∈
            ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
        have hfin : ρ.nuclearENorm < ∞ := by
          simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hρ.mem_traceClass
        exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin _
      have hsC := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hL_mem B
      have hsR := (RCLike.reCLM.summable hsC).neg
      refine hsR.congr fun j ↦ ?_
      have hL_sa : IsSelfAdjoint (cfc (fun x : ℝ ↦ Real.log (x + δ m)) σ) := cfc_predicate _ σ
      have hadj : (cfc (fun x : ℝ ↦ Real.log (x + δ m)) σ).adjoint =
          cfc (fun x : ℝ ↦ Real.log (x + δ m)) σ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hL_sa.star_eq]
      have hspec : ∀ x ∈ spectrum ℝ σ, 0 ≤ x :=
        (StarOrderedRing.nonneg_iff_spectrum_nonneg σ hσ_sa).mp
          (ContinuousLinearMap.nonneg_iff_isPositive.mpr hσ_pos)
      have hf_c : ContinuousOn (fun x : ℝ ↦ Real.log (x + δ m)) (spectrum ℝ σ) :=
        ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hspec x hx, hδ_pos m]
      change -RCLike.re ⟪B j, cfc (fun x : ℝ ↦ Real.log (x + δ m)) σ (ρ (B j))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj,
        cfc_apply_of_eigenvector hσ_sa hf_c (hB j),
        inner_smul_left, Complex.conj_ofReal]
      dsimp only [p]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      ring
    have hsum_comb :
        HasSum (fun j : κ ↦ p j * (Real.log (1 + δ m) - Real.log (ν j + δ m)))
          (Real.log (1 + δ m) + g (δ m)) := by
      have h1 : HasSum (fun j : κ ↦ p j * Real.log (1 + δ m)) (Real.log (1 + δ m)) := by
        simpa using hp_sum.mul_right (Real.log (1 + δ m))
      have h2 : HasSum (fun j : κ ↦ p j * (-Real.log (ν j + δ m))) (g (δ m)) := by
        rw [show g (δ m) = ∑' j : κ, p j * (-Real.log (ν j + δ m)) from hg_eq]
        exact hsum_neglog.hasSum
      exact (h1.add h2).congr_fun fun j ↦ by ring
    have hnonneg (j : κ) : 0 ≤ p j * (Real.log (1 + δ m) - Real.log (ν j + δ m)) :=
      mul_nonneg (hp0 j) (log_one_add_sub_log_add_nonneg (hν_pos j).le (hν1 j) (hδ_pos m))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_comb.summable, hsum_comb.tsum_eq]
  have hmain :
      (∑' j : κ, ENNReal.ofReal (p j * (-Real.log (ν j)))) =
        ⨆ m : ℕ, ENNReal.ofReal (Real.log (1 + δ m) + g (δ m)) := by
    simp_rw [← hf_sup]
    rw [ennreal_tsum_iSup_nat hf_mono]
    simp_rw [htsum_m]
  have hg_mono : Monotone fun m : ℕ ↦ g (δ m) := by
    intro m₁ m₂ hm
    refine hg_anti (hδ_pos m₂) ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hlog_pos (m : ℕ) : 0 ≤ Real.log (1 + δ m) :=
    Real.log_nonneg (by linarith [hδ_pos m])
  rcases eq_or_ne (⨆ m : ℕ, ((g (δ m) : ℝ) : EReal)) ⊤ with htop | hfin
  · rw [htop]
    suffices hS_top : (∑' j : κ, ENNReal.ofReal (p j * (-Real.log (ν j)))) = ⊤ by
      rw [hS_top]; rfl
    rw [hmain, iSup_eq_top]
    intro r hr
    lift r to ℝ≥0 using hr.ne
    have hgt : ((r : ℝ) : EReal) < ⨆ m : ℕ, ((g (δ m) : ℝ) : EReal) := by
      rw [htop]; exact EReal.coe_lt_top _
    obtain ⟨m, hm⟩ := lt_iSup_iff.mp hgt
    have hm' : (r : ℝ) < g (δ m) := EReal.coe_lt_coe_iff.mp hm
    refine ⟨m, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hlog_pos m, hm', NNReal.coe_nonneg r])).mpr
      (by linarith [hlog_pos m])
  · have hbot : (⨆ m : ℕ, ((g (δ m) : ℝ) : EReal)) ≠ ⊥ := by
      intro hb
      have h0 := le_iSup (fun m : ℕ ↦ ((g (δ m) : ℝ) : EReal)) 0
      rw [hb] at h0
      exact not_le_of_gt (EReal.bot_lt_coe _) h0
    set L : EReal := ⨆ m : ℕ, ((g (δ m) : ℝ) : EReal)
    lift L to ℝ using ⟨hfin, hbot⟩ with c hc
    have hbdd : BddAbove (Set.range fun m : ℕ ↦ g (δ m)) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hc ▸ le_iSup (fun k : ℕ ↦ ((g (δ k) : ℝ) : EReal)) m)
    have hcsup : c = ⨆ m : ℕ, g (δ m) := by
      refine le_antisymm ?_ (ciSup_le fun m ↦ EReal.coe_le_coe_iff.mp
        (hc ▸ le_iSup (fun k : ℕ ↦ ((g (δ k) : ℝ) : EReal)) m))
      have hle : L ≤ (((⨆ m : ℕ, g (δ m)) : ℝ) : EReal) :=
        iSup_le fun m ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hbdd m)
      exact EReal.coe_le_coe_iff.mp (hc ▸ hle)
    have hg_tend : Tendsto (fun m : ℕ ↦ g (δ m)) atTop (𝓝 c) := by
      rw [hcsup]; exact tendsto_atTop_ciSup hg_mono hbdd
    have hlog_tend : Tendsto (fun m : ℕ ↦ Real.log (1 + δ m)) atTop (𝓝 0) := by
      have hδ_tend : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun m : ℕ ↦ Real.log (1 + δ m)) atTop (𝓝 (Real.log (1 + 0))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.add hδ_tend)
      simpa using h1
    have hsum_tend : Tendsto (fun m : ℕ ↦ Real.log (1 + δ m) + g (δ m)) atTop (𝓝 c) := by
      simpa using hlog_tend.add hg_tend
    have hcomb_nonneg (m : ℕ) : 0 ≤ Real.log (1 + δ m) + g (δ m) := by
      by_contra hneg
      push Not at hneg
      have hof : ENNReal.ofReal (Real.log (1 + δ m) + g (δ m)) = 0 :=
        ENNReal.ofReal_of_nonpos hneg.le
      have hts := htsum_m m
      rw [hof, tsum_eq_zero_iff] at hts
      have hall_one : ∀ j : κ, p j * (Real.log (1 + δ m) - Real.log (ν j + δ m)) = 0 := by
        intro j
        have hfj := hts j
        dsimp only [f] at hfj
        rw [ENNReal.ofReal_eq_zero] at hfj
        exact le_antisymm hfj
          (mul_nonneg (hp0 j) (log_one_add_sub_log_add_nonneg (hν_pos j).le (hν1 j) (hδ_pos m)))
      have hg_val := re_operatorTrace_comp_cfc_log_add_eq_tsum hρ hσ_sa B
        (fun j ↦ (hν_pos j).le) hB (hδ_pos m)
      have h0_eq : Real.log (1 + δ m) + g (δ m) = 0 := by
        have h1 : HasSum (fun j : κ ↦ p j * Real.log (1 + δ m)) (Real.log (1 + δ m)) := by
          simpa using hp_sum.mul_right (Real.log (1 + δ m))
        have h2_eq : ∀ j : κ, p j * (-Real.log (ν j + δ m)) = -p j * Real.log (1 + δ m) := by
          intro j
          linarith [hall_one j]
        change Real.log (1 + δ m) + g (δ m) = 0
        rw [show g (δ m) = ∑' j : κ, p j * (-Real.log (ν j + δ m)) from hg_val]
        simp_rw [h2_eq, neg_mul, tsum_neg, h1.tsum_eq]
        ring
      linarith
    have hc_nonneg : 0 ≤ c := ge_of_tendsto' hsum_tend hcomb_nonneg
    have hcomb_mono : Monotone fun m : ℕ ↦ ENNReal.ofReal (Real.log (1 + δ m) + g (δ m)) := by
      intro m₁ m₂ hm
      dsimp only
      rw [← htsum_m m₁, ← htsum_m m₂]
      exact tsum_le_tsum fun j ↦ hf_mono j hm
    have hcomb_tend :
        Tendsto (fun m : ℕ ↦ ENNReal.ofReal (Real.log (1 + δ m) + g (δ m)))
          atTop (𝓝 (ENNReal.ofReal c)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum_tend
    rw [hmain, iSup_eq_of_tendsto hcomb_mono hcomb_tend, ENNReal.ofReal]
    simp [ENNReal.toEReal, Real.coe_toNNReal c hc_nonneg]

end GeneralHilbertSpace

end Papers.arxiv_2102_06708
