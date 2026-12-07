module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Sergi Julià-Farré, Maciej
   Lewenstein, Manabendra Nath Bera, "Quantum Heat Engines with Carnot Efficiency at Maximum
   Power", arXiv:2106.01193 (v3), https://arxiv.org/abs/2106.01193, DOI:
   https://doi.org/10.1103/PhysRevResearch.4.013157. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import PaperLib.InformationTheory.QuantumEntropy.Multipartite

/-!
# One-Step Quantum Heat Engine Cycle and Semi-Local Thermal Operations

This module formalizes the quantum-thermodynamic framework of a quantum heat engine operating in a
one-step cycle via semi-local thermal operations (SLTOs), together with the large-bath typicality
and microcanonical degeneracy scaling properties, from `arXiv:2106.01193v3`. All declarations are
stated on canonical finite-dimensional matrix algebras `Matrix m m ℂ` and proved unconditionally
under standard Lean axioms.

## Main declarations

- **Thermal states, joint baths, and Carnot efficiency**:
  `partitionFunction`, `thermalState`, `jointBathState`, `carnotEfficiency`,
  `partitionFunction_pos`, `thermalState_eq_inv_partitionFunction_smul_exp`,
  `isDensityMatrix_thermalState`, `jointBathState_eq_exp_kroneckerSum`,
  `isDensityMatrix_jointBathState`, `thermalState_kroneckerSum`, `carnotEfficiency_pos`,
  `carnotEfficiency_lt_one`.
- **Semi-local thermal operations (SLTOs) and moment conservation**:
  `totalEngineHamiltonian`, `weightedEngineHamiltonian`, `IsSLTOUnitary`, `sltoChannel`,
  `posSemidef_sltoChannel`, `trace_sltoChannel`, `isDensityMatrix_sltoChannel`,
  `trace_conj_unitary_mul_pow_of_commute`, `trace_totalEngineHamiltonian_pow_of_isSLTOUnitary`,
  `trace_weightedEngineHamiltonian_pow_of_isSLTOUnitary`, `exists_nontrivial_isSLTOUnitary`.
- **Resource-free semi-Gibbs fixed point and reversible entropy balance**:
  `weightedSystemBathHamiltonian`, `sltoSystemChannel`, `sltoSystemChannel_semiGibbs_eq`,
  `reversible_weighted_energy_and_carnot_work`, `reversible_efficiency_eq_carnotEfficiency`.
- **One-step cyclic swap and simultaneous Carnot stroke decomposition**:
  `subsystemSwap`, `subsystemSwap_mem_unitaryGroup`, `subsystemSwap_conj_kronecker`,
  `subsystemSwap_conj_kroneckerSum`, `trace_kronecker_swap_mul_kroneckerSum`,
  `vonNeumannEntropy_kronecker_swap`, `isothermalStrokeChange`, `adiabaticStrokeWork`,
  `branch_isothermal_add_adiabatic`, `two_branch_stroke_sum_eq_zero`,
  `oneStep_internal_energy_change_eq_zero`.
- **Large-bath typicality and exponential microcanonical degeneracy scaling**:
  `IsBathTypicalProjector`, `re_trace_one_sub_mul_le_of_isBathTypicalProjector`,
  `HasExpDegeneracyScaling`, `degeneracy_eq_iff_weighted_energy_eq_zero`, `log_degeneracy_sub_eq`,
  `exists_nontrivial_isBathTypicalProjector`, `exists_nontrivial_hasExpDegeneracyScaling`.

## Source correspondence

`QuantSup_PowerEff_PRR_V22.tex` (`arXiv:2106.01193v3`):
- Section II, `\label{eqmt:slto-commutationTemp}`: SLTO Stinespring channel,
  strict conservation of all energy and weighted-energy moments, semi-Gibbs fixed point, reversible
  entropy-exchange balance, and one-step cyclic swap Carnot decomposition.
- Appendix A, `\label{eq:BathTypicality}`: product Gibbs bath state,
  typical-subspace projector bound, and exponential microcanonical degeneracy scaling.

## Formalization Notes

None in Section II or Appendix A.
-/

public section

namespace Papers.arxiv_2106_01193

noncomputable section

open scoped ComplexOrder Kronecker Matrix

/-! ### 1. Thermal Gibbs States, Joint Bath Factorization, and Carnot Efficiency -/

section ThermalSingleSystem

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Canonical partition function `Z(H, β) = re Tr [exp (-β H)]` at inverse temperature `β`. -/
def partitionFunction (H : Matrix m m ℂ) (β : ℝ) : ℝ :=
  RCLike.re (NormedSpace.exp (-(β • H))).trace

theorem partitionFunction_def (H : Matrix m m ℂ) (β : ℝ) :
    partitionFunction H β = RCLike.re (NormedSpace.exp (-(β • H))).trace := by rfl

@[simp, grind =] theorem partitionFunction_zero_right (H : Matrix m m ℂ) :
    partitionFunction H 0 = Fintype.card m := by simp [partitionFunction_def]

/-- For a Hermitian Hamiltonian `H` on a nonempty finite type, `0 < partitionFunction H β`. -/
theorem partitionFunction_pos [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < partitionFunction H β := by
  rw [partitionFunction_def]; exact ((hH.smul (IsSelfAdjoint.all β)).neg).re_trace_exp_pos

/-- For a Hermitian Hamiltonian `H`, `Tr [exp (-β H)] = (partitionFunction H β : ℂ)`. -/
theorem trace_exp_neg_smul_eq_ofReal_partitionFunction {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (β : ℝ) : (NormedSpace.exp (-(β • H))).trace = (partitionFunction H β : ℂ) := by
  rw [partitionFunction_def]; exact ((hH.smul (IsSelfAdjoint.all β)).neg).trace_exp_eq_ofReal_re

/-- Thermal Gibbs state `γ = exp(-β H) / Tr[exp(-β H)]` defined via `Matrix.gibbsDensity H β⁻¹`. -/
def thermalState (H : Matrix m m ℂ) (β : ℝ) : Matrix m m ℂ := Matrix.gibbsDensity H β⁻¹

theorem thermalState_def (H : Matrix m m ℂ) (β : ℝ) :
    thermalState H β = Matrix.gibbsDensity H β⁻¹ := by rfl

@[simp, grind =] theorem thermalState_zero_right (H : Matrix m m ℂ) :
    thermalState H 0 = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) := by
  rw [thermalState_def, inv_zero, Matrix.gibbsDensity_zero_right]

/-- Normalized exponential form `thermalState H β = (partitionFunction H β)⁻¹ • exp (-(β • H))`. -/
theorem thermalState_eq_inv_partitionFunction_smul_exp (H : Matrix m m ℂ) (β : ℝ) :
    thermalState H β = (partitionFunction H β)⁻¹ • NormedSpace.exp (-(β • H)) := by
  rw [thermalState_def, Matrix.gibbsDensity_def, inv_inv, partitionFunction_def]

@[simp, grind =] theorem thermalState_apply (H : Matrix m m ℂ) (β : ℝ) (i j : m) :
    thermalState H β i j = (partitionFunction H β)⁻¹ • NormedSpace.exp (-(β • H)) i j := by
  rw [thermalState_eq_inv_partitionFunction_smul_exp, Matrix.smul_apply]

/-- On a nonempty finite index type, `thermalState H β` is positive definite for Hermitian `H`. -/
theorem posDef_thermalState [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalState H β).PosDef := by rw [thermalState_def]; exact hH.posDef_gibbsDensity β⁻¹

/-- For a Hermitian Hamiltonian `H`, `thermalState H β` is positive semidefinite. -/
theorem posSemidef_thermalState {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalState H β).PosSemidef := by
  rcases isEmpty_or_nonempty m with _ | _
  · rw [Subsingleton.elim (thermalState H β) 0]; exact Matrix.PosSemidef.zero
  · exact (posDef_thermalState hH β).posSemidef

/-- For a Hermitian Hamiltonian `H`, `thermalState H β` is Hermitian. -/
theorem isHermitian_thermalState {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalState H β).IsHermitian := (posSemidef_thermalState hH β).isHermitian

/-- On a nonempty finite index type, `thermalState H β` is a density matrix for Hermitian `H`. -/
theorem isDensityMatrix_thermalState [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (β : ℝ) : (thermalState H β).IsDensityMatrix := by
  rw [thermalState_def]; exact hH.isDensityMatrix_gibbsDensity β⁻¹

end ThermalSingleSystem

section JointBathsAndCarnot

private lemma neg_kroneckerSum {m n : Type*} [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    -Matrix.kroneckerSum A B = Matrix.kroneckerSum (-A) (-B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.neg_apply, Matrix.kroneckerSum_apply]; split_ifs <;> ring

/-- The Kronecker product of two quantum density matrices is a quantum density matrix. -/
theorem isDensityMatrix_kronecker {m n : Type*} [Fintype m] [Fintype n]
    {ρ₁ : Matrix m m ℂ} {ρ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix) : (ρ₁ ⊗ₖ ρ₂).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]; refine ⟨hρ₁.posSemidef.kronecker hρ₂.posSemidef, ?_⟩
  rw [Matrix.trace_kronecker, hρ₁.trace, hρ₂.trace, mul_one]

section TwoBaths

variable {B₁ B₂ : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]

/-- Combined equilibrium state `γ_{B₁₂} = γ_{B₁} ⊗ γ_{B₂}` of two non-interacting thermal baths. -/
def jointBathState (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ) :
    Matrix (B₁ × B₂) (B₁ × B₂) ℂ := thermalState HB₁ β₁ ⊗ₖ thermalState HB₂ β₂

theorem jointBathState_def (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ) :
    jointBathState HB₁ HB₂ β₁ β₂ = thermalState HB₁ β₁ ⊗ₖ thermalState HB₂ β₂ := by rfl

@[simp, grind =] theorem jointBathState_apply (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (β₁ β₂ : ℝ) (i j : B₁ × B₂) :
    jointBathState HB₁ HB₂ β₁ β₂ i j =
      thermalState HB₁ β₁ i.1 j.1 * thermalState HB₂ β₂ i.2 j.2 := by rfl

/-- Exponential Kronecker-sum representation of `jointBathState`. -/
theorem jointBathState_eq_exp_kroneckerSum (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (β₁ β₂ : ℝ) : jointBathState HB₁ HB₂ β₁ β₂ =
      (partitionFunction HB₁ β₁ * partitionFunction HB₂ β₂)⁻¹ •
        NormedSpace.exp (-Matrix.kroneckerSum (β₁ • HB₁) (β₂ • HB₂)) := by
  rw [jointBathState_def, thermalState_eq_inv_partitionFunction_smul_exp,
    thermalState_eq_inv_partitionFunction_smul_exp, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, ← mul_inv, neg_kroneckerSum, Matrix.exp_kroneckerSum]

/-- On nonempty finite baths with Hermitian Hamiltonians, `jointBathState` is positive definite. -/
theorem posDef_jointBathState [Nonempty B₁] [Nonempty B₂] {HB₁ : Matrix B₁ B₁ ℂ}
    {HB₂ : Matrix B₂ B₂ ℂ} (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (β₁ β₂ : ℝ) :
    (jointBathState HB₁ HB₂ β₁ β₂).PosDef := by
  rw [jointBathState_def]
  exact (posDef_thermalState hHB₁ β₁).kronecker (posDef_thermalState hHB₂ β₂)

/-- For Hermitian bath Hamiltonians, `jointBathState` is positive semidefinite. -/
theorem posSemidef_jointBathState {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (β₁ β₂ : ℝ) :
    (jointBathState HB₁ HB₂ β₁ β₂).PosSemidef := by
  rw [jointBathState_def]
  exact (posSemidef_thermalState hHB₁ β₁).kronecker (posSemidef_thermalState hHB₂ β₂)

/-- On nonempty finite baths with Hermitian Hamiltonians, `jointBathState` is a density matrix. -/
theorem isDensityMatrix_jointBathState [Nonempty B₁] [Nonempty B₂] {HB₁ : Matrix B₁ B₁ ℂ}
    {HB₂ : Matrix B₂ B₂ ℂ} (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (β₁ β₂ : ℝ) :
    (jointBathState HB₁ HB₂ β₁ β₂).IsDensityMatrix := by
  rw [jointBathState_def]
  exact isDensityMatrix_kronecker (isDensityMatrix_thermalState hHB₁ β₁)
    (isDensityMatrix_thermalState hHB₂ β₂)

/-- Multiplicativity of `partitionFunction` across `Matrix.kroneckerSum H₁ H₂`. -/
theorem partitionFunction_kroneckerSum {H₁ : Matrix B₁ B₁ ℂ} {H₂ : Matrix B₂ B₂ ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (β : ℝ) :
    partitionFunction (Matrix.kroneckerSum H₁ H₂) β =
      partitionFunction H₁ β * partitionFunction H₂ β := by
  rw [partitionFunction_def, Matrix.smul_kroneckerSum, neg_kroneckerSum, Matrix.exp_kroneckerSum,
    Matrix.trace_kronecker, trace_exp_neg_smul_eq_ofReal_partitionFunction hH₁ β,
    trace_exp_neg_smul_eq_ofReal_partitionFunction hH₂ β, ← Complex.ofReal_mul]; simp

/-- Gibbs factorization at common inverse temperature `β` across `Matrix.kroneckerSum H₁ H₂`. -/
theorem thermalState_kroneckerSum {H₁ : Matrix B₁ B₁ ℂ} {H₂ : Matrix B₂ B₂ ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (β : ℝ) :
    thermalState (Matrix.kroneckerSum H₁ H₂) β = thermalState H₁ β ⊗ₖ thermalState H₂ β := by
  rw [← jointBathState_def, jointBathState_eq_exp_kroneckerSum,
    thermalState_eq_inv_partitionFunction_smul_exp, partitionFunction_kroneckerSum hH₁ hH₂ β,
    Matrix.smul_kroneckerSum]

end TwoBaths

/-- Carnot efficiency `η_C = 1 - β₁ / β₂` for inverse bath temperatures `β₁ < β₂`. -/
def carnotEfficiency (β₁ β₂ : ℝ) : ℝ := 1 - β₁ / β₂

theorem carnotEfficiency_def (β₁ β₂ : ℝ) : carnotEfficiency β₁ β₂ = 1 - β₁ / β₂ := by rfl

/-- When `0 < β₁` and `β₁ < β₂`, `0 < carnotEfficiency β₁ β₂`. -/
theorem carnotEfficiency_pos {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    0 < carnotEfficiency β₁ β₂ := by
  rw [carnotEfficiency_def, sub_pos, div_lt_one (hβ₁.trans hβ)]; exact hβ

/-- When `0 < β₁` and `β₁ < β₂`, `carnotEfficiency β₁ β₂ < 1`. -/
theorem carnotEfficiency_lt_one {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    carnotEfficiency β₁ β₂ < 1 := by
  rw [carnotEfficiency_def, sub_lt_self_iff]; exact div_pos hβ₁ (hβ₁.trans hβ)

end JointBathsAndCarnot

/-! ### 2. Semi-Local Thermal Operations (SLTOs) and Strict Moment Conservation -/

section SLTOHamiltonians

private lemma kroneckerSum_diagonal {m n : Type*} [DecidableEq m] [DecidableEq n]
    (d₁ : m → ℂ) (d₂ : n → ℂ) :
    Matrix.kroneckerSum (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal fun ij : m × n ↦ d₁ ij.1 + d₂ ij.2 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
    simp [Matrix.kroneckerSum_apply, Prod.ext_iff, h₁, h₂]

private lemma smul_diagonal_real {m : Type*} [DecidableEq m] (c : ℝ) (d : m → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal fun i ↦ c • d i := by
  ext i j; simp [Matrix.diagonal_apply, apply_ite (c • ·)]

variable {B₁ B₂ S₁ S₂ SW₁ SW₂ : Type*}
  [DecidableEq B₁] [DecidableEq B₂] [DecidableEq S₁] [DecidableEq S₂]
  [DecidableEq SW₁] [DecidableEq SW₂]

/-- Total non-interacting Hamiltonian `H_{B₁} + H_{B₂} + H_{S₁} + H_{S₂} + H_{SW₁} + H_{SW₂}` on
`(B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))`. -/
def totalEngineHamiltonian (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ)
    (HSW₁ : Matrix SW₁ SW₁ ℂ) (HSW₂ : Matrix SW₂ SW₂ ℂ) :
    Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ :=
  Matrix.kroneckerSum (Matrix.kroneckerSum HB₁ HB₂)
    (Matrix.kroneckerSum (Matrix.kroneckerSum HS₁ HS₂) (Matrix.kroneckerSum HSW₁ HSW₂))

theorem totalEngineHamiltonian_def (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ)
    (HSW₁ : Matrix SW₁ SW₁ ℂ) (HSW₂ : Matrix SW₂ SW₂ ℂ) :
    totalEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ =
      Matrix.kroneckerSum (Matrix.kroneckerSum HB₁ HB₂)
        (Matrix.kroneckerSum (Matrix.kroneckerSum HS₁ HS₂)
          (Matrix.kroneckerSum HSW₁ HSW₂)) := by rfl

/-- Diagonal formula for `totalEngineHamiltonian` on diagonal subsystem Hamiltonians. -/
theorem totalEngineHamiltonian_diagonal (eB₁ : B₁ → ℂ) (eB₂ : B₂ → ℂ) (eS₁ : S₁ → ℂ)
    (eS₂ : S₂ → ℂ) (eSW₁ : SW₁ → ℂ) (eSW₂ : SW₂ → ℂ) :
    totalEngineHamiltonian (Matrix.diagonal eB₁) (Matrix.diagonal eB₂)
      (Matrix.diagonal eS₁) (Matrix.diagonal eS₂)
      (Matrix.diagonal eSW₁) (Matrix.diagonal eSW₂) =
      Matrix.diagonal fun idx ↦ (eB₁ idx.1.1 + eB₂ idx.1.2) +
        ((eS₁ idx.2.1.1 + eS₂ idx.2.1.2) + (eSW₁ idx.2.2.1 + eSW₂ idx.2.2.2)) := by
  simp only [totalEngineHamiltonian_def, kroneckerSum_diagonal]

/-- Hermiticity of `totalEngineHamiltonian` for Hermitian subsystem Hamiltonians. -/
theorem isHermitian_totalEngineHamiltonian {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    {HS₁ : Matrix S₁ S₁ ℂ} {HS₂ : Matrix S₂ S₂ ℂ}
    {HSW₁ : Matrix SW₁ SW₁ ℂ} {HSW₂ : Matrix SW₂ SW₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (hHS₁ : HS₁.IsHermitian)
    (hHS₂ : HS₂.IsHermitian) (hHSW₁ : HSW₁.IsHermitian) (hHSW₂ : HSW₂.IsHermitian) :
    (totalEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂).IsHermitian := by
  rw [totalEngineHamiltonian_def]
  exact (hHB₁.kroneckerSum hHB₂).kroneckerSum
    ((hHS₁.kroneckerSum hHS₂).kroneckerSum (hHSW₁.kroneckerSum hHSW₂))

/-- Weighted Hamiltonian `β₁ (H_{B₁} + H_{S₁} + H_{SW₁}) + β₂ (H_{B₂} + H_{S₂} + H_{SW₂})` on
`(B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))`. -/
def weightedEngineHamiltonian (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ)
    (HSW₁ : Matrix SW₁ SW₁ ℂ) (HSW₂ : Matrix SW₂ SW₂ ℂ) (β₁ β₂ : ℝ) :
    Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ :=
  Matrix.kroneckerSum (Matrix.kroneckerSum (β₁ • HB₁) (β₂ • HB₂))
    (Matrix.kroneckerSum (Matrix.kroneckerSum (β₁ • HS₁) (β₂ • HS₂))
      (Matrix.kroneckerSum (β₁ • HSW₁) (β₂ • HSW₂)))

theorem weightedEngineHamiltonian_def (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ)
    (HSW₁ : Matrix SW₁ SW₁ ℂ) (HSW₂ : Matrix SW₂ SW₂ ℂ) (β₁ β₂ : ℝ) :
    weightedEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ =
      Matrix.kroneckerSum (Matrix.kroneckerSum (β₁ • HB₁) (β₂ • HB₂))
        (Matrix.kroneckerSum (Matrix.kroneckerSum (β₁ • HS₁) (β₂ • HS₂))
          (Matrix.kroneckerSum (β₁ • HSW₁) (β₂ • HSW₂))) := by rfl

/-- Grouping of `weightedEngineHamiltonian` into `β₁`-hot and `β₂`-cold triples. -/
theorem weightedEngineHamiltonian_eq_smul_add_smul (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ)
    (HSW₁ : Matrix SW₁ SW₁ ℂ) (HSW₂ : Matrix SW₂ SW₂ ℂ) (β₁ β₂ : ℝ) :
    weightedEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ =
      β₁ • totalEngineHamiltonian HB₁ 0 HS₁ 0 HSW₁ 0 +
        β₂ • totalEngineHamiltonian 0 HB₂ 0 HS₂ 0 HSW₂ := by
  simp only [totalEngineHamiltonian_def, weightedEngineHamiltonian_def, Matrix.smul_kroneckerSum,
    smul_zero, Matrix.kroneckerSum_add_kroneckerSum, add_zero, zero_add]

/-- Diagonal formula for `weightedEngineHamiltonian` on diagonal subsystem Hamiltonians. -/
theorem weightedEngineHamiltonian_diagonal (eB₁ : B₁ → ℂ) (eB₂ : B₂ → ℂ) (eS₁ : S₁ → ℂ)
    (eS₂ : S₂ → ℂ) (eSW₁ : SW₁ → ℂ) (eSW₂ : SW₂ → ℂ) (β₁ β₂ : ℝ) :
    weightedEngineHamiltonian (Matrix.diagonal eB₁) (Matrix.diagonal eB₂)
      (Matrix.diagonal eS₁) (Matrix.diagonal eS₂)
      (Matrix.diagonal eSW₁) (Matrix.diagonal eSW₂) β₁ β₂ =
      Matrix.diagonal fun idx ↦ (β₁ • eB₁ idx.1.1 + β₂ • eB₂ idx.1.2) +
        ((β₁ • eS₁ idx.2.1.1 + β₂ • eS₂ idx.2.1.2) +
          (β₁ • eSW₁ idx.2.2.1 + β₂ • eSW₂ idx.2.2.2)) := by
  simp only [weightedEngineHamiltonian_def, smul_diagonal_real, kroneckerSum_diagonal]

/-- Hermiticity of `weightedEngineHamiltonian` for Hermitian subsystem Hamiltonians. -/
theorem isHermitian_weightedEngineHamiltonian {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    {HS₁ : Matrix S₁ S₁ ℂ} {HS₂ : Matrix S₂ S₂ ℂ}
    {HSW₁ : Matrix SW₁ SW₁ ℂ} {HSW₂ : Matrix SW₂ SW₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (hHS₁ : HS₁.IsHermitian)
    (hHS₂ : HS₂.IsHermitian) (hHSW₁ : HSW₁.IsHermitian) (hHSW₂ : HSW₂.IsHermitian) (β₁ β₂ : ℝ) :
    (weightedEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂).IsHermitian := by
  rw [weightedEngineHamiltonian_def, ← totalEngineHamiltonian_def]
  exact isHermitian_totalEngineHamiltonian
    (hHB₁.smul (IsSelfAdjoint.all β₁)) (hHB₂.smul (IsSelfAdjoint.all β₂))
    (hHS₁.smul (IsSelfAdjoint.all β₁)) (hHS₂.smul (IsSelfAdjoint.all β₂))
    (hHSW₁.smul (IsSelfAdjoint.all β₁)) (hHSW₂.smul (IsSelfAdjoint.all β₂))

end SLTOHamiltonians

section SLTOUnitaryAndChannel

/-- **Conservation of all moments under commuting unitary evolution**: if `U` is unitary and
commutes with `H`, then `Tr[(U ρ Uᴴ) H^k] = Tr[ρ H^k]` for all `ρ` and all `k : ℕ`. -/
theorem trace_conj_unitary_mul_pow_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {U H : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (hcomm : Commute U H)
    (ρ : Matrix n n ℂ) (k : ℕ) : ((U * ρ * Uᴴ) * H ^ k).trace = (ρ * H ^ k).trace := by
  have hk : H ^ k * U = U * H ^ k := (hcomm.pow_right k).symm.eq
  have hU₁ : Uᴴ * U = 1 := hU.1
  calc ((U * ρ * Uᴴ) * H ^ k).trace
      = (U * (ρ * Uᴴ * H ^ k)).trace := by simp only [Matrix.mul_assoc]
    _ = ((ρ * Uᴴ * H ^ k) * U).trace := Matrix.trace_mul_comm U _
    _ = (ρ * (Uᴴ * (H ^ k * U))).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * ((Uᴴ * U) * H ^ k)).trace := by rw [hk, Matrix.mul_assoc]
    _ = (ρ * H ^ k).trace := by rw [hU₁, one_mul]

section SixPartiteSLTO

variable {B₁ B₂ S₁ S₂ SW₁ SW₂ : Type*}
  [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
  [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
  [Fintype SW₁] [DecidableEq SW₁] [Fintype SW₂] [DecidableEq SW₂]

/-- Global unitary admissibility predicate for a semi-local thermal operation (SLTO). -/
def IsSLTOUnitary (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ)
    (HSW₁ : Matrix SW₁ SW₁ ℂ) (HSW₂ : Matrix SW₂ SW₂ ℂ) (β₁ β₂ : ℝ)
    (U : Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup _ ℂ ∧
    Commute U (totalEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂) ∧
    Commute U (weightedEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂)

theorem isSLTOUnitary_def (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ)
    (HSW₁ : Matrix SW₁ SW₁ ℂ) (HSW₂ : Matrix SW₂ SW₂ ℂ) (β₁ β₂ : ℝ)
    (U : Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ) :
    IsSLTOUnitary HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ U =
      (U ∈ Matrix.unitaryGroup _ ℂ ∧
        Commute U (totalEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂) ∧
        Commute U (weightedEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂)) := by rfl

variable {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ} {HS₁ : Matrix S₁ S₁ ℂ}
  {HS₂ : Matrix S₂ S₂ ℂ} {HSW₁ : Matrix SW₁ SW₁ ℂ} {HSW₂ : Matrix SW₂ SW₂ ℂ} {β₁ β₂ : ℝ}

@[simp, grind =] theorem isSLTOUnitary_iff
    {U : Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ} :
    IsSLTOUnitary HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ U ↔
      U ∈ Matrix.unitaryGroup _ ℂ ∧
        Commute U (totalEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂) ∧
        Commute U (weightedEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂) := by rfl

/-- Composition of two SLTO unitaries is an SLTO unitary. -/
theorem IsSLTOUnitary.mul
    {U V : Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ}
    (hU : IsSLTOUnitary HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ U)
    (hV : IsSLTOUnitary HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ V) :
    IsSLTOUnitary HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ (U * V) := by
  rw [isSLTOUnitary_iff] at hU hV ⊢
  exact ⟨Submonoid.mul_mem _ hU.1 hV.1, hU.2.1.mul_left hV.2.1, hU.2.2.mul_left hV.2.2⟩

/-- **Quantum First Law (all moments)**: every SLTO unitary strictly conserves all moments `k : ℕ`
of `totalEngineHamiltonian`. -/
theorem trace_totalEngineHamiltonian_pow_of_isSLTOUnitary
    {U : Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ}
    (hU : IsSLTOUnitary HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ U)
    (Γ : Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ) (k : ℕ) :
    ((U * Γ * Uᴴ) * (totalEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂) ^ k).trace =
      (Γ * (totalEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂) ^ k).trace := by
  rw [isSLTOUnitary_iff] at hU; exact trace_conj_unitary_mul_pow_of_commute hU.1 hU.2.1 Γ k

/-- **Strict Weighted-Energy Conservation (all moments)**: every SLTO unitary strictly conserves
all moments `k : ℕ` of `weightedEngineHamiltonian`. -/
theorem trace_weightedEngineHamiltonian_pow_of_isSLTOUnitary
    {U : Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ}
    (hU : IsSLTOUnitary HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ U)
    (Γ : Matrix ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂)))
      ((B₁ × B₂) × ((S₁ × S₂) × (SW₁ × SW₂))) ℂ) (k : ℕ) :
    ((U * Γ * Uᴴ) * (weightedEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂) ^ k).trace =
      (Γ * (weightedEngineHamiltonian HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂) ^ k).trace := by
  rw [isSLTOUnitary_iff] at hU; exact trace_conj_unitary_mul_pow_of_commute hU.1 hU.2.2 Γ k

end SixPartiteSLTO

section ChannelProperties

variable {B₁ B₂ M : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂] [Fintype M]

/-- Stinespring dilation channel `Λ(ρ) = Tr_{B₁ B₂}[U (γ_{B₁} ⊗ γ_{B₂} ⊗ ρ) Uᴴ]`. -/
def sltoChannel (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ)
    (U : Matrix ((B₁ × B₂) × M) ((B₁ × B₂) × M) ℂ) (ρ : Matrix M M ℂ) : Matrix M M ℂ :=
  Matrix.partialTraceLeft (U * (jointBathState HB₁ HB₂ β₁ β₂ ⊗ₖ ρ) * Uᴴ)

theorem sltoChannel_def (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ)
    (U : Matrix ((B₁ × B₂) × M) ((B₁ × B₂) × M) ℂ) (ρ : Matrix M M ℂ) :
    sltoChannel HB₁ HB₂ β₁ β₂ U ρ =
      Matrix.partialTraceLeft (U * (jointBathState HB₁ HB₂ β₁ β₂ ⊗ₖ ρ) * Uᴴ) := by rfl

@[simp, grind =] theorem sltoChannel_apply (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (β₁ β₂ : ℝ) (U : Matrix ((B₁ × B₂) × M) ((B₁ × B₂) × M) ℂ) (ρ : Matrix M M ℂ) (i j : M) :
    sltoChannel HB₁ HB₂ β₁ β₂ U ρ i j =
      ∑ b : B₁ × B₂, (U * (jointBathState HB₁ HB₂ β₁ β₂ ⊗ₖ ρ) * Uᴴ) (b, i) (b, j) := by
  rw [sltoChannel_def, Matrix.partialTraceLeft_apply]

/-- For Hermitian bath Hamiltonians, `sltoChannel` preserves positive semidefiniteness. -/
theorem posSemidef_sltoChannel {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (β₁ β₂ : ℝ)
    (U : Matrix ((B₁ × B₂) × M) ((B₁ × B₂) × M) ℂ) {ρ : Matrix M M ℂ} (hρ : ρ.PosSemidef) :
    (sltoChannel HB₁ HB₂ β₁ β₂ U ρ).PosSemidef := by
  rw [sltoChannel_def]
  exact (((posSemidef_jointBathState hHB₁ hHB₂ β₁ β₂).kronecker hρ).mul_mul_conjTranspose_same
    U).partialTraceLeft

/-- When `U` is unitary and the baths are nonempty with Hermitian Hamiltonians, `sltoChannel`
preserves trace. -/
theorem trace_sltoChannel [Nonempty B₁] [Nonempty B₂] [DecidableEq M]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (β₁ β₂ : ℝ)
    {U : Matrix ((B₁ × B₂) × M) ((B₁ × B₂) × M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B₁ × B₂) × M) ℂ) (ρ : Matrix M M ℂ) :
    (sltoChannel HB₁ HB₂ β₁ β₂ U ρ).trace = ρ.trace := by
  rw [sltoChannel_def, Matrix.trace_partialTraceLeft,
    Matrix.trace_conj_of_conjTranspose_mul_self hU.1, Matrix.trace_kronecker,
    (isDensityMatrix_jointBathState hHB₁ hHB₂ β₁ β₂).trace, one_mul]

/-- Under the same hypotheses, `sltoChannel` maps density matrices to density matrices. -/
theorem isDensityMatrix_sltoChannel [Nonempty B₁] [Nonempty B₂] [DecidableEq M]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (β₁ β₂ : ℝ)
    {U : Matrix ((B₁ × B₂) × M) ((B₁ × B₂) × M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B₁ × B₂) × M) ℂ) {ρ : Matrix M M ℂ}
    (hρ : ρ.IsDensityMatrix) : (sltoChannel HB₁ HB₂ β₁ β₂ U ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨posSemidef_sltoChannel hHB₁ hHB₂ β₁ β₂ U hρ.posSemidef,
    (trace_sltoChannel hHB₁ hHB₂ β₁ β₂ hU ρ).trans hρ.trace⟩

end ChannelProperties

private lemma swapPermMatrix_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] (x y : n) :
    (1 : Matrix n n ℂ).submatrix (Equiv.swap x y) id ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Fintype.sum_eq_single (Equiv.swap x y i)]; · simp [eq_comm]
  · intro k hk; simp [hk.symm]

private lemma commute_swapPermMatrix_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {x y : n} {d : n → ℂ} (hxy : d x = d y) :
    Commute ((1 : Matrix n n ℂ).submatrix (Equiv.swap x y) id) (Matrix.diagonal d) := by
  have hd : ∀ i : n, d (Equiv.swap x y i) = d i := fun i ↦ by
    rcases eq_or_ne i x with rfl | hix; · simp [hxy]
    rcases eq_or_ne i y with rfl | hiy; · simp [hxy.symm]
    rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    Matrix.diagonal_apply]
  rw [Fintype.sum_eq_single j, Fintype.sum_eq_single i]
  · by_cases hij : Equiv.swap x y i = j; · subst hij; simp [hd i]
    · simp [hij]
  · intro k hk; simp [hk.symm]
  · intro k hk; simp [hk]

/-- Non-vacuity of `IsSLTOUnitary` on six qubits (`Fin 2`) with `0 < β₁ < β₂` and `U ≠ 1`. -/
theorem exists_nontrivial_isSLTOUnitary :
    ∃ (HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ : Matrix (Fin 2) (Fin 2) ℂ) (β₁ β₂ : ℝ)
      (U : Matrix ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))
        ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) ℂ),
      0 < β₁ ∧ β₁ < β₂ ∧ HB₁ ≠ 0 ∧ HB₂ ≠ 0 ∧ HS₁ ≠ 0 ∧ HSW₁ ≠ 0 ∧ U ≠ 1 ∧
      IsSLTOUnitary HB₁ HB₂ HS₁ HS₂ HSW₁ HSW₂ β₁ β₂ U := by
  let e : ℝ → Fin 2 → ℂ := fun E i ↦ if i = 0 then 0 else (E : ℂ)
  let x : (Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) := ((1, 0), ((0, 1), (0, 0)))
  let y : (Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) := ((0, 1), ((1, 0), (1, 0)))
  let U := (1 : Matrix ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))
    ((Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) ℂ).submatrix (Equiv.swap x y) id
  refine ⟨Matrix.diagonal (e 3), Matrix.diagonal (e 2), Matrix.diagonal (e 2),
    Matrix.diagonal (e 2), Matrix.diagonal (e 1), Matrix.diagonal (e 0), 1, 2, U,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simpa [e] using congr_fun₂ h 1 1
  · intro h; simpa [e] using congr_fun₂ h 1 1
  · intro h; simpa [e] using congr_fun₂ h 1 1
  · intro h; simpa [e] using congr_fun₂ h 1 1
  · intro h; have hxy : x ≠ y := by decide
    have h1 := congr_fun₂ h x x; simp [U, Matrix.one_apply] at h1; exact hxy h1.symm
  · rw [isSLTOUnitary_iff]; refine ⟨swapPermMatrix_mem_unitaryGroup x y, ?_, ?_⟩
    · rw [totalEngineHamiltonian_diagonal]; apply commute_swapPermMatrix_diagonal
      simp [x, y, e]; norm_num
    · rw [weightedEngineHamiltonian_diagonal]; apply commute_swapPermMatrix_diagonal
      simp [x, y, e, Complex.real_smul]; norm_num

end SLTOUnitaryAndChannel

/-! ### 3. Resource-Free Semi-Gibbs Fixed Point and Reversible Entropy Balance -/

section SemiGibbsFixedPoint

/-- Weighted Hamiltonian `β₁ (H_{B₁} + H_{S₁}) + β₂ (H_{B₂} + H_{S₂})` on
`(B₁ × B₂) × (S₁ × S₂)`. -/
def weightedSystemBathHamiltonian {B₁ B₂ S₁ S₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂] [DecidableEq S₁] [DecidableEq S₂]
    (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ) (β₁ β₂ : ℝ) :
    Matrix ((B₁ × B₂) × (S₁ × S₂)) ((B₁ × B₂) × (S₁ × S₂)) ℂ :=
  Matrix.kroneckerSum (Matrix.kroneckerSum (β₁ • HB₁) (β₂ • HB₂))
    (Matrix.kroneckerSum (β₁ • HS₁) (β₂ • HS₂))

theorem weightedSystemBathHamiltonian_def {B₁ B₂ S₁ S₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂] [DecidableEq S₁] [DecidableEq S₂]
    (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ) (β₁ β₂ : ℝ) :
    weightedSystemBathHamiltonian HB₁ HB₂ HS₁ HS₂ β₁ β₂ =
      Matrix.kroneckerSum (Matrix.kroneckerSum (β₁ • HB₁) (β₂ • HB₂))
        (Matrix.kroneckerSum (β₁ • HS₁) (β₂ • HS₂)) := by rfl

section SystemChannel

variable {B₁ B₂ S₁ S₂ : Type*}
  [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂] [Fintype S₁] [Fintype S₂]

/-- Battery-free semi-local thermal operation channel `Λ_{S₁₂}(ρ_{S₁₂})` on `S₁ × S₂`. -/
def sltoSystemChannel (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ)
    (U : Matrix ((B₁ × B₂) × (S₁ × S₂)) ((B₁ × B₂) × (S₁ × S₂)) ℂ)
    (ρ : Matrix (S₁ × S₂) (S₁ × S₂) ℂ) : Matrix (S₁ × S₂) (S₁ × S₂) ℂ :=
  sltoChannel HB₁ HB₂ β₁ β₂ U ρ

theorem sltoSystemChannel_def (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ)
    (U : Matrix ((B₁ × B₂) × (S₁ × S₂)) ((B₁ × B₂) × (S₁ × S₂)) ℂ)
    (ρ : Matrix (S₁ × S₂) (S₁ × S₂) ℂ) :
    sltoSystemChannel HB₁ HB₂ β₁ β₂ U ρ =
      Matrix.partialTraceLeft (U * (jointBathState HB₁ HB₂ β₁ β₂ ⊗ₖ ρ) * Uᴴ) := by rfl

@[simp, grind =] theorem sltoSystemChannel_apply (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (β₁ β₂ : ℝ) (U : Matrix ((B₁ × B₂) × (S₁ × S₂)) ((B₁ × B₂) × (S₁ × S₂)) ℂ)
    (ρ : Matrix (S₁ × S₂) (S₁ × S₂) ℂ) (i j : S₁ × S₂) :
    sltoSystemChannel HB₁ HB₂ β₁ β₂ U ρ i j =
      ∑ b : B₁ × B₂, (U * (jointBathState HB₁ HB₂ β₁ β₂ ⊗ₖ ρ) * Uᴴ) (b, i) (b, j) := by
  rw [sltoSystemChannel_def, Matrix.partialTraceLeft_apply]

/-- **Semi-Gibbs Fixed-Point Theorem**: any unitary `U` commuting with
`weightedSystemBathHamiltonian` leaves the semi-Gibbs state `γ_{S₁} ⊗ γ_{S₂}` invariant. -/
theorem sltoSystemChannel_semiGibbs_eq [Nonempty B₁] [Nonempty B₂] [DecidableEq S₁] [DecidableEq S₂]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian)
    (HS₁ : Matrix S₁ S₁ ℂ) (HS₂ : Matrix S₂ S₂ ℂ) (β₁ β₂ : ℝ)
    {U : Matrix ((B₁ × B₂) × (S₁ × S₂)) ((B₁ × B₂) × (S₁ × S₂)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B₁ × B₂) × (S₁ × S₂)) ℂ)
    (hcomm : Commute U (weightedSystemBathHamiltonian HB₁ HB₂ HS₁ HS₂ β₁ β₂)) :
    sltoSystemChannel HB₁ HB₂ β₁ β₂ U (thermalState HS₁ β₁ ⊗ₖ thermalState HS₂ β₂) =
      thermalState HS₁ β₁ ⊗ₖ thermalState HS₂ β₂ := by
  set K := weightedSystemBathHamiltonian HB₁ HB₂ HS₁ HS₂ β₁ β₂
  have hprod : jointBathState HB₁ HB₂ β₁ β₂ ⊗ₖ (thermalState HS₁ β₁ ⊗ₖ thermalState HS₂ β₂) =
      ((partitionFunction HB₁ β₁ * partitionFunction HB₂ β₂)⁻¹ *
        (partitionFunction HS₁ β₁ * partitionFunction HS₂ β₂)⁻¹) • NormedSpace.exp (-K) := by
    rw [jointBathState_eq_exp_kroneckerSum, ← jointBathState_def HS₁ HS₂,
      jointBathState_eq_exp_kroneckerSum, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      ← Matrix.exp_kroneckerSum, ← neg_kroneckerSum]; rfl
  have hexp_comm : U * NormedSpace.exp (-K) = NormedSpace.exp (-K) * U :=
    ((hcomm.neg_right).exp_right).eq
  have hU₂ : U * Uᴴ = 1 := hU.2
  have hconj : U * (jointBathState HB₁ HB₂ β₁ β₂ ⊗ₖ
        (thermalState HS₁ β₁ ⊗ₖ thermalState HS₂ β₂)) * Uᴴ =
      jointBathState HB₁ HB₂ β₁ β₂ ⊗ₖ (thermalState HS₁ β₁ ⊗ₖ thermalState HS₂ β₂) := by
    rw [hprod, Matrix.mul_smul, Matrix.smul_mul, hexp_comm, Matrix.mul_assoc, hU₂, mul_one]
  rw [sltoSystemChannel_def, hconj, Matrix.partialTraceLeft_kronecker,
    (isDensityMatrix_jointBathState hHB₁ hHB₂ β₁ β₂).trace, one_smul]

end SystemChannel

/-- **Reversible entropy-exchange balance and Carnot work identity**: if `-β₁ * ΔE₁ = ΔS`,
`β₂ * ΔE₂ = ΔS`, and `ΔE₁ + ΔE₂ + W = 0`, then `β₁ * ΔE₁ + β₂ * ΔE₂ = 0` and
`W = (-ΔE₁) * carnotEfficiency β₁ β₂` whenever `β₂ ≠ 0`. -/
theorem reversible_weighted_energy_and_carnot_work {β₁ β₂ ΔE₁ ΔE₂ ΔS W : ℝ}
    (hS₁ : -β₁ * ΔE₁ = ΔS) (hS₂ : β₂ * ΔE₂ = ΔS) (hE : ΔE₁ + ΔE₂ + W = 0) :
    β₁ * ΔE₁ + β₂ * ΔE₂ = 0 ∧ (β₂ ≠ 0 → W = (-ΔE₁) * carnotEfficiency β₁ β₂) := by
  have hw : β₁ * ΔE₁ + β₂ * ΔE₂ = 0 := by linarith
  refine ⟨hw, fun hβ₂ ↦ ?_⟩
  have hEβ : β₂ * (ΔE₁ + ΔE₂ + W) = 0 := by rw [hE, mul_zero]
  rw [carnotEfficiency_def]; field_simp [hβ₂]; linarith

/-- Efficiency ratio `W / (-ΔE₁) = carnotEfficiency β₁ β₂` under reversible entropy exchange. -/
theorem reversible_efficiency_eq_carnotEfficiency {β₁ β₂ ΔE₁ ΔE₂ ΔS W : ℝ}
    (hS₁ : -β₁ * ΔE₁ = ΔS) (hS₂ : β₂ * ΔE₂ = ΔS) (hE : ΔE₁ + ΔE₂ + W = 0)
    (hβ₂ : β₂ ≠ 0) (hQ : ΔE₁ ≠ 0) : W / (-ΔE₁) = carnotEfficiency β₁ β₂ := by
  rw [(reversible_weighted_energy_and_carnot_work hS₁ hS₂ hE).2 hβ₂,
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr hQ)]

end SemiGibbsFixedPoint

/-! ### 4. One-Step Cyclic Swap Operation and Simultaneous Carnot Stroke Decomposition -/

section OneStepSwap

/-- Expectation additivity of `Matrix.kroneckerSum A B` on unit-trace product states `ρ ⊗ₖ σ`. -/
theorem trace_kronecker_mul_kroneckerSum {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ} (hρ : ρ.trace = 1) (hσ : σ.trace = 1)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ((ρ ⊗ₖ σ) * Matrix.kroneckerSum A B).trace = (ρ * A).trace + (σ * B).trace := by
  rw [Matrix.kroneckerSum_def, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    mul_one, mul_one, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker, hρ, hσ,
    mul_one, one_mul]

/-- Canonical bipartite swap unitary `U_{S₁ ↔ S₂} = Matrix.kroneckerComm ℂ S₀ S₀`. -/
def subsystemSwap (S₀ : Type*) [DecidableEq S₀] : Matrix (S₀ × S₀) (S₀ × S₀) ℂ :=
  Matrix.kroneckerComm ℂ S₀ S₀

theorem subsystemSwap_def (S₀ : Type*) [DecidableEq S₀] :
    subsystemSwap S₀ = Matrix.kroneckerComm ℂ S₀ S₀ := by rfl

@[simp, grind =] theorem subsystemSwap_apply {S₀ : Type*} [DecidableEq S₀] (ij kl : S₀ × S₀) :
    subsystemSwap S₀ ij kl = if ij.swap = kl then 1 else 0 := by
  rw [subsystemSwap_def, Matrix.kroneckerComm_apply]

@[simp, grind =] theorem subsystemSwap_conjTranspose (S₀ : Type*) [DecidableEq S₀] :
    (subsystemSwap S₀)ᴴ = subsystemSwap S₀ := by
  rw [subsystemSwap_def, Matrix.conjTranspose_kroneckerComm]

/-- `subsystemSwap S₀` is Hermitian. -/
theorem isHermitian_subsystemSwap (S₀ : Type*) [DecidableEq S₀] :
    (subsystemSwap S₀).IsHermitian := subsystemSwap_conjTranspose S₀

section FiniteSwap

variable {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]

variable (S₀) in
@[simp, grind =] theorem subsystemSwap_mul_self : subsystemSwap S₀ * subsystemSwap S₀ = 1 := by
  rw [subsystemSwap_def, Matrix.kroneckerComm_mul_self_swap]

variable (S₀) in
/-- `subsystemSwap S₀` belongs to `Matrix.unitaryGroup (S₀ × S₀) ℂ`. -/
theorem subsystemSwap_mem_unitaryGroup : subsystemSwap S₀ ∈ Matrix.unitaryGroup (S₀ × S₀) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, subsystemSwap_conjTranspose,
    subsystemSwap_mul_self]

/-- **One-step state cyclicity**: `subsystemSwap S₀ * (ρ ⊗ₖ σ) * (subsystemSwap S₀)ᴴ = σ ⊗ₖ ρ`. -/
theorem subsystemSwap_conj_kronecker (ρ σ : Matrix S₀ S₀ ℂ) :
    subsystemSwap S₀ * (ρ ⊗ₖ σ) * (subsystemSwap S₀)ᴴ = σ ⊗ₖ ρ := by
  rw [subsystemSwap_conjTranspose, subsystemSwap_def, Matrix.kroneckerComm_mul_kronecker_mul]

/-- **One-step Hamiltonian cyclicity**: conjugating `Matrix.kroneckerSum H H'` by
`subsystemSwap S₀` yields `Matrix.kroneckerSum H' H`. -/
theorem subsystemSwap_conj_kroneckerSum (H H' : Matrix S₀ S₀ ℂ) :
    subsystemSwap S₀ * Matrix.kroneckerSum H H' * (subsystemSwap S₀)ᴴ =
      Matrix.kroneckerSum H' H := by
  rw [subsystemSwap_conjTranspose, subsystemSwap_def, Matrix.kroneckerComm_mul_kroneckerSum_mul]

/-- **Two-step exact restoration**: applying `subsystemSwap S₀` conjugation twice restores `X`. -/
theorem subsystemSwap_conj_involutive (X : Matrix (S₀ × S₀) (S₀ × S₀) ℂ) :
    subsystemSwap S₀ * (subsystemSwap S₀ * X * (subsystemSwap S₀)ᴴ) * (subsystemSwap S₀)ᴴ = X := by
  calc subsystemSwap S₀ * (subsystemSwap S₀ * X * (subsystemSwap S₀)ᴴ) * (subsystemSwap S₀)ᴴ
      = (subsystemSwap S₀ * subsystemSwap S₀) * X * (subsystemSwap S₀ * subsystemSwap S₀) := by
        simp only [subsystemSwap_conjTranspose, Matrix.mul_assoc]
    _ = X := by rw [subsystemSwap_mul_self, one_mul, mul_one]

/-- Working-system internal energy `Tr[(ρ ⊗ σ)(H ⊕ H')]` is preserved by the one-step swap. -/
theorem trace_kronecker_swap_mul_kroneckerSum (ρ σ H H' : Matrix S₀ S₀ ℂ) :
    ((σ ⊗ₖ ρ) * Matrix.kroneckerSum H' H).trace = ((ρ ⊗ₖ σ) * Matrix.kroneckerSum H H').trace := by
  rw [← subsystemSwap_conj_kronecker, ← subsystemSwap_conj_kroneckerSum]
  calc ((subsystemSwap S₀ * (ρ ⊗ₖ σ) * (subsystemSwap S₀)ᴴ) *
        (subsystemSwap S₀ * Matrix.kroneckerSum H H' * (subsystemSwap S₀)ᴴ)).trace
      = (subsystemSwap S₀ * ((ρ ⊗ₖ σ) * ((subsystemSwap S₀ * subsystemSwap S₀) *
          Matrix.kroneckerSum H H')) * (subsystemSwap S₀)ᴴ).trace := by
        simp only [subsystemSwap_conjTranspose, Matrix.mul_assoc]
    _ = ((ρ ⊗ₖ σ) * Matrix.kroneckerSum H H').trace := by
        rw [subsystemSwap_mul_self, one_mul,
          Matrix.trace_conj_of_conjTranspose_mul_self (subsystemSwap_mem_unitaryGroup S₀).1]

/-- Conjugating any bipartite state by `subsystemSwap S₀` preserves its von Neumann entropy. -/
theorem vonNeumannEntropy_subsystemSwap_conj (ρS : Matrix (S₀ × S₀) (S₀ × S₀) ℂ) :
    (subsystemSwap S₀ * ρS * (subsystemSwap S₀)ᴴ).vonNeumannEntropy = ρS.vonNeumannEntropy :=
  Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self (subsystemSwap_mem_unitaryGroup S₀).1 ρS

/-- Von Neumann entropy invariance across the swap `ρ ⊗ₖ σ ↦ σ ⊗ₖ ρ`. -/
theorem vonNeumannEntropy_kronecker_swap (ρ σ : Matrix S₀ S₀ ℂ) :
    (σ ⊗ₖ ρ).vonNeumannEntropy = (ρ ⊗ₖ σ).vonNeumannEntropy := by
  rw [← subsystemSwap_conj_kronecker, vonNeumannEntropy_subsystemSwap_conj]

end FiniteSwap

/-- Internal-energy change `Tr[(σ - ρ) H]` during an isothermal stroke `(ρ, H) → (σ, H)`. -/
def isothermalStrokeChange {m : Type*} [Fintype m] (ρ σ H : Matrix m m ℂ) : ℂ :=
  ((σ - ρ) * H).trace

theorem isothermalStrokeChange_def {m : Type*} [Fintype m] (ρ σ H : Matrix m m ℂ) :
    isothermalStrokeChange ρ σ H = ((σ - ρ) * H).trace := by rfl

/-- Adiabatic work `Tr[(H' - H) σ]` during an adiabatic stroke `(σ, H) → (σ, H')`. -/
def adiabaticStrokeWork {m : Type*} [Fintype m] (σ H H' : Matrix m m ℂ) : ℂ :=
  ((H' - H) * σ).trace

theorem adiabaticStrokeWork_def {m : Type*} [Fintype m] (σ H H' : Matrix m m ℂ) :
    adiabaticStrokeWork σ H H' = ((H' - H) * σ).trace := by rfl

/-- **Single-branch stroke decomposition**: `Tr[(σ - ρ) H] + Tr[(H' - H) σ] = Tr[σ H' - ρ H]`. -/
theorem branch_isothermal_add_adiabatic {m : Type*} [Fintype m] (ρ σ H H' : Matrix m m ℂ) :
    isothermalStrokeChange ρ σ H + adiabaticStrokeWork σ H H' = (σ * H' - ρ * H).trace := by
  rw [isothermalStrokeChange_def, adiabaticStrokeWork_def, Matrix.trace_mul_comm (H' - H) σ,
    sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]; ring

/-- **Simultaneous two-branch Carnot stroke cancellation** across `(ρ, H) ↔ (σ, H')`. -/
theorem two_branch_stroke_sum_eq_zero {m : Type*} [Fintype m] (ρ σ H H' : Matrix m m ℂ) :
    (isothermalStrokeChange ρ σ H + adiabaticStrokeWork σ H H') +
      (isothermalStrokeChange σ ρ H' + adiabaticStrokeWork ρ H' H) = 0 := by
  rw [branch_isothermal_add_adiabatic, branch_isothermal_add_adiabatic, Matrix.trace_sub,
    Matrix.trace_sub]; ring

/-- On unit-trace states `ρ, σ`, the bipartite internal energies before and after the one-step swap
split across the two subsystems, and their difference equals the vanishing two-branch stroke sum. -/
theorem oneStep_internal_energy_change_eq_zero {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {ρ σ : Matrix S₀ S₀ ℂ} (hρ : ρ.trace = 1) (hσ : σ.trace = 1) (H H' : Matrix S₀ S₀ ℂ) :
    ((ρ ⊗ₖ σ) * Matrix.kroneckerSum H H').trace = (ρ * H).trace + (σ * H').trace ∧
    ((σ ⊗ₖ ρ) * Matrix.kroneckerSum H' H).trace = (σ * H').trace + (ρ * H).trace ∧
    ((σ ⊗ₖ ρ) * Matrix.kroneckerSum H' H).trace -
        ((ρ ⊗ₖ σ) * Matrix.kroneckerSum H H').trace =
      (isothermalStrokeChange ρ σ H + adiabaticStrokeWork σ H H') +
        (isothermalStrokeChange σ ρ H' + adiabaticStrokeWork ρ H' H) := by
  have h₁ := trace_kronecker_mul_kroneckerSum hρ hσ H H'
  have h₂ := trace_kronecker_mul_kroneckerSum hσ hρ H' H
  refine ⟨h₁, h₂, ?_⟩; rw [h₁, h₂, two_branch_stroke_sum_eq_zero]; ring

end OneStepSwap

/-! ### 5. Appendix A: Large-Bath Typicality and Exponential Microcanonical Degeneracy Scaling -/

section LargeBathProperties

/-- High-probability energy-subspace projector predicate `Tr[P γ] ≥ 1 - δ` (`δ > 0`). -/
def IsBathTypicalProjector {m : Type*} [Fintype m] (γ P : Matrix m m ℂ) (δ : ℝ) : Prop :=
  IsStarProjection P ∧ 0 < δ ∧ 1 - δ ≤ RCLike.re (P * γ).trace

theorem isBathTypicalProjector_def {m : Type*} [Fintype m] (γ P : Matrix m m ℂ) (δ : ℝ) :
    IsBathTypicalProjector γ P δ =
      (IsStarProjection P ∧ 0 < δ ∧ 1 - δ ≤ RCLike.re (P * γ).trace) := by rfl

@[simp, grind =] theorem isBathTypicalProjector_iff {m : Type*} [Fintype m]
    {γ P : Matrix m m ℂ} {δ : ℝ} : IsBathTypicalProjector γ P δ ↔
      IsStarProjection P ∧ 0 < δ ∧ 1 - δ ≤ RCLike.re (P * γ).trace := by rfl

/-- For any orthogonal projector `P` and positive semidefinite matrix `γ`, `0 ≤ re Tr[P γ]`. -/
theorem re_trace_mul_nonneg_of_isStarProjection {m : Type*} [Fintype m]
    {γ P : Matrix m m ℂ} (hγ : γ.PosSemidef) (hP : IsStarProjection P) :
    0 ≤ RCLike.re (P * γ).trace := by
  have hPP : P * P = P := hP.isIdempotentElem
  have hPstar : Pᴴ = P := hP.isSelfAdjoint
  have hcyc : (P * γ).trace = (P * γ * Pᴴ).trace := by
    rw [hPstar, Matrix.trace_mul_comm (P * γ) P, ← Matrix.mul_assoc, hPP]
  have hpsd : (P * γ * Pᴴ).PosSemidef := hγ.mul_mul_conjTranspose_same P
  classical
  rw [hcyc, hpsd.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hpsd.eigenvalues_nonneg i

/-- For any density matrix `γ` and orthogonal projector `P`, `re Tr[P γ] ≤ 1`. -/
theorem re_trace_mul_le_one_of_isStarProjection {m : Type*} [Fintype m]
    {γ P : Matrix m m ℂ} (hγ : γ.IsDensityMatrix) (hP : IsStarProjection P) :
    RCLike.re (P * γ).trace ≤ 1 := by
  classical
  have hcomp := re_trace_mul_nonneg_of_isStarProjection hγ.posSemidef hP.one_sub
  rw [sub_mul, one_mul, Matrix.trace_sub, map_sub, hγ.re_trace] at hcomp; linarith

/-- **Complementary atypical-tail bound**: `0 ≤ re Tr[(1 - P) γ] ≤ δ`. -/
theorem re_trace_one_sub_mul_le_of_isBathTypicalProjector {m : Type*} [Fintype m] [DecidableEq m]
    {γ P : Matrix m m ℂ} {δ : ℝ} (hγ : γ.IsDensityMatrix) (hP : IsBathTypicalProjector γ P δ) :
    0 ≤ RCLike.re ((1 - P) * γ).trace ∧ RCLike.re ((1 - P) * γ).trace ≤ δ := by
  rw [isBathTypicalProjector_iff] at hP
  refine ⟨re_trace_mul_nonneg_of_isStarProjection hγ.posSemidef hP.1.one_sub, ?_⟩
  have htr : RCLike.re ((1 - P) * γ).trace = 1 - RCLike.re (P * γ).trace := by
    rw [sub_mul, one_mul, Matrix.trace_sub, map_sub, hγ.re_trace]
  linarith [hP.2.2]

/-- Exponential microcanonical degeneracy scaling of a two-bath system on `ℰ ⊆ ℝ × ℝ`. -/
def HasExpDegeneracyScaling (gB : ℝ × ℝ → ℝ) (β₁ β₂ : ℝ) (ℰ : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ ℰ, 0 < gB p) ∧ ∀ E₁ E₂ Δ₁ Δ₂ : ℝ, (E₁, E₂) ∈ ℰ → (E₁ + Δ₁, E₂ + Δ₂) ∈ ℰ →
    gB (E₁ + Δ₁, E₂ + Δ₂) = gB (E₁, E₂) * Real.exp (β₁ * Δ₁ + β₂ * Δ₂)

theorem hasExpDegeneracyScaling_def (gB : ℝ × ℝ → ℝ) (β₁ β₂ : ℝ) (ℰ : Set (ℝ × ℝ)) :
    HasExpDegeneracyScaling gB β₁ β₂ ℰ =
      ((∀ p ∈ ℰ, 0 < gB p) ∧ ∀ E₁ E₂ Δ₁ Δ₂ : ℝ, (E₁, E₂) ∈ ℰ → (E₁ + Δ₁, E₂ + Δ₂) ∈ ℰ →
        gB (E₁ + Δ₁, E₂ + Δ₂) = gB (E₁, E₂) * Real.exp (β₁ * Δ₁ + β₂ * Δ₂)) := by rfl

@[simp, grind =] theorem hasExpDegeneracyScaling_iff {gB : ℝ × ℝ → ℝ} {β₁ β₂ : ℝ}
    {ℰ : Set (ℝ × ℝ)} : HasExpDegeneracyScaling gB β₁ β₂ ℰ ↔
      (∀ p ∈ ℰ, 0 < gB p) ∧ ∀ E₁ E₂ Δ₁ Δ₂ : ℝ, (E₁, E₂) ∈ ℰ → (E₁ + Δ₁, E₂ + Δ₂) ∈ ℰ →
        gB (E₁ + Δ₁, E₂ + Δ₂) = gB (E₁, E₂) * Real.exp (β₁ * Δ₁ + β₂ * Δ₂) := by rfl

/-- **Microcanonical entropy-difference identity**:
`log g_B(E₁ + Δ₁, E₂ + Δ₂) - log g_B(E₁, E₂) = β₁ Δ₁ + β₂ Δ₂`. -/
theorem log_degeneracy_sub_eq {gB : ℝ × ℝ → ℝ} {β₁ β₂ : ℝ} {ℰ : Set (ℝ × ℝ)}
    (hg : HasExpDegeneracyScaling gB β₁ β₂ ℰ) {E₁ E₂ Δ₁ Δ₂ : ℝ}
    (hE : (E₁, E₂) ∈ ℰ) (hE' : (E₁ + Δ₁, E₂ + Δ₂) ∈ ℰ) :
    Real.log (gB (E₁ + Δ₁, E₂ + Δ₂)) - Real.log (gB (E₁, E₂)) = β₁ * Δ₁ + β₂ * Δ₂ := by
  rw [hasExpDegeneracyScaling_iff] at hg
  rw [hg.2 E₁ E₂ Δ₁ Δ₂ hE hE', Real.log_mul (hg.1 (E₁, E₂) hE).ne' (Real.exp_ne_zero _),
    Real.log_exp]; ring

/-- **One-shot microcanonical characterization of weighted-energy conservation**:
`g_B(E₁ + Δ₁, E₂ + Δ₂) = g_B(E₁, E₂)` iff `β₁ Δ₁ + β₂ Δ₂ = 0`. -/
theorem degeneracy_eq_iff_weighted_energy_eq_zero {gB : ℝ × ℝ → ℝ} {β₁ β₂ : ℝ} {ℰ : Set (ℝ × ℝ)}
    (hg : HasExpDegeneracyScaling gB β₁ β₂ ℰ) {E₁ E₂ Δ₁ Δ₂ : ℝ}
    (hE : (E₁, E₂) ∈ ℰ) (hE' : (E₁ + Δ₁, E₂ + Δ₂) ∈ ℰ) :
    gB (E₁ + Δ₁, E₂ + Δ₂) = gB (E₁, E₂) ↔ β₁ * Δ₁ + β₂ * Δ₂ = 0 := by
  rw [hasExpDegeneracyScaling_iff] at hg
  rw [hg.2 E₁ E₂ Δ₁ Δ₂ hE hE', mul_eq_left₀ (hg.1 (E₁, E₂) hE).ne', Real.exp_eq_one_iff]

private lemma qubitGroundProjector_thermal_one_one {β : ℝ} (hβ : 0 < β) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 / 2 ∧
      thermalState (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1) β 1 1 =
        (p : ℂ) := by
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ if i = 0 then 0 else 1
  have hdiag : -(β • H₀) = Matrix.diagonal fun i : Fin 2 ↦
      if i = 0 then (0 : ℂ) else ((-β : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = 0 <;> simp [H₀, hi, Complex.real_smul]
    · simp [H₀, hij]
  have hexp : NormedSpace.exp (-(β • H₀)) =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else (Real.exp (-β) : ℂ) := by
    rw [hdiag, Matrix.exp_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = 0; · simp [hi]
      · simp [hi, ← Complex.exp_eq_exp_ℂ]
    · simp [hij]
  have hZ : partitionFunction H₀ β = 1 + Real.exp (-β) := by
    rw [partitionFunction_def, hexp, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp [-Complex.ofReal_exp]
  refine ⟨Real.exp (-β) / (1 + Real.exp (-β)),
    (div_pos (Real.exp_pos (-β)) (by linarith [Real.exp_pos (-β)])).le, ?_, ?_⟩
  · have hexp_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
    rw [div_lt_div_iff₀ (by linarith [Real.exp_pos (-β)]) (by norm_num)]; linarith
  · rw [thermalState_eq_inv_partitionFunction_smul_exp, hZ, hexp]
    simp [Complex.real_smul, div_eq_inv_mul]

/-- Non-vacuity of `IsBathTypicalProjector` on a two-qubit Gibbs bath state with `0 < β₁ < β₂`,
`P ≠ 0`, `P ≠ 1`, and `δ ∈ (0, 1)`. -/
theorem exists_nontrivial_isBathTypicalProjector :
    ∃ (HB₁ HB₂ : Matrix (Fin 2) (Fin 2) ℂ) (β₁ β₂ δ : ℝ)
      (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      HB₁.IsHermitian ∧ HB₂.IsHermitian ∧ 0 < β₁ ∧ β₁ < β₂ ∧ δ < 1 ∧
      P ≠ 0 ∧ P ≠ 1 ∧ IsBathTypicalProjector (jointBathState HB₁ HB₂ β₁ β₂) P δ := by
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ if i = 0 then 0 else 1
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.diagonal fun ij ↦ if ij = (1, 1) then 0 else 1
  have hH₀ : H₀.IsHermitian := by ext i j; by_cases hij : i = j <;> simp [H₀, hij, eq_comm]
  have hP_proj : IsStarProjection P := by
    rw [isStarProjection_iff']; constructor
    · ext i j; rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j; · subst hij; by_cases hi : i = (1, 1) <;> simp [P, hi]
      · simp [P, hij]
    · ext i j; by_cases hij : i = j; · subst hij; by_cases hi : i = (1, 1) <;> simp [P, hi]
      · simp [P, hij, eq_comm]
  refine ⟨H₀, H₀, 1, 2, 1 / 4, P, hH₀, hH₀, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro h; simpa [P] using congr_fun₂ h (0, 0) (0, 0)
  · intro h; simpa [P] using congr_fun₂ h (1, 1) (1, 1)
  · rw [isBathTypicalProjector_iff]; refine ⟨hP_proj, by norm_num, ?_⟩
    set γ := jointBathState H₀ H₀ 1 2
    have hγ : γ.IsDensityMatrix := isDensityMatrix_jointBathState hH₀ hH₀ 1 2
    have h1sub : ((1 - P) * γ).trace = γ (1, 1) (1, 1) := by
      have h1P : 1 - P = Matrix.diagonal fun ij : Fin 2 × Fin 2 ↦
          if ij = (1, 1) then (1 : ℂ) else 0 := by
        ext i j; by_cases hij : i = j; · subst hij; by_cases hi : i = (1, 1) <;> simp [P, hi]
        · simp [P, hij]
      rw [h1P, Matrix.trace, Fintype.sum_eq_single (1, 1)]; · simp [Matrix.diagonal_mul]
      · intro x hx; simp [Matrix.diagonal_mul, hx]
    have htr : RCLike.re (P * γ).trace = 1 - RCLike.re (γ (1, 1) (1, 1)) := by
      have h := congr_arg RCLike.re h1sub
      rw [sub_mul, one_mul, Matrix.trace_sub, map_sub, hγ.re_trace] at h; linarith
    obtain ⟨p₁, hp₁_nn, hp₁_lt, hp₁_eq⟩ := qubitGroundProjector_thermal_one_one (β := 1)
      (by norm_num)
    obtain ⟨p₂, hp₂_nn, hp₂_lt, hp₂_eq⟩ := qubitGroundProjector_thermal_one_one (β := 2)
      (by norm_num)
    have hγ11 : RCLike.re (γ (1, 1) (1, 1)) = p₁ * p₂ := by
      have hmul : γ (1, 1) (1, 1) = ((p₁ * p₂ : ℝ) : ℂ) := by
        change thermalState H₀ 1 1 1 * thermalState H₀ 2 1 1 = _
        rw [hp₁_eq, hp₂_eq, Complex.ofReal_mul]
      rw [hmul]; simp
    nlinarith

/-- Non-vacuity of `HasExpDegeneracyScaling` with `0 < β₁ < β₂` and non-constant degeneracy. -/
theorem exists_nontrivial_hasExpDegeneracyScaling :
    ∃ (gB : ℝ × ℝ → ℝ) (β₁ β₂ : ℝ) (ℰ : Set (ℝ × ℝ)),
      0 < β₁ ∧ β₁ < β₂ ∧ (0, 0) ∈ ℰ ∧ (1, 0) ∈ ℰ ∧ gB (0, 0) < gB (1, 0) ∧
      HasExpDegeneracyScaling gB β₁ β₂ ℰ := by
  refine ⟨fun p ↦ Real.exp (1 * p.1 + 2 * p.2), 1, 2, {p | 0 ≤ p.1 ∧ 0 ≤ p.2},
    by norm_num, by norm_num, by simp, by simp, by simp [Real.one_lt_exp_iff], ?_⟩
  rw [hasExpDegeneracyScaling_iff]
  refine ⟨fun p _ ↦ Real.exp_pos _, fun E₁ E₂ Δ₁ Δ₂ _ _ ↦ ?_⟩; rw [← Real.exp_add]; ring_nf

end LargeBathProperties

end

end Papers.arxiv_2106_01193
