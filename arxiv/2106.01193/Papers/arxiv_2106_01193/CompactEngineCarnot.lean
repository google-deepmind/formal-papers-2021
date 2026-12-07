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

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.QuantumInformation.FubiniStudySpeed
public import Papers.arxiv_2106_01193.CompactReduction
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Compact Engine Carnot Efficiency, Driving Hamiltonian, and Rabi Evolution

This module formalizes the operator-level and block-level Carnot efficiency theorems, the
finite-bath full-rank obstruction proving the necessity of typical-subspace truncation, the
driving interaction Hamiltonian `H_in`, its operator norm `ħ g`, Schrödinger evolution, and exact
closed-form Rabi evolution along a Fubini–Study geodesic from Section III of `arXiv:2106.01193v3`,
under standard Lean axioms.

## Main declarations

- **Compact engine Carnot efficiency & typicality necessity**:
  `compact_engine_carnot_efficiency`, `eq_of_posDef_overAllST_of_commute_compactTotalHamiltonian`,
  `bathBlockBoltzmannWeight`, `bathBlockBoltzmannWeight_eq_iff`, `rank_conj_unitary`,
  `rank_qubitKetBra`, `rank_kronecker_block_eq`.
- **Driving Hamiltonian, SLTO commutation & norm saturation**: `IsOrthonormalBlockPairs`,
  `drivingInteractionHamiltonian`, `drivingUnitary`, `engineCycleTime`, `engineMaxPower`,
  `work_div_engineCycleTime`, `isHermitian_drivingInteractionHamiltonian`,
  `commute_drivingInteractionHamiltonian_total`, `commute_drivingInteractionHamiltonian_weighted`,
  `drivingUnitary_mem_unitaryGroup`, `commute_drivingUnitary_total`,
  `commute_drivingUnitary_weighted`, `norm_toEuclideanCLM_drivingInteractionHamiltonian`.
- **Closed-form Rabi geodesic evolution**: `hasDerivAt_drivingUnitary_toEuclideanCLM`,
  `drivingUnitary_mulVec_eq_rabi`, `drivingUnitary_toEuclideanCLM_eq_rabiGeodesic`,
  `drivingUnitary_at_engineCycleTime_mulVec`, `drivingUnitary_at_engineCycleTime_conj_vecMulVec`.

## Source correspondence

`QuantSup_PowerEff_PRR_V22.tex` (`arXiv:2106.01193v3`),
Section III: `\label{eq:OverAllST}`, `\label{eq:MaxPower}`.

## Formalization Notes

None in the results proved here; see `ErrataCounterexamples` for the line 200 prose energy
slip and line 256–260 chordal-metric formula.
-/

public section

namespace Papers.arxiv_2106_01193

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Operator-Level and Block-Level Carnot Efficiency in the Compact Engine -/

section CompactEngineCarnot

private lemma trace_kroneckerSum_mul_bipartite {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (A₁ : Matrix B₁ B₁ ℂ) (A₂ : Matrix B₂ B₂ ℂ) (X : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) :
    (Matrix.kroneckerSum A₁ A₂ * X).trace =
      (A₁ * X.partialTraceRight).trace + (A₂ * X.partialTraceLeft).trace := by
  rw [Matrix.kroneckerSum_def, add_mul, Matrix.trace_add,
    ← Matrix.trace_partialTraceRight ((A₁ ⊗ₖ 1) * X), Matrix.partialTraceRight_kronecker_one_mul,
    ← Matrix.trace_partialTraceLeft ((1 ⊗ₖ A₂) * X), Matrix.partialTraceLeft_one_kronecker_mul]

private lemma trace_mul_eq_ofReal_re_of_isHermitian {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((RCLike.re (A * B).trace : ℝ) : ℂ) := by
  have hst : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him : ((A * B).trace).im = 0 := by
    have h := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext rfl (by simpa using him)

/-- **Operator-Level Carnot Efficiency in the Compact One-Step Engine (Eqs. (6)–(10))**. -/
theorem compact_engine_carnot_efficiency {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian)
    {β₁ β₂ a₀ a₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (ha : a₀ < a₁)
    {ρB τB : Matrix (B₁ × B₂) (B₁ × B₂) ℂ} (hρB : ρB.IsDensityMatrix)
    {U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B₁ × B₂) × Fin 2) ℂ)
    (hcommH : Commute U (compactTotalHamiltonian HB₁ HB₂ a₀ a₁))
    (hcommK : Commute U (compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂))
    (hstate : U * (ρB ⊗ₖ qubitKetBra 0) * Uᴴ = τB ⊗ₖ qubitKetBra 1) :
    let Q₁ := RCLike.re (HB₁ * (ρB.partialTraceRight - τB.partialTraceRight)).trace
    let Q₂ := RCLike.re (HB₂ * (ρB.partialTraceLeft - τB.partialTraceLeft)).trace
    τB.IsDensityMatrix ∧
      (HB₁ * (ρB.partialTraceRight - τB.partialTraceRight)).trace = (Q₁ : ℂ) ∧
      (HB₂ * (ρB.partialTraceLeft - τB.partialTraceLeft)).trace = (Q₂ : ℂ) ∧
      Q₁ + Q₂ = a₁ - a₀ ∧ β₁ * Q₁ + β₂ * Q₂ = 0 ∧
      0 < Q₁ ∧ Q₂ < 0 ∧ (a₁ - a₀) / Q₁ = carnotEfficiency β₁ β₂ := by
  intro Q₁ Q₂
  have hdm_out : (τB ⊗ₖ qubitKetBra 1).IsDensityMatrix := by
    rw [← hstate]; exact (isDensityMatrix_kronecker hρB
      (isDensityMatrix_qubitKetBra 0)).conj_of_conjTranspose_mul_self hU.1
  have hτB_tr : τB.trace = 1 := by
    have h := hdm_out.trace; rwa [Matrix.trace_kronecker, trace_qubitKetBra, mul_one] at h
  have hτB_psd : τB.PosSemidef := by
    have h := hdm_out.posSemidef.partialTraceRight
    rwa [Matrix.partialTraceRight_kronecker, trace_qubitKetBra, one_smul] at h
  have hQ₁_real : (HB₁ * (ρB.partialTraceRight - τB.partialTraceRight)).trace = (Q₁ : ℂ) :=
    trace_mul_eq_ofReal_re_of_isHermitian hHB₁
      (hρB.posSemidef.partialTraceRight.isHermitian.sub hτB_psd.partialTraceRight.isHermitian)
  have hQ₂_real : (HB₂ * (ρB.partialTraceLeft - τB.partialTraceLeft)).trace = (Q₂ : ℂ) :=
    trace_mul_eq_ofReal_re_of_isHermitian hHB₂
      (hρB.posSemidef.partialTraceLeft.isHermitian.sub hτB_psd.partialTraceLeft.isHermitian)
  have hE_eval : ∀ (X : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) (_ : X.trace = 1) (i : Fin 2)
      (c : ℝ), (qubitKetBra i * compactSystemHamiltonian a₀ a₁).trace = (c : ℂ) →
      ((X ⊗ₖ qubitKetBra i) * compactTotalHamiltonian HB₁ HB₂ a₀ a₁).trace =
        (HB₁ * X.partialTraceRight).trace + (HB₂ * X.partialTraceLeft).trace + (c : ℂ) :=
    fun X hX i c hc ↦ by
      rw [compactTotalHamiltonian_def, trace_kronecker_mul_kroneckerSum hX (trace_qubitKetBra i),
        Matrix.trace_mul_comm X, trace_kroneckerSum_mul_bipartite, hc]
  have hK_eval : ∀ (X : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) (i : Fin 2),
      ((X ⊗ₖ qubitKetBra i) * compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂).trace =
      (β₁ : ℂ) * (HB₁ * X.partialTraceRight).trace +
        (β₂ : ℂ) * (HB₂ * X.partialTraceLeft).trace := fun X i ↦ by
    rw [compactBathWeightedHamiltonian_def, ← Matrix.mul_kronecker_mul, mul_one,
      Matrix.trace_kronecker, trace_qubitKetBra, mul_one, Matrix.trace_mul_comm X,
      trace_kroneckerSum_mul_bipartite, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_smul, Complex.real_smul, Complex.real_smul]
  have hE_cons := trace_conj_unitary_mul_pow_of_commute hU hcommH (ρB ⊗ₖ qubitKetBra 0) 1
  have hK_cons := trace_conj_unitary_mul_pow_of_commute hU hcommK (ρB ⊗ₖ qubitKetBra 0) 1
  rw [pow_one, hstate] at hE_cons hK_cons
  have hE_lhs := hE_eval τB hτB_tr 1 a₁ (trace_qubitKetBra_one_mul_compactSystemHamiltonian a₀ a₁)
  have hE_rhs := hE_eval ρB hρB.trace 0 a₀
    (trace_qubitKetBra_zero_mul_compactSystemHamiltonian a₀ a₁)
  have hQ_sum : Q₁ + Q₂ = a₁ - a₀ := by
    have hC : (HB₁ * (ρB.partialTraceRight - τB.partialTraceRight)).trace +
        (HB₂ * (ρB.partialTraceLeft - τB.partialTraceLeft)).trace = ((a₁ - a₀ : ℝ) : ℂ) := by
      rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.ofReal_sub]
      linear_combination (hE_rhs.symm.trans hE_cons.symm).trans hE_lhs
    simpa [Q₁, Q₂] using congrArg RCLike.re hC
  have hClaus : β₁ * Q₁ + β₂ * Q₂ = 0 := by
    have hC : (β₁ : ℂ) * (HB₁ * (ρB.partialTraceRight - τB.partialTraceRight)).trace +
        (β₂ : ℂ) * (HB₂ * (ρB.partialTraceLeft - τB.partialTraceLeft)).trace = 0 := by
      rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
      linear_combination (hK_eval ρB 0).symm.trans (hK_cons.symm.trans (hK_eval τB 1))
    simpa [Q₁, Q₂] using congrArg RCLike.re hC
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  have hQ₁_pos : 0 < Q₁ :=
    pos_of_mul_pos_right ((by nlinarith : (β₂ - β₁) * Q₁ = β₂ * (a₁ - a₀)) ▸
      mul_pos hβ₂ (sub_pos.mpr ha)) (sub_pos.mpr hβ).le
  refine ⟨Matrix.isDensityMatrix_iff.mpr ⟨hτB_psd, hτB_tr⟩, hQ₁_real, hQ₂_real, hQ_sum, hClaus,
    hQ₁_pos, by nlinarith [mul_pos hβ₁ hQ₁_pos], ?_⟩
  rw [carnotEfficiency_def]; field_simp [hQ₁_pos.ne', hβ₂.ne']; nlinarith

/-- **Finite-Bath Full-Rank Obstruction (Necessity of Typical-Subspace Truncation)**:
if `ρB` is strictly positive definite on finite baths, exact unitary conversion
`U (ρB ⊗ |0⟩⟨0|) Uᴴ = τB ⊗ |1⟩⟨1|` commuting with `compactTotalHamiltonian` forces `a₀ = a₁`. -/
theorem eq_of_posDef_overAllST_of_commute_compactTotalHamiltonian {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁] [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ} {a₀ a₁ : ℝ}
    {ρB τB : Matrix (B₁ × B₂) (B₁ × B₂) ℂ} (hρB : ρB.PosDef)
    {U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B₁ × B₂) × Fin 2) ℂ)
    (hcommH : Commute U (compactTotalHamiltonian HB₁ HB₂ a₀ a₁))
    (hstate : U * (ρB ⊗ₖ qubitKetBra 0) * Uᴴ = τB ⊗ₖ qubitKetBra 1) : a₀ = a₁ := by
  let U₀₀ : Matrix (B₁ × B₂) (B₁ × B₂) ℂ := Matrix.of fun b b' ↦ U (b, 0) (b', 0)
  let U₁₀ : Matrix (B₁ × B₂) (B₁ × B₂) ℂ := Matrix.of fun b b' ↦ U (b, 1) (b', 0)
  have hU₀₀_zero : U₀₀ = 0 := by
    ext b b'
    have hdiag : (U * (ρB ⊗ₖ qubitKetBra 0) * Uᴴ) (b, 0) (b, 0) = 0 := by
      rw [hstate]; simp [Matrix.kroneckerMap_apply]
    have hexp : (U * (ρB ⊗ₖ qubitKetBra 0) * Uᴴ) (b, 0) (b, 0) = (U₀₀ * ρB * U₀₀ᴴ) b b := by
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        qubitKetBra_apply, U₀₀]
    let w : B₁ × B₂ → ℂ := fun c ↦ star (U₀₀ b c)
    have hquad : star w ⬝ᵥ (ρB *ᵥ w) = 0 := by
      rw [← hexp.symm.trans hdiag]
      simp only [w, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hw0 : w = 0 := by by_contra hne; exact (hρB.dotProduct_mulVec_pos hne).ne' hquad
    simpa [w] using star_eq_zero.mp (congr_fun hw0 b')
  have hU₁₀_unit : U₁₀ᴴ * U₁₀ = 1 := by
    ext b b'
    have h := congr_fun₂ hU.1 (b, 0) (b', 0); rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    have h0 : ∀ c, U (c, 0) (b, 0) = 0 := fun c ↦ congr_fun₂ hU₀₀_zero c b
    have h0' : ∀ c, U (c, 0) (b', 0) = 0 := fun c ↦ congr_fun₂ hU₀₀_zero c b'
    simpa [U₁₀, Matrix.mul_apply, Fin.sum_univ_two, h0, h0', Matrix.one_apply] using h
  have hU₁₀_right : U₁₀ * U₁₀ᴴ = 1 := by
    have hm := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hU₁₀_unit)
    rwa [Matrix.star_eq_conjTranspose] at hm
  let HB := Matrix.kroneckerSum HB₁ HB₂
  have hblock : U₁₀ * (HB + (a₀ : ℂ) • 1) = (HB + (a₁ : ℂ) • 1) * U₁₀ := by
    ext b b'; have h := congr_fun₂ hcommH.eq (b, 1) (b', 0)
    have h0 : ∀ c, U (c, 0) (b', 0) = 0 := fun c ↦ congr_fun₂ hU₀₀_zero c b'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      compactTotalHamiltonian_def, U₁₀, HB, h0, Matrix.of_apply, Matrix.kroneckerSum_apply,
      compactSystemHamiltonian_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at h ⊢
    simpa [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul] using h
  have htr : ((HB + (a₀ : ℂ) • (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ))).trace =
      ((HB + (a₁ : ℂ) • (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ))).trace := by
    calc (HB + (a₀ : ℂ) • 1).trace
        = ((U₁₀ᴴ * U₁₀) * (HB + (a₀ : ℂ) • 1)).trace := by rw [hU₁₀_unit, one_mul]
      _ = (U₁₀ * (HB + (a₀ : ℂ) • 1) * U₁₀ᴴ).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm U₁₀ᴴ, Matrix.mul_assoc]
      _ = ((HB + (a₁ : ℂ) • 1) * (U₁₀ * U₁₀ᴴ)).trace := by rw [hblock, Matrix.mul_assoc]
      _ = (HB + (a₁ : ℂ) • 1).trace := by rw [hU₁₀_right, mul_one]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one] at htr
  have hcard : (Fintype.card (B₁ × B₂) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact Complex.ofReal_injective
    (mul_right_cancel₀ hcard (by simpa [smul_eq_mul] using add_left_cancel htr))

/-- Joint Boltzmann factor `exp(-β₁ EB₁ - β₂ EB₂) / (Z₁ * Z₂)` of a bath energy block. -/
def bathBlockBoltzmannWeight (Z₁ Z₂ β₁ β₂ EB₁ EB₂ : ℝ) : ℝ :=
  Real.exp (-β₁ * EB₁ - β₂ * EB₂) / (Z₁ * Z₂)
theorem bathBlockBoltzmannWeight_def (Z₁ Z₂ β₁ β₂ EB₁ EB₂ : ℝ) :
    bathBlockBoltzmannWeight Z₁ Z₂ β₁ β₂ EB₁ EB₂ =
      Real.exp (-β₁ * EB₁ - β₂ * EB₂) / (Z₁ * Z₂) := by rfl
@[simp, grind =] theorem bathBlockBoltzmannWeight_apply (Z₁ Z₂ β₁ β₂ EB₁ EB₂ : ℝ) :
    bathBlockBoltzmannWeight Z₁ Z₂ β₁ β₂ EB₁ EB₂ =
      Real.exp (-β₁ * EB₁ - β₂ * EB₂) / (Z₁ * Z₂) := by rfl

/-- **Block-Level Boltzmann Weight Invariance (Eq. (9))**. -/
theorem bathBlockBoltzmannWeight_eq_iff {Z₁ Z₂ β₁ β₂ EB₁ EB₂ EB₁' EB₂' : ℝ}
    (hZ₁ : Z₁ ≠ 0) (hZ₂ : Z₂ ≠ 0) :
    bathBlockBoltzmannWeight Z₁ Z₂ β₁ β₂ EB₁ EB₂ =
      bathBlockBoltzmannWeight Z₁ Z₂ β₁ β₂ EB₁' EB₂' ↔
      β₁ * (EB₁' - EB₁) + β₂ * (EB₂' - EB₂) = 0 := by
  rw [bathBlockBoltzmannWeight_def, bathBlockBoltzmannWeight_def,
    div_eq_div_iff (mul_ne_zero hZ₁ hZ₂) (mul_ne_zero hZ₁ hZ₂),
    mul_eq_mul_right_iff, or_iff_left (mul_ne_zero hZ₁ hZ₂), Real.exp_eq_exp]
  constructor <;> intro _ <;> linarith

/-- Unitary conjugation preserves matrix rank: `(U * M * Uᴴ).rank = M.rank`. -/
theorem rank_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    (U * M * Uᴴ).rank = M.rank := by
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_
  have hM : Uᴴ * (U * M * Uᴴ) * U = M := by
    have hU1 : Uᴴ * U = 1 := hU.1
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU1, one_mul, mul_one]
  conv_lhs => rw [← hM]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

@[simp, grind =] theorem rank_qubitKetBra (i : Fin 2) : (qubitKetBra i).rank = 1 := by
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  · have hvec : qubitKetBra i = Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1) := by
      ext j k; by_cases hj : j = i <;> by_cases hk : k = i <;>
        simp [qubitKetBra_apply, Matrix.vecMulVec_apply, hj, hk] <;> simp [Ne.symm, *]
    rw [hvec]; exact Matrix.rank_vecMulVec_le (Pi.single i (1 : ℂ)) (Pi.single i (1 : ℂ))
  · have hm : (qubitKetBra i).mulVecLin (Pi.single i (1 : ℂ)) = 0 := by
      rw [← Submodule.mem_bot (R := ℂ), ← Submodule.finrank_eq_zero.mp h0]
      exact LinearMap.mem_range_self _ _
    have h1 := congr_fun hm i; simp [Matrix.mulVec_apply_eq_sum] at h1

private lemma rank_smul_ne_zero {n : Type*} [Fintype n]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix n n ℂ) : (c • A).rank = A.rank := by
  classical
  rw [show c • A = (c • (1 : Matrix n n ℂ)) * A by rw [Matrix.smul_mul, one_mul]]
  exact Matrix.rank_mul_eq_right_of_det_ne_zero _ _
    (by rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc)

/-- **Block-Level Degeneracy Equality (Eq. (9), L226)**. -/
theorem rank_kronecker_block_eq {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B₁ × B₂) × Fin 2) ℂ)
    {PB₁ PB₁' : Matrix B₁ B₁ ℂ} {PB₂ PB₂' : Matrix B₂ B₂ ℂ} {p p' : ℂ}
    (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hblock : U * (p • ((PB₁ ⊗ₖ PB₂) ⊗ₖ qubitKetBra 0)) * Uᴴ =
      p' • ((PB₁' ⊗ₖ PB₂') ⊗ₖ qubitKetBra 1)) : PB₁.rank * PB₂.rank = PB₁'.rank * PB₂'.rank := by
  have hr := congrArg Matrix.rank hblock
  rwa [rank_conj_unitary hU, rank_smul_ne_zero hp, rank_smul_ne_zero hp', Matrix.rank_kronecker,
    Matrix.rank_kronecker, Matrix.rank_kronecker, Matrix.rank_kronecker, rank_qubitKetBra,
    rank_qubitKetBra, mul_one, mul_one] at hr

end CompactEngineCarnot

/-! ### 2. Driving Interaction Hamiltonian, Operator Norm, and Rabi Evolution -/

section DrivingHamiltonianAndRabi

/-- Mutual orthonormality of a finite family `s : Finset ι` of paired eigenstates `(u α, v α)`
supported in the `|0⟩` and `|1⟩` sectors of `(B₁ × B₂) × Fin 2`. -/
def IsOrthonormalBlockPairs {ι B₁ B₂ : Type*} [DecidableEq ι] [Fintype B₁] [Fintype B₂]
    (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) : Prop :=
  (∀ α ∈ s, ∀ β ∈ s, star (u α) ⬝ᵥ u β = if α = β then 1 else 0) ∧
    (∀ α ∈ s, ∀ β ∈ s, star (v α) ⬝ᵥ v β = if α = β then 1 else 0) ∧
    (∀ α ∈ s, ∀ b : B₁ × B₂, u α (b, 1) = 0) ∧
    (∀ α ∈ s, ∀ b : B₁ × B₂, v α (b, 0) = 0)

theorem isOrthonormalBlockPairs_def {ι B₁ B₂ : Type*} [DecidableEq ι] [Fintype B₁] [Fintype B₂]
    (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) : IsOrthonormalBlockPairs s u v =
      ((∀ α ∈ s, ∀ β ∈ s, star (u α) ⬝ᵥ u β = if α = β then 1 else 0) ∧
        (∀ α ∈ s, ∀ β ∈ s, star (v α) ⬝ᵥ v β = if α = β then 1 else 0) ∧
        (∀ α ∈ s, ∀ b : B₁ × B₂, u α (b, 1) = 0) ∧
        (∀ α ∈ s, ∀ b : B₁ × B₂, v α (b, 0) = 0)) := by rfl

@[simp, grind =] theorem isOrthonormalBlockPairs_iff {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [Fintype B₂] {s : Finset ι}
    {u v : ι → (B₁ × B₂) × Fin 2 → ℂ} : IsOrthonormalBlockPairs s u v ↔
      (∀ α ∈ s, ∀ β ∈ s, star (u α) ⬝ᵥ u β = if α = β then 1 else 0) ∧
        (∀ α ∈ s, ∀ β ∈ s, star (v α) ⬝ᵥ v β = if α = β then 1 else 0) ∧
        (∀ α ∈ s, ∀ b : B₁ × B₂, u α (b, 1) = 0) ∧
        (∀ α ∈ s, ∀ b : B₁ × B₂, v α (b, 0) = 0) := by rfl

/-- Cross-sector orthogonality `star (u α) ⬝ᵥ v β = 0`. -/
theorem IsOrthonormalBlockPairs.dotProduct_u_v {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [Fintype B₂] {s : Finset ι}
    {u v : ι → (B₁ × B₂) × Fin 2 → ℂ} (horth : IsOrthonormalBlockPairs s u v)
    {α β : ι} (hα : α ∈ s) (hβ : β ∈ s) : star (u α) ⬝ᵥ v β = 0 := by
  rw [isOrthonormalBlockPairs_iff] at horth
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, horth.2.2.1 α hα, horth.2.2.2 β hβ]

theorem IsOrthonormalBlockPairs.dotProduct_v_u {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [Fintype B₂] {s : Finset ι}
    {u v : ι → (B₁ × B₂) × Fin 2 → ℂ} (horth : IsOrthonormalBlockPairs s u v)
    {α β : ι} (hα : α ∈ s) (hβ : β ∈ s) : star (v α) ⬝ᵥ u β = 0 := by
  rw [isOrthonormalBlockPairs_iff] at horth
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, horth.2.2.2 α hα, horth.2.2.1 β hβ]

/-- Driving interaction Hamiltonian `H_in = ħ g ∑_{α ∈ s} (|v_α⟩⟨u_α| + |u_α⟩⟨v_α|)` (L236). -/
def drivingInteractionHamiltonian {ι B₁ B₂ : Type*} (ħ g : ℝ) (s : Finset ι)
    (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ :=
  (ħ * g : ℂ) •
    ∑ α ∈ s, (Matrix.vecMulVec (v α) (star (u α)) + Matrix.vecMulVec (u α) (star (v α)))

theorem drivingInteractionHamiltonian_def {ι B₁ B₂ : Type*} (ħ g : ℝ) (s : Finset ι)
    (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) : drivingInteractionHamiltonian ħ g s u v = (ħ * g : ℂ) •
      ∑ α ∈ s, (Matrix.vecMulVec (v α) (star (u α)) + Matrix.vecMulVec (u α) (star (v α))) := by
  rfl

@[simp, grind =] theorem drivingInteractionHamiltonian_apply {ι B₁ B₂ : Type*} (ħ g : ℝ)
    (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) (x y : (B₁ × B₂) × Fin 2) :
    drivingInteractionHamiltonian ħ g s u v x y =
      (ħ * g : ℂ) * ∑ α ∈ s, (v α x * star (u α y) + u α x * star (v α y)) := by
  rw [drivingInteractionHamiltonian_def]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Time-evolution unitary `U(t) = exp((-i t / ħ) H_in)`. -/
def drivingUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (H_in : Matrix n n ℂ) (ħ t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (((-Complex.I * t / ħ) : ℂ) • H_in)

theorem drivingUnitary_def {n : Type*} [Fintype n] [DecidableEq n] (H_in : Matrix n n ℂ)
    (ħ t : ℝ) : drivingUnitary H_in ħ t = NormedSpace.exp (((-Complex.I * t / ħ) : ℂ) • H_in) :=
  by rfl

@[simp, grind =] theorem drivingUnitary_zero_right {n : Type*} [Fintype n] [DecidableEq n]
    (H_in : Matrix n n ℂ) (ħ : ℝ) : drivingUnitary H_in ħ 0 = 1 := by simp [drivingUnitary_def]

/-- Minimum cycle completion time `τ = π / (2 g)`. -/
def engineCycleTime (g : ℝ) : ℝ := Real.pi / (2 * g)
theorem engineCycleTime_def (g : ℝ) : engineCycleTime g = Real.pi / (2 * g) := by rfl
@[simp, grind =] theorem engineCycleTime_apply (g : ℝ) :
    engineCycleTime g = Real.pi / (2 * g) := by rfl

/-- Quantum-speed-limit maximum power `P_max = 2 g W_ext / π` (Eq. (12)). -/
def engineMaxPower (g W_ext : ℝ) : ℝ := 2 * g * W_ext / Real.pi
theorem engineMaxPower_def (g W_ext : ℝ) :
    engineMaxPower g W_ext = 2 * g * W_ext / Real.pi := by rfl
@[simp, grind =] theorem engineMaxPower_apply (g W_ext : ℝ) :
    engineMaxPower g W_ext = 2 * g * W_ext / Real.pi := by rfl

/-- Dividing extracted work `W_ext` by `engineCycleTime g` equals `engineMaxPower g W_ext`. -/
theorem work_div_engineCycleTime {g : ℝ} (hg : g ≠ 0) (W_ext : ℝ) :
    W_ext / engineCycleTime g = engineMaxPower g W_ext := by
  rw [engineCycleTime_def, engineMaxPower_def]; field_simp [hg, Real.pi_ne_zero]

/-- The driving interaction Hamiltonian `H_in` is Hermitian. -/
theorem isHermitian_drivingInteractionHamiltonian {ι B₁ B₂ : Type*} (ħ g : ℝ) (s : Finset ι)
    (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) : (drivingInteractionHamiltonian ħ g s u v).IsHermitian := by
  ext x y; simp only [Matrix.conjTranspose_apply, drivingInteractionHamiltonian_apply, star_mul',
    star_sum, Complex.star_def, Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]; ring

private lemma commute_vecMulVec_star_of_eigenpair {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {w z : n → ℂ} {E : ℝ}
    (hw : H *ᵥ w = (E : ℂ) • w) (hz : H *ᵥ z = (E : ℂ) • z) :
    Commute (Matrix.vecMulVec w (star z)) H := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hz' : ∑ k : n, H j k * z k = (E : ℂ) * z j := by
    simpa [Matrix.mulVec_apply_eq_sum] using congr_fun hz j
  have hw' : ∑ k : n, H i k * w k = (E : ℂ) * w i := by
    simpa [Matrix.mulVec_apply_eq_sum] using congr_fun hw i
  have hkj : ∀ k : n, H k j = star (H j k) := fun k ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun₂ hH.eq k j).symm
  have h1 : ∑ k : n, Matrix.vecMulVec w (star z) i k * H k j =
      w i * star (∑ k : n, H j k * z k) := by
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hkj k, star_mul']; ring
  have h2 : ∑ k : n, H i k * Matrix.vecMulVec w (star z) k j =
      (∑ k : n, H i k * w k) * star (z j) := by
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, hz', star_mul', Complex.star_def, Complex.conj_ofReal, h2, hw', Complex.star_def]; ring

private lemma commute_drivingInteractionHamiltonian_of_eigenpair {ι B₁ B₂ : Type*}
    [Fintype B₁] [Fintype B₂] (ħ g : ℝ) (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ)
    {H : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ} (hH : H.IsHermitian) {E : ι → ℝ}
    (hu : ∀ α ∈ s, H *ᵥ u α = (E α : ℂ) • u α) (hv : ∀ α ∈ s, H *ᵥ v α = (E α : ℂ) • v α) :
    Commute (drivingInteractionHamiltonian ħ g s u v) H := by
  rw [drivingInteractionHamiltonian_def]
  exact Commute.smul_left (Commute.sum_left s _ H fun α hα ↦
    (commute_vecMulVec_star_of_eigenpair hH (hv α hα) (hu α hα)).add_left
      (commute_vecMulVec_star_of_eigenpair hH (hu α hα) (hv α hα))) _

/-- `drivingInteractionHamiltonian` commutes with `compactTotalHamiltonian` whenever paired
eigenstates `(u α, v α)` are degenerate for `compactTotalHamiltonian`. -/
theorem commute_drivingInteractionHamiltonian_total {ι B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian)
    (a₀ a₁ ħ g : ℝ) (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) {E_tot : ι → ℝ}
    (hu : ∀ α ∈ s, compactTotalHamiltonian HB₁ HB₂ a₀ a₁ *ᵥ u α = (E_tot α : ℂ) • u α)
    (hv : ∀ α ∈ s, compactTotalHamiltonian HB₁ HB₂ a₀ a₁ *ᵥ v α = (E_tot α : ℂ) • v α) :
    Commute (drivingInteractionHamiltonian ħ g s u v) (compactTotalHamiltonian HB₁ HB₂ a₀ a₁) :=
  commute_drivingInteractionHamiltonian_of_eigenpair ħ g s u v
    (isHermitian_compactTotalHamiltonian hHB₁ hHB₂ a₀ a₁) hu hv

/-- `drivingInteractionHamiltonian` commutes with `compactBathWeightedHamiltonian` whenever
paired eigenstates `(u α, v α)` are degenerate for `compactBathWeightedHamiltonian`. -/
theorem commute_drivingInteractionHamiltonian_weighted {ι B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian)
    (β₁ β₂ ħ g : ℝ) (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) {K_tot : ι → ℝ}
    (hu : ∀ α ∈ s, compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂ *ᵥ u α = (K_tot α : ℂ) • u α)
    (hv : ∀ α ∈ s, compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂ *ᵥ v α = (K_tot α : ℂ) • v α) :
    Commute (drivingInteractionHamiltonian ħ g s u v)
      (compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂) :=
  commute_drivingInteractionHamiltonian_of_eigenpair ħ g s u v
    (isHermitian_compactBathWeightedHamiltonian hHB₁ hHB₂ β₁ β₂) hu hv

/-- For any Hermitian generator `H_in`, `drivingUnitary H_in ħ t` lies in `Matrix.unitaryGroup`. -/
theorem drivingUnitary_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H_in : Matrix n n ℂ} (hH : H_in.IsHermitian) (ħ t : ℝ) :
    drivingUnitary H_in ħ t ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, drivingUnitary_def,
    ← Matrix.exp_conjTranspose]
  have hskew : (((-Complex.I * t / ħ) : ℂ) • H_in)ᴴ = -((-Complex.I * t / ħ : ℂ) • H_in) := by
    rw [Matrix.conjTranspose_smul, hH.eq,
      show star (-Complex.I * (t : ℂ) / (ħ : ℂ)) = -(-Complex.I * (t : ℂ) / (ħ : ℂ)) by
        simp [div_eq_mul_inv], neg_smul]
  rw [hskew, Matrix.exp_neg_mul_exp]

/-- If `H_in` commutes with `H`, then `drivingUnitary H_in ħ t` also commutes with `H`. -/
theorem commute_drivingUnitary_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {H_in H : Matrix n n ℂ} (hcomm : Commute H_in H) (ħ t : ℝ) :
    Commute (drivingUnitary H_in ħ t) H := by
  rw [drivingUnitary_def]; exact (hcomm.smul_left _).exp_left

/-- `drivingUnitary` generated by `drivingInteractionHamiltonian` conserves
`compactTotalHamiltonian` on degenerate eigenpairs. -/
theorem commute_drivingUnitary_total {ι B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian)
    (a₀ a₁ ħ g t : ℝ) (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) {E_tot : ι → ℝ}
    (hu : ∀ α ∈ s, compactTotalHamiltonian HB₁ HB₂ a₀ a₁ *ᵥ u α = (E_tot α : ℂ) • u α)
    (hv : ∀ α ∈ s, compactTotalHamiltonian HB₁ HB₂ a₀ a₁ *ᵥ v α = (E_tot α : ℂ) • v α) :
    Commute (drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ t)
      (compactTotalHamiltonian HB₁ HB₂ a₀ a₁) :=
  commute_drivingUnitary_of_commute
    (commute_drivingInteractionHamiltonian_total hHB₁ hHB₂ a₀ a₁ ħ g s u v hu hv) ħ t

/-- `drivingUnitary` generated by `drivingInteractionHamiltonian` conserves
`compactBathWeightedHamiltonian` on degenerate eigenpairs. -/
theorem commute_drivingUnitary_weighted {ι B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian)
    (β₁ β₂ ħ g t : ℝ) (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) {K_tot : ι → ℝ}
    (hu : ∀ α ∈ s, compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂ *ᵥ u α = (K_tot α : ℂ) • u α)
    (hv : ∀ α ∈ s, compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂ *ᵥ v α = (K_tot α : ℂ) • v α) :
    Commute (drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ t)
      (compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂) :=
  commute_drivingUnitary_of_commute
    (commute_drivingInteractionHamiltonian_weighted hHB₁ hHB₂ β₁ β₂ ħ g s u v hu hv) ħ t

private lemma driving_mulVec_gen {ι B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (ħ g : ℝ) (s : Finset ι) (u v : ι → (B₁ × B₂) × Fin 2 → ℂ) (w : (B₁ × B₂) × Fin 2 → ℂ) :
    drivingInteractionHamiltonian ħ g s u v *ᵥ w =
      (ħ * g : ℂ) • ∑ α ∈ s, ((star (u α) ⬝ᵥ w) • v α + (star (v α) ⬝ᵥ w) • u α) := by
  rw [drivingInteractionHamiltonian_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]; simp

theorem drivingInteractionHamiltonian_mulVec_u {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [Fintype B₂]
    (ħ g : ℝ) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) :
    drivingInteractionHamiltonian ħ g s u v *ᵥ u α = (ħ * g : ℂ) • v α := by
  classical
  rw [driving_mulVec_gen, Finset.sum_eq_single α]
  · rw [horth.1 α hα α hα, horth.dotProduct_v_u hα hα]; simp
  · intro β hβ hβα; rw [horth.1 β hβ α hα, horth.dotProduct_v_u hβ hα]; simp [hβα]
  · intro hα'; exact False.elim (hα' hα)

theorem drivingInteractionHamiltonian_mulVec_v {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [Fintype B₂]
    (ħ g : ℝ) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) :
    drivingInteractionHamiltonian ħ g s u v *ᵥ v α = (ħ * g : ℂ) • u α := by
  classical
  rw [driving_mulVec_gen, Finset.sum_eq_single α]
  · rw [horth.dotProduct_u_v hα hα, horth.2.1 α hα α hα]; simp
  · intro β hβ hβα; rw [horth.dotProduct_u_v hβ hα, horth.2.1 β hβ α hα]; simp [hβα]
  · intro hα'; exact False.elim (hα' hα)

private lemma inner_toLp_eq_dotProduct {n : Type*} [Fintype n] (w z : n → ℂ) :
    ⟪WithLp.toLp 2 w, WithLp.toLp 2 z⟫_ℂ = star w ⬝ᵥ z := by
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

private lemma norm_toLp_eq_one_of_dotProduct {n : Type*} [Fintype n] {w : n → ℂ}
    (hw : star w ⬝ᵥ w = 1) : ‖WithLp.toLp 2 w‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 w)
    rw [inner_toLp_eq_dotProduct, hw, RCLike.one_re] at h; exact h.symm
  nlinarith [norm_nonneg (WithLp.toLp 2 w)]

/-- Operator-norm upper bound `‖Matrix.toEuclideanCLM H_in‖ ≤ |ħ * g|`. -/
theorem norm_toEuclideanCLM_drivingInteractionHamiltonian_le {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (ħ g : ℝ) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingInteractionHamiltonian ħ g s u v)‖ ≤ |ħ * g| := by
  let M := drivingInteractionHamiltonian 1 1 s u v
  have hscale : drivingInteractionHamiltonian ħ g s u v = (ħ * g : ℂ) • M := by
    simp [M, drivingInteractionHamiltonian_def]
  rw [hscale, map_smul, norm_smul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
  suffices hM : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ 1 by nlinarith [abs_nonneg (ħ * g)]
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  have hT_symm : ∀ a b, ⟪T a, b⟫_ℂ = ⟪a, T b⟫_ℂ := fun a b ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      (isHermitian_drivingInteractionHamiltonian 1 1 s u v).eq]
  have hM_cube : ∀ w : (B₁ × B₂) × Fin 2 → ℂ, M *ᵥ (M *ᵥ (M *ᵥ w)) = M *ᵥ w := fun w ↦ by
    have h1 : M *ᵥ w = ∑ α ∈ s, ((star (u α) ⬝ᵥ w) • v α + (star (v α) ⬝ᵥ w) • u α) := by
      simpa [M] using driving_mulVec_gen 1 1 s u v w
    have h2 : M *ᵥ (M *ᵥ w) = ∑ α ∈ s, ((star (u α) ⬝ᵥ w) • u α + (star (v α) ⬝ᵥ w) • v α) := by
      rw [h1, Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        drivingInteractionHamiltonian_mulVec_v 1 1 horth hα,
        drivingInteractionHamiltonian_mulVec_u 1 1 horth hα]
      simp
    rw [h2, Matrix.mulVec_sum, h1]; refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      drivingInteractionHamiltonian_mulVec_u 1 1 horth hα,
      drivingInteractionHamiltonian_mulVec_v 1 1 horth hα]
    simp
  have hT_cube : ∀ a, T (T (T a)) = T a := fun a ↦ by
    ext x; exact congr_fun (by simpa [T] using hM_cube a.ofLp) x
  refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun a ↦ ?_; rw [one_mul]
  have hre : ∀ y : EuclideanSpace ℂ ((B₁ × B₂) × Fin 2), (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 :=
    fun y ↦ by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) y
  have hTT_norm : ‖T (T a)‖ = ‖T a‖ := by
    have hsq : ‖T (T a)‖ ^ 2 = ‖T a‖ ^ 2 := by
      rw [← hre (T (T a)), hT_symm (T a) (T (T a)), hT_cube a, hre (T a)]
    nlinarith [norm_nonneg (T (T a)), norm_nonneg (T a)]
  have hcs : ‖T a‖ ^ 2 ≤ ‖a‖ * ‖T a‖ := calc ‖T a‖ ^ 2
      = (⟪T a, T a⟫_ℂ).re := (hre (T a)).symm
    _ = (⟪a, T (T a)⟫_ℂ).re := by rw [hT_symm a (T a)]
    _ ≤ ‖⟪a, T (T a)⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖a‖ * ‖T (T a)‖ := norm_inner_le_norm a (T (T a))
    _ = ‖a‖ * ‖T a‖ := by rw [hTT_norm]
  by_cases h0 : ‖T a‖ = 0
  · linarith [norm_nonneg a]
  · have hpos : 0 < ‖T a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); nlinarith

/-- **Exact Operator Norm of `drivingInteractionHamiltonian`**: `‖toEuclideanCLM H_in‖ = ħ * g`
when `s.Nonempty`, `0 ≤ ħ`, `0 ≤ g`. -/
theorem norm_toEuclideanCLM_drivingInteractionHamiltonian {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {ħ g : ℝ} (hħ : 0 ≤ ħ) (hg : 0 ≤ g) {s : Finset ι} (hs : s.Nonempty)
    {u v : ι → (B₁ × B₂) × Fin 2 → ℂ} (horth : IsOrthonormalBlockPairs s u v) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingInteractionHamiltonian ħ g s u v)‖ = ħ * g := by
  refine le_antisymm (by simpa [abs_of_nonneg (mul_nonneg hħ hg)] using
    norm_toEuclideanCLM_drivingInteractionHamiltonian_le ħ g horth) ?_
  obtain ⟨α, hα⟩ := hs
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingInteractionHamiltonian ħ g s u v)
  have hu1 : ‖WithLp.toLp 2 (u α)‖ = 1 :=
    norm_toLp_eq_one_of_dotProduct (by simpa using horth.1 α hα α hα)
  have hv1 : ‖WithLp.toLp 2 (v α)‖ = 1 :=
    norm_toLp_eq_one_of_dotProduct (by simpa using horth.2.1 α hα α hα)
  have hTu : T (WithLp.toLp 2 (u α)) = (ħ * g : ℂ) • WithLp.toLp 2 (v α) := by
    rw [show T = Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingInteractionHamiltonian ħ g s u v) from rfl,
      Matrix.toEuclideanCLM_toLp, drivingInteractionHamiltonian_mulVec_u ħ g horth hα]; rfl
  have hnorm_Tu : ‖T (WithLp.toLp 2 (u α))‖ = ħ * g := by
    rw [hTu, norm_smul, hv1, mul_one, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hħ, abs_of_nonneg hg]
  have hle := T.le_opNorm (WithLp.toLp 2 (u α)); rwa [hnorm_Tu, hu1, mul_one] at hle

/-- Time-derivative of `t ↦ toEuclideanCLM (drivingUnitary H_in ħ t) ψ₀`. -/
theorem hasDerivAt_drivingUnitary_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (H_in : Matrix n n ℂ) {ħ : ℝ} (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingUnitary H_in ħ s) ψ₀)
      (((-Complex.I / ħ) : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) H_in
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingUnitary H_in ħ t) ψ₀)) t := by
  let A : Matrix n n ℂ := ((-Complex.I / ħ) : ℂ) • H_in
  have hexp_eq : ∀ s : ℝ, drivingUnitary H_in ħ s = NormedSpace.exp (s • A) := fun s ↦ by
    rw [drivingUnitary_def]; congr 1; ext i j; simp [A, Complex.real_smul]; ring
  let evalMap : Matrix n n ℂ →ₗ[ℝ] EuclideanSpace ℂ n :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ₀
      map_add' := fun M₁ M₂ ↦ by simp
      map_smul' := fun c M ↦ by
        ext i
        simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.smul_apply, Complex.real_smul,
          PiLp.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _ }
  have he : HasDerivAt (fun s : ℝ ↦ evalMap (NormedSpace.exp (s • A)))
      (evalMap (A * NormedSpace.exp (t • A))) t := by
    open scoped Matrix.Norms.Operator in
    exact evalMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' A t)
  have hfun : (fun s : ℝ ↦ evalMap (NormedSpace.exp (s • A))) =
      fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingUnitary H_in ħ s) ψ₀ := by
    funext s; simp [evalMap, hexp_eq s]
  have hval : evalMap (A * NormedSpace.exp (t • A)) = ((-Complex.I / ħ) : ℂ) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) H_in
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingUnitary H_in ħ t) ψ₀) := by
    ext i
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, ← hexp_eq t,
      Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, A, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [hfun, hval] at he

/-- **Closed-Form Vector Evolution Eq. (11)**: for `ħ ≠ 0` and `α ∈ s`, `drivingUnitary H_in ħ t`
evolves `u α` to `(Real.cos (g * t) : ℂ) • u α - (Complex.I * Real.sin (g * t)) • v α`. -/
theorem drivingUnitary_mulVec_eq_rabi {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {ħ : ℝ} (hħ : ħ ≠ 0) (g : ℝ) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) (t : ℝ) :
    drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ t *ᵥ u α =
      (Real.cos (g * t) : ℂ) • u α - (Complex.I * (Real.sin (g * t) : ℂ)) • v α := by
  let H_in := drivingInteractionHamiltonian ħ g s u v
  let X : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ := ((-Complex.I * t / ħ) : ℂ) • H_in
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hXu : X *ᵥ u α = (-Complex.I * (g * t : ℝ)) • v α := by
    rw [Matrix.smul_mulVec, drivingInteractionHamiltonian_mulVec_u ħ g horth hα, smul_smul]
    congr 1; push_cast; field_simp [hħC]
  have hXv : X *ᵥ v α = (-Complex.I * (g * t : ℝ)) • u α := by
    rw [Matrix.smul_mulVec, drivingInteractionHamiltonian_mulVec_v ħ g horth hα, smul_smul]
    congr 1; push_cast; field_simp [hħC]
  have hpow : ∀ k : ℕ, (X ^ (2 * k)) *ᵥ u α = ((-1 : ℂ) ^ k * ((g * t : ℝ) : ℂ) ^ (2 * k)) • u α ∧
      (X ^ (2 * k + 1)) *ᵥ u α =
        ((-Complex.I) * ((-1 : ℂ) ^ k * ((g * t : ℝ) : ℂ) ^ (2 * k + 1))) • v α := by
    intro k; induction k with
    | zero => exact ⟨by simp, by simpa using hXu⟩
    | succ k ih =>
      have h2 : (X ^ (2 * (k + 1))) *ᵥ u α =
          ((-1 : ℂ) ^ (k + 1) * ((g * t : ℝ) : ℂ) ^ (2 * (k + 1))) • u α := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ', ← Matrix.mulVec_mulVec, ih.2,
          Matrix.mulVec_smul, hXv, smul_smul]; congr 1
        calc (-Complex.I) * ((-1 : ℂ) ^ k * ((g * t : ℝ) : ℂ) ^ (2 * k + 1)) *
              (-Complex.I * ((g * t : ℝ) : ℂ))
            = (Complex.I ^ 2) * (-1 : ℂ) ^ k * ((g * t : ℝ) : ℂ) ^ (2 * k + 2) := by ring
          _ = (-1 : ℂ) ^ (k + 1) * ((g * t : ℝ) : ℂ) ^ (2 * (k + 1)) := by
              rw [Complex.I_sq, pow_succ']; ring
      refine ⟨h2, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, hXu, smul_smul]; congr 1; ring
  ext x
  open scoped Matrix.Norms.Operator in
  have hexp_sum : HasSum (fun n : ℕ ↦ ((n.factorial⁻¹ : ℚ) : ℂ) • ((X ^ n) *ᵥ u α) x)
      ((NormedSpace.exp X *ᵥ u α) x) := by
    have hsum := hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
      (Matrix.exp_series_hasSum_exp_apply (R := ℂ) X x j).mul_right (u α j)
    rw [show (∑ j : (B₁ × B₂) × Fin 2, NormedSpace.exp X x j * u α j) =
        (NormedSpace.exp X *ᵥ u α) x by rfl] at hsum
    convert hsum using 1; ext n
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.smul_def, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let f : ℕ → ℂ := fun n ↦ ((n.factorial⁻¹ : ℚ) : ℂ) • ((X ^ n) *ᵥ u α) x
  let fe : ℕ → ℂ := fun n ↦ if Even n then f n else 0
  let fo : ℕ → ℂ := fun n ↦ if Even n then 0 else f n
  have hfe : HasSum fe ((Real.cos (g * t) : ℂ) * u α x) := by
    rw [← Function.Injective.hasSum_iff (fun a b (h : 2 * a = 2 * b) ↦ by omega)]
    · convert (Complex.ofRealCLM.hasSum (Real.hasSum_cos (g * t))).mul_right (u α x) using 1
      · ext k; simp only [Function.comp_def, fe, f, even_two_mul, ↓reduceIte, (hpow k).1,
          Pi.smul_apply, smul_eq_mul, Rat.cast_inv, Rat.cast_natCast, Complex.ofRealCLM_apply]
        push_cast; ring
      · simp
    · intro n hn; have hne : ¬ Even n := fun ⟨k, hk⟩ ↦ hn ⟨k, by dsimp; omega⟩; simp [fe, hne]
  have hfo : HasSum fo ((-Complex.I * (Real.sin (g * t) : ℂ)) * v α x) := by
    rw [← Function.Injective.hasSum_iff (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)]
    · convert ((Complex.ofRealCLM.hasSum (Real.hasSum_sin (g * t))).mul_left
        (-Complex.I)).mul_right (v α x) using 1
      · ext k; have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
        simp only [Function.comp_def, fo, f, hodd, ↓reduceIte, (hpow k).2, Pi.smul_apply,
          smul_eq_mul, Rat.cast_inv, Rat.cast_natCast, Complex.ofRealCLM_apply]
        push_cast; ring
      · simp
    · intro n hn; by_cases h : Even n
      · simp [fo, h]
      · exfalso; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact h (even_two_mul k)
        · exact hn ⟨k, by ring⟩
  have hcomb : HasSum f ((Real.cos (g * t) : ℂ) * u α x +
      (-Complex.I * (Real.sin (g * t) : ℂ)) * v α x) := by
    convert hfe.add hfo using 1; ext n; by_cases h : Even n <;> simp [fe, fo, h]
  simpa [drivingUnitary_def, X, H_in, sub_eq_add_neg, neg_mul] using hexp_sum.unique hcomb

/-- Closed-form evolution on `EuclideanSpace` matching `QuantumInformation.rabiGeodesic`. -/
theorem drivingUnitary_toEuclideanCLM_eq_rabiGeodesic {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {ħ : ℝ} (hħ : ħ ≠ 0) (g : ℝ) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ)
        (drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ t) (WithLp.toLp 2 (u α)) =
      QuantumInformation.rabiGeodesic (WithLp.toLp 2 (u α)) (WithLp.toLp 2 (v α)) g t := by
  rw [Matrix.toEuclideanCLM_toLp, drivingUnitary_mulVec_eq_rabi hħ g horth hα t]
  ext x; simp [QuantumInformation.rabiGeodesic_def]

/-- At `τ = engineCycleTime g`, `drivingUnitary H_in ħ τ *ᵥ u α = (-Complex.I) • v α`. -/
theorem drivingUnitary_at_engineCycleTime_mulVec {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {ħ g : ℝ} (hħ : ħ ≠ 0) (hg : g ≠ 0) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) :
    drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ (engineCycleTime g) *ᵥ u α =
      (-Complex.I) • v α := by
  rw [drivingUnitary_mulVec_eq_rabi hħ g horth hα (engineCycleTime g), engineCycleTime_def,
    show g * (Real.pi / (2 * g)) = Real.pi / 2 by field_simp [hg],
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext x; simp

/-- At `τ = engineCycleTime g`, `|u_α⟩⟨u_α|` evolves to `|v_α⟩⟨v_α|`. -/
theorem drivingUnitary_at_engineCycleTime_conj_vecMulVec {ι B₁ B₂ : Type*}
    [DecidableEq ι] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {ħ g : ℝ} (hħ : ħ ≠ 0) (hg : g ≠ 0) {s : Finset ι} {u v : ι → (B₁ × B₂) × Fin 2 → ℂ}
    (horth : IsOrthonormalBlockPairs s u v) {α : ι} (hα : α ∈ s) :
    drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ (engineCycleTime g) *
        Matrix.vecMulVec (u α) (star (u α)) *
        (drivingUnitary (drivingInteractionHamiltonian ħ g s u v) ħ (engineCycleTime g))ᴴ =
      Matrix.vecMulVec (v α) (star (v α)) := by
  rw [Matrix.mul_assoc, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star,
    Matrix.mul_vecMulVec, drivingUnitary_at_engineCycleTime_mulVec hħ hg horth hα]
  ext x y; simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  rw [show (-Complex.I * v α x) * (Complex.I * (starRingEnd ℂ) (v α y)) =
    (-(Complex.I ^ 2)) * (v α x * (starRingEnd ℂ) (v α y)) by ring, Complex.I_sq]; ring

end DrivingHamiltonianAndRabi

end

end Papers.arxiv_2106_01193
