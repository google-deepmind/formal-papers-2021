module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Pázman, Markus Hainy, Werner G.
   Müller, "A convex approach to optimum design of experiments with correlated observations",
   arXiv:2103.02989, https://arxiv.org/abs/2103.02989. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02989.Concavity
public import Papers.arxiv_2103_02989.SensitivityExchange

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.MinkowskiDeterminant

/-!
# Cutting-Plane Linear Programming and Positive Optimality Criteria

This module formalizes the globally nonnegative D- and A-optimality criteria, the coordinate
partial derivatives and first-order concave Taylor envelope of virtual-noise design criteria on
`Ξ_+` and `Ξ^ε`, Kelley's cutting-plane linear programming algorithm with its stopping guarantees,
and convergence of the `ε`-restricted optimal values as `ε → 0⁺`, following Pázman, Hainy, and
Müller (`arXiv:2103.02989v3`, Section 2.4, Section 3, and Appendix A.6):

1. **Global positive optimality criteria (`dRootCriterion` and `invTraceInvCriterion`)**: defines
   the normalized determinant root criterion `dRootCriterion M = (max M.det 0) ^ (card P)⁻¹` and
   the reciprocal-trace A-optimality criterion
   `invTraceInvCriterion M = if IsUnit M ∧ 0 < (M⁻¹).trace then ((M⁻¹).trace)⁻¹ else 0`; proves
   nonnegativity, strict positivity on positive-definite matrices, vanishing on singular matrices,
   concavity and continuity on `{M | M.PosSemidef}`, Fréchet differentiability, and exact
   trace-paired matrix gradients.
2. **Coordinate partial derivatives and linear Taylor concave envelope**: defines the single-entry
   coordinate weight matrix `coordDiagMatrix` (`Γ(μ⁻²(x̄))`), the partial derivative matrix
   `partialInfoMatrix` (`∂M(μ)/∂μ(x̄)`), and the first-order Taylor model `linearTaylorApprox`
   together with its slope `taylorSlope` (`b_x(μ)`) and intercept `taylorIntercept` (`a(μ)`);
   establishes Fréchet and coordinate derivatives of `infoMatrix` and `Φ ∘ infoMatrix` on
   `posDesignSet X n`, the explicit D-optimality Taylor formula, concave overestimation on
   `designPolytope X n`, and exact minimum-envelope recovery on `epsDesignPolytope X n ε`.
3. **Kelley's cutting-plane LP algorithm and `ε → 0⁺` convergence**: characterizes nonemptiness of
   `epsDesignPolytope X n ε`, defines the finite-cut piecewise-linear upper model
   `cuttingPlaneModel`, proves continuity, concavity, maximizer existence, epigraph linear-program
   equivalence, cut-set antitonicity, upper/lower sandwich bounds, iterative lower-bound updates,
   absolute and relative stopping optimality guarantees, and right-hand limit convergence of the
   optimal value on `epsDesignPolytope X n ε` to `designPolytope X n` as `ε → 0⁺`.

## Main declarations

- `Papers.«arxiv-2103.02989».dRootCriterion`,
  `Papers.«arxiv-2103.02989».dRootCriterion_of_posSemidef`,
  `Papers.«arxiv-2103.02989».dRootCriterion_pos`,
  `Papers.«arxiv-2103.02989».dRootCriterion_of_not_isUnit`,
  `Papers.«arxiv-2103.02989».continuous_dRootCriterion`,
  `Papers.«arxiv-2103.02989».concaveOn_dRootCriterion`,
  `Papers.«arxiv-2103.02989».hasFDerivAt_dRootCriterion_of_det_pos`,
  `Papers.«arxiv-2103.02989».differentiableAt_dRootCriterion`,
  `Papers.«arxiv-2103.02989».matrixGrad_dRootCriterion`.
- `Papers.«arxiv-2103.02989».invTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».invTraceInvCriterion_of_posDef`,
  `Papers.«arxiv-2103.02989».invTraceInvCriterion_pos`,
  `Papers.«arxiv-2103.02989».invTraceInvCriterion_of_not_isUnit`,
  `Papers.«arxiv-2103.02989».concaveOn_invTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».hasFDerivAt_invTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».differentiableAt_invTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».matrixGrad_invTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».continuousOn_invTraceInvCriterion`.
- `Papers.«arxiv-2103.02989».coordDiagMatrix`, `Papers.«arxiv-2103.02989».partialInfoMatrix`,
  `Papers.«arxiv-2103.02989».hasFDerivAt_infoMatrix_of_mem_posDesignSet`,
  `Papers.«arxiv-2103.02989».hasDerivAt_infoMatrix_update`,
  `Papers.«arxiv-2103.02989».hasFDerivAt_comp_infoMatrix_of_mem_posDesignSet`,
  `Papers.«arxiv-2103.02989».hasDerivAt_comp_infoMatrix_update`.
- `Papers.«arxiv-2103.02989».linearTaylorApprox`, `Papers.«arxiv-2103.02989».taylorSlope`,
  `Papers.«arxiv-2103.02989».taylorIntercept`,
  `Papers.«arxiv-2103.02989».linearTaylorApprox_eq_intercept_add_sum`,
  `Papers.«arxiv-2103.02989».linearTaylorApprox_dRootCriterion`,
  `Papers.«arxiv-2103.02989».comp_infoMatrix_le_linearTaylorApprox`,
  `Papers.«arxiv-2103.02989».isLeast_linearTaylorApprox_on_epsDesignPolytope`,
  `Papers.«arxiv-2103.02989».comp_infoMatrix_eq_sInf_linearTaylorApprox`.
- `Papers.«arxiv-2103.02989».nonempty_epsDesignPolytope_iff`,
  `Papers.«arxiv-2103.02989».cuttingPlaneModel`,
  `Papers.«arxiv-2103.02989».exists_isMaxOn_cuttingPlaneModel`,
  `Papers.«arxiv-2103.02989».isMaxOn_epigraph_cuttingPlaneModel`,
  `Papers.«arxiv-2103.02989».comp_infoMatrix_le_cuttingPlaneModel`,
  `Papers.«arxiv-2103.02989».sup_cuts_le_sSup_epsDesignPolytope`,
  `Papers.«arxiv-2103.02989».sSup_epsDesignPolytope_le_sSup_cuttingPlaneModel`,
  `Papers.«arxiv-2103.02989».sup_insert_comp_infoMatrix`,
  `Papers.«arxiv-2103.02989».sSup_epsDesignPolytope_sub_lt_of_gap_lt`,
  `Papers.«arxiv-2103.02989».exists_mem_cuts_sSup_sub_lt_of_gap_lt`,
  `Papers.«arxiv-2103.02989».sSup_epsDesignPolytope_sub_le_of_rel_gap_le`,
  `Papers.«arxiv-2103.02989».tendsto_sSup_epsDesignPolytope_nhdsGT`.

## Source correspondence

Corresponds to `phm.tex` (`arXiv:2103.02989v3`):
- Section 2.1 (line 164), Section 2.4 (lines 362–366), and Appendix A.6, Example 4
  (lines 1400–1404): `dRootCriterion`, `concaveOn_dRootCriterion`, `matrixGrad_dRootCriterion`,
  `invTraceInvCriterion`, `concaveOn_invTraceInvCriterion`, `matrixGrad_invTraceInvCriterion`,
  `continuousOn_invTraceInvCriterion`.
- Section 2.4 (`\label{subsec:design_algorithm}`, `\label{linear_Taylor_formula}`,
  `\label{linear_Taylor_formula_min}`, `\label{deltaM}`, `\label{H}`, lines 327–411):
  `coordDiagMatrix`, `partialInfoMatrix`, `hasDerivAt_infoMatrix_update`,
  `hasDerivAt_comp_infoMatrix_update`, `linearTaylorApprox`, `taylorIntercept`, `taylorSlope`,
  `linearTaylorApprox_dRootCriterion`, `comp_infoMatrix_le_linearTaylorApprox`,
  `comp_infoMatrix_eq_sInf_linearTaylorApprox`.
- Section 2.4 (lines 320–326, 413–466) and Section 3 (lines 557–562):
  `nonempty_epsDesignPolytope_iff`, `cuttingPlaneModel`, `isMaxOn_epigraph_cuttingPlaneModel`,
  `sup_cuts_le_sSup_epsDesignPolytope`, `sSup_epsDesignPolytope_le_sSup_cuttingPlaneModel`,
  `sup_insert_comp_infoMatrix`, `sSup_epsDesignPolytope_sub_lt_of_gap_lt`,
  `exists_mem_cuts_sSup_sub_lt_of_gap_lt`, `sSup_epsDesignPolytope_sub_le_of_rel_gap_le`,
  `tendsto_sSup_epsDesignPolytope_nhdsGT`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02989

open Filter Set Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### 1. Global Positive Optimality Criteria (`dRootCriterion` and `invTraceInvCriterion`) -/

section GlobalPositiveCriteria

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Globally nonnegative normalized D-optimality criterion
`Φ(M) = (max M.det 0) ^ (Fintype.card P)⁻¹`, extending `(M.det) ^ (1 / p)` from positive
semidefinite matrices to all `P × P` real matrices by clamping negative determinants to `0`. -/
def dRootCriterion (M : Matrix P P ℝ) : ℝ :=
  (max M.det 0) ^ (Fintype.card P : ℝ)⁻¹

theorem dRootCriterion_def (M : Matrix P P ℝ) :
    dRootCriterion M = (max M.det 0) ^ (Fintype.card P : ℝ)⁻¹ := by rfl

/-- `dRootCriterion M` is nonnegative for every matrix `M`. -/
theorem dRootCriterion_nonneg (M : Matrix P P ℝ) : 0 ≤ dRootCriterion M := by
  rw [dRootCriterion_def]
  exact Real.rpow_nonneg (le_max_right _ _) _

/-- On positive semidefinite matrices, `dRootCriterion M = M.det ^ (Fintype.card P)⁻¹`. -/
theorem dRootCriterion_of_posSemidef {M : Matrix P P ℝ} (hM : M.PosSemidef) :
    dRootCriterion M = M.det ^ (Fintype.card P : ℝ)⁻¹ := by
  rw [dRootCriterion_def, max_eq_left hM.det_nonneg]

/-- On positive-definite matrices, `dRootCriterion M` is strictly positive. -/
theorem dRootCriterion_pos {M : Matrix P P ℝ} (hM : M.PosDef) : 0 < dRootCriterion M := by
  rw [dRootCriterion_def, max_eq_left hM.det_pos.le]
  exact Real.rpow_pos_of_pos hM.det_pos _

/-- On a nonempty parameter index type `P`, `dRootCriterion M` vanishes whenever `M` is singular
(`¬ IsUnit M`). -/
theorem dRootCriterion_of_not_isUnit [Nonempty P] {M : Matrix P P ℝ} (hM : ¬ IsUnit M) :
    dRootCriterion M = 0 := by
  have hdet : M.det = 0 := not_not.mp
    (mt (fun h ↦ (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)) hM)
  have hexp : (Fintype.card P : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [dRootCriterion_def, hdet, max_self, Real.zero_rpow hexp]

/-- `dRootCriterion` is continuous on the entire space `Matrix P P ℝ`. -/
theorem continuous_dRootCriterion : Continuous (dRootCriterion (P := P)) := by
  have hcont : Continuous (fun M : Matrix P P ℝ ↦ max M.det 0) :=
    continuous_id.matrix_det.max continuous_const
  exact hcont.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- `dRootCriterion` is continuous on the positive semidefinite cone `{M | M.PosSemidef}`. -/
theorem continuousOn_dRootCriterion :
    ContinuousOn (dRootCriterion (P := P)) {M : Matrix P P ℝ | M.PosSemidef} :=
  continuous_dRootCriterion.continuousOn

/-- `dRootCriterion` is concave on the positive semidefinite cone `{M | M.PosSemidef}`. -/
theorem concaveOn_dRootCriterion :
    ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} dRootCriterion := by
  refine ⟨Matrix.concaveOn_det_rpow.1, fun A hA B hB a b ha hb hab ↦ ?_⟩
  have hcomb : (a • A + b • B).PosSemidef := (hA.smul ha).add (hB.smul hb)
  rw [dRootCriterion_of_posSemidef hA, dRootCriterion_of_posSemidef hB,
    dRootCriterion_of_posSemidef hcomb]
  exact Matrix.concaveOn_det_rpow.2 hA hB ha hb hab

/-- Fréchet derivative of `dRootCriterion` at any matrix `M` with `0 < M.det`:
`D(dRootCriterion)(M)(Δ) = ((Fintype.card P)⁻¹ * dRootCriterion M) * (M⁻¹ * Δ).trace`. -/
theorem hasFDerivAt_dRootCriterion_of_det_pos {M : Matrix P P ℝ} (hM : 0 < M.det) :
    HasFDerivAt dRootCriterion
      (((Fintype.card P : ℝ)⁻¹ * dRootCriterion M) •
        ((⟨Matrix.traceLinearMap P ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix P P ℝ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.mul ℝ (Matrix P P ℝ) M⁻¹))) M := by
  let pinv : ℝ := (Fintype.card P : ℝ)⁻¹
  have hdet_fderiv := Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hM.ne')
  have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ t ^ pinv) (pinv * M.det ^ (pinv - 1)) M.det :=
    Real.hasDerivAt_rpow_const (Or.inl hM.ne')
  have hcomp := hrpow_deriv.comp_hasFDerivAt M hdet_fderiv
  have hcoef : (pinv * M.det ^ (pinv - 1)) * M.det = pinv * dRootCriterion M := by
    rw [mul_assoc, ← Real.rpow_add_one hM.ne', sub_add_cancel, dRootCriterion_def,
      max_eq_left hM.le]
  have hcomp' := hcomp.congr_fderiv (by rw [smul_smul, hcoef])
  refine hcomp'.congr_of_eventuallyEq ?_
  have hopen : IsOpen {N : Matrix P P ℝ | 0 < N.det} :=
    isOpen_lt continuous_const continuous_id.matrix_det
  filter_upwards [hopen.mem_nhds hM] with N hN
  change dRootCriterion N = N.det ^ pinv
  rw [dRootCriterion_def, max_eq_left hN.le]

/-- `dRootCriterion` is Fréchet differentiable at every positive-definite matrix `M`. -/
theorem differentiableAt_dRootCriterion {M : Matrix P P ℝ} (hM : M.PosDef) :
    DifferentiableAt ℝ dRootCriterion M :=
  (hasFDerivAt_dRootCriterion_of_det_pos hM.det_pos).differentiableAt

/-- Matrix gradient of `dRootCriterion` at a positive-definite matrix `M`:
`matrixGrad dRootCriterion M = ((Fintype.card P)⁻¹ * dRootCriterion M) • M⁻¹`. -/
theorem matrixGrad_dRootCriterion {M : Matrix P P ℝ} (hM : M.PosDef) :
    matrixGrad dRootCriterion M = ((Fintype.card P : ℝ)⁻¹ * dRootCriterion M) • M⁻¹ := by
  refine matrixGrad_eq_of_hasFDerivAt_trace (hasFDerivAt_dRootCriterion_of_det_pos hM.det_pos)
    fun Δ ↦ ?_
  change ((Fintype.card P : ℝ)⁻¹ * dRootCriterion M) * (M⁻¹ * Δ).trace =
    ((((Fintype.card P : ℝ)⁻¹ * dRootCriterion M) • M⁻¹) * Δ).trace
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end GlobalPositiveCriteria

section TraceAndQuadHelpers

variable {P : Type*} [Fintype P]

private lemma trace_pos_of_posDef [Nonempty P] {M : Matrix P P ℝ} (hM : M.PosDef) :
    0 < M.trace := by
  classical
  have htr : M.trace = ∑ i : P, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  exact Finset.sum_pos (fun i _ ↦ hM.eigenvalues_pos i) Finset.univ_nonempty

private lemma dotProduct_self_pos_of_ne_zero {u : P → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  have hle : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  refine lt_of_le_of_ne hle fun h0 ↦ hu ?_
  ext i
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp h0.symm
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma dotProduct_mulVec_le_trace_of_posSemidef {K : Matrix P P ℝ} (hK : K.PosSemidef)
    (u : P → ℝ) : u ⬝ᵥ (K *ᵥ u) ≤ (u ⬝ᵥ u) * K.trace := by
  classical
  let U := hK.isHermitian.eigenvectorUnitary
  have htr : K.trace = ∑ j : P, hK.isHermitian.eigenvalues j := by
    simpa using hK.isHermitian.trace_eq_sum_eigenvalues
  have hspec : K.trace • (1 : Matrix P P ℝ) - K =
      Unitary.conjStarAlgAut ℝ (Matrix P P ℝ) U
        (Matrix.diagonal fun i ↦ K.trace - hK.isHermitian.eigenvalues i) := by
    conv_lhs => enter [2]; rw [hK.isHermitian.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix P P ℝ) U), ← map_smul, ← map_sub]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_psd : (Matrix.diagonal fun i ↦ K.trace - hK.isHermitian.eigenvalues i).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr <| by
      rw [htr]
      exact Finset.single_le_sum (fun j _ ↦ hK.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hdiff_psd : (K.trace • (1 : Matrix P P ℝ) - K).PosSemidef := by
    rw [hspec, Unitary.conjStarAlgAut_apply]
    exact hdiag_psd.mul_mul_conjTranspose_same (U : Matrix P P ℝ)
  have hquad : 0 ≤ u ⬝ᵥ ((K.trace • (1 : Matrix P P ℝ) - K) *ᵥ u) := by
    simpa only [star_trivial] using hdiff_psd.dotProduct_mulVec_nonneg u
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hquad
  linarith

end TraceAndQuadHelpers

section InvTraceInvCriterion

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Globally nonnegative reciprocal-trace A-optimality criterion
`Φ(M) = ((M⁻¹).trace)⁻¹` when `M` is invertible and `0 < (M⁻¹).trace`, and `0` otherwise. -/
def invTraceInvCriterion (M : Matrix P P ℝ) : ℝ := by
  classical
  exact if IsUnit M ∧ 0 < (M⁻¹).trace then ((M⁻¹).trace)⁻¹ else 0

theorem invTraceInvCriterion_def (M : Matrix P P ℝ)
    [Decidable (IsUnit M ∧ 0 < (M⁻¹).trace)] :
    invTraceInvCriterion M = if IsUnit M ∧ 0 < (M⁻¹).trace then ((M⁻¹).trace)⁻¹ else 0 := by
  dsimp [invTraceInvCriterion]; congr!

/-- `invTraceInvCriterion M` is nonnegative for every matrix `M`. -/
theorem invTraceInvCriterion_nonneg (M : Matrix P P ℝ) : 0 ≤ invTraceInvCriterion M := by
  classical
  rw [invTraceInvCriterion_def]
  split_ifs with h
  · exact inv_nonneg.mpr h.2.le
  · exact le_rfl

private lemma posDef_of_posSemidef_of_isUnit {M : Matrix P P ℝ} (hM : M.PosSemidef)
    (hu : IsUnit M) : M.PosDef :=
  hM.posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hu))

private lemma inv_smul_pos {c : ℝ} (hc : 0 < c) (M : Matrix P P ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  let _ : Invertible c := invertibleOfNonzero hc.ne'
  by_cases hdet : IsUnit M.det
  · rw [Matrix.inv_smul M c hdet, invOf_eq_inv]
  · have hcdet : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

/-- On a nonempty parameter index type `P`, `invTraceInvCriterion M = ((M⁻¹).trace)⁻¹` for every
positive-definite matrix `M`. -/
theorem invTraceInvCriterion_of_posDef [Nonempty P] {M : Matrix P P ℝ} (hM : M.PosDef) :
    invTraceInvCriterion M = ((M⁻¹).trace)⁻¹ := by
  classical
  have hcond : IsUnit M ∧ 0 < (M⁻¹).trace := ⟨hM.isUnit, trace_pos_of_posDef hM.inv⟩
  simp [invTraceInvCriterion_def, hcond]

/-- On a nonempty parameter index type `P`, `invTraceInvCriterion M` is strictly positive for every
positive-definite matrix `M`. -/
theorem invTraceInvCriterion_pos [Nonempty P] {M : Matrix P P ℝ} (hM : M.PosDef) :
    0 < invTraceInvCriterion M := by
  rw [invTraceInvCriterion_of_posDef hM]
  exact inv_pos.mpr (trace_pos_of_posDef hM.inv)

/-- Whenever `M` is singular (`¬ IsUnit M`), `invTraceInvCriterion M = 0`. -/
theorem invTraceInvCriterion_of_not_isUnit {M : Matrix P P ℝ} (hM : ¬ IsUnit M) :
    invTraceInvCriterion M = 0 := by
  classical
  simp [invTraceInvCriterion_def, hM]

open scoped MatrixOrder in
private lemma inv_trace_inv_superadd [Nonempty P] {A B : Matrix P P ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ((A⁻¹).trace)⁻¹ + ((B⁻¹).trace)⁻¹ ≤ (((A + B)⁻¹).trace)⁻¹ := by
  let sA : ℝ := (A⁻¹).trace
  let sB : ℝ := (B⁻¹).trace
  have hsA : 0 < sA := trace_pos_of_posDef hA.inv
  have hsB : 0 < sB := trace_pos_of_posDef hB.inv
  let u : ℝ := sA⁻¹
  let v : ℝ := sB⁻¹
  have hu : 0 < u := inv_pos.mpr hsA
  have hv : 0 < v := inv_pos.mpr hsB
  have huv : 0 < u + v := add_pos hu hv
  let wA : ℝ := u / (u + v)
  let wB : ℝ := v / (u + v)
  have hw_sum : wA + wB = 1 := by
    dsimp [wA, wB]; rw [← add_div, div_self huv.ne']
  have hk := Matrix.quadOverLin_univ_sum_le
    ![wA • (1 : Matrix P P ℝ), wB • (1 : Matrix P P ℝ)] (Y := ![A, B])
    (fun k ↦ by fin_cases k; exacts [hA, hB])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← add_smul, hw_sum, one_smul, Matrix.quadOverLin_def,
    Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq] at hk
  have htr_le : ((A + B)⁻¹).trace ≤ wA ^ 2 * sA + wB ^ 2 * sB := by
    have hnn := (Matrix.le_iff.mp hk).trace_nonneg
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hnn
    linarith
  have hrhs : wA ^ 2 * sA + wB ^ 2 * sB = (u + v)⁻¹ := by
    have hu_sq : u ^ 2 * sA = u := by dsimp [u]; field_simp [hsA.ne']
    have hv_sq : v ^ 2 * sB = v := by dsimp [v]; field_simp [hsB.ne']
    calc wA ^ 2 * sA + wB ^ 2 * sB
        = (u ^ 2 * sA + v ^ 2 * sB) / (u + v) ^ 2 := by
            dsimp [wA, wB]; rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, add_div]
      _ = (u + v) / (u + v) ^ 2 := by rw [hu_sq, hv_sq]
      _ = (u + v)⁻¹ := by rw [sq, div_mul_eq_div_div, div_self huv.ne', one_div]
  rw [hrhs] at htr_le
  have htrAB_pos : 0 < ((A + B)⁻¹).trace := trace_pos_of_posDef (hA.add hB).inv
  simpa only [inv_inv] using inv_anti₀ htrAB_pos htr_le

open scoped MatrixOrder in
private lemma smul_inv_trace_inv_le_combo [Nonempty P] {A B : Matrix P P ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * ((A⁻¹).trace)⁻¹ ≤ (((a • A + b • B)⁻¹).trace)⁻¹ := by
  let C := a • A + b • B
  have hA' : (a • A).PosDef := hA.smul ha
  have hC : C.PosDef := hA'.add_posSemidef (hB.smul hb)
  have hle : a • A ≤ C := Matrix.le_iff.mpr (by simpa [C] using hB.smul hb)
  have hinv_le : C⁻¹ ≤ (a • A)⁻¹ := hA'.inv_le_inv hle
  have htr_le : (C⁻¹).trace ≤ a⁻¹ * (A⁻¹).trace := by
    have hnn := (Matrix.le_iff.mp hinv_le).trace_nonneg
    rw [inv_smul_pos ha, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hnn
    linarith
  have htrC_pos : 0 < (C⁻¹).trace := trace_pos_of_posDef hC.inv
  have hanti := inv_anti₀ htrC_pos htr_le
  rwa [mul_inv, inv_inv] at hanti

/-- `invTraceInvCriterion` is concave on the positive semidefinite cone `{M | M.PosSemidef}`. -/
theorem concaveOn_invTraceInvCriterion :
    ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} invTraceInvCriterion := by
  refine ⟨fun A hA B hB a b ha hb _ ↦ (hA.smul ha).add (hB.smul hb),
    fun A hA B hB a b ha hb hab ↦ ?_⟩
  cases isEmpty_or_nonempty P with
  | inl _ =>
    classical
    simp [invTraceInvCriterion_def]
  | inr _ =>
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    rcases eq_or_lt_of_le hb with rfl | hb0
    · obtain rfl : a = 1 := by linarith
      simp
    by_cases hApd : A.PosDef
    · by_cases hBpd : B.PosDef
      · have hA' : (a • A).PosDef := hApd.smul ha0
        have hB' : (b • B).PosDef := hBpd.smul hb0
        have hcomb : (a • A + b • B).PosDef := hA'.add hB'
        rw [invTraceInvCriterion_of_posDef hApd, invTraceInvCriterion_of_posDef hBpd,
          invTraceInvCriterion_of_posDef hcomb]
        have hsup := inv_trace_inv_superadd hA' hB'
        rw [inv_smul_pos ha0, Matrix.trace_smul, smul_eq_mul, mul_inv, inv_inv,
          inv_smul_pos hb0, Matrix.trace_smul, smul_eq_mul, mul_inv, inv_inv] at hsup
        simpa only [smul_eq_mul] using hsup
      · have hB0 : invTraceInvCriterion B = 0 :=
          invTraceInvCriterion_of_not_isUnit (mt (posDef_of_posSemidef_of_isUnit hB) hBpd)
        have hcomb : (a • A + b • B).PosDef := (hApd.smul ha0).add_posSemidef (hB.smul hb)
        rw [invTraceInvCriterion_of_posDef hApd, hB0, invTraceInvCriterion_of_posDef hcomb,
          smul_zero, add_zero, smul_eq_mul]
        exact smul_inv_trace_inv_le_combo hApd hB ha0 hb
    · have hA0 : invTraceInvCriterion A = 0 :=
        invTraceInvCriterion_of_not_isUnit (mt (posDef_of_posSemidef_of_isUnit hA) hApd)
      by_cases hBpd : B.PosDef
      · have hcomb : (a • A + b • B).PosDef :=
          add_comm (a • A) (b • B) ▸ (hBpd.smul hb0).add_posSemidef (hA.smul ha)
        rw [hA0, invTraceInvCriterion_of_posDef hBpd, invTraceInvCriterion_of_posDef hcomb,
          smul_zero, zero_add, smul_eq_mul, add_comm (a • A) (b • B)]
        exact smul_inv_trace_inv_le_combo hBpd hA hb0 ha
      · rw [hA0, invTraceInvCriterion_of_not_isUnit (mt (posDef_of_posSemidef_of_isUnit hB) hBpd),
          smul_zero, smul_zero, add_zero]
        exact invTraceInvCriterion_nonneg _

/-- Fréchet derivative of `invTraceInvCriterion` at a positive-definite matrix `M` on a nonempty
parameter space `P`:
`D(invTraceInvCriterion)(M)(Δ) = ((((M⁻¹).trace)⁻¹ ^ 2) • (M⁻¹ * M⁻¹) * Δ).trace`. -/
theorem hasFDerivAt_invTraceInvCriterion [Nonempty P] {M : Matrix P P ℝ} (hM : M.PosDef) :
    HasFDerivAt invTraceInvCriterion
      ((((M⁻¹).trace)⁻¹ ^ 2) •
        ((⟨Matrix.traceLinearMap P ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix P P ℝ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.mul ℝ (Matrix P P ℝ) (M⁻¹ * M⁻¹)))) M := by
  have htr_pos : 0 < (M⁻¹).trace := trace_pos_of_posDef hM.inv
  have htr_eq : ∀ N : Matrix P P ℝ, -negTraceInvCriterion N = (N⁻¹).trace := fun N ↦ by
    rw [negTraceInvCriterion_def, neg_neg]
  have hf_neg := (hasFDerivAt_negTraceInvCriterion hM.isUnit).neg
  have hinv_deriv : HasDerivAt Inv.inv (-((-negTraceInvCriterion M) ^ 2)⁻¹)
      (-negTraceInvCriterion M) :=
    hasDerivAt_inv (by rw [htr_eq]; exact htr_pos.ne')
  have hcomp := hinv_deriv.comp_hasFDerivAt M hf_neg
  have hdet_open : IsOpen {N : Matrix P P ℝ | N.det ≠ 0} :=
    isOpen_compl_singleton.preimage continuous_id.matrix_det
  have hpos_ev : ∀ᶠ N : Matrix P P ℝ in 𝓝 M, 0 < -negTraceInvCriterion N :=
    hf_neg.continuousAt.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds
      (by dsimp; rw [htr_eq]; exact htr_pos))
  have hev : invTraceInvCriterion =ᶠ[𝓝 M] fun N ↦ (-negTraceInvCriterion N)⁻¹ := by
    filter_upwards [hdet_open.mem_nhds hM.det_pos.ne', hpos_ev] with N hNdet hNtr
    have hNu : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr hNdet)
    rw [htr_eq] at hNtr ⊢
    classical
    simp [invTraceInvCriterion_def, hNu, hNtr]
  refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
  rw [htr_eq, smul_neg, neg_smul, neg_neg, inv_pow]

/-- `invTraceInvCriterion` is Fréchet differentiable at every positive-definite matrix `M` on a
nonempty parameter space `P`. -/
theorem differentiableAt_invTraceInvCriterion [Nonempty P] {M : Matrix P P ℝ} (hM : M.PosDef) :
    DifferentiableAt ℝ invTraceInvCriterion M :=
  (hasFDerivAt_invTraceInvCriterion hM).differentiableAt

/-- Matrix gradient of `invTraceInvCriterion` at a positive-definite matrix `M` on a nonempty
parameter space `P`: `matrixGrad invTraceInvCriterion M = (((M⁻¹).trace)⁻¹ ^ 2) • (M⁻¹ * M⁻¹)`. -/
theorem matrixGrad_invTraceInvCriterion [Nonempty P] {M : Matrix P P ℝ} (hM : M.PosDef) :
    matrixGrad invTraceInvCriterion M = (((M⁻¹).trace)⁻¹ ^ 2) • (M⁻¹ * M⁻¹) := by
  refine matrixGrad_eq_of_hasFDerivAt_trace (hasFDerivAt_invTraceInvCriterion hM) fun Δ ↦ ?_
  change (((M⁻¹).trace)⁻¹ ^ 2) * (M⁻¹ * M⁻¹ * Δ).trace =
    (((((M⁻¹).trace)⁻¹ ^ 2) • (M⁻¹ * M⁻¹)) * Δ).trace
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma invTraceInvCriterion_le_rayleigh [Nonempty P] {N : Matrix P P ℝ}
    (hN : N.PosSemidef) {u : P → ℝ} (hu : u ≠ 0) :
    invTraceInvCriterion N ≤ (u ⬝ᵥ (N *ᵥ u)) / (u ⬝ᵥ u) := by
  have huu : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu
  by_cases hNpd : N.PosDef
  · rw [invTraceInvCriterion_of_posDef hNpd]
    have hNu_pos : 0 < u ⬝ᵥ (N *ᵥ u) := by
      simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hNpd).2 hu
    have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hNpd.isUnit
    have hN_sym : Nᵀ = N := (Matrix.isHermitian_iff_isSymm.mp hNpd.isHermitian).eq
    let s : ℝ := (u ⬝ᵥ u) / (u ⬝ᵥ (N *ᵥ u))
    let v : P → ℝ := s • u - N⁻¹ *ᵥ u
    have hNv : N *ᵥ v = s • (N *ᵥ u) - u := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hN_det, Matrix.one_mulVec]
    have hcross : (N⁻¹ *ᵥ u) ⬝ᵥ (N *ᵥ u) = u ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hN_sym, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hN_det, Matrix.one_mulVec]
    have hv_nn : 0 ≤ v ⬝ᵥ (N *ᵥ v) := by
      simpa only [star_trivial] using hN.dotProduct_mulVec_nonneg v
    rw [hNv] at hv_nn
    simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hcross, dotProduct_comm (N⁻¹ *ᵥ u) u] at hv_nn
    have hs_simp : s * (s * (u ⬝ᵥ (N *ᵥ u)) - u ⬝ᵥ u) - (s * (u ⬝ᵥ u) - u ⬝ᵥ (N⁻¹ *ᵥ u)) =
        u ⬝ᵥ (N⁻¹ *ᵥ u) - (u ⬝ᵥ u) ^ 2 / (u ⬝ᵥ (N *ᵥ u)) := by
      dsimp [s]; field_simp [hNu_pos.ne']; ring
    rw [hs_simp] at hv_nn
    have hcs : (u ⬝ᵥ u) ^ 2 ≤ (u ⬝ᵥ (N *ᵥ u)) * (u ⬝ᵥ (N⁻¹ *ᵥ u)) := by
      have hdiv_le : (u ⬝ᵥ u) ^ 2 / (u ⬝ᵥ (N *ᵥ u)) ≤ u ⬝ᵥ (N⁻¹ *ᵥ u) := by linarith
      rwa [div_le_iff₀ hNu_pos, mul_comm] at hdiv_le
    have htr_bound := dotProduct_mulVec_le_trace_of_posSemidef hNpd.inv.posSemidef u
    have hprod : (u ⬝ᵥ u) ^ 2 ≤ (u ⬝ᵥ u) * ((u ⬝ᵥ (N *ᵥ u)) * (N⁻¹).trace) := by
      calc (u ⬝ᵥ u) ^ 2
          ≤ (u ⬝ᵥ (N *ᵥ u)) * (u ⬝ᵥ (N⁻¹ *ᵥ u)) := hcs
        _ ≤ (u ⬝ᵥ (N *ᵥ u)) * ((u ⬝ᵥ u) * (N⁻¹).trace) :=
            mul_le_mul_of_nonneg_left htr_bound hNu_pos.le
        _ = (u ⬝ᵥ u) * ((u ⬝ᵥ (N *ᵥ u)) * (N⁻¹).trace) := by ring
    have huu_le : u ⬝ᵥ u ≤ (u ⬝ᵥ (N *ᵥ u)) * (N⁻¹).trace :=
      le_of_mul_le_mul_left (by simpa only [sq] using hprod) huu
    have htr_pos : 0 < (N⁻¹).trace := trace_pos_of_posDef hNpd.inv
    calc ((N⁻¹).trace)⁻¹
        = (((N⁻¹).trace)⁻¹ * (u ⬝ᵥ u)) / (u ⬝ᵥ u) := by rw [mul_div_cancel_right₀ _ huu.ne']
      _ ≤ (((N⁻¹).trace)⁻¹ * ((u ⬝ᵥ (N *ᵥ u)) * (N⁻¹).trace)) / (u ⬝ᵥ u) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left huu_le (inv_nonneg.mpr htr_pos.le)) huu.le
      _ = (u ⬝ᵥ (N *ᵥ u)) / (u ⬝ᵥ u) := by
          congr 1
          rw [mul_comm (u ⬝ᵥ (N *ᵥ u)), ← mul_assoc, inv_mul_cancel₀ htr_pos.ne', one_mul]
  · rw [invTraceInvCriterion_of_not_isUnit (mt (posDef_of_posSemidef_of_isUnit hN) hNpd)]
    refine div_nonneg ?_ huu.le
    simpa only [star_trivial] using hN.dotProduct_mulVec_nonneg u

/-- `invTraceInvCriterion` is continuous on the entire positive semidefinite cone
`{M : Matrix P P ℝ | M.PosSemidef}`, including singular boundary matrices. -/
theorem continuousOn_invTraceInvCriterion :
    ContinuousOn (invTraceInvCriterion (P := P)) {M : Matrix P P ℝ | M.PosSemidef} := by
  cases isEmpty_or_nonempty P with
  | inl _ =>
    have hzero : (invTraceInvCriterion (P := P)) = fun _ ↦ 0 := by
      ext M; classical simp [invTraceInvCriterion_def]
    rw [hzero]
    exact continuous_const.continuousOn
  | inr _ =>
    intro M hM
    by_cases hMpd : M.PosDef
    · exact (differentiableAt_invTraceInvCriterion hMpd).continuousAt.continuousWithinAt
    · have hM0 : invTraceInvCriterion M = 0 :=
        invTraceInvCriterion_of_not_isUnit (mt (posDef_of_posSemidef_of_isUnit hM) hMpd)
      have hdet0 : M.det = 0 := not_not.mp (mt hM.posDef_iff_det_ne_zero.mpr hMpd)
      obtain ⟨u, hu_ne, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      let g : Matrix P P ℝ → ℝ := fun N ↦ (u ⬝ᵥ (N *ᵥ u)) / (u ⬝ᵥ u)
      have hg_cont : Continuous g := by
        dsimp [g]; simp only [dotProduct, Matrix.mulVec]; fun_prop
      have hgM : g M = 0 := by simp [g, hMu]
      have hg_tend : Tendsto g (𝓝[{N : Matrix P P ℝ | N.PosSemidef}] M) (𝓝 0) :=
        hgM ▸ hg_cont.continuousAt.continuousWithinAt.tendsto
      rw [ContinuousWithinAt, hM0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tend ?_ ?_
      · exact Eventually.of_forall fun N ↦ invTraceInvCriterion_nonneg N
      · filter_upwards [self_mem_nhdsWithin] with N hN
        exact invTraceInvCriterion_le_rayleigh hN hu_ne

end InvTraceInvCriterion

/-! ### 2. Coordinate Partial Derivatives and Linear Taylor Concave Envelope -/

section CoordAndPartialDefs

variable {X P : Type*}

/-- Single-entry diagonal matrix `Γ(μ⁻²(x₀)) = Matrix.single x₀ x₀ ((μ x₀) ^ 2)⁻¹` having
`((μ x₀) ^ 2)⁻¹` at `(x₀, x₀)` and `0` elsewhere. -/
def coordDiagMatrix [DecidableEq X] (μ : X → ℝ) (x₀ : X) : Matrix X X ℝ :=
  Matrix.single x₀ x₀ ((μ x₀) ^ 2)⁻¹

theorem coordDiagMatrix_def [DecidableEq X] (μ : X → ℝ) (x₀ : X) :
    coordDiagMatrix μ x₀ = Matrix.single x₀ x₀ ((μ x₀) ^ 2)⁻¹ := by rfl

@[simp, grind =]
theorem coordDiagMatrix_apply_same [DecidableEq X] (μ : X → ℝ) (x₀ : X) :
    coordDiagMatrix μ x₀ x₀ x₀ = ((μ x₀) ^ 2)⁻¹ := by
  simp [coordDiagMatrix_def, Matrix.single]

/-- Off-target entries of `coordDiagMatrix μ x₀` vanish whenever `(x, y) ≠ (x₀, x₀)`. -/
theorem coordDiagMatrix_apply_of_ne [DecidableEq X] (μ : X → ℝ) {x₀ x y : X}
    (h : x ≠ x₀ ∨ y ≠ x₀) : coordDiagMatrix μ x₀ x y = 0 := by
  rcases h with hx | hy
  · simp [coordDiagMatrix_def, Matrix.single, Ne.symm hx]
  · simp [coordDiagMatrix_def, Matrix.single, Ne.symm hy]

/-- Coordinate partial derivative matrix
`∂M(μ)/∂μ(x₀) = (κ / n) • (Fᵀ * H(μ)⁻¹ * coordDiagMatrix μ x₀ * H(μ)⁻¹ * F)`. -/
def partialInfoMatrix [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ : X → ℝ) (x₀ : X) : Matrix P P ℝ :=
  (κ / (n : ℝ)) •
    (Fᵀ * (auxHMatrix C κ n μ)⁻¹ * coordDiagMatrix μ x₀ * (auxHMatrix C κ n μ)⁻¹ * F)

theorem partialInfoMatrix_def [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ : X → ℝ) (x₀ : X) :
    partialInfoMatrix C F κ n μ x₀ =
      (κ / (n : ℝ)) •
        (Fᵀ * (auxHMatrix C κ n μ)⁻¹ * coordDiagMatrix μ x₀ * (auxHMatrix C κ n μ)⁻¹ * F) := by rfl

end CoordAndPartialDefs

section VecMulVecHelper

variable {X P : Type*} [Fintype X]

private lemma transpose_mul_vecMulVec_mul (F : Matrix X P ℝ) (v u : X → ℝ) :
    Fᵀ * Matrix.vecMulVec v u * F = Matrix.vecMulVec (Fᵀ *ᵥ v) (Fᵀ *ᵥ u) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end VecMulVecHelper

section InfoMatrixFDeriv

variable {X P : Type*} [Fintype X] [DecidableEq X]

private def sandwichCLM (F : Matrix X P ℝ) : Matrix X X ℝ →L[ℝ] Matrix P P ℝ :=
  { toFun := fun M ↦ Fᵀ * M * F
    map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    cont := continuous_matrix fun p q ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop }

private lemma diagonal_eq_sum_single (f : X → ℝ) :
    Matrix.diagonal f = ∑ x : X, f x • Matrix.single x x (1 : ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, Matrix.single,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.sum_apply, Matrix.smul_apply, Matrix.single,
      smul_eq_mul]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnot : ¬ (x = i ∧ x = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    simp [hnot]

/-- **Fréchet derivative of `infoMatrix` on `Ξ_+`**: when `C.PosDef`, `0 ≤ κ`, and
`μ ∈ posDesignSet X n`, `infoMatrix C F κ n` has Fréchet derivative
`Δ ↦ ∑ x, Δ x • partialInfoMatrix C F κ n μ x` at `μ`. -/
theorem hasFDerivAt_infoMatrix_of_mem_posDesignSet {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {μ : X → ℝ} (hμ : μ ∈ posDesignSet X n) :
    HasFDerivAt (infoMatrix C F κ n)
      (∑ x : X, (ContinuousLinearMap.proj (R := ℝ) x).smulRight
        (partialInfoMatrix C F κ n μ x)) μ := by
  have hμ_pos : ∀ x : X, 0 < μ x := (mem_posDesignSet_iff.mp hμ).2
  have hH_eq : auxHMatrix C κ n μ = C + virtualNoiseDiag κ n μ :=
    auxHMatrix_eq_add_virtualNoiseDiag C κ n fun x ↦ (hμ_pos x).ne'
  have hH_unit : IsUnit (auxHMatrix C κ n μ) := by
    rw [hH_eq]
    exact (posDef_add_virtualNoiseDiag hC hκ hμ).isUnit
  have hdiag_fderiv : HasFDerivAt (fun ν : X → ℝ ↦ Matrix.diagonal (fun x ↦ (ν x)⁻¹))
      (∑ x : X, (-((ContinuousLinearMap.proj (R := ℝ) x).smulRight (coordDiagMatrix μ x)))) μ := by
    have hterm : ∀ x ∈ (Finset.univ : Finset X),
        HasFDerivAt (fun ν : X → ℝ ↦ (ν x)⁻¹ • Matrix.single x x (1 : ℝ))
          (-((ContinuousLinearMap.proj (R := ℝ) x).smulRight (coordDiagMatrix μ x))) μ := by
      intro x _
      have h1 := ((hasDerivAt_inv (hμ_pos x).ne').comp_hasFDerivAt μ
        (ContinuousLinearMap.proj (R := ℝ) x).hasFDerivAt).smul_const (Matrix.single x x (1 : ℝ))
      refine h1.congr_fderiv ?_
      ext Δ i j
      change (-(μ x ^ 2)⁻¹ * Δ x) * (if x = i ∧ x = j then (1 : ℝ) else 0) =
        -(Δ x * if x = i ∧ x = j then (μ x ^ 2)⁻¹ else 0)
      split_ifs <;> ring
    refine (HasFDerivAt.sum hterm).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ by
        change Matrix.diagonal (fun x ↦ (ν x)⁻¹) =
          (∑ x : X, fun ν : X → ℝ ↦ (ν x)⁻¹ • Matrix.single x x (1 : ℝ)) ν
        rw [Finset.sum_apply, diagonal_eq_sum_single])
  have hH_fderiv : HasFDerivAt (auxHMatrix C κ n)
      ((κ / (n : ℝ)) • ∑ x : X,
        (-((ContinuousLinearMap.proj (R := ℝ) x).smulRight (coordDiagMatrix μ x)))) μ :=
    ((hdiag_fderiv.const_smul (κ / (n : ℝ))).const_add (C - κ • (1 : Matrix X X ℝ)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun ν ↦ auxHMatrix_def C κ n ν)
  let uH : (Matrix X X ℝ)ˣ := hH_unit.unit
  have huH : (uH : Matrix X X ℝ) = auxHMatrix C κ n μ := IsUnit.unit_spec hH_unit
  have huH_inv : ((uH⁻¹ : (Matrix X X ℝ)ˣ) : Matrix X X ℝ) = (auxHMatrix C κ n μ)⁻¹ := by
    symm; apply Matrix.inv_eq_right_inv; rw [← huH]; exact uH.mul_inv
  have hinv_fderiv : HasFDerivAt (fun N : Matrix X X ℝ ↦ N⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix X X ℝ)
        (auxHMatrix C κ n μ)⁻¹ (auxHMatrix C κ n μ)⁻¹) (auxHMatrix C κ n μ) := by
    have hfun : (fun N : Matrix X X ℝ ↦ N⁻¹) = Ring.inverse :=
      funext fun N ↦ Matrix.nonsing_inv_eq_ringInverse (A := N)
    rw [hfun, ← huH_inv, ← huH]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) uH
  have hsand := (sandwichCLM F).hasFDerivAt.comp μ (hinv_fderiv.comp μ hH_fderiv)
  have hpos_open : IsOpen {ν : X → ℝ | ∀ x : X, 0 < ν x} := by
    have heq_set : {ν : X → ℝ | ∀ x : X, 0 < ν x} = ⋂ x : X, {ν : X → ℝ | 0 < ν x} := by
      ext ν; simp
    rw [heq_set]
    exact isOpen_iInter_of_finite fun x ↦ isOpen_lt continuous_const (continuous_apply x)
  have hev : infoMatrix C F κ n =ᶠ[𝓝 μ] fun ν ↦ Fᵀ * (auxHMatrix C κ n ν)⁻¹ * F := by
    filter_upwards [hpos_open.mem_nhds hμ_pos] with ν hν
    exact infoMatrix_eq_auxHMatrix_inv C F κ n fun x ↦ (hν x).ne'
  refine (hsand.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  change Fᵀ * (-((auxHMatrix C κ n μ)⁻¹ *
      (((κ / (n : ℝ)) • ∑ x : X,
        (-((ContinuousLinearMap.proj (R := ℝ) x).smulRight (coordDiagMatrix μ x)))) Δ) *
        (auxHMatrix C κ n μ)⁻¹)) * F =
    (∑ x : X, (ContinuousLinearMap.proj (R := ℝ) x).smulRight
      (partialInfoMatrix C F κ n μ x)) Δ
  rw [smul_apply, sum_apply, sum_apply]
  simp only [neg_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    partialInfoMatrix_def, Finset.sum_neg_distrib, smul_neg, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_comm (κ / (n : ℝ)), Matrix.mul_assoc]

/-- **Coordinate partial derivative of `infoMatrix` on `Ξ_+`**: when `C.PosDef`, `0 ≤ κ`, and
`μ ∈ posDesignSet X n`, updating coordinate `x₀` at `μ x₀` has derivative
`partialInfoMatrix C F κ n μ x₀`. -/
theorem hasDerivAt_infoMatrix_update {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {μ : X → ℝ} (hμ : μ ∈ posDesignSet X n) (x₀ : X) :
    HasDerivAt (fun t : ℝ ↦ infoMatrix C F κ n (Function.update μ x₀ t))
      (partialInfoMatrix C F κ n μ x₀) (μ x₀) := by
  have hupd_fderiv : HasFDerivAt (Function.update μ x₀)
      (ContinuousLinearMap.pi fun x : X ↦
        ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single x₀ (1 : ℝ) : X → ℝ) x)) (μ x₀) := by
    refine hasFDerivAt_pi.mpr fun x ↦ ?_
    by_cases hx : x = x₀
    · subst hx
      have heq_fn : (fun t : ℝ ↦ Function.update μ x t x) = id :=
        funext fun t ↦ Function.update_self x t μ
      rw [heq_fn, Pi.single_eq_same]
      exact (hasDerivAt_id (μ x)).hasFDerivAt
    · have heq_fn : (fun t : ℝ ↦ Function.update μ x₀ t x) = fun _ : ℝ ↦ μ x :=
        funext fun t ↦ Function.update_of_ne hx t μ
      rw [heq_fn, Pi.single_eq_of_ne hx]
      exact (hasDerivAt_const (μ x₀) (μ x)).hasFDerivAt
  have hf := hasFDerivAt_infoMatrix_of_mem_posDesignSet hC F hκ hμ
  conv at hf => enter [3]; rw [← Function.update_eq_self x₀ μ]
  rw [hasDerivAt_iff_hasFDerivAt]
  refine (hf.comp (μ x₀) hupd_fderiv).congr_fderiv ?_
  ext p q
  change (∑ x : X, (ContinuousLinearMap.proj (R := ℝ) x).smulRight
      (partialInfoMatrix C F κ n μ x))
        (fun x : X ↦ (1 : ℝ) • ((Pi.single x₀ (1 : ℝ) : X → ℝ) x)) p q =
    ((1 : ℝ) • partialInfoMatrix C F κ n μ x₀) p q
  rw [sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro x _ hxx₀; simp [hxx₀]
  · intro hx₀; exact (hx₀ (Finset.mem_univ x₀)).elim

end InfoMatrixFDeriv

section TaylorEnvelope

variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]

/-- **Fréchet derivative of composed criteria `ξ ↦ Φ(M(ξ))` on `Ξ_+`**: when `C.PosDef`, `0 ≤ κ`,
`μ ∈ posDesignSet X n`, and `Φ` is differentiable at `infoMatrix C F κ n μ`, the differential at
`μ` maps `Δ` to `∑ x, (matrixGrad Φ (M(μ)) * partialInfoMatrix C F κ n μ x).trace * Δ x`. -/
theorem hasFDerivAt_comp_infoMatrix_of_mem_posDesignSet {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {μ : X → ℝ} (hμ : μ ∈ posDesignSet X n)
    {Φ : Matrix P P ℝ → ℝ} (hΦ : DifferentiableAt ℝ Φ (infoMatrix C F κ n μ)) :
    HasFDerivAt (fun ν : X → ℝ ↦ Φ (infoMatrix C F κ n ν))
      (∑ x : X, (ContinuousLinearMap.proj (R := ℝ) x).smulRight
        ((matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace)) μ := by
  have hcomp := (hasFDerivAt_trace_matrixGrad_mul hΦ).comp μ
    (hasFDerivAt_infoMatrix_of_mem_posDesignSet hC F hκ hμ)
  refine hcomp.congr_fderiv ?_
  ext Δ
  change (matrixGrad Φ (infoMatrix C F κ n μ) *
      ((∑ x : X, (ContinuousLinearMap.proj (R := ℝ) x).smulRight
        (partialInfoMatrix C F κ n μ x)) Δ)).trace =
    (∑ x : X, (ContinuousLinearMap.proj (R := ℝ) x).smulRight
      ((matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace)) Δ
  rw [sum_apply, sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Coordinate chain rule on `Ξ_+`**: when `C.PosDef`, `0 ≤ κ`, `μ ∈ posDesignSet X n`, and `Φ`
is differentiable at `infoMatrix C F κ n μ`, the partial derivative with respect to `μ(x₀)` equals
`(matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x₀).trace`. -/
theorem hasDerivAt_comp_infoMatrix_update {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {μ : X → ℝ} (hμ : μ ∈ posDesignSet X n)
    {Φ : Matrix P P ℝ → ℝ} (hΦ : DifferentiableAt ℝ Φ (infoMatrix C F κ n μ)) (x₀ : X) :
    HasDerivAt (fun t : ℝ ↦ Φ (infoMatrix C F κ n (Function.update μ x₀ t)))
      ((matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x₀).trace) (μ x₀) := by
  have hcomp := (hasFDerivAt_trace_matrixGrad_mul hΦ).comp_hasDerivAt_of_eq (μ x₀)
    (hasDerivAt_infoMatrix_update hC F hκ hμ x₀)
    (congrArg (infoMatrix C F κ n) (Function.update_eq_self x₀ μ)).symm
  exact hcomp.congr_deriv rfl

/-- First-order linear Taylor approximation of `ξ ↦ Φ(M(ξ))` around `μ`:
`Φ(M(μ)) + ∑ x, (matrixGrad Φ (M(μ)) * partialInfoMatrix C F κ n μ x).trace * (ξ x - μ x)`. -/
def linearTaylorApprox (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ ξ : X → ℝ) : ℝ :=
  Φ (infoMatrix C F κ n μ) +
    ∑ x : X,
      (matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace * (ξ x - μ x)

theorem linearTaylorApprox_def (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ ξ : X → ℝ) :
    linearTaylorApprox Φ C F κ n μ ξ =
      Φ (infoMatrix C F κ n μ) +
        ∑ x : X,
          (matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace *
            (ξ x - μ x) := by rfl

@[simp, grind =]
theorem linearTaylorApprox_self (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ : X → ℝ) :
    linearTaylorApprox Φ C F κ n μ μ = Φ (infoMatrix C F κ n μ) := by
  simp [linearTaylorApprox_def]

/-- Linear Taylor slope coefficient `b_x(μ) = tr(∇_M Φ(M(μ)) * ∂M(μ)/∂μ(x))`. -/
def taylorSlope (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ : X → ℝ) (x : X) : ℝ :=
  (matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace

theorem taylorSlope_def (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ : X → ℝ) (x : X) :
    taylorSlope Φ C F κ n μ x =
      (matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace := by rfl

/-- Linear Taylor intercept coefficient `a(μ) = Φ(M(μ)) - ∑ x, b_x(μ) * μ(x)`. -/
def taylorIntercept (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ : X → ℝ) : ℝ :=
  Φ (infoMatrix C F κ n μ) - ∑ x : X, taylorSlope Φ C F κ n μ x * μ x

theorem taylorIntercept_def (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (μ : X → ℝ) :
    taylorIntercept Φ C F κ n μ =
      Φ (infoMatrix C F κ n μ) - ∑ x : X, taylorSlope Φ C F κ n μ x * μ x := by rfl

/-- Affine decomposition `linearTaylorApprox Φ C F κ n μ ξ = a(μ) + ∑ x, b_x(μ) * ξ(x)`. -/
theorem linearTaylorApprox_eq_intercept_add_sum (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (μ ξ : X → ℝ) :
    linearTaylorApprox Φ C F κ n μ ξ =
      taylorIntercept Φ C F κ n μ + ∑ x : X, taylorSlope Φ C F κ n μ x * ξ x := by
  simp only [linearTaylorApprox_def, taylorIntercept_def, taylorSlope_def, mul_sub,
    Finset.sum_sub_distrib]
  ring

private lemma mul_coordDiagMatrix_mul_eq_smul_vecMulVec (A : Matrix X X ℝ) (μ : X → ℝ) (x : X) :
    A * coordDiagMatrix μ x * A =
      ((μ x) ^ 2)⁻¹ • Matrix.vecMulVec (fun y ↦ A y x) (fun y ↦ A x y) := by
  ext i j
  simp only [Matrix.mul_apply, coordDiagMatrix_def, Matrix.single, Matrix.of_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hinner : ∀ a : X, (∑ b : X, A i b * if x = b ∧ x = a then ((μ x) ^ 2)⁻¹ else 0) =
      if x = a then A i x * ((μ x) ^ 2)⁻¹ else 0 := by
    intro a
    rw [Finset.sum_eq_single x]
    · by_cases hxa : x = a <;> simp [hxa]
    · intro b _ hbx; simp [hbx.symm]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [Finset.sum_congr rfl fun a _ ↦ congrArg (· * A a j) (hinner a)]
  rw [Finset.sum_eq_single x]
  · simp; ring
  · intro a _ hax; simp [hax.symm]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- **Explicit linear Taylor approximation for normalized D-optimality (`dRootCriterion`)**:
when `C.PosDef`, `0 ≤ κ`, `μ ∈ posDesignSet X n`, and `F` has full column rank
(`Function.Injective F.mulVec`), `linearTaylorApprox dRootCriterion C F κ n μ ξ` factors into the
closed-form `H(μ)⁻¹` quadratic expression. -/
theorem linearTaylorApprox_dRootCriterion {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {μ : X → ℝ} (hμ : μ ∈ posDesignSet X n)
    (hF : Function.Injective F.mulVec) (ξ : X → ℝ) :
    linearTaylorApprox dRootCriterion C F κ n μ ξ =
      ((Fᵀ * (auxHMatrix C κ n μ)⁻¹ * F).det ^ (Fintype.card P : ℝ)⁻¹) *
        (1 + (κ / ((n : ℝ) * (Fintype.card P : ℝ))) *
          ∑ x : X,
            ((auxHMatrix C κ n μ)⁻¹ x ⬝ᵥ
              ((F * (Fᵀ * (auxHMatrix C κ n μ)⁻¹ * F)⁻¹ * Fᵀ) *ᵥ
                (fun y ↦ (auxHMatrix C κ n μ)⁻¹ y x))) *
              ((ξ x - μ x) / (μ x) ^ 2)) := by
  let H := auxHMatrix C κ n μ
  let M := infoMatrix C F κ n μ
  have hM_pd : M.PosDef := posDef_infoMatrix_of_mem_posDesignSet hC hκ hμ hF
  have hM_eq : M = Fᵀ * H⁻¹ * F := infoMatrix_eq_auxHMatrix_inv_of_mem_posDesignSet C F κ n hμ
  have hd_eq : dRootCriterion M = (Fᵀ * H⁻¹ * F).det ^ (Fintype.card P : ℝ)⁻¹ := by
    rw [dRootCriterion_of_posSemidef hM_pd.posSemidef, hM_eq]
  rw [linearTaylorApprox_def, matrixGrad_dRootCriterion hM_pd]
  have hterm : ∀ x : X,
      ((((Fintype.card P : ℝ)⁻¹ * dRootCriterion M) • M⁻¹ *
        partialInfoMatrix C F κ n μ x).trace) * (ξ x - μ x) =
      dRootCriterion M * ((κ / ((n : ℝ) * (Fintype.card P : ℝ))) *
        ((H⁻¹ x ⬝ᵥ ((F * (Fᵀ * H⁻¹ * F)⁻¹ * Fᵀ) *ᵥ (fun y ↦ H⁻¹ y x))) *
          ((ξ x - μ x) / (μ x) ^ 2))) := by
    intro x
    have hmid : Fᵀ * H⁻¹ * coordDiagMatrix μ x * H⁻¹ * F =
        ((μ x) ^ 2)⁻¹ • Matrix.vecMulVec (Fᵀ *ᵥ fun y ↦ H⁻¹ y x) (Fᵀ *ᵥ fun y ↦ H⁻¹ x y) := by
      calc Fᵀ * H⁻¹ * coordDiagMatrix μ x * H⁻¹ * F
          = Fᵀ * (H⁻¹ * coordDiagMatrix μ x * H⁻¹) * F := by simp only [Matrix.mul_assoc]
        _ = Fᵀ * (((μ x) ^ 2)⁻¹ • Matrix.vecMulVec (fun y ↦ H⁻¹ y x) (fun y ↦ H⁻¹ x y)) * F := by
              rw [mul_coordDiagMatrix_mul_eq_smul_vecMulVec]
        _ = ((μ x) ^ 2)⁻¹ • (Fᵀ * Matrix.vecMulVec (fun y ↦ H⁻¹ y x) (fun y ↦ H⁻¹ x y) * F) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = ((μ x) ^ 2)⁻¹ • Matrix.vecMulVec (Fᵀ *ᵥ fun y ↦ H⁻¹ y x) (Fᵀ *ᵥ fun y ↦ H⁻¹ x y) := by
              rw [transpose_mul_vecMulVec_mul]
    have htr_vec :
        (M⁻¹ * Matrix.vecMulVec (Fᵀ *ᵥ fun y ↦ H⁻¹ y x) (Fᵀ *ᵥ fun y ↦ H⁻¹ x y)).trace =
          H⁻¹ x ⬝ᵥ ((F * (Fᵀ * H⁻¹ * F)⁻¹ * Fᵀ) *ᵥ (fun y ↦ H⁻¹ y x)) := by
      change (M⁻¹ * Matrix.vecMulVec (Fᵀ *ᵥ fun y ↦ H⁻¹ y x) (Fᵀ *ᵥ H⁻¹ x)).trace = _
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm,
        ← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM_eq, Matrix.mul_assoc]
    change ((((Fintype.card P : ℝ)⁻¹ * dRootCriterion M) • M⁻¹ *
      ((κ / (n : ℝ)) • (Fᵀ * H⁻¹ * coordDiagMatrix μ x * H⁻¹ * F))).trace) * (ξ x - μ x) = _
    rw [hmid, smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, htr_vec]
    have hscale : (Fintype.card P : ℝ)⁻¹ * (κ / (n : ℝ)) =
        κ / ((n : ℝ) * (Fintype.card P : ℝ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [← hscale, div_eq_mul_inv (ξ x - μ x)]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [hd_eq]
  ring

/-- **Concave first-order Taylor overestimation on `Ξ`**: if `0 < κ < minEigenvalue C hC`, `1 ≤ n`,
`Φ` is concave and nonnegative on `{M | M.PosSemidef}`, `μ ∈ posDesignSet X n`, and `Φ` is
differentiable at `infoMatrix C F κ n μ`, then for every `ξ ∈ designPolytope X n`,
`Φ (infoMatrix C F κ n ξ) ≤ linearTaylorApprox Φ C F κ n μ ξ`. -/
theorem comp_infoMatrix_le_linearTaylorApprox [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {μ : X → ℝ} (hμ : μ ∈ posDesignSet X n)
    (hΦ_diff : DifferentiableAt ℝ Φ (infoMatrix C F κ n μ))
    {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) :
    Φ (infoMatrix C F κ n ξ) ≤ linearTaylorApprox Φ C F κ n μ ξ := by
  let g : (X → ℝ) → ℝ := fun ν ↦ Φ (infoMatrix C F κ n ν)
  have hg_conc : ConcaveOn ℝ (designPolytope X n) g :=
    concaveOn_comp_infoMatrix_of_nonneg hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  have hg_fderiv := hasFDerivAt_comp_infoMatrix_of_mem_posDesignSet hC_pd F hκ₀.le hμ hΦ_diff
  have hseg : HasDerivAt (fun α : ℝ ↦ μ + α • (ξ - μ)) (ξ - μ) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const (ξ - μ)).const_add μ).congr_deriv (one_smul _ _)
  have hseg0 : μ = μ + (0 : ℝ) • (ξ - μ) := by simp
  have hg_seg := hg_fderiv.comp_hasDerivAt_of_eq 0 hseg hseg0
  have hslope : Tendsto (fun α : ℝ ↦ (g (μ + α • (ξ - μ)) - g μ) / α) (𝓝[>] 0)
      (𝓝 ((∑ x : X, (ContinuousLinearMap.proj (R := ℝ) x).smulRight
        ((matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace))
          (ξ - μ))) :=
    hg_seg.tendsto_slope_zero_right.congr fun α ↦ by
      simp [g, smul_eq_mul, div_eq_inv_mul]
  have hev_le : ∀ᶠ α : ℝ in 𝓝[>] 0, g ξ - g μ ≤ (g (μ + α • (ξ - μ)) - g μ) / α := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    have hcomb_eq : (1 - α) • μ + α • ξ = μ + α • (ξ - μ) := by module
    have hineq := hg_conc.2 (posDesignSet_subset_designPolytope X n hμ) hξ
      (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
    rw [hcomb_eq] at hineq
    rw [le_div_iff₀ hα.1]
    simp only [smul_eq_mul] at hineq
    linarith
  have hdiff_le := ge_of_tendsto hslope hev_le
  rw [sum_apply] at hdiff_le
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
    smul_eq_mul] at hdiff_le
  rw [linearTaylorApprox_def]
  have hsum_comm : (∑ x : X, (ξ x - μ x) *
      (matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace) =
      ∑ x : X, (matrixGrad Φ (infoMatrix C F κ n μ) * partialInfoMatrix C F κ n μ x).trace *
        (ξ x - μ x) :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  linarith

/-- **Exact concave-envelope minimum on `Ξ^ε`**: for `0 < ε`, when `Φ` is concave and nonnegative
on `{M | M.PosSemidef}` and differentiable at `infoMatrix C F κ n μ` for every
`μ ∈ epsDesignPolytope X n ε`, `Φ(M(ξ))` is the least element of
`{linearTaylorApprox Φ C F κ n μ ξ | μ ∈ epsDesignPolytope X n ε}` for every
`ξ ∈ epsDesignPolytope X n ε`. -/
theorem isLeast_linearTaylorApprox_on_epsDesignPolytope [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {ε : ℝ} (hε : 0 < ε)
    (hΦ_diff : ∀ μ ∈ epsDesignPolytope X n ε, DifferentiableAt ℝ Φ (infoMatrix C F κ n μ))
    {ξ : X → ℝ} (hξ : ξ ∈ epsDesignPolytope X n ε) :
    IsLeast ((fun μ ↦ linearTaylorApprox Φ C F κ n μ ξ) '' epsDesignPolytope X n ε)
      (Φ (infoMatrix C F κ n ξ)) := by
  refine ⟨⟨ξ, hξ, linearTaylorApprox_self Φ C F κ n ξ⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact comp_infoMatrix_le_linearTaylorApprox hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
    (epsDesignPolytope_subset_posDesignSet hε hμ) (hΦ_diff μ hμ)
    (mem_epsDesignPolytope_iff.mp hξ).1

/-- Infimum representation `Φ(M(ξ)) = sInf ((fun μ ↦ linearTaylorApprox Φ C F κ n μ ξ) '' Ξ^ε)` for
`0 < ε` and `ξ ∈ epsDesignPolytope X n ε`. -/
theorem comp_infoMatrix_eq_sInf_linearTaylorApprox [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {ε : ℝ} (hε : 0 < ε)
    (hΦ_diff : ∀ μ ∈ epsDesignPolytope X n ε, DifferentiableAt ℝ Φ (infoMatrix C F κ n μ))
    {ξ : X → ℝ} (hξ : ξ ∈ epsDesignPolytope X n ε) :
    Φ (infoMatrix C F κ n ξ) =
      sInf ((fun μ ↦ linearTaylorApprox Φ C F κ n μ ξ) '' epsDesignPolytope X n ε) :=
  (isLeast_linearTaylorApprox_on_epsDesignPolytope hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg hε hΦ_diff
    hξ).csInf_eq.symm

end TaylorEnvelope

/-! ### 3. Kelley's Cutting-Plane LP Algorithm and `ε → 0⁺` Convergence -/

section NonemptyEpsPolytope

variable {X : Type*} [Fintype X]

/-- For `1 ≤ n`, `epsDesignPolytope X n ε` is nonempty if and only if `n ≤ Fintype.card X` and
`ε ≤ (Fintype.card X : ℝ)⁻¹`. -/
theorem nonempty_epsDesignPolytope_iff {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} :
    (epsDesignPolytope X n ε).Nonempty ↔ n ≤ Fintype.card X ∧ ε ≤ (Fintype.card X : ℝ)⁻¹ := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun ⟨hcard, hε⟩ ↦ ?_⟩
  · obtain ⟨hξ_poly, hξ_ge⟩ := mem_epsDesignPolytope_iff.mp hξ
    have hcard : n ≤ Fintype.card X := (nonempty_designPolytope_iff hn).mp ⟨ξ, hξ_poly⟩
    have hX_pos : (0 : ℝ) < Fintype.card X :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hn.trans hcard))
    have hsum_le : (Fintype.card X : ℝ) * ε ≤ 1 := by
      calc (Fintype.card X : ℝ) * ε
          = ∑ _ : X, ε := by simp
        _ ≤ ∑ x : X, ξ x := Finset.sum_le_sum fun x _ ↦ hξ_ge x
        _ = 1 := sum_eq_one_of_mem_designPolytope hξ_poly
    refine ⟨hcard, ?_⟩
    rw [← one_div, le_div_iff₀' hX_pos]
    exact hsum_le
  · exact ⟨uniformDesign X, mem_epsDesignPolytope_iff.mpr
      ⟨uniformDesign_mem_designPolytope hn hcard, fun x ↦ by rw [uniformDesign_apply]; exact hε⟩⟩

end NonemptyEpsPolytope

section CuttingPlaneAlgorithm

variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]

/-- Piecewise-linear cutting-plane upper model
`m_k(ξ) = min_{μ ∈ Ξ_k} linearTaylorApprox Φ C F κ n μ ξ` associated with a nonempty finite set of
support designs `Ξ_k : Finset (X → ℝ)`. -/
def cuttingPlaneModel (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (Ξ_k : Finset (X → ℝ)) (hΞk : Ξ_k.Nonempty) (ξ : X → ℝ) : ℝ :=
  Ξ_k.inf' hΞk (fun μ ↦ linearTaylorApprox Φ C F κ n μ ξ)

theorem cuttingPlaneModel_def (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (Ξ_k : Finset (X → ℝ)) (hΞk : Ξ_k.Nonempty) (ξ : X → ℝ) :
    cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ =
      Ξ_k.inf' hΞk (fun μ ↦ linearTaylorApprox Φ C F κ n μ ξ) := by rfl

/-- `cuttingPlaneModel Φ C F κ n Ξ_k hΞk` is continuous on `X → ℝ`. -/
theorem continuous_cuttingPlaneModel (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (Ξ_k : Finset (X → ℝ)) (hΞk : Ξ_k.Nonempty) :
    Continuous (cuttingPlaneModel Φ C F κ n Ξ_k hΞk) := by
  have hlin : ∀ μ : X → ℝ, Continuous (linearTaylorApprox Φ C F κ n μ) := fun μ ↦ by
    change Continuous (fun ξ ↦ linearTaylorApprox Φ C F κ n μ ξ)
    simp only [linearTaylorApprox_def]
    fun_prop
  induction hΞk using Finset.Nonempty.cons_induction with
  | singleton μ =>
    have heq : cuttingPlaneModel Φ C F κ n {μ} (Finset.singleton_nonempty μ) =
        linearTaylorApprox Φ C F κ n μ := by
      ext ξ; rw [cuttingPlaneModel_def, Finset.inf'_singleton]
    rw [heq]
    exact hlin μ
  | cons μ s hμs hne ih =>
    have heq : cuttingPlaneModel Φ C F κ n (Finset.cons μ s hμs) (Finset.cons_nonempty hμs) =
        fun ξ ↦ min (linearTaylorApprox Φ C F κ n μ ξ)
          (cuttingPlaneModel Φ C F κ n s hne ξ) := by
      ext ξ; rw [cuttingPlaneModel_def, Finset.inf'_cons, cuttingPlaneModel_def]
    rw [heq]
    exact (hlin μ).min ih

/-- `cuttingPlaneModel Φ C F κ n Ξ_k hΞk` is concave on `epsDesignPolytope X n ε`. -/
theorem concaveOn_cuttingPlaneModel (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (Ξ_k : Finset (X → ℝ)) (hΞk : Ξ_k.Nonempty) (ε : ℝ) :
    ConcaveOn ℝ (epsDesignPolytope X n ε) (cuttingPlaneModel Φ C F κ n Ξ_k hΞk) := by
  refine ⟨convex_epsDesignPolytope X n ε, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  conv_rhs => rw [cuttingPlaneModel_def]
  rw [Finset.le_inf'_iff]
  intro μ hμ
  have h1 : cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ₁ ≤ linearTaylorApprox Φ C F κ n μ ξ₁ :=
    Finset.inf'_le _ hμ
  have h2 : cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ₂ ≤ linearTaylorApprox Φ C F κ n μ ξ₂ :=
    Finset.inf'_le _ hμ
  have haff : linearTaylorApprox Φ C F κ n μ (a • ξ₁ + b • ξ₂) =
      a * linearTaylorApprox Φ C F κ n μ ξ₁ + b * linearTaylorApprox Φ C F κ n μ ξ₂ := by
    simp only [linearTaylorApprox_eq_intercept_add_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc taylorIntercept Φ C F κ n μ +
            ∑ x : X, taylorSlope Φ C F κ n μ x * (a * ξ₁ x + b * ξ₂ x)
        = (a + b) * taylorIntercept Φ C F κ n μ +
            (a * ∑ x : X, taylorSlope Φ C F κ n μ x * ξ₁ x) +
            (b * ∑ x : X, taylorSlope Φ C F κ n μ x * ξ₂ x) := by
          rw [hab, one_mul, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      _ = a * (taylorIntercept Φ C F κ n μ + ∑ x : X, taylorSlope Φ C F κ n μ x * ξ₁ x) +
            b * (taylorIntercept Φ C F κ n μ + ∑ x : X, taylorSlope Φ C F κ n μ x * ξ₂ x) := by
          ring
  rw [haff]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Whenever `epsDesignPolytope X n ε` is nonempty, `cuttingPlaneModel Φ C F κ n Ξ_k hΞk` attains
its maximum on `epsDesignPolytope X n ε`. -/
theorem exists_isMaxOn_cuttingPlaneModel (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (Ξ_k : Finset (X → ℝ)) (hΞk : Ξ_k.Nonempty) {ε : ℝ}
    (hne : (epsDesignPolytope X n ε).Nonempty) :
    ∃ ξ_k ∈ epsDesignPolytope X n ε,
      IsMaxOn (cuttingPlaneModel Φ C F κ n Ξ_k hΞk) (epsDesignPolytope X n ε) ξ_k :=
  (isCompact_epsDesignPolytope X n ε).exists_isMaxOn hne
    (continuous_cuttingPlaneModel Φ C F κ n Ξ_k hΞk).continuousOn

/-- Adding cuts to `Ξ_k` shrinks `cuttingPlaneModel` pointwise: `Ξ₁ ⊆ Ξ₂` implies
`cuttingPlaneModel ... Ξ₂ ≤ cuttingPlaneModel ... Ξ₁`. -/
theorem cuttingPlaneModel_anti_finset (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) {Ξ₁ Ξ₂ : Finset (X → ℝ)}
    (hΞ₁ : Ξ₁.Nonempty) (hΞ₂ : Ξ₂.Nonempty) (hsub : Ξ₁ ⊆ Ξ₂) (ξ : X → ℝ) :
    cuttingPlaneModel Φ C F κ n Ξ₂ hΞ₂ ξ ≤ cuttingPlaneModel Φ C F κ n Ξ₁ hΞ₁ ξ := by
  rw [cuttingPlaneModel_def, cuttingPlaneModel_def]
  exact Finset.inf'_mono (fun μ ↦ linearTaylorApprox Φ C F κ n μ ξ) hsub hΞ₁

/-- **Pointwise upper-bound property of `cuttingPlaneModel`**: if `0 < κ < minEigenvalue C hC`,
`1 ≤ n`, `Φ` is concave and nonnegative on `{M | M.PosSemidef}`, and every cut point `μ ∈ Ξ_k` lies
in `posDesignSet X n` with `Φ` differentiable at `infoMatrix C F κ n μ`, then
`Φ (infoMatrix C F κ n ξ) ≤ cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ` for all `ξ ∈ designPolytope X n`.
-/
theorem comp_infoMatrix_le_cuttingPlaneModel [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {Ξ_k : Finset (X → ℝ)} (hΞk : Ξ_k.Nonempty)
    (hΞ_pos : ∀ μ ∈ Ξ_k, μ ∈ posDesignSet X n)
    (hΦ_diff : ∀ μ ∈ Ξ_k, DifferentiableAt ℝ Φ (infoMatrix C F κ n μ))
    {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) :
    Φ (infoMatrix C F κ n ξ) ≤ cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ := by
  rw [cuttingPlaneModel_def, Finset.le_inf'_iff]
  intro μ hμ
  exact comp_infoMatrix_le_linearTaylorApprox hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
    (hΞ_pos μ hμ) (hΦ_diff μ hμ) hξ

/-- **Epigraph linear-program equivalence**: for `0 < ε` and a nonnegative concave criterion `Φ`
differentiable at `infoMatrix C F κ n μ` for every `μ ∈ Ξ_k ⊆ epsDesignPolytope X n ε`, maximizing
`t` over `(t, ξ)` subject to `0 ≤ t`, `∀ μ ∈ Ξ_k, t ≤ linearTaylorApprox Φ C F κ n μ ξ`, and
`ξ ∈ epsDesignPolytope X n ε` is equivalent to `ξ_k` maximizing `cuttingPlaneModel` on
`epsDesignPolytope X n ε` with `t_k = cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ_k`. -/
theorem isMaxOn_epigraph_cuttingPlaneModel [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {ε : ℝ} (hε : 0 < ε) {Ξ_k : Finset (X → ℝ)} (hΞk : Ξ_k.Nonempty)
    (hΞ_sub : (↑Ξ_k : Set (X → ℝ)) ⊆ epsDesignPolytope X n ε)
    (hΦ_diff : ∀ μ ∈ Ξ_k, DifferentiableAt ℝ Φ (infoMatrix C F κ n μ))
    (t_k : ℝ) (ξ_k : X → ℝ) :
    let lpFeasible : Set (ℝ × (X → ℝ)) :=
      {p | 0 ≤ p.1 ∧ (∀ μ ∈ Ξ_k, p.1 ≤ linearTaylorApprox Φ C F κ n μ p.2) ∧
        p.2 ∈ epsDesignPolytope X n ε}
    ((t_k, ξ_k) ∈ lpFeasible ∧ IsMaxOn Prod.fst lpFeasible (t_k, ξ_k)) ↔
      (ξ_k ∈ epsDesignPolytope X n ε ∧
        t_k = cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ_k ∧
        IsMaxOn (cuttingPlaneModel Φ C F κ n Ξ_k hΞk) (epsDesignPolytope X n ε) ξ_k) := by
  intro lpFeasible
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  have hmodel_nonneg : ∀ ξ ∈ epsDesignPolytope X n ε,
      0 ≤ cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ := fun ξ hξ ↦ by
    have hξ_poly : ξ ∈ designPolytope X n := (mem_epsDesignPolytope_iff.mp hξ).1
    have h0 : 0 ≤ Φ (infoMatrix C F κ n ξ) :=
      hΦ_nonneg (posSemidef_infoMatrix hC_pd F hκ₀.le hξ_poly)
    exact h0.trans (comp_infoMatrix_le_cuttingPlaneModel hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg hΞk
      (fun μ hμ ↦ epsDesignPolytope_subset_posDesignSet hε (hΞ_sub hμ)) hΦ_diff hξ_poly)
  have hmem_self : ∀ ξ ∈ epsDesignPolytope X n ε,
      (cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ, ξ) ∈ lpFeasible := fun ξ hξ ↦
    ⟨hmodel_nonneg ξ hξ, fun μ hμ ↦ Finset.inf'_le _ hμ, hξ⟩
  refine ⟨fun ⟨⟨_, hcuts, hξk⟩, hmax⟩ ↦ ?_, fun ⟨hξk, htk, hmax⟩ ↦ ?_⟩
  · have hle : t_k ≤ cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ_k :=
      (Finset.le_inf'_iff hΞk _).mpr hcuts
    have hge : cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ_k ≤ t_k :=
      hmax (hmem_self ξ_k hξk)
    have heq : t_k = cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ_k := le_antisymm hle hge
    refine ⟨hξk, heq, fun ξ hξ ↦ ?_⟩
    exact heq ▸ hmax (hmem_self ξ hξ)
  · refine ⟨⟨htk ▸ hmodel_nonneg ξ_k hξk,
      fun μ hμ ↦ htk ▸ Finset.inf'_le _ hμ, hξk⟩, ?_⟩
    rintro ⟨t, ξ⟩ ⟨-, hcuts, hξ⟩
    calc t ≤ cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ := (Finset.le_inf'_iff hΞk _).mpr hcuts
      _ ≤ cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ_k := hmax hξ
      _ = t_k := htk.symm

/-- **Upper sandwich bound**: for `0 < ε` and `Ξ_k ⊆ epsDesignPolytope X n ε`, the optimal value of
`Φ ∘ infoMatrix` on `epsDesignPolytope X n ε` is bounded above by the optimal value `t^{(k)}` of
`cuttingPlaneModel Φ C F κ n Ξ_k hΞk` on `epsDesignPolytope X n ε`. -/
theorem sSup_epsDesignPolytope_le_sSup_cuttingPlaneModel [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {ε : ℝ} (hε : 0 < ε) {Ξ_k : Finset (X → ℝ)} (hΞk : Ξ_k.Nonempty)
    (hΞ_sub : (↑Ξ_k : Set (X → ℝ)) ⊆ epsDesignPolytope X n ε)
    (hΦ_diff : ∀ μ ∈ Ξ_k, DifferentiableAt ℝ Φ (infoMatrix C F κ n μ)) :
    sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' epsDesignPolytope X n ε) ≤
      sSup (cuttingPlaneModel Φ C F κ n Ξ_k hΞk '' epsDesignPolytope X n ε) := by
  have ⟨μ₀, hμ₀⟩ := hΞk
  have hne_img : ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' epsDesignPolytope X n ε).Nonempty :=
    ⟨_, mem_image_of_mem _ (hΞ_sub hμ₀)⟩
  have hbdd_cp : BddAbove (cuttingPlaneModel Φ C F κ n Ξ_k hΞk '' epsDesignPolytope X n ε) :=
    ((isCompact_epsDesignPolytope X n ε).image
      (continuous_cuttingPlaneModel Φ C F κ n Ξ_k hΞk)).bddAbove
  refine csSup_le hne_img ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  calc Φ (infoMatrix C F κ n ξ)
      ≤ cuttingPlaneModel Φ C F κ n Ξ_k hΞk ξ :=
        comp_infoMatrix_le_cuttingPlaneModel hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg hΞk
          (fun μ hμ ↦ epsDesignPolytope_subset_posDesignSet hε (hΞ_sub hμ)) hΦ_diff
          (mem_epsDesignPolytope_iff.mp hξ).1
    _ ≤ sSup (cuttingPlaneModel Φ C F κ n Ξ_k hΞk '' epsDesignPolytope X n ε) :=
        le_csSup hbdd_cp (mem_image_of_mem _ hξ)

/-- **Absolute `δ`-stopping optimality guarantee**: if the gap
`t^{(k)} - max_{ξ ∈ Ξ_k} Φ(M(ξ))` is strictly less than `δ`, then the suboptimality of
`max_{ξ ∈ Ξ_k} Φ(M(ξ))` relative to `sup_{ξ ∈ Ξ^ε} Φ(M(ξ))` is strictly less than `δ`. -/
theorem sSup_epsDesignPolytope_sub_lt_of_gap_lt [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {ε : ℝ} (hε : 0 < ε) {Ξ_k : Finset (X → ℝ)} (hΞk : Ξ_k.Nonempty)
    (hΞ_sub : (↑Ξ_k : Set (X → ℝ)) ⊆ epsDesignPolytope X n ε)
    (hΦ_diff : ∀ μ ∈ Ξ_k, DifferentiableAt ℝ Φ (infoMatrix C F κ n μ)) {δ : ℝ}
    (hgap : sSup (cuttingPlaneModel Φ C F κ n Ξ_k hΞk '' epsDesignPolytope X n ε) -
      Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) < δ) :
    sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' epsDesignPolytope X n ε) -
      Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) < δ := by
  have hup := sSup_epsDesignPolytope_le_sSup_cuttingPlaneModel hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
    hε hΞk hΞ_sub hΦ_diff
  linarith

/-- **Near-optimal iterate extraction under `δ`-stopping**: when the cutting-plane gap is strictly
less than `δ`, there exists a cut point `ξ_best ∈ Ξ_k` maximizing `Φ ∘ infoMatrix` over `Ξ_k`
whose criterion value is within `δ` of `sup_{ξ ∈ Ξ^ε} Φ(M(ξ))`. -/
theorem exists_mem_cuts_sSup_sub_lt_of_gap_lt [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {ε : ℝ} (hε : 0 < ε) {Ξ_k : Finset (X → ℝ)} (hΞk : Ξ_k.Nonempty)
    (hΞ_sub : (↑Ξ_k : Set (X → ℝ)) ⊆ epsDesignPolytope X n ε)
    (hΦ_diff : ∀ μ ∈ Ξ_k, DifferentiableAt ℝ Φ (infoMatrix C F κ n μ)) {δ : ℝ}
    (hgap : sSup (cuttingPlaneModel Φ C F κ n Ξ_k hΞk '' epsDesignPolytope X n ε) -
      Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) < δ) :
    ∃ ξ_best ∈ Ξ_k,
      IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (↑Ξ_k) ξ_best ∧
      sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' epsDesignPolytope X n ε) -
        Φ (infoMatrix C F κ n ξ_best) < δ := by
  obtain ⟨ξ_best, hmem, hsup_eq⟩ :=
    Finset.exists_mem_eq_sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ))
  have hlt := sSup_epsDesignPolytope_sub_lt_of_gap_lt hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg hε hΞk
    hΞ_sub hΦ_diff hgap
  refine ⟨ξ_best, hmem, fun ξ hξ ↦ ?_, hsup_eq ▸ hlt⟩
  change Φ (infoMatrix C F κ n ξ) ≤ Φ (infoMatrix C F κ n ξ_best)
  rw [← hsup_eq]
  exact Finset.le_sup' (fun ν ↦ Φ (infoMatrix C F κ n ν)) hξ

/-- **Relative stopping optimality guarantee**: if `0 < Φ^{(k)}` and the relative gap
`(t^{(k)} - Φ^{(k)}) / Φ^{(k)} ≤ τ` holds (such as `τ = 10⁻⁴`), then
`sup_{ξ ∈ Ξ^ε} Φ(M(ξ)) - Φ^{(k)} ≤ τ * Φ^{(k)}`. -/
theorem sSup_epsDesignPolytope_sub_le_of_rel_gap_le [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {ε : ℝ} (hε : 0 < ε) {Ξ_k : Finset (X → ℝ)} (hΞk : Ξ_k.Nonempty)
    (hΞ_sub : (↑Ξ_k : Set (X → ℝ)) ⊆ epsDesignPolytope X n ε)
    (hΦ_diff : ∀ μ ∈ Ξ_k, DifferentiableAt ℝ Φ (infoMatrix C F κ n μ))
    (hpos : 0 < Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ))) {τ : ℝ}
    (hrel : (sSup (cuttingPlaneModel Φ C F κ n Ξ_k hΞk '' epsDesignPolytope X n ε) -
      Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ))) /
        Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) ≤ τ) :
    sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' epsDesignPolytope X n ε) -
      Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) ≤
        τ * Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) := by
  have hup := sSup_epsDesignPolytope_le_sSup_cuttingPlaneModel hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
    hε hΞk hΞ_sub hΦ_diff
  have hmul := (div_le_iff₀ hpos).mp hrel
  linarith

end CuttingPlaneAlgorithm

section SupInsertCuts

variable {X P : Type*} [Fintype X] [DecidableEq X]

/-- **Iterative lower-bound update**: inserting a new iterate `ξ_k` into `Ξ_k` updates the best
cut criterion value via `max (Ξ_k.sup' hΞk (Φ ∘ M)) (Φ (M(ξ_k)))`. -/
theorem sup_insert_comp_infoMatrix [DecidableEq (X → ℝ)] (Φ : Matrix P P ℝ → ℝ)
    (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (Ξ_k : Finset (X → ℝ))
    (hΞk : Ξ_k.Nonempty) (ξ_k : X → ℝ) :
    (insert ξ_k Ξ_k).sup' (Finset.insert_nonempty ξ_k Ξ_k)
        (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) =
      max (Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ))) (Φ (infoMatrix C F κ n ξ_k)) := by
  rw [Finset.sup'_insert hΞk, max_comm]

end SupInsertCuts

section EpsConvergence

variable {X P : Type*} [Fintype X] [DecidableEq X] [Finite P]

/-- **Lower sandwich bound**: when `C.PosDef`, `0 < κ`, `1 ≤ n`, `Φ` is continuous on
`{M | M.PosSemidef}`, and `Ξ_k ⊆ epsDesignPolytope X n ε`, the best cut value
`Ξ_k.sup' hΞk (fun ξ ↦ Φ (M(ξ)))` is bounded above by the supremum over `epsDesignPolytope X n ε`.
-/
theorem sup_cuts_le_sSup_epsDesignPolytope {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ {M : Matrix P P ℝ | M.PosSemidef}) {ε : ℝ}
    {Ξ_k : Finset (X → ℝ)} (hΞk : Ξ_k.Nonempty)
    (hΞ_sub : (↑Ξ_k : Set (X → ℝ)) ⊆ epsDesignPolytope X n ε) :
    Ξ_k.sup' hΞk (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) ≤
      sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' epsDesignPolytope X n ε) := by
  have hf_cont : ContinuousOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (epsDesignPolytope X n ε) :=
    (continuousOn_comp_infoMatrix hC F hκ hn hΦ_cont).mono fun _ h ↦
      (mem_epsDesignPolytope_iff.mp h).1
  have hbdd : BddAbove ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' epsDesignPolytope X n ε) :=
    ((isCompact_epsDesignPolytope X n ε).image_of_continuousOn hf_cont).bddAbove
  exact Finset.sup'_le hΞk _ fun ξ hξ ↦ le_csSup hbdd (mem_image_of_mem _ (hΞ_sub hξ))

/-- **Convergence of `ε`-restricted optimal values as `ε → 0⁺`**: when `C.PosDef`, `0 < κ`,
`1 ≤ n`, `n ≤ Fintype.card X`, and `Φ` is continuous on `{M | M.PosSemidef}`, the supremum of
`ξ ↦ Φ(M(ξ))` over `epsDesignPolytope X n ε` converges to the supremum over `designPolytope X n` as
`ε → 0⁺`. -/
theorem tendsto_sSup_epsDesignPolytope_nhdsGT {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : n ≤ Fintype.card X) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ {M : Matrix P P ℝ | M.PosSemidef}) :
    Tendsto (fun ε : ℝ ↦ sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' epsDesignPolytope X n ε))
      (𝓝[>] 0)
      (𝓝 (sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' designPolytope X n))) := by
  let f : (X → ℝ) → ℝ := fun ξ ↦ Φ (infoMatrix C F κ n ξ)
  have hf_cont : ContinuousOn f (designPolytope X n) :=
    continuousOn_comp_infoMatrix hC F hκ hn hΦ_cont
  have hbdd_poly : BddAbove (f '' designPolytope X n) :=
    ((isCompact_designPolytope X n).image_of_continuousOn hf_cont).bddAbove
  obtain ⟨ξ_star, hξ_star, hmax_star⟩ :=
    exists_isMaxOn_comp_infoMatrix hC F hκ hn hcard hΦ_cont
  have hsSup_eq : sSup (f '' designPolytope X n) = f ξ_star := by
    apply le_antisymm
    · refine csSup_le ⟨f ξ_star, mem_image_of_mem f hξ_star⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hmax_star hξ
    · exact le_csSup hbdd_poly (mem_image_of_mem f hξ_star)
  rw [hsSup_eq]
  have hX_pos : (0 : ℝ) < Fintype.card X :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hn.trans hcard))
  have hu_mem : uniformDesign X ∈ designPolytope X n :=
    uniformDesign_mem_designPolytope hn hcard
  let γ : ℝ → (X → ℝ) := fun ε ↦
    (1 - (Fintype.card X : ℝ) * ε) • ξ_star + ((Fintype.card X : ℝ) * ε) • uniformDesign X
  have hγ_mem_eps : ∀ ε ∈ Ioo (0 : ℝ) (Fintype.card X : ℝ)⁻¹,
      γ ε ∈ epsDesignPolytope X n ε := by
    intro ε hε
    have ht_pos : 0 < (Fintype.card X : ℝ) * ε := mul_pos hX_pos hε.1
    have ht_lt : (Fintype.card X : ℝ) * ε < 1 :=
      (mul_lt_mul_of_pos_left hε.2 hX_pos).trans_eq (mul_inv_cancel₀ hX_pos.ne')
    refine mem_epsDesignPolytope_iff.mpr
      ⟨convex_designPolytope X n hξ_star hu_mem (sub_nonneg.mpr ht_lt.le) ht_pos.le
        (sub_add_cancel 1 _), fun x ↦ ?_⟩
    simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniformDesign_apply]
    have hnn : 0 ≤ (1 - (Fintype.card X : ℝ) * ε) * ξ_star x :=
      mul_nonneg (sub_nonneg.mpr ht_lt.le) (nonneg_of_mem_designPolytope hξ_star x)
    have hcancel : ((Fintype.card X : ℝ) * ε) * (Fintype.card X : ℝ)⁻¹ = ε := by
      rw [mul_right_comm, mul_inv_cancel₀ hX_pos.ne', one_mul]
    linarith
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝[designPolytope X n] ξ_star) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ ?_ ?_
    · rw [tendsto_pi_nhds]
      intro x
      have hlim : (1 - (Fintype.card X : ℝ) * 0) * ξ_star x +
          ((Fintype.card X : ℝ) * 0) * uniformDesign X x = ξ_star x := by ring
      rw [← hlim]
      have ht : Tendsto (fun ε : ℝ ↦ (Fintype.card X : ℝ) * ε) (𝓝[>] 0)
          (𝓝 ((Fintype.card X : ℝ) * 0)) :=
        (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
      exact ((tendsto_const_nhds.sub ht).mul tendsto_const_nhds).add (ht.mul tendsto_const_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hX_pos)] with ε hε
      exact (mem_epsDesignPolytope_iff.mp (hγ_mem_eps ε hε)).1
  have hfγ_tend : Tendsto (fun ε : ℝ ↦ f (γ ε)) (𝓝[>] 0) (𝓝 (f ξ_star)) :=
    (hf_cont ξ_star hξ_star).tendsto.comp hγ_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfγ_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hX_pos)] with ε hε
    have hbdd_eps : BddAbove (f '' epsDesignPolytope X n ε) :=
      hbdd_poly.mono (image_mono fun _ h ↦ (mem_epsDesignPolytope_iff.mp h).1)
    exact le_csSup hbdd_eps (mem_image_of_mem f (hγ_mem_eps ε hε))
  · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hX_pos)] with ε hε
    refine csSup_le ⟨f (γ ε), mem_image_of_mem f (hγ_mem_eps ε hε)⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hmax_star (mem_epsDesignPolytope_iff.mp hξ).1

end EpsConvergence

end Papers.arxiv_2103_02989
