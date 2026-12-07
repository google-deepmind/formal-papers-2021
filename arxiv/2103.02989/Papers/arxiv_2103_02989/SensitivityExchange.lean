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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_02989.VirtualNoise
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.LogDet
import PaperLib.LinearAlgebra.Matrix.BlockBorder
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Directional Sensitivity Functions, Correlated Schur Updates, and the BKSF Exchange Algorithm

This module formalizes the matrix-gradient calculus of standard optimality criteria, the
uncorrelated and correlated D- and A-optimality sensitivity functions, the exact rank-one Schur
complement update of Fisher information matrices, and the Brimkulov–Krug–Savanov–Fedorov (BKSF)
single-point exchange algorithm on finite design grids, following Pázman, Hainy, and Müller
(`arXiv:2103.02989v3`, Section 2.2 and Appendices A.3–A.4):

1. **Canonical matrix gradient and standard D- and A-criteria**: equips `Matrix P P ℝ` with
   Mathlib's `L∞` operator norm (`open scoped Matrix.Norms.Operator`), defines the trace-paired
   matrix gradient `matrixGrad Φ M` with `fderiv ℝ Φ M Δ = (matrixGrad Φ M * Δ).trace`, and
   establishes concavity, differentiability, and closed-form gradients for `logDetCriterion`
   (`Φ_D(M) = log det M`, `∇ Φ_D(M) = M⁻¹`) and `negTraceInvCriterion`
   (`Φ_A(M) = -tr(M⁻¹)`, `∇ Φ_A(M) = M⁻¹ * M⁻¹`).
2. **Uncorrelated directional sensitivity functions**: defines one-point design weights
   `pointDesign` and the general directional sensitivity `uncorrSensitivity`, proves that
   `uncorrSensitivity` is both the derivative at `0` and the right-hand difference-quotient limit
   along `(1 - α) M_ξ + α M_{ξ_{x₀}}`, and specializes to D- and A-optimality together with the
   Brimkulov–Fedorov normalized prediction variance identity.
3. **Correlated conditional variance, regressor residual, and rank-one Schur updates**: defines
   `crossCovVec`, `condVar` (`σ̃²(x₀)`), `condRegResidual` (`f̃(x₀)`), `corrDSensitivity`, and
   `corrASensitivity`; proves strict positivity `0 < condVar C T x₀` for `C.PosDef` and `x₀ ∉ T`;
   derives the exact rank-one Schur update
   `exactInfoMatrix C F (insert x₀ T) = exactInfoMatrix C F T + σ̃²(x₀)⁻¹ • f̃(x₀) f̃(x₀)ᵀ`; and
   proves Fedorov's exact determinant increase factor theorem together with the exact
   Sherman–Morrison A-criterion one-point improvement identity.
4. **Fedorov's BKSF exchange algorithm (`Algorithm 1`)**: models the drop/add step
   (`bksfSensDrop`, `bksfDropPoint`, `bksfCandidates`, `bksfSensAdd`, `bksfAddPoint`,
   `bksfNextDesign`, `bksfAbort`) and iterated trajectory (`bksfIter`, `bksfSeq`), proving
   cardinality preservation, `bksfSensDrop ≤ bksfSensAdd`, local 1-exchange optimality upon
   termination, strict D-criterion determinant ascent on every non-aborting step, and finite
   termination in at most `(Fintype.card X).choose n` steps, accompanied by a non-diagonal
   correlated multi-parameter inhabitation witness.

## Main declarations

- `Papers.«arxiv-2103.02989».matrixGrad`,
  `Papers.«arxiv-2103.02989».fderiv_eq_trace_matrixGrad_mul`,
  `Papers.«arxiv-2103.02989».matrixGrad_eq_of_hasFDerivAt_trace`.
- `Papers.«arxiv-2103.02989».logDetCriterion`,
  `Papers.«arxiv-2103.02989».strictConcaveOn_logDetCriterion`,
  `Papers.«arxiv-2103.02989».concaveOn_logDetCriterion`,
  `Papers.«arxiv-2103.02989».differentiableAt_logDetCriterion`,
  `Papers.«arxiv-2103.02989».matrixGrad_logDetCriterion`.
- `Papers.«arxiv-2103.02989».negTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».concaveOn_negTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».differentiableAt_negTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».matrixGrad_negTraceInvCriterion`.
- `Papers.«arxiv-2103.02989».pointDesign`, `Papers.«arxiv-2103.02989».uncorrInfoMatrix_pointDesign`,
  `Papers.«arxiv-2103.02989».uncorrSensitivity`,
  `Papers.«arxiv-2103.02989».hasDerivAt_uncorrInfoMatrix_segment`,
  `Papers.«arxiv-2103.02989».tendsto_uncorrInfoMatrix_slope_nhdsGT`,
  `Papers.«arxiv-2103.02989».uncorrSensitivity_logDetCriterion`,
  `Papers.«arxiv-2103.02989».uncorrSensitivity_negTraceInvCriterion`.
- `Papers.«arxiv-2103.02989».crossCovVec`, `Papers.«arxiv-2103.02989».condVar`,
  `Papers.«arxiv-2103.02989».condVar_pos`, `Papers.«arxiv-2103.02989».condRegResidual`,
  `Papers.«arxiv-2103.02989».corrDSensitivity`, `Papers.«arxiv-2103.02989».corrASensitivity`,
  `Papers.«arxiv-2103.02989».exactInfoMatrix_insert`,
  `Papers.«arxiv-2103.02989».det_exactInfoMatrix_insert`,
  `Papers.«arxiv-2103.02989».negTraceInvCriterion_exactInfoMatrix_insert_sub`.
- `Papers.«arxiv-2103.02989».bksfSensDrop`, `Papers.«arxiv-2103.02989».bksfDropPoint`,
  `Papers.«arxiv-2103.02989».bksfCandidates`, `Papers.«arxiv-2103.02989».bksfSensAdd`,
  `Papers.«arxiv-2103.02989».bksfAddPoint`, `Papers.«arxiv-2103.02989».bksfNextDesign`,
  `Papers.«arxiv-2103.02989».bksfAbort`, `Papers.«arxiv-2103.02989».bksfIter`,
  `Papers.«arxiv-2103.02989».bksfSeq`,
  `Papers.«arxiv-2103.02989».card_bksfNextDesign`,
  `Papers.«arxiv-2103.02989».bksfSensDrop_le_bksfSensAdd`,
  `Papers.«arxiv-2103.02989».le_drop_of_bksfAbort`,
  `Papers.«arxiv-2103.02989».det_exactInfoMatrix_lt_bksfNextDesign`,
  `Papers.«arxiv-2103.02989».bksf_terminates_in_bounded_steps`.

## Source correspondence

Corresponds to `phm.tex` (`arXiv:2103.02989v3`):
- Section 2.2 (lines 209–217) and Appendix A.3 (`\label{eq:sensitivity_function_general}`,
  `\label{eq:sensitivity_function_D}`, `\label{eq:Brimkulov_function_D}`,
  `\label{eq:sensitivity_function_A}`, lines 948–990 and 1012–1018): `matrixGrad`,
  `logDetCriterion`, `negTraceInvCriterion`, `pointDesign`, `uncorrSensitivity`, and their
  D- and A-optimality specializations.
- Appendix A.3 (`\label{eq:sigma2_tilde}`, `\label{eq:f_tilde}`, `\label{eq:M_T}`, and the
  determinant factor statement at line 1010, lines 991–1024): `crossCovVec`, `condVar`,
  `condRegResidual`, `corrDSensitivity`, `corrASensitivity`, `exactInfoMatrix_insert`,
  `det_exactInfoMatrix_insert`, `negTraceInvCriterion_exactInfoMatrix_insert_sub`.
- Appendix A.4 (`\label{algo:BKSF}`, Algorithm 1, lines 1025–1063): `bksfSensDrop`,
  `bksfDropPoint`, `bksfCandidates`, `bksfSensAdd`, `bksfAddPoint`, `bksfNextDesign`, `bksfAbort`,
  `bksfIter`, `bksfSeq`, `det_exactInfoMatrix_lt_bksfNextDesign`,
  `bksf_terminates_in_bounded_steps`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02989

open Filter Set Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### 1. Canonical Matrix Gradient and Standard D- and A-Optimality Criteria -/

section MatrixGradBasic

variable {P : Type*} [DecidableEq P]

/-- Canonical trace-paired matrix gradient `∇_M Φ(M)` on `Matrix P P ℝ`, defined entrywise by
`(matrixGrad Φ M) i j = fderiv ℝ Φ M (Matrix.single j i 1)` so that the Fréchet derivative of `Φ`
satisfies `fderiv ℝ Φ M Δ = (matrixGrad Φ M * Δ).trace` for every perturbation `Δ` without
requiring symmetry of `M` or `Δ`. On symmetric matrices, this coincides with the entrywise partial
derivative matrix. -/
def matrixGrad (Φ : Matrix P P ℝ → ℝ) (M : Matrix P P ℝ) : Matrix P P ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ Φ M (Matrix.single j i 1)

theorem matrixGrad_def (Φ : Matrix P P ℝ → ℝ) (M : Matrix P P ℝ) :
    matrixGrad Φ M = Matrix.of fun i j ↦ fderiv ℝ Φ M (Matrix.single j i 1) := by rfl

@[simp, grind =]
theorem matrixGrad_apply (Φ : Matrix P P ℝ → ℝ) (M : Matrix P P ℝ) (i j : P) :
    matrixGrad Φ M i j = fderiv ℝ Φ M (Matrix.single j i 1) := by rfl

end MatrixGradBasic

section MatrixGradAndCriteria

variable {P : Type*} [Fintype P] [DecidableEq P]

private lemma trace_mul_single_one (G : Matrix P P ℝ) (i j : P) :
    (G * Matrix.single j i (1 : ℝ)).trace = G i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hki.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Trace representation of the Fréchet derivative: for any `Φ : Matrix P P ℝ → ℝ` and matrices
`M, Δ : Matrix P P ℝ`, `fderiv ℝ Φ M Δ = (matrixGrad Φ M * Δ).trace`. -/
theorem fderiv_eq_trace_matrixGrad_mul (Φ : Matrix P P ℝ → ℝ) (M Δ : Matrix P P ℝ) :
    fderiv ℝ Φ M Δ = (matrixGrad Φ M * Δ).trace := by
  have hsum : Δ = ∑ j : P, ∑ i : P, Δ j i • Matrix.single j i (1 : ℝ) := by
    ext k l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hbl; simp [hbl]
      · intro hl; exact (hl (Finset.mem_univ l)).elim
    · intro a _ hak
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hak]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  conv_lhs => rw [hsum]
  rw [map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    matrixGrad_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- If `Φ` is differentiable at `M`, its Fréchet derivative at `M` is the continuous linear map
`Δ ↦ (matrixGrad Φ M * Δ).trace`. -/
theorem hasFDerivAt_trace_matrixGrad_mul {Φ : Matrix P P ℝ → ℝ} {M : Matrix P P ℝ}
    (hΦ : DifferentiableAt ℝ Φ M) :
    HasFDerivAt Φ
      ((⟨Matrix.traceLinearMap P ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix P P ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix P P ℝ) (matrixGrad Φ M))) M := by
  refine hΦ.hasFDerivAt.congr_fderiv ?_
  ext Δ
  exact fderiv_eq_trace_matrixGrad_mul Φ M Δ

/-- Uniqueness of `matrixGrad`: if `HasFDerivAt Φ L M` and `L Δ = (G * Δ).trace` for all `Δ`,
then `matrixGrad Φ M = G`. -/
theorem matrixGrad_eq_of_hasFDerivAt_trace {Φ : Matrix P P ℝ → ℝ} {M G : Matrix P P ℝ}
    {L : Matrix P P ℝ →L[ℝ] ℝ} (hL : HasFDerivAt Φ L M)
    (htr : ∀ Δ : Matrix P P ℝ, L Δ = (G * Δ).trace) :
    matrixGrad Φ M = G := by
  ext i j
  rw [matrixGrad_apply, hL.fderiv, htr, trace_mul_single_one]

/-- Standard logarithmic D-optimality criterion `Φ_D(M) = Real.log M.det`. -/
def logDetCriterion (M : Matrix P P ℝ) : ℝ :=
  Real.log M.det

theorem logDetCriterion_def (M : Matrix P P ℝ) :
    logDetCriterion M = Real.log M.det := by rfl

@[simp, grind =]
theorem logDetCriterion_one : logDetCriterion (1 : Matrix P P ℝ) = 0 := by
  simp [logDetCriterion_def]

/-- `logDetCriterion` is strictly concave on the positive-definite cone `{M | M.PosDef}`. -/
theorem strictConcaveOn_logDetCriterion :
    StrictConcaveOn ℝ {M : Matrix P P ℝ | M.PosDef} logDetCriterion :=
  Matrix.strictConcaveOn_log_det_posDef

/-- `logDetCriterion` is concave on the positive-definite cone `{M | M.PosDef}`. -/
theorem concaveOn_logDetCriterion :
    ConcaveOn ℝ {M : Matrix P P ℝ | M.PosDef} logDetCriterion :=
  Matrix.concaveOn_log_det_posDef

/-- Fréchet derivative of `logDetCriterion` at any invertible matrix `M`:
`D Φ_D(M)(Δ) = (M⁻¹ * Δ).trace`. -/
theorem hasFDerivAt_logDetCriterion_of_isUnit {M : Matrix P P ℝ} (hM : IsUnit M) :
    HasFDerivAt logDetCriterion
      ((⟨Matrix.traceLinearMap P ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix P P ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix P P ℝ) M⁻¹)) M := by
  have hdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  exact Matrix.hasFDerivAt_log_det_of_det_ne_zero hdet

/-- `logDetCriterion` is differentiable at every invertible matrix `M`. -/
theorem differentiableAt_logDetCriterion_of_isUnit {M : Matrix P P ℝ} (hM : IsUnit M) :
    DifferentiableAt ℝ logDetCriterion M :=
  (hasFDerivAt_logDetCriterion_of_isUnit hM).differentiableAt

/-- `logDetCriterion` is differentiable at every positive-definite matrix `M`. -/
theorem differentiableAt_logDetCriterion {M : Matrix P P ℝ} (hM : M.PosDef) :
    DifferentiableAt ℝ logDetCriterion M :=
  differentiableAt_logDetCriterion_of_isUnit hM.isUnit

/-- Matrix gradient of `logDetCriterion` at any invertible matrix `M`:
`matrixGrad logDetCriterion M = M⁻¹`. -/
theorem matrixGrad_logDetCriterion_of_isUnit {M : Matrix P P ℝ} (hM : IsUnit M) :
    matrixGrad logDetCriterion M = M⁻¹ :=
  matrixGrad_eq_of_hasFDerivAt_trace (hasFDerivAt_logDetCriterion_of_isUnit hM) fun _ ↦ rfl

/-- Matrix gradient of `logDetCriterion` at a positive-definite matrix `M`:
`matrixGrad logDetCriterion M = M⁻¹`. -/
theorem matrixGrad_logDetCriterion {M : Matrix P P ℝ} (hM : M.PosDef) :
    matrixGrad logDetCriterion M = M⁻¹ :=
  matrixGrad_logDetCriterion_of_isUnit hM.isUnit

/-- Standard A-optimality criterion `Φ_A(M) = -(M⁻¹).trace`. -/
def negTraceInvCriterion (M : Matrix P P ℝ) : ℝ :=
  -(M⁻¹).trace

theorem negTraceInvCriterion_def (M : Matrix P P ℝ) :
    negTraceInvCriterion M = -(M⁻¹).trace := by rfl

@[simp, grind =]
theorem negTraceInvCriterion_one :
    negTraceInvCriterion (1 : Matrix P P ℝ) = -(Fintype.card P : ℝ) := by
  simp [negTraceInvCriterion_def]

open scoped MatrixOrder in
/-- `negTraceInvCriterion` (`M ↦ -(M⁻¹).trace`) is concave on the positive-definite cone
`{M : Matrix P P ℝ | M.PosDef}`. -/
theorem concaveOn_negTraceInvCriterion :
    ConcaveOn ℝ {M : Matrix P P ℝ | M.PosDef} negTraceInvCriterion := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hloew : ((1 - b) • A + b • B)⁻¹ ≤ (1 - b) • A⁻¹ + b • B⁻¹ :=
    hA.inv_one_sub_smul_add_smul_le hB ⟨hb, by linarith⟩
  have htr : 0 ≤ (((1 - b) • A⁻¹ + b • B⁻¹) - ((1 - b) • A + b • B)⁻¹).trace :=
    (Matrix.le_iff.mp hloew).trace_nonneg
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr
  simp only [negTraceInvCriterion_def, smul_eq_mul]
  linarith

/-- Fréchet derivative of `negTraceInvCriterion` at any invertible matrix `M`. -/
theorem hasFDerivAt_negTraceInvCriterion {M : Matrix P P ℝ} (hM : IsUnit M) :
    HasFDerivAt negTraceInvCriterion
      ((⟨Matrix.traceLinearMap P ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix P P ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix P P ℝ) (M⁻¹ * M⁻¹))) M := by
  let u : (Matrix P P ℝ)ˣ := hM.unit
  have hu : (u : Matrix P P ℝ) = M := IsUnit.unit_spec hM
  have hu_inv : ((u⁻¹ : (Matrix P P ℝ)ˣ) : Matrix P P ℝ) = M⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hu]
    exact u.mul_inv
  have hinv_fderiv : HasFDerivAt (fun N : Matrix P P ℝ ↦ N⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix P P ℝ) M⁻¹ M⁻¹) M := by
    have hfun : (fun N : Matrix P P ℝ ↦ N⁻¹) = Ring.inverse :=
      funext fun N ↦ Matrix.nonsing_inv_eq_ringInverse (A := N)
    rw [hfun, ← hu_inv, ← hu]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  let negTr : Matrix P P ℝ →L[ℝ] ℝ :=
    -(⟨Matrix.traceLinearMap P ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix P P ℝ →L[ℝ] ℝ)
  have hcomp : HasFDerivAt (fun N : Matrix P P ℝ ↦ negTr N⁻¹)
      (negTr.comp (-ContinuousLinearMap.mulLeftRight ℝ (Matrix P P ℝ) M⁻¹ M⁻¹)) M :=
    negTr.hasFDerivAt.comp M hinv_fderiv
  refine hcomp.congr_fderiv ?_
  ext Δ
  change -(-(M⁻¹ * Δ * M⁻¹)).trace = (M⁻¹ * M⁻¹ * Δ).trace
  rw [Matrix.trace_neg, neg_neg, Matrix.trace_mul_comm (M⁻¹ * Δ) M⁻¹, ← Matrix.mul_assoc]

/-- `negTraceInvCriterion` is differentiable at every invertible matrix `M`. -/
theorem differentiableAt_negTraceInvCriterion_of_isUnit {M : Matrix P P ℝ} (hM : IsUnit M) :
    DifferentiableAt ℝ negTraceInvCriterion M :=
  (hasFDerivAt_negTraceInvCriterion hM).differentiableAt

/-- `negTraceInvCriterion` is differentiable at every positive-definite matrix `M`. -/
theorem differentiableAt_negTraceInvCriterion {M : Matrix P P ℝ} (hM : M.PosDef) :
    DifferentiableAt ℝ negTraceInvCriterion M :=
  differentiableAt_negTraceInvCriterion_of_isUnit hM.isUnit

/-- Explicit evaluation of `fderiv ℝ negTraceInvCriterion M` at an invertible matrix `M`. -/
theorem fderiv_negTraceInvCriterion_apply {M : Matrix P P ℝ} (hM : IsUnit M) (Δ : Matrix P P ℝ) :
    fderiv ℝ negTraceInvCriterion M Δ = (M⁻¹ * M⁻¹ * Δ).trace :=
  DFunLike.congr_fun (hasFDerivAt_negTraceInvCriterion hM).fderiv Δ

/-- Matrix gradient of `negTraceInvCriterion` at any invertible matrix `M`:
`matrixGrad negTraceInvCriterion M = M⁻¹ * M⁻¹`. -/
theorem matrixGrad_negTraceInvCriterion {M : Matrix P P ℝ} (hM : IsUnit M) :
    matrixGrad negTraceInvCriterion M = M⁻¹ * M⁻¹ :=
  matrixGrad_eq_of_hasFDerivAt_trace (hasFDerivAt_negTraceInvCriterion hM) fun _ ↦ rfl

end MatrixGradAndCriteria

/-! ### 2. Uncorrelated Directional Sensitivity Functions (Appendix A.3) -/

section PointDesignBasic

variable {X P : Type*} [DecidableEq X]

/-- One-point design measure `ξ_{x₀}` placing unit mass `1` at `x₀` and `0` elsewhere. -/
def pointDesign (x₀ : X) : X → ℝ :=
  fun x ↦ if x = x₀ then 1 else 0

theorem pointDesign_def (x₀ : X) :
    pointDesign x₀ = fun x ↦ if x = x₀ then 1 else 0 := by rfl

@[simp, grind =]
theorem pointDesign_apply (x₀ x : X) :
    pointDesign x₀ x = if x = x₀ then 1 else 0 := by rfl

@[grind =]
theorem pointDesign_same (x₀ : X) : pointDesign x₀ x₀ = 1 := by simp

@[grind =]
theorem pointDesign_of_ne {x₀ x : X} (hx : x ≠ x₀) : pointDesign x₀ x = 0 := by simp [hx]

/-- `pointDesign x₀` coincides with the `1`-point `exactDesignMeasure 1 {x₀}`. -/
theorem pointDesign_eq_exactDesignMeasure (x₀ : X) :
    pointDesign x₀ = exactDesignMeasure 1 {x₀} := by
  ext x; simp

@[grind =]
theorem sum_pointDesign [Fintype X] (x₀ : X) :
    ∑ x : X, pointDesign x₀ x = 1 := by simp

/-- Every one-point design belongs to `designPolytope X 1`. -/
theorem pointDesign_mem_designPolytope_one [Fintype X] (x₀ : X) :
    pointDesign x₀ ∈ designPolytope X 1 := by
  rw [pointDesign_eq_exactDesignMeasure]
  exact (exactDesignMeasure_mem_designPolytope_iff le_rfl {x₀}).mpr (Finset.card_singleton x₀)

/-- Kiefer information matrix of a one-point design `pointDesign x₀` is the rank-one outer product
`vecMulVec (F x₀) (F x₀)`. -/
@[simp, grind =]
theorem kieferInfoMatrix_pointDesign [Fintype X] (F : Matrix X P ℝ) (x₀ : X) :
    kieferInfoMatrix F (pointDesign x₀) = Matrix.vecMulVec (F x₀) (F x₀) := by
  ext i j; simp [Matrix.vecMulVec_apply]

/-- Uncorrelated information matrix of `pointDesign x₀`:
`M_{ξ_{x₀}} = σSq⁻¹ • vecMulVec (F x₀) (F x₀)`. -/
@[simp, grind =]
theorem uncorrInfoMatrix_pointDesign [Fintype X] (F : Matrix X P ℝ) (σSq : ℝ) (x₀ : X) :
    uncorrInfoMatrix F σSq (pointDesign x₀) = σSq⁻¹ • Matrix.vecMulVec (F x₀) (F x₀) := by
  rw [uncorrInfoMatrix_def, kieferInfoMatrix_pointDesign]

/-- Convex-combination linearity of `uncorrInfoMatrix`: the information matrix of
`(1 - α) • ξ + α • pointDesign x₀` equals
`(1 - α) • uncorrInfoMatrix F σSq ξ + α • uncorrInfoMatrix F σSq (pointDesign x₀)`. -/
theorem uncorrInfoMatrix_convex_combo [Fintype X] (F : Matrix X P ℝ) (σSq α : ℝ) (ξ : X → ℝ)
    (x₀ : X) :
    uncorrInfoMatrix F σSq ((1 - α) • ξ + α • pointDesign x₀) =
      (1 - α) • uncorrInfoMatrix F σSq ξ + α • uncorrInfoMatrix F σSq (pointDesign x₀) := by
  rw [uncorrInfoMatrix_add, uncorrInfoMatrix_smul, uncorrInfoMatrix_smul]

end PointDesignBasic

section UncorrSensitivity

variable {X P : Type*} [Fintype X] [Fintype P] [DecidableEq P]

/-- General uncorrelated directional sensitivity function
`φ(x₀; ξ) = σSq⁻¹ * (f(x₀)ᵀ ∇_M Φ(M_ξ) f(x₀)) - tr(∇_M Φ(M_ξ) M_ξ)`
for a criterion `Φ : Matrix P P ℝ → ℝ` at design `ξ` in the direction of `x₀`. -/
def uncorrSensitivity (Φ : Matrix P P ℝ → ℝ) (F : Matrix X P ℝ) (σSq : ℝ) (ξ : X → ℝ)
    (x₀ : X) : ℝ :=
  σSq⁻¹ * (F x₀ ⬝ᵥ (matrixGrad Φ (uncorrInfoMatrix F σSq ξ) *ᵥ F x₀)) -
    (matrixGrad Φ (uncorrInfoMatrix F σSq ξ) * uncorrInfoMatrix F σSq ξ).trace

theorem uncorrSensitivity_def (Φ : Matrix P P ℝ → ℝ) (F : Matrix X P ℝ) (σSq : ℝ) (ξ : X → ℝ)
    (x₀ : X) :
    uncorrSensitivity Φ F σSq ξ x₀ =
      σSq⁻¹ * (F x₀ ⬝ᵥ (matrixGrad Φ (uncorrInfoMatrix F σSq ξ) *ᵥ F x₀)) -
        (matrixGrad Φ (uncorrInfoMatrix F σSq ξ) * uncorrInfoMatrix F σSq ξ).trace := by rfl

/-- Trace-pairing representation
`uncorrSensitivity Φ F σSq ξ x₀ = tr(∇_M Φ(M_ξ) * (M_{ξ_{x₀}} - M_ξ))`. -/
theorem uncorrSensitivity_eq_trace [DecidableEq X] (Φ : Matrix P P ℝ → ℝ) (F : Matrix X P ℝ)
    (σSq : ℝ) (ξ : X → ℝ) (x₀ : X) :
    uncorrSensitivity Φ F σSq ξ x₀ =
      (matrixGrad Φ (uncorrInfoMatrix F σSq ξ) *
        (uncorrInfoMatrix F σSq (pointDesign x₀) - uncorrInfoMatrix F σSq ξ)).trace := by
  rw [uncorrSensitivity_def, uncorrInfoMatrix_pointDesign, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

/-- **Directional derivative identity for `uncorrSensitivity`**: when `Φ` is differentiable at
`M_ξ = uncorrInfoMatrix F σSq ξ`, the map
`α ↦ Φ ((1 - α) • M_ξ + α • M_{ξ_{x₀}})` has derivative `uncorrSensitivity Φ F σSq ξ x₀` at `0`. -/
theorem hasDerivAt_uncorrInfoMatrix_segment [DecidableEq X] {Φ : Matrix P P ℝ → ℝ}
    {F : Matrix X P ℝ} {σSq : ℝ} {ξ : X → ℝ} (x₀ : X)
    (hΦ : DifferentiableAt ℝ Φ (uncorrInfoMatrix F σSq ξ)) :
    HasDerivAt
      (fun α : ℝ ↦ Φ ((1 - α) • uncorrInfoMatrix F σSq ξ +
        α • uncorrInfoMatrix F σSq (pointDesign x₀)))
      (uncorrSensitivity Φ F σSq ξ x₀) 0 := by
  set M₀ := uncorrInfoMatrix F σSq ξ
  set M₁ := uncorrInfoMatrix F σSq (pointDesign x₀)
  have hseg : ∀ α : ℝ, (1 - α) • M₀ + α • M₁ = M₀ + α • (M₁ - M₀) := fun α ↦ by module
  have hpath : HasDerivAt (fun α : ℝ ↦ (1 - α) • M₀ + α • M₁) (M₁ - M₀) 0 := by
    simp_rw [hseg]
    exact HasDerivAt.const_add M₀
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const (M₁ - M₀))
  have hcomp := (hasFDerivAt_trace_matrixGrad_mul hΦ).comp_hasDerivAt_of_eq 0 hpath
    (by simp [M₀])
  exact hcomp.congr_deriv (uncorrSensitivity_eq_trace Φ F σSq ξ x₀).symm

/-- Design-space directional derivative form:
`α ↦ Φ (uncorrInfoMatrix F σSq ((1 - α) ξ + α ξ_{x₀}))` has derivative
`uncorrSensitivity Φ F σSq ξ x₀` at `0` whenever `Φ` is differentiable at `M_ξ`. -/
theorem hasDerivAt_uncorrInfoMatrix_design_segment [DecidableEq X] {Φ : Matrix P P ℝ → ℝ}
    {F : Matrix X P ℝ} {σSq : ℝ} {ξ : X → ℝ} (x₀ : X)
    (hΦ : DifferentiableAt ℝ Φ (uncorrInfoMatrix F σSq ξ)) :
    HasDerivAt
      (fun α : ℝ ↦ Φ (uncorrInfoMatrix F σSq ((1 - α) • ξ + α • pointDesign x₀)))
      (uncorrSensitivity Φ F σSq ξ x₀) 0 := by
  simp_rw [uncorrInfoMatrix_convex_combo]
  exact hasDerivAt_uncorrInfoMatrix_segment x₀ hΦ

/-- **Right-hand difference-quotient limit**: as `α → 0⁺`,
`(Φ ((1 - α) • M_ξ + α • M_{ξ_{x₀}}) - Φ M_ξ) / α` converges to
`uncorrSensitivity Φ F σSq ξ x₀`. -/
theorem tendsto_uncorrInfoMatrix_slope_nhdsGT [DecidableEq X] {Φ : Matrix P P ℝ → ℝ}
    {F : Matrix X P ℝ} {σSq : ℝ} {ξ : X → ℝ} (x₀ : X)
    (hΦ : DifferentiableAt ℝ Φ (uncorrInfoMatrix F σSq ξ)) :
    Tendsto
      (fun α : ℝ ↦
        (Φ ((1 - α) • uncorrInfoMatrix F σSq ξ +
          α • uncorrInfoMatrix F σSq (pointDesign x₀)) -
          Φ (uncorrInfoMatrix F σSq ξ)) / α)
      (𝓝[>] 0) (𝓝 (uncorrSensitivity Φ F σSq ξ x₀)) := by
  have hd := (hasDerivAt_uncorrInfoMatrix_segment x₀ hΦ).tendsto_slope_zero_right
  refine hd.congr fun α ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Uncorrelated D-optimality sensitivity at any nonsingular `uncorrInfoMatrix F σSq ξ`:
`φ_D(x₀; ξ) = σSq⁻¹ * (f(x₀)ᵀ M_ξ⁻¹ f(x₀)) - card P`. -/
theorem uncorrSensitivity_logDetCriterion_of_isUnit {F : Matrix X P ℝ} {σSq : ℝ} {ξ : X → ℝ}
    (hM : IsUnit (uncorrInfoMatrix F σSq ξ)) (x₀ : X) :
    uncorrSensitivity logDetCriterion F σSq ξ x₀ =
      σSq⁻¹ * (F x₀ ⬝ᵥ ((uncorrInfoMatrix F σSq ξ)⁻¹ *ᵥ F x₀)) - (Fintype.card P : ℝ) := by
  have hdet : IsUnit (uncorrInfoMatrix F σSq ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [uncorrSensitivity_def, matrixGrad_logDetCriterion_of_isUnit hM,
    Matrix.nonsing_inv_mul _ hdet, Matrix.trace_one]

/-- **Uncorrelated D-optimality sensitivity (`\label{eq:sensitivity_function_D}`)**: for
positive-definite `M_ξ = uncorrInfoMatrix F σSq ξ`,
`uncorrSensitivity logDetCriterion F σSq ξ x₀ = σSq⁻¹ * (f(x₀)ᵀ M_ξ⁻¹ f(x₀)) - card P`. -/
theorem uncorrSensitivity_logDetCriterion {F : Matrix X P ℝ} {σSq : ℝ} {ξ : X → ℝ}
    (hM : (uncorrInfoMatrix F σSq ξ).PosDef) (x₀ : X) :
    uncorrSensitivity logDetCriterion F σSq ξ x₀ =
      σSq⁻¹ * (F x₀ ⬝ᵥ ((uncorrInfoMatrix F σSq ξ)⁻¹ *ᵥ F x₀)) - (Fintype.card P : ℝ) :=
  uncorrSensitivity_logDetCriterion_of_isUnit hM.isUnit x₀

/-- Brimkulov–Fedorov normalized prediction variance identity (`\label{eq:Brimkulov_function_D}`):
for `σSq ≠ 0`, `1 + σSq⁻¹ * (f(x₀)ᵀ M_ξ⁻¹ f(x₀)) = (σSq + f(x₀)ᵀ M_ξ⁻¹ f(x₀)) / σSq`. -/
theorem one_add_inv_mul_uncorr_quadForm (F : Matrix X P ℝ) {σSq : ℝ} (hσ : σSq ≠ 0) (ξ : X → ℝ)
    (x₀ : X) :
    1 + σSq⁻¹ * (F x₀ ⬝ᵥ ((uncorrInfoMatrix F σSq ξ)⁻¹ *ᵥ F x₀)) =
      (σSq + F x₀ ⬝ᵥ ((uncorrInfoMatrix F σSq ξ)⁻¹ *ᵥ F x₀)) / σSq := by
  rw [add_div, div_self hσ, div_eq_inv_mul]

/-- Affine shift between `uncorrSensitivity logDetCriterion` and the Brimkulov–Fedorov normalized
prediction variance (`\label{eq:Brimkulov_function_D}`): for positive-definite `M_ξ` and `σSq ≠ 0`,
`uncorrSensitivity logDetCriterion F σSq ξ x₀ + card P + 1 = (σSq + f(x₀)ᵀ M_ξ⁻¹ f(x₀)) / σSq`. -/
theorem uncorrSensitivity_logDetCriterion_add_card_add_one {F : Matrix X P ℝ} {σSq : ℝ}
    (hσ : σSq ≠ 0) {ξ : X → ℝ} (hM : (uncorrInfoMatrix F σSq ξ).PosDef) (x₀ : X) :
    uncorrSensitivity logDetCriterion F σSq ξ x₀ + (Fintype.card P : ℝ) + 1 =
      (σSq + F x₀ ⬝ᵥ ((uncorrInfoMatrix F σSq ξ)⁻¹ *ᵥ F x₀)) / σSq := by
  rw [uncorrSensitivity_logDetCriterion hM x₀, sub_add_cancel, add_comm,
    one_add_inv_mul_uncorr_quadForm F hσ ξ x₀]

/-- **Uncorrelated A-optimality sensitivity (`\label{eq:sensitivity_function_A}`)**: for any
invertible `M_ξ = uncorrInfoMatrix F σSq ξ`,
`uncorrSensitivity negTraceInvCriterion F σSq ξ x₀ = σSq⁻¹ * (f(x₀)ᵀ M_ξ⁻² f(x₀)) - tr(M_ξ⁻¹)`. -/
theorem uncorrSensitivity_negTraceInvCriterion {F : Matrix X P ℝ} {σSq : ℝ} {ξ : X → ℝ}
    (hM : IsUnit (uncorrInfoMatrix F σSq ξ)) (x₀ : X) :
    uncorrSensitivity negTraceInvCriterion F σSq ξ x₀ =
      σSq⁻¹ *
          (F x₀ ⬝ᵥ (((uncorrInfoMatrix F σSq ξ)⁻¹ * (uncorrInfoMatrix F σSq ξ)⁻¹) *ᵥ F x₀)) -
        ((uncorrInfoMatrix F σSq ξ)⁻¹).trace := by
  have hdet : IsUnit (uncorrInfoMatrix F σSq ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [uncorrSensitivity_def, matrixGrad_negTraceInvCriterion hM, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

end UncorrSensitivity

/-! ### 3. Correlated Conditional Variance, Regressor Residual, and Schur Information Update -/

section CorrelatedSensitivityAndSchur

variable {X P : Type*}

/-- Cross-covariance vector `k(x₀, T) : T → ℝ` between candidate point `x₀` and exact design `T`. -/
def crossCovVec (C : Matrix X X ℝ) (T : Finset X) (x₀ : X) : T → ℝ :=
  fun i ↦ C x₀ i.1

theorem crossCovVec_def (C : Matrix X X ℝ) (T : Finset X) (x₀ : X) :
    crossCovVec C T x₀ = fun i ↦ C x₀ i.1 := by rfl

@[simp, grind =]
theorem crossCovVec_apply (C : Matrix X X ℝ) (T : Finset X) (x₀ : X) (i : T) :
    crossCovVec C T x₀ i = C x₀ i.1 := by rfl

/-- Conditional error variance `σ̃²(x₀) = C_{x₀,x₀} - k(x₀, T)ᵀ C(T)⁻¹ k(x₀, T)` given observations
at exact design `T` (`\label{eq:sigma2_tilde}`). -/
def condVar [DecidableEq X] (C : Matrix X X ℝ) (T : Finset X) (x₀ : X) : ℝ :=
  C x₀ x₀ - crossCovVec C T x₀ ⬝ᵥ ((exactCovMatrix C T)⁻¹ *ᵥ crossCovVec C T x₀)

theorem condVar_def [DecidableEq X] (C : Matrix X X ℝ) (T : Finset X) (x₀ : X) :
    condVar C T x₀ =
      C x₀ x₀ - crossCovVec C T x₀ ⬝ᵥ ((exactCovMatrix C T)⁻¹ *ᵥ crossCovVec C T x₀) := by rfl

@[simp, grind =]
theorem condVar_empty [DecidableEq X] (C : Matrix X X ℝ) (x₀ : X) :
    condVar C ∅ x₀ = C x₀ x₀ := by simp [condVar_def]

/-- Conditional regressor residual `f̃(x₀) = f(x₀) - F(T)ᵀ C(T)⁻¹ k(x₀, T)` given observations at
exact design `T` (`\label{eq:f_tilde}`). -/
def condRegResidual [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ) (T : Finset X)
    (x₀ : X) : P → ℝ :=
  F x₀ - (exactDesignMatrix F T)ᵀ *ᵥ ((exactCovMatrix C T)⁻¹ *ᵥ crossCovVec C T x₀)

theorem condRegResidual_def [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ) (T : Finset X)
    (x₀ : X) :
    condRegResidual C F T x₀ =
      F x₀ - (exactDesignMatrix F T)ᵀ *ᵥ ((exactCovMatrix C T)⁻¹ *ᵥ crossCovVec C T x₀) := by rfl

@[simp, grind =]
theorem condRegResidual_empty [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ) (x₀ : X) :
    condRegResidual C F ∅ x₀ = F x₀ := by
  ext p
  simp [condRegResidual_def, Matrix.mulVec, dotProduct]

/-- Correlated D-optimality sensitivity factor
`(σ̃²(x₀) + f̃(x₀)ᵀ M_T⁻¹ f̃(x₀)) / σ̃²(x₀)`. -/
def corrDSensitivity [DecidableEq X] [Fintype P] [DecidableEq P] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (T : Finset X) (x₀ : X) : ℝ :=
  (condVar C T x₀ +
    condRegResidual C F T x₀ ⬝ᵥ ((exactInfoMatrix C F T)⁻¹ *ᵥ condRegResidual C F T x₀)) /
    condVar C T x₀

theorem corrDSensitivity_def [DecidableEq X] [Fintype P] [DecidableEq P] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (T : Finset X) (x₀ : X) :
    corrDSensitivity C F T x₀ =
      (condVar C T x₀ +
        condRegResidual C F T x₀ ⬝ᵥ ((exactInfoMatrix C F T)⁻¹ *ᵥ condRegResidual C F T x₀)) /
        condVar C T x₀ := by rfl

/-- Correlated A-optimality sensitivity function
`φ̃_A(x₀; T) = σ̃²(x₀)⁻¹ * (f̃(x₀)ᵀ M_T⁻² f̃(x₀)) - tr(M_T⁻¹)`. -/
def corrASensitivity [DecidableEq X] [Fintype P] [DecidableEq P] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (T : Finset X) (x₀ : X) : ℝ :=
  (condVar C T x₀)⁻¹ *
      (condRegResidual C F T x₀ ⬝ᵥ
        (((exactInfoMatrix C F T)⁻¹ * (exactInfoMatrix C F T)⁻¹) *ᵥ condRegResidual C F T x₀)) -
    ((exactInfoMatrix C F T)⁻¹).trace

theorem corrASensitivity_def [DecidableEq X] [Fintype P] [DecidableEq P] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (T : Finset X) (x₀ : X) :
    corrASensitivity C F T x₀ =
      (condVar C T x₀)⁻¹ *
          (condRegResidual C F T x₀ ⬝ᵥ
            (((exactInfoMatrix C F T)⁻¹ * (exactInfoMatrix C F T)⁻¹) *ᵥ condRegResidual C F T x₀)) -
        ((exactInfoMatrix C F T)⁻¹).trace := by rfl

section DecidableX

variable [DecidableEq X]

private lemma inv_exactCovMatrix_mulVec_crossCovVec_of_mem {C : Matrix X X ℝ} (hC : C.PosDef)
    {T : Finset X} {x₀ : X} (hx₀ : x₀ ∈ T) :
    (exactCovMatrix C T)⁻¹ *ᵥ crossCovVec C T x₀ = Pi.single (⟨x₀, hx₀⟩ : T) 1 := by
  let idx : T := ⟨x₀, hx₀⟩
  have hCT_det : IsUnit (exactCovMatrix C T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_exactCovMatrix hC T).isUnit
  have hsym : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  have hu_eq : crossCovVec C T x₀ = exactCovMatrix C T *ᵥ Pi.single idx 1 := by
    ext j
    simp only [crossCovVec_apply, Matrix.mulVec_single_one, Matrix.col_apply, exactCovMatrix_apply]
    exact hsym.apply j.1 x₀
  rw [hu_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hCT_det, Matrix.one_mulVec]

/-- At any already-observed design point `x₀ ∈ T` under positive-definite `C`, the conditional
variance `condVar C T x₀` vanishes. -/
@[simp, grind =]
theorem condVar_of_mem {C : Matrix X X ℝ} (hC : C.PosDef) {T : Finset X} {x₀ : X}
    (hx₀ : x₀ ∈ T) : condVar C T x₀ = 0 := by
  rw [condVar_def, inv_exactCovMatrix_mulVec_crossCovVec_of_mem hC hx₀]
  simp

/-- At any already-observed design point `x₀ ∈ T` under positive-definite `C`, the conditional
regressor residual `condRegResidual C F T x₀` vanishes. -/
@[simp, grind =]
theorem condRegResidual_of_mem {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ) {T : Finset X}
    {x₀ : X} (hx₀ : x₀ ∈ T) : condRegResidual C F T x₀ = 0 := by
  ext p
  rw [condRegResidual_def, Pi.sub_apply, inv_exactCovMatrix_mulVec_crossCovVec_of_mem hC hx₀,
    Matrix.mulVec_single_one]
  simp

/-- Uncorrelated specialization of `crossCovVec`: for `C = σSq • 1` and `x₀ ∉ T`,
`crossCovVec (σSq • 1) T x₀ = 0`. -/
@[simp, grind =]
theorem crossCovVec_smul_one_of_notMem (σSq : ℝ) {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    crossCovVec (σSq • (1 : Matrix X X ℝ)) T x₀ = 0 := by
  ext i
  have hne : x₀ ≠ i.1 := fun h ↦ hx₀ (h ▸ i.2)
  simp [hne]

/-- Uncorrelated specialization of `condVar`: for `C = σSq • 1` and `x₀ ∉ T`,
`condVar (σSq • 1) T x₀ = σSq`. -/
@[simp, grind =]
theorem condVar_smul_one_of_notMem (σSq : ℝ) {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    condVar (σSq • (1 : Matrix X X ℝ)) T x₀ = σSq := by
  rw [condVar_def, crossCovVec_smul_one_of_notMem σSq hx₀]; simp

/-- Uncorrelated specialization of `condRegResidual`: for `C = σSq • 1` and `x₀ ∉ T`,
`condRegResidual (σSq • 1) F T x₀ = F x₀`. -/
@[simp, grind =]
theorem condRegResidual_smul_one_of_notMem (σSq : ℝ) (F : Matrix X P ℝ) {T : Finset X} {x₀ : X}
    (hx₀ : x₀ ∉ T) :
    condRegResidual (σSq • (1 : Matrix X X ℝ)) F T x₀ = F x₀ := by
  rw [condRegResidual_def, crossCovVec_smul_one_of_notMem σSq hx₀]; simp

private def insertSumEquiv {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    ↥T ⊕ Unit ≃ ↥(insert x₀ T) where
  toFun
    | Sum.inl i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    | Sum.inr () => ⟨x₀, Finset.mem_insert_self x₀ T⟩
  invFun y :=
    if hy : y.1 = x₀ then Sum.inr ()
    else Sum.inl ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩
  left_inv
    | Sum.inl i => by
      have hne : i.1 ≠ x₀ := fun h ↦ hx₀ (h ▸ i.2)
      simp [hne]
    | Sum.inr () => by simp
  right_inv y := by by_cases hy : y.1 = x₀ <;> (ext; simp [hy])

private lemma exactCovMatrix_insert_submatrix_eq_blockBorder {C : Matrix X X ℝ}
    (hC : C.IsHermitian) {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    (exactCovMatrix C (insert x₀ T)).submatrix (insertSumEquiv hx₀) (insertSumEquiv hx₀) =
      Matrix.blockBorder (exactCovMatrix C T) (crossCovVec C T x₀) (C x₀ x₀) := by
  have hsym : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC
  ext (i | _) (j | _) <;> simp [insertSumEquiv, hsym.apply]

private lemma schurComplementScalar_exactCovMatrix_eq_condVar (C : Matrix X X ℝ) (T : Finset X)
    (x₀ : X) :
    Matrix.schurComplementScalar (exactCovMatrix C T) (crossCovVec C T x₀) (C x₀ x₀) =
      condVar C T x₀ := by
  rw [Matrix.schurComplementScalar_def, condVar_def]

/-- **Strict positivity of conditional variance**: whenever `C` is positive definite and `x₀ ∉ T`,
`0 < condVar C T x₀`. -/
theorem condVar_pos {C : Matrix X X ℝ} (hC : C.PosDef) {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    0 < condVar C T x₀ := by
  have hpd_blk :
      (Matrix.blockBorder (exactCovMatrix C T) (crossCovVec C T x₀) (C x₀ x₀)).PosDef := by
    rw [← exactCovMatrix_insert_submatrix_eq_blockBorder hC.isHermitian hx₀]
    exact (posDef_exactCovMatrix hC (insert x₀ T)).submatrix (insertSumEquiv hx₀).injective
  rw [← schurComplementScalar_exactCovMatrix_eq_condVar]
  exact (Matrix.posDef_blockBorder_iff.mp hpd_blk).2

/-- Determinant Schur factorization for the exact covariance submatrix upon adding `x₀ ∉ T`:
`(exactCovMatrix C (insert x₀ T)).det = (exactCovMatrix C T).det * condVar C T x₀`. -/
theorem det_exactCovMatrix_insert {C : Matrix X X ℝ} (hC : C.PosDef) {T : Finset X} {x₀ : X}
    (hx₀ : x₀ ∉ T) :
    (exactCovMatrix C (insert x₀ T)).det = (exactCovMatrix C T).det * condVar C T x₀ := by
  have hCT_det : IsUnit (exactCovMatrix C T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_exactCovMatrix hC T).isUnit
  calc (exactCovMatrix C (insert x₀ T)).det
      = ((exactCovMatrix C (insert x₀ T)).submatrix
          (insertSumEquiv hx₀) (insertSumEquiv hx₀)).det :=
        (Matrix.det_submatrix_equiv_self (insertSumEquiv hx₀) _).symm
    _ = (Matrix.blockBorder (exactCovMatrix C T) (crossCovVec C T x₀) (C x₀ x₀)).det := by
        rw [exactCovMatrix_insert_submatrix_eq_blockBorder hC.isHermitian hx₀]
    _ = (exactCovMatrix C T).det * condVar C T x₀ := by
        rw [Matrix.det_blockBorder hCT_det, schurComplementScalar_exactCovMatrix_eq_condVar]

private lemma submatrix_equiv_inv_real {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) (e : ι ≃ κ) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hA, Matrix.submatrix_one_equiv]
  · have hsub : ¬ IsUnit (A.submatrix e e).det := by rwa [Matrix.det_submatrix_equiv_self e A]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hsub, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.submatrix_zero]
    rfl

/-- **Exact Rank-One Schur Information Update**: for positive-definite `C` and `x₀ ∉ T`,
adding `x₀` to `T` updates the Fisher information matrix by the rank-one matrix
`(condVar C T x₀)⁻¹ • vecMulVec (condRegResidual C F T x₀) (condRegResidual C F T x₀)`. -/
theorem exactInfoMatrix_insert {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    exactInfoMatrix C F (insert x₀ T) =
      exactInfoMatrix C F T +
        (condVar C T x₀)⁻¹ •
          Matrix.vecMulVec (condRegResidual C F T x₀) (condRegResidual C F T x₀) := by
  let e := insertSumEquiv hx₀
  let A := exactCovMatrix C T
  let u := crossCovVec C T x₀
  let v := condVar C T x₀
  let w : T → ℝ := A⁻¹ *ᵥ u
  have hA_symm : A.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (isHermitian_exactCovMatrix hC.isHermitian T)
  have hA_det : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (posDef_exactCovMatrix hC T).isUnit
  have hschur_ne : Matrix.schurComplementScalar A u (C x₀ x₀) ≠ 0 := by
    rw [schurComplementScalar_exactCovMatrix_eq_condVar]
    exact (condVar_pos hC hx₀).ne'
  have hinv_blk : ((exactCovMatrix C (insert x₀ T))⁻¹).submatrix e e =
      Matrix.blockBorder (A⁻¹ + v⁻¹ • Matrix.vecMulVec w w) (-(v⁻¹ • w)) v⁻¹ := by
    rw [← submatrix_equiv_inv_real, exactCovMatrix_insert_submatrix_eq_blockBorder hC.isHermitian
      hx₀, Matrix.inv_blockBorder_of_isSymm hA_symm hA_det u hschur_ne,
      schurComplementScalar_exactCovMatrix_eq_condVar]
  have hreindex : exactInfoMatrix C F (insert x₀ T) =
      ((exactDesignMatrix F (insert x₀ T)).submatrix e id)ᵀ *
        (((exactCovMatrix C (insert x₀ T))⁻¹).submatrix e e) *
        (exactDesignMatrix F (insert x₀ T)).submatrix e id := by
    rw [exactInfoMatrix_def, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
    rfl
  rw [hreindex, hinv_blk]
  ext p q
  let yp : T → ℝ := fun i ↦ exactDesignMatrix F T i p
  let yq : T → ℝ := fun i ↦ exactDesignMatrix F T i q
  let B := Matrix.blockBorder (A⁻¹ + v⁻¹ • Matrix.vecMulVec w w) (-(v⁻¹ • w)) v⁻¹
  have hGp : ∀ k : ↥T ⊕ Unit,
      (exactDesignMatrix F (insert x₀ T)).submatrix e id k p =
        Sum.elim yp (fun _ ↦ F x₀ p) k := by
    rintro (i | _) <;> simp [e, insertSumEquiv, yp]
  have hGq : ∀ k : ↥T ⊕ Unit,
      (exactDesignMatrix F (insert x₀ T)).submatrix e id k q =
        Sum.elim yq (fun _ ↦ F x₀ q) k := by
    rintro (i | _) <;> simp [e, insertSumEquiv, yq]
  have hquad :
      (((exactDesignMatrix F (insert x₀ T)).submatrix e id)ᵀ * B *
        (exactDesignMatrix F (insert x₀ T)).submatrix e id) p q =
      Sum.elim yp (fun _ ↦ F x₀ p) ⬝ᵥ (B *ᵥ Sum.elim yq (fun _ ↦ F x₀ q)) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec, hGp, hGq]
  rw [hquad]
  dsimp only [B]
  rw [Matrix.blockBorder_mulVec]
  have hsplit :
      Sum.elim yp (fun _ : Unit ↦ F x₀ p) ⬝ᵥ
        Sum.elim ((A⁻¹ + v⁻¹ • Matrix.vecMulVec w w) *ᵥ yq + F x₀ q • -(v⁻¹ • w))
          (fun _ : Unit ↦ -(v⁻¹ • w) ⬝ᵥ yq + F x₀ q * v⁻¹) =
      yp ⬝ᵥ ((A⁻¹ + v⁻¹ • Matrix.vecMulVec w w) *ᵥ yq + F x₀ q • -(v⁻¹ • w)) +
        F x₀ p * (-(v⁻¹ • w) ⬝ᵥ yq + F x₀ q * v⁻¹) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hsplit]
  have hMT : yp ⬝ᵥ (A⁻¹ *ᵥ yq) = exactInfoMatrix C F T p q := by
    rw [exactInfoMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
    simp [yp, yq, A, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  have hrp : condRegResidual C F T x₀ p = F x₀ p - w ⬝ᵥ yp := by
    rw [condRegResidual_def, Pi.sub_apply]
    congr 1; simp [yp, w, u, A, Matrix.mulVec, dotProduct, mul_comm]
  have hrq : condRegResidual C F T x₀ q = F x₀ q - w ⬝ᵥ yq := by
    rw [condRegResidual_def, Pi.sub_apply]
    congr 1; simp [yq, w, u, A, Matrix.mulVec, dotProduct, mul_comm]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_add, hMT,
    dotProduct_smul, dotProduct_neg, smul_dotProduct, neg_dotProduct, dotProduct_comm yp w,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hrp, hrq, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- Adding an unobserved design point `x₀ ∉ T` preserves positive definiteness of
`exactInfoMatrix`. -/
theorem posDef_exactInfoMatrix_insert [Finite P] {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {T : Finset X} (hM : (exactInfoMatrix C F T).PosDef) {x₀ : X}
    (hx₀ : x₀ ∉ T) : (exactInfoMatrix C F (insert x₀ T)).PosDef := by
  have := Fintype.ofFinite P
  rw [exactInfoMatrix_insert hC F hx₀]
  have hv : 0 ≤ (condVar C T x₀)⁻¹ := inv_nonneg.mpr (condVar_pos hC hx₀).le
  have hr := Matrix.posSemidef_vecMulVec_self_star (condRegResidual C F T x₀)
  rw [star_trivial] at hr
  exact hM.add_posSemidef (hr.smul hv)

section FiniteP

variable [Fintype P] [DecidableEq P]

/-- Rewriting `corrDSensitivity` as `1 + σ̃²(x₀)⁻¹ * (f̃(x₀)ᵀ M_T⁻¹ f̃(x₀))` when `x₀ ∉ T` and
`C.PosDef`. -/
theorem corrDSensitivity_eq_one_add {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    corrDSensitivity C F T x₀ =
      1 + (condVar C T x₀)⁻¹ *
        (condRegResidual C F T x₀ ⬝ᵥ ((exactInfoMatrix C F T)⁻¹ *ᵥ condRegResidual C F T x₀)) := by
  have hv : condVar C T x₀ ≠ 0 := (condVar_pos hC hx₀).ne'
  rw [corrDSensitivity_def, add_div, div_self hv, div_eq_inv_mul]

/-- Lower bound `1 ≤ corrDSensitivity C F T x₀` whenever `C.PosDef` and `x₀ ∉ T`. -/
theorem one_le_corrDSensitivity {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    1 ≤ corrDSensitivity C F T x₀ := by
  rw [corrDSensitivity_eq_one_add hC F hx₀]
  have hv : 0 ≤ (condVar C T x₀)⁻¹ := inv_nonneg.mpr (condVar_pos hC hx₀).le
  have hpsd : (exactInfoMatrix C F T)⁻¹.PosSemidef := (posSemidef_exactInfoMatrix hC F T).inv
  have hq : 0 ≤ condRegResidual C F T x₀ ⬝ᵥ
      ((exactInfoMatrix C F T)⁻¹ *ᵥ condRegResidual C F T x₀) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (condRegResidual C F T x₀)
  linarith [mul_nonneg hv hq]

/-- Strict positivity `0 < corrDSensitivity C F T x₀` whenever `C.PosDef` and `x₀ ∉ T`. -/
theorem corrDSensitivity_pos {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {T : Finset X} {x₀ : X} (hx₀ : x₀ ∉ T) :
    0 < corrDSensitivity C F T x₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_corrDSensitivity hC F hx₀)

/-- **Fedorov's Exact Determinant Increase Factor**: when `C` is positive
definite, `x₀ ∉ T`, and `exactInfoMatrix C F T` is invertible, adding `x₀` multiplies the
determinant of `exactInfoMatrix` by `corrDSensitivity C F T x₀`. -/
theorem det_exactInfoMatrix_insert {C : Matrix X X ℝ} (hC : C.PosDef) {F : Matrix X P ℝ}
    {T : Finset X} (hM : IsUnit (exactInfoMatrix C F T)) {x₀ : X} (hx₀ : x₀ ∉ T) :
    (exactInfoMatrix C F (insert x₀ T)).det =
      (exactInfoMatrix C F T).det * corrDSensitivity C F T x₀ := by
  let r := condRegResidual C F T x₀
  let v := condVar C T x₀
  have hsmul : v⁻¹ • Matrix.vecMulVec r r = Matrix.vecMulVec (v⁻¹ • r) r := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [exactInfoMatrix_insert hC F hx₀, hsmul, Matrix.det_add_vecMulVec hM (v⁻¹ • r) r,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, corrDSensitivity_eq_one_add hC F hx₀]

/-- Logarithmic D-criterion one-point improvement identity: for positive-definite `C` and `M_T`
with `x₀ ∉ T`,
`logDetCriterion (M_{T ∪ {x₀}}) - logDetCriterion M_T = Real.log (corrDSensitivity C F T x₀)`. -/
theorem logDetCriterion_exactInfoMatrix_insert_sub {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {T : Finset X} (hM : (exactInfoMatrix C F T).PosDef) {x₀ : X}
    (hx₀ : x₀ ∉ T) :
    logDetCriterion (exactInfoMatrix C F (insert x₀ T)) -
        logDetCriterion (exactInfoMatrix C F T) =
      Real.log (corrDSensitivity C F T x₀) := by
  rw [logDetCriterion_def, logDetCriterion_def, det_exactInfoMatrix_insert hC hM.isUnit hx₀,
    Real.log_mul hM.det_pos.ne' (corrDSensitivity_pos hC F hx₀).ne', add_sub_cancel_left]

/-- Exact Sherman–Morrison inverse of `exactInfoMatrix C F (insert x₀ T)` for positive-definite
`C` and `exactInfoMatrix C F T` with `x₀ ∉ T`. -/
theorem inv_exactInfoMatrix_insert {C : Matrix X X ℝ} (hC : C.PosDef) {F : Matrix X P ℝ}
    {T : Finset X} (hM : (exactInfoMatrix C F T).PosDef) {x₀ : X} (hx₀ : x₀ ∉ T) :
    (exactInfoMatrix C F (insert x₀ T))⁻¹ =
      (exactInfoMatrix C F T)⁻¹ -
        (condVar C T x₀ +
          condRegResidual C F T x₀ ⬝ᵥ
            ((exactInfoMatrix C F T)⁻¹ *ᵥ condRegResidual C F T x₀))⁻¹ •
          Matrix.vecMulVec
            ((exactInfoMatrix C F T)⁻¹ *ᵥ condRegResidual C F T x₀)
            ((exactInfoMatrix C F T)⁻¹ *ᵥ condRegResidual C F T x₀) := by
  let M := exactInfoMatrix C F T
  let v := condVar C T x₀
  let r := condRegResidual C F T x₀
  have hv_pos : 0 < v := condVar_pos hC hx₀
  have hd_ne : 1 + v⁻¹ * (r ⬝ᵥ (M⁻¹ *ᵥ r)) ≠ 0 := by
    rw [← corrDSensitivity_eq_one_add hC F hx₀]
    exact (corrDSensitivity_pos hC F hx₀).ne'
  have hM_inv_sym : M⁻¹ᵀ = M⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.inv.isHermitian
  have hr_vecMul : r ᵥ* M⁻¹ = M⁻¹ *ᵥ r := by
    rw [← Matrix.mulVec_transpose, hM_inv_sym]
  have hcoef : v⁻¹ / (1 + v⁻¹ * (r ⬝ᵥ (M⁻¹ *ᵥ r))) = (v + r ⬝ᵥ (M⁻¹ *ᵥ r))⁻¹ := by
    have hfac : v * (1 + v⁻¹ * (r ⬝ᵥ (M⁻¹ *ᵥ r))) = v + r ⬝ᵥ (M⁻¹ *ᵥ r) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
    rw [← hfac, mul_inv, div_eq_inv_mul, mul_comm]
  rw [exactInfoMatrix_insert hC F hx₀, Matrix.sherman_morrison_inv_add_smul_vecMulVec hM.isUnit
    v⁻¹ hd_ne, hr_vecMul, hcoef]

/-- **Exact Sherman–Morrison A-criterion one-point improvement formula**: for positive-definite
`C` and `M_T = exactInfoMatrix C F T` with `x₀ ∉ T`,
`Φ_A(M_{T ∪ {x₀}}) - Φ_A(M_T) = (f̃(x₀)ᵀ M_T⁻² f̃(x₀)) / (σ̃²(x₀) + f̃(x₀)ᵀ M_T⁻¹ f̃(x₀))`. -/
theorem negTraceInvCriterion_exactInfoMatrix_insert_sub {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {T : Finset X} (hM : (exactInfoMatrix C F T).PosDef) {x₀ : X}
    (hx₀ : x₀ ∉ T) :
    negTraceInvCriterion (exactInfoMatrix C F (insert x₀ T)) -
        negTraceInvCriterion (exactInfoMatrix C F T) =
      (condRegResidual C F T x₀ ⬝ᵥ
          (((exactInfoMatrix C F T)⁻¹ * (exactInfoMatrix C F T)⁻¹) *ᵥ
            condRegResidual C F T x₀)) /
        (condVar C T x₀ +
          condRegResidual C F T x₀ ⬝ᵥ
            ((exactInfoMatrix C F T)⁻¹ *ᵥ condRegResidual C F T x₀)) := by
  let M := exactInfoMatrix C F T
  let r := condRegResidual C F T x₀
  have hM_inv_sym : M⁻¹ᵀ = M⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.inv.isHermitian
  have hquad_sq : (M⁻¹ *ᵥ r) ⬝ᵥ (M⁻¹ *ᵥ r) = r ⬝ᵥ ((M⁻¹ * M⁻¹) *ᵥ r) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_inv_sym, Matrix.mulVec_mulVec,
      dotProduct_comm]
  rw [negTraceInvCriterion_def, negTraceInvCriterion_def, inv_exactInfoMatrix_insert hC hM hx₀,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul, hquad_sq,
    div_eq_inv_mul]
  ring

/-- Bridge relating the exact Sherman–Morrison A-criterion improvement to `corrASensitivity` and
`corrDSensitivity`: `Φ_A(M_{T ∪ {x₀}}) - Φ_A(M_T)` equals
`(corrASensitivity C F T x₀ + tr(M_T⁻¹)) / corrDSensitivity C F T x₀`. -/
theorem negTraceInvCriterion_exactInfoMatrix_insert_sub_eq_div {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {T : Finset X} (hM : (exactInfoMatrix C F T).PosDef) {x₀ : X}
    (hx₀ : x₀ ∉ T) :
    negTraceInvCriterion (exactInfoMatrix C F (insert x₀ T)) -
        negTraceInvCriterion (exactInfoMatrix C F T) =
      (corrASensitivity C F T x₀ + ((exactInfoMatrix C F T)⁻¹).trace) /
        corrDSensitivity C F T x₀ := by
  have hv_ne : condVar C T x₀ ≠ 0 := (condVar_pos hC hx₀).ne'
  rw [negTraceInvCriterion_exactInfoMatrix_insert_sub hC hM hx₀, corrASensitivity_def,
    sub_add_cancel, corrDSensitivity_def, inv_mul_eq_div, div_div_div_cancel_right₀ hv_ne]

end FiniteP

end DecidableX

end CorrelatedSensitivityAndSchur

/-! ### 4. Fedorov's BKSF Single-Point Exchange Algorithm (`\label{algo:BKSF}`, Appendix A.4) -/

section BKSFAlgorithm

variable {X : Type*} [DecidableEq X]

/-- Minimum leave-one-out sensitivity `sens_drop = min_{x ∈ T} φ(x; T \ {x})` over the current
exact design `T`. -/
def bksfSensDrop (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) : ℝ :=
  T.inf' hT fun x ↦ φ x (T.erase x)

theorem bksfSensDrop_def (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfSensDrop φ T hT = T.inf' hT fun x ↦ φ x (T.erase x) := by rfl

/-- Every point `x ∈ T` has leave-one-out sensitivity at least `bksfSensDrop φ T hT`. -/
theorem bksfSensDrop_le (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) {x : X}
    (hx : x ∈ T) : bksfSensDrop φ T hT ≤ φ x (T.erase x) :=
  Finset.inf'_le (fun y ↦ φ y (T.erase y)) hx

@[simp, grind =]
theorem le_bksfSensDrop_iff (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) {c : ℝ} :
    c ≤ bksfSensDrop φ T hT ↔ ∀ x ∈ T, c ≤ φ x (T.erase x) := by
  simp [bksfSensDrop_def]

/-- Dropped design point `x_k ∈ T` achieving `φ(x_k; T \ {x_k}) = bksfSensDrop φ T hT`. -/
def bksfDropPoint (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) : X :=
  (Finset.exists_mem_eq_inf' hT fun x ↦ φ x (T.erase x)).choose

/-- `bksfDropPoint φ T hT` belongs to `T`. -/
theorem bksfDropPoint_mem (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfDropPoint φ T hT ∈ T :=
  (Finset.exists_mem_eq_inf' hT fun x ↦ φ x (T.erase x)).choose_spec.1

/-- `bksfDropPoint φ T hT` achieves `bksfSensDrop φ T hT`. -/
theorem bksfDropPoint_spec (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    φ (bksfDropPoint φ T hT) (T.erase (bksfDropPoint φ T hT)) = bksfSensDrop φ T hT :=
  (Finset.exists_mem_eq_inf' hT fun x ↦ φ x (T.erase x)).choose_spec.2.symm

/-- Minimality of `bksfDropPoint` across all points of `T`. -/
theorem bksfDropPoint_le (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) {x : X}
    (hx : x ∈ T) :
    φ (bksfDropPoint φ T hT) (T.erase (bksfDropPoint φ T hT)) ≤ φ x (T.erase x) := by
  rw [bksfDropPoint_spec φ T hT]
  exact bksfSensDrop_le φ T hT hx

section FiniteGrid

variable [Fintype X]

/-- Candidate set `C = X \ (T \ {x_k})` after removing the dropped point `x_k`. -/
def bksfCandidates (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) : Finset X :=
  Finset.univ \ T.erase (bksfDropPoint φ T hT)

theorem bksfCandidates_def (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfCandidates φ T hT = Finset.univ \ T.erase (bksfDropPoint φ T hT) := by rfl

@[simp, grind =]
theorem mem_bksfCandidates_iff (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) {y : X} :
    y ∈ bksfCandidates φ T hT ↔ y ∉ T.erase (bksfDropPoint φ T hT) := by
  simp [bksfCandidates_def]

/-- The dropped point `bksfDropPoint φ T hT` always belongs to `bksfCandidates φ T hT`. -/
theorem bksfDropPoint_mem_bksfCandidates (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfDropPoint φ T hT ∈ bksfCandidates φ T hT := by
  rw [mem_bksfCandidates_iff]
  exact Finset.notMem_erase _ T

/-- The candidate set `bksfCandidates φ T hT` is nonempty because it contains `bksfDropPoint`. -/
theorem bksfCandidates_nonempty (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    (bksfCandidates φ T hT).Nonempty :=
  ⟨bksfDropPoint φ T hT, bksfDropPoint_mem_bksfCandidates φ T hT⟩

/-- Cardinality `m = card(C) = card(X) - (card(T) - 1)` of `bksfCandidates`. -/
theorem card_bksfCandidates (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    (bksfCandidates φ T hT).card = Fintype.card X - (T.card - 1) := by
  rw [bksfCandidates_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_erase_of_mem (bksfDropPoint_mem φ T hT)]

/-- Maximum candidate augmentation sensitivity `sens_add = max_{y ∈ C} φ(y; T_{-k})`. -/
def bksfSensAdd (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) : ℝ :=
  (bksfCandidates φ T hT).sup' (bksfCandidates_nonempty φ T hT) fun y ↦
    φ y (T.erase (bksfDropPoint φ T hT))

theorem bksfSensAdd_def (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfSensAdd φ T hT =
      (bksfCandidates φ T hT).sup' (bksfCandidates_nonempty φ T hT) fun y ↦
        φ y (T.erase (bksfDropPoint φ T hT)) := by rfl

/-- Every candidate `y ∉ T.erase (bksfDropPoint φ T hT)` satisfies
`φ y (T.erase (bksfDropPoint φ T hT)) ≤ bksfSensAdd φ T hT`. -/
theorem le_bksfSensAdd (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) {y : X}
    (hy : y ∉ T.erase (bksfDropPoint φ T hT)) :
    φ y (T.erase (bksfDropPoint φ T hT)) ≤ bksfSensAdd φ T hT :=
  Finset.le_sup' (fun z ↦ φ z (T.erase (bksfDropPoint φ T hT)))
    ((mem_bksfCandidates_iff φ T hT).mpr hy)

@[simp, grind =]
theorem bksfSensAdd_le_iff (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) {c : ℝ} :
    bksfSensAdd φ T hT ≤ c ↔
      ∀ y : X, y ∉ T.erase (bksfDropPoint φ T hT) →
        φ y (T.erase (bksfDropPoint φ T hT)) ≤ c := by
  simp [bksfSensAdd_def]

/-- Added candidate point `x̄_l ∈ C` achieving `φ(x̄_l; T_{-k}) = bksfSensAdd φ T hT`. -/
def bksfAddPoint (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) : X :=
  (Finset.exists_mem_eq_sup' (bksfCandidates_nonempty φ T hT) fun y ↦
    φ y (T.erase (bksfDropPoint φ T hT))).choose

/-- `bksfAddPoint φ T hT` belongs to `bksfCandidates φ T hT`. -/
theorem bksfAddPoint_mem_bksfCandidates (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfAddPoint φ T hT ∈ bksfCandidates φ T hT :=
  (Finset.exists_mem_eq_sup' (bksfCandidates_nonempty φ T hT) fun y ↦
    φ y (T.erase (bksfDropPoint φ T hT))).choose_spec.1

/-- `bksfAddPoint φ T hT` does not belong to the reduced design `T.erase (bksfDropPoint φ T hT)`.
-/
theorem bksfAddPoint_notMem_erase (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfAddPoint φ T hT ∉ T.erase (bksfDropPoint φ T hT) :=
  (mem_bksfCandidates_iff φ T hT).mp (bksfAddPoint_mem_bksfCandidates φ T hT)

/-- `bksfAddPoint φ T hT` achieves `bksfSensAdd φ T hT`. -/
theorem bksfAddPoint_spec (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    φ (bksfAddPoint φ T hT) (T.erase (bksfDropPoint φ T hT)) = bksfSensAdd φ T hT :=
  (Finset.exists_mem_eq_sup' (bksfCandidates_nonempty φ T hT) fun y ↦
    φ y (T.erase (bksfDropPoint φ T hT))).choose_spec.2.symm

/-- Next exact design `T' = T_{-k} ∪ {x̄_l}` produced by one BKSF exchange step. -/
def bksfNextDesign (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) : Finset X :=
  insert (bksfAddPoint φ T hT) (T.erase (bksfDropPoint φ T hT))

theorem bksfNextDesign_def (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfNextDesign φ T hT =
      insert (bksfAddPoint φ T hT) (T.erase (bksfDropPoint φ T hT)) := by rfl

/-- `bksfNextDesign φ T hT` is always nonempty. -/
theorem bksfNextDesign_nonempty (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    (bksfNextDesign φ T hT).Nonempty :=
  Finset.insert_nonempty _ _

/-- **Cardinality preservation of the BKSF exchange step**: `(bksfNextDesign φ T hT).card = T.card`.
-/
@[simp, grind =]
theorem card_bksfNextDesign (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    (bksfNextDesign φ T hT).card = T.card := by
  rw [bksfNextDesign_def, Finset.card_insert_of_notMem (bksfAddPoint_notMem_erase φ T hT),
    Finset.card_erase_add_one (bksfDropPoint_mem φ T hT)]

/-- Stopping predicate `sens_add - sens_drop ≤ 0` of the BKSF exchange step. -/
def bksfAbort (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) : Prop :=
  bksfSensAdd φ T hT - bksfSensDrop φ T hT ≤ 0

theorem bksfAbort_def (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfAbort φ T hT ↔ bksfSensAdd φ T hT - bksfSensDrop φ T hT ≤ 0 := Iff.rfl

/-- **Sensitivity monotonicity**: because the dropped point `x_k` belongs to the candidate set
`X \ T_{-k}`, `bksfSensDrop φ T hT ≤ bksfSensAdd φ T hT`. -/
theorem bksfSensDrop_le_bksfSensAdd (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfSensDrop φ T hT ≤ bksfSensAdd φ T hT := by
  rw [← bksfDropPoint_spec φ T hT]
  exact le_bksfSensAdd φ T hT (Finset.notMem_erase _ T)

/-- Because `bksfSensDrop ≤ bksfSensAdd`, the stopping condition `bksfAbort` holds if and only if
`bksfSensAdd φ T hT = bksfSensDrop φ T hT`. -/
@[simp, grind =]
theorem bksfAbort_iff_eq (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    bksfAbort φ T hT ↔ bksfSensAdd φ T hT = bksfSensDrop φ T hT := by
  rw [bksfAbort_def]
  have hle := bksfSensDrop_le_bksfSensAdd φ T hT
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Non-termination at a step is equivalent to a strict sensitivity gain
`bksfSensDrop φ T hT < bksfSensAdd φ T hT`. -/
theorem not_bksfAbort_iff_lt (φ : X → Finset X → ℝ) (T : Finset X) (hT : T.Nonempty) :
    ¬ bksfAbort φ T hT ↔ bksfSensDrop φ T hT < bksfSensAdd φ T hT := by
  rw [bksfAbort_def, not_le, sub_pos]

/-- **Local 1-exchange optimality at termination**: when `bksfAbort φ T hT` holds, no candidate
point `y ∉ T.erase x_k` exceeds the sensitivity of the dropped point `x_k` relative to `T_{-k}`. -/
theorem le_drop_of_bksfAbort {φ : X → Finset X → ℝ} {T : Finset X} {hT : T.Nonempty}
    (hAbort : bksfAbort φ T hT) {y : X} (hy : y ∉ T.erase (bksfDropPoint φ T hT)) :
    φ y (T.erase (bksfDropPoint φ T hT)) ≤
      φ (bksfDropPoint φ T hT) (T.erase (bksfDropPoint φ T hT)) := by
  calc φ y (T.erase (bksfDropPoint φ T hT))
      ≤ bksfSensAdd φ T hT := le_bksfSensAdd φ T hT hy
    _ = bksfSensDrop φ T hT := (bksfAbort_iff_eq φ T hT).mp hAbort
    _ = φ (bksfDropPoint φ T hT) (T.erase (bksfDropPoint φ T hT)) :=
        (bksfDropPoint_spec φ T hT).symm

/-- On any non-aborting step, the added point differs from the dropped point, and hence
`bksfNextDesign φ T hT ≠ T`. -/
theorem bksfNextDesign_ne_of_not_bksfAbort {φ : X → Finset X → ℝ} {T : Finset X} {hT : T.Nonempty}
    (hNotAbort : ¬ bksfAbort φ T hT) : bksfNextDesign φ T hT ≠ T := by
  intro heq
  have hlt : φ (bksfDropPoint φ T hT) (T.erase (bksfDropPoint φ T hT)) <
      φ (bksfAddPoint φ T hT) (T.erase (bksfDropPoint φ T hT)) := by
    rw [bksfDropPoint_spec φ T hT, bksfAddPoint_spec φ T hT]
    exact (not_bksfAbort_iff_lt φ T hT).mp hNotAbort
  have hne_pt : bksfAddPoint φ T hT ≠ bksfDropPoint φ T hT := fun hpt ↦ by
    rw [hpt] at hlt; exact lt_irrefl _ hlt
  have hmem : bksfAddPoint φ T hT ∈ bksfNextDesign φ T hT := by
    rw [bksfNextDesign_def]; exact Finset.mem_insert_self _ _
  rw [heq] at hmem
  exact bksfAddPoint_notMem_erase φ T hT (Finset.mem_erase.mpr ⟨hne_pt, hmem⟩)

/-- Bundled nonempty exact design iterate `(T_k, hT_k)` generated by the BKSF exchange step from
`(T₀, hT₀)`. -/
def bksfIter (φ : X → Finset X → ℝ) (T₀ : Finset X) (hT₀ : T₀.Nonempty) :
    ℕ → {S : Finset X // S.Nonempty}
  | 0 => ⟨T₀, hT₀⟩
  | k + 1 =>
    let cur := bksfIter φ T₀ hT₀ k
    ⟨bksfNextDesign φ cur.1 cur.2, bksfNextDesign_nonempty φ cur.1 cur.2⟩

/-- Iterated BKSF design sequence `T_0, T_1, T_2, ...` generated by repeatedly applying
`bksfNextDesign` from a nonempty initial design `T₀`. -/
def bksfSeq (φ : X → Finset X → ℝ) (T₀ : Finset X) (hT₀ : T₀.Nonempty) (k : ℕ) : Finset X :=
  (bksfIter φ T₀ hT₀ k).1

theorem bksfSeq_def (φ : X → Finset X → ℝ) (T₀ : Finset X) (hT₀ : T₀.Nonempty) (k : ℕ) :
    bksfSeq φ T₀ hT₀ k = (bksfIter φ T₀ hT₀ k).1 := by rfl

@[simp, grind =]
theorem bksfSeq_zero (φ : X → Finset X → ℝ) (T₀ : Finset X) (hT₀ : T₀.Nonempty) :
    bksfSeq φ T₀ hT₀ 0 = T₀ := by rfl

/-- Every iterate `bksfSeq φ T₀ hT₀ k` is nonempty. -/
theorem bksfSeq_nonempty (φ : X → Finset X → ℝ) (T₀ : Finset X) (hT₀ : T₀.Nonempty) (k : ℕ) :
    (bksfSeq φ T₀ hT₀ k).Nonempty :=
  (bksfIter φ T₀ hT₀ k).2

@[simp, grind =]
theorem bksfSeq_succ (φ : X → Finset X → ℝ) (T₀ : Finset X) (hT₀ : T₀.Nonempty) (k : ℕ) :
    bksfSeq φ T₀ hT₀ (k + 1) =
      bksfNextDesign φ (bksfSeq φ T₀ hT₀ k) (bksfSeq_nonempty φ T₀ hT₀ k) := by rfl

/-- Every iterate `bksfSeq φ T₀ hT₀ k` has the same cardinality as `T₀`. -/
@[simp, grind =]
theorem card_bksfSeq (φ : X → Finset X → ℝ) (T₀ : Finset X) (hT₀ : T₀.Nonempty) (k : ℕ) :
    (bksfSeq φ T₀ hT₀ k).card = T₀.card := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bksfSeq_succ, card_bksfNextDesign, ih]

section DOptimalAscent

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **Strict D-optimality determinant ascent of the BKSF exchange step**: when `φ` is the
correlated D-sensitivity `(x, S) ↦ corrDSensitivity C F S x`, `C` is positive definite, the reduced
`(n - 1)`-point information matrix `exactInfoMatrix C F (T.erase x_k)` is invertible, and
`¬ bksfAbort φ T hT`, one BKSF exchange step strictly increases `(exactInfoMatrix C F ·).det`. -/
theorem det_exactInfoMatrix_lt_bksfNextDesign {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {T : Finset X} (hT : T.Nonempty)
    (hUnit : IsUnit (exactInfoMatrix C F
      (T.erase (bksfDropPoint (fun x S ↦ corrDSensitivity C F S x) T hT))))
    (hNotAbort : ¬ bksfAbort (fun x S ↦ corrDSensitivity C F S x) T hT) :
    (exactInfoMatrix C F T).det <
      (exactInfoMatrix C F
        (bksfNextDesign (fun x S ↦ corrDSensitivity C F S x) T hT)).det := by
  set φ : X → Finset X → ℝ := fun x S ↦ corrDSensitivity C F S x
  set xk := bksfDropPoint φ T hT
  set Tminus := T.erase xk
  have hpsd : (exactInfoMatrix C F Tminus).PosSemidef := posSemidef_exactInfoMatrix hC F Tminus
  have hdet_ne : (exactInfoMatrix C F Tminus).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hpd : (exactInfoMatrix C F Tminus).PosDef := hpsd.posDef_iff_det_ne_zero.mpr hdet_ne
  have hT_eq : insert xk Tminus = T := Finset.insert_erase (bksfDropPoint_mem φ T hT)
  have hdet_T : (exactInfoMatrix C F T).det =
      (exactInfoMatrix C F Tminus).det * bksfSensDrop φ T hT := by
    calc (exactInfoMatrix C F T).det
        = (exactInfoMatrix C F (insert xk Tminus)).det := by rw [hT_eq]
      _ = (exactInfoMatrix C F Tminus).det * corrDSensitivity C F Tminus xk :=
          det_exactInfoMatrix_insert hC hUnit (Finset.notMem_erase xk T)
      _ = (exactInfoMatrix C F Tminus).det * bksfSensDrop φ T hT :=
          congrArg ((exactInfoMatrix C F Tminus).det * ·) (bksfDropPoint_spec φ T hT)
  have hdet_next : (exactInfoMatrix C F (bksfNextDesign φ T hT)).det =
      (exactInfoMatrix C F Tminus).det * bksfSensAdd φ T hT := by
    calc (exactInfoMatrix C F (bksfNextDesign φ T hT)).det
        = (exactInfoMatrix C F (insert (bksfAddPoint φ T hT) Tminus)).det := by
          rw [bksfNextDesign_def]
      _ = (exactInfoMatrix C F Tminus).det * corrDSensitivity C F Tminus (bksfAddPoint φ T hT) :=
          det_exactInfoMatrix_insert hC hUnit (bksfAddPoint_notMem_erase φ T hT)
      _ = (exactInfoMatrix C F Tminus).det * bksfSensAdd φ T hT :=
          congrArg ((exactInfoMatrix C F Tminus).det * ·) (bksfAddPoint_spec φ T hT)
  rw [hdet_T, hdet_next]
  exact mul_lt_mul_of_pos_left ((not_bksfAbort_iff_lt φ T hT).mp hNotAbort) hpd.det_pos

/-- Any `m` consecutive non-aborting BKSF steps with invertible reduced `(n - 1)`-point
information matrices visit `m + 1` pairwise distinct `n`-point designs, so
`m + 1 ≤ ((Finset.univ : Finset X).powersetCard n).card = (Fintype.card X).choose n`. -/
theorem bksf_nonAbort_steps_lt_powersetCard {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {n m : ℕ} {T : ℕ → Finset X} (hT : ∀ k ≤ m, (T k).Nonempty)
    (hcard₀ : (T 0).card = n)
    (hstep : ∀ (k : ℕ) (hk : k < m),
      T (k + 1) = bksfNextDesign (fun x S ↦ corrDSensitivity C F S x) (T k) (hT k hk.le))
    (hUnit : ∀ (k : ℕ) (hk : k < m),
      IsUnit (exactInfoMatrix C F
        ((T k).erase (bksfDropPoint (fun x S ↦ corrDSensitivity C F S x) (T k) (hT k hk.le)))))
    (hNotAbort : ∀ (k : ℕ) (hk : k < m),
      ¬ bksfAbort (fun x S ↦ corrDSensitivity C F S x) (T k) (hT k hk.le)) :
    m + 1 ≤ ((Finset.univ : Finset X).powersetCard n).card ∧
      ((Finset.univ : Finset X).powersetCard n).card = (Fintype.card X).choose n := by
  have hcard : ∀ k ≤ m, (T k).card = n := fun k hk ↦ by
    induction k with
    | zero => exact hcard₀
    | succ k ih =>
      rw [hstep k (Nat.lt_of_succ_le hk), card_bksfNextDesign, ih (Nat.le_of_succ_le hk)]
  have hstep_lt : ∀ (k : ℕ) (hk : k < m),
      (exactInfoMatrix C F (T k)).det < (exactInfoMatrix C F (T (k + 1))).det := fun k hk ↦ by
    rw [hstep k hk]
    exact det_exactInfoMatrix_lt_bksfNextDesign hC (hT k hk.le) (hUnit k hk) (hNotAbort k hk)
  have hstrict : StrictMono fun i : Fin (m + 1) ↦ (exactInfoMatrix C F (T i.1)).det := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    induction j, hij using Nat.le_induction with
    | base => exact hstep_lt i (Nat.lt_of_succ_lt_succ hj)
    | succ k _ ih =>
      exact (ih (Nat.lt_of_succ_lt hj)).trans (hstep_lt k (Nat.lt_of_succ_lt_succ hj))
  let emb : Fin (m + 1) → ↥((Finset.univ : Finset X).powersetCard n) := fun i ↦
    ⟨T i.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard i.1 (Nat.le_of_lt_succ i.2)⟩⟩
  have hinj : Function.Injective emb := fun i j hij ↦ by
    have hTi : T i.1 = T j.1 := congrArg Subtype.val hij
    exact hstrict.injective (by rw [hTi])
  have hle : m + 1 ≤ ((Finset.univ : Finset X).powersetCard n).card := by
    simpa using Fintype.card_le_of_injective emb hinj
  exact ⟨hle, by rw [Finset.card_powersetCard, Finset.card_univ]⟩

/-- **Finite Termination of Fedorov's BKSF Exchange Algorithm**: starting from any nonempty
`n`-point design `T₀ : Finset X`, if every non-aborting step up to
`K = ((Finset.univ : Finset X).powersetCard n).card = (Fintype.card X).choose n` has an invertible
reduced `(n - 1)`-point information matrix, then the BKSF exchange algorithm terminates
(`bksfAbort` holds) at some step `k < K` (hence in at most `(Fintype.card X).choose n - 1`
exchanges). -/
theorem bksf_terminates_in_bounded_steps {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {T₀ : Finset X} (hT₀ : T₀.Nonempty) {n : ℕ} (hcard₀ : T₀.card = n)
    (hUnit : ∀ k < ((Finset.univ : Finset X).powersetCard n).card,
      ¬ bksfAbort (fun x S ↦ corrDSensitivity C F S x)
          (bksfSeq (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k)
          (bksfSeq_nonempty (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k) →
        IsUnit (exactInfoMatrix C F
          ((bksfSeq (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k).erase
            (bksfDropPoint (fun x S ↦ corrDSensitivity C F S x)
              (bksfSeq (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k)
              (bksfSeq_nonempty (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k))))) :
    ∃ k < ((Finset.univ : Finset X).powersetCard n).card,
      bksfAbort (fun x S ↦ corrDSensitivity C F S x)
        (bksfSeq (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k)
        (bksfSeq_nonempty (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k) := by
  set φ : X → Finset X → ℝ := fun x S ↦ corrDSensitivity C F S x
  set K := ((Finset.univ : Finset X).powersetCard n).card
  by_contra hno
  push Not at hno
  have hbound := bksf_nonAbort_steps_lt_powersetCard hC
    (n := n) (m := K) (T := bksfSeq φ T₀ hT₀)
    (fun k _ ↦ bksfSeq_nonempty φ T₀ hT₀ k)
    hcard₀
    (fun k _ ↦ bksfSeq_succ φ T₀ hT₀ k)
    (fun k hk ↦ hUnit k hk (hno k hk))
    hno
  exact Nat.not_succ_le_self K hbound.1

end DOptimalAscent

end FiniteGrid

end BKSFAlgorithm

/-! ### 5. Correlated Multi-Parameter Inhabitation and Non-Vacuity Witness -/

section Witness

/-- Concrete correlated multi-parameter witness (`X = Fin 4`, `P = Fin 2`, `n = 3`) with a
non-diagonal positive-definite equicorrelated covariance matrix `C = 1 + 1 1ᵀ` (`C 0 1 = 1 ≠ 0`),
a `3`-point initial design `T₀ = {0, 1, 2}`, and nonsingular `(n - 1) = 2`-point reduced
information matrices across all `2`-point subsets of `Fin 4`, certifying non-vacuous termination of
`bksf_terminates_in_bounded_steps`. -/
theorem exists_correlated_bksf_termination_witness :
    ∃ (C : Matrix (Fin 4) (Fin 4) ℝ) (F : Matrix (Fin 4) (Fin 2) ℝ) (T₀ : Finset (Fin 4))
      (hT₀ : T₀.Nonempty),
      C.PosDef ∧
      C 0 1 ≠ 0 ∧
      T₀.card = 3 ∧
      (∀ S : Finset (Fin 4), S.card = 2 → IsUnit (exactInfoMatrix C F S)) ∧
      ∃ k < ((Finset.univ : Finset (Fin 4)).powersetCard 3).card,
        bksfAbort (fun x S ↦ corrDSensitivity C F S x)
          (bksfSeq (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k)
          (bksfSeq_nonempty (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀ k) := by
  let ones : Fin 4 → ℝ := fun _ ↦ 1
  let C : Matrix (Fin 4) (Fin 4) ℝ := 1 + Matrix.vecMulVec ones ones
  let F : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ if j.1 = 0 then 1 else (i.1 : ℝ)
  let T₀ : Finset (Fin 4) := {0, 1, 2}
  have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp (by decide)
  have hC : C.PosDef := by
    simpa only [C, star_trivial] using
      (Matrix.PosDef.one (n := Fin 4) (R := ℝ)).add_vecMulVec_self_star ones
  have hC_off : C 0 1 ≠ 0 := by
    simp [C, ones, Matrix.vecMulVec_apply]
  have hT₀_card : T₀.card = 3 := by decide
  have hAll2 : ∀ S : Finset (Fin 4), S.card = 2 → IsUnit (exactInfoMatrix C F S) := by
    intro S hS
    refine isUnit_exactInfoMatrix hC fun u v huv ↦ ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    have ha := congrFun huv ⟨a, Finset.mem_insert_self a {b}⟩
    have hb := congrFun huv ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    simp only [Matrix.mulVec, dotProduct, exactDesignMatrix_apply, F, Matrix.of_apply,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, one_mul] at ha hb
    have hab_val : (a.1 : ℝ) ≠ (b.1 : ℝ) := by
      exact_mod_cast Fin.val_ne_of_ne hab
    have h1 : u 1 = v 1 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hab_val)
      linarith
    rw [h1] at ha
    have h0 : u 0 = v 0 := by linarith
    ext j; fin_cases j
    · exact h0
    · exact h1
  have hTerm := bksf_terminates_in_bounded_steps (C := C) (F := F) (T₀ := T₀)
    hC hT₀_ne hT₀_card fun k _ _ ↦ by
      apply hAll2
      have hk_card :
          (bksfSeq (fun x S ↦ corrDSensitivity C F S x) T₀ hT₀_ne k).card = 3 := by
        rw [card_bksfSeq, hT₀_card]
      rw [Finset.card_erase_of_mem (bksfDropPoint_mem _ _ _), hk_card]
  exact ⟨C, F, T₀, hT₀_ne, hC, hC_off, hT₀_card, hAll2, hTerm⟩

end Witness

end Papers.arxiv_2103_02989
