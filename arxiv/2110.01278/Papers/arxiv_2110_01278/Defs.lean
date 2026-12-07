module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Roald, Carla Schenker, Vince D.
   Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar, "An AO-ADMM approach to
   constraining PARAFAC2 on all modes", arXiv:2110.01278 (v3), https://arxiv.org/abs/2110.01278,
   DOI: https://doi.org/10.1137/21M1450033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Models, Constraints, Metrics, and AO-ADMM Operators for Constrained PARAFAC2

Core mathematical carriers, objective functions, evaluation metrics, and closed-form subproblem
update operators for the regularized PARAFAC2 tensor decomposition and its alternating
optimization with alternating direction method of multipliers (AO-ADMM) framework.

## Main declarations

* `Papers.arxiv_2110_01278.cpTensor`, `Papers.arxiv_2110_01278.cpSlice`,
  `Papers.arxiv_2110_01278.cpTensor_slice_eq_cpSlice` — third-order CANDECOMP/PARAFAC outer
  product sum and its frontal-slice matrix representation.
* `Papers.arxiv_2110_01278.parafac2Slice` — ragged PARAFAC2 frontal-slice model
  `A * diagonal (d k) * (B k)ᵀ`.
* `Papers.arxiv_2110_01278.stiefelSet`, `Papers.arxiv_2110_01278.parafac2ConstraintSet`,
  `Papers.arxiv_2110_01278.kiersParamSet`, `Papers.arxiv_2110_01278.kiersParamMap` —
  column-orthonormal matrix set, constant cross-product PARAFAC2 constraint set, and orthogonal
  factorization map.
* `Papers.arxiv_2110_01278.stiefelOrbit`, `Papers.arxiv_2110_01278.orbitDistSq` — left
  orthonormal orbit of a blueprint matrix and squared Frobenius point-to-orbit distance.
* `Papers.arxiv_2110_01278.normalEqEstimator`, `Papers.arxiv_2110_01278.cwSNR`,
  `Papers.arxiv_2110_01278.relSSE`, `Papers.arxiv_2110_01278.modeFMS`,
  `Papers.arxiv_2110_01278.parafac2FMS`, `Papers.arxiv_2110_01278.tripleCosine` — noisy
  least-squares slice estimator, column-wise signal-to-noise ratio, relative sum of squared
  errors, factor match scores, and triple-cosine degeneracy metric.
* `Papers.arxiv_2110_01278.parafac2DataLoss`, `Papers.arxiv_2110_01278.regParafac2Obj`,
  `Papers.arxiv_2110_01278.flexCouplingObj` — squared Frobenius PARAFAC2 fidelity loss,
  regularized PARAFAC2 objective, and flexible-coupling objective.
* `Papers.arxiv_2110_01278.bLossUpdate`, `Papers.arxiv_2110_01278.procrustesStep`,
  `Papers.arxiv_2110_01278.psetApproxDeltaUpdate`, `Papers.arxiv_2110_01278.aCmfProxUpdate`,
  `Papers.arxiv_2110_01278.aRidgeProxUpdate`, `Papers.arxiv_2110_01278.dCmfProxUpdate`,
  `Papers.arxiv_2110_01278.rhoAHeuristic`, `Papers.arxiv_2110_01278.rhoBHeuristic`,
  `Papers.arxiv_2110_01278.rhoDHeuristic` — closed-form AO-ADMM subproblem updates and
  trace-based penalty heuristics.

## Source correspondence

`arXiv:2110.01278v3` (`main.tex`):
* ``, `` (lines 26–33): `cpTensor`, `cpSlice`,
  `cpTensor_slice_eq_cpSlice`.
* ``, ``, ``,
  `` (lines 72–115, 135–138): `stiefelSet`, `parafac2Slice`,
  `parafac2ConstraintSet`, `kiersParamSet`, `kiersParamMap`, `stiefelOrbit`, `orbitDistSq`.
* `` (lines 116–129): `normalEqEstimator`, `cwSNR`.
* Subsection 3.4 (lines 158–168): `flexCouplingObj`.
* ``, ``, ``, ``,
  ``, `` (lines 171–183, 252–326):
  `parafac2DataLoss`, `regParafac2Obj`, `bLossUpdate`, `procrustesStep`, `psetApproxDeltaUpdate`.
* ``, ``, ``,
  ``, `` (lines 328–402, 449–452):
  `aCmfProxUpdate`, `aRidgeProxUpdate`, `dCmfProxUpdate`, `rhoAHeuristic`, `rhoBHeuristic`,
  `rhoDHeuristic`.
* ``, `` (lines 487–504, 574–578): `relSSE`, `modeFMS`,
  `parafac2FMS`, `tripleCosine`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` regarding Table 2, line 435,
handled in `ProximalPenalties.lean`).
-/

public section

namespace Papers.arxiv_2110_01278

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

/-! ### 1. CP and PARAFAC2 Tensor Models -/

/-- Entrywise third-order CANDECOMP/PARAFAC (CP) model formed as the sum of `R` rank-one outer
products of columns of factor matrices `A`, `B`, and `C`. -/
def cpTensor {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (B : Matrix (Fin J) (Fin R) ℝ)
    (C : Matrix (Fin K) (Fin R) ℝ) (i : Fin I) (j : Fin J) (k : Fin K) : ℝ :=
  ∑ r : Fin R, A i r * B j r * C k r

theorem cpTensor_def {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (B : Matrix (Fin J) (Fin R) ℝ)
    (C : Matrix (Fin K) (Fin R) ℝ) :
    cpTensor A B C = fun i j k ↦ ∑ r : Fin R, A i r * B j r * C k r := by rfl

@[simp]
theorem cpTensor_apply {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (B : Matrix (Fin J) (Fin R) ℝ)
    (C : Matrix (Fin K) (Fin R) ℝ) (i : Fin I) (j : Fin J) (k : Fin K) :
    cpTensor A B C i j k = ∑ r : Fin R, A i r * B j r * C k r := by rfl

/-- Frontal-slice matrix `A * diagonal (C k) * Bᵀ` of an `R`-component CP decomposition at slice
index `k`. -/
def cpSlice {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (B : Matrix (Fin J) (Fin R) ℝ)
    (C : Matrix (Fin K) (Fin R) ℝ) (k : Fin K) : Matrix (Fin I) (Fin J) ℝ :=
  A * diagonal (fun r ↦ C k r) * Bᵀ

theorem cpSlice_def {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (B : Matrix (Fin J) (Fin R) ℝ)
    (C : Matrix (Fin K) (Fin R) ℝ) (k : Fin K) :
    cpSlice A B C k = A * diagonal (fun r ↦ C k r) * Bᵀ := by rfl

@[simp]
theorem cpSlice_apply {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (B : Matrix (Fin J) (Fin R) ℝ)
    (C : Matrix (Fin K) (Fin R) ℝ) (k : Fin K) (i : Fin I) (j : Fin J) :
    cpSlice A B C k i j = ∑ r : Fin R, A i r * C k r * B j r := by
  simp [cpSlice, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Each frontal slice of `cpTensor A B C` coincides with the matrix product
`A * diagonal (C k) * Bᵀ`. -/
theorem cpTensor_slice_eq_cpSlice {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B : Matrix (Fin J) (Fin R) ℝ) (C : Matrix (Fin K) (Fin R) ℝ) (k : Fin K) :
    Matrix.of (fun i j ↦ cpTensor A B C i j k) = cpSlice A B C k := by
  ext i j
  simp only [Matrix.of_apply, cpTensor_apply, cpSlice_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Ragged PARAFAC2 frontal-slice model `A * diagonal d_k * B_kᵀ` of size `I × J_k`. -/
def parafac2Slice {I R : ℕ} {J_k : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) : Matrix (Fin I) (Fin J_k) ℝ :=
  A * diagonal d_k * B_kᵀ

theorem parafac2Slice_def {I R J_k : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) :
    parafac2Slice A d_k B_k = A * diagonal d_k * B_kᵀ := by rfl

@[simp]
theorem parafac2Slice_apply {I R J_k : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) (i : Fin I) (j : Fin J_k) :
    parafac2Slice A d_k B_k i j = ∑ r : Fin R, A i r * d_k r * B_k j r := by
  simp [parafac2Slice, Matrix.mul_apply, Matrix.diagonal_apply]

/-- When all evolving factor matrices equal a constant matrix `B`, the PARAFAC2 slice model
reduces to the CP slice model. -/
theorem parafac2Slice_const_eq_cpSlice {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B : Matrix (Fin J) (Fin R) ℝ) (C : Matrix (Fin K) (Fin R) ℝ) (k : Fin K) :
    parafac2Slice A (fun r ↦ C k r) B = cpSlice A B C k := by rfl

/-! ### 2. Stiefel Set, PARAFAC2 Constraint Set, and Orbit Distance -/

/-- The set `𝒪_{n, m} = { P ∈ ℝ^{n × m} | Pᵀ * P = I }` of real `n × m` matrices with orthonormal
columns. -/
def stiefelSet (n m : ℕ) : Set (Matrix (Fin n) (Fin m) ℝ) :=
  { P | P.IsOrthonormalCols }

theorem stiefelSet_def (n m : ℕ) :
    stiefelSet n m = { P : Matrix (Fin n) (Fin m) ℝ | P.IsOrthonormalCols } := by rfl

@[simp]
theorem mem_stiefelSet_iff {n m : ℕ} {P : Matrix (Fin n) (Fin m) ℝ} :
    P ∈ stiefelSet n m ↔ Pᵀ * P = 1 := by
  simp [stiefelSet]

/-- The constant cross-product PARAFAC2 constraint set
`𝒫 = { {B_k}_{k < K} | ∀ k₁ k₂, B_{k₁}ᵀ B_{k₁} = B_{k₂}ᵀ B_{k₂} }` for ragged evolving factor
matrices `B_k ∈ ℝ^{J_k × R}`. -/
def parafac2ConstraintSet {K : ℕ} (J : Fin K → ℕ) (R : ℕ) :
    Set ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :=
  { B | ∀ k₁ k₂ : Fin K, (B k₁)ᵀ * B k₁ = (B k₂)ᵀ * B k₂ }

theorem parafac2ConstraintSet_def {K : ℕ} (J : Fin K → ℕ) (R : ℕ) :
    parafac2ConstraintSet J R =
      { B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ |
        ∀ k₁ k₂ : Fin K, (B k₁)ᵀ * B k₁ = (B k₂)ᵀ * B k₂ } := by rfl

@[simp]
theorem mem_parafac2ConstraintSet_iff {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    {B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ} :
    B ∈ parafac2ConstraintSet J R ↔ ∀ k₁ k₂ : Fin K, (B k₁)ᵀ * B k₁ = (B k₂)ᵀ * B k₂ := by rfl

/-- Parameter space `ℳ = (∏_{k < K} 𝒪_{J_k, R}) × ℝ^{R × R}` of slice-wise column-orthonormal
matrices paired with a shared `R × R` coordinate blueprint matrix. -/
def kiersParamSet {K : ℕ} (J : Fin K → ℕ) (R : ℕ) :
    Set (((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ) :=
  { p | ∀ k : Fin K, p.1 k ∈ stiefelSet (J k) R }

theorem kiersParamSet_def {K : ℕ} (J : Fin K → ℕ) (R : ℕ) :
    kiersParamSet J R =
      { p : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ |
        ∀ k : Fin K, p.1 k ∈ stiefelSet (J k) R } := by rfl

@[simp]
theorem mem_kiersParamSet_iff {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    {p : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ} :
    p ∈ kiersParamSet J R ↔ ∀ k : Fin K, (p.1 k)ᵀ * p.1 k = 1 := by
  simp [kiersParamSet]

/-- Orthogonal factorization map `(P, Δ_B) ↦ (k ↦ P_k * Δ_B)` producing evolving factor matrices
from slice-wise matrices `P_k` and shared blueprint `Δ_B`. -/
def kiersParamMap {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    (p : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ) :
    (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ :=
  fun k ↦ p.1 k * p.2

theorem kiersParamMap_def {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    (p : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ) :
    kiersParamMap p = fun k ↦ p.1 k * p.2 := by rfl

@[simp]
theorem kiersParamMap_apply {K : ℕ} {J : Fin K → ℕ} {R : ℕ}
    (p : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) × Matrix (Fin R) (Fin R) ℝ) (k : Fin K) :
    kiersParamMap p k = p.1 k * p.2 := by rfl

/-- Left orthonormal orbit `𝒪_{n, R} Δ_B = { P * Δ_B | P ∈ 𝒪_{n, R} }` of a blueprint matrix
`Δ_B ∈ ℝ^{R × R}`. -/
def stiefelOrbit (n R : ℕ) (Δ_B : Matrix (Fin R) (Fin R) ℝ) : Set (Matrix (Fin n) (Fin R) ℝ) :=
  (fun P : Matrix (Fin n) (Fin R) ℝ ↦ P * Δ_B) '' stiefelSet n R

theorem stiefelOrbit_def (n R : ℕ) (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    stiefelOrbit n R Δ_B = (fun P : Matrix (Fin n) (Fin R) ℝ ↦ P * Δ_B) '' stiefelSet n R := by rfl

@[simp]
theorem mem_stiefelOrbit_iff {n R : ℕ} {Δ_B : Matrix (Fin R) (Fin R) ℝ}
    {B : Matrix (Fin n) (Fin R) ℝ} :
    B ∈ stiefelOrbit n R Δ_B ↔
      ∃ P : Matrix (Fin n) (Fin R) ℝ, Pᵀ * P = 1 ∧ P * Δ_B = B := by
  simp [stiefelOrbit]

/-- Squared Frobenius distance `inf_{P ∈ 𝒪_{n, R}} ‖M - P * Δ_B‖_F^2` from `M ∈ ℝ^{n × R}` to the
orbit `𝒪_{n, R} Δ_B`. -/
def orbitDistSq {n R : ℕ} (M : Matrix (Fin n) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) : ℝ :=
  sInf ((fun P : Matrix (Fin n) (Fin R) ℝ ↦ ‖M - P * Δ_B‖ ^ 2) '' stiefelSet n R)

theorem orbitDistSq_def {n R : ℕ} (M : Matrix (Fin n) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    orbitDistSq M Δ_B =
      sInf ((fun P : Matrix (Fin n) (Fin R) ℝ ↦ ‖M - P * Δ_B‖ ^ 2) '' stiefelSet n R) := by rfl

/-! ### 3. Recoverability Estimator and Evaluation Metrics -/

/-- Unconstrained least-squares normal-equation estimator
`((diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * X̃_k)ᵀ` for slice factor `B_k` given noisy slice `X̃_k`,
known factor matrix `A`, and diagonal slice weights `d_k`. -/
def normalEqEstimator {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ)
    (X_tilde : Matrix (Fin I) (Fin J_k) ℝ) : Matrix (Fin J_k) (Fin R) ℝ :=
  ((diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * X_tilde)ᵀ

theorem normalEqEstimator_def {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ)
    (X_tilde : Matrix (Fin I) (Fin J_k) ℝ) :
    normalEqEstimator A d_k X_tilde = ((diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * X_tilde)ᵀ := by rfl

/-- Column-wise signal-to-noise ratio `(d_k r)^2 / ‖E_k‖_F^2` for component `r` at slice `k`
under unit-norm columns of `A` and `B_k`. -/
def cwSNR {I J_k R : ℕ} (d_k : Fin R → ℝ) (E_k : Matrix (Fin I) (Fin J_k) ℝ) (r : Fin R) : ℝ :=
  (d_k r) ^ 2 / ‖E_k‖ ^ 2

theorem cwSNR_def {I J_k R : ℕ} (d_k : Fin R → ℝ) (E_k : Matrix (Fin I) (Fin J_k) ℝ)
    (r : Fin R) : cwSNR d_k E_k r = (d_k r) ^ 2 / ‖E_k‖ ^ 2 := by rfl

/-- Relative sum of squared errors
`(∑_k ‖X_k - A D_k B_kᵀ‖_F^2) / (∑_k ‖X_k‖_F^2)` of a PARAFAC2 decomposition. -/
def relSSE {I K R : ℕ} {J : Fin K → ℕ} (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) : ℝ :=
  (∑ k : Fin K, ‖X k - parafac2Slice A (d k) (B k)‖ ^ 2) / ∑ k : Fin K, ‖X k‖ ^ 2

theorem relSSE_def {I K R : ℕ} {J : Fin K → ℕ} (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    relSSE X A d B =
      (∑ k : Fin K, ‖X k - parafac2Slice A (d k) (B k)‖ ^ 2) / ∑ k : Fin K, ‖X k‖ ^ 2 := by rfl

/-- Single-mode factor match score `(1 / R) ∑_r |⟨u_r, û_r⟩|` for normalized component columns. -/
def modeFMS {N R : ℕ} (U U_hat : Matrix (Fin N) (Fin R) ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, |∑ i : Fin N, U i r * U_hat i r|

theorem modeFMS_def {N R : ℕ} (U U_hat : Matrix (Fin N) (Fin R) ℝ) :
    modeFMS U U_hat = (R : ℝ)⁻¹ * ∑ r : Fin R, |∑ i : Fin N, U i r * U_hat i r| := by rfl

/-- Full three-mode PARAFAC2 factor match score
`(1 / R) ∑_r |⟨a_r, â_r⟩ ⟨b̃_r, b̂_r⟩ ⟨c_r, ĉ_r⟩|` for normalized component columns, where `b̃_r`
concatenates column `r` across all `K` slices. -/
def parafac2FMS {I K R : ℕ} {J : Fin K → ℕ} (A A_hat : Matrix (Fin I) (Fin R) ℝ)
    (B B_hat : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (C C_hat : Matrix (Fin K) (Fin R) ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R,
    |(∑ i : Fin I, A i r * A_hat i r) *
      (∑ k : Fin K, ∑ j : Fin (J k), B k j r * B_hat k j r) *
      (∑ k : Fin K, C k r * C_hat k r)|

theorem parafac2FMS_def {I K R : ℕ} {J : Fin K → ℕ} (A A_hat : Matrix (Fin I) (Fin R) ℝ)
    (B B_hat : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (C C_hat : Matrix (Fin K) (Fin R) ℝ) :
    parafac2FMS A A_hat B B_hat C C_hat =
      (R : ℝ)⁻¹ * ∑ r : Fin R,
        |(∑ i : Fin I, A i r * A_hat i r) *
          (∑ k : Fin K, ∑ j : Fin (J k), B k j r * B_hat k j r) *
          (∑ k : Fin K, C k r * C_hat k r)| := by rfl

/-- Pairwise triple-cosine score `(a_rᵀ a_s) (b_{1,r}ᵀ b_{2,s}) (c_rᵀ c_s)` between components
`r` and `s` used to detect two-factor degeneracy. -/
def tripleCosine {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (B₁ B₂ : Matrix (Fin J) (Fin R) ℝ)
    (C : Matrix (Fin K) (Fin R) ℝ) (r s : Fin R) : ℝ :=
  (∑ i : Fin I, A i r * A i s) * (∑ j : Fin J, B₁ j r * B₂ j s) * (∑ k : Fin K, C k r * C k s)

theorem tripleCosine_def {I J K R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B₁ B₂ : Matrix (Fin J) (Fin R) ℝ) (C : Matrix (Fin K) (Fin R) ℝ) (r s : Fin R) :
    tripleCosine A B₁ B₂ C r s =
      (∑ i : Fin I, A i r * A i s) * (∑ j : Fin J, B₁ j r * B₂ j s) *
        (∑ k : Fin K, C k r * C k s) := by rfl

/-! ### 4. Regularized PARAFAC2 Loss and Closed-Form AO-ADMM Updates -/

/-- Sum-of-squared-errors PARAFAC2 data fidelity function
`f(A, {B_k}, {D_k}) = ∑_{k < K} ‖A * diagonal (d k) * (B k)ᵀ - X k‖_F^2`. -/
def parafac2DataLoss {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ) : ℝ :=
  ∑ k : Fin K, ‖parafac2Slice A (d k) (B k) - X k‖ ^ 2

theorem parafac2DataLoss_def {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ) :
    parafac2DataLoss X A B d = ∑ k : Fin K, ‖parafac2Slice A (d k) (B k) - X k‖ ^ 2 := by rfl

/-- Full regularized PARAFAC2 objective combining data fidelity with mode-wise regularization
penalties `g_A`, `{g_{B_k}}`, and `{g_{D_k}}`. -/
def regParafac2Obj {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (g_A : Matrix (Fin I) (Fin R) ℝ → ℝ)
    (g_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ → ℝ)
    (g_D : Fin K → (Fin R → ℝ) → ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) : ℝ :=
  parafac2DataLoss X A B d + g_A A + ∑ k : Fin K, (g_B k (B k) + g_D k (d k))

theorem regParafac2Obj_def {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (g_A : Matrix (Fin I) (Fin R) ℝ → ℝ)
    (g_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ → ℝ)
    (g_D : Fin K → (Fin R → ℝ) → ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) :
    regParafac2Obj X g_A g_B g_D A B d =
      parafac2DataLoss X A B d + g_A A + ∑ k : Fin K, (g_B k (B k) + g_D k (d k)) := by rfl

/-- Flexible-coupling objective `∑_k (‖X_k - A D_k B_kᵀ‖_F^2 + μ_t ‖B_k - P_k Δ_B‖_F^2)`. -/
def flexCouplingObj {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (μ_t : ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (P : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) : ℝ :=
  ∑ k : Fin K, (‖X k - parafac2Slice A (d k) (B k)‖ ^ 2 + μ_t * ‖B k - P k * Δ_B‖ ^ 2)

theorem flexCouplingObj_def {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (μ_t : ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (P : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    flexCouplingObj X μ_t A d B P Δ_B =
      ∑ k : Fin K,
        (‖X k - parafac2Slice A (d k) (B k)‖ ^ 2 + μ_t * ‖B k - P k * Δ_B‖ ^ 2) := by rfl

/-- Closed-form ADMM primal update
`(X_kᵀ A D_k + (ρ_k / 2) (Z_{B_k} - μ_{Z_{B_k}} + Y_{B_k} - μ_{Δ_{B_k}})) (D_k Aᵀ A D_k + ρ_k I)⁻¹`
for the evolving factor matrix `B_k`. -/
def bLossUpdate {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (d_k : Fin R → ℝ) (ρ_k : ℝ)
    (Z_Bk μ_Bk Y_Bk μ_Δk : Matrix (Fin J_k) (Fin R) ℝ) : Matrix (Fin J_k) (Fin R) ℝ :=
  let D_k := diagonal d_k
  (X_kᵀ * A * D_k + (ρ_k / 2) • (Z_Bk - μ_Bk + Y_Bk - μ_Δk)) *
    (D_k * Aᵀ * A * D_k + ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ))⁻¹

theorem bLossUpdate_def {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ) (ρ_k : ℝ)
    (Z_Bk μ_Bk Y_Bk μ_Δk : Matrix (Fin J_k) (Fin R) ℝ) :
    bLossUpdate X_k A d_k ρ_k Z_Bk μ_Bk Y_Bk μ_Δk =
      (X_kᵀ * A * diagonal d_k + (ρ_k / 2) • (Z_Bk - μ_Bk + Y_Bk - μ_Δk)) *
        (diagonal d_k * Aᵀ * A * diagonal d_k + ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ))⁻¹ := by rfl

/-- Orthogonal Procrustes factor `D.U * D.Vᵀ` built from a compact singular value decomposition
`D : CompactSVD J_k R R`. -/
def procrustesStep {J_k R : ℕ} (D : CompactSVD J_k R R) : Matrix (Fin J_k) (Fin R) ℝ :=
  D.U * D.Vᵀ

theorem procrustesStep_def {J_k R : ℕ} (D : CompactSVD J_k R R) :
    procrustesStep D = D.U * D.Vᵀ := by rfl

/-- Weighted centroid blueprint update
`(∑_k ρ_k)⁻¹ • ∑_k ρ_k • (P_kᵀ * (B_k + μ_{Δ_{B_k}}))` in the alternating projection onto `𝒫`. -/
def psetApproxDeltaUpdate {K R : ℕ} {J : Fin K → ℕ} (ρ : Fin K → ℝ)
    (P B μ_Δ : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  (∑ k : Fin K, ρ k)⁻¹ • ∑ k : Fin K, ρ k • ((P k)ᵀ * (B k + μ_Δ k))

theorem psetApproxDeltaUpdate_def {K R : ℕ} {J : Fin K → ℕ} (ρ : Fin K → ℝ)
    (P B μ_Δ : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    psetApproxDeltaUpdate ρ P B μ_Δ =
      (∑ k : Fin K, ρ k)⁻¹ • ∑ k : Fin K, ρ k • ((P k)ᵀ * (B k + μ_Δ k)) := by rfl

/-- Closed-form coupled-matrix-factorization (CMF) data-fidelity proximal operator for `A`:
`(∑_k X_k (B_k D_k) + (ρ_A / 2) M) * (∑_k (B_k D_k)ᵀ (B_k D_k) + (ρ_A / 2) I)⁻¹`. -/
def aCmfProxUpdate {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) (ρ_A : ℝ) (M : Matrix (Fin I) (Fin R) ℝ) :
    Matrix (Fin I) (Fin R) ℝ :=
  let Γ := fun k : Fin K ↦ B k * diagonal (d k)
  ((∑ k : Fin K, X k * Γ k) + (ρ_A / 2) • M) *
    ((∑ k : Fin K, (Γ k)ᵀ * Γ k) + (ρ_A / 2) • (1 : Matrix (Fin R) (Fin R) ℝ))⁻¹

theorem aCmfProxUpdate_def {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) (ρ_A : ℝ) (M : Matrix (Fin I) (Fin R) ℝ) :
    aCmfProxUpdate X B d ρ_A M =
      ((∑ k : Fin K, X k * (B k * diagonal (d k))) + (ρ_A / 2) • M) *
        ((∑ k : Fin K, (B k * diagonal (d k))ᵀ * (B k * diagonal (d k))) +
          (ρ_A / 2) • (1 : Matrix (Fin R) (Fin R) ℝ))⁻¹ := by rfl

/-- Closed-form ridge-augmented CMF proximal operator for `A` with ridge weight `γ`:
`(∑_k X_k Γ_k + (ρ_A / 2) M) * (∑_k Γ_kᵀ Γ_k + ((2 γ + ρ_A) / 2) I)⁻¹`. -/
def aRidgeProxUpdate {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) (γ ρ_A : ℝ) (M : Matrix (Fin I) (Fin R) ℝ) :
    Matrix (Fin I) (Fin R) ℝ :=
  let Γ := fun k : Fin K ↦ B k * diagonal (d k)
  ((∑ k : Fin K, X k * Γ k) + (ρ_A / 2) • M) *
    ((∑ k : Fin K, (Γ k)ᵀ * Γ k) + ((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ))⁻¹

theorem aRidgeProxUpdate_def {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) (γ ρ_A : ℝ) (M : Matrix (Fin I) (Fin R) ℝ) :
    aRidgeProxUpdate X B d γ ρ_A M =
      ((∑ k : Fin K, X k * (B k * diagonal (d k))) + (ρ_A / 2) • M) *
        ((∑ k : Fin K, (B k * diagonal (d k))ᵀ * (B k * diagonal (d k))) +
          ((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ))⁻¹ := by rfl

/-- Closed-form CMF proximal operator for the diagonal entries `d_k` of `D_k`:
`((Aᵀ A) ⊙ (B_kᵀ B_k) + (ρ_{D_k} / 2) I)⁻¹ *ᵥ (diag (Aᵀ X_k B_k) + (ρ_{D_k} / 2) v)`. -/
def dCmfProxUpdate {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (B_k : Matrix (Fin J_k) (Fin R) ℝ) (ρ_Dk : ℝ)
    (v : Fin R → ℝ) : Fin R → ℝ :=
  ((Aᵀ * A) ⊙ (B_kᵀ * B_k) + (ρ_Dk / 2) • (1 : Matrix (Fin R) (Fin R) ℝ))⁻¹ *ᵥ
    (diag (Aᵀ * X_k * B_k) + (ρ_Dk / 2) • v)

theorem dCmfProxUpdate_def {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (B_k : Matrix (Fin J_k) (Fin R) ℝ) (ρ_Dk : ℝ)
    (v : Fin R → ℝ) :
    dCmfProxUpdate X_k A B_k ρ_Dk v =
      ((Aᵀ * A) ⊙ (B_kᵀ * B_k) + (ρ_Dk / 2) • (1 : Matrix (Fin R) (Fin R) ℝ))⁻¹ *ᵥ
        (diag (Aᵀ * X_k * B_k) + (ρ_Dk / 2) • v) := by rfl

/-! ### 5. Trace-Based Feasibility Penalty Heuristics -/

/-- Penalty-parameter heuristic `(1 / R) Tr(∑_k D_k B_kᵀ B_k D_k)` for the `A`-mode ADMM loop. -/
def rhoAHeuristic {K R : ℕ} {J : Fin K → ℕ}
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * (∑ k : Fin K, diagonal (d k) * (B k)ᵀ * B k * diagonal (d k)).trace

theorem rhoAHeuristic_def {K R : ℕ} {J : Fin K → ℕ}
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ) :
    rhoAHeuristic B d =
      (R : ℝ)⁻¹ * (∑ k : Fin K, diagonal (d k) * (B k)ᵀ * B k * diagonal (d k)).trace := by rfl

/-- Penalty-parameter heuristic `(1 / R) Tr(D_k Aᵀ A D_k)` for the `B_k`-mode ADMM loop. -/
def rhoBHeuristic {I R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * (diagonal d_k * Aᵀ * A * diagonal d_k).trace

theorem rhoBHeuristic_def {I R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ) :
    rhoBHeuristic A d_k = (R : ℝ)⁻¹ * (diagonal d_k * Aᵀ * A * diagonal d_k).trace := by rfl

/-- Penalty-parameter heuristic `(1 / R) Tr((Aᵀ A) ⊙ (B_kᵀ B_k))` for the `D_k`-mode ADMM loop. -/
def rhoDHeuristic {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ((Aᵀ * A) ⊙ (B_kᵀ * B_k)).trace

theorem rhoDHeuristic_def {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) :
    rhoDHeuristic A B_k = (R : ℝ)⁻¹ * ((Aᵀ * A) ⊙ (B_kᵀ * B_k)).trace := by rfl

end

end Papers.arxiv_2110_01278
