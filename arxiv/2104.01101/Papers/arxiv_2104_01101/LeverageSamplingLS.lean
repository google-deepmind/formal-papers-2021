module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Edgar Solomonik, "Fast and
   Accurate Randomized Algorithms for Low-rank Tensor Decompositions", arXiv:2104.01101,
   https://arxiv.org/abs/2104.01101. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01101.RankConstrainedLS

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Leverage-Score Sampling for Kronecker Chains and Sketched Least Squares

This module formalizes Kronecker-product leverage-score factorization (Lemma 3.1,
``), the leverage-score approximate matrix multiplication and singular-value
bounds (Lemma A.8, ``; Lemma A.9, ``),
and the repaired `(1/2, δ, ε)`-accurate sketching, unconstrained least-squares, and
rank-constrained Kronecker least-squares guarantees (Lemma A.10, ``;
Theorem A.11, ``; Theorem 4.2, ``) of Linjian Ma
and Edgar Solomonik, *Fast and Accurate Randomized Algorithms for Low-rank Tensor Decompositions*
(`arXiv:2104.01101v2`), under standard Lean axioms:

1. **Kronecker-chain leverage scores (`colSpaceProjector_kronChainMatrix`,
   `colSpaceLeverageScore_kronChainMatrix`, `leverageSamplingProb_kronChainMatrix`)**:
   modewise reduced orthonormal column-space factorization showing that leverage scores and
   importance-sampling probabilities of `A^{(1)} ⊗ ⋯ ⊗ A^{(N)}` factorize into products of the
   per-mode scores and probabilities.
2. **Approximate matrix multiplication (`leverageSampling_second_moment_amm`,
   `leverageSampling_approx_matmul`)**: unbiased row-estimator variance calculation and Markov
   bound proving `‖Pᵀ Sᵀ S B - Pᵀ B‖_F^2 ≤ ε^2 ‖P‖_F^2 ‖B‖_F^2` with probability at least `1 - δ`
   whenever `m ≥ 1 / (ε^2 δ)`.
3. **Subspace singular-value concentration (`leverageSampling_singularValue_bounds`)**:
   matrix Chernoff bound showing `1 - γ ≤ σ_i(S Q_P)^2 ≤ 1 + γ` for all `i` with probability at
   least `1 - δ` whenever `m ≥ 3 R^{N-1} log(2 R^{N-1} / δ) / γ^2`.
4. **Accurate sketching and least-squares bounds (`isAccurateSketchingMatrix_leverageSampling`,
   `leverageSampling_unconstrained_ls`, `leverageSampling_rank_constrained_ls`)**: retaining the
   additive `12 R^{N-1} log(4 R^{N-1} / δ)` subspace-embedding term from Lemma A.9 alongside
   `2 R^{N-1} / (ε^2 δ)` (or `2 R^{N-1} / (ε δ)` for unconstrained least squares) yields `(1 - δ)`
   relative residual guarantees for unconstrained and rank-constrained Kronecker least squares.
5. **Non-vacuity witness (`leverageSampling_rank_constrained_ls_nonvacuity_witness`)**: concrete
   intended-domain Kronecker instance (`N = 3, s = 3, R = 2, n = 3`) with non-zero orthogonal
   residual, active rank-`2` truncation error, strictly positive rank-constrained residual, and
   explicit sample count `m = 304`.
-/

public section

namespace Papers.arxiv_2104_01101

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Leverage Scores for Kronecker Products (``) -/

private theorem pinv_submatrix_equiv {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] (P : Matrix α β ℝ) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (P.submatrix e₁ e₂).pinv = P.pinv.submatrix e₂ e₁ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.mul_pinv_mul_self]
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.IsHermitian]; ext i j
    simpa using
      congrArg (fun M : Matrix α α ℝ ↦ M (e₁ i) (e₁ j)) (Matrix.isHermitian_mul_pinv P).eq
  · rw [Matrix.submatrix_mul_equiv, Matrix.IsHermitian]; ext i j
    simpa using
      congrArg (fun M : Matrix β β ℝ ↦ M (e₂ i) (e₂ j)) (Matrix.isHermitian_pinv_mul P).eq

private theorem colSpaceLeverageScore_submatrix_equiv {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] (P : Matrix α β ℝ) (e₁ : α' ≃ α) (e₂ : β' ≃ β) (i : α') :
    colSpaceLeverageScore (P.submatrix e₁ e₂) i = colSpaceLeverageScore P (e₁ i) := by
  rw [colSpaceLeverageScore_apply, colSpaceProjector_def, pinv_submatrix_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_apply, ← colSpaceProjector_def,
    colSpaceLeverageScore_apply]

private theorem range_eq_of_mul_and_right_inv {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {A : Matrix α β ℝ} {Q : Matrix α γ ℝ} {R₀ : Matrix γ β ℝ}
    {G : Matrix β γ ℝ} (hA : A = Q * R₀) (hRG : R₀ * G = 1) :
    LinearMap.range A.toEuclideanLin = LinearMap.range Q.toEuclideanLin := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨R₀.toEuclideanLin x, WithLp.ofLp_injective 2 (by
      change Q *ᵥ (R₀ *ᵥ x.ofLp) = A *ᵥ x.ofLp; rw [Matrix.mulVec_mulVec, ← hA])⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨G.toEuclideanLin y, WithLp.ofLp_injective 2 (by
      change A *ᵥ (G *ᵥ y.ofLp) = Q *ᵥ y.ofLp
      rw [hA, Matrix.mulVec_mulVec, Matrix.mul_assoc, hRG, Matrix.mul_one])⟩

/-- Orthogonal column-space projector of a Kronecker product chain factors as the Kronecker
product chain of the modewise column-space projectors, proved via modewise reduced orthonormal
column-space factorizations `A^{(k)} = Q^{(k)} R^{(k)}`. -/
theorem colSpaceProjector_kronChainMatrix {N : ℕ} {s R : Fin N → ℕ}
    (A : (k : Fin N) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    colSpaceProjector (kronChainMatrix A) =
      kronChainMatrix (fun k ↦ colSpaceProjector (A k)) := by
  classical
  choose Q R₀ hQ hAQR using fun k : Fin N ↦ Matrix.exists_real_colSpace_factor (A k)
  have hsurj : ∀ k : Fin N, Function.Surjective (R₀ k).mulVec := fun k ↦ by
    refine Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (le_antisymm (R₀ k).rank_le_card_height ?_)
    calc Fintype.card (Fin (A k).rank) = (A k).rank := Fintype.card_fin _
      _ = (Q k * R₀ k).rank := congrArg Matrix.rank (hAQR k)
      _ ≤ (R₀ k).rank := Matrix.rank_mul_le_right (Q k) (R₀ k)
  choose v hv using fun (k : Fin N) (r : Fin (A k).rank) ↦ hsurj k (Pi.single r 1)
  let G : (k : Fin N) → Matrix (Fin (R k)) (Fin (A k).rank) ℝ :=
    fun k ↦ Matrix.of fun col r ↦ v k r col
  have hRG : ∀ k : Fin N, R₀ k * G k = 1 := fun k ↦ by
    ext r₁ r₂
    change ((R₀ k) *ᵥ (v k r₂)) r₁ = (1 : Matrix (Fin (A k).rank) (Fin (A k).rank) ℝ) r₁ r₂
    rw [hv k r₂, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hkron_QR : kronChainMatrix A = kronChainMatrix Q * kronChainMatrix R₀ := by
    rw [kronChainMatrix_mul, show (fun k ↦ Q k * R₀ k) = A from funext fun k ↦ (hAQR k).symm]
  have hkron_RG : kronChainMatrix R₀ * kronChainMatrix G = 1 := by
    rw [kronChainMatrix_mul, show (fun k ↦ R₀ k * G k) = fun _ ↦ 1 from funext hRG,
      kronChainMatrix_one]
  rw [colSpaceProjector_eq_mul_transpose_of_orthonormal_basis
      (kronChainMatrix_isOrthonormalCols hQ).1 (range_eq_of_mul_and_right_inv hkron_QR hkron_RG),
    kronChainMatrix_transpose, kronChainMatrix_mul]
  congr 1; ext k : 1
  exact (colSpaceProjector_eq_mul_transpose_of_orthonormal_basis (hQ k)
    (range_eq_of_mul_and_right_inv (hAQR k) (hRG k))).symm

/-- Leverage scores of a Kronecker product chain `P = A^{(1)} ⊗ ⋯ ⊗ A^{(N)}` equal the product of
the modewise leverage scores `∏_k ℓ_{i_k}(A^{(k)})` under the column-major multi-index
bijection. -/
theorem colSpaceLeverageScore_kronChainMatrix {N : ℕ} {s R : Fin N → ℕ}
    (A : (k : Fin N) → Matrix (Fin (s k)) (Fin (R k)) ℝ) (i : Fin (∏ k, s k)) :
    colSpaceLeverageScore (kronChainMatrix A) i =
      ∏ k : Fin N, colSpaceLeverageScore (A k) ((Matrix.colMajorEquiv s).symm i k) := by
  rw [colSpaceLeverageScore_apply, colSpaceProjector_kronChainMatrix, kronChainMatrix_apply]
  exact Finset.prod_congr rfl fun k _ ↦ (colSpaceLeverageScore_apply _ _).symm

/-- Uniform-dimension Kronecker product chain `A^{(1)} ⊗ ⋯ ⊗ A^{(d)}` of mode matrices
`A : Fin d → Matrix (Fin s) (Fin R) ℝ`, indexed on `Fin (s ^ d) × Fin (R ^ d)`. -/
def uniformKronChainMatrix {d s R : ℕ} (A : Fin d → Matrix (Fin s) (Fin R) ℝ) :
    Matrix (Fin (s ^ d)) (Fin (R ^ d)) ℝ :=
  (kronChainMatrix A).submatrix
    (Fin.cast (by simp) : Fin (s ^ d) → Fin (∏ _ : Fin d, s))
    (Fin.cast (by simp) : Fin (R ^ d) → Fin (∏ _ : Fin d, R))

/-- Definitional expansion of `uniformKronChainMatrix` via `kronChainMatrix`. -/
theorem uniformKronChainMatrix_def {d s R : ℕ} (A : Fin d → Matrix (Fin s) (Fin R) ℝ) :
    uniformKronChainMatrix A =
      (kronChainMatrix A).submatrix
        (Fin.cast (by simp) : Fin (s ^ d) → Fin (∏ _ : Fin d, s))
        (Fin.cast (by simp) : Fin (R ^ d) → Fin (∏ _ : Fin d, R)) := by rfl

/-- Entrywise product formula for `uniformKronChainMatrix`. -/
@[simp, grind =]
theorem uniformKronChainMatrix_apply {d s R : ℕ} (A : Fin d → Matrix (Fin s) (Fin R) ℝ)
    (i : Fin (s ^ d)) (j : Fin (R ^ d)) :
    uniformKronChainMatrix A i j =
      ∏ k : Fin d, A k
        ((Matrix.colMajorEquiv (fun _ : Fin d ↦ s)).symm (Fin.cast (by simp) i) k)
        ((Matrix.colMajorEquiv (fun _ : Fin d ↦ R)).symm (Fin.cast (by simp) j) k) := by
  rw [uniformKronChainMatrix_def, Matrix.submatrix_apply, kronChainMatrix_apply]

/-- Uniform-dimension specialization of `colSpaceLeverageScore_kronChainMatrix` for mode factors
`A : Fin N → Matrix (Fin s) (Fin R) ℝ`. -/
theorem colSpaceLeverageScore_kronChainMatrix_uniform {N s R : ℕ}
    (A : Fin N → Matrix (Fin s) (Fin R) ℝ) (i : Fin (s ^ N)) :
    colSpaceLeverageScore (uniformKronChainMatrix A) i =
      ∏ k : Fin N, colSpaceLeverageScore (A k)
        ((Matrix.colMajorEquiv (fun _ : Fin N ↦ s)).symm (Fin.cast (by simp) i) k) := by
  have he : (Fin.cast (by simp) : Fin (s ^ N) → Fin (∏ _ : Fin N, s)) =
      ⇑(finCongr (by simp)) := rfl
  have hf : (Fin.cast (by simp) : Fin (R ^ N) → Fin (∏ _ : Fin N, R)) =
      ⇑(finCongr (by simp)) := rfl
  rw [uniformKronChainMatrix_def, he, hf, colSpaceLeverageScore_submatrix_equiv,
    colSpaceLeverageScore_kronChainMatrix]

/-- Leverage-score importance-sampling probabilities of `kronChainMatrix A` factorize as the
product of the per-mode leverage-score sampling probabilities. -/
theorem leverageSamplingProb_kronChainMatrix {N : ℕ} {s R : Fin N → ℕ}
    (A : (k : Fin N) → Matrix (Fin (s k)) (Fin (R k)) ℝ) (i : Fin (∏ k, s k)) :
    leverageSamplingProb (kronChainMatrix A) i =
      ∏ k : Fin N, leverageSamplingProb (A k) ((Matrix.colMajorEquiv s).symm i k) := by
  simp_rw [leverageSamplingProb_apply, Fintype.card_fin]
  rw [colSpaceLeverageScore_kronChainMatrix, Nat.cast_prod, Finset.prod_div_distrib]

/-- Uniform-dimension specialization of `leverageSamplingProb_kronChainMatrix` on
`uniformKronChainMatrix A : Matrix (Fin (s ^ N)) (Fin (R ^ N)) ℝ`. -/
theorem leverageSamplingProb_kronChainMatrix_uniform {N s R : ℕ}
    (A : Fin N → Matrix (Fin s) (Fin R) ℝ) (i : Fin (s ^ N)) :
    leverageSamplingProb (uniformKronChainMatrix A) i =
      ∏ k : Fin N, leverageSamplingProb (A k)
        ((Matrix.colMajorEquiv (fun _ : Fin N ↦ s)).symm (Fin.cast (by simp) i) k) := by
  simp_rw [leverageSamplingProb_apply, Fintype.card_fin]
  rw [colSpaceLeverageScore_kronChainMatrix_uniform, Nat.cast_pow,
    show (R : ℝ) ^ N = ∏ _ : Fin N, (R : ℝ) by simp, Finset.prod_div_distrib]

/-! ### 2. Basis-Independent Sampling Measure and Approximate Matrix Multiplication
(``) -/

/-- Basis-independent row-sampling PMF assigning `leverageSamplingProb P i = ℓ_i(P) / |β|`
on any full-column-rank matrix `P : Matrix α β ℝ`. -/
noncomputable def leverageSamplingPMF {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {P : Matrix α β ℝ} (hP : Function.Injective P.mulVec) : PMF α :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (leverageSamplingProb P i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ leverageSamplingProb_nonneg P i),
      sum_leverageSamplingProb_eq_one hP, ENNReal.ofReal_one])

/-- Definitional expansion of `leverageSamplingPMF`. -/
theorem leverageSamplingPMF_def {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {P : Matrix α β ℝ} (hP : Function.Injective P.mulVec) :
    leverageSamplingPMF hP =
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (leverageSamplingProb P i)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ leverageSamplingProb_nonneg P i),
          sum_leverageSamplingProb_eq_one hP, ENNReal.ofReal_one]) := by rfl

/-- Evaluation of `leverageSamplingPMF` at row `i`. -/
@[simp, grind =]
theorem leverageSamplingPMF_apply {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {P : Matrix α β ℝ} (hP : Function.Injective P.mulVec) (i : α) :
    leverageSamplingPMF hP i = ENNReal.ofReal (leverageSamplingProb P i) :=
  PMF.ofFintype_apply _ i

/-- Product probability measure drawing `m` independent row indices from `leverageSamplingPMF hP`.
-/
noncomputable def leverageSamplingProductMeasure {α β : Type*} [Fintype α] [MeasurableSpace α]
    [Fintype β] [Nonempty β] {P : Matrix α β ℝ} (hP : Function.Injective P.mulVec) (m : ℕ) :
    Measure (Fin m → α) :=
  Measure.pi fun _ : Fin m ↦ (leverageSamplingPMF hP).toMeasure

/-- Definitional expansion of `leverageSamplingProductMeasure`. -/
theorem leverageSamplingProductMeasure_def {α β : Type*} [Fintype α] [MeasurableSpace α]
    [Fintype β] [Nonempty β] {P : Matrix α β ℝ} (hP : Function.Injective P.mulVec) (m : ℕ) :
    leverageSamplingProductMeasure hP m =
      Measure.pi fun _ : Fin m ↦ (leverageSamplingPMF hP).toMeasure := by rfl

/-- `leverageSamplingProductMeasure hP m` is a probability measure on `Fin m → α`. -/
scoped instance leverageSamplingProductMeasure_isProbabilityMeasure {α β : Type*} [Fintype α]
    [MeasurableSpace α] [Fintype β] [Nonempty β] {P : Matrix α β ℝ}
    (hP : Function.Injective P.mulVec) (m : ℕ) :
    IsProbabilityMeasure (leverageSamplingProductMeasure hP m) := by
  rw [leverageSamplingProductMeasure_def]; infer_instance

/-- For any column-orthonormal basis `Q` of `range P`, `leverageSamplingProductMeasure hP m`
equals `Matrix.leverageScoreProductMeasure hQ_conj m`. -/
theorem leverageSamplingProductMeasure_eq_leverageScoreProductMeasure {α β : Type*} [Fintype α]
    [MeasurableSpace α] [Fintype β] [DecidableEq β] [Nonempty β] {P Q : Matrix α β ℝ}
    (hP : Function.Injective P.mulVec) (hQ_conj : Qᴴ * Q = 1)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin) (m : ℕ) :
    leverageSamplingProductMeasure hP m = Matrix.leverageScoreProductMeasure hQ_conj m := by
  rw [leverageSamplingProductMeasure_def, Matrix.leverageScoreProductMeasure_def]
  congr 1; ext _ : 1; congr 1; ext i : 1
  rw [leverageSamplingPMF_apply, leverageSamplingProb_eq_leverageScorePMF_toReal hQ_conj hrange i,
    Matrix.leverageScorePMF_toReal, Matrix.leverageScorePMF_apply]

/-- Two matrices of the same dimensions with equal column spaces define identical leverage-score
sampling matrices. -/
theorem leverageSamplingMatrix_eq_of_range_eq {m : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {P Q : Matrix α β ℝ} (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin)
    (ω : Fin m → α) :
    leverageSamplingMatrix P ω = leverageSamplingMatrix Q ω := by
  have hprob : leverageSamplingProb P = leverageSamplingProb Q := funext fun i ↦ by
    rw [leverageSamplingProb_apply, leverageSamplingProb_apply,
      colSpaceLeverageScore_eq_leverageScore hQ hrange,
      colSpaceLeverageScore_eq_leverageScore hQ rfl]
  rw [leverageSamplingMatrix_def, leverageSamplingMatrix_def, hprob]

private theorem isOrthonormalCols_of_conjTranspose_mul_self {α β : Type*} [Fintype α]
    [DecidableEq β] {P : Matrix α β ℝ} (hP_conj : Pᴴ * P = 1) : P.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (by rwa [show Pᵀ = Pᴴ by ext i j; simp])

/-- Over `ℝ`, column-orthonormality `P.IsOrthonormalCols` implies `Pᴴ * P = 1`. -/
theorem conjTranspose_mul_self_of_isOrthonormalCols {α β : Type*} [Fintype α]
    [DecidableEq β] {P : Matrix α β ℝ} (hP : P.IsOrthonormalCols) : Pᴴ * P = 1 := by
  rw [show Pᴴ = Pᵀ by ext i j; simp]; exact Matrix.isOrthonormalCols_iff.mp hP

private theorem row_zero_of_leverageSamplingProb_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty β] {P : Matrix α β ℝ} (hP : P.IsOrthonormalCols) {i : α}
    (hp : leverageSamplingProb P i = 0) (u : β) : P i u = 0 := by
  rw [leverageSamplingProb_apply, div_eq_zero_iff] at hp
  have hlev : P.leverageScore i = 0 := by
    rw [← colSpaceLeverageScore_eq_leverageScore hP rfl i]
    exact hp.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact (Matrix.leverageScore_eq_zero_iff P i).mp hlev u

private theorem integral_finset_sum_finite {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → Ω → ℝ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

/-- Expected squared Frobenius error of approximate matrix multiplication under leverage-score
row subsampling: for column-orthonormal `P : Matrix α β ℝ`, any `B : Matrix α γ ℝ`, and `0 < m`,
`𝔼[‖Pᵀ Sᵀ S B - Pᵀ B‖_F^2] ≤ (1 / m) * ‖P‖_F^2 * ‖B‖_F^2`. -/
theorem leverageSampling_second_moment_amm {α β γ : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype β] [DecidableEq β] [Nonempty β]
    [Fintype γ] {P : Matrix α β ℝ} (hP_conj : Pᴴ * P = 1) (B : Matrix α γ ℝ) {m : ℕ}
    (hm : 0 < m) :
    ∫ ω, ‖Pᵀ * (leverageSamplingMatrix P ω)ᵀ * leverageSamplingMatrix P ω * B - Pᵀ * B‖ ^ 2
        ∂(Matrix.leverageScoreProductMeasure hP_conj m) ≤
      (1 / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2 := by
  have hP : P.IsOrthonormalCols := isOrthonormalCols_of_conjTranspose_mul_self hP_conj
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let p : α → ℝ := leverageSamplingProb P
  let μ₀ : Measure α := (Matrix.leverageScorePMF hP_conj).toMeasure
  let μ : Measure (Fin m → α) := Matrix.leverageScoreProductMeasure hP_conj m
  let Z : α → β → γ → ℝ := fun i u v ↦ P i u * B i v / p i - (Pᵀ * B) u v
  have hp_pmf : ∀ i : α, (Matrix.leverageScorePMF hP_conj i).toReal = p i := fun i ↦
    (leverageSamplingProb_eq_leverageScorePMF_toReal hP_conj rfl i).symm
  have hp_mul_div : ∀ (i : α) (u : β) (v : γ), p i * (P i u * B i v / p i) = P i u * B i v := by
    intro i u v; by_cases hpi : p i = 0
    · rw [hpi, zero_mul, row_zero_of_leverageSamplingProb_eq_zero hP hpi u, zero_mul]
    · exact mul_div_cancel₀ _ hpi
  have hp_sum : ∑ i : α, p i = 1 :=
    sum_leverageSamplingProb_eq_one (mulVec_injective_of_isOrthonormalCols hP)
  have hPtB : ∀ (u : β) (v : γ), (∑ i : α, P i u * B i v) = (Pᵀ * B) u v := fun u v ↦ by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hmean : ∀ (u : β) (v : γ), ∫ i, Z i u v ∂μ₀ = 0 := fun u v ↦ by
    rw [PMF.integral_eq_sum]
    simp_rw [smul_eq_mul, hp_pmf, Z, mul_sub, Finset.sum_sub_distrib, hp_mul_div,
      ← Finset.sum_mul, hp_sum, one_mul, hPtB, sub_self]
  have hentry : ∀ (ω : Fin m → α) (u : β) (v : γ),
      (Pᵀ * (leverageSamplingMatrix P ω)ᵀ * leverageSamplingMatrix P ω * B - Pᵀ * B) u v =
        (1 / (m : ℝ)) * ∑ t : Fin m, Z (ω t) u v := fun ω u v ↦ by
    let S := leverageSamplingMatrix P ω
    have hSP : ∀ t : Fin m, (S * P) t u = (1 / Real.sqrt ((m : ℝ) * p (ω t))) * P (ω t) u := by
      intro t; rw [Matrix.mul_apply, Finset.sum_eq_single (ω t)]
      · simp [S, p, leverageSamplingMatrix_apply]
      · intro i _ hi; simp [S, leverageSamplingMatrix_apply, hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hSB : ∀ t : Fin m, (S * B) t v = (1 / Real.sqrt ((m : ℝ) * p (ω t))) * B (ω t) v := by
      intro t; rw [Matrix.mul_apply, Finset.sum_eq_single (ω t)]
      · simp [S, p, leverageSamplingMatrix_apply]
      · intro i _ hi; simp [S, leverageSamplingMatrix_apply, hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hassoc : Pᵀ * Sᵀ * S * B = (S * P)ᵀ * (S * B) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [Matrix.sub_apply, hassoc, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, hSP, hSB]
    have hterm : ∀ t : Fin m,
        (1 / Real.sqrt ((m : ℝ) * p (ω t)) * P (ω t) u) *
          (1 / Real.sqrt ((m : ℝ) * p (ω t)) * B (ω t) v) =
        (1 / (m : ℝ)) * (P (ω t) u * B (ω t) v / p (ω t)) := fun t ↦ by
      have hsq := Real.mul_self_sqrt (mul_nonneg hm_pos.le (leverageSamplingProb_nonneg P (ω t)))
      calc _ = (P (ω t) u * B (ω t) v) /
              (Real.sqrt ((m : ℝ) * p (ω t)) * Real.sqrt ((m : ℝ) * p (ω t))) := by ring
        _ = (1 / (m : ℝ)) * (P (ω t) u * B (ω t) v / p (ω t)) := by
          rw [hsq, div_mul_eq_div_div_swap, one_div, inv_mul_eq_div]
    simp_rw [hterm, ← Finset.mul_sum, Z, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hnorm_expand : ∀ ω : Fin m → α,
      ‖Pᵀ * (leverageSamplingMatrix P ω)ᵀ * leverageSamplingMatrix P ω * B - Pᵀ * B‖ ^ 2 =
        ∑ u : β, ∑ v : γ, (1 / (m : ℝ)) ^ 2 *
          ∑ t₁ : Fin m, ∑ t₂ : Fin m, Z (ω t₁) u v * Z (ω t₂) u v := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hentry ω u v, ← sq, mul_pow, sq (∑ t : Fin m, Z (ω t) u v), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hcoord_int : ∀ (u : β) (v : γ),
      ∫ ω, (∑ t₁ : Fin m, ∑ t₂ : Fin m, Z (ω t₁) u v * Z (ω t₂) u v) ∂μ =
        (m : ℝ) * ∫ i, (Z i u v) ^ 2 ∂μ₀ := fun u v ↦ by
    have hindep : iIndepFun (fun (t : Fin m) (ω : Fin m → α) ↦ Z (ω t) u v) μ := by
      dsimp only [μ]; rw [Matrix.leverageScoreProductMeasure_def]
      exact (iIndepFun_pi (X := fun _ : Fin m ↦ (id : α → α)) (fun _ ↦ aemeasurable_id)).comp
        (fun _ i ↦ Z i u v) (fun _ ↦ measurable_of_finite _)
    have heval_int : ∀ (t : Fin m) (g : α → ℝ), ∫ ω, g (ω t) ∂μ = ∫ i, g i ∂μ₀ := fun t g ↦ by
      have hmp : MeasurePreserving (Function.eval t) μ μ₀ := by
        dsimp only [μ]; rw [Matrix.leverageScoreProductMeasure_def]
        exact measurePreserving_eval (fun _ : Fin m ↦ μ₀) t
      rw [← hmp.map_eq]
      exact (integral_map (measurable_pi_apply t).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm
    rw [integral_finset_sum_finite μ Finset.univ _]
    have hinner : ∀ t₁ : Fin m, ∫ ω, (∑ t₂ : Fin m, Z (ω t₁) u v * Z (ω t₂) u v) ∂μ =
        ∫ i, (Z i u v) ^ 2 ∂μ₀ := fun t₁ ↦ by
      rw [integral_finset_sum_finite μ Finset.univ _, Finset.sum_eq_single t₁]
      · simp_rw [← sq]; exact heval_int t₁ (fun i ↦ (Z i u v) ^ 2)
      · intro t₂ _ ht₂
        rw [(hindep.indepFun ht₂.symm).integral_fun_mul_eq_mul_integral
          (measurable_of_finite _).aestronglyMeasurable
          (measurable_of_finite _).aestronglyMeasurable,
          heval_int t₁ (fun i ↦ Z i u v), hmean, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_sum : (∑ u : β, ∑ v : γ, ∫ i, (Z i u v) ^ 2 ∂μ₀) ≤ ‖P‖ ^ 2 * ‖B‖ ^ 2 := by
    have hsingle : ∀ (u : β) (v : γ),
        ∫ i, (Z i u v) ^ 2 ∂μ₀ ≤ ∑ i : α, P i u ^ 2 * B i v ^ 2 / p i := fun u v ↦ by
      rw [PMF.integral_eq_sum]; simp_rw [smul_eq_mul, hp_pmf]
      have hlin : ∀ i : α, p i * (Z i u v) ^ 2 =
          p i * (P i u * B i v / p i) ^ 2 - 2 * (Pᵀ * B) u v * (p i * (P i u * B i v / p i)) +
            p i * ((Pᵀ * B) u v) ^ 2 := fun i ↦ by dsimp only [Z]; ring
      have hterm_sq : ∀ i : α, p i * (P i u * B i v / p i) ^ 2 = P i u ^ 2 * B i v ^ 2 / p i := by
        intro i; by_cases hpi : p i = 0 <;> [simp [hpi]; field_simp [hpi]]
      simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_mul_div,
        ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, hPtB, hterm_sq]
      linarith [sq_nonneg ((Pᵀ * B) u v)]
    have hswap : (∑ u : β, ∑ v : γ, ∑ i : α, P i u ^ 2 * B i v ^ 2 / p i) =
        ∑ i : α, ((∑ u : β, P i u ^ 2) / p i) * (∑ v : γ, B i v ^ 2) := by
      conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hrow_le : ∀ i : α, ((∑ u : β, P i u ^ 2) / p i) * (∑ v : γ, B i v ^ 2) ≤
        (Fintype.card β : ℝ) * (∑ v : γ, B i v ^ 2) := fun i ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [(colSpaceLeverageScore_eq_sum_sq hP rfl i).symm]; dsimp only [p]
      rw [leverageSamplingProb_apply]
      by_cases h0 : colSpaceLeverageScore P i = 0
      · rw [h0, zero_div]; exact Nat.cast_nonneg _
      · have hcard : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        exact le_of_eq (by field_simp [h0, hcard])
    have hB_norm : (∑ i : α, ∑ v : γ, B i v ^ 2) = ‖B‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ sq (B i v)
    calc (∑ u : β, ∑ v : γ, ∫ i, (Z i u v) ^ 2 ∂μ₀)
        ≤ ∑ u : β, ∑ v : γ, ∑ i : α, P i u ^ 2 * B i v ^ 2 / p i :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hsingle u v
      _ = ∑ i : α, ((∑ u : β, P i u ^ 2) / p i) * (∑ v : γ, B i v ^ 2) := hswap
      _ ≤ ∑ i : α, (Fintype.card β : ℝ) * (∑ v : γ, B i v ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow_le i
      _ = ‖P‖ ^ 2 * ‖B‖ ^ 2 := by
          rw [← Finset.mul_sum, ← frobenius_norm_sq_of_isOrthonormalCols hP, hB_norm]
  simp_rw [hnorm_expand]
  rw [integral_finset_sum_finite μ Finset.univ _]
  have houter : (∑ u : β, ∫ ω, (∑ v : γ, (1 / (m : ℝ)) ^ 2 *
      ∑ t₁ : Fin m, ∑ t₂ : Fin m, Z (ω t₁) u v * Z (ω t₂) u v) ∂μ) =
      (1 / (m : ℝ)) * ∑ u : β, ∑ v : γ, ∫ i, (Z i u v) ^ 2 ∂μ₀ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finset_sum_finite μ Finset.univ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_const_mul, hcoord_int u v]; field_simp [hm_ne]
  rw [houter, mul_assoc]
  exact mul_le_mul_of_nonneg_left hvar_sum (by positivity)

/-- Approximate matrix multiplication with leverage-score sampling: for column-orthonormal
`P : Matrix α β ℝ`, any `B : Matrix α γ ℝ`, `0 < ε`, `0 < δ`, and `1 / (ε^2 * δ) ≤ m`,
`‖Pᵀ Sᵀ S B - Pᵀ B‖_F^2 ≤ ε^2 * ‖P‖_F^2 * ‖B‖_F^2` holds with probability at least `1 - δ`. -/
theorem leverageSampling_approx_matmul {α β γ : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype β] [DecidableEq β] [Nonempty β]
    [Fintype γ] {P : Matrix α β ℝ} (hP_conj : Pᴴ * P = 1) (B : Matrix α γ ℝ)
    {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hm : 1 / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    1 - δ ≤ (Matrix.leverageScoreProductMeasure hP_conj m).real {ω |
      ‖Pᵀ * (leverageSamplingMatrix P ω)ᵀ * leverageSamplingMatrix P ω * B - Pᵀ * B‖ ^ 2 ≤
        ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2} := by
  let μ := Matrix.leverageScoreProductMeasure hP_conj m
  have hm_pos_real : (0 : ℝ) < m := (div_pos zero_lt_one (by positivity)).trans_le hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  have hP : P.IsOrthonormalCols := isOrthonormalCols_of_conjTranspose_mul_self hP_conj
  have hP_sq_pos : 0 < ‖P‖ ^ 2 := by
    rw [frobenius_norm_sq_of_isOrthonormalCols hP]; exact Nat.cast_pos.mpr Fintype.card_pos
  by_cases hB0 : ‖B‖ = 0
  · have hBeq : B = 0 := norm_eq_zero.mp hB0
    have huniv : {ω : Fin m → α |
        ‖Pᵀ * (leverageSamplingMatrix P ω)ᵀ * leverageSamplingMatrix P ω * B - Pᵀ * B‖ ^ 2 ≤
          ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2} = Set.univ := by ext ω; simp [hBeq]
    rw [huniv, probReal_univ]; linarith
  · have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
    let c : ℝ := ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2
    have hc_pos : 0 < c := by positivity
    let Y : (Fin m → α) → ℝ := fun ω ↦
      ‖Pᵀ * (leverageSamplingMatrix P ω)ᵀ * leverageSamplingMatrix P ω * B - Pᵀ * B‖ ^ 2
    let G : Set (Fin m → α) := {ω | Y ω ≤ c}
    have hsub : Gᶜ ⊆ {ω | c ≤ Y ω} := fun ω hω ↦ le_of_lt (not_le.mp (show ¬ Y ω ≤ c from hω))
    have hmarkov : c * μ.real {ω | c ≤ Y ω} ≤ ∫ ω, Y ω ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        Integrable.of_finite c
    have hinv_m : 1 / (m : ℝ) ≤ ε ^ 2 * δ :=
      (one_div_le hm_pos_real (by positivity)).mpr (by simpa [one_div] using hm)
    have hcompl_mul : c * μ.real Gᶜ ≤ c * δ := by
      calc c * μ.real Gᶜ ≤ c * μ.real {ω | c ≤ Y ω} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _)) hc_pos.le
        _ ≤ ∫ ω, Y ω ∂μ := hmarkov
        _ ≤ (1 / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2 :=
            leverageSampling_second_moment_amm hP_conj B hm_pos
        _ ≤ (ε ^ 2 * δ) * ‖P‖ ^ 2 * ‖B‖ ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_m (sq_nonneg ‖P‖)) (sq_nonneg ‖B‖)
        _ = c * δ := by dsimp only [c]; ring
    have hcompl : μ.real Gᶜ ≤ δ := le_of_mul_le_mul_left hcompl_mul hc_pos
    have hprob := measureReal_compl (MeasurableSet.of_discrete (s := G)) (μ := μ)
    rw [probReal_univ] at hprob
    change 1 - δ ≤ μ.real G; linarith

/-- Specialization of `leverageSampling_approx_matmul` to `s^{N-1} × R^{N-1}` matrices with
orthonormal columns (`1 ≤ R`). -/
theorem leverageSampling_approx_matmul_fin {N s R m n : ℕ} (hR : 1 ≤ R)
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : P.IsOrthonormalCols)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 1 / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    1 - δ ≤ (Matrix.leverageScoreProductMeasure
        (conjTranspose_mul_self_of_isOrthonormalCols hP) m).real {ω |
      ‖Pᵀ * (leverageSamplingMatrix P ω)ᵀ * leverageSamplingMatrix P ω * B - Pᵀ * B‖ ^ 2 ≤
        ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2} := by
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  exact leverageSampling_approx_matmul (conjTranspose_mul_self_of_isOrthonormalCols hP) B hε hδ hm

/-! ### 3. Singular Value Bound for Leverage-Score Sampling (``) -/

/-- Singular-value concentration bound for leverage-score sampling on an orthonormal basis `Q_P`
of `range P`: when `1 ≤ R`, `0 < γ < 1`, `0 < δ`, and
`3 * R^{N-1} * log(2 * R^{N-1} / δ) / γ^2 ≤ m`, every singular value of `S ω * Q_P` satisfies
`1 - γ ≤ σ_i(S ω * Q_P)^2 ≤ 1 + γ` with probability at least `1 - δ`. -/
theorem leverageSampling_singularValue_bounds_of_basis {N s R m : ℕ} (hR : 1 ≤ R)
    {P Q_P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hQ_conj : Q_Pᴴ * Q_P = 1)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    (hm : 3 * ((R ^ (N - 1) : ℕ) : ℝ) *
      Real.log (2 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) / γ ^ 2 ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    1 - δ ≤ (Matrix.leverageScoreProductMeasure hQ_conj m).real {ω |
      ∀ i : Fin (R ^ (N - 1)),
        1 - γ ≤ (leverageSamplingMatrix P ω * Q_P).singularValue i ^ 2 ∧
        (leverageSamplingMatrix P ω * Q_P).singularValue i ^ 2 ≤ 1 + γ} := by
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · push Not at hδ1
    have hD1 : (1 : ℝ) ≤ ((R ^ (N - 1) : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_pow (N - 1) R hR)
    have hlog_pos : 0 < Real.log (2 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) :=
      Real.log_pos ((one_lt_div hδ).mpr (by linarith))
    have hlhs_pos : 0 < 3 * ((R ^ (N - 1) : ℕ) : ℝ) *
        Real.log (2 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) / γ ^ 2 := by positivity
    have hm_pos : 0 < m := Nat.cast_pos.mp (hlhs_pos.trans_le hm)
    have hm_log : 3 * γ⁻¹ ^ 2 * (Fintype.card (Fin (R ^ (N - 1))) : ℝ) *
        Real.log (2 * (Fintype.card (Fin (R ^ (N - 1))) : ℝ) / δ) ≤ (m : ℝ) := by
      rw [Fintype.card_fin]; exact (le_of_eq (by ring)).trans hm
    have hemb := Matrix.probReal_leverageScore_subspaceEmbedding_of_ge_log
      hQ_conj (Z := Q_P) le_rfl hm_pos hγ0 hγ1 hδ hm_log
    have hQ : Q_P.IsOrthonormalCols := isOrthonormalCols_of_conjTranspose_mul_self hQ_conj
    have hp_eq : (fun i ↦ (Matrix.leverageScorePMF hQ_conj i).toReal) = leverageSamplingProb P :=
      funext fun i ↦ (leverageSamplingProb_eq_leverageScorePMF_toReal hQ_conj hrange i).symm
    refine hemb.trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro ω hω
    refine ((isSubspaceEmbedding_iff_singularValue_sq_bounds hQ).mp ⟨hγ0.le, hγ1, ?_⟩).2.2
    rintro _ ⟨x, rfl⟩
    have hmul : (leverageSamplingMatrix P ω).toEuclideanLin (Q_P.toEuclideanLin x) =
        (Matrix.rowSubsampleSketch (𝕜 := ℝ)
          (fun i ↦ (Matrix.leverageScorePMF hQ_conj i).toReal) ω * Q_P).toEuclideanLin x := by
      rw [hp_eq, ← leverageSamplingMatrix_def]
      exact WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
    rw [hmul]; exact hω x

/-- Singular-value concentration bound for leverage-score sampling stated directly on
`leverageSamplingProductMeasure hP m` for a full-column-rank matrix `P`. -/
theorem leverageSampling_singularValue_bounds {N s R m : ℕ} (hR : 1 ≤ R)
    {P Q_P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ}
    (hP : Function.Injective P.mulVec) (hQ : Q_P.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    (hm : 3 * ((R ^ (N - 1) : ℕ) : ℝ) *
      Real.log (2 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) / γ ^ 2 ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    1 - δ ≤ (leverageSamplingProductMeasure hP m).real {ω |
      ∀ i : Fin (R ^ (N - 1)),
        1 - γ ≤ (leverageSamplingMatrix P ω * Q_P).singularValue i ^ 2 ∧
        (leverageSamplingMatrix P ω * Q_P).singularValue i ^ 2 ≤ 1 + γ} := by
  dsimp only
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  have hQ_conj := conjTranspose_mul_self_of_isOrthonormalCols hQ
  rw [leverageSamplingProductMeasure_eq_leverageScoreProductMeasure hP hQ_conj hrange m]
  exact leverageSampling_singularValue_bounds_of_basis hR hQ_conj hrange hγ0 hγ1 hδ hm

/-! ### 4. Accurate Leverage-Score Sketching and Sketched Least Squares
(``, ``, ``) -/

/-- When `1 ≤ R`, `0 < ε`, `0 < δ`, and
`12 * R^{N-1} * log(4 * R^{N-1} / δ) + 2 * R^{N-1} / (ε^2 * δ) ≤ m`, the leverage-score sampling
matrix `leverageSamplingMatrix P` is a `(1 / 2, δ, ε)`-accurate sketching matrix for `P` under
`Matrix.leverageScoreProductMeasure hQ_conj m`. -/
theorem isAccurateSketchingMatrix_leverageSampling_of_basis {N s R m : ℕ} (hR : 1 ≤ R)
    {P Q_P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hQ_conj : Q_Pᴴ * Q_P = 1)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 12 * ((R ^ (N - 1) : ℕ) : ℝ) * Real.log (4 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) +
      2 * ((R ^ (N - 1) : ℕ) : ℝ) / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    IsAccurateSketchingMatrix (Matrix.leverageScoreProductMeasure hQ_conj m)
      (leverageSamplingMatrix P) P (1 / 2) δ ε := by
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  have hQ : Q_P.IsOrthonormalCols := isOrthonormalCols_of_conjTranspose_mul_self hQ_conj
  rw [isAccurateSketchingMatrix_iff_of_orthonormal_basis hQ hrange]
  refine ⟨measurable_leverageSamplingMatrix P, ?_⟩
  by_cases hδ2 : 2 ≤ δ
  · exact ⟨(by linarith : 1 - δ / 2 ≤ 0).trans measureReal_nonneg,
      fun _ ↦ (by linarith : 1 - δ / 2 ≤ 0).trans measureReal_nonneg⟩
  · push Not at hδ2
    let D : ℝ := ((R ^ (N - 1) : ℕ) : ℝ)
    have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Nat.one_le_pow (N - 1) R hR)
    have hD_pos : 0 < D := by positivity
    have hlog_pos : 0 < Real.log (4 * D / δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
    have hsv_pos : 0 < 12 * D * Real.log (4 * D / δ) := by positivity
    have hamm_pos : 0 < 2 * D / (ε ^ 2 * δ) := by positivity
    refine ⟨?_, fun {n} B ↦ ?_⟩
    · have hm_sv : 3 * D * Real.log (2 * D / (δ / 2)) / (1 / 2 : ℝ) ^ 2 ≤ (m : ℝ) := by
        rw [show 2 * D / (δ / 2) = 4 * D / δ by ring]
        linarith [show 3 * D * Real.log (4 * D / δ) / (1 / 2 : ℝ) ^ 2 =
          12 * D * Real.log (4 * D / δ) by ring]
      exact leverageSampling_singularValue_bounds_of_basis hR hQ_conj hrange
        (by norm_num) (by norm_num) (half_pos hδ) hm_sv
    · let ε' : ℝ := ε / Real.sqrt D
      have hε'_pos : 0 < ε' := div_pos hε (Real.sqrt_pos.mpr hD_pos)
      have hε'_sq : ε' ^ 2 = ε ^ 2 / D := by dsimp only [ε']; rw [div_pow, Real.sq_sqrt hD_pos.le]
      have hm_amm : 1 / (ε' ^ 2 * (δ / 2)) ≤ (m : ℝ) := by
        have heq : 1 / (ε' ^ 2 * (δ / 2)) = 2 * D / (ε ^ 2 * δ) := by
          rw [hε'_sq]; field_simp [hD_pos.ne', hε.ne', hδ.ne']
        rw [heq]; linarith
      have hamm := leverageSampling_approx_matmul hQ_conj B hε'_pos (half_pos hδ) hm_amm
      have hS_eq : ∀ ω : Fin m → Fin (s ^ (N - 1)),
          leverageSamplingMatrix P ω = leverageSamplingMatrix Q_P ω :=
        leverageSamplingMatrix_eq_of_range_eq hQ hrange
      have hrhs : ε' ^ 2 * ‖Q_P‖ ^ 2 * ‖B‖ ^ 2 = ε ^ 2 * ‖B‖ ^ 2 := by
        rw [hε'_sq, frobenius_norm_sq_of_isOrthonormalCols hQ, Fintype.card_fin,
          div_mul_cancel₀ _ hD_pos.ne']
      simpa only [hS_eq, hrhs] using hamm

/-- Basis-free `(1 / 2, δ, ε)`-accurate sketching guarantee for leverage-score sampling of any
full-column-rank matrix `P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ` whenever
`12 * R^{N-1} * log(4 * R^{N-1} / δ) + 2 * R^{N-1} / (ε^2 * δ) ≤ m`. -/
theorem isAccurateSketchingMatrix_leverageSampling {N s R m : ℕ} (hR : 1 ≤ R)
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : Function.Injective P.mulVec)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 12 * ((R ^ (N - 1) : ℕ) : ℝ) * Real.log (4 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) +
      2 * ((R ^ (N - 1) : ℕ) : ℝ) / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    IsAccurateSketchingMatrix (leverageSamplingProductMeasure hP m)
      (leverageSamplingMatrix P) P (1 / 2) δ ε := by
  dsimp only
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  have hinj : Function.Injective P.toEuclideanLin :=
    fun x y hxy ↦ WithLp.ofLp_injective 2 (hP (congrArg WithLp.ofLp hxy))
  obtain ⟨Q_P, hQ_conj, hrange⟩ := Matrix.exists_orthonormal_range_eq_of_injective hinj
  rw [leverageSamplingProductMeasure_eq_leverageScoreProductMeasure hP hQ_conj hrange m]
  exact isAccurateSketchingMatrix_leverageSampling_of_basis hR hQ_conj hrange hε hδ hm

/-- Sketched unconstrained linear least squares with leverage-score sampling: for full-column-rank
`P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ`, `0 < ε`, `0 < δ`, optimal solution
`X_opt`, and `12 * R^{N-1} * log(4 * R^{N-1} / δ) + 2 * R^{N-1} / (ε * δ) ≤ m`, every sketched
least-squares minimizer `X_tilde` satisfies
`‖P * X_tilde - B‖_F^2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖_F^2` with probability at least `1 - δ`. -/
theorem leverageSampling_unconstrained_ls {N s R m n : ℕ} (hR : 1 ≤ R)
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : Function.Injective P.mulVec)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    {X_opt : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ} (hX_opt : P.IsMatrixLeastSquaresSol B X_opt)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 12 * ((R ^ (N - 1) : ℕ) : ℝ) * Real.log (4 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) +
      2 * ((R ^ (N - 1) : ℕ) : ℝ) / (ε * δ) ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    1 - δ ≤ (leverageSamplingProductMeasure hP m).real {ω |
      ∀ X_tilde : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ,
        (leverageSamplingMatrix P ω * P).IsMatrixLeastSquaresSol
          (leverageSamplingMatrix P ω * B) X_tilde →
          ‖P * X_tilde - B‖ ^ 2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖ ^ 2} := by
  dsimp only
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  have hm_sqrt : 12 * ((R ^ (N - 1) : ℕ) : ℝ) * Real.log (4 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) +
      2 * ((R ^ (N - 1) : ℕ) : ℝ) / ((Real.sqrt ε) ^ 2 * δ) ≤ (m : ℝ) := by
    rwa [Real.sq_sqrt hε.le]
  have hacc :=
    isAccurateSketchingMatrix_leverageSampling hR hP (Real.sqrt_pos.mpr hε) hδ hm_sqrt
  simpa only [Real.sq_sqrt hε.le] using
    unconstrained_ls_residual_of_accurateSketch hP B hacc hX_opt

/-- Orthonormal-basis form of `leverageSampling_unconstrained_ls` under
`Matrix.leverageScoreProductMeasure hQ_conj m`. -/
theorem leverageSampling_unconstrained_ls_of_basis {N s R m n : ℕ} (hR : 1 ≤ R)
    {P Q_P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hQ_conj : Q_Pᴴ * Q_P = 1)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    {X_opt : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ} (hX_opt : P.IsMatrixLeastSquaresSol B X_opt)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 12 * ((R ^ (N - 1) : ℕ) : ℝ) * Real.log (4 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) +
      2 * ((R ^ (N - 1) : ℕ) : ℝ) / (ε * δ) ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    1 - δ ≤ (Matrix.leverageScoreProductMeasure hQ_conj m).real {ω |
      ∀ X_tilde : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ,
        (leverageSamplingMatrix P ω * P).IsMatrixLeastSquaresSol
          (leverageSamplingMatrix P ω * B) X_tilde →
          ‖P * X_tilde - B‖ ^ 2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖ ^ 2} := by
  dsimp only
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  have hQ : Q_P.IsOrthonormalCols := isOrthonormalCols_of_conjTranspose_mul_self hQ_conj
  have hinjQ : Function.Injective Q_P.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (mulVec_injective_of_isOrthonormalCols hQ (congrArg WithLp.ofLp hxy))
  have hfin_range : Module.finrank ℝ (LinearMap.range P.toEuclideanLin) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (R ^ (N - 1)))) := by
    rw [hrange, LinearMap.finrank_range_of_inj hinjQ]
  have hker0 : Module.finrank ℝ (LinearMap.ker P.toEuclideanLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P.toEuclideanLin; omega
  have hinjP : Function.Injective P.toEuclideanLin :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  have hP : Function.Injective P.mulVec := fun x y hxy ↦
    congrArg WithLp.ofLp (hinjP (WithLp.ofLp_injective 2 hxy))
  rw [← leverageSamplingProductMeasure_eq_leverageScoreProductMeasure hP hQ_conj hrange m]
  exact leverageSampling_unconstrained_ls hR hP B hX_opt hε hδ hm

/-- Uniform Kronecker chain `uniformKronChainMatrix A` of orthonormal-column mode factors has
orthonormal columns. -/
theorem isOrthonormalCols_uniformKronChainMatrix {d s R : ℕ}
    {A : Fin d → Matrix (Fin s) (Fin R) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols) :
    (uniformKronChainMatrix A).IsOrthonormalCols := by
  have he : (Fin.cast (by simp) : Fin (s ^ d) → Fin (∏ _ : Fin d, s)) =
      ⇑(finCongr (by simp)) := rfl
  have hf : (Fin.cast (by simp) : Fin (R ^ d) → Fin (∏ _ : Fin d, R)) =
      ⇑(finCongr (by simp)) := rfl
  rw [uniformKronChainMatrix_def, he, hf, Matrix.isOrthonormalCols_iff,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.isOrthonormalCols_iff.mp (kronChainMatrix_isOrthonormalCols hA).1,
    Matrix.submatrix_one_equiv]

/-- Conjugate-transpose Gram identity `(uniformKronChainMatrix A)ᴴ * uniformKronChainMatrix A = 1`
for modewise orthonormal-column factors. -/
theorem conjTranspose_mul_uniformKronChainMatrix {d s R : ℕ}
    {A : Fin d → Matrix (Fin s) (Fin R) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols) :
    (uniformKronChainMatrix A)ᴴ * uniformKronChainMatrix A = 1 :=
  conjTranspose_mul_self_of_isOrthonormalCols (isOrthonormalCols_uniformKronChainMatrix hA)

/-- Sketched rank-`≤ r` constrained linear least squares with leverage-score sampling on an
orthonormal-column Kronecker chain `P = uniformKronChainMatrix A`: for `1 ≤ R`, `0 < ε ≤ 1`,
`0 < δ`, and `12 * R^{N-1} * log(4 * R^{N-1} / δ) + 2 * R^{N-1} / (ε^2 * δ) ≤ m`, every best
rank-`≤ r` approximation `X_tilde_r` to any sketched unconstrained least-squares minimizer
`X_tilde_opt` satisfies `‖P * X_tilde_r - B‖_F^2 ≤ (1 + 24 * ε) * ‖P * X_r - B‖_F^2` with
probability at least `1 - δ`. -/
theorem leverageSampling_rank_constrained_ls_general {N s R m n r : ℕ} (hR : 1 ≤ R)
    {A : Fin (N - 1) → Matrix (Fin s) (Fin R) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ) {X_r : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ}
    (hX_r : IsRankConstrainedLSSol (uniformKronChainMatrix A) B r X_r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hm : 12 * ((R ^ (N - 1) : ℕ) : ℝ) * Real.log (4 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) +
      2 * ((R ^ (N - 1) : ℕ) : ℝ) / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    1 - δ ≤ (Matrix.leverageScoreProductMeasure
        (conjTranspose_mul_uniformKronChainMatrix hA) m).real {ω |
      ∀ X_tilde_opt X_tilde_r : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ,
        Matrix.IsMatrixLeastSquaresSol
          (leverageSamplingMatrix (uniformKronChainMatrix A) ω * uniformKronChainMatrix A)
          (leverageSamplingMatrix (uniformKronChainMatrix A) ω * B) X_tilde_opt →
        IsBestRankApprox X_tilde_opt X_tilde_r r →
          ‖uniformKronChainMatrix A * X_tilde_r - B‖ ^ 2 ≤
            (1 + 24 * ε) * ‖uniformKronChainMatrix A * X_r - B‖ ^ 2} := by
  dsimp only
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  have hacc := isAccurateSketchingMatrix_leverageSampling_of_basis hR
    (conjTranspose_mul_uniformKronChainMatrix hA) rfl hε0 hδ hm
  exact rank_constrained_ls_of_accurateSketch
    (isOrthonormalCols_uniformKronChainMatrix hA) B r hε0.le hε1 hacc hX_r

/-- Rank-`R` HOOI specialization of `leverageSampling_rank_constrained_ls_general` for an
order-`N` Kronecker chain `P = uniformKronChainMatrix A` of orthonormal-column factors
`A^{(k)} ∈ ℝ^{s × R}`: whenever
`12 * R^{N-1} * log(4 * R^{N-1} / δ) + 2 * R^{N-1} / (ε^2 * δ) ≤ m`, with probability at least
`1 - δ`, every best rank-`≤ R` approximation `X_tilde_R` to any sketched unconstrained
least-squares minimizer `X_tilde_opt` satisfies
`‖P * X_tilde_R - B‖_F^2 ≤ (1 + 24 * ε) * ‖P * X_R - B‖_F^2`. -/
theorem leverageSampling_rank_constrained_ls {N s R m n : ℕ} (hR : 1 ≤ R)
    {A : Fin (N - 1) → Matrix (Fin s) (Fin R) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ) {X_R : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ}
    (hX_R : IsRankConstrainedLSSol (uniformKronChainMatrix A) B R X_R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hm : 12 * ((R ^ (N - 1) : ℕ) : ℝ) * Real.log (4 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) +
      2 * ((R ^ (N - 1) : ℕ) : ℝ) / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    1 - δ ≤ (Matrix.leverageScoreProductMeasure
        (conjTranspose_mul_uniformKronChainMatrix hA) m).real {ω |
      ∀ X_tilde_opt X_tilde_r : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ,
        Matrix.IsMatrixLeastSquaresSol
          (leverageSamplingMatrix (uniformKronChainMatrix A) ω * uniformKronChainMatrix A)
          (leverageSamplingMatrix (uniformKronChainMatrix A) ω * B) X_tilde_opt →
        IsBestRankApprox X_tilde_opt X_tilde_r R →
          ‖uniformKronChainMatrix A * X_tilde_r - B‖ ^ 2 ≤
            (1 + 24 * ε) * ‖uniformKronChainMatrix A * X_R - B‖ ^ 2} :=
  leverageSampling_rank_constrained_ls_general hR hA B hX_R hε0 hε1 hδ hm

/-- Concrete `pinv` + `truncatedSVD` realization of `leverageSampling_rank_constrained_ls`: with
probability at least `1 - δ`, the sketched rank-`R` truncated-SVD estimator satisfies
`‖P * (((S ω * P).pinv * (S ω * B)).truncatedSVD R) - B‖_F^2 ≤ (1 + 24 * ε) * ‖P * X_R - B‖_F^2`.
-/
theorem leverageSampling_rank_constrained_ls_truncatedSVD {N s R m n : ℕ} (hR : 1 ≤ R)
    {A : Fin (N - 1) → Matrix (Fin s) (Fin R) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ) {X_R : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ}
    (hX_R : IsRankConstrainedLSSol (uniformKronChainMatrix A) B R X_R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hm : 12 * ((R ^ (N - 1) : ℕ) : ℝ) * Real.log (4 * ((R ^ (N - 1) : ℕ) : ℝ) / δ) +
      2 * ((R ^ (N - 1) : ℕ) : ℝ) / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    have _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
    1 - δ ≤ (Matrix.leverageScoreProductMeasure
        (conjTranspose_mul_uniformKronChainMatrix hA) m).real {ω |
      ‖uniformKronChainMatrix A *
        (((leverageSamplingMatrix (uniformKronChainMatrix A) ω * uniformKronChainMatrix A).pinv *
          (leverageSamplingMatrix (uniformKronChainMatrix A) ω * B)).truncatedSVD R) - B‖ ^ 2 ≤
        (1 + 24 * ε) * ‖uniformKronChainMatrix A * X_R - B‖ ^ 2} := by
  dsimp only
  let _ : Nonempty (Fin (R ^ (N - 1))) := ⟨⟨0, Nat.pow_pos hR⟩⟩
  have hacc := isAccurateSketchingMatrix_leverageSampling_of_basis hR
    (conjTranspose_mul_uniformKronChainMatrix hA) rfl hε0 hδ hm
  exact rank_constrained_ls_truncatedSVD_of_accurateSketch
    (isOrthonormalCols_uniformKronChainMatrix hA) B R hε0.le hε1 hacc hX_R

/-! ### 5. Non-Vacuity Witness (`N = 3, s = 3, R = 2, n = 3`) -/

/-- Concrete intended-domain witness (`N = 3, s = 3, R = 2, n = 3, m = 304, ε = 1 / 2, δ = 1 / 2`)
jointly instantiating all hypotheses of `leverageSampling_rank_constrained_ls` with rectangular
orthonormal-column Kronecker factors `A : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ` (`R < s`), non-zero
orthogonal residual `0 < ‖P * (Pᵀ * B) - B‖_F`, active rank-`2` truncation error
`0 < ‖X_R - Pᵀ * B‖_F`, and strictly positive rank-constrained residual `0 < ‖P * X_R - B‖_F`. -/
theorem leverageSampling_rank_constrained_ls_nonvacuity_witness :
    ∃ (A : Fin (3 - 1) → Matrix (Fin 3) (Fin 2) ℝ) (hA : ∀ k, (A k).IsOrthonormalCols)
      (B : Matrix (Fin (3 ^ (3 - 1))) (Fin 3) ℝ)
      (X_R : Matrix (Fin (2 ^ (3 - 1))) (Fin 3) ℝ) (m : ℕ),
      let P := uniformKronChainMatrix A
      IsRankConstrainedLSSol P B 2 X_R ∧ 0 < ‖P * (Pᵀ * B) - B‖ ∧
      0 < ‖X_R - Pᵀ * B‖ ∧ 0 < ‖P * X_R - B‖ ∧
      12 * ((2 ^ (3 - 1) : ℕ) : ℝ) * Real.log (4 * ((2 ^ (3 - 1) : ℕ) : ℝ) / (1 / 2 : ℝ)) +
        2 * ((2 ^ (3 - 1) : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) ≤ (m : ℝ) ∧
      1 - (1 / 2 : ℝ) ≤ (Matrix.leverageScoreProductMeasure
          (conjTranspose_mul_uniformKronChainMatrix hA) m).real {ω |
        ∀ X_tilde_opt X_tilde_r : Matrix (Fin (2 ^ (3 - 1))) (Fin 3) ℝ,
          (leverageSamplingMatrix P ω * P).IsMatrixLeastSquaresSol
            (leverageSamplingMatrix P ω * B) X_tilde_opt →
          IsBestRankApprox X_tilde_opt X_tilde_r 2 →
            ‖P * X_tilde_r - B‖ ^ 2 ≤ (1 + 24 * (1 / 2 : ℝ)) * ‖P * X_R - B‖ ^ 2} := by
  let A : Fin (3 - 1) → Matrix (Fin 3) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hA : ∀ k, (A k).IsOrthonormalCols := fun _ ↦ by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  let P := uniformKronChainMatrix A
  have hP : P.IsOrthonormalCols := isOrthonormalCols_uniformKronChainMatrix hA
  let c_act : Fin 3 → Fin (2 ^ (3 - 1)) := fun k ↦ ⟨k.1, by omega⟩
  have hc_inj : Function.Injective c_act :=
    fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin (2 ^ (3 - 1)) ↦ x.1) h)
  let i_act : Fin 3 → Fin (3 ^ (3 - 1)) := fun k ↦
    Fin.cast (by simp)
      (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 3) fun d ↦
        ⟨((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
            (Fin.cast (by simp) (c_act k)) d).1,
          by
            have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
              (Fin.cast (by simp) (c_act k)) d).2
            omega⟩)
  let i_inact : Fin (3 ^ (3 - 1)) :=
    Fin.cast (by simp) (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 3) (fun _ ↦ ⟨2, by decide⟩))
  let B : Matrix (Fin (3 ^ (3 - 1))) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      (if i = i_act 0 ∧ j = 0 then 3 else 0) +
      (if i = i_act 1 ∧ j = 1 then 2 else 0) +
      (if i = i_act 2 ∧ j = 2 then 1 else 0) +
      (if i = i_inact ∧ j = 0 then 1 else 0)
  let X_R : Matrix (Fin (2 ^ (3 - 1))) (Fin 3) ℝ := (Pᵀ * B).truncatedSVD 2
  have hX_R : IsRankConstrainedLSSol P B 2 X_R := isRankConstrainedLSSol_truncatedSVD hP B 2
  have hP_inact : ∀ c : Fin (2 ^ (3 - 1)), P i_inact c = 0 := fun c ↦ by
    dsimp only [P, i_inact]; rw [uniformKronChainMatrix_apply]
    have hcast : Fin.cast (by simp) (Fin.cast (by simp)
        (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 3) (fun _ ↦ ⟨2, by decide⟩)) :
        Fin (3 ^ (3 - 1))) =
        Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 3) (fun _ ↦ ⟨2, by decide⟩) := by ext; simp
    rw [hcast, Equiv.symm_apply_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (3 - 1))) ?_
    have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm (Fin.cast (by simp) c) 0).2
    simp [A]; omega
  have hP_act : ∀ (k : Fin 3) (c : Fin (2 ^ (3 - 1))),
      P (i_act k) c = if c = c_act k then 1 else 0 := fun k c ↦ by
    dsimp only [P, i_act]; rw [uniformKronChainMatrix_apply]
    have hcast : Fin.cast (by simp) (Fin.cast (by simp)
        (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 3) fun d ↦
          ⟨((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
              (Fin.cast (by simp) (c_act k)) d).1,
            by
              have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
                (Fin.cast (by simp) (c_act k)) d).2
              omega⟩) :
        Fin (3 ^ (3 - 1))) =
        Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 3) fun d ↦
          ⟨((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
              (Fin.cast (by simp) (c_act k)) d).1,
            by
              have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
                (Fin.cast (by simp) (c_act k)) d).2
              omega⟩ := by ext; simp
    rw [hcast, Equiv.symm_apply_apply]
    split_ifs with hc
    · subst hc
      exact Finset.prod_eq_one fun _ _ ↦ by simp [A]
    · have hne : (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
          (Fin.cast (by simp) (c_act k)) ≠
          (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
          (Fin.cast (by simp) c) := fun h ↦
        hc (Fin.ext (by
          have h' := (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm.injective h
          simpa using congrArg Fin.val h'.symm))
      obtain ⟨d, hd⟩ := Function.ne_iff.mp hne
      refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
      simp [A, Fin.val_ne_of_ne hd]
  have hi_ne : ∀ k : Fin 3, i_inact ≠ i_act k := fun k h ↦ by
    have h1 := hP_act k (c_act k)
    simp [← h, hP_inact] at h1
  have hpos_res : ∀ Y : Matrix (Fin (2 ^ (3 - 1))) (Fin 3) ℝ, 0 < ‖P * Y - B‖ := fun Y ↦ by
    rw [norm_pos_iff]; intro h0
    have hentry := congrArg (fun M : Matrix (Fin (3 ^ (3 - 1))) (Fin 3) ℝ ↦ M i_inact 0) h0
    simp only [Matrix.sub_apply, Matrix.mul_apply, hP_inact, zero_mul, Finset.sum_const_zero,
      B, Matrix.of_apply, hi_ne 0, hi_ne 1, hi_ne 2, false_and, ↓reduceIte, and_self,
      zero_add, zero_sub, Matrix.zero_apply] at hentry
    norm_num at hentry
  have hB_perp_pos : 0 < ‖P * (Pᵀ * B) - B‖ := hpos_res (Pᵀ * B)
  have hres_pos : 0 < ‖P * X_R - B‖ := hpos_res X_R
  have htrunc_pos : 0 < ‖X_R - Pᵀ * B‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro heq
    let K : Matrix (Fin 3) (Fin (2 ^ (3 - 1))) ℝ :=
      Matrix.of fun r c ↦ if c = c_act r then 1 else 0
    have hKPB : K * (Pᵀ * B) = Matrix.diagonal ![3, 2, 1] := by
      ext r j
      have hrow : (K * (Pᵀ * B)) r j = (Pᵀ * B) (c_act r) j := by
        simp [K, Matrix.mul_apply]
      rw [hrow, Matrix.mul_apply]
      have hsum : ∑ i : Fin (3 ^ (3 - 1)), Pᵀ (c_act r) i * B i j =
          (if r = 0 ∧ j = 0 then (3 : ℝ) else 0) +
          (if r = 1 ∧ j = 1 then (2 : ℝ) else 0) +
          (if r = 2 ∧ j = 2 then (1 : ℝ) else 0) := by
        simp only [Matrix.transpose_apply, B, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
          mul_ite, mul_zero]
        have hterm : ∀ (k : Fin 3) (j₀ : Fin 3) (v : ℝ),
            (∑ i : Fin (3 ^ (3 - 1)), if i = i_act k ∧ j = j₀ then P i (c_act r) * v else 0) =
              if r = k ∧ j = j₀ then v else 0 := fun k j₀ v ↦ by
          by_cases hj : j = j₀
          · simp [hj, hP_act, hc_inj.eq_iff]
          · simp [hj]
        have hinact :
            (∑ i : Fin (3 ^ (3 - 1)), if i = i_inact ∧ j = 0 then P i (c_act r) * (1 : ℝ) else 0) =
              0 := by
          by_cases hj : j = 0 <;> simp [hj, hP_inact]
        rw [hterm 0 0 3, hterm 1 1 2, hterm 2 2 1, hinact, add_zero]
      rw [hsum]
      fin_cases r <;> fin_cases j <;> simp [Matrix.diagonal]
    have hdet : (K * (Pᵀ * B)).det ≠ 0 := by
      rw [hKPB, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
    have hu : IsUnit (K * (Pᵀ * B)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hrank3 : (K * (Pᵀ * B)).rank = 3 := by
      simpa using Matrix.rank_of_isUnit (K * (Pᵀ * B)) hu
    have hle : 3 ≤ (Pᵀ * B).rank := hrank3.symm.le.trans (Matrix.rank_mul_le_right K (Pᵀ * B))
    have hrank2 : X_R.rank ≤ 2 := (Pᵀ * B).rank_truncatedSVD_le 2
    rw [heq] at hrank2; omega
  have hm_bd : 12 * ((2 ^ (3 - 1) : ℕ) : ℝ) *
      Real.log (4 * ((2 ^ (3 - 1) : ℕ) : ℝ) / (1 / 2 : ℝ)) +
      2 * ((2 ^ (3 - 1) : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) ≤ (304 : ℕ) := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hlog32 : Real.log (4 * ((2 ^ (3 - 1) : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤ 5 := by
      rw [show (4 * ((2 ^ (3 - 1) : ℕ) : ℝ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ 5 by norm_num,
        Real.log_pow]
      norm_num; linarith
    rw [show (12 * ((2 ^ (3 - 1) : ℕ) : ℝ)) = 48 by norm_num,
      show (2 * ((2 ^ (3 - 1) : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ))) = 64 by norm_num]
    push_cast; linarith
  exact ⟨A, hA, B, X_R, 304, hX_R, hB_perp_pos, htrunc_pos, hres_pos, hm_bd,
    leverageSampling_rank_constrained_ls (N := 3) (by decide) hA B hX_R
      (by norm_num) (by norm_num) (by norm_num) hm_bd⟩

end Papers.arxiv_2104_01101
