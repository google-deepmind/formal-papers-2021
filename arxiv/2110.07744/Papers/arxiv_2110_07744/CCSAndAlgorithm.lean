module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and Evangelos A. Theodorou,
"Constrained Covariance Steering Based Tube-MPPI",
arXiv:2110.07744 (v2), https://arxiv.org/abs/2110.07744.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2110_07744.CovarianceSteering
public import Papers.arxiv_2110_07744.HalfSpaceAndChanceConstraint
public import Papers.arxiv_2110_07744.MPPIAndTrackCosts

/-!
# Constrained Covariance Steering SOCP Equivalence and CCS-MPPI Algorithm (`arXiv:2110.07744v2`)

This module formalizes Section V (`main-algorithm.tex`) of Isin M. Balci, Efstathios Bakolas,
Bogdan Vlahov, and Evangelos A. Theodorou,
*"Constrained Covariance Steering Based Tube-MPPI"* (`arXiv:2110.07744v2`):

1. **Equivalence of Stochastic and Deterministic CCS Objectives
   (`\eqref{prob2:obj} \Leftrightarrow \eqref{prob3:obj}`)**:
   - `ccsStochasticObjective`, `concatStateCostMatrix`, `concatInputCostMatrix`, and
     `ccsDeterministicObjective`.
   - `concatQuadForm_eq_sum_stages`, `integral_quadForm_eq_mean_add_trace_cov`,
     `ccsStochasticObjective_eq_deterministic`, and `ccsDeterministicObjective_nonneg`.
2. **Deterministic Second-Order Cone Reformulation of CCS Chance Constraints
   (`\eqref{prob2:constrsafe} \Leftrightarrow \eqref{prob3:constr1}-\eqref{prob3:constr2}`)**:
   - `ccsZetaMatrix`, `ccsZetaMatrix_mul_transpose_eq_cov`,
     `ccs_chanceConstraint_iff_socp`, and `ccs_chanceConstraint_iff_mem_secondOrderCone`.
3. **Disturbance Covariance Over-Approximation Safety Guarantee (Section V-D, line 207)**:
   - `closedLoopStateCov_loewner_mono`, `ccs_socp_mono_of_noiseCov_overapprox`, and
     `ccs_safePosition_prob_ge_of_noiseCov_overapprox`.
4. **Algorithm 1 (`CCSMPPI`)**:
   - `CCSMPPIState`, `ccsmppiInitState`, `ccsmppiPredNominalState`, `ccsmppiPredCov`,
     `ccsmppiEigenvalueReset`, `ccsmppiStep`, `ccsmppiRun`, `ccsmppiFirstStageControl`.
   - `ccsmppiStep_cov_posSemidef`, `ccsmppiRun_cov_posSemidef`,
     `ccsmppiStep_trackingError_noReset`, `ccsmppiStep_trackingError_moments_noReset`,
     `ccsmppiStep_cov_reset`, and `ccsmppiFirstStageControl_eq_disturbanceFeedback`.

## Source correspondence

- `main-algorithm.tex` (`arXiv:2110.07744v2`):
  - Algorithm 1 (`\label{al:CSMPPI}`, lines 15–52): `CCSMPPIState`, `ccsmppiInitState`,
    `ccsmppiPredNominalState`, `ccsmppiPredCov`, `ccsmppiEigenvalueReset`, `ccsmppiStep`,
    `ccsmppiRun`, `ccsmppiFirstStageControl`, `ccsmppiStep_cov_posSemidef`,
    `ccsmppiRun_cov_posSemidef`, `ccsmppiStep_trackingError_noReset`,
    `ccsmppiStep_trackingError_moments_noReset`, and `ccsmppiStep_cov_reset`.
  - Problem 2 (`\eqref{prob:problem2}`, lines 100–113): `ccsStochasticObjective`.
  - Problem 3 (`\eqref{prob:problem3}`, lines 121–133) and equivalence proof (lines 136–178):
    `concatStateCostMatrix`, `concatInputCostMatrix`, `ccsDeterministicObjective`,
    `ccsZetaMatrix`, `ccsStochasticObjective_eq_deterministic`,
    `ccsZetaMatrix_mul_transpose_eq_cov`, `ccs_chanceConstraint_iff_socp`, and
    `ccs_chanceConstraint_iff_mem_secondOrderCone`.
  - Section V-D (`\label{subsec:discussionAlgorithm}`, lines 204–208):
    `closedLoopStateCov_loewner_mono`, `ccs_socp_mono_of_noiseCov_overapprox`, and
    `ccs_safePosition_prob_ge_of_noiseCov_overapprox`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2110_07744

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P₀) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P₀) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P₀ = ∑ i ∈ s, ∫ ω, f i ω ∂P₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [h1, integral_add (f := f a) (g := fun ω ↦ ∑ i ∈ s, f i ω)
      (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma posSemidef_mul_mul_transpose {α β : Type*} [Finite α] [Fintype β]
    {S : Matrix β β ℝ} (hS : S.PosSemidef) (M : Matrix α β ℝ) :
    (M * S * Mᵀ).PosSemidef := by
  let := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext i j
    rw [conjTranspose_apply, Matrix.mul_apply, Matrix.mul_apply, star_trivial]
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ ?_
    have hsym : S b2 b1 = S b1 b2 := by simpa using (hS.isHermitian.apply b2 b1).symm
    rw [hsym]
    ring
  · have hquad : 0 ≤ (Mᵀ *ᵥ z) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ z)) :=
      hS.dotProduct_mulVec_nonneg (Mᵀ *ᵥ z)
    have heq : star z ⬝ᵥ ((M * S * Mᵀ) *ᵥ z) = (Mᵀ *ᵥ z) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ z)) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [heq]
    exact hquad

private lemma integrable_outer_affine_pair {Ω α β γ : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [Fintype α] [Fintype β]
    (M₁ : Matrix γ α ℝ) (M₂ : Matrix γ β ℝ)
    (Z₁ : Ω → α → ℝ) (Z₂ : Ω → β → ℝ)
    (Sigma₁ : Matrix α α ℝ) (Sigma₂ : Matrix β β ℝ)
    (hInt₁₁ : ∀ a₁ a₂, Integrable (fun ω ↦ Z₁ ω a₁ * Z₁ ω a₂) P₀)
    (hInt₂₂ : ∀ b₁ b₂, Integrable (fun ω ↦ Z₂ ω b₁ * Z₂ ω b₂) P₀)
    (hInt₁₂ : ∀ a b, Integrable (fun ω ↦ Z₁ ω a * Z₂ ω b) P₀)
    (hCov₁ : ∀ a₁ a₂, ∫ ω, Z₁ ω a₁ * Z₁ ω a₂ ∂P₀ = Sigma₁ a₁ a₂)
    (hCov₂ : ∀ b₁ b₂, ∫ ω, Z₂ ω b₁ * Z₂ ω b₂ ∂P₀ = Sigma₂ b₁ b₂)
    (hCross : ∀ a b, ∫ ω, Z₁ ω a * Z₂ ω b ∂P₀ = 0) (i j : γ) :
    ∫ ω, (M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) j ∂P₀ =
      (M₁ * Sigma₁ * M₁ᵀ + M₂ * Sigma₂ * M₂ᵀ) i j := by
  have hintA : Integrable (fun ω ↦ (M₁ *ᵥ Z₁ ω) i * (M₁ *ᵥ Z₁ ω) j) P₀ := by
    simp only [mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine integrable_sum_finset _ fun a₁ _ ↦ integrable_sum_finset _ fun a₂ _ ↦ ?_
    have hmul : (fun ω ↦ M₁ i a₁ * Z₁ ω a₁ * (M₁ j a₂ * Z₁ ω a₂)) =
        fun ω ↦ (M₁ i a₁ * M₁ j a₂) * (Z₁ ω a₁ * Z₁ ω a₂) := by ext ω; ring
    rw [hmul]; exact (hInt₁₁ a₁ a₂).const_mul _
  have hintB : Integrable (fun ω ↦ (M₁ *ᵥ Z₁ ω) i * (M₂ *ᵥ Z₂ ω) j) P₀ := by
    simp only [mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine integrable_sum_finset _ fun a _ ↦ integrable_sum_finset _ fun b _ ↦ ?_
    have hmul : (fun ω ↦ M₁ i a * Z₁ ω a * (M₂ j b * Z₂ ω b)) =
        fun ω ↦ (M₁ i a * M₂ j b) * (Z₁ ω a * Z₂ ω b) := by ext ω; ring
    rw [hmul]; exact (hInt₁₂ a b).const_mul _
  have hintC : Integrable (fun ω ↦ (M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω) j) P₀ := by
    simp only [mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine integrable_sum_finset _ fun b _ ↦ integrable_sum_finset _ fun a _ ↦ ?_
    have hmul : (fun ω ↦ M₂ i b * Z₂ ω b * (M₁ j a * Z₁ ω a)) =
        fun ω ↦ (M₂ i b * M₁ j a) * (Z₁ ω a * Z₂ ω b) := by ext ω; ring
    rw [hmul]; exact (hInt₁₂ a b).const_mul _
  have hintD : Integrable (fun ω ↦ (M₂ *ᵥ Z₂ ω) i * (M₂ *ᵥ Z₂ ω) j) P₀ := by
    simp only [mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine integrable_sum_finset _ fun b₁ _ ↦ integrable_sum_finset _ fun b₂ _ ↦ ?_
    have hmul : (fun ω ↦ M₂ i b₁ * Z₂ ω b₁ * (M₂ j b₂ * Z₂ ω b₂)) =
        fun ω ↦ (M₂ i b₁ * M₂ j b₂) * (Z₂ ω b₁ * Z₂ ω b₂) := by ext ω; ring
    rw [hmul]; exact (hInt₂₂ b₁ b₂).const_mul _
  have hexpand :
      (fun ω ↦ (M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) j) =
      fun ω ↦
        ((M₁ *ᵥ Z₁ ω) i * (M₁ *ᵥ Z₁ ω) j + (M₁ *ᵥ Z₁ ω) i * (M₂ *ᵥ Z₂ ω) j) +
        ((M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω) j + (M₂ *ᵥ Z₂ ω) i * (M₂ *ᵥ Z₂ ω) j) := by
    ext ω; simp only [Pi.add_apply]; ring
  have hintAB : Integrable (fun ω ↦
      (M₁ *ᵥ Z₁ ω) i * (M₁ *ᵥ Z₁ ω) j + (M₁ *ᵥ Z₁ ω) i * (M₂ *ᵥ Z₂ ω) j) P₀ :=
    hintA.add hintB
  have hintCD : Integrable (fun ω ↦
      (M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω) j + (M₂ *ᵥ Z₂ ω) i * (M₂ *ᵥ Z₂ ω) j) P₀ :=
    hintC.add hintD
  rw [hexpand, integral_add hintAB hintCD, integral_add hintA hintB, integral_add hintC hintD]
  have hvalA : ∫ ω, (M₁ *ᵥ Z₁ ω) i * (M₁ *ᵥ Z₁ ω) j ∂P₀ = (M₁ * Sigma₁ * M₁ᵀ) i j := by
    simp only [mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [integral_sum_finset _ fun a₁ _ ↦ integrable_sum_finset _ fun a₂ _ ↦ ?_]
    · rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [integral_sum_finset _ fun a₂ _ ↦ ?_]
      · refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        have hmul : (fun ω ↦ M₁ i a₁ * Z₁ ω a₁ * (M₁ j a₂ * Z₁ ω a₂)) =
            fun ω ↦ (M₁ i a₁ * M₁ j a₂) * (Z₁ ω a₁ * Z₁ ω a₂) := by ext ω; ring
        rw [hmul, integral_const_mul, hCov₁]
        ring
      · have hmul : (fun ω ↦ M₁ i a₁ * Z₁ ω a₁ * (M₁ j a₂ * Z₁ ω a₂)) =
            fun ω ↦ (M₁ i a₁ * M₁ j a₂) * (Z₁ ω a₁ * Z₁ ω a₂) := by ext ω; ring
        rw [hmul]; exact (hInt₁₁ a₁ a₂).const_mul _
    · have hmul : (fun ω ↦ M₁ i a₁ * Z₁ ω a₁ * (M₁ j a₂ * Z₁ ω a₂)) =
          fun ω ↦ (M₁ i a₁ * M₁ j a₂) * (Z₁ ω a₁ * Z₁ ω a₂) := by ext ω; ring
      rw [hmul]; exact (hInt₁₁ a₁ a₂).const_mul _
  have hvalB : ∫ ω, (M₁ *ᵥ Z₁ ω) i * (M₂ *ᵥ Z₂ ω) j ∂P₀ = 0 := by
    simp only [mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [integral_sum_finset _ fun a _ ↦ integrable_sum_finset _ fun b _ ↦ ?_]
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [integral_sum_finset _ fun b _ ↦ ?_]
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hmul : (fun ω ↦ M₁ i a * Z₁ ω a * (M₂ j b * Z₂ ω b)) =
            fun ω ↦ (M₁ i a * M₂ j b) * (Z₁ ω a * Z₂ ω b) := by ext ω; ring
        rw [hmul, integral_const_mul, hCross, mul_zero]
      · have hmul : (fun ω ↦ M₁ i a * Z₁ ω a * (M₂ j b * Z₂ ω b)) =
            fun ω ↦ (M₁ i a * M₂ j b) * (Z₁ ω a * Z₂ ω b) := by ext ω; ring
        rw [hmul]; exact (hInt₁₂ a b).const_mul _
    · have hmul : (fun ω ↦ M₁ i a * Z₁ ω a * (M₂ j b * Z₂ ω b)) =
          fun ω ↦ (M₁ i a * M₂ j b) * (Z₁ ω a * Z₂ ω b) := by ext ω; ring
      rw [hmul]; exact (hInt₁₂ a b).const_mul _
  have hvalC : ∫ ω, (M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω) j ∂P₀ = 0 := by
    simp only [mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [integral_sum_finset _ fun b _ ↦ integrable_sum_finset _ fun a _ ↦ ?_]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [integral_sum_finset _ fun a _ ↦ ?_]
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hmul : (fun ω ↦ M₂ i b * Z₂ ω b * (M₁ j a * Z₁ ω a)) =
            fun ω ↦ (M₂ i b * M₁ j a) * (Z₁ ω a * Z₂ ω b) := by ext ω; ring
        rw [hmul, integral_const_mul, hCross, mul_zero]
      · have hmul : (fun ω ↦ M₂ i b * Z₂ ω b * (M₁ j a * Z₁ ω a)) =
            fun ω ↦ (M₂ i b * M₁ j a) * (Z₁ ω a * Z₂ ω b) := by ext ω; ring
        rw [hmul]; exact (hInt₁₂ a b).const_mul _
    · have hmul : (fun ω ↦ M₂ i b * Z₂ ω b * (M₁ j a * Z₁ ω a)) =
          fun ω ↦ (M₂ i b * M₁ j a) * (Z₁ ω a * Z₂ ω b) := by ext ω; ring
      rw [hmul]; exact (hInt₁₂ a b).const_mul _
  have hvalD : ∫ ω, (M₂ *ᵥ Z₂ ω) i * (M₂ *ᵥ Z₂ ω) j ∂P₀ = (M₂ * Sigma₂ * M₂ᵀ) i j := by
    simp only [mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [integral_sum_finset _ fun b₁ _ ↦ integrable_sum_finset _ fun b₂ _ ↦ ?_]
    · rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [integral_sum_finset _ fun b₂ _ ↦ ?_]
      · refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        have hmul : (fun ω ↦ M₂ i b₁ * Z₂ ω b₁ * (M₂ j b₂ * Z₂ ω b₂)) =
            fun ω ↦ (M₂ i b₁ * M₂ j b₂) * (Z₂ ω b₁ * Z₂ ω b₂) := by ext ω; ring
        rw [hmul, integral_const_mul, hCov₂]
        ring
      · have hmul : (fun ω ↦ M₂ i b₁ * Z₂ ω b₁ * (M₂ j b₂ * Z₂ ω b₂)) =
            fun ω ↦ (M₂ i b₁ * M₂ j b₂) * (Z₂ ω b₁ * Z₂ ω b₂) := by ext ω; ring
        rw [hmul]; exact (hInt₂₂ b₁ b₂).const_mul _
    · have hmul : (fun ω ↦ M₂ i b₁ * Z₂ ω b₁ * (M₂ j b₂ * Z₂ ω b₂)) =
          fun ω ↦ (M₂ i b₁ * M₂ j b₂) * (Z₂ ω b₁ * Z₂ ω b₂) := by ext ω; ring
      rw [hmul]; exact (hInt₂₂ b₁ b₂).const_mul _
  rw [hvalA, hvalB, hvalC, hvalD]
  simp only [Matrix.add_apply]
  ring

/-! ### Equivalence of Stochastic and Deterministic CCS Objectives -/

section ObjectiveEquivalence

/-- Stochastic quadratic tracking objective (`\eqref{prob2:obj}`):
$J(\pi) = \mathbb{E}[\sum_{\ell=0}^{T_{CS}-1} (\delta x_\ell^{\mathrm{T}} Q_\ell \delta x_\ell +
\delta u_\ell^{\mathrm{T}} R_\ell \delta u_\ell) +
\delta x_{T_{CS}}^{\mathrm{T}} Q_{T_{CS}} \delta x_{T_{CS}}]$. -/
noncomputable def ccsStochasticObjective {Ω nx nu : Type*} [MeasurableSpace Ω]
    [Fintype nx] [Fintype nu] (P₀ : Measure Ω)
    (Tcs : ℕ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (xMPPI : ℕ → nx → ℝ) (uMPPI : ℕ → nu → ℝ)
    (X : ℕ → Ω → nx → ℝ) (U : ℕ → Ω → nu → ℝ) : ℝ :=
  ∫ ω,
    ((∑ ℓ ∈ Finset.range Tcs,
      ((X ℓ ω - xMPPI ℓ) ⬝ᵥ (Q ℓ *ᵥ (X ℓ ω - xMPPI ℓ)) +
        (U ℓ ω - uMPPI ℓ) ⬝ᵥ (R ℓ *ᵥ (U ℓ ω - uMPPI ℓ)))) +
      (X Tcs ω - xMPPI Tcs) ⬝ᵥ (Q Tcs *ᵥ (X Tcs ω - xMPPI Tcs))) ∂P₀

/-- Unfolding identity for `ccsStochasticObjective`. -/
lemma ccsStochasticObjective_def {Ω nx nu : Type*} [MeasurableSpace Ω]
    [Fintype nx] [Fintype nu] (P₀ : Measure Ω)
    (Tcs : ℕ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (xMPPI : ℕ → nx → ℝ) (uMPPI : ℕ → nu → ℝ)
    (X : ℕ → Ω → nx → ℝ) (U : ℕ → Ω → nu → ℝ) :
    ccsStochasticObjective P₀ Tcs Q R xMPPI uMPPI X U =
      ∫ ω,
        ((∑ ℓ ∈ Finset.range Tcs,
          ((X ℓ ω - xMPPI ℓ) ⬝ᵥ (Q ℓ *ᵥ (X ℓ ω - xMPPI ℓ)) +
            (U ℓ ω - uMPPI ℓ) ⬝ᵥ (R ℓ *ᵥ (U ℓ ω - uMPPI ℓ)))) +
          (X Tcs ω - xMPPI Tcs) ⬝ᵥ (Q Tcs *ᵥ (X Tcs ω - xMPPI Tcs))) ∂P₀ :=
  rfl

/-- Block-diagonal state cost matrix $\bm{\mathcal{Q}} = \mathrm{bdiag}(Q_0, \dots, Q_{T_{CS}})$. -/
def concatStateCostMatrix {nx : Type*} (Tcs : ℕ) (Q : ℕ → Matrix nx nx ℝ) :
    Matrix (Fin (Tcs + 1) × nx) (Fin (Tcs + 1) × nx) ℝ :=
  blockDiagMatrix fun ℓ : Fin (Tcs + 1) ↦ Q ℓ

/-- Unfolding identity for `concatStateCostMatrix`. -/
lemma concatStateCostMatrix_def {nx : Type*} (Tcs : ℕ) (Q : ℕ → Matrix nx nx ℝ) :
    concatStateCostMatrix Tcs Q = blockDiagMatrix fun ℓ : Fin (Tcs + 1) ↦ Q ℓ :=
  rfl

/-- Block-diagonal input cost matrix
$\bm{\mathcal{R}} = \mathrm{bdiag}(R_0, \dots, R_{T_{CS}-1})$. -/
def concatInputCostMatrix {nu : Type*} (Tcs : ℕ) (R : ℕ → Matrix nu nu ℝ) :
    Matrix (Fin Tcs × nu) (Fin Tcs × nu) ℝ :=
  blockDiagMatrix fun ℓ : Fin Tcs ↦ R ℓ

/-- Unfolding identity for `concatInputCostMatrix`. -/
lemma concatInputCostMatrix_def {nu : Type*} (Tcs : ℕ) (R : ℕ → Matrix nu nu ℝ) :
    concatInputCostMatrix Tcs R = blockDiagMatrix fun ℓ : Fin Tcs ↦ R ℓ :=
  rfl

/-- Deterministic CCS objective functional (`\eqref{prob3:obj}`):
$\mathcal{J}(\bar{\bm{v}}, \bm{\mathcal{H}}, \bm{\mathcal{K}}) =
\delta \bar{\bm{x}}^{\mathrm{T}} \bm{\mathcal{Q}} \delta \bar{\bm{x}} +
\delta \bar{\bm{u}}^{\mathrm{T}} \bm{\mathcal{R}} \delta \bar{\bm{u}} +
\mathrm{tr}(\bm{\mathcal{Q}} \mathrm{var}_{\bm{x}}) +
\mathrm{tr}(\bm{\mathcal{R}} \mathrm{var}_{\bm{v}})$. -/
def ccsDeterministicObjective {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Tcs : ℕ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (xMPPI : ℕ → nx → ℝ) (uMPPI : ℕ → nu → ℝ)
    (μ₀ : nx → ℝ) (Sigma₀ : Matrix nx nx ℝ) (W : ℕ → Matrix nx nx ℝ)
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) : ℝ :=
  let δxBar := closedLoopStateMean A B Tcs μ₀ vBar - concatStateVec Tcs xMPPI
  let δuBar := closedLoopInputMean Tcs vBar - concatInputVec Tcs uMPPI
  δxBar ⬝ᵥ (concatStateCostMatrix Tcs Q *ᵥ δxBar) +
    δuBar ⬝ᵥ (concatInputCostMatrix Tcs R *ᵥ δuBar) +
    (concatStateCostMatrix Tcs Q * closedLoopStateCov A B Tcs Sigma₀ W H K).trace +
    (concatInputCostMatrix Tcs R * closedLoopInputCov Tcs Sigma₀ W H K).trace

/-- Unfolding identity for `ccsDeterministicObjective`. -/
lemma ccsDeterministicObjective_def {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Tcs : ℕ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (xMPPI : ℕ → nx → ℝ) (uMPPI : ℕ → nu → ℝ)
    (μ₀ : nx → ℝ) (Sigma₀ : Matrix nx nx ℝ) (W : ℕ → Matrix nx nx ℝ)
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    ccsDeterministicObjective A B Tcs Q R xMPPI uMPPI μ₀ Sigma₀ W vBar H K =
      let δxBar := closedLoopStateMean A B Tcs μ₀ vBar - concatStateVec Tcs xMPPI
      let δuBar := closedLoopInputMean Tcs vBar - concatInputVec Tcs uMPPI
      δxBar ⬝ᵥ (concatStateCostMatrix Tcs Q *ᵥ δxBar) +
        δuBar ⬝ᵥ (concatInputCostMatrix Tcs R *ᵥ δuBar) +
        (concatStateCostMatrix Tcs Q * closedLoopStateCov A B Tcs Sigma₀ W H K).trace +
        (concatInputCostMatrix Tcs R * closedLoopInputCov Tcs Sigma₀ W H K).trace :=
  rfl

/-- Concatenated quadratic form identity
$\delta \bm{x}^{\mathrm{T}} \bm{\mathcal{Q}} \delta \bm{x} +
\delta \bm{u}^{\mathrm{T}} \bm{\mathcal{R}} \delta \bm{u} =
\sum_{\ell=0}^{T_{CS}-1} (\delta x_\ell^{\mathrm{T}} Q_\ell \delta x_\ell +
\delta u_\ell^{\mathrm{T}} R_\ell \delta u_\ell) +
\delta x_{T_{CS}}^{\mathrm{T}} Q_{T_{CS}} \delta x_{T_{CS}}$. -/
theorem concatQuadForm_eq_sum_stages {nx nu : Type*} [Fintype nx] [Fintype nu] (Tcs : ℕ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (x xMPPI : ℕ → nx → ℝ) (u uMPPI : ℕ → nu → ℝ) :
    (concatStateVec Tcs x - concatStateVec Tcs xMPPI) ⬝ᵥ
        (concatStateCostMatrix Tcs Q *ᵥ (concatStateVec Tcs x - concatStateVec Tcs xMPPI)) +
      (concatInputVec Tcs u - concatInputVec Tcs uMPPI) ⬝ᵥ
        (concatInputCostMatrix Tcs R *ᵥ (concatInputVec Tcs u - concatInputVec Tcs uMPPI)) =
      (∑ ℓ ∈ Finset.range Tcs,
        ((x ℓ - xMPPI ℓ) ⬝ᵥ (Q ℓ *ᵥ (x ℓ - xMPPI ℓ)) +
          (u ℓ - uMPPI ℓ) ⬝ᵥ (R ℓ *ᵥ (u ℓ - uMPPI ℓ)))) +
        (x Tcs - xMPPI Tcs) ⬝ᵥ (Q Tcs *ᵥ (x Tcs - xMPPI Tcs)) := by
  rw [concatStateCostMatrix_def, concatInputCostMatrix_def,
    dotProduct_blockDiagMatrix_mulVec, dotProduct_blockDiagMatrix_mulVec]
  have hQ :
      (∑ ℓ : Fin (Tcs + 1),
        (fun a ↦ (concatStateVec Tcs x - concatStateVec Tcs xMPPI) (ℓ, a)) ⬝ᵥ
          (Q ℓ *ᵥ fun a ↦ (concatStateVec Tcs x - concatStateVec Tcs xMPPI) (ℓ, a))) =
      (∑ ℓ ∈ Finset.range Tcs, (x ℓ - xMPPI ℓ) ⬝ᵥ (Q ℓ *ᵥ (x ℓ - xMPPI ℓ))) +
        (x Tcs - xMPPI Tcs) ⬝ᵥ (Q Tcs *ᵥ (x Tcs - xMPPI Tcs)) := by
    rw [Fin.sum_univ_castSucc]
    have hfirst :
        (∑ i : Fin Tcs,
          (fun a ↦ (concatStateVec Tcs x - concatStateVec Tcs xMPPI) (i.castSucc, a)) ⬝ᵥ
            (Q i.castSucc *ᵥ
              fun a ↦ (concatStateVec Tcs x - concatStateVec Tcs xMPPI) (i.castSucc, a))) =
          ∑ ℓ ∈ Finset.range Tcs, (x ℓ - xMPPI ℓ) ⬝ᵥ (Q ℓ *ᵥ (x ℓ - xMPPI ℓ)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (x k - xMPPI k) ⬝ᵥ (Q k *ᵥ (x k - xMPPI k))) Tcs]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [concatStateVec_apply, Pi.sub_apply]
      rfl
    rw [hfirst]
    simp only [concatStateVec_apply, Pi.sub_apply]
    rfl
  have hR :
      (∑ ℓ : Fin Tcs,
        (fun a ↦ (concatInputVec Tcs u - concatInputVec Tcs uMPPI) (ℓ, a)) ⬝ᵥ
          (R ℓ *ᵥ fun a ↦ (concatInputVec Tcs u - concatInputVec Tcs uMPPI) (ℓ, a))) =
      ∑ ℓ ∈ Finset.range Tcs, (u ℓ - uMPPI ℓ) ⬝ᵥ (R ℓ *ᵥ (u ℓ - uMPPI ℓ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (u k - uMPPI k) ⬝ᵥ (R k *ᵥ (u k - uMPPI k))) Tcs]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [concatInputVec_apply, Pi.sub_apply]
    rfl
  rw [hQ, hR, Finset.sum_add_distrib]
  ring

/-- Quadratic form expectation identity:
$\mathbb{E}[(Z - z_{\mathrm{ref}})^{\mathrm{T}} M (Z - z_{\mathrm{ref}})] =
(\mu_Z - z_{\mathrm{ref}})^{\mathrm{T}} M (\mu_Z - z_{\mathrm{ref}}) + \mathrm{tr}(M \Sigma_Z)$. -/
theorem integral_quadForm_eq_mean_add_trace_cov {Ω γ : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] [Fintype γ]
    (Z : Ω → γ → ℝ) (μZ zRef : γ → ℝ) (SigmaZ M : Matrix γ γ ℝ)
    (hInt1 : ∀ i, Integrable (fun ω ↦ Z ω i - μZ i) P₀)
    (hInt2 : ∀ i j, Integrable (fun ω ↦ (Z ω i - μZ i) * (Z ω j - μZ j)) P₀)
    (hMean : ∀ i, ∫ ω, (Z ω i - μZ i) ∂P₀ = 0)
    (hCov : ∀ i j, ∫ ω, (Z ω i - μZ i) * (Z ω j - μZ j) ∂P₀ = SigmaZ i j) :
    ∫ ω, (Z ω - zRef) ⬝ᵥ (M *ᵥ (Z ω - zRef)) ∂P₀ =
      (μZ - zRef) ⬝ᵥ (M *ᵥ (μZ - zRef)) + (M * SigmaZ).trace := by
  let δ : γ → ℝ := μZ - zRef
  have htermInt : ∀ i j, Integrable
      (fun ω ↦ (Z ω i - zRef i) * (M i j * (Z ω j - zRef j))) P₀ := by
    intro i j
    have heq : (fun ω ↦ (Z ω i - zRef i) * (M i j * (Z ω j - zRef j))) =
        ((fun ω ↦ M i j * ((Z ω i - μZ i) * (Z ω j - μZ j))) +
          (fun ω ↦ (M i j * δ j) * (Z ω i - μZ i))) +
        ((fun ω ↦ (M i j * δ i) * (Z ω j - μZ j)) +
          fun _ ↦ (δ i * (M i j * δ j))) := by
      ext ω
      simp only [δ, Pi.add_apply, Pi.sub_apply]
      ring
    rw [heq]
    exact (((hInt2 i j).const_mul _).add ((hInt1 i).const_mul _)).add
      (((hInt1 j).const_mul _).add (integrable_const _))
  have hsumInt : ∀ i, Integrable
      (fun ω ↦ ∑ j : γ, (Z ω i - zRef i) * (M i j * (Z ω j - zRef j))) P₀ :=
    fun i ↦ integrable_sum_finset _ fun j _ ↦ htermInt i j
  simp only [dotProduct, mulVec, Pi.sub_apply, trace, diag_apply]
  simp_rw [Finset.mul_sum]
  rw [integral_sum_finset _ fun i _ ↦ hsumInt i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_finset _ fun j _ ↦ htermInt i j, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun ω ↦ (Z ω i - zRef i) * (M i j * (Z ω j - zRef j))) =
      fun ω ↦
        (M i j * ((Z ω j - μZ j) * (Z ω i - μZ i)) + (M i j * δ j) * (Z ω i - μZ i)) +
        ((M i j * δ i) * (Z ω j - μZ j) + δ i * (M i j * δ j)) := by
    ext ω
    simp only [δ, Pi.sub_apply]
    ring
  have h12 : Integrable (fun ω ↦ M i j * ((Z ω j - μZ j) * (Z ω i - μZ i)) +
      (M i j * δ j) * (Z ω i - μZ i)) P₀ :=
    ((hInt2 j i).const_mul _).add ((hInt1 i).const_mul _)
  have h34 : Integrable (fun ω ↦ (M i j * δ i) * (Z ω j - μZ j) +
      δ i * (M i j * δ j)) P₀ :=
    ((hInt1 j).const_mul _).add (integrable_const _)
  rw [heq, integral_add h12 h34,
    integral_add ((hInt2 j i).const_mul _) ((hInt1 i).const_mul _),
    integral_add ((hInt1 j).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    hCov j i, hMean i, hMean j]
  simp only [δ, Pi.sub_apply, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul, mul_zero, add_zero, zero_add]
  ring

/-- Equivalence of the stochastic CCS objective `ccsStochasticObjective` (`\eqref{prob2:obj}`) and
the deterministic CCS objective `ccsDeterministicObjective` (`\eqref{prob3:obj}`) under any
disturbance-feedback policy. -/
theorem ccsStochasticObjective_eq_deterministic {Ω nx nu : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Tcs : ℕ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (xMPPI : ℕ → nx → ℝ) (uMPPI : ℕ → nu → ℝ)
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) (Sigma₀ : Matrix nx nx ℝ) (Wcov : ℕ → Matrix nx nx ℝ)
    (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hIntX₀₁ : ∀ i, Integrable (fun ω ↦ X₀ ω i - μ₀ i) P₀)
    (hIntW₁ : ∀ k : Fin Tcs, ∀ i, Integrable (fun ω ↦ Wproc k ω i) P₀)
    (hIntX₀₂ : ∀ i j, Integrable (fun ω ↦ (X₀ ω i - μ₀ i) * (X₀ ω j - μ₀ j)) P₀)
    (hIntWW : ∀ (k₁ k₂ : Fin Tcs) i j, Integrable (fun ω ↦ Wproc k₁ ω i * Wproc k₂ ω j) P₀)
    (hIntXW : ∀ (k : Fin Tcs) i j, Integrable (fun ω ↦ (X₀ ω i - μ₀ i) * Wproc k ω j) P₀)
    (hMeanX₀ : ∀ i, ∫ ω, (X₀ ω i - μ₀ i) ∂P₀ = 0)
    (hMeanW : ∀ k : Fin Tcs, ∀ i, ∫ ω, Wproc k ω i ∂P₀ = 0)
    (hCovX₀ : ∀ i j, ∫ ω, (X₀ ω i - μ₀ i) * (X₀ ω j - μ₀ j) ∂P₀ = Sigma₀ i j)
    (hCovWW : ∀ (k₁ k₂ : Fin Tcs) i j,
      ∫ ω, Wproc k₁ ω i * Wproc k₂ ω j ∂P₀ = if k₁ = k₂ then Wcov k₁ i j else 0)
    (hCross : ∀ (k : Fin Tcs) i j, ∫ ω, (X₀ ω i - μ₀ i) * Wproc k ω j ∂P₀ = 0) :
    ccsStochasticObjective P₀ Tcs Q R xMPPI uMPPI
      (fun k ω ↦ stochLinearTrajectory A B (X₀ ω)
        (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun j ↦ Wproc j ω))
        (fun j ↦ Wproc j ω) k)
      (fun k ω ↦ disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun j ↦ Wproc j ω) k) =
      ccsDeterministicObjective A B Tcs Q R xMPPI uMPPI μ₀ Sigma₀ Wcov vBar H K := by
  let Xconc : Ω → Fin (Tcs + 1) × nx → ℝ := fun ω ↦ concatStateVec Tcs
    (stochLinearTrajectory A B (X₀ ω)
      (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun j ↦ Wproc j ω))
      (fun j ↦ Wproc j ω))
  let Uconc : Ω → Fin Tcs × nu → ℝ := fun ω ↦ concatInputVec Tcs
    (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun j ↦ Wproc j ω))
  let μX := closedLoopStateMean A B Tcs μ₀ vBar
  let μU := closedLoopInputMean Tcs vBar
  have hIntX1 : ∀ p, Integrable (fun ω ↦ Xconc ω p - μX p) P₀ := by
    intro p
    have heq : (fun ω ↦ Xconc ω p - μX p) = fun ω ↦
        (∑ i, closedLoopStateInitGain A B Tcs H p i * (X₀ ω i - μ₀ i)) +
          ∑ q : Fin Tcs × nx, closedLoopStateNoiseGain A B Tcs K p q * Wproc q.1 ω q.2 := by
      ext ω
      simp only [Xconc, μX, closedLoopConcatState_eq, closedLoopStateMean_def,
        closedLoopStateInitGain_def, closedLoopStateNoiseGain_def, mulVec, dotProduct,
        concatInputVec_apply, Pi.add_apply, Pi.sub_apply]
      ring
    rw [heq]
    exact (integrable_sum_finset _ fun i _ ↦ (hIntX₀₁ i).const_mul _).add
      (integrable_sum_finset _ fun q _ ↦ (hIntW₁ q.1 q.2).const_mul _)
  have hIntU1 : ∀ p, Integrable (fun ω ↦ Uconc ω p - μU p) P₀ := by
    intro p
    have heq : (fun ω ↦ Uconc ω p - μU p) = fun ω ↦
        (∑ i, feedbackInitGainMatrix Tcs H p i * (X₀ ω i - μ₀ i)) +
          ∑ q : Fin Tcs × nx, feedbackNoiseGainMatrix Tcs K p q * Wproc q.1 ω q.2 := by
      ext ω
      simp only [Uconc, μU, concatInputVec_disturbanceFeedbackControl_eq, closedLoopInputMean_def,
        mulVec, dotProduct, concatInputVec_apply, Pi.add_apply, Pi.sub_apply]
      ring
    rw [heq]
    exact (integrable_sum_finset _ fun i _ ↦ (hIntX₀₁ i).const_mul _).add
      (integrable_sum_finset _ fun q _ ↦ (hIntW₁ q.1 q.2).const_mul _)
  have hIntX2 : ∀ p q, Integrable (fun ω ↦ (Xconc ω p - μX p) * (Xconc ω q - μX q)) P₀ := by
    intro p q
    have heq : (fun ω ↦ (Xconc ω p - μX p) * (Xconc ω q - μX q)) = fun ω ↦
        (∑ i, ∑ j, (closedLoopStateInitGain A B Tcs H p i * closedLoopStateInitGain A B Tcs H q j) *
          ((X₀ ω i - μ₀ i) * (X₀ ω j - μ₀ j))) +
        (∑ i, ∑ r : Fin Tcs × nx,
          (closedLoopStateInitGain A B Tcs H p i * closedLoopStateNoiseGain A B Tcs K q r) *
          ((X₀ ω i - μ₀ i) * Wproc r.1 ω r.2)) +
        (∑ r : Fin Tcs × nx, ∑ j,
          (closedLoopStateNoiseGain A B Tcs K p r * closedLoopStateInitGain A B Tcs H q j) *
          ((X₀ ω j - μ₀ j) * Wproc r.1 ω r.2)) +
        (∑ r₁ : Fin Tcs × nx, ∑ r₂ : Fin Tcs × nx,
          (closedLoopStateNoiseGain A B Tcs K p r₁ * closedLoopStateNoiseGain A B Tcs K q r₂) *
          (Wproc r₁.1 ω r₁.2 * Wproc r₂.1 ω r₂.2)) := by
      ext ω
      have h1 : Xconc ω p - μX p =
          (∑ i, closedLoopStateInitGain A B Tcs H p i * (X₀ ω i - μ₀ i)) +
            ∑ r : Fin Tcs × nx, closedLoopStateNoiseGain A B Tcs K p r * Wproc r.1 ω r.2 := by
        simp only [Xconc, μX, closedLoopConcatState_eq, closedLoopStateMean_def,
          closedLoopStateInitGain_def, closedLoopStateNoiseGain_def, mulVec, dotProduct,
          concatInputVec_apply, Pi.add_apply, Pi.sub_apply]
        ring
      have h2 : Xconc ω q - μX q =
          (∑ j, closedLoopStateInitGain A B Tcs H q j * (X₀ ω j - μ₀ j)) +
            ∑ r : Fin Tcs × nx, closedLoopStateNoiseGain A B Tcs K q r * Wproc r.1 ω r.2 := by
        simp only [Xconc, μX, closedLoopConcatState_eq, closedLoopStateMean_def,
          closedLoopStateInitGain_def, closedLoopStateNoiseGain_def, mulVec, dotProduct,
          concatInputVec_apply, Pi.add_apply, Pi.sub_apply]
        ring
      have hmul : ∀ (a b c d : ℝ), (a + b) * (c + d) = a * c + a * d + b * c + b * d :=
        fun _ _ _ _ ↦ by ring
      rw [h1, h2, hmul]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
        (refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring)
    rw [heq]
    refine (((integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
        (hIntX₀₂ i j).const_mul _).add
      (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun r _ ↦
        (hIntXW r.1 i r.2).const_mul _)).add
      (integrable_sum_finset _ fun r _ ↦ integrable_sum_finset _ fun j _ ↦
        (hIntXW r.1 j r.2).const_mul _)).add
      (integrable_sum_finset _ fun r₁ _ ↦ integrable_sum_finset _ fun r₂ _ ↦
        (hIntWW r₁.1 r₂.1 r₁.2 r₂.2).const_mul _)
  have hIntU2 : ∀ p q, Integrable (fun ω ↦ (Uconc ω p - μU p) * (Uconc ω q - μU q)) P₀ := by
    intro p q
    have heq : (fun ω ↦ (Uconc ω p - μU p) * (Uconc ω q - μU q)) = fun ω ↦
        (∑ i, ∑ j, (feedbackInitGainMatrix Tcs H p i * feedbackInitGainMatrix Tcs H q j) *
          ((X₀ ω i - μ₀ i) * (X₀ ω j - μ₀ j))) +
        (∑ i, ∑ r : Fin Tcs × nx,
          (feedbackInitGainMatrix Tcs H p i * feedbackNoiseGainMatrix Tcs K q r) *
          ((X₀ ω i - μ₀ i) * Wproc r.1 ω r.2)) +
        (∑ r : Fin Tcs × nx, ∑ j,
          (feedbackNoiseGainMatrix Tcs K p r * feedbackInitGainMatrix Tcs H q j) *
          ((X₀ ω j - μ₀ j) * Wproc r.1 ω r.2)) +
        (∑ r₁ : Fin Tcs × nx, ∑ r₂ : Fin Tcs × nx,
          (feedbackNoiseGainMatrix Tcs K p r₁ * feedbackNoiseGainMatrix Tcs K q r₂) *
          (Wproc r₁.1 ω r₁.2 * Wproc r₂.1 ω r₂.2)) := by
      ext ω
      have h1 : Uconc ω p - μU p =
          (∑ i, feedbackInitGainMatrix Tcs H p i * (X₀ ω i - μ₀ i)) +
            ∑ r : Fin Tcs × nx, feedbackNoiseGainMatrix Tcs K p r * Wproc r.1 ω r.2 := by
        simp only [Uconc, μU, concatInputVec_disturbanceFeedbackControl_eq, closedLoopInputMean_def,
          mulVec, dotProduct, concatInputVec_apply, Pi.add_apply, Pi.sub_apply]
        ring
      have h2 : Uconc ω q - μU q =
          (∑ j, feedbackInitGainMatrix Tcs H q j * (X₀ ω j - μ₀ j)) +
            ∑ r : Fin Tcs × nx, feedbackNoiseGainMatrix Tcs K q r * Wproc r.1 ω r.2 := by
        simp only [Uconc, μU, concatInputVec_disturbanceFeedbackControl_eq, closedLoopInputMean_def,
          mulVec, dotProduct, concatInputVec_apply, Pi.add_apply, Pi.sub_apply]
        ring
      have hmul : ∀ (a b c d : ℝ), (a + b) * (c + d) = a * c + a * d + b * c + b * d :=
        fun _ _ _ _ ↦ by ring
      rw [h1, h2, hmul]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
        (refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring)
    rw [heq]
    refine (((integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
        (hIntX₀₂ i j).const_mul _).add
      (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun r _ ↦
        (hIntXW r.1 i r.2).const_mul _)).add
      (integrable_sum_finset _ fun r _ ↦ integrable_sum_finset _ fun j _ ↦
        (hIntXW r.1 j r.2).const_mul _)).add
      (integrable_sum_finset _ fun r₁ _ ↦ integrable_sum_finset _ fun r₂ _ ↦
        (hIntWW r₁.1 r₂.1 r₁.2 r₂.2).const_mul _)
  have hQuadXInt : Integrable
      (fun ω ↦ (Xconc ω - concatStateVec Tcs xMPPI) ⬝ᵥ
        (concatStateCostMatrix Tcs Q *ᵥ (Xconc ω - concatStateVec Tcs xMPPI))) P₀ := by
    simp only [dotProduct, mulVec, Pi.sub_apply]
    simp_rw [Finset.mul_sum]
    refine integrable_sum_finset _ fun p _ ↦ integrable_sum_finset _ fun q _ ↦ ?_
    have heq : (fun ω ↦ (Xconc ω p - concatStateVec Tcs xMPPI p) *
        (concatStateCostMatrix Tcs Q p q * (Xconc ω q - concatStateVec Tcs xMPPI q))) =
        fun ω ↦ concatStateCostMatrix Tcs Q p q * ((Xconc ω p - μX p) * (Xconc ω q - μX q)) +
          (concatStateCostMatrix Tcs Q p q * (μX q - concatStateVec Tcs xMPPI q)) *
            (Xconc ω p - μX p) +
          (concatStateCostMatrix Tcs Q p q * (μX p - concatStateVec Tcs xMPPI p)) *
            (Xconc ω q - μX q) +
          ((μX p - concatStateVec Tcs xMPPI p) *
            (concatStateCostMatrix Tcs Q p q * (μX q - concatStateVec Tcs xMPPI q))) := by
      ext ω; ring
    rw [heq]
    have hsum_eq :
        (((fun ω ↦ concatStateCostMatrix Tcs Q p q * ((Xconc ω p - μX p) * (Xconc ω q - μX q))) +
          (fun ω ↦ (concatStateCostMatrix Tcs Q p q * (μX q - concatStateVec Tcs xMPPI q)) *
            (Xconc ω p - μX p))) +
         ((fun ω ↦ (concatStateCostMatrix Tcs Q p q * (μX p - concatStateVec Tcs xMPPI p)) *
            (Xconc ω q - μX q)) +
          fun _ ↦ (μX p - concatStateVec Tcs xMPPI p) *
            (concatStateCostMatrix Tcs Q p q * (μX q - concatStateVec Tcs xMPPI q)))) =
        fun ω ↦ concatStateCostMatrix Tcs Q p q * ((Xconc ω p - μX p) * (Xconc ω q - μX q)) +
          (concatStateCostMatrix Tcs Q p q * (μX q - concatStateVec Tcs xMPPI q)) *
            (Xconc ω p - μX p) +
          (concatStateCostMatrix Tcs Q p q * (μX p - concatStateVec Tcs xMPPI p)) *
            (Xconc ω q - μX q) +
          ((μX p - concatStateVec Tcs xMPPI p) *
            (concatStateCostMatrix Tcs Q p q * (μX q - concatStateVec Tcs xMPPI q))) := by
      ext ω; simp only [Pi.add_apply]; ring
    rw [← hsum_eq]
    exact (((hIntX2 p q).const_mul _).add ((hIntX1 p).const_mul _)).add
      (((hIntX1 q).const_mul _).add (integrable_const _))
  have hQuadUInt : Integrable
      (fun ω ↦ (Uconc ω - concatInputVec Tcs uMPPI) ⬝ᵥ
        (concatInputCostMatrix Tcs R *ᵥ (Uconc ω - concatInputVec Tcs uMPPI))) P₀ := by
    simp only [dotProduct, mulVec, Pi.sub_apply]
    simp_rw [Finset.mul_sum]
    refine integrable_sum_finset _ fun p _ ↦ integrable_sum_finset _ fun q _ ↦ ?_
    have heq : (fun ω ↦ (Uconc ω p - concatInputVec Tcs uMPPI p) *
        (concatInputCostMatrix Tcs R p q * (Uconc ω q - concatInputVec Tcs uMPPI q))) =
        fun ω ↦ concatInputCostMatrix Tcs R p q * ((Uconc ω p - μU p) * (Uconc ω q - μU q)) +
          (concatInputCostMatrix Tcs R p q * (μU q - concatInputVec Tcs uMPPI q)) *
            (Uconc ω p - μU p) +
          (concatInputCostMatrix Tcs R p q * (μU p - concatInputVec Tcs uMPPI p)) *
            (Uconc ω q - μU q) +
          ((μU p - concatInputVec Tcs uMPPI p) *
            (concatInputCostMatrix Tcs R p q * (μU q - concatInputVec Tcs uMPPI q))) := by
      ext ω; ring
    rw [heq]
    have hsum_eq :
        (((fun ω ↦ concatInputCostMatrix Tcs R p q * ((Uconc ω p - μU p) * (Uconc ω q - μU q))) +
          (fun ω ↦ (concatInputCostMatrix Tcs R p q * (μU q - concatInputVec Tcs uMPPI q)) *
            (Uconc ω p - μU p))) +
         ((fun ω ↦ (concatInputCostMatrix Tcs R p q * (μU p - concatInputVec Tcs uMPPI p)) *
            (Uconc ω q - μU q)) +
          fun _ ↦ (μU p - concatInputVec Tcs uMPPI p) *
            (concatInputCostMatrix Tcs R p q * (μU q - concatInputVec Tcs uMPPI q)))) =
        fun ω ↦ concatInputCostMatrix Tcs R p q * ((Uconc ω p - μU p) * (Uconc ω q - μU q)) +
          (concatInputCostMatrix Tcs R p q * (μU q - concatInputVec Tcs uMPPI q)) *
            (Uconc ω p - μU p) +
          (concatInputCostMatrix Tcs R p q * (μU p - concatInputVec Tcs uMPPI p)) *
            (Uconc ω q - μU q) +
          ((μU p - concatInputVec Tcs uMPPI p) *
            (concatInputCostMatrix Tcs R p q * (μU q - concatInputVec Tcs uMPPI q))) := by
      ext ω; simp only [Pi.add_apply]; ring
    rw [← hsum_eq]
    exact (((hIntU2 p q).const_mul _).add ((hIntU1 p).const_mul _)).add
      (((hIntU1 q).const_mul _).add (integrable_const _))
  rw [ccsStochasticObjective_def]
  simp_rw [← concatQuadForm_eq_sum_stages]
  rw [integral_add hQuadXInt hQuadUInt,
    integral_quadForm_eq_mean_add_trace_cov Xconc μX (concatStateVec Tcs xMPPI)
      (closedLoopStateCov A B Tcs Sigma₀ Wcov H K) (concatStateCostMatrix Tcs Q)
      hIntX1 hIntX2
      (fun p ↦ by
        have hX : Integrable (fun ω ↦ Xconc ω p) P₀ :=
          ((hIntX1 p).add (integrable_const (μX p))).congr
            (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
        have hsub : (fun ω ↦ Xconc ω p - μX p) = fun ω ↦ Xconc ω p - (fun _ ↦ μX p) ω := rfl
        rw [hsub, integral_sub hX (integrable_const (μX p)),
          integral_const, integral_closedLoopConcatState_eq A B Tcs vBar H K μ₀ X₀ Wproc
            hIntX₀₁ hIntW₁ hMeanX₀ hMeanW p]
        simp [μX])
      (fun p q ↦ covMatrix_closedLoopConcatState_eq A B Tcs vBar H K μ₀ Sigma₀ Wcov X₀ Wproc
        hIntX₀₂ hIntWW hIntXW hCovX₀ hCovWW hCross p q),
    integral_quadForm_eq_mean_add_trace_cov Uconc μU (concatInputVec Tcs uMPPI)
      (closedLoopInputCov Tcs Sigma₀ Wcov H K) (concatInputCostMatrix Tcs R)
      hIntU1 hIntU2
      (fun p ↦ by
        have hU : Integrable (fun ω ↦ Uconc ω p) P₀ :=
          ((hIntU1 p).add (integrable_const (μU p))).congr
            (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
        have hsub : (fun ω ↦ Uconc ω p - μU p) = fun ω ↦ Uconc ω p - (fun _ ↦ μU p) ω := rfl
        rw [hsub, integral_sub hU (integrable_const (μU p)),
          integral_const, integral_closedLoopConcatInput_eq Tcs vBar H K μ₀ X₀ Wproc
            hIntX₀₁ hIntW₁ hMeanX₀ hMeanW p]
        simp [μU])
      (fun p q ↦ covMatrix_closedLoopConcatInput_eq Tcs vBar H K μ₀ Sigma₀ Wcov X₀ Wproc
        hIntX₀₂ hIntWW hIntXW hCovX₀ hCovWW hCross p q),
    ccsDeterministicObjective_def]
  dsimp only [μX, μU]
  ring

private lemma posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  rw [hA.1.spectral_theorem]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  let U : Matrix n n ℝ := (hA.1.eigenvectorUnitary : Matrix n n ℝ)
  change 0 ≤ ((U * diagonal hA.1.eigenvalues * star U) * B).trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc B, ← Matrix.mul_assoc B,
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm (star U * (B * U))]
  dsimp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  have hrow : ∑ j, diagonal hA.1.eigenvalues i j * (star U * (B * U)) j i =
      hA.1.eigenvalues i * (star U * (B * U)) i i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hrow]
  refine mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hquad : 0 ≤ (fun j ↦ U j i) ⬝ᵥ (B *ᵥ fun j ↦ U j i) := by
    simpa using hB.dotProduct_mulVec_nonneg (fun j ↦ U j i)
  have heq : (star U * (B * U)) i i = (fun j ↦ U j i) ⬝ᵥ (B *ᵥ fun j ↦ U j i) := by
    simp [Matrix.mul_apply, Matrix.star_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [heq]
  exact hquad

/-- Whenever $Q_\ell \succeq 0$, $R_\ell \succeq 0$, $\Sigma_0 \succeq 0$, and
$\mathbf{W}_\ell \succeq 0$, the deterministic CCS objective `ccsDeterministicObjective` is
everywhere nonnegative. -/
theorem ccsDeterministicObjective_nonneg {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Tcs : ℕ) {Q : ℕ → Matrix nx nx ℝ} (hQ : ∀ ℓ ≤ Tcs, (Q ℓ).PosSemidef)
    {R : ℕ → Matrix nu nu ℝ} (hR : ∀ ℓ < Tcs, (R ℓ).PosSemidef)
    (xMPPI : ℕ → nx → ℝ) (uMPPI : ℕ → nu → ℝ)
    (μ₀ : nx → ℝ) {Sigma₀ : Matrix nx nx ℝ} (hSigma₀ : Sigma₀.PosSemidef)
    {W : ℕ → Matrix nx nx ℝ} (hW : ∀ ℓ < Tcs, (W ℓ).PosSemidef)
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    0 ≤ ccsDeterministicObjective A B Tcs Q R xMPPI uMPPI μ₀ Sigma₀ W vBar H K := by
  rw [ccsDeterministicObjective_def]
  dsimp only
  have hQpsd : (concatStateCostMatrix Tcs Q).PosSemidef :=
    blockDiagMatrix_posSemidef fun ℓ ↦ hQ ℓ (Nat.lt_succ_iff.mp ℓ.isLt)
  have hRpsd : (concatInputCostMatrix Tcs R).PosSemidef :=
    blockDiagMatrix_posSemidef fun ℓ ↦ hR ℓ ℓ.isLt
  have hCovX : (closedLoopStateCov A B Tcs Sigma₀ W H K).PosSemidef :=
    closedLoopStateCov_posSemidef A B Tcs hSigma₀ hW H K
  have hCovU : (closedLoopInputCov Tcs Sigma₀ W H K).PosSemidef :=
    closedLoopInputCov_posSemidef Tcs hSigma₀ hW H K
  have h1 : 0 ≤ (closedLoopStateMean A B Tcs μ₀ vBar - concatStateVec Tcs xMPPI) ⬝ᵥ
      (concatStateCostMatrix Tcs Q *ᵥ
        (closedLoopStateMean A B Tcs μ₀ vBar - concatStateVec Tcs xMPPI)) := by
    simpa using hQpsd.dotProduct_mulVec_nonneg
      (closedLoopStateMean A B Tcs μ₀ vBar - concatStateVec Tcs xMPPI)
  have h2 : 0 ≤ (closedLoopInputMean Tcs vBar - concatInputVec Tcs uMPPI) ⬝ᵥ
      (concatInputCostMatrix Tcs R *ᵥ
        (closedLoopInputMean Tcs vBar - concatInputVec Tcs uMPPI)) := by
    simpa using hRpsd.dotProduct_mulVec_nonneg
      (closedLoopInputMean Tcs vBar - concatInputVec Tcs uMPPI)
  have h3 : 0 ≤ (concatStateCostMatrix Tcs Q * closedLoopStateCov A B Tcs Sigma₀ W H K).trace :=
    posSemidef_trace_mul_nonneg hQpsd hCovX
  have h4 : 0 ≤ (concatInputCostMatrix Tcs R * closedLoopInputCov Tcs Sigma₀ W H K).trace :=
    posSemidef_trace_mul_nonneg hRpsd hCovU
  linarith

end ObjectiveEquivalence

/-! ### Deterministic SOCP Chance Constraint Reformulation and Noise Over-Approximation -/

section SOCPChanceConstraints

/-- Combined closed-loop covariance factor matrix (`\eqref{prob3:constr2}`):
$\bm{\zeta} = \begin{bmatrix} \mathbf{G}_0 + \mathbf{G}_{\bm{u}} \bm{\mathcal{H}} &
\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{u}} \bm{\mathcal{K}} \end{bmatrix} \mathbf{R}$. -/
def ccsZetaMatrix {nx nu γ : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (Rfac : Matrix (nx ⊕ (Fin N × nx)) γ ℝ) :
    Matrix (Fin (N + 1) × nx) γ ℝ :=
  concatColsMatrix (closedLoopStateInitGain A B N H) (closedLoopStateNoiseGain A B N K) * Rfac

/-- Unfolding identity for `ccsZetaMatrix`. -/
lemma ccsZetaMatrix_def {nx nu γ : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (Rfac : Matrix (nx ⊕ (Fin N × nx)) γ ℝ) :
    ccsZetaMatrix A B N H K Rfac =
      concatColsMatrix (closedLoopStateInitGain A B N H) (closedLoopStateNoiseGain A B N K) *
        Rfac :=
  rfl

/-- Factorization identity $\bm{\zeta} \bm{\zeta}^{\mathrm{T}} = \mathrm{var}_{\bm{x}}$ whenever
$\mathbf{R} \mathbf{R}^{\mathrm{T}} = \mathrm{bdiag}(\Sigma_0, \mathbf{W})$
(`main-algorithm.tex:133`). -/
theorem ccsZetaMatrix_mul_transpose_eq_cov {nx nu γ : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype γ]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (Sigma₀ : Matrix nx nx ℝ) (W : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    {Rfac : Matrix (nx ⊕ (Fin N × nx)) γ ℝ}
    (hRfac : Rfac * Rfacᵀ = Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ W k)) :
    ccsZetaMatrix A B N H K Rfac * (ccsZetaMatrix A B N H K Rfac)ᵀ =
      closedLoopStateCov A B N Sigma₀ W H K := by
  let M := concatColsMatrix (closedLoopStateInitGain A B N H) (closedLoopStateNoiseGain A B N K)
  calc
    ccsZetaMatrix A B N H K Rfac * (ccsZetaMatrix A B N H K Rfac)ᵀ
      = (M * Rfac) * (Rfacᵀ * Mᵀ) := by
          rw [ccsZetaMatrix_def, Matrix.transpose_mul]
    _ = M * (Rfac * Rfacᵀ) * Mᵀ := by
          simp only [Matrix.mul_assoc]
    _ = M * Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ W k) * Mᵀ := by
          rw [hRfac]
    _ = closedLoopStateCov A B N Sigma₀ W H K := by
          simp only [M, concatColsMatrix_mul_fromBlocks_mul_transpose, closedLoopStateCov_def]

/-- Exact equivalence
(`\eqref{prob2:constrsafe} \Leftrightarrow \eqref{prob3:constr1}-\eqref{prob3:constr2}`)
between the closed-loop Gaussian half-space chance constraint
$1 - P_{\mathrm{fail}} \le \mathbb{P}[0 \le \langle a, p_\ell \rangle - b]$
and the deterministic second-order cone margin inequality
$\varphi^{-1}(1 - P_{\mathrm{fail}})
\|\bm{\zeta}^{\mathrm{T}} \mathbf{P}_\ell^{\mathrm{T}} a\|_2 \le
\langle a, \mathbf{P}_\ell \mu_{\bm{x}} \rangle - b$. -/
theorem ccs_chanceConstraint_iff_socp {Ω nx nu np γ : Type*} [MeasurableSpace Ω]
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype np] [DecidableEq np] [Fintype γ]
    {P₀ : Measure Ω} (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (posMat : Matrix np nx ℝ) (N : ℕ) (ℓ : Fin (N + 1))
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) {Sigma₀ : Matrix nx nx ℝ} (hSigma₀ : Sigma₀.PosSemidef)
    {Wcov : ℕ → Matrix nx nx ℝ} (hW : ∀ k < N, (Wcov k).PosSemidef)
    (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hJoint : HasLaw
      (fun ω ↦ WithLp.toLp 2
        (Sum.elim (X₀ ω - μ₀) (concatInputVec N (fun k ↦ Wproc k ω))))
      (multivariateGaussian 0
        (Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wcov k))) P₀)
    {Rfac : Matrix (nx ⊕ (Fin N × nx)) γ ℝ}
    (hRfac : Rfac * Rfacᵀ = Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wcov k))
    (a : EuclideanSpace ℝ np) (b : ℝ) {Pfail : ℝ} (hP0 : 0 < Pfail) (hP1 : Pfail ≤ 1 / 2) :
    1 - Pfail ≤ P₀.real
        {ω | 0 ≤ inner ℝ a
          (WithLp.toLp 2 (posMat *ᵥ stochLinearTrajectory A B (X₀ ω)
            (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
            (fun k ↦ Wproc k ω) ℓ)) - b} ↔
      stdNormalQuantile (1 - Pfail) *
          ‖(ccsZetaMatrix A B N H K Rfac)ᵀ.toEuclideanLin
            ((positionBlockSelector N posMat ℓ)ᵀ.toEuclideanLin a)‖ ≤
        inner ℝ a
          (WithLp.toLp 2 (positionBlockSelector N posMat ℓ *ᵥ
            closedLoopStateMean A B N μ₀ vBar)) - b := by
  have hpLaw := hasLaw_closedLoopStagePosition_multivariateGaussian A B posMat N ℓ vBar H K μ₀
    hSigma₀ hW X₀ Wproc hJoint
  have hcov :
      (positionBlockSelector N posMat ℓ * closedLoopStateCov A B N Sigma₀ Wcov H K *
        (positionBlockSelector N posMat ℓ)ᵀ).PosSemidef :=
    posSemidef_mul_mul_transpose (closedLoopStateCov_posSemidef A B N hSigma₀ hW H K)
      (positionBlockSelector N posMat ℓ)
  have hfac :
      (positionBlockSelector N posMat ℓ * ccsZetaMatrix A B N H K Rfac) *
        (positionBlockSelector N posMat ℓ * ccsZetaMatrix A B N H K Rfac)ᵀ =
      positionBlockSelector N posMat ℓ * closedLoopStateCov A B N Sigma₀ Wcov H K *
        (positionBlockSelector N posMat ℓ)ᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (positionBlockSelector N posMat ℓ) (ccsZetaMatrix A B N H K Rfac),
      ccsZetaMatrix_mul_transpose_eq_cov A B N Sigma₀ Wcov H K hRfac]
  rw [gaussian_halfSpace_chanceConstraint_iff hpLaw a b hcov hP0 hP1 hfac]
  have hvec :
      (positionBlockSelector N posMat ℓ * ccsZetaMatrix A B N H K Rfac)ᵀ.toEuclideanLin a =
        (ccsZetaMatrix A B N H K Rfac)ᵀ.toEuclideanLin
          ((positionBlockSelector N posMat ℓ)ᵀ.toEuclideanLin a) := by
    apply WithLp.ofLp_injective
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.transpose_mul,
      Matrix.mulVec_mulVec]
  rw [hvec]

/-- Loewner monotonicity of closed-loop state covariance in the disturbance covariance matrices:
if $\mathbf{W}_k^{\mathrm{real}} \preceq \mathbf{W}_k$ for all $k < N$, then
$\mathrm{var}_{\bm{x}}(\mathbf{W}^{\mathrm{real}}) \preceq \mathrm{var}_{\bm{x}}(\mathbf{W})$. -/
theorem closedLoopStateCov_loewner_mono {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (Sigma₀ : Matrix nx nx ℝ) {Wreal W : ℕ → Matrix nx nx ℝ}
    (hW : ∀ k < N, (W k - Wreal k).PosSemidef)
    (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    (closedLoopStateCov A B N Sigma₀ W H K -
      closedLoopStateCov A B N Sigma₀ Wreal H K).PosSemidef := by
  let G := closedLoopStateNoiseGain A B N K
  have hdiff :
      closedLoopStateCov A B N Sigma₀ W H K - closedLoopStateCov A B N Sigma₀ Wreal H K =
        G * blockDiagMatrix (fun k : Fin N ↦ W k - Wreal k) * Gᵀ := by
    ext p q
    simp only [G, closedLoopStateCov_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, blockDiagMatrix_apply]
    have hsum :
        (∑ x : Fin N × nx, (∑ x_1 : Fin N × nx,
          closedLoopStateNoiseGain A B N K p x_1 *
            if x_1.1 = x.1 then W x_1.1 x_1.2 x.2 else 0) *
          closedLoopStateNoiseGain A B N K q x) -
        (∑ x : Fin N × nx, (∑ x_1 : Fin N × nx,
          closedLoopStateNoiseGain A B N K p x_1 *
            if x_1.1 = x.1 then Wreal x_1.1 x_1.2 x.2 else 0) *
          closedLoopStateNoiseGain A B N K q x) =
        ∑ x : Fin N × nx, (∑ x_1 : Fin N × nx,
          closedLoopStateNoiseGain A B N K p x_1 *
            if x_1.1 = x.1 then (W x_1.1 - Wreal x_1.1) x_1.2 x.2 else 0) *
          closedLoopStateNoiseGain A B N K q x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← sub_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x1 _ ↦ ?_
      by_cases h : x1.1 = x.1
      · simp only [h, ↓reduceIte, Matrix.sub_apply, mul_sub]
      · simp only [h, ↓reduceIte, mul_zero, sub_self]
    rw [add_sub_add_left_eq_sub, hsum]
    simp only [Matrix.sub_apply]
  rw [hdiff]
  exact posSemidef_mul_mul_transpose (blockDiagMatrix_posSemidef fun k ↦ hW k k.isLt) G

/-- Over-approximating the disturbance covariance
($\mathbf{W}_k \succeq \mathbf{W}_k^{\mathrm{real}}$) increases the second-order cone
uncertainty norm $\|\bm{\zeta}^{\mathrm{real}\mathrm{T}} \mathbf{P}_\ell^{\mathrm{T}} a\|_2 \le
\|\bm{\zeta}^{\mathrm{T}} \mathbf{P}_\ell^{\mathrm{T}} a\|_2$
and therefore preserves feasibility of the deterministic SOCP chance constraint
(`main-algorithm.tex:204-208`). -/
theorem ccs_socp_mono_of_noiseCov_overapprox {nx nu np γ₁ γ₂ : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype np] [DecidableEq np]
    [Fintype γ₁] [Fintype γ₂]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (posMat : Matrix np nx ℝ) (N : ℕ) (ℓ : Fin (N + 1))
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) (Sigma₀ : Matrix nx nx ℝ) {Wreal W : ℕ → Matrix nx nx ℝ}
    (hW : ∀ k < N, (W k - Wreal k).PosSemidef)
    {Rreal : Matrix (nx ⊕ (Fin N × nx)) γ₁ ℝ}
    (hRreal : Rreal * Rrealᵀ =
      Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wreal k))
    {R : Matrix (nx ⊕ (Fin N × nx)) γ₂ ℝ}
    (hR : R * Rᵀ = Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ W k))
    (a : EuclideanSpace ℝ np) (b : ℝ) {Pfail : ℝ} (hP0 : 0 < Pfail) (hP1 : Pfail ≤ 1 / 2)
    (hsoc : stdNormalQuantile (1 - Pfail) *
        ‖(ccsZetaMatrix A B N H K R)ᵀ.toEuclideanLin
          ((positionBlockSelector N posMat ℓ)ᵀ.toEuclideanLin a)‖ ≤
      inner ℝ a
        (WithLp.toLp 2 (positionBlockSelector N posMat ℓ *ᵥ
          closedLoopStateMean A B N μ₀ vBar)) - b) :
    stdNormalQuantile (1 - Pfail) *
        ‖(ccsZetaMatrix A B N H K Rreal)ᵀ.toEuclideanLin
          ((positionBlockSelector N posMat ℓ)ᵀ.toEuclideanLin a)‖ ≤
      inner ℝ a
        (WithLp.toLp 2 (positionBlockSelector N posMat ℓ *ᵥ
          closedLoopStateMean A B N μ₀ vBar)) - b := by
  let v : EuclideanSpace ℝ (Fin (N + 1) × nx) :=
    (positionBlockSelector N posMat ℓ)ᵀ.toEuclideanLin a
  have hsq_real :
      ‖(ccsZetaMatrix A B N H K Rreal)ᵀ.toEuclideanLin v‖ ^ 2 =
        inner ℝ v ((closedLoopStateCov A B N Sigma₀ Wreal H K).toEuclideanLin v) :=
    norm_transpose_toEuclideanLin_sq
      (ccsZetaMatrix_mul_transpose_eq_cov A B N Sigma₀ Wreal H K hRreal) v
  have hsq :
      ‖(ccsZetaMatrix A B N H K R)ᵀ.toEuclideanLin v‖ ^ 2 =
        inner ℝ v ((closedLoopStateCov A B N Sigma₀ W H K).toEuclideanLin v) :=
    norm_transpose_toEuclideanLin_sq
      (ccsZetaMatrix_mul_transpose_eq_cov A B N Sigma₀ W H K hR) v
  have hquad_le :
      inner ℝ v ((closedLoopStateCov A B N Sigma₀ Wreal H K).toEuclideanLin v) ≤
        inner ℝ v ((closedLoopStateCov A B N Sigma₀ W H K).toEuclideanLin v) := by
    have hdiff_psd := closedLoopStateCov_loewner_mono A B N Sigma₀ hW H K
    have hnonneg :
        0 ≤ inner ℝ v
          ((closedLoopStateCov A B N Sigma₀ W H K -
            closedLoopStateCov A B N Sigma₀ Wreal H K).toEuclideanLin v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, dotProduct_comm]
      simpa using hdiff_psd.dotProduct_mulVec_nonneg (WithLp.ofLp v)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hnonneg
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, Matrix.sub_mulVec,
      sub_dotProduct] at hnonneg ⊢
    linarith
  have hnorm_le :
      ‖(ccsZetaMatrix A B N H K Rreal)ᵀ.toEuclideanLin v‖ ≤
        ‖(ccsZetaMatrix A B N H K R)ᵀ.toEuclideanLin v‖ := by
    nlinarith [norm_nonneg ((ccsZetaMatrix A B N H K Rreal)ᵀ.toEuclideanLin v),
      norm_nonneg ((ccsZetaMatrix A B N H K R)ᵀ.toEuclideanLin v)]
  exact le_trans
    (mul_le_mul_of_nonneg_left hnorm_le (stdNormalQuantile_one_sub_nonneg hP0 hP1)) hsoc

/-- Under noise covariance over-approximation $\mathbf{W}_k \succeq \mathbf{W}_k^{\mathrm{real}}$
and positive directional Gaussian variance, a CCS policy feasible for the conservative SOCP
constraints guarantees
$\mathbb{P}[p_\ell \in \mathcal{X}_{\mathrm{safe}}] \ge 1 - P_{\mathrm{fail}}$
under the true disturbance distribution (`main-algorithm.tex:204-208`). -/
theorem ccs_safePosition_prob_ge_of_noiseCov_overapprox {Ω nx nu np κ γ₁ γ₂ : Type*}
    [MeasurableSpace Ω] [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype np] [DecidableEq np]
    [Fintype γ₁] [Fintype γ₂]
    {P₀ : Measure Ω} (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (posMat : Matrix np nx ℝ) (N : ℕ) (ℓ : Fin (N + 1))
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) {Sigma₀ : Matrix nx nx ℝ} (hSigma₀ : Sigma₀.PosSemidef)
    {Wreal W : ℕ → Matrix nx nx ℝ} (hWreal : ∀ k < N, (Wreal k).PosSemidef)
    (hW : ∀ k < N, (W k - Wreal k).PosSemidef)
    (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hJoint : HasLaw
      (fun ω ↦ WithLp.toLp 2
        (Sum.elim (X₀ ω - μ₀) (concatInputVec N (fun k ↦ Wproc k ω))))
      (multivariateGaussian 0
        (Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wreal k))) P₀)
    {Rreal : Matrix (nx ⊕ (Fin N × nx)) γ₁ ℝ}
    (hRreal : Rreal * Rrealᵀ =
      Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wreal k))
    {R : Matrix (nx ⊕ (Fin N × nx)) γ₂ ℝ}
    (hR : R * Rᵀ = Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ W k))
    (pRef : ℕ → EuclideanSpace ℝ np) (s : κ → EuclideanSpace ℝ np) (r : κ → ℝ)
    (hpRef : ∀ j, pRef ℓ ≠ s j) (j₀ : κ)
    {Pfail : ℝ} (hP0 : 0 < Pfail) (hP1 : Pfail ≤ 1 / 2)
    (hsoc : stdNormalQuantile (1 - Pfail) *
        ‖(ccsZetaMatrix A B N H K R)ᵀ.toEuclideanLin
          ((positionBlockSelector N posMat ℓ)ᵀ.toEuclideanLin
            (halfSpaceNormal (pRef ℓ) (s j₀)))‖ ≤
      inner ℝ (halfSpaceNormal (pRef ℓ) (s j₀))
        (WithLp.toLp 2 (positionBlockSelector N posMat ℓ *ᵥ
          closedLoopStateMean A B N μ₀ vBar)) - halfSpaceOffset (pRef ℓ) (s j₀) (r j₀))
    (hvar : 0 < inner ℝ (halfSpaceNormal (pRef ℓ) (s j₀))
      ((positionBlockSelector N posMat ℓ * closedLoopStateCov A B N Sigma₀ Wreal H K *
        (positionBlockSelector N posMat ℓ)ᵀ).toEuclideanLin
        (halfSpaceNormal (pRef ℓ) (s j₀)))) :
    1 - Pfail ≤ P₀.real
      {ω | WithLp.toLp 2 (posMat *ᵥ stochLinearTrajectory A B (X₀ ω)
        (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
        (fun k ↦ Wproc k ω) ℓ) ∉ sphericalObstacle (s j₀) (r j₀)} := by
  have hsoc_real := ccs_socp_mono_of_noiseCov_overapprox A B posMat N ℓ vBar H K μ₀ Sigma₀ hW
    hRreal hR (halfSpaceNormal (pRef ℓ) (s j₀)) (halfSpaceOffset (pRef ℓ) (s j₀) (r j₀))
    hP0 hP1 hsoc
  have hchance := (ccs_chanceConstraint_iff_socp A B posMat N ℓ vBar H K μ₀ hSigma₀ hWreal
    X₀ Wproc hJoint hRreal (halfSpaceNormal (pRef ℓ) (s j₀))
    (halfSpaceOffset (pRef ℓ) (s j₀) (r j₀)) hP0 hP1).mpr hsoc_real
  have hpLaw := hasLaw_closedLoopStagePosition_multivariateGaussian A B posMat N ℓ vBar H K μ₀
    hSigma₀ hWreal X₀ Wproc hJoint
  have hcov :
      (positionBlockSelector N posMat ℓ * closedLoopStateCov A B N Sigma₀ Wreal H K *
        (positionBlockSelector N posMat ℓ)ᵀ).PosSemidef :=
    posSemidef_mul_mul_transpose (closedLoopStateCov_posSemidef A B N hSigma₀ hWreal H K)
      (positionBlockSelector N posMat ℓ)
  have havoid := measureReal_safeClosedHalfSpace_le_compl_closedBall_of_pos_var hpLaw hcov
    (hpRef j₀) (r j₀) hvar
  exact le_trans hchance havoid

end SOCPChanceConstraints

/-! ### Algorithm 1: CCS-MPPI Loop State, Covariance Propagation, and Reset Invariants -/

section CCSMPPIAlgorithm

/-- Internal nominal state $\bar{x}_k$ and error covariance $\Sigma_k$ carried across iterations of
Algorithm 1 (`CCSMPPI`). -/
structure CCSMPPIState (nx : Type*) where
  /-- Nominal state $\bar{x}_k$ propagated by the noise-free dynamics. -/
  xNom : nx → ℝ
  /-- Nominal tracking error covariance matrix $\Sigma_k$. -/
  cov : Matrix nx nx ℝ

/-- Initial algorithm state $(\bar{x}_0, \Sigma_0) = (x_0, \mathbf{0})$ (lines 1–2 of
Algorithm 1). -/
def ccsmppiInitState {nx : Type*} (x₀ : nx → ℝ) : CCSMPPIState nx where
  xNom := x₀
  cov := 0

/-- First-stage feedback control law $u_k = \bar{u}_k + L_k (x_k - \bar{x}_k)$ applied to the
real system at step $k$ (lines 6–7 of Algorithm 1). -/
def ccsmppiFirstStageControl {nx nu : Type*} [Fintype nx]
    (uBar : nu → ℝ) (L : Matrix nu nx ℝ) (x xNom : nx → ℝ) : nu → ℝ :=
  uBar + L *ᵥ (x - xNom)

/-- Unfolding identity for `ccsmppiFirstStageControl`. -/
lemma ccsmppiFirstStageControl_def {nx nu : Type*} [Fintype nx]
    (uBar : nu → ℝ) (L : Matrix nu nx ℝ) (x xNom : nx → ℝ) :
    ccsmppiFirstStageControl uBar L x xNom = uBar + L *ᵥ (x - xNom) :=
  rfl

/-- `ccsmppiFirstStageControl` coincides with the initial stage ($k = 0$) of
`disturbanceFeedbackControl` when $\bar{u}_k = \bar{v}_0$, $L_k = H_0$, and $\mu_0 = \bar{x}_k$. -/
theorem ccsmppiFirstStageControl_eq_disturbanceFeedback {nx nu : Type*} [Fintype nx]
    (vBar : ℕ → nu → ℝ) (H K : ℕ → Matrix nu nx ℝ) (x xNom : nx → ℝ) (w : ℕ → nx → ℝ) :
    ccsmppiFirstStageControl (vBar 0) (H 0) x xNom =
      disturbanceFeedbackControl vBar H K xNom x w 0 :=
  rfl

/-- Predictive nominal state update $\bar{x}_{k+1}^{\mathrm{pred}} = A_k \bar{x}_k + B_k \bar{u}_k$
(line 9 of Algorithm 1). -/
def ccsmppiPredNominalState {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (xNom : nx → ℝ) (uBar : nu → ℝ) : nx → ℝ :=
  A *ᵥ xNom + B *ᵥ uBar

/-- Predictive covariance propagation
$\Sigma_{k+1}^{\mathrm{pred}} = (A_k + B_k L_k) \Sigma_k (A_k + B_k L_k)^{\mathrm{T}} +
\mathbf{W}_k$ (line 10 of Algorithm 1). -/
def ccsmppiPredCov {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (W : Matrix nx nx ℝ)
    (Sigmak : Matrix nx nx ℝ) (L : Matrix nu nx ℝ) : Matrix nx nx ℝ :=
  (A + B * L) * Sigmak * (A + B * L)ᵀ + W

/-- Eigenvalue threshold reset predicate $\exists i, \sigma_{\max} < \lambda_i(\Sigma)$
(line 11 of Algorithm 1: $\lambda_{\max}(\Sigma) > \sigma_{\max}$). -/
noncomputable def ccsmppiEigenvalueReset {nx : Type*} [Fintype nx] [DecidableEq nx]
    (SigmaMat : Matrix nx nx ℝ) (hHerm : SigmaMat.IsHermitian) (σMax : ℝ) : Bool :=
  decide (∃ i : nx, σMax < hHerm.eigenvalues i)

/-- One iteration of Algorithm 1 (`CCSMPPI`, lines 9–13): updates $(\bar{x}_k, \Sigma_k)$ via
the predictive nominal dynamics and covariance equation, resetting to $(x_k, \mathbf{0})$ when
`shouldReset = true`. -/
def ccsmppiStep {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (W : Matrix nx nx ℝ)
    (st : CCSMPPIState nx) (xReal : nx → ℝ) (uBar : nu → ℝ) (L : Matrix nu nx ℝ)
    (shouldReset : Bool) : CCSMPPIState nx :=
  if shouldReset then
    { xNom := xReal, cov := 0 }
  else
    { xNom := ccsmppiPredNominalState A B st.xNom uBar,
      cov := ccsmppiPredCov A B W st.cov L }

/-- Multi-step execution of Algorithm 1 (`CCSMPPI`) over $T$ iterations. -/
def ccsmppiRun {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (W : ℕ → Matrix nx nx ℝ)
    (x₀ : nx → ℝ) (xReal : ℕ → nx → ℝ) (uBar : ℕ → nu → ℝ) (L : ℕ → Matrix nu nx ℝ)
    (shouldReset : ℕ → Bool) : ℕ → CCSMPPIState nx
  | 0 => ccsmppiInitState x₀
  | k + 1 => ccsmppiStep (A k) (B k) (W k)
      (ccsmppiRun A B W x₀ xReal uBar L shouldReset k) (xReal k) (uBar k) (L k) (shouldReset k)

/-- Positive semidefiniteness invariant of `ccsmppiStep`: if $\Sigma_k \succeq 0$ and
$\mathbf{W}_k \succeq 0$, then $\Sigma_{k+1} \succeq 0$ in both branches. -/
theorem ccsmppiStep_cov_posSemidef {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {W : Matrix nx nx ℝ} (hW : W.PosSemidef)
    {st : CCSMPPIState nx} (hCov : st.cov.PosSemidef)
    (xReal : nx → ℝ) (uBar : nu → ℝ) (L : Matrix nu nx ℝ) (shouldReset : Bool) :
    (ccsmppiStep A B W st xReal uBar L shouldReset).cov.PosSemidef := by
  unfold ccsmppiStep
  split_ifs
  · exact Matrix.PosSemidef.zero
  · unfold ccsmppiPredCov
    exact (posSemidef_mul_mul_transpose hCov (A + B * L)).add hW

/-- Positive semidefiniteness invariant across any horizon $k$ of `ccsmppiRun`. -/
theorem ccsmppiRun_cov_posSemidef {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    {W : ℕ → Matrix nx nx ℝ} (hW : ∀ k, (W k).PosSemidef)
    (x₀ : nx → ℝ) (xReal : ℕ → nx → ℝ) (uBar : ℕ → nu → ℝ) (L : ℕ → Matrix nu nx ℝ)
    (shouldReset : ℕ → Bool) (k : ℕ) :
    (ccsmppiRun A B W x₀ xReal uBar L shouldReset k).cov.PosSemidef := by
  induction k with
  | zero => exact Matrix.PosSemidef.zero
  | succ m ih => exact ccsmppiStep_cov_posSemidef (A m) (B m) (hW m) ih _ _ _ _

/-- When the reset branch is triggered (`shouldReset = true`), `ccsmppiStep` resets the nominal
state to $x_k$ and the covariance matrix to $\mathbf{0}$ (line 12 of Algorithm 1). -/
@[simp]
theorem ccsmppiStep_cov_reset {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (W : Matrix nx nx ℝ)
    (st : CCSMPPIState nx) (xReal : nx → ℝ) (uBar : nu → ℝ) (L : Matrix nu nx ℝ) :
    ccsmppiStep A B W st xReal uBar L true = { xNom := xReal, cov := 0 } :=
  rfl

/-- Exact closed-loop tracking error recursion when no covariance reset occurs
(`shouldReset = false`):
$x_{k+1} - \bar{x}_{k+1} = (A_k + B_k L_k)(x_k - \bar{x}_k) + w_k$. -/
theorem ccsmppiStep_trackingError_noReset {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (W : Matrix nx nx ℝ) (st : CCSMPPIState nx) (xReal w : nx → ℝ)
    (uBar : nu → ℝ) (L : Matrix nu nx ℝ) :
    (A *ᵥ xReal + B *ᵥ ccsmppiFirstStageControl uBar L xReal st.xNom + w) -
        (ccsmppiStep A B W st xReal uBar L false).xNom =
      (A + B * L) *ᵥ (xReal - st.xNom) + w := by
  simp only [ccsmppiStep, Bool.false_eq_true, ↓reduceIte, ccsmppiPredNominalState,
    ccsmppiFirstStageControl, mulVec_add, add_mulVec, mulVec_mulVec, mulVec_sub]
  abel

/-- One-step tracking error mean and covariance propagation when no reset occurs: if
$\mathbb{E}[x_k - \bar{x}_k] = 0$, $\mathrm{var}(x_k - \bar{x}_k) = \Sigma_k$, and $w_k$ is
zero-mean with covariance $\mathbf{W}_k$ and uncorrelated with $x_k - \bar{x}_k$, then
$\mathbb{E}[x_{k+1} - \bar{x}_{k+1}] = 0$ and
$\mathrm{var}(x_{k+1} - \bar{x}_{k+1}) = \Sigma_{k+1}$ (`main-algorithm.tex:42, 220`). -/
theorem ccsmppiStep_trackingError_moments_noReset {Ω nx nu : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Wcov : Matrix nx nx ℝ)
    (st : CCSMPPIState nx) (uBar : nu → ℝ) (L : Matrix nu nx ℝ)
    (Xreal Wk : Ω → nx → ℝ)
    (hIntE : ∀ i, Integrable (fun ω ↦ Xreal ω i - st.xNom i) P₀)
    (hIntW : ∀ i, Integrable (fun ω ↦ Wk ω i) P₀)
    (hIntEE : ∀ i j, Integrable (fun ω ↦ (Xreal ω i - st.xNom i) * (Xreal ω j - st.xNom j)) P₀)
    (hIntWW : ∀ i j, Integrable (fun ω ↦ Wk ω i * Wk ω j) P₀)
    (hIntEW : ∀ i j, Integrable (fun ω ↦ (Xreal ω i - st.xNom i) * Wk ω j) P₀)
    (hMeanE : ∀ i, ∫ ω, (Xreal ω i - st.xNom i) ∂P₀ = 0)
    (hMeanW : ∀ i, ∫ ω, Wk ω i ∂P₀ = 0)
    (hCovE : ∀ i j, ∫ ω, (Xreal ω i - st.xNom i) * (Xreal ω j - st.xNom j) ∂P₀ = st.cov i j)
    (hCovW : ∀ i j, ∫ ω, Wk ω i * Wk ω j ∂P₀ = Wcov i j)
    (hCross : ∀ i j, ∫ ω, (Xreal ω i - st.xNom i) * Wk ω j ∂P₀ = 0) :
    (∀ i, ∫ ω,
        ((A *ᵥ Xreal ω + B *ᵥ ccsmppiFirstStageControl uBar L (Xreal ω) st.xNom + Wk ω) -
          (ccsmppiStep A B Wcov st (Xreal ω) uBar L false).xNom) i ∂P₀ = 0) ∧
    (∀ i j, ∫ ω,
        ((A *ᵥ Xreal ω + B *ᵥ ccsmppiFirstStageControl uBar L (Xreal ω) st.xNom + Wk ω) -
          (ccsmppiStep A B Wcov st (Xreal ω) uBar L false).xNom) i *
        ((A *ᵥ Xreal ω + B *ᵥ ccsmppiFirstStageControl uBar L (Xreal ω) st.xNom + Wk ω) -
          (ccsmppiStep A B Wcov st (Xreal ω) uBar L false).xNom) j ∂P₀ =
        ccsmppiPredCov A B Wcov st.cov L i j) := by
  classical
  simp_rw [ccsmppiStep_trackingError_noReset]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h1 : Integrable (fun ω ↦ ((A + B * L) *ᵥ (Xreal ω - st.xNom)) i) P₀ := by
      simp only [mulVec, dotProduct]
      exact integrable_sum_finset _ fun a _ ↦ (hIntE a).const_mul _
    simp only [Pi.add_apply]
    rw [integral_add h1 (hIntW i), hMeanW i, add_zero]
    simp only [mulVec, dotProduct, Pi.sub_apply]
    rw [integral_sum_finset _ fun a _ ↦ (hIntE a).const_mul _]
    simp [integral_const_mul, hMeanE]
  · have hcov_eq :
        ccsmppiPredCov A B Wcov st.cov L =
          (A + B * L) * st.cov * (A + B * L)ᵀ +
            (1 : Matrix nx nx ℝ) * Wcov * (1 : Matrix nx nx ℝ)ᵀ := by
      simp [ccsmppiPredCov]
    rw [hcov_eq]
    have hmul1 : ∀ ω, ((A + B * L) *ᵥ (Xreal ω - st.xNom) + Wk ω) =
        ((A + B * L) *ᵥ (Xreal ω - st.xNom) + (1 : Matrix nx nx ℝ) *ᵥ Wk ω) := by
      intro ω; simp
    simp_rw [hmul1]
    exact integrable_outer_affine_pair (A + B * L) (1 : Matrix nx nx ℝ)
      (fun ω ↦ Xreal ω - st.xNom) Wk st.cov Wcov hIntEE hIntWW hIntEW hCovE hCovW hCross i j

end CCSMPPIAlgorithm

end Papers.arxiv_2110_07744
