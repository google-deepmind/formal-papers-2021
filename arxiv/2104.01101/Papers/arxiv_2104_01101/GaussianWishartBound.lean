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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2104_01101.TensorSketchLS

import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Inverse.Basic
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Gaussian–Wishart Inverse-Trace Projection Bounds for Randomized Range Finder

This module establishes the Frobenius-norm orthogonal projection identities and the
Gaussian–Wishart inverse-trace expectation bound supporting Section 5 (``)
of Linjian Ma and Edgar Solomonik, *Fast and Accurate Randomized Algorithms for Low-rank Tensor
Decompositions* (`arXiv:2104.01101v2`), under standard Lean axioms:

1. **Frobenius-norm orthogonal identities (`frobenius_norm_sq_eq_trace_transpose_mul_self`,
   `frobenius_norm_sq_eq_sum_sq_entries`, `frobenius_norm_sq_sub_orth_proj_le`,
   `frobenius_norm_sq_orth_cols_sub`)**: trace and entrywise expansions of `‖M‖_F^2`, contraction
   under orthogonal projections `‖(I - U Uᵀ) M‖_F^2 ≤ ‖M‖_F^2`, and Frobenius Pythagoras for
   mutually orthogonal column bases.
2. **Bilinear Gaussian second moment (`lintegral_frobenius_norm_sq_mul_gaussian_mul`)**: exact
   evaluation `∫⁻ B, ofReal ‖L * B * C‖_F^2 = ofReal (‖L‖_F^2 * ‖C‖_F^2)` for standard normal
   matrices `B`.
3. **Gaussian–Wishart projection bound (`gaussian_wishart_projection_lintegral_le`)**: for a
   column-orthonormal matrix `Q₁ ∈ ℝ^{k₂ × R}` with `R + 2 ≤ k₁` and an i.i.d. centered Gaussian
   matrix `G ∈ ℝ^{k₂ × k₁}` of entrywise variance `1 / k₁`, `(Q₁ᵀ G)(Q₁ᵀ G)ᵀ` is almost surely
   positive definite and
   `∫⁻ ω, ofReal ‖M (I - Q₁ Q₁ᵀ) G(ω) (Q₁ᵀ G(ω))ᵀ ((Q₁ᵀ G(ω))(Q₁ᵀ G(ω))ᵀ)⁻¹‖_F^2 ≤
   ofReal (‖M‖_F^2 * (R / (k₁ - R - 1)))`.
-/

public section

namespace Papers.arxiv_2104_01101

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal NNReal

/-! ### 1. Frobenius-Norm Orthogonal Projection Identities -/

/-- Squared Frobenius norm of a real matrix as `trace (Mᵀ * M)`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul_self {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Squared Frobenius norm of a real matrix as the double sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq_entries {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, Matrix.mul_apply, sq]

/-- Orthogonal projection `(1 - U * Uᵀ)` contracts the Frobenius norm:
`‖(1 - U * Uᵀ) * M‖^2 ≤ ‖M‖^2`. -/
theorem frobenius_norm_sq_sub_orth_proj_le {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols) (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖(1 - U * Uᵀ) * M‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  let P : Matrix (Fin m) (Fin m) ℝ := U * Uᵀ
  have hPt : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hPP : P * P = P := by
    calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hUtU, Matrix.mul_one]
  have hgram : ((1 - P) * M)ᵀ * ((1 - P) * M) = Mᵀ * M - (Uᵀ * M)ᵀ * (Uᵀ * M) := by
    have h1 : (1 - P)ᵀ * (1 - P) = 1 - P := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hPt, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
      simp only [Matrix.one_mul]
      abel
    calc ((1 - P) * M)ᵀ * ((1 - P) * M)
        = Mᵀ * ((1 - P)ᵀ * (1 - P)) * M := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ * (1 - P) * M := by rw [h1]
      _ = Mᵀ * M - Mᵀ * (U * Uᵀ) * M := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = Mᵀ * M - (Uᵀ * M)ᵀ * (Uᵀ * M) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h2 := frobenius_norm_sq_eq_trace_transpose_mul_self (Uᵀ * M)
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self, hgram, Matrix.trace_sub]
  linarith [sq_nonneg ‖Uᵀ * M‖]

/-- Frobenius Pythagorean identity `‖A * V₂ᵀ - C * V₁ᵀ‖^2 = ‖A‖^2 + ‖C‖^2` for mutually
orthogonal orthonormal column blocks `V₁, V₂`. -/
theorem frobenius_norm_sq_orth_cols_sub {m n R q : ℕ}
    {V₁ : Matrix (Fin n) (Fin R) ℝ} (hV₁ : V₁.IsOrthonormalCols)
    {V₂ : Matrix (Fin n) (Fin q) ℝ} (hV₂ : V₂.IsOrthonormalCols)
    (hV₁₂ : V₁ᵀ * V₂ = 0) (A : Matrix (Fin m) (Fin q) ℝ) (C : Matrix (Fin m) (Fin R) ℝ) :
    ‖A * V₂ᵀ - C * V₁ᵀ‖ ^ 2 = ‖A‖ ^ 2 + ‖C‖ ^ 2 := by
  have horth : ⟪A * V₂ᵀ, C * V₁ᵀ⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (V₂ * Aᵀ * (C * V₁ᵀ)).trace
        = (Aᵀ * C * (V₁ᵀ * V₂)).trace := by
          rw [show V₂ * Aᵀ * (C * V₁ᵀ) = V₂ * (Aᵀ * C * V₁ᵀ) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hV₁₂, Matrix.mul_zero, Matrix.trace_zero]
  have hA_norm : ‖A * V₂ᵀ‖ = ‖A‖ := by
    rw [← Matrix.frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      hV₂.frobenius_norm_mul_left_eq, Matrix.frobenius_norm_transpose]
  have hC_norm : ‖C * V₁ᵀ‖ = ‖C‖ := by
    rw [← Matrix.frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      hV₁.frobenius_norm_mul_left_eq, Matrix.frobenius_norm_transpose]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (A * V₂ᵀ) (C * V₁ᵀ), horth, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hA_norm, hC_norm]
  ring

/-! ### 2. Gaussian–Wishart Inverse-Trace Projection Bound -/

/-- Exact Frobenius second moment of `L * B * C` for a standard normal matrix `B`. -/
theorem lintegral_frobenius_norm_sq_mul_gaussian_mul {q s k₁ R : ℕ}
    (L : Matrix (Fin q) (Fin s) ℝ) (C : Matrix (Fin k₁) (Fin R) ℝ) :
    ∫⁻ b : EuclideanSpace ℝ (Fin s × Fin k₁),
      ENNReal.ofReal (‖L * (Matrix.of fun u j ↦ b.ofLp (u, j)) * C‖ ^ 2)
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin s × Fin k₁)) 1) =
      ENNReal.ofReal (‖L‖ ^ 2 * ‖C‖ ^ 2) := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin s × Fin k₁)) 1
  let B (b : EuclideanSpace ℝ (Fin s × Fin k₁)) : Matrix (Fin s) (Fin k₁) ℝ :=
    Matrix.of fun u j ↦ b.ofLp (u, j)
  let x (i : Fin q) (r : Fin R) : EuclideanSpace ℝ (Fin s × Fin k₁) :=
    WithLp.toLp 2 (fun p : Fin s × Fin k₁ ↦ L i p.1 * C p.2 r)
  have hentry : ∀ (b : EuclideanSpace ℝ (Fin s × Fin k₁)) (i : Fin q) (r : Fin R),
      (L * B b * C) i r = ⟪x i r, b⟫_ℝ := fun b i r ↦ by
    rw [Matrix.mul_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [B, x, Matrix.of_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hint_ir : ∀ (i : Fin q) (r : Fin R),
      Integrable (fun b : EuclideanSpace ℝ (Fin s × Fin k₁) ↦ ⟪x i r, b⟫_ℝ ^ 2) ν :=
    fun i r ↦ ((innerSL ℝ (x i r)).comp_memLp' IsGaussian.memLp_two_id).integrable_sq
  have hmean_ir : ∀ (i : Fin q) (r : Fin R),
      (∫ b : EuclideanSpace ℝ (Fin s × Fin k₁), ⟪x i r, b⟫_ℝ ∂ν) = 0 := fun i r ↦ by
    have hcomm := (innerSL ℝ (x i r)).integral_comp_comm (IsGaussian.integrable_id (μ := ν))
    simpa [ν, integral_id_multivariateGaussian] using hcomm
  have hsq_ir : ∀ (i : Fin q) (r : Fin R),
      (∫ b : EuclideanSpace ℝ (Fin s × Fin k₁), ⟪x i r, b⟫_ℝ ^ 2 ∂ν) =
        (∑ u : Fin s, L i u ^ 2) * (∑ j : Fin k₁, C j r ^ 2) := fun i r ↦ by
    have hcov := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin s × Fin k₁)) Matrix.PosDef.one.posSemidef
      (1 : Matrix (Fin s × Fin k₁) (Fin s × Fin k₁) ℝ)
      (1 : Matrix (Fin s × Fin k₁) (Fin s × Fin k₁) ℝ) (x i r) (x i r)
    have h1 : ∀ z : EuclideanSpace ℝ (Fin s × Fin k₁),
        (1 : Matrix (Fin s × Fin k₁) (Fin s × Fin k₁) ℝ).toEuclideanLin z = z := fun z ↦ by
      simp
    simp_rw [h1] at hcov
    have hvar : cov[fun b ↦ ⟪x i r, b⟫_ℝ, fun b ↦ ⟪x i r, b⟫_ℝ; ν] =
        ∫ b, ⟪x i r, b⟫_ℝ ^ 2 ∂ν := by
      rw [covariance_self (by fun_prop), variance_eq_integral (by fun_prop)]
      simp_rw [hmean_ir i r, sub_zero]
    rw [← hvar, hcov]
    simp only [Matrix.one_mul, Matrix.transpose_one, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [x]; ring
  have hfn_eq : (fun b : EuclideanSpace ℝ (Fin s × Fin k₁) ↦ ‖L * B b * C‖ ^ 2) =
      fun b ↦ ∑ i : Fin q, ∑ r : Fin R, ⟪x i r, b⟫_ℝ ^ 2 := by
    ext b
    rw [frobenius_norm_sq_eq_sum_sq_entries]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hentry b i r]
  have hint_all : Integrable (fun b : EuclideanSpace ℝ (Fin s × Fin k₁) ↦ ‖L * B b * C‖ ^ 2) ν := by
    rw [hfn_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun r _ ↦ hint_ir i r
  have hint_val : (∫ b : EuclideanSpace ℝ (Fin s × Fin k₁), ‖L * B b * C‖ ^ 2 ∂ν) =
      ‖L‖ ^ 2 * ‖C‖ ^ 2 := by
    rw [hfn_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun r _ ↦ hint_ir i r]
    have hrow : ∀ i : Fin q,
        (∫ b : EuclideanSpace ℝ (Fin s × Fin k₁), ∑ r : Fin R, ⟪x i r, b⟫_ℝ ^ 2 ∂ν) =
          (∑ u : Fin s, L i u ^ 2) * (∑ r : Fin R, ∑ j : Fin k₁, C j r ^ 2) := fun i ↦ by
      rw [integral_finsetSum _ fun r _ ↦ hint_ir i r]
      simp_rw [hsq_ir i]
      rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.sum_mul,
      frobenius_norm_sq_eq_sum_sq_entries L, frobenius_norm_sq_eq_sum_sq_entries C]
    congr 1
    exact Finset.sum_comm
  rw [← ofReal_integral_eq_lintegral_ofReal hint_all
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hint_val]

private theorem hasLaw_wishartGram_gaussian_pi {R k₁ : ℕ}
    (hRk₁ : R ≤ k₁) :
    HasLaw
      (fun a : EuclideanSpace ℝ (Fin R × Fin k₁) ↦
        TauCeti.Probability.wishartGram
          (fun j : Fin k₁ ↦ WithLp.toLp 2 (fun r : Fin R ↦ a.ofLp (r, j))))
      (TauCeti.Probability.nonsingularWishartMeasure (k₁ : ℝ) 1)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin R × Fin k₁)) 1) := by
  let P_flat := Measure.pi fun _ : Fin R × Fin k₁ ↦ gaussianReal 0 1
  let P_col := Measure.pi fun _ : Fin k₁ ↦
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) 1
  let toCols : (Fin R × Fin k₁ → ℝ) → (Fin k₁ → EuclideanSpace ℝ (Fin R)) :=
    fun w j ↦ WithLp.toLp 2 (fun r ↦ w (r, j))
  have hmp_fiber : MeasurePreserving toCols P_flat P_col := by
    refine TauCeti.measurePreserving_pi_fiberwise Prod.snd
      (fun _ : Fin R × Fin k₁ ↦ gaussianReal 0 1)
      (fun _ : Fin k₁ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) 1)
      (g := fun j (v : {p : Fin R × Fin k₁ // p.2 = j} → ℝ) ↦
        WithLp.toLp 2 (fun r : Fin R ↦ v ⟨(r, j), rfl⟩)) fun j ↦ ?_
    let e_j : Fin R ≃ {p : Fin R × Fin k₁ // p.2 = j} :=
      ⟨fun r ↦ ⟨(r, j), rfl⟩, fun p ↦ p.1.1, fun _ ↦ rfl, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl⟩
    have h1 := (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : {p : Fin R × Fin k₁ // p.2 = j} ↦ gaussianReal 0 1) e_j).symm
    have h2 : MeasurePreserving (WithLp.toLp 2 : (Fin R → ℝ) → EuclideanSpace ℝ (Fin R))
        (Measure.pi fun _ : Fin R ↦ gaussianReal 0 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) 1) := by
      refine ⟨by fun_prop, ?_⟩
      simpa using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin R))).symm
    exact h2.comp h1
  have hwish_meas : Measurable (TauCeti.Probability.wishartGram :
      (Fin k₁ → EuclideanSpace ℝ (Fin R)) →
        selfAdjoint.submodule ℝ (Matrix (Fin R) (Fin R) ℝ)) := by
    have hf : Measurable (fun u : Fin k₁ → EuclideanSpace ℝ (Fin R) ↦
        (TauCeti.Probability.wishartGram u : Matrix (Fin R) (Fin R) ℝ)) := by
      rw [Matrix.measurable_iff]
      intro i₁ i₂
      simp_rw [TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ by fun_prop
    have heq : (TauCeti.Probability.wishartGram :
        (Fin k₁ → EuclideanSpace ℝ (Fin R)) →
          selfAdjoint.submodule ℝ (Matrix (Fin R) (Fin R) ℝ)) =
        fun u ↦ ⟨(TauCeti.Probability.wishartGram u : Matrix (Fin R) (Fin R) ℝ),
          (TauCeti.Probability.wishartGram u).2⟩ := rfl
    rw [heq]
    exact hf.subtype_mk
  have hwish_col : HasLaw (fun u : Fin k₁ → EuclideanSpace ℝ (Fin R) ↦
        TauCeti.Probability.wishartGram u)
      (TauCeti.Probability.nonsingularWishartMeasure (k₁ : ℝ) 1) P_col :=
    TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
      Matrix.PosDef.one hRk₁
      (fun j ↦ (measurePreserving_eval
        (fun _ : Fin k₁ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) 1) j).hasLaw)
      (iIndepFun_pi (μ := fun _ : Fin k₁ ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) 1) (fun _ ↦ aemeasurable_id))
  have hwish_flat : HasLaw (fun w : Fin R × Fin k₁ → ℝ ↦
        TauCeti.Probability.wishartGram (toCols w))
      (TauCeti.Probability.nonsingularWishartMeasure (k₁ : ℝ) 1) P_flat :=
    hwish_col.comp hmp_fiber.hasLaw
  have hmp_lp : MeasurePreserving
      (WithLp.toLp 2 : (Fin R × Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin R × Fin k₁))
      P_flat (multivariateGaussian (0 : EuclideanSpace ℝ (Fin R × Fin k₁)) 1) := by
    refine ⟨by fun_prop, ?_⟩
    simpa [P_flat] using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin R × Fin k₁))).symm
  let colsFn : EuclideanSpace ℝ (Fin R × Fin k₁) → Fin k₁ → EuclideanSpace ℝ (Fin R) :=
    fun a j ↦ WithLp.toLp 2 (fun r : Fin R ↦ a.ofLp (r, j))
  have hcols_meas : Measurable colsFn := by fun_prop
  refine ⟨(hwish_meas.comp hcols_meas).aemeasurable, ?_⟩
  change Measure.map (TauCeti.Probability.wishartGram ∘ colsFn)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin R × Fin k₁)) 1) = _
  rw [← hmp_lp.map_eq, Measure.map_map (hwish_meas.comp hcols_meas) (by fun_prop)]
  exact hwish_flat.map_eq

/-- Gaussian–Wishart inverse-trace expectation bound: for column-orthonormal
`Q₁ : Matrix (Fin k₂) (Fin R) ℝ`, `R + 2 ≤ k₁`, and i.i.d. centered normal
`G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ` of variance `1 / k₁`, `(Q₁ᵀ * G)(Q₁ᵀ * G)ᵀ` is almost
surely positive definite and the Lebesgue expectation of
`‖M * (1 - Q₁ * Q₁ᵀ) * G * (Q₁ᵀ * G)ᵀ * ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ)⁻¹‖ ^ 2` is bounded by
`‖M‖ ^ 2 * (R / (k₁ - R - 1))`. -/
theorem gaussian_wishart_projection_lintegral_le {R k₂ k₁ q : ℕ}
    (hR_k₁ : R + 2 ≤ k₁)
    (M : Matrix (Fin q) (Fin k₂) ℝ)
    {Q₁ : Matrix (Fin k₂) (Fin R) ℝ} (hQ₁ : Q₁.IsOrthonormalCols)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ}
    (hG_meas : ∀ (i : Fin k₂) (j : Fin k₁), Measurable fun ω ↦ G ω i j)
    (hG_indep : iIndepFun (fun p : Fin k₂ × Fin k₁ ↦ fun ω ↦ G ω p.1 p.2) μ)
    (hG_law : ∀ (i : Fin k₂) (j : Fin k₁),
      HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 ⟨1 / (k₁ : ℝ), by positivity⟩) μ) :
    (∀ᵐ ω ∂μ, ((Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ).PosDef) ∧
    ∫⁻ ω, ENNReal.ofReal
      (‖M * (1 - Q₁ * Q₁ᵀ) * G ω * (Q₁ᵀ * G ω)ᵀ * ((Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ)⁻¹‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (‖M‖ ^ 2 * ((R : ℝ) / ((k₁ : ℝ) - (R : ℝ) - 1))) := by
  obtain ⟨Q₂, hQ₂, hQ₁₂, hQ_sum⟩ := Matrix.exists_isOrthonormalCols_compl hQ₁
  have hQ₁tQ₁ : Q₁ᵀ * Q₁ = 1 := Matrix.isOrthonormalCols_iff.mp hQ₁
  have hQ₂tQ₂ : Q₂ᵀ * Q₂ = 1 := Matrix.isOrthonormalCols_iff.mp hQ₂
  have hQ₂₁ : Q₂ᵀ * Q₁ = 0 := by
    rw [← Matrix.transpose_zero, ← hQ₁₂, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hproj_compl : 1 - Q₁ * Q₁ᵀ = Q₂ * Q₂ᵀ := by
    rw [← hQ_sum]; abel
  have hMQ₂_norm : ‖M * Q₂‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    have hsplit : M = (M * Q₂) * Q₂ᵀ - (-(M * Q₁)) * Q₁ᵀ := by
      rw [Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_add, add_comm, hQ_sum, Matrix.mul_one]
    have hpyth := frobenius_norm_sq_orth_cols_sub hQ₁ hQ₂ hQ₁₂ (M * Q₂) (-(M * Q₁))
    rw [← hsplit, norm_neg] at hpyth
    linarith [sq_nonneg ‖M * Q₁‖]
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  let c : ℝ := Real.sqrt (k₁ : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hk₁_pos
  have hc_sq : c ^ 2 = (k₁ : ℝ) := Real.sq_sqrt hk₁_pos.le
  let G_hat : Ω → Matrix (Fin k₂) (Fin k₁) ℝ := fun ω ↦ c • G ω
  have hG_hat_law_entry : ∀ p : Fin k₂ × Fin k₁,
      HasLaw (fun ω ↦ G_hat ω p.1 p.2) (gaussianReal 0 1) μ := fun p ↦ by
    refine ⟨((measurable_const_mul c).comp (hG_meas p.1 p.2)).aemeasurable, ?_⟩
    rw [show (fun ω ↦ G_hat ω p.1 p.2) = (fun x ↦ c * x) ∘ (fun ω ↦ G ω p.1 p.2) by rfl,
      ← Measure.map_map (measurable_const_mul c) (hG_meas p.1 p.2), (hG_law p.1 p.2).map_eq]
    refine (ProbabilityTheory.gaussianReal_map_const_mul c).trans ?_
    congr 1
    · simp
    · refine Subtype.ext ?_
      change c ^ 2 * (1 / (k₁ : ℝ)) = 1
      rw [hc_sq, one_div, mul_inv_cancel₀ hk₁_pos.ne']
  have hG_hat_indep : iIndepFun (fun p : Fin k₂ × Fin k₁ ↦ fun ω ↦ G_hat ω p.1 p.2) μ :=
    hG_indep.comp (fun _ x ↦ c * x) (fun _ ↦ measurable_const_mul c)
  let gVec : Ω → EuclideanSpace ℝ (Fin k₂ × Fin k₁) :=
    fun ω ↦ WithLp.toLp 2 (fun p : Fin k₂ × Fin k₁ ↦ G_hat ω p.1 p.2)
  have hgVec_meas : Measurable gVec := by
    have h1 : Measurable fun ω (p : Fin k₂ × Fin k₁) ↦ G_hat ω p.1 p.2 :=
      measurable_pi_iff.mpr fun p ↦ (hG_meas p.1 p.2).const_mul c
    exact (by fun_prop : Measurable (WithLp.toLp 2 : (Fin k₂ × Fin k₁ → ℝ) →
      EuclideanSpace ℝ (Fin k₂ × Fin k₁))).comp h1
  have hgVec_law : HasLaw gVec
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k₂ × Fin k₁)) 1) μ := by
    have hpi := iIndepFun.hasLaw_pi hG_hat_law_entry hG_hat_indep
    have hlp : HasLaw (WithLp.toLp 2 : (Fin k₂ × Fin k₁ → ℝ) →
          EuclideanSpace ℝ (Fin k₂ × Fin k₁))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k₂ × Fin k₁)) 1)
        (Measure.pi fun _ : Fin k₂ × Fin k₁ ↦ gaussianReal 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      simpa using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin k₂ × Fin k₁))).symm
    exact hlp.comp hpi
  let L_all : Matrix ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)) (Fin k₂ × Fin k₁) ℝ :=
    Matrix.of fun row col ↦
      if col.2 = (match row with | Sum.inl p => p.2 | Sum.inr p => p.2) then
        match row with
        | Sum.inl p => Q₁ col.1 p.1
        | Sum.inr p => Q₂ col.1 p.1
      else 0
  have hL_orth :
      L_all * (1 : Matrix (Fin k₂ × Fin k₁) (Fin k₂ × Fin k₁) ℝ) * L_allᵀ = 1 := by
    rw [Matrix.mul_one]
    ext row₁ row₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply]
    cases row₁ with
    | inl p₁ =>
      cases row₂ with
      | inl p₂ =>
        have hcol : ∀ i : Fin k₂,
            (∑ j : Fin k₁, L_all (Sum.inl p₁) (i, j) * L_all (Sum.inl p₂) (i, j)) =
              if p₁.2 = p₂.2 then Q₁ i p₁.1 * Q₁ i p₂.1 else 0 := fun i ↦ by
          rw [Finset.sum_eq_single p₁.2]
          · simp only [L_all, Matrix.of_apply, ↓reduceIte, mul_ite, mul_zero]
          · intro j _ hj
            simp only [L_all, Matrix.of_apply, ite_eq_right (fun h ↦ absurd h hj), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl fun i _ ↦ hcol i]
        by_cases hj : p₁.2 = p₂.2
        · simp only [hj, ↓reduceIte, Matrix.one_apply, Sum.inl.injEq, Prod.ext_iff, and_true]
          have h := congrFun (congrFun hQ₁tQ₁ p₁.1) p₂.1
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        · simp only [hj, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply, Sum.inl.injEq,
            Prod.ext_iff, and_false]
      | inr p₂ =>
        have hcol : ∀ i : Fin k₂,
            (∑ j : Fin k₁, L_all (Sum.inl p₁) (i, j) * L_all (Sum.inr p₂) (i, j)) =
              if p₁.2 = p₂.2 then Q₁ i p₁.1 * Q₂ i p₂.1 else 0 := fun i ↦ by
          rw [Finset.sum_eq_single p₁.2]
          · simp only [L_all, Matrix.of_apply, ↓reduceIte, mul_ite, mul_zero]
          · intro j _ hj
            simp only [L_all, Matrix.of_apply, ite_eq_right (fun h ↦ absurd h hj), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl fun i _ ↦ hcol i]
        by_cases hj : p₁.2 = p₂.2
        · simp only [hj, ↓reduceIte, Matrix.one_apply, reduceCtorEq]
          have h := congrFun (congrFun hQ₁₂ p₁.1) p₂.1
          simpa [Matrix.mul_apply] using h
        · simp only [hj, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply, reduceCtorEq]
    | inr p₁ =>
      cases row₂ with
      | inl p₂ =>
        have hcol : ∀ i : Fin k₂,
            (∑ j : Fin k₁, L_all (Sum.inr p₁) (i, j) * L_all (Sum.inl p₂) (i, j)) =
              if p₁.2 = p₂.2 then Q₂ i p₁.1 * Q₁ i p₂.1 else 0 := fun i ↦ by
          rw [Finset.sum_eq_single p₁.2]
          · simp only [L_all, Matrix.of_apply, ↓reduceIte, mul_ite, mul_zero]
          · intro j _ hj
            simp only [L_all, Matrix.of_apply, ite_eq_right (fun h ↦ absurd h hj), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl fun i _ ↦ hcol i]
        by_cases hj : p₁.2 = p₂.2
        · simp only [hj, ↓reduceIte, Matrix.one_apply, reduceCtorEq]
          have h := congrFun (congrFun hQ₂₁ p₁.1) p₂.1
          simpa [Matrix.mul_apply] using h
        · simp only [hj, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply, reduceCtorEq]
      | inr p₂ =>
        have hcol : ∀ i : Fin k₂,
            (∑ j : Fin k₁, L_all (Sum.inr p₁) (i, j) * L_all (Sum.inr p₂) (i, j)) =
              if p₁.2 = p₂.2 then Q₂ i p₁.1 * Q₂ i p₂.1 else 0 := fun i ↦ by
          rw [Finset.sum_eq_single p₁.2]
          · simp only [L_all, Matrix.of_apply, ↓reduceIte, mul_ite, mul_zero]
          · intro j _ hj
            simp only [L_all, Matrix.of_apply, ite_eq_right (fun h ↦ absurd h hj), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl fun i _ ↦ hcol i]
        by_cases hj : p₁.2 = p₂.2
        · simp only [hj, ↓reduceIte, Matrix.one_apply, Sum.inr.injEq, Prod.ext_iff, and_true]
          have h := congrFun (congrFun hQ₂tQ₂ p₁.1) p₂.1
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        · simp only [hj, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply, Sum.inr.injEq,
            Prod.ext_iff, and_false]
  let ν_AB := multivariateGaussian
    (0 : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁))) 1
  let ν_A := multivariateGaussian (0 : EuclideanSpace ℝ (Fin R × Fin k₁)) 1
  let ν_B := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁)) 1
  let yVec : Ω → EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)) :=
    fun ω ↦ L_all.toEuclideanLin (gVec ω)
  have hyVec_meas : Measurable yVec :=
    L_all.toEuclideanLin.toContinuousLinearMap.measurable.comp hgVec_meas
  have hyVec_law : HasLaw yVec ν_AB μ := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin k₂ × Fin k₁)) Matrix.PosDef.one.posSemidef L_all 0
    simp only [map_zero, zero_add, hL_orth] at hmap
    refine ⟨hyVec_meas.aemeasurable, ?_⟩
    rw [show yVec = (fun z ↦ L_all.toEuclideanLin z + 0) ∘ gVec by ext ω; simp [yVec],
      ← Measure.map_map (by fun_prop) hgVec_meas, hgVec_law.map_eq, hmap]
  let aVec : Ω → EuclideanSpace ℝ (Fin R × Fin k₁) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd (yVec ω)).1
  let bVec : Ω → EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd (yVec ω)).2
  have haVec_meas : Measurable aVec := by fun_prop
  have hbVec_meas : Measurable bVec := by fun_prop
  have hab_law : HasLaw (fun ω ↦ (aVec ω, bVec ω)) (ν_A.prod ν_B) μ := by
    have hind : IndepFun
        (fun y : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)) ↦
          (EuclideanSpace.sumEquivProd y).1)
        (fun y ↦ (EuclideanSpace.sumEquivProd y).2) ν_AB := by
      rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0
        Matrix.PosDef.one.posSemidef]
      ext p₁ p₂; simp
    have ha_law : HasLaw
        (fun y : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)) ↦
          (EuclideanSpace.sumEquivProd y).1) ν_A ν_AB := by
      refine ⟨by fun_prop, ?_⟩
      have h := TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)))
        Matrix.PosDef.one.posSemidef (Sum.inl : Fin R × Fin k₁ → _)
      have h0 : WithLp.toLp 2 (fun k : Fin R × Fin k₁ ↦
          (0 : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁))).ofLp
            (Sum.inl k)) = (0 : EuclideanSpace ℝ (Fin R × Fin k₁)) := by ext k; simp
      have h1 : (1 : Matrix ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁))
          ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)) ℝ).submatrix Sum.inl Sum.inl = 1 := by
        ext p₁ p₂; simp [Matrix.one_apply]
      rw [h0, h1] at h
      exact h
    have hb_law : HasLaw
        (fun y : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)) ↦
          (EuclideanSpace.sumEquivProd y).2) ν_B ν_AB := by
      refine ⟨by fun_prop, ?_⟩
      have h := TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)))
        Matrix.PosDef.one.posSemidef (Sum.inr : Fin (k₂ - R) × Fin k₁ → _)
      have h0 : WithLp.toLp 2 (fun k : Fin (k₂ - R) × Fin k₁ ↦
          (0 : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁))).ofLp
            (Sum.inr k)) = (0 : EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁)) := by ext k; simp
      have h1 : (1 : Matrix ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁))
          ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)) ℝ).submatrix Sum.inr Sum.inr = 1 := by
        ext p₁ p₂; simp [Matrix.one_apply]
      rw [h0, h1] at h
      exact h
    have hprod : HasLaw
        (fun y : EuclideanSpace ℝ ((Fin R × Fin k₁) ⊕ (Fin (k₂ - R) × Fin k₁)) ↦
          ((EuclideanSpace.sumEquivProd y).1, (EuclideanSpace.sumEquivProd y).2))
        (ν_A.prod ν_B) ν_AB := by
      refine ⟨by fun_prop, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind,
        ha_law.map_eq, hb_law.map_eq]
    exact hprod.comp hyVec_law
  let matA (a : EuclideanSpace ℝ (Fin R × Fin k₁)) : Matrix (Fin R) (Fin k₁) ℝ :=
    Matrix.of fun r j ↦ a.ofLp (r, j)
  let matB (b : EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁)) : Matrix (Fin (k₂ - R)) (Fin k₁) ℝ :=
    Matrix.of fun s j ↦ b.ofLp (s, j)
  have ha_eq : ∀ ω, matA (aVec ω) = Q₁ᵀ * G_hat ω := fun ω ↦ by
    ext r j
    change (L_all.mulVec (fun p : Fin k₂ × Fin k₁ ↦ G_hat ω p.1 p.2)) (Sum.inl (r, j)) =
      (Q₁ᵀ * G_hat ω) r j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, L_all, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hb_eq : ∀ ω, matB (bVec ω) = Q₂ᵀ * G_hat ω := fun ω ↦ by
    ext s j
    change (L_all.mulVec (fun p : Fin k₂ × Fin k₁ ↦ G_hat ω p.1 p.2)) (Sum.inr (s, j)) =
      (Q₂ᵀ * G_hat ω) s j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, L_all, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let W_sym (a : EuclideanSpace ℝ (Fin R × Fin k₁)) :
      selfAdjoint.submodule ℝ (Matrix (Fin R) (Fin R) ℝ) :=
    TauCeti.Probability.wishartGram
      (fun j : Fin k₁ ↦ WithLp.toLp 2 (fun r : Fin R ↦ a.ofLp (r, j)))
  have hW_sym_coe : ∀ a, (W_sym a : Matrix (Fin R) (Fin R) ℝ) = matA a * (matA a)ᵀ := fun a ↦ by
    ext i₁ i₂
    simp_rw [W_sym, TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply]
    simp [matA, Matrix.mul_apply]
  have hW_meas : Measurable W_sym := by
    have hf : Measurable (fun a : EuclideanSpace ℝ (Fin R × Fin k₁) ↦
        (W_sym a : Matrix (Fin R) (Fin R) ℝ)) := by
      rw [Matrix.measurable_iff]
      intro i₁ i₂
      simp_rw [hW_sym_coe, matA, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ by fun_prop
    have heq : W_sym = fun a ↦ ⟨(W_sym a : Matrix (Fin R) (Fin R) ℝ), (W_sym a).2⟩ := rfl
    rw [heq]
    exact hf.subtype_mk
  have hW_law : HasLaw W_sym (TauCeti.Probability.nonsingularWishartMeasure (k₁ : ℝ) 1) ν_A :=
    hasLaw_wishartGram_gaussian_pi (by omega : R ≤ k₁)
  have hpos_A : ∀ᵐ a ∂ν_A, (matA a * (matA a)ᵀ).PosDef := by
    have hae := TauCeti.Probability.ae_posDef_nonsingularWishartMeasure (k₁ : ℝ)
      (1 : Matrix (Fin R) (Fin R) ℝ)
    rw [← hW_law.map_eq, ae_map_iff hW_law.aemeasurable
      (TauCeti.measurableSet_posDefMatrix R)] at hae
    filter_upwards [hae] with a ha
    rwa [← hW_sym_coe a]
  have hpos_G : ∀ᵐ ω ∂μ, ((Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ).PosDef := by
    have ha_law : HasLaw aVec ν_A μ := by
      refine ⟨haVec_meas.aemeasurable, ?_⟩
      rw [show aVec = Prod.fst ∘ (fun ω ↦ (aVec ω, bVec ω)) by rfl,
        ← Measure.map_map measurable_fst (haVec_meas.prodMk hbVec_meas), hab_law.map_eq]
      simp [ν_B]
    have hae : ∀ᵐ ω ∂μ, (matA (aVec ω) * (matA (aVec ω))ᵀ).PosDef := by
      have hae' : ∀ᵐ ω ∂μ, (W_sym (aVec ω) : Matrix (Fin R) (Fin R) ℝ).PosDef := by
        have h1 : ∀ᵐ a ∂ν_A, W_sym a ∈ {A : selfAdjoint.submodule ℝ
            (Matrix (Fin R) (Fin R) ℝ) | (A : Matrix (Fin R) (Fin R) ℝ).PosDef} := by
          filter_upwards [hpos_A] with a ha
          rwa [hW_sym_coe a]
        rw [← ha_law.map_eq, ae_map_iff ha_law.aemeasurable
          (hW_meas (TauCeti.measurableSet_posDefMatrix R))] at h1
        exact h1
      filter_upwards [hae'] with ω hω
      rwa [← hW_sym_coe (aVec ω)]
    filter_upwards [hae] with ω hω
    rw [ha_eq ω] at hω
    have hscale : (Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ =
        (c⁻¹ ^ 2) • ((Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ) := by
      have hG_eq : G ω = c⁻¹ • G_hat ω := by
        simp [G_hat, smul_smul, inv_mul_cancel₀ hc_pos.ne']
      rw [hG_eq, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, sq]
    rw [hscale]
    exact hω.smul (by positivity)
  have hscale_expr : ∀ᵐ ω ∂μ,
      M * (1 - Q₁ * Q₁ᵀ) * G ω * (Q₁ᵀ * G ω)ᵀ * ((Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ)⁻¹ =
        (M * Q₂) * matB (bVec ω) *
          ((matA (aVec ω))ᵀ * (matA (aVec ω) * (matA (aVec ω))ᵀ)⁻¹) := by
    filter_upwards [hpos_G] with ω hω
    have hG_eq : G ω = c⁻¹ • G_hat ω := by
      simp [G_hat, smul_smul, inv_mul_cancel₀ hc_pos.ne']
    have hW_hat_pos : ((Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ).PosDef := by
      have hscale : (Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ =
          (c ^ 2) • ((Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ) := by
        simp [G_hat, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, smul_smul, sq]
      rw [hscale]
      exact hω.smul (by positivity)
    have hinv_smul : ((c⁻¹ ^ 2) • ((Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ))⁻¹ =
        (c ^ 2) • ((Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ)⁻¹ := by
      have hunit : IsUnit ((Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hW_hat_pos.isUnit
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne'), one_smul, Matrix.mul_nonsing_inv _ hunit]
    have hscalar_part :
        M * (1 - Q₁ * Q₁ᵀ) * G ω * (Q₁ᵀ * G ω)ᵀ * ((Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ)⁻¹ =
          M * (1 - Q₁ * Q₁ᵀ) * G_hat ω * (Q₁ᵀ * G_hat ω)ᵀ *
            ((Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ)⁻¹ := by
      have h1 : M * (1 - Q₁ * Q₁ᵀ) * G ω = c⁻¹ • (M * (1 - Q₁ * Q₁ᵀ) * G_hat ω) := by
        rw [hG_eq, Matrix.mul_smul]
      have h2 : (Q₁ᵀ * G ω)ᵀ = c⁻¹ • (Q₁ᵀ * G_hat ω)ᵀ := by
        rw [hG_eq, Matrix.mul_smul, Matrix.transpose_smul]
      have h3 : ((Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ)⁻¹ =
          (c ^ 2) • ((Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ)⁻¹ := by
        have hsc : (Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ =
            (c⁻¹ ^ 2) • ((Q₁ᵀ * G_hat ω) * (Q₁ᵀ * G_hat ω)ᵀ) := by
          rw [hG_eq, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, sq]
        rw [hsc, hinv_smul]
      rw [h3, h1, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, smul_smul,
        show c ^ 2 * c⁻¹ * c⁻¹ = 1 by field_simp [hc_pos.ne'], one_smul]
    rw [hscalar_part, hproj_compl, ← Matrix.mul_assoc M Q₂ Q₂ᵀ,
      Matrix.mul_assoc (M * Q₂) Q₂ᵀ (G_hat ω), ← ha_eq ω, ← hb_eq ω]
    simp only [Matrix.mul_assoc]
  have htr_eq : ∀ᵐ a ∂ν_A,
      ‖(matA a)ᵀ * (matA a * (matA a)ᵀ)⁻¹‖ ^ 2 = (W_sym a : Matrix (Fin R) (Fin R) ℝ)⁻¹.trace := by
    filter_upwards [hpos_A] with a ha
    have hunit : IsUnit (matA a * (matA a)ᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit
    have hsymm : (matA a * (matA a)ᵀ)ᵀ = matA a * (matA a)ᵀ := by
      simp [Matrix.transpose_mul]
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hsymm, Matrix.mul_assoc,
      ← Matrix.mul_assoc (matA a) (matA a)ᵀ, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one,
      hW_sym_coe a]
  have hlint_tr : ∫⁻ a, ENNReal.ofReal ((W_sym a : Matrix (Fin R) (Fin R) ℝ)⁻¹.trace) ∂ν_A =
      ENNReal.ofReal ((R : ℝ) / ((k₁ : ℝ) - (R : ℝ) - 1)) := by
    let μ_W := TauCeti.Probability.nonsingularWishartMeasure (k₁ : ℝ)
      (1 : Matrix (Fin R) (Fin R) ℝ)
    let SymR := selfAdjoint.submodule ℝ (Matrix (Fin R) (Fin R) ℝ)
    have hmeas_tr :
        Measurable fun W : SymR ↦ ENNReal.ofReal ((W : Matrix (Fin R) (Fin R) ℝ)⁻¹.trace) := by
      have h1 : Measurable fun B : SymR ↦ (B : Matrix (Fin R) (Fin R) ℝ).trace :=
        Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
      have htr : Measurable fun W : SymR ↦ (W : Matrix (Fin R) (Fin R) ℝ)⁻¹.trace := by
        simpa [Function.comp_def, TauCeti.coe_symmetricInv] using
          h1.comp TauCeti.measurable_symmetricInv
      exact htr.ennreal_ofReal
    rw [hW_law.lintegral_comp hmeas_tr.aemeasurable]
    have hp2 : 2 ≤ k₁ - R := by omega
    have hk_eq : (R : ℝ) + ((k₁ - R : ℕ) : ℝ) = (k₁ : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : R ≤ k₁)
    have hn : (R : ℝ) + 1 < (R : ℝ) + ((k₁ - R : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((k₁ - R : ℕ) : ℝ) := by exact_mod_cast hp2
      linarith
    let trL : SymR →L[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin R) ℝ ℝ ∘ₗ SymR.subtype).toContinuousLinearMap
    have hint_inv : Integrable (fun W : SymR ↦ (W : Matrix (Fin R) (Fin R) ℝ)⁻¹.trace) μ_W := by
      have h1 := trL.integrable_comp
        (TauCeti.Probability.integrable_id_inverseWishartMeasure Matrix.PosDef.one hn)
      rw [TauCeti.Probability.inverseWishartMeasure_def, inv_one, hk_eq] at h1
      have h2 := (integrable_map_measure trL.continuous.aestronglyMeasurable
        TauCeti.measurable_symmetricInv.aemeasurable).mp h1
      simpa [Function.comp_def, trL, TauCeti.coe_symmetricInv] using h2
    have hnn_inv : 0 ≤ᵐ[μ_W] fun W : SymR ↦ (W : Matrix (Fin R) (Fin R) ℝ)⁻¹.trace := by
      have hae := TauCeti.Probability.ae_posDef_nonsingularWishartMeasure
        ((R : ℝ) + ((k₁ - R : ℕ) : ℝ)) (1 : Matrix (Fin R) (Fin R) ℝ)
      rw [hk_eq] at hae
      filter_upwards [hae] with W hW
      have hinv_pos : ((W : Matrix (Fin R) (Fin R) ℝ)⁻¹).PosDef := by
        have hpos_inv := hW.inv
        simpa using hpos_inv
      exact hinv_pos.posSemidef.trace_nonneg
    have hval := TauCeti.Probability.integral_trace_inv_nonsingularWishartMeasure_one R hp2
    rw [hk_eq] at hval
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv, hval]
    congr 2
    rw [Nat.cast_sub (by omega : R ≤ k₁)]
  refine ⟨hpos_G, ?_⟩
  have hcongr : ∫⁻ ω, ENNReal.ofReal
        (‖M * (1 - Q₁ * Q₁ᵀ) * G ω * (Q₁ᵀ * G ω)ᵀ * ((Q₁ᵀ * G ω) * (Q₁ᵀ * G ω)ᵀ)⁻¹‖ ^ 2) ∂μ =
      ∫⁻ ω, ENNReal.ofReal
        (‖(M * Q₂) * matB (bVec ω) *
          ((matA (aVec ω))ᵀ * (matA (aVec ω) * (matA (aVec ω))ᵀ)⁻¹)‖ ^ 2) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hscale_expr] with ω hω
    rw [hω]
  rw [hcongr]
  have hf_meas : Measurable fun p : EuclideanSpace ℝ (Fin R × Fin k₁) ×
        EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁) ↦
      ENNReal.ofReal (‖(M * Q₂) * matB p.2 *
        ((matA p.1)ᵀ * (matA p.1 * (matA p.1)ᵀ)⁻¹)‖ ^ 2) := by
    have hinv_meas : Measurable fun a : EuclideanSpace ℝ (Fin R × Fin k₁) ↦
        (matA a * (matA a)ᵀ)⁻¹ := by
      have heq : (fun a ↦ (matA a * (matA a)ᵀ)⁻¹) =
          fun a ↦ (TauCeti.symmetricInv (W_sym a) : Matrix (Fin R) (Fin R) ℝ) := by
        ext a i j; rw [← hW_sym_coe a, TauCeti.coe_symmetricInv]
      rw [heq]
      exact continuous_subtype_val.measurable.comp (TauCeti.measurable_symmetricInv.comp hW_meas)
    have hmat_meas : Measurable fun p : EuclideanSpace ℝ (Fin R × Fin k₁) ×
          EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁) ↦
        (M * Q₂) * matB p.2 * ((matA p.1)ᵀ * (matA p.1 * (matA p.1)ᵀ)⁻¹) := by
      rw [Matrix.measurable_iff]
      intro i r
      simp only [Matrix.mul_apply]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      refine Measurable.mul ?_ ?_
      · refine Finset.measurable_sum _ fun u _ ↦ ?_
        have h_b : Measurable (fun p : EuclideanSpace ℝ (Fin R × Fin k₁) ×
            EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁) ↦ p.2.ofLp (u, j)) := by fun_prop
        exact measurable_const.mul h_b
      · refine Finset.measurable_sum _ fun r' _ ↦ ?_
        refine Measurable.mul ?_ ?_
        · have h_a : Measurable (fun p : EuclideanSpace ℝ (Fin R × Fin k₁) ×
              EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁) ↦ p.1.ofLp (r', j)) := by fun_prop
          exact h_a
        · exact ((Matrix.measurable_iff.mp hinv_meas) r' r).comp measurable_fst
    have hnorm_sq : Measurable fun p : EuclideanSpace ℝ (Fin R × Fin k₁) ×
          EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁) ↦
        ‖(M * Q₂) * matB p.2 * ((matA p.1)ᵀ * (matA p.1 * (matA p.1)ᵀ)⁻¹)‖ ^ 2 := by
      simp_rw [frobenius_norm_sq_eq_sum_sq_entries]
      exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦
        ((Matrix.measurable_iff.mp hmat_meas) i r).pow_const 2
    exact hnorm_sq.ennreal_ofReal
  rw [hab_law.lintegral_comp hf_meas.aemeasurable, lintegral_prod _ hf_meas.aemeasurable]
  dsimp only [matB]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin R × Fin k₁),
      (∫⁻ y : EuclideanSpace ℝ (Fin (k₂ - R) × Fin k₁),
        ENNReal.ofReal (‖(M * Q₂) * (Matrix.of fun s j ↦ y.ofLp (s, j)) *
          ((matA x)ᵀ * (matA x * (matA x)ᵀ)⁻¹)‖ ^ 2) ∂ν_B) =
      ENNReal.ofReal (‖M * Q₂‖ ^ 2 * ‖(matA x)ᵀ * (matA x * (matA x)ᵀ)⁻¹‖ ^ 2) := fun x ↦
    lintegral_frobenius_norm_sq_mul_gaussian_mul (M * Q₂) ((matA x)ᵀ * (matA x * (matA x)ᵀ)⁻¹)
  simp_rw [hinner]
  have houter_congr :
      (∫⁻ a, ENNReal.ofReal (‖M * Q₂‖ ^ 2 * ‖(matA a)ᵀ * (matA a * (matA a)ᵀ)⁻¹‖ ^ 2) ∂ν_A) =
        ENNReal.ofReal (‖M * Q₂‖ ^ 2) *
          ∫⁻ a, ENNReal.ofReal ((W_sym a : Matrix (Fin R) (Fin R) ℝ)⁻¹.trace) ∂ν_A := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [htr_eq] with a ha
    rw [ha, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [houter_congr, hlint_tr, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hdiv_nn : 0 ≤ (R : ℝ) / ((k₁ : ℝ) - (R : ℝ) - 1) := by
    have hRk : (R : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast hR_k₁
    exact div_nonneg (Nat.cast_nonneg R) (by linarith)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMQ₂_norm hdiv_nn)

end Papers.arxiv_2104_01101
