module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuebin Zheng, Bingxin Zhou, Junbin Gao, Yu
   Guang Wang, Pietro Lio, Ming Li, Guido Montufar, "How Framelets Enhance Graph Neural
   Networks", arXiv:2102.06986 (v3), https://arxiv.org/abs/2102.06986. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2102_06986.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Matrix, Filter-Bank, and Chebyshev Tensor Graph Framelet Transforms

Appendix C of Zheng, Zhou, Gao, Wang, Liò, Li, and Montúfar, *How Framelets Enhance Graph Neural
Networks* (`arXiv:2102.06986v3`): matrix forms of framelet coefficients, recursive filter-bank
decomposition/synthesis, Chebyshev Laplacian transforms with `ℓ₂` error bounds, and tensor blocks.

## Main declarations
* `Papers.arxiv_2102_06986.lowPassCoeffVec`, `Papers.arxiv_2102_06986.highPassCoeffVec`,
  `Papers.arxiv_2102_06986.lowPassCoeffVec_eq_mulVec`: spectral matrix-vector representations.
* `Papers.arxiv_2102_06986.filterBankReconstruct`,
  `Papers.arxiv_2102_06986.filterBankReconstruct_decomp_eq_self`, and
  `Papers.arxiv_2102_06986.haarFilterBankReconstruct_decomp_eq_self`: filter-bank synthesis.
* `Papers.arxiv_2102_06986.lowPassPolySymbol`, `Papers.arxiv_2102_06986.shiftedChebyshevT`,
  `Papers.arxiv_2102_06986.chebyshevExpansion`, `Papers.arxiv_2102_06986.polyReconstruct`, and
  `Papers.arxiv_2102_06986.transpose_stackedAnalysisMatrix_mulVec`: Chebyshev & tensor operators.

## Source correspondence & errata
* `camera_ready.tex:683-794` (Proposition 2, Theorem 3, Theorem 4, Corollary 5).
* `camera_ready.tex:697-698` (`U α̂(Λ/2) Uᵀ f`) omits conjugation and shifts scale; both
  `Uᴴ`/`conj` and `Uᵀ` forms are proved. `camera_ready.tex:712, 746, 760` print `2^{K+j-1}` for
  `2^{-K+m}`; `camera_ready.tex:716, 721, 769` require integer `K : ℤ`, normalization `hnorm`,
  real-mask conjugation `ha`/`hb`, and shifted scale indices `v_{K-J}, w_{K-j}^r` (`Errata.lean`).
-/

public section
namespace Papers.arxiv_2102_06986
open Finset
open scoped Matrix InnerProductSpace BigOperators ComplexConjugate

/-! ### 1. Matrix Form of Undecimated Framelet Coefficients -/

section CoefficientMatrixForm
variable {V ι : Type*} [Fintype V] [Fintype ι]
  (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)

/-- Low-pass framelet coefficient vector `v_j = {⟨f, φ_{j, p}⟩}_{p ∈ V}` at integer scale `j`. -/
noncomputable def lowPassCoeffVec (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) : V → ℂ :=
  fun p ↦ graphInner f (lowPassFramelet u lam αHat j p)
theorem lowPassCoeffVec_def (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) :
    lowPassCoeffVec u lam αHat j f = fun p ↦ graphInner f (lowPassFramelet u lam αHat j p) := by rfl
@[simp] theorem lowPassCoeffVec_apply (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) (p : V) :
    lowPassCoeffVec u lam αHat j f p = graphInner f (lowPassFramelet u lam αHat j p) := by rfl

/-- High-pass framelet coefficient vector `w_j^r = {⟨f, ψ_{j, p}^r⟩}_{p ∈ V}` at scale `j`. -/
noncomputable def highPassCoeffVec {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) : V → ℂ := fun p ↦ graphInner f (highPassFramelet u lam βHat r j p)
theorem highPassCoeffVec_def {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) : highPassCoeffVec u lam βHat r j f =
      fun p ↦ graphInner f (highPassFramelet u lam βHat r j p) := by rfl
@[simp] theorem highPassCoeffVec_apply {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) (p : V) :
    highPassCoeffVec u lam βHat r j f p = graphInner f (highPassFramelet u lam βHat r j p) := by rfl

private lemma spectralCoeff_eq_mulVec [DecidableEq ι] (ψ : ι → ℂ) (f : EuclideanSpace ℂ V) :
    (fun p : V ↦ ∑ v : V, f v * conj (∑ ℓ : ι, ψ ℓ * conj (u ℓ p) * u ℓ v)) = (eigenvectorMatrix u *
      Matrix.diagonal (fun ℓ ↦ conj (ψ ℓ)) * (eigenvectorMatrix u)ᴴ) *ᵥ (fun v ↦ f v) := by
  ext p; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp_rw [Matrix.mulVec_diagonal]; simp only [Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, eigenvectorMatrix_apply, map_sum, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, RCLike.star_def]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Complex spectral matrix-vector representation of low-pass framelet coefficients. -/
theorem lowPassCoeffVec_eq_mulVec [DecidableEq ι] (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) :
    lowPassCoeffVec u lam αHat j f = (eigenvectorMatrix u * Matrix.diagonal
      (fun ℓ ↦ conj (αHat (lam ℓ / (2 : ℝ) ^ j))) * (eigenvectorMatrix u)ᴴ) *ᵥ fun v ↦ f v := by
  rw [lowPassCoeffVec_def]; simp_rw [graphInner_def, lowPassFramelet_apply]
  exact spectralCoeff_eq_mulVec u (fun ℓ ↦ αHat (lam ℓ / (2 : ℝ) ^ j)) f

/-- Complex spectral matrix-vector representation of high-pass framelet coefficients. -/
theorem highPassCoeffVec_eq_mulVec [DecidableEq ι] {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n)
    (j : ℤ) (f : EuclideanSpace ℂ V) : highPassCoeffVec u lam βHat r j f = (eigenvectorMatrix u *
      Matrix.diagonal (fun ℓ ↦ conj (βHat r (lam ℓ / (2 : ℝ) ^ j))) *
        (eigenvectorMatrix u)ᴴ) *ᵥ fun v ↦ f v := by
  rw [highPassCoeffVec_def]; simp_rw [graphInner_def, highPassFramelet_apply]
  exact spectralCoeff_eq_mulVec u (fun ℓ ↦ βHat r (lam ℓ / (2 : ℝ) ^ j)) f

/-- Real-eigenbasis and real-symbol specialization of `lowPassCoeffVec_eq_mulVec` (`Uᵀ`). -/
theorem lowPassCoeffVec_eq_mulVec_transpose_of_real [DecidableEq ι] (αHat : ℝ → ℂ) (j : ℤ)
    (f : EuclideanSpace ℂ V) (hu : ∀ (ℓ : ι) (v : V), conj (u ℓ v) = u ℓ v)
    (hα : ∀ ℓ : ι, conj (αHat (lam ℓ / (2 : ℝ) ^ j)) = αHat (lam ℓ / (2 : ℝ) ^ j)) :
    lowPassCoeffVec u lam αHat j f = (eigenvectorMatrix u * Matrix.diagonal
      (fun ℓ ↦ αHat (lam ℓ / (2 : ℝ) ^ j)) * (eigenvectorMatrix u)ᵀ) *ᵥ fun v ↦ f v := by
  rw [lowPassCoeffVec_eq_mulVec, show (eigenvectorMatrix u)ᴴ = (eigenvectorMatrix u)ᵀ by
    ext ℓ v; simp [Matrix.conjTranspose_apply, hu ℓ v]]; simp_rw [hα]

/-- Real-eigenbasis and real-symbol specialization of `highPassCoeffVec_eq_mulVec` (`Uᵀ`). -/
theorem highPassCoeffVec_eq_mulVec_transpose_of_real [DecidableEq ι] {n : ℕ}
    (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ) (f : EuclideanSpace ℂ V)
    (hu : ∀ (ℓ : ι) (v : V), conj (u ℓ v) = u ℓ v)
    (hβ : ∀ ℓ : ι, conj (βHat r (lam ℓ / (2 : ℝ) ^ j)) = βHat r (lam ℓ / (2 : ℝ) ^ j)) :
    highPassCoeffVec u lam βHat r j f = (eigenvectorMatrix u * Matrix.diagonal
      (fun ℓ ↦ βHat r (lam ℓ / (2 : ℝ) ^ j)) * (eigenvectorMatrix u)ᵀ) *ᵥ fun v ↦ f v := by
  rw [highPassCoeffVec_eq_mulVec, show (eigenvectorMatrix u)ᴴ = (eigenvectorMatrix u)ᵀ by
    ext ℓ v; simp [Matrix.conjTranspose_apply, hu ℓ v]]; simp_rw [hβ]
end CoefficientMatrixForm

/-! ### 2. Recursive Filter-Bank Decomposition and Exact Reconstruction -/

/-- Iterated two-scale refinement expresses `α̂(2^{-K+m} λ_ℓ)` as `lowPassScaleProd aHat K m`. -/
theorem αHat_dyadic_eq_lowPassScaleProd {ι : Type*} {n : ℕ} {αHat aHat : ℝ → ℂ}
    {βHat bHat : Fin n → ℝ → ℂ} {K : ℤ} {lam : ι → ℝ}
    (href : SatisfiesRefinement αHat βHat aHat bHat)
    (hnorm : ∀ ℓ : ι, αHat ((2 : ℝ) ^ (-K) * lam ℓ) = 1) (m : ℕ) (ℓ : ι) :
    αHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) = lowPassScaleProd aHat K m (lam ℓ) := by
  induction m with
  | zero => simpa using hnorm ℓ
  | succ m ih =>
    rw [show (2 : ℝ) ^ (-K + ((m + 1 : ℕ) : ℤ)) * lam ℓ = 2 * ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) by
      rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring,
      (satisfiesRefinement_iff.mp href).1, ih, lowPassScaleProd_succ]

/-- Iterated two-scale refinement expresses `β̂^{(r)}(2^{-K+m+1} λ_ℓ)` as `highPassScaleSymbol`. -/
theorem βHat_dyadic_eq_highPassScaleSymbol {ι : Type*} {n : ℕ} {αHat aHat : ℝ → ℂ}
    {βHat bHat : Fin n → ℝ → ℂ} {K : ℤ} {lam : ι → ℝ}
    (href : SatisfiesRefinement αHat βHat aHat bHat)
    (hnorm : ∀ ℓ : ι, αHat ((2 : ℝ) ^ (-K) * lam ℓ) = 1) (r : Fin n) (m : ℕ) (ℓ : ι) :
    βHat r ((2 : ℝ) ^ (-K + ((m : ℤ) + 1)) * lam ℓ) =
      highPassScaleSymbol aHat bHat K r m (lam ℓ) := by
  rw [show (2 : ℝ) ^ (-K + ((m : ℤ) + 1)) * lam ℓ = 2 * ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) by
    rw [← add_assoc, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring,
    (satisfiesRefinement_iff.mp href).2 r, αHat_dyadic_eq_lowPassScaleProd href hnorm m ℓ,
    highPassScaleSymbol_def]

private lemma conj_lowPassScaleProd_eq_self (aHat : ℝ → ℂ) (K : ℤ) (ξ : ℝ) :
    ∀ (m : ℕ), (∀ k < m, conj (aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * ξ)) =
      aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * ξ)) →
      conj (lowPassScaleProd aHat K m ξ) = lowPassScaleProd aHat K m ξ
  | 0, _ => by simp
  | m + 1, ha => by rw [lowPassScaleProd_succ, map_mul, ha m (Nat.lt_succ_self m),
      conj_lowPassScaleProd_eq_self aHat K ξ m (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk))]
private lemma norm_sq_lowPassScaleProd_add_sum {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ)
    (K : ℤ) (ξ : ℝ) : ∀ (J : ℕ), (∀ m < J, ‖aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ)‖ ^ 2 +
        ∑ r : Fin n, ‖bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ)‖ ^ 2 = 1) →
      ‖lowPassScaleProd aHat K J ξ‖ ^ 2 +
        ∑ m : Fin J, ∑ r : Fin n, ‖highPassScaleSymbol aHat bHat K r m.1 ξ‖ ^ 2 = 1
  | 0, _ => by simp
  | J + 1, hpou => by
    have ih := norm_sq_lowPassScaleProd_add_sum aHat bHat K ξ J
      fun m hm ↦ hpou m (Nat.lt_succ_of_lt hm)
    rw [Fin.sum_univ_castSucc, lowPassScaleProd_succ, norm_mul, mul_pow]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [show (∑ r : Fin n, ‖highPassScaleSymbol aHat bHat K r J ξ‖ ^ 2) =
      (∑ r : Fin n, ‖bHat r ((2 : ℝ) ^ (-K + (J : ℤ)) * ξ)‖ ^ 2) *
        ‖lowPassScaleProd aHat K J ξ‖ ^ 2 by
      simp_rw [highPassScaleSymbol_def, norm_mul, mul_pow, ← Finset.sum_mul]]
    linear_combination ‖lowPassScaleProd aHat K J ξ‖ ^ 2 * hpou J (Nat.lt_succ_self J) + ih

section SpectralHelpersAndFilterBank
variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
  (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))

private lemma spectral_add (d₁ d₂ : ι → ℂ) :
    eigenvectorMatrix u * Matrix.diagonal d₁ * (eigenvectorMatrix u)ᴴ +
      eigenvectorMatrix u * Matrix.diagonal d₂ * (eigenvectorMatrix u)ᴴ =
      eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ d₁ ℓ + d₂ ℓ) * (eigenvectorMatrix u)ᴴ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
private lemma spectral_sub (d₁ d₂ : ι → ℂ) :
    eigenvectorMatrix u * Matrix.diagonal d₁ * (eigenvectorMatrix u)ᴴ -
      eigenvectorMatrix u * Matrix.diagonal d₂ * (eigenvectorMatrix u)ᴴ =
      eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ d₁ ℓ - d₂ ℓ) * (eigenvectorMatrix u)ᴴ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
private lemma spectral_sum {α : Type*} (s : Finset α) (d : α → ι → ℂ) :
    (∑ x ∈ s, eigenvectorMatrix u * Matrix.diagonal (d x) * (eigenvectorMatrix u)ᴴ) =
      eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ ∑ x ∈ s, d x ℓ) * (eigenvectorMatrix u)ᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, spectral_add]
private lemma mul_spectral_diagonal (d₁ d₂ : ι → ℂ) :
    (eigenvectorMatrix u * Matrix.diagonal d₁ * (eigenvectorMatrix u)ᴴ) *
      (eigenvectorMatrix u * Matrix.diagonal d₂ * (eigenvectorMatrix u)ᴴ) =
      eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ d₁ ℓ * d₂ ℓ) * (eigenvectorMatrix u)ᴴ := by
  calc _ = eigenvectorMatrix u * Matrix.diagonal d₁ *
      ((eigenvectorMatrix u)ᴴ * eigenvectorMatrix u) *
      (Matrix.diagonal d₂ * (eigenvectorMatrix u)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [conjTranspose_eigenvectorMatrix_mul_self, Matrix.mul_one,
        ← Matrix.diagonal_mul_diagonal]; simp only [Matrix.mul_assoc]
private lemma conjTranspose_mul_self_spectral (d : ι → ℂ) :
    (eigenvectorMatrix u * Matrix.diagonal d * (eigenvectorMatrix u)ᴴ)ᴴ *
      (eigenvectorMatrix u * Matrix.diagonal d * (eigenvectorMatrix u)ᴴ) = eigenvectorMatrix u *
      Matrix.diagonal (fun ℓ ↦ ((‖d ℓ‖ ^ 2 : ℝ) : ℂ)) * (eigenvectorMatrix u)ᴴ := by
  have hct : (eigenvectorMatrix u * Matrix.diagonal d * (eigenvectorMatrix u)ᴴ)ᴴ =
      eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ conj (d ℓ)) * (eigenvectorMatrix u)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; rfl
  rw [hct, mul_spectral_diagonal, show (fun ℓ ↦ conj (d ℓ) * d ℓ) =
    fun ℓ ↦ ((‖d ℓ‖ ^ 2 : ℝ) : ℂ) by funext ℓ; rw [mul_comm, Complex.mul_conj']; norm_cast]
private lemma norm_toLp_spectral_mulVec_le (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ ℓ : ι, ‖d ℓ‖ ≤ C) (f : EuclideanSpace ℂ V) :
    ‖WithLp.toLp 2 ((eigenvectorMatrix u * Matrix.diagonal d * (eigenvectorMatrix u)ᴴ) *ᵥ
      fun v ↦ f v)‖ ≤ C * ‖f‖ := by
  let g : EuclideanSpace ℂ V := WithLp.toLp 2
    ((eigenvectorMatrix u * Matrix.diagonal d * (eigenvectorMatrix u)ᴴ) *ᵥ fun v ↦ f v)
  have huh : ∀ (h : EuclideanSpace ℂ V) (ℓ : ι),
      ((eigenvectorMatrix u)ᴴ *ᵥ fun v ↦ h v) ℓ = u.repr h ℓ := fun h ℓ ↦ by
    simp only [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, eigenvectorMatrix_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [RCLike.star_def, mul_comm]
  have hrepr : ∀ ℓ : ι, u.repr g ℓ = d ℓ * u.repr f ℓ := fun ℓ ↦ by
    rw [← huh g ℓ, show ((eigenvectorMatrix u)ᴴ *ᵥ fun v ↦ g v) =
      (Matrix.diagonal d * (eigenvectorMatrix u)ᴴ) *ᵥ fun v ↦ f v by
        change (eigenvectorMatrix u)ᴴ *ᵥ
          ((eigenvectorMatrix u * Matrix.diagonal d * (eigenvectorMatrix u)ᴴ) *ᵥ fun v ↦ f v) = _
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          conjTranspose_eigenvectorMatrix_mul_self, Matrix.one_mul],
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, huh f ℓ]
  refine (sq_le_sq₀ (norm_nonneg g) (mul_nonneg hC (norm_nonneg f))).mp ?_
  rw [← u.repr.norm_map g, ← u.repr.norm_map f, PiLp.norm_sq_eq_of_L2, mul_pow,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; exact Finset.sum_le_sum fun ℓ _ ↦ by
      rw [hrepr ℓ, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd ℓ) 2) (sq_nonneg _)

variable (lam : ι → ℝ)

/-- Recursive low-pass filter-bank decomposition `𝒲_{0, J}^\flat *ᵥ f = v_{K - J}`. -/
theorem filterBankLowPassOp_mulVec_eq_lowPassCoeffVec {n : ℕ} {αHat aHat : ℝ → ℂ}
    {βHat bHat : Fin n → ℝ → ℂ} {K : ℤ} {J : ℕ} (f : EuclideanSpace ℂ V)
    (href : SatisfiesRefinement αHat βHat aHat bHat)
    (hnorm : ∀ ℓ : ι, αHat ((2 : ℝ) ^ (-K) * lam ℓ) = 1) (ha : ∀ m < J, ∀ ℓ : ι,
      conj (aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)) = aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)) :
    filterBankLowPassOp u lam aHat K J *ᵥ (fun v ↦ f v) =
      lowPassCoeffVec u lam αHat (K - (J : ℤ)) f := by
  have hd : (fun ℓ ↦ lowPassScaleProd aHat K J (lam ℓ)) =
      fun ℓ ↦ conj (αHat (lam ℓ / (2 : ℝ) ^ (K - (J : ℤ)))) := funext fun ℓ ↦ by
    rw [show lam ℓ / (2 : ℝ) ^ (K - (J : ℤ)) = (2 : ℝ) ^ (-K + (J : ℤ)) * lam ℓ by
      rw [div_eq_inv_mul, ← zpow_neg]; congr 2; ring,
      αHat_dyadic_eq_lowPassScaleProd href hnorm J ℓ,
      conj_lowPassScaleProd_eq_self aHat K (lam ℓ) J (fun m hm ↦ ha m hm ℓ)]
  rw [lowPassCoeffVec_eq_mulVec, filterBankLowPassOp_def, hd]

/-- Recursive high-pass filter-bank decomposition `𝒲_{r, m+1}^\flat *ᵥ f = w_{K - m - 1}^r`. -/
theorem filterBankHighPassOp_mulVec_eq_highPassCoeffVec {n : ℕ} {αHat aHat : ℝ → ℂ}
    {βHat bHat : Fin n → ℝ → ℂ} {K : ℤ} {J : ℕ} (r : Fin n) (m : Fin J) (f : EuclideanSpace ℂ V)
    (href : SatisfiesRefinement αHat βHat aHat bHat)
    (hnorm : ∀ ℓ : ι, αHat ((2 : ℝ) ^ (-K) * lam ℓ) = 1) (ha : ∀ k < m.1, ∀ ℓ : ι,
      conj (aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * lam ℓ)) = aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * lam ℓ))
    (hb : ∀ ℓ : ι, conj (bHat r ((2 : ℝ) ^ (-K + (m.1 : ℤ)) * lam ℓ)) =
      bHat r ((2 : ℝ) ^ (-K + (m.1 : ℤ)) * lam ℓ)) :
    filterBankHighPassOp u lam aHat bHat K r m *ᵥ (fun v ↦ f v) =
      highPassCoeffVec u lam βHat r (K - (m.1 : ℤ) - 1) f := by
  have hd : (fun ℓ ↦ highPassScaleSymbol aHat bHat K r m.1 (lam ℓ)) =
      fun ℓ ↦ conj (βHat r (lam ℓ / (2 : ℝ) ^ (K - (m.1 : ℤ) - 1))) := funext fun ℓ ↦ by
    rw [show lam ℓ / (2 : ℝ) ^ (K - (m.1 : ℤ) - 1) = (2 : ℝ) ^ (-K + ((m.1 : ℤ) + 1)) * lam ℓ by
      rw [div_eq_inv_mul, ← zpow_neg]; congr 2; ring,
      βHat_dyadic_eq_highPassScaleSymbol href hnorm r m.1 ℓ, highPassScaleSymbol_def, map_mul,
      hb ℓ, conj_lowPassScaleProd_eq_self aHat K (lam ℓ) m.1 (fun k hk ↦ ha k hk ℓ)]
  rw [highPassCoeffVec_eq_mulVec, filterBankHighPassOp_def, hd]

/-- Multi-scale filter-bank synthesis `(𝒲_{0, J}^\flat)ᴴ v₀ + ∑_{m, r} (𝒲_{r, m+1}^\flat)ᴴ w`. -/
noncomputable def filterBankReconstruct {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ)
    (J : ℕ) (v₀ : V → ℂ) (w : Fin J → Fin n → V → ℂ) : V → ℂ :=
  (filterBankLowPassOp u lam aHat K J)ᴴ *ᵥ v₀ +
    ∑ m : Fin J, ∑ r : Fin n, (filterBankHighPassOp u lam aHat bHat K r m)ᴴ *ᵥ w m r
theorem filterBankReconstruct_def {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ) (J : ℕ)
    (v₀ : V → ℂ) (w : Fin J → Fin n → V → ℂ) : filterBankReconstruct u lam aHat bHat K J v₀ w =
      (filterBankLowPassOp u lam aHat K J)ᴴ *ᵥ v₀ +
        ∑ m : Fin J, ∑ r : Fin n, (filterBankHighPassOp u lam aHat bHat K r m)ᴴ *ᵥ w m r := by rfl
@[simp] theorem filterBankReconstruct_apply {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ)
    (J : ℕ) (v₀ : V → ℂ) (w : Fin J → Fin n → V → ℂ) (v : V) :
    filterBankReconstruct u lam aHat bHat K J v₀ w v =
      ((filterBankLowPassOp u lam aHat K J)ᴴ *ᵥ v₀) v +
        ∑ m : Fin J, ∑ r : Fin n, ((filterBankHighPassOp u lam aHat bHat K r m)ᴴ *ᵥ w m r) v := by
  simp [filterBankReconstruct_def]

/-- Partition of unity on dyadic eigenvalues implies filter-bank resolution of the identity. -/
theorem conjTranspose_filterBankLowPassOp_mul_self_add_sum [DecidableEq V] {n : ℕ}
    (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ) (J : ℕ)
    (hpou : ∀ m < J, ∀ ℓ : ι, ‖aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)‖ ^ 2 +
      ∑ r : Fin n, ‖bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)‖ ^ 2 = 1) :
    (filterBankLowPassOp u lam aHat K J)ᴴ * filterBankLowPassOp u lam aHat K J +
      ∑ m : Fin J, ∑ r : Fin n, (filterBankHighPassOp u lam aHat bHat K r m)ᴴ *
        filterBankHighPassOp u lam aHat bHat K r m = 1 := by
  simp_rw [filterBankLowPassOp_def, filterBankHighPassOp_def, conjTranspose_mul_self_spectral,
    spectral_sum, spectral_add]
  have hd : (fun ℓ : ι ↦ ((‖lowPassScaleProd aHat K J (lam ℓ)‖ ^ 2 : ℝ) : ℂ) +
      ∑ x : Fin J, ∑ r : Fin n,
        ((‖highPassScaleSymbol aHat bHat K r x.1 (lam ℓ)‖ ^ 2 : ℝ) : ℂ)) = fun _ ↦ 1 := by
    funext ℓ; simpa using congrArg Complex.ofReal
      (norm_sq_lowPassScaleProd_add_sum aHat bHat K (lam ℓ) J (fun m hm ↦ hpou m hm ℓ))
  rw [hd, Matrix.diagonal_one, Matrix.mul_one, eigenvectorMatrix_mul_conjTranspose_self]

/-- Exact invertibility `f_J = f` of filter-bank decomposition and synthesis. -/
theorem filterBankReconstruct_decomp_eq_self {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ)
    (K : ℤ) (J : ℕ) (f : V → ℂ) (hpou : ∀ m < J, ∀ ℓ : ι,
      ‖aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)‖ ^ 2 +
        ∑ r : Fin n, ‖bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)‖ ^ 2 = 1) :
    filterBankReconstruct u lam aHat bHat K J (filterBankLowPassOp u lam aHat K J *ᵥ f)
      (fun m r ↦ filterBankHighPassOp u lam aHat bHat K r m *ᵥ f) = f := by
  classical
  rw [filterBankReconstruct_def]
  simp_rw [Matrix.mulVec_mulVec, ← Matrix.sum_mulVec, ← Matrix.add_mulVec]
  rw [conjTranspose_filterBankLowPassOp_mul_self_add_sum u lam aHat bHat K J hpou,
    Matrix.one_mulVec]

/-- Unconditional exact reconstruction `f_J = f` for the Haar-type filter bank. -/
theorem haarFilterBankReconstruct_decomp_eq_self (K : ℤ) (J : ℕ) (f : V → ℂ) :
    filterBankReconstruct u lam (fun x ↦ (haarLowFilterSymbol x : ℂ))
      (fun (_ : Fin 1) x ↦ (haarHighFilterSymbol x : ℂ)) K J
      (filterBankLowPassOp u lam (fun x ↦ (haarLowFilterSymbol x : ℂ)) K J *ᵥ f)
      (fun m r ↦ filterBankHighPassOp u lam (fun x ↦ (haarLowFilterSymbol x : ℂ))
        (fun (_ : Fin 1) x ↦ (haarHighFilterSymbol x : ℂ)) K r m *ᵥ f) = f := by
  refine filterBankReconstruct_decomp_eq_self u lam _ _ K J f fun _ _ _ ↦ ?_
  rw [Fin.sum_univ_one]; simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact haarFilterSymbol_partition_of_unity _
end SpectralHelpersAndFilterBank

/-! ### 3. Chebyshev Polynomial Approximation and Spatial Polynomial Framelet Transforms -/

/-- Scalar multi-scale polynomial low-pass symbol `𝒯₀(2^{-K+m-1} ξ) ⋯ 𝒯₀(2^{-K} ξ)`. -/
noncomputable def lowPassPolySymbol (T₀ : Polynomial ℝ) (K : ℤ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | m + 1, ξ => T₀.eval ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * lowPassPolySymbol T₀ K m ξ
@[simp] theorem lowPassPolySymbol_zero (T₀ : Polynomial ℝ) (K : ℤ) (ξ : ℝ) :
    lowPassPolySymbol T₀ K 0 ξ = 1 := by rfl
@[simp] theorem lowPassPolySymbol_succ (T₀ : Polynomial ℝ) (K : ℤ) (m : ℕ) (ξ : ℝ) :
    lowPassPolySymbol T₀ K (m + 1) ξ =
      T₀.eval ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * lowPassPolySymbol T₀ K m ξ := by rfl

/-- Scalar multi-scale polynomial high-pass symbol at scale `j = m + 1`. -/
noncomputable def highPassPolySymbol {n : ℕ} (T₀ : Polynomial ℝ) (T : Fin n → Polynomial ℝ)
    (K : ℤ) (r : Fin n) (m : ℕ) (ξ : ℝ) : ℝ :=
  (T r).eval ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * lowPassPolySymbol T₀ K m ξ
theorem highPassPolySymbol_def {n : ℕ} (T₀ : Polynomial ℝ) (T : Fin n → Polynomial ℝ)
    (K : ℤ) (r : Fin n) (m : ℕ) (ξ : ℝ) : highPassPolySymbol T₀ T K r m ξ =
      (T r).eval ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * lowPassPolySymbol T₀ K m ξ := by rfl
@[simp] theorem highPassPolySymbol_zero {n : ℕ} (T₀ : Polynomial ℝ) (T : Fin n → Polynomial ℝ)
    (K : ℤ) (r : Fin n) (ξ : ℝ) :
    highPassPolySymbol T₀ T K r 0 ξ = (T r).eval ((2 : ℝ) ^ (-K) * ξ) := by
  simp [highPassPolySymbol_def]

private noncomputable def lowPassCompPoly (T₀ : Polynomial ℝ) (K : ℤ) : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => T₀.comp ((2 : ℝ) ^ (-K + (m : ℤ)) • Polynomial.X) * lowPassCompPoly T₀ K m
private lemma eval_lowPassCompPoly (T₀ : Polynomial ℝ) (K : ℤ) :
    ∀ (m : ℕ) (ξ : ℝ), (lowPassCompPoly T₀ K m).eval ξ = lowPassPolySymbol T₀ K m ξ
  | 0, _ => by simp [lowPassCompPoly]
  | m + 1, ξ => by simp [lowPassCompPoly, Polynomial.eval_comp, eval_lowPassCompPoly T₀ K m ξ]

/-- Degree-`k` shifted Chebyshev polynomial `T_k((2 / B) X - 1)` mapping `[0, B]` onto `[-1, 1]`. -/
noncomputable def shiftedChebyshevT (B : ℝ) (k : ℕ) : Polynomial ℝ :=
  (Polynomial.Chebyshev.T ℝ k).comp ((2 / B) • Polynomial.X - 1)
theorem shiftedChebyshevT_def (B : ℝ) (k : ℕ) :
    shiftedChebyshevT B k = (Polynomial.Chebyshev.T ℝ k).comp ((2 / B) • Polynomial.X - 1) := by rfl
@[simp] theorem shiftedChebyshevT_zero (B : ℝ) : shiftedChebyshevT B 0 = 1 := by
  simp [shiftedChebyshevT_def]

/-- Truncated shifted Chebyshev polynomial expansion `∑_{k=0}^t c_k T_k((2 / B) X - 1)`. -/
noncomputable def chebyshevExpansion (B : ℝ) (t : ℕ) (coeff : Fin (t + 1) → ℝ) : Polynomial ℝ :=
  ∑ k : Fin (t + 1), coeff k • shiftedChebyshevT B k.1
theorem chebyshevExpansion_def (B : ℝ) (t : ℕ) (coeff : Fin (t + 1) → ℝ) :
    chebyshevExpansion B t coeff = ∑ k : Fin (t + 1), coeff k • shiftedChebyshevT B k.1 := by rfl
@[simp] theorem eval_chebyshevExpansion (B : ℝ) (t : ℕ) (coeff : Fin (t + 1) → ℝ) (x : ℝ) :
    (chebyshevExpansion B t coeff).eval x =
      ∑ k : Fin (t + 1), coeff k * (Polynomial.Chebyshev.T ℝ k.1).eval ((2 / B) * x - 1) := by
  rw [chebyshevExpansion_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp [shiftedChebyshevT_def, Polynomial.eval_comp]

/-- Uniform shifted-Chebyshev approximation of any continuous real filter on `[0, B]` (`B > 0`). -/
theorem exists_chebyshevExpansion_approx_on_Icc {B : ℝ} (hB : 0 < B) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 B)) {ε : ℝ} (hε : 0 < ε) : ∃ (t : ℕ) (coeff : Fin (t + 1) → ℝ),
      ∀ x ∈ Set.Icc 0 B, |(chebyshevExpansion B t coeff).eval x - g x| < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 B g hg ε hε
  let q : Polynomial ℝ := p.comp (Polynomial.C (B / 2) * Polynomial.X + Polynomial.C (B / 2))
  let t : ℕ := q.natDegree
  have hmem : q ∈ Submodule.span ℝ (Polynomial.Chebyshev.chebyshevTSequence ℝ '' Set.Iic t) := by
    rw [(Polynomial.Chebyshev.chebyshevTSequence ℝ).span_degreeLE fun i _ ↦ by
      simp [Polynomial.Chebyshev.chebyshevTSequence, Polynomial.Chebyshev.leadingCoeff_T]]
    exact Polynomial.mem_degreeLE.mpr Polynomial.degree_le_natDegree
  rw [show Polynomial.Chebyshev.chebyshevTSequence ℝ '' Set.Iic t =
      Set.range (fun k : Fin (t + 1) ↦ Polynomial.Chebyshev.T ℝ (k.1 : ℤ)) by
    ext r; simp only [Set.mem_image, Set.mem_Iic, Set.mem_range,
      Polynomial.Chebyshev.chebyshevTSequence]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩,
      fun ⟨k, h⟩ ↦ ⟨k.1, Nat.le_of_lt_succ k.2, h⟩⟩,
    Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨coeff, hcoeff⟩ := hmem; refine ⟨t, coeff, fun x hx ↦ ?_⟩
  have hq := congrArg (Polynomial.eval ((2 / B) * x - 1)) hcoeff
  rw [← Polynomial.coe_evalRingHom, map_sum] at hq
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul, q,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hq
  rw [eval_chebyshevExpansion, hq, show B / 2 * (2 / B * x - 1) + B / 2 = x by
    field_simp [hB.ne']; ring]; exact hp x hx

private lemma chebyshevExpansion_pad (B : ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (coeff : Fin (t₁ + 1) → ℝ) :
    chebyshevExpansion B t₂
      (fun k ↦ if hk : k.1 ≤ t₁ then coeff ⟨k.1, Nat.lt_succ_of_le hk⟩ else 0) =
      chebyshevExpansion B t₁ coeff := by
  induction t₂, ht using Nat.le_induction with
  | base =>
    rw [chebyshevExpansion_def, chebyshevExpansion_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.lt_succ_iff.mp k.2, ↓reduceDIte]
  | succ m _ ih =>
    rw [chebyshevExpansion_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, show ¬(m + 1 ≤ t₁) by omega, ↓reduceDIte, zero_smul, add_zero,
      Fin.val_castSucc]
    exact ih

/-- Simultaneous uniform shifted-Chebyshev approximation of fixed degree `t` for the Haar filter
symbols on `[0, B]`. -/
theorem exists_chebyshevExpansion_approx_haarFilterSymbols {B : ℝ} (hB : 0 < B) {ε : ℝ}
    (hε : 0 < ε) : ∃ (t : ℕ) (c₀ c₁ : Fin (t + 1) → ℝ),
      (∀ x ∈ Set.Icc 0 B, |(chebyshevExpansion B t c₀).eval x - haarLowFilterSymbol x| < ε) ∧
        ∀ x ∈ Set.Icc 0 B, |(chebyshevExpansion B t c₁).eval x - haarHighFilterSymbol x| < ε := by
  have hlow : Continuous haarLowFilterSymbol := by rw [funext haarLowFilterSymbol_def]; fun_prop
  have hhigh : Continuous haarHighFilterSymbol := by rw [funext haarHighFilterSymbol_def]; fun_prop
  obtain ⟨t₀, c₀, hc₀⟩ := exists_chebyshevExpansion_approx_on_Icc hB hlow.continuousOn hε
  obtain ⟨t₁, c₁, hc₁⟩ := exists_chebyshevExpansion_approx_on_Icc hB hhigh.continuousOn hε
  let t : ℕ := max t₀ t₁
  let c₀' : Fin (t + 1) → ℝ :=
    fun k ↦ if hk : k.1 ≤ t₀ then c₀ ⟨k.1, Nat.lt_succ_of_le hk⟩ else 0
  let c₁' : Fin (t + 1) → ℝ :=
    fun k ↦ if hk : k.1 ≤ t₁ then c₁ ⟨k.1, Nat.lt_succ_of_le hk⟩ else 0
  refine ⟨t, c₀', c₁', ?_, ?_⟩
  · rw [chebyshevExpansion_pad B (le_max_left t₀ t₁) c₀]; exact hc₀
  · rw [chebyshevExpansion_pad B (le_max_right t₀ t₁) c₁]; exact hc₁

/-! ### 4. Spatial Matrix Operators, `ℓ₂` Error Bounds, and Stacked Tensor Transforms -/

private noncomputable def realScaleProd (aHat : ℝ → ℝ) (K : ℤ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | m + 1, ξ => aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * realScaleProd aHat K m ξ
private lemma ofReal_realScaleProd (aHat : ℝ → ℝ) (K : ℤ) :
    ∀ (m : ℕ) (ξ : ℝ), (realScaleProd aHat K m ξ : ℂ) =
      lowPassScaleProd (fun x ↦ (aHat x : ℂ)) K m ξ
  | 0, _ => by simp [realScaleProd]
  | m + 1, ξ => by simp [realScaleProd, ofReal_realScaleProd aHat K m ξ]
private lemma real_prod_perturbation {a t A P ε δ : ℝ}
    (ha : |a| ≤ 1) (ht : |a - t| ≤ ε) (hA : |A| ≤ 1) (hAP : |A - P| ≤ δ) :
    |a * A - t * P| ≤ ε + (1 + ε) * δ := by
  have ht1 : |t| ≤ 1 + ε := by
    have htri := abs_add_le (t - a) a; rw [sub_add_cancel, abs_sub_comm] at htri; linarith
  calc |a * A - t * P| = |(a - t) * A + t * (A - P)| := by ring_nf
    _ ≤ |a - t| * |A| + |t| * |A - P| := by
        simpa [abs_mul] using abs_add_le ((a - t) * A) (t * (A - P))
    _ ≤ ε * 1 + (1 + ε) * δ := add_le_add
        (mul_le_mul ht hA (abs_nonneg _) ((abs_nonneg _).trans ht))
        (mul_le_mul ht1 hAP (abs_nonneg _) ((abs_nonneg _).trans ht1))
    _ = ε + (1 + ε) * δ := by ring
private lemma real_sq_perturbation {x y δ : ℝ} (hx : |x| ≤ 1) (hxy : |x - y| ≤ δ) :
    |x ^ 2 - y ^ 2| ≤ (1 + δ) ^ 2 - 1 := by
  simpa [sq] using (real_prod_perturbation hx hxy hx hxy).trans_eq (by ring)
private lemma pou_abs_le_one {n : ℕ} {a : ℝ} {b : Fin n → ℝ} (h : a ^ 2 + ∑ r, b r ^ 2 = 1) :
    |a| ≤ 1 ∧ ∀ r, |b r| ≤ 1 := by
  have hsum : 0 ≤ ∑ r : Fin n, b r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by nlinarith [sq_abs a, abs_nonneg a], fun r ↦ ?_⟩
  have hr : b r ^ 2 ≤ ∑ r' : Fin n, b r' ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
  nlinarith [sq_nonneg a, sq_abs (b r), abs_nonneg (b r)]
private lemma abs_realScaleProd_le_one (aHat : ℝ → ℝ) (K : ℤ) (ξ : ℝ) :
    ∀ (m : ℕ), (∀ k < m, |aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * ξ)| ≤ 1) → |realScaleProd aHat K m ξ| ≤ 1
  | 0, _ => by simp [realScaleProd]
  | m + 1, ha => by
    rw [realScaleProd, abs_mul]
    nlinarith [ha m (Nat.lt_succ_self m), abs_nonneg (realScaleProd aHat K m ξ),
      abs_realScaleProd_le_one aHat K ξ m (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk))]
private lemma abs_realScaleProd_sub_lowPassPolySymbol_le (aHat : ℝ → ℝ) (T₀ : Polynomial ℝ)
    (K : ℤ) (ξ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (m : ℕ), (∀ k < m, |aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * ξ)| ≤ 1) →
      (∀ k < m, |aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * ξ) -
        T₀.eval ((2 : ℝ) ^ (-K + (k : ℤ)) * ξ)| ≤ ε) →
      |realScaleProd aHat K m ξ - lowPassPolySymbol T₀ K m ξ| ≤ (1 + ε) ^ m - 1
  | 0, _, _ => by simp [realScaleProd]
  | m + 1, ha, herr => by
    rw [realScaleProd, lowPassPolySymbol_succ]
    exact (real_prod_perturbation (ha m (Nat.lt_succ_self m)) (herr m (Nat.lt_succ_self m))
      (abs_realScaleProd_le_one aHat K ξ m (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)))
      (abs_realScaleProd_sub_lowPassPolySymbol_le aHat T₀ K ξ hε m
        (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ herr k (Nat.lt_succ_of_lt hk)))).trans_eq (by ring)
private noncomputable def fbReconDiag {n : ℕ} (aHat : ℝ → ℝ) (bHat : Fin n → ℝ → ℝ)
    (K : ℤ) (J : ℕ) (ξ : ℝ) : ℝ := realScaleProd aHat K J ξ ^ 2 + ∑ m : Fin J, ∑ r : Fin n,
  (bHat r ((2 : ℝ) ^ (-K + (m.1 : ℤ)) * ξ) * realScaleProd aHat K m.1 ξ) ^ 2
private noncomputable def polyReconDiag {n : ℕ} (T₀ : Polynomial ℝ) (T : Fin n → Polynomial ℝ)
    (K : ℤ) (J : ℕ) (ξ : ℝ) : ℝ :=
  lowPassPolySymbol T₀ K J ξ ^ 2 + ∑ m : Fin J, ∑ r : Fin n, highPassPolySymbol T₀ T K r m.1 ξ ^ 2

section SpatialOperatorsAndBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma aeval_lowPassCompPoly (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) (K : ℤ) :
    ∀ m : ℕ, Polynomial.aeval L (lowPassCompPoly T₀ K m) = polyLowPassChain L T₀ K m
  | 0 => by simp [lowPassCompPoly]
  | m + 1 => by simp [lowPassCompPoly, polyLowPassChain_succ, Polynomial.aeval_comp,
      aeval_lowPassCompPoly L T₀ K m]

/-- Spectral decomposition `ℒ = U Λ Uᴴ` of `G.laplacianMatrix`. -/
theorem complexLaplacianMatrix_eq_spectral (G : ElectricalNetwork.ResistorNetwork V) :
    G.laplacianMatrix.map Complex.ofReal =
      eigenvectorMatrix (isHermitian_complexLaplacianMatrix G).eigenvectorBasis *
        Matrix.diagonal
          (fun ℓ ↦ ((isHermitian_complexLaplacianMatrix G).eigenvalues ℓ : ℂ)) *
        (eigenvectorMatrix (isHermitian_complexLaplacianMatrix G).eigenvectorBasis)ᴴ := by
  let hG := isHermitian_complexLaplacianMatrix G
  have hU : (hG.eigenvectorUnitary : Matrix V V ℂ) = eigenvectorMatrix hG.eigenvectorBasis := by
    ext v ℓ; simp
  have hspec := hG.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [hU, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec

private lemma isSymm_aeval {L : Matrix V V ℝ} (hL : L.IsSymm) (Q : Polynomial ℝ) :
    (Polynomial.aeval L Q).IsSymm := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add]; exact ihp.add ihq
  | monomial k a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_pow, hL.eq]

/-- When `L` is symmetric, `polyLowPassOp L T₀ K J` is symmetric. -/
theorem isSymm_polyLowPassOp {L : Matrix V V ℝ} (hL : L.IsSymm) (T₀ : Polynomial ℝ)
    (K : ℤ) (J : ℕ) : (polyLowPassOp L T₀ K J).IsSymm := by
  rw [polyLowPassOp_def, ← aeval_lowPassCompPoly]; exact isSymm_aeval hL _

/-- When `L` is symmetric, `polyHighPassOp L T₀ T K r m` is symmetric. -/
theorem isSymm_polyHighPassOp {L : Matrix V V ℝ} (hL : L.IsSymm) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) {J : ℕ} (r : Fin n) (m : Fin J) :
    (polyHighPassOp L T₀ T K r m).IsSymm := by
  rw [show polyHighPassOp L T₀ T K r m = Polynomial.aeval L
    ((T r).comp ((2 : ℝ) ^ (-K + (m.1 : ℤ)) • Polynomial.X) * lowPassCompPoly T₀ K m.1) by
      simp [polyHighPassOp_def, Polynomial.aeval_comp, aeval_lowPassCompPoly]]
  exact isSymm_aeval hL _

/-- Spatial polynomial framelet synthesis `𝒲_{0, J}ᵀ v₀ + ∑_{m < J} ∑_r 𝒲_{r, m+1}ᵀ w_{m, r}`. -/
noncomputable def polyReconstruct (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (v₀ : V → ℝ)
    (w : Fin J → Fin n → V → ℝ) : V → ℝ := (polyLowPassOp L T₀ K J)ᵀ *ᵥ v₀ +
  ∑ m : Fin J, ∑ r : Fin n, (polyHighPassOp L T₀ T K r m)ᵀ *ᵥ w m r
theorem polyReconstruct_def (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (v₀ : V → ℝ)
    (w : Fin J → Fin n → V → ℝ) : polyReconstruct L T₀ T K J v₀ w =
      (polyLowPassOp L T₀ K J)ᵀ *ᵥ v₀ +
        ∑ m : Fin J, ∑ r : Fin n, (polyHighPassOp L T₀ T K r m)ᵀ *ᵥ w m r := by rfl
@[simp] theorem polyReconstruct_apply (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (v₀ : V → ℝ)
    (w : Fin J → Fin n → V → ℝ) (v : V) : polyReconstruct L T₀ T K J v₀ w v =
      ((polyLowPassOp L T₀ K J)ᵀ *ᵥ v₀) v +
        ∑ m : Fin J, ∑ r : Fin n, ((polyHighPassOp L T₀ T K r m)ᵀ *ᵥ w m r) v := by
  simp [polyReconstruct_def]

section EigenbasisOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ) (L : Matrix V V ℝ)
  (hL : L.map Complex.ofReal =
    eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ (lam ℓ : ℂ)) * (eigenvectorMatrix u)ᴴ)
include hL

private lemma map_ofReal_aeval (Q : Polynomial ℝ) : (Polynomial.aeval L Q).map Complex.ofReal =
    eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ Complex.ofReal (Q.eval (lam ℓ))) *
      (eigenvectorMatrix u)ᴴ := by
  let φ : Matrix V V ℝ →+* Matrix V V ℂ := Complex.ofRealHom.mapMatrix
  change φ (Polynomial.aeval L Q) = _; induction Q using Polynomial.induction_on with
  | C a =>
    rw [show φ (Polynomial.aeval L (Polynomial.C a)) = (a : ℂ) • 1 by
      ext i j; by_cases h : i = j <;> simp [φ, Algebra.algebraMap_eq_smul_one, h]]
    simp only [Polynomial.eval_C]; rw [show Matrix.diagonal (fun _ : ι ↦ (a : ℂ)) = (a : ℂ) • 1 by
      ext ℓ ℓ'; by_cases h : ℓ = ℓ' <;> simp [h],
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, eigenvectorMatrix_mul_conjTranspose_self]
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, spectral_add]; simp_rw [Polynomial.eval_add, Complex.ofReal_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, map_mul, ih,
      show φ L = L.map Complex.ofReal from rfl, hL, mul_spectral_diagonal]; congr 3; funext ℓ; simp

/-- Spectral-to-spatial equivalence for `polyLowPassOp L T₀ K J`. -/
theorem map_ofReal_polyLowPassOp (T₀ : Polynomial ℝ) (K : ℤ) (J : ℕ) :
    (polyLowPassOp L T₀ K J).map Complex.ofReal = eigenvectorMatrix u * Matrix.diagonal
      (fun ℓ ↦ ((lowPassPolySymbol T₀ K J (lam ℓ) : ℝ) : ℂ)) * (eigenvectorMatrix u)ᴴ := by
  rw [polyLowPassOp_def, ← aeval_lowPassCompPoly, map_ofReal_aeval u lam L hL]
  simp_rw [eval_lowPassCompPoly]

/-- Spectral-to-spatial equivalence for `polyHighPassOp L T₀ T K r m`. -/
theorem map_ofReal_polyHighPassOp (T₀ : Polynomial ℝ) {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ)
    {J : ℕ} (r : Fin n) (m : Fin J) : (polyHighPassOp L T₀ T K r m).map Complex.ofReal =
      eigenvectorMatrix u * Matrix.diagonal
        (fun ℓ ↦ ((highPassPolySymbol T₀ T K r m.1 (lam ℓ) : ℝ) : ℂ)) * (eigenvectorMatrix u)ᴴ := by
  rw [show polyHighPassOp L T₀ T K r m = Polynomial.aeval L
    ((T r).comp ((2 : ℝ) ^ (-K + (m.1 : ℤ)) • Polynomial.X) * lowPassCompPoly T₀ K m.1) by
      simp [polyHighPassOp_def, Polynomial.aeval_comp, aeval_lowPassCompPoly],
    map_ofReal_aeval u lam L hL]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_comp, eval_lowPassCompPoly, Polynomial.eval_smul,
    Polynomial.eval_X, smul_eq_mul, ← highPassPolySymbol_def]

/-- Quantitative `ℓ₂` low-pass decomposition error bound `((1 + ε) ^ J - 1) * ‖f‖`. -/
theorem norm_filterBankLowPassOp_sub_polyLowPassOp_le (aHat : ℝ → ℝ) (T₀ : Polynomial ℝ)
    (K : ℤ) (J : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ m < J, ∀ ℓ : ι, |aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)| ≤ 1)
    (herr : ∀ m < J, ∀ ℓ : ι, |aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) -
      T₀.eval ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)| ≤ ε) (f : EuclideanSpace ℂ V) :
    ‖WithLp.toLp 2 (filterBankLowPassOp u lam (fun x ↦ (aHat x : ℂ)) K J *ᵥ (fun v ↦ f v) -
      (polyLowPassOp L T₀ K J).map Complex.ofReal *ᵥ fun v ↦ f v)‖ ≤ ((1 + ε) ^ J - 1) * ‖f‖ := by
  rw [← Matrix.sub_mulVec, filterBankLowPassOp_def, map_ofReal_polyLowPassOp u lam L hL,
    spectral_sub]
  refine norm_toLp_spectral_mulVec_le u _ (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
    (fun ℓ ↦ ?_) f
  rw [← ofReal_realScaleProd, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_realScaleProd_sub_lowPassPolySymbol_le aHat T₀ K (lam ℓ) hε J
    (fun m hm ↦ ha m hm ℓ) (fun m hm ↦ herr m hm ℓ)

/-- Quantitative `ℓ₂` high-pass decomposition error bound `((1 + ε) ^ (m.1 + 1) - 1) * ‖f‖`. -/
theorem norm_filterBankHighPassOp_sub_polyHighPassOp_le {n : ℕ} (aHat : ℝ → ℝ)
    (bHat : Fin n → ℝ → ℝ) (T₀ : Polynomial ℝ) (T : Fin n → Polynomial ℝ) (K : ℤ) {J : ℕ}
    (r : Fin n) (m : Fin J) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ k < m.1, ∀ ℓ : ι, |aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * lam ℓ)| ≤ 1)
    (hb : ∀ ℓ : ι, |bHat r ((2 : ℝ) ^ (-K + (m.1 : ℤ)) * lam ℓ)| ≤ 1)
    (herra : ∀ k < m.1, ∀ ℓ : ι, |aHat ((2 : ℝ) ^ (-K + (k : ℤ)) * lam ℓ) -
      T₀.eval ((2 : ℝ) ^ (-K + (k : ℤ)) * lam ℓ)| ≤ ε)
    (herrb : ∀ ℓ : ι, |bHat r ((2 : ℝ) ^ (-K + (m.1 : ℤ)) * lam ℓ) -
      (T r).eval ((2 : ℝ) ^ (-K + (m.1 : ℤ)) * lam ℓ)| ≤ ε) (f : EuclideanSpace ℂ V) :
    ‖WithLp.toLp 2 (filterBankHighPassOp u lam (fun x ↦ (aHat x : ℂ)) (fun r x ↦ (bHat r x : ℂ))
      K r m *ᵥ (fun v ↦ f v) - (polyHighPassOp L T₀ T K r m).map Complex.ofReal *ᵥ fun v ↦ f v)‖ ≤
      ((1 + ε) ^ (m.1 + 1) - 1) * ‖f‖ := by
  rw [← Matrix.sub_mulVec, filterBankHighPassOp_def, map_ofReal_polyHighPassOp u lam L hL,
    spectral_sub]
  refine norm_toLp_spectral_mulVec_le u _ (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
    (fun ℓ ↦ ?_) f
  rw [highPassScaleSymbol_def, ← ofReal_realScaleProd, ← Complex.ofReal_mul, highPassPolySymbol_def,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (real_prod_perturbation (hb ℓ) (herrb ℓ)
    (abs_realScaleProd_le_one aHat K (lam ℓ) m.1 (fun k hk ↦ ha k hk ℓ))
    (abs_realScaleProd_sub_lowPassPolySymbol_le aHat T₀ K (lam ℓ) hε m.1
      (fun k hk ↦ ha k hk ℓ) (fun k hk ↦ herra k hk ℓ))).trans_eq (by ring)

/-- Quantitative `ℓ₂` error bound between `filterBankReconstruct` and `polyReconstruct`. -/
theorem norm_filterBankReconstruct_sub_polyReconstruct_le {n : ℕ} (aHat : ℝ → ℝ)
    (bHat : Fin n → ℝ → ℝ) (T₀ : Polynomial ℝ) (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ m < J, ∀ ℓ : ι, |aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)| ≤ 1)
    (hb : ∀ m < J, ∀ (r : Fin n) (ℓ : ι), |bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)| ≤ 1)
    (herra : ∀ m < J, ∀ ℓ : ι, |aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) -
      T₀.eval ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)| ≤ ε)
    (herrb : ∀ m < J, ∀ (r : Fin n) (ℓ : ι), |bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) -
      (T r).eval ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)| ≤ ε) (f : EuclideanSpace ℝ V) : ‖WithLp.toLp 2
      (filterBankReconstruct u lam (fun x ↦ (aHat x : ℂ)) (fun r x ↦ (bHat r x : ℂ)) K J
        (filterBankLowPassOp u lam (fun x ↦ (aHat x : ℂ)) K J *ᵥ fun v ↦ (f v : ℂ))
        (fun m r ↦ filterBankHighPassOp u lam (fun x ↦ (aHat x : ℂ))
          (fun r x ↦ (bHat r x : ℂ)) K r m *ᵥ fun v ↦ (f v : ℂ)) -
      fun v ↦ ((polyReconstruct L T₀ T K J (polyLowPassOp L T₀ K J *ᵥ fun w ↦ f w)
        (fun m r ↦ polyHighPassOp L T₀ T K r m *ᵥ fun w ↦ f w) v : ℝ) : ℂ))‖ ≤
      (n * J + 1 : ℝ) * ((1 + ε) ^ (2 * J) - 1) * ‖f‖ := by
  let fC : EuclideanSpace ℂ V := WithLp.toLp 2 (fun v ↦ (f v : ℂ))
  have hfC : ‖fC‖ = ‖f‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [fC, PiLp.norm_sq_eq_of_L2, Complex.norm_real]
  let φ : Matrix V V ℝ →+* Matrix V V ℂ := Complex.ofRealHom.mapMatrix
  have htr : ∀ A : Matrix V V ℝ, φ (Aᵀ) = (φ A)ᴴ := fun A ↦ by
    ext i j; simp [φ, Matrix.conjTranspose_apply]
  have hfb : filterBankReconstruct u lam (fun x ↦ (aHat x : ℂ)) (fun r x ↦ (bHat r x : ℂ)) K J
      (filterBankLowPassOp u lam (fun x ↦ (aHat x : ℂ)) K J *ᵥ fun v ↦ (f v : ℂ))
      (fun m r ↦ filterBankHighPassOp u lam (fun x ↦ (aHat x : ℂ))
        (fun r x ↦ (bHat r x : ℂ)) K r m *ᵥ fun v ↦ (f v : ℂ)) =
      (eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ (fbReconDiag aHat bHat K J (lam ℓ) : ℂ)) *
        (eigenvectorMatrix u)ᴴ) *ᵥ fun v ↦ fC v := by
    rw [filterBankReconstruct_def]; simp_rw [Matrix.mulVec_mulVec, ← Matrix.sum_mulVec,
      ← Matrix.add_mulVec, filterBankLowPassOp_def, filterBankHighPassOp_def,
      conjTranspose_mul_self_spectral, spectral_sum, spectral_add]; congr 4; funext ℓ
    simp [fbReconDiag, highPassScaleSymbol_def, ← ofReal_realScaleProd, Complex.norm_real, mul_pow]
  let M : Matrix V V ℝ := (polyLowPassOp L T₀ K J)ᵀ * polyLowPassOp L T₀ K J +
    ∑ m : Fin J, ∑ r : Fin n, (polyHighPassOp L T₀ T K r m)ᵀ * polyHighPassOp L T₀ T K r m
  have hpoly : (fun v ↦ ((polyReconstruct L T₀ T K J (polyLowPassOp L T₀ K J *ᵥ fun w ↦ f w)
      (fun m r ↦ polyHighPassOp L T₀ T K r m *ᵥ fun w ↦ f w) v : ℝ) : ℂ)) =
      (eigenvectorMatrix u * Matrix.diagonal (fun ℓ ↦ (polyReconDiag T₀ T K J (lam ℓ) : ℂ)) *
        (eigenvectorMatrix u)ᴴ) *ᵥ fun v ↦ fC v := by
    have hmat : φ M = eigenvectorMatrix u * Matrix.diagonal
        (fun ℓ ↦ (polyReconDiag T₀ T K J (lam ℓ) : ℂ)) * (eigenvectorMatrix u)ᴴ := by
      rw [map_add, map_mul, htr, show φ (polyLowPassOp L T₀ K J) = _ from
        map_ofReal_polyLowPassOp u lam L hL T₀ K J, conjTranspose_mul_self_spectral, map_sum]
      simp_rw [map_sum, map_mul, htr, show ∀ (r : Fin n) (m : Fin J),
        φ (polyHighPassOp L T₀ T K r m) = _ from
          fun r m ↦ map_ofReal_polyHighPassOp u lam L hL T₀ T K r m,
        conjTranspose_mul_self_spectral, spectral_sum, spectral_add]
      congr 2; ext ℓ; simp [polyReconDiag, Complex.norm_real]
    have hpeq : polyReconstruct L T₀ T K J (polyLowPassOp L T₀ K J *ᵥ fun w ↦ f w)
        (fun m r ↦ polyHighPassOp L T₀ T K r m *ᵥ fun w ↦ f w) = M *ᵥ fun w ↦ f w := by
      simp_rw [polyReconstruct_def, Matrix.mulVec_mulVec, ← Matrix.sum_mulVec, ← Matrix.add_mulVec]
      rfl
    simp_rw [hpeq]; ext v; rw [← hmat]; simp [φ, fC, Matrix.mulVec, dotProduct]
  rw [hfb, hpoly, ← Matrix.sub_mulVec, spectral_sub, ← hfC]; refine norm_toLp_spectral_mulVec_le u _
    (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))) (fun ℓ ↦ ?_) fC
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let bProd := fun (m : Fin J) (r : Fin n) ↦
    bHat r ((2 : ℝ) ^ (-K + (m.1 : ℤ)) * lam ℓ) * realScaleProd aHat K m.1 (lam ℓ)
  have hlow : |realScaleProd aHat K J (lam ℓ) ^ 2 - lowPassPolySymbol T₀ K J (lam ℓ) ^ 2| ≤
      (1 + ε) ^ (2 * J) - 1 := by
    simpa only [add_sub_cancel, ← pow_mul, mul_comm J 2] using real_sq_perturbation
      (abs_realScaleProd_le_one aHat K (lam ℓ) J (fun m hm ↦ ha m hm ℓ))
      (abs_realScaleProd_sub_lowPassPolySymbol_le aHat T₀ K (lam ℓ) hε J
        (fun m hm ↦ ha m hm ℓ) (fun m hm ↦ herra m hm ℓ))
  have hhigh (m : Fin J) (r : Fin n) :
      |bProd m r ^ 2 - highPassPolySymbol T₀ T K r m.1 (lam ℓ) ^ 2| ≤ (1 + ε) ^ (2 * J) - 1 := by
    have hp1 : |bProd m r| ≤ 1 := by
      dsimp [bProd]; rw [abs_mul]
      nlinarith [hb m.1 m.2 r ℓ, abs_nonneg (realScaleProd aHat K m.1 (lam ℓ)),
        abs_realScaleProd_le_one aHat K (lam ℓ) m.1 (fun k hk ↦ ha k (lt_trans hk m.2) ℓ)]
    have hpd := (real_prod_perturbation (hb m.1 m.2 r ℓ) (herrb m.1 m.2 r ℓ)
      (abs_realScaleProd_le_one aHat K (lam ℓ) m.1 (fun k hk ↦ ha k (lt_trans hk m.2) ℓ))
      (abs_realScaleProd_sub_lowPassPolySymbol_le aHat T₀ K (lam ℓ) hε m.1
        (fun k hk ↦ ha k (lt_trans hk m.2) ℓ) (fun k hk ↦ herra k (lt_trans hk m.2) ℓ))).trans_eq
      (show ε + (1 + ε) * ((1 + ε) ^ m.1 - 1) = (1 + ε) ^ (m.1 + 1) - 1 by ring)
    rw [highPassPolySymbol_def]; have hsq := real_sq_perturbation hp1 hpd
    rw [add_sub_cancel, ← pow_mul] at hsq
    exact hsq.trans (sub_le_sub_right (pow_le_pow_right₀ (by linarith) (by omega)) 1)
  calc |fbReconDiag aHat bHat K J (lam ℓ) - polyReconDiag T₀ T K J (lam ℓ)|
      = |(realScaleProd aHat K J (lam ℓ) ^ 2 - lowPassPolySymbol T₀ K J (lam ℓ) ^ 2) + ∑ m : Fin J,
          ∑ r : Fin n, (bProd m r ^ 2 - highPassPolySymbol T₀ T K r m.1 (lam ℓ) ^ 2)| := by
        congr 1; simp only [fbReconDiag, polyReconDiag, bProd]; simp_rw [Finset.sum_sub_distrib]
        ring
    _ ≤ ((1 + ε) ^ (2 * J) - 1) + ∑ _m : Fin J, ∑ _r : Fin n, ((1 + ε) ^ (2 * J) - 1) :=
        (abs_add_le _ _).trans (add_le_add hlow <| (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun m _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun r _ ↦ hhigh m r)
    _ = (n * J + 1 : ℝ) * ((1 + ε) ^ (2 * J) - 1) := by simp [Finset.sum_const]; ring

/-- Quantitative `ℓ₂` reconstruction error bound `‖f_J - f‖` under dyadic partition of unity. -/
theorem norm_polyReconstruct_decomp_sub_self_le {n : ℕ} (aHat : ℝ → ℝ) (bHat : Fin n → ℝ → ℝ)
    (T₀ : Polynomial ℝ) (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hpou : ∀ m < J, ∀ ℓ : ι, aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) ^ 2 +
      ∑ r : Fin n, bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) ^ 2 = 1)
    (herra : ∀ m < J, ∀ ℓ : ι, |aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) -
      T₀.eval ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)| ≤ ε)
    (herrb : ∀ m < J, ∀ (r : Fin n) (ℓ : ι), |bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ) -
      (T r).eval ((2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ)| ≤ ε) (f : EuclideanSpace ℝ V) :
    ‖WithLp.toLp 2 (polyReconstruct L T₀ T K J (polyLowPassOp L T₀ K J *ᵥ fun v ↦ f v)
      (fun m r ↦ polyHighPassOp L T₀ T K r m *ᵥ fun v ↦ f v)) - f‖ ≤
      (n * J + 1 : ℝ) * ((1 + ε) ^ (2 * J) - 1) * ‖f‖ := by
  let recR := polyReconstruct L T₀ T K J (polyLowPassOp L T₀ K J *ᵥ fun v ↦ f v)
    (fun m r ↦ polyHighPassOp L T₀ T K r m *ᵥ fun v ↦ f v)
  have herr := norm_filterBankReconstruct_sub_polyReconstruct_le u lam L hL aHat bHat T₀ T K J hε
    (fun m hm ℓ ↦ (pou_abs_le_one (hpou m hm ℓ)).1)
    (fun m hm r ℓ ↦ (pou_abs_le_one (hpou m hm ℓ)).2 r) herra herrb f
  have hinv := filterBankReconstruct_decomp_eq_self u lam (fun x ↦ (aHat x : ℂ))
    (fun r x ↦ (bHat r x : ℂ)) K J (fun v ↦ (f v : ℂ)) fun m hm ℓ ↦ by
      simpa [Complex.norm_real, sq_abs] using hpou m hm ℓ
  rw [hinv] at herr; rwa [show ‖WithLp.toLp 2 recR - f‖ =
    ‖WithLp.toLp 2 ((fun v ↦ (f v : ℂ)) - fun v ↦ (recR v : ℂ))‖ from
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [PiLp.sub_apply, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]; ring]

/-- End-to-end Chebyshev Haar reconstruction convergence `‖f_J - f‖ ≤ δ * ‖f‖` on `[0, B]` with
common polynomial degree `t`. -/
theorem exists_chebyshevExpansion_haar_polyReconstruct_approx {B : ℝ} (hB : 0 < B) {K : ℤ} {J : ℕ}
    (hspec : ∀ m < J, ∀ ℓ : ι, (2 : ℝ) ^ (-K + (m : ℤ)) * lam ℓ ∈ Set.Icc 0 B) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (t : ℕ) (c₀ c₁ : Fin (t + 1) → ℝ),
      ∀ f : EuclideanSpace ℝ V, ‖WithLp.toLp 2 (polyReconstruct L (chebyshevExpansion B t c₀)
        (fun _ : Fin 1 ↦ chebyshevExpansion B t c₁) K J
        (polyLowPassOp L (chebyshevExpansion B t c₀) K J *ᵥ fun v ↦ f v)
        (fun m r ↦ polyHighPassOp L (chebyshevExpansion B t c₀)
          (fun _ : Fin 1 ↦ chebyshevExpansion B t c₁) K r m *ᵥ fun v ↦ f v)) - f‖ ≤ δ * ‖f‖ := by
  let F : ℝ → ℝ := fun x ↦ ((1 : ℕ) * J + 1 : ℝ) * ((1 + x) ^ (2 * J) - 1)
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp (by fun_prop : Continuous F).continuousAt δ hδ
  let ε : ℝ := η / 2; have hε : 0 < ε := half_pos hη
  obtain ⟨t, c₀, c₁, hc₀, hc₁⟩ := exists_chebyshevExpansion_approx_haarFilterSymbols hB hε
  refine ⟨t, c₀, c₁, fun f ↦ ?_⟩
  have hrec := norm_polyReconstruct_decomp_sub_self_le u lam L hL haarLowFilterSymbol
    (fun _ : Fin 1 ↦ haarHighFilterSymbol) (chebyshevExpansion B t c₀)
    (fun _ : Fin 1 ↦ chebyshevExpansion B t c₁) K J hε.le
    (fun _ _ _ ↦ by simpa [Fin.sum_univ_one] using haarFilterSymbol_partition_of_unity _)
    (fun m hm ℓ ↦ by rw [abs_sub_comm]; exact (hc₀ _ (hspec m hm ℓ)).le)
    (fun m hm _ ℓ ↦ by rw [abs_sub_comm]; exact (hc₁ _ (hspec m hm ℓ)).le) f
  have hFε : F ε ≤ δ := by
    have hlt := hnear (by rw [Real.dist_0_eq_abs, abs_of_pos hε]; exact half_lt_self hη)
    rw [show F 0 = 0 by simp [F], Real.dist_0_eq_abs] at hlt; exact (le_abs_self _).trans hlt.le
  exact hrec.trans (mul_le_mul_of_nonneg_right hFε (norm_nonneg f))
end EigenbasisOperators

/-- Any real bound `∀ ℓ, lam ℓ ≤ 2 ^ K₀ * π` upgrades to an integer scale `K : ℤ` (`K := ⌈K₀⌉`)
satisfying `∀ ℓ, lam ℓ ≤ 2 ^ K * π`. -/
theorem exists_int_exponent_of_real {ι : Type*} {lam : ι → ℝ} {K₀ : ℝ}
    (hK₀ : ∀ ℓ : ι, lam ℓ ≤ (2 : ℝ) ^ K₀ * Real.pi) :
    ∃ K : ℤ, ∀ ℓ : ι, lam ℓ ≤ (2 : ℝ) ^ K * Real.pi := by
  refine ⟨⌈K₀⌉, fun ℓ ↦ (hK₀ ℓ).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
  rw [← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil K₀)

/-- Low-pass block of the stacked tensor analysis vector `c = 𝒲^\natural f`. -/
@[simp] theorem stackedAnalysisMatrix_mulVec_inl (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (f : V → ℝ) (p : V) :
    (stackedAnalysisMatrix L T₀ T K J *ᵥ f) (Sum.inl (), p) =
      (polyLowPassOp L T₀ K J *ᵥ f) p := by simp [Matrix.mulVec, dotProduct]

/-- High-pass block `(m, r)` of the stacked tensor analysis vector `c = 𝒲^\natural f`. -/
@[simp] theorem stackedAnalysisMatrix_mulVec_inr (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (m : Fin J) (r : Fin n) (f : V → ℝ) (p : V) :
    (stackedAnalysisMatrix L T₀ T K J *ᵥ f) (Sum.inr (m, r), p) =
      (polyHighPassOp L T₀ T K r m *ᵥ f) p := by simp [Matrix.mulVec, dotProduct]

/-- Transpose synthesis `(𝒲^\natural)ᵀ c` equals `polyReconstruct` on the sub-blocks of `c`. -/
theorem transpose_stackedAnalysisMatrix_mulVec (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (c : FrameletChannel J n × V → ℝ) :
    (stackedAnalysisMatrix L T₀ T K J)ᵀ *ᵥ c = polyReconstruct L T₀ T K J
      (fun p ↦ c (Sum.inl (), p)) (fun m r p ↦ c (Sum.inr (m, r), p)) := by
  ext v; rw [polyReconstruct_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_unique]; congr 1
  · simp [Matrix.mulVec, dotProduct]
  · rw [Fintype.sum_prod_type]; simp [Matrix.mulVec, dotProduct]

/-- Stacked round-trip identity `(𝒲^\natural)ᵀ (𝒲^\natural f) = polyReconstruct ...`. -/
theorem transpose_stackedAnalysisMatrix_mulVec_mulVec (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (f : V → ℝ) :
    (stackedAnalysisMatrix L T₀ T K J)ᵀ *ᵥ (stackedAnalysisMatrix L T₀ T K J *ᵥ f) =
      polyReconstruct L T₀ T K J (polyLowPassOp L T₀ K J *ᵥ f)
        (fun m r ↦ polyHighPassOp L T₀ T K r m *ᵥ f) := by
  rw [transpose_stackedAnalysisMatrix_mulVec]; congr 1 <;> [ext p; ext m r p] <;> simp
end SpatialOperatorsAndBounds

end Papers.arxiv_2102_06986
