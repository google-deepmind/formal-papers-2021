module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Marc A. Schweitzer, Lukas
   Troska, "A Dimension-Oblivious Domain Decomposition Method Based on Space-Filling Curves",
   arXiv:2110.11211, https://arxiv.org/abs/2110.11211, DOI: https://doi.org/10.1137/21m1454481.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.HilbertCurve.Continuous
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import Papers.arxiv_2110_11211.ModelProblem
public import Papers.arxiv_2110_11211.TwoLevelSchwarz
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrized Preconditioned Solvers, PCG Convergence, Hilbert Locality, and Model-Problem Witness

Formalizes the symmetrized preconditioned operator `A^{1/2} M A^{1/2}`, preconditioned damped
Richardson energy contraction and optimal minimax damping, true Preconditioned Conjugate Gradient
(`Matrix.pcgIterate`) Chebyshev convergence in `A.energyNorm`, continuous Hilbert-curve partition
locality and `1 / d`-Hölder exponent optimality, and the end-to-end anisotropic model-problem
convergence theorem and concrete `2`-dimensional witness from Sections 3 and 4 (`method.tex` and
`experiments.tex`) of M. Griebel, M. A. Schweitzer, and L. Troska, *"A dimension-oblivious domain
decomposition method based on space-filling curves"*, SISC 2023 (`arXiv:2110.11211v3`) under
standard Lean axioms:

1. **Symmetrized preconditioned operator and damped Richardson convergence**:
   `Papers.arxiv_2110_11211.symmetrizedPrecondMatrix` (`A^{1/2} M A^{1/2}`), similarity and real
   spectrum equivalence with `M * A`, two-sided `A`-energy Rayleigh bounds, `k`-step damped
   Richardson contraction in `A.energyNorm`, and the convergence window `0 < ξ < 2 / λ_max` with
   unique optimal damping `ξ* = 2 / (λ_min + λ_max)` and factor `1 - 2 / (1 + κ)`.
2. **Preconditioned Conjugate Gradient (PCG) Chebyshev convergence in `A.energyNorm`**:
   Rayleigh equivalence `λ_min ⟪w, M⁻¹ w⟫ ≤ ⟪w, A w⟫ ≤ λ_max ⟪w, M⁻¹ w⟫` derived from the spectrum
   of `symmetrizedPrecondMatrix M A`, yielding both the sharp Chebyshev bound
   `2 q^k / (1 + q^{2 k})` and the standard `2 (1 - 2 / (1 + √κ))^k` bound for `A.pcgIterate`
   directly in `A.energyNorm`, strict CG-versus-Richardson rate improvement for `1 < κ`, and the
   corresponding `cgIterate` bound on `symmetrizedPrecondMatrix M A`.
3. **Continuous Hilbert-curve locality and end-to-end model-problem theory**: diameter bound
   `2 √(d + 3) P^{-1 / d}` on uniform `P`-partitions of `[0, 1]`, space-filling surjectivity,
   optimality of exponent `1 / d`, nowhere differentiability for `2 ≤ d`, and the unified
   anisotropic model-problem convergence theorem (combining partition of unity, SPD additive and
   balanced two-level operators, optimal Richardson rate, `A.pcgIterate` Chebyshev contraction, and
   half-integer weight coincidence) instantiated by a concrete `d = 2` witness.

## Main declarations

- `Papers.arxiv_2110_11211.symmetrizedPrecondMatrix`,
  `Papers.arxiv_2110_11211.isSymm_symmetrizedPrecondMatrix`,
  `Papers.arxiv_2110_11211.posDef_symmetrizedPrecondMatrix`,
  `Papers.arxiv_2110_11211.conj_sqrt_mul_eq_symmetrizedPrecondMatrix`,
  `Papers.arxiv_2110_11211.spectrum_mul_eq_symmetrizedPrecondMatrix`
- `Papers.arxiv_2110_11211.dotProduct_mulVec_mem_Icc_symmetrizedPrecondMatrix`,
  `Papers.arxiv_2110_11211.energyNorm_iterate_precondRichardsonStep_symmetrized_le`,
  `Papers.arxiv_2110_11211.precondRichardson_symmetrized_optimal_rate`,
  `Papers.arxiv_2110_11211.chebyshev_factor_eq_one_sub_two_div`,
  `Papers.arxiv_2110_11211.chebyshev_factor_lt_optimalRichardson_factor`
- `Papers.arxiv_2110_11211.rayleigh_pcg_mem_Icc_symmetrizedPrecondMatrix`,
  `Papers.arxiv_2110_11211.energyNorm_pcgIterate_symmetrized_sharp_le`,
  `Papers.arxiv_2110_11211.energyNorm_pcgIterate_symmetrized_le`,
  `Papers.arxiv_2110_11211.energyNorm_cgIterate_symmetrizedPrecondMatrix_le`
- `Papers.arxiv_2110_11211.norm_hilbertCurve_sub_le_of_mem_partition_Icc`,
  `Papers.arxiv_2110_11211.hilbertCurve_partition_locality_and_optimality`
- `Papers.arxiv_2110_11211.hilbertSFC_twoLevel_modelStiffnessMatrix_convergence`,
  `Papers.arxiv_2110_11211.exists_hilbertSFC_twoLevelBalanced_modelProblem_witness`

## Source correspondence

- `method.tex`:
  - Lines 96–99, ``:
    `norm_hilbertCurve_sub_le_of_mem_partition_Icc`,
    `hilbertCurve_partition_locality_and_optimality`.
  - Lines 353–362 & 418–430, ``, ``:
    `symmetrizedPrecondMatrix`, `posDef_symmetrizedPrecondMatrix`,
    `conj_sqrt_mul_eq_symmetrizedPrecondMatrix`, `spectrum_mul_eq_symmetrizedPrecondMatrix`,
    `dotProduct_mulVec_mem_Icc_symmetrizedPrecondMatrix`,
    `energyNorm_iterate_precondRichardsonStep_symmetrized_le`,
    `precondRichardson_symmetrized_optimal_rate`.
  - Lines 446–451: `chebyshev_factor_eq_one_sub_two_div`,
    `chebyshev_factor_lt_optimalRichardson_factor`,
    `rayleigh_pcg_mem_Icc_symmetrizedPrecondMatrix`,
    `energyNorm_pcgIterate_symmetrized_sharp_le`,
    `energyNorm_pcgIterate_symmetrized_le`,
    `energyNorm_cgIterate_symmetrizedPrecondMatrix_le`.
- `experiments.tex` (lines 55–108):
  `hilbertSFC_twoLevel_modelStiffnessMatrix_convergence`,
  `exists_hilbertSFC_twoLevelBalanced_modelProblem_witness`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2110_11211

private lemma dotProduct_mulVec_left_real {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) :
    dotProduct (M *ᵥ u) y = dotProduct u (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M,
    Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]

private lemma posDef_isSymm_minEigenvalue_pos {I : Type*} [Fintype I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) :
    0 < hA.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hpos : 0 < dotProduct v (A *ᵥ v) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hv_ne
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos

/-! ### 1. Symmetrized Preconditioned Operator, Richardson, and PCG Convergence -/

section SymmetrizedPrecond
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetrized preconditioned operator `A^{1/2} * M * A^{1/2}` (via `CFC.sqrt A`). -/
noncomputable def symmetrizedPrecondMatrix (M A : Matrix V V ℝ) : Matrix V V ℝ :=
  CFC.sqrt A * M * CFC.sqrt A

/-- Definitional unfolding of `symmetrizedPrecondMatrix`. -/
theorem symmetrizedPrecondMatrix_def (M A : Matrix V V ℝ) :
    symmetrizedPrecondMatrix M A = CFC.sqrt A * M * CFC.sqrt A := by rfl

@[simp, grind =] theorem symmetrizedPrecondMatrix_zero_left (A : Matrix V V ℝ) :
    symmetrizedPrecondMatrix 0 A = 0 := by
  simp [symmetrizedPrecondMatrix_def]

@[simp, grind =] theorem symmetrizedPrecondMatrix_zero_right (M : Matrix V V ℝ) :
    symmetrizedPrecondMatrix M 0 = 0 := by
  simp [symmetrizedPrecondMatrix_def]

/-- `symmetrizedPrecondMatrix M A` is symmetric whenever `M` is symmetric. -/
theorem isSymm_symmetrizedPrecondMatrix {M : Matrix V V ℝ} (hM : M.IsSymm) (A : Matrix V V ℝ) :
    (symmetrizedPrecondMatrix M A).IsSymm := by
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [Matrix.IsSymm, symmetrizedPrecondMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    htr, hM.eq, Matrix.mul_assoc]

/-- `symmetrizedPrecondMatrix M A` is positive definite when `M > 0` and `A > 0`. -/
theorem posDef_symmetrizedPrecondMatrix {M A : Matrix V V ℝ} (hM : M.PosDef) (hA : A.PosDef) :
    (symmetrizedPrecondMatrix M A).PosDef := by
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [symmetrizedPrecondMatrix_def]; nth_rw 1 [← htr]
  exact (Matrix.posDef_transpose_mul_mul_iff (hA.isStrictlyPositive.isUnit_cfcSqrt A)).mpr hM

/-- Similarity `A^{1/2} * (M * A) * A^{-1/2} = symmetrizedPrecondMatrix M A` for SPD `A`. -/
theorem conj_sqrt_mul_eq_symmetrizedPrecondMatrix (M : Matrix V V ℝ) {A : Matrix V V ℝ}
    (hA : A.PosDef) : CFC.sqrt A * (M * A) * (CFC.sqrt A)⁻¹ = symmetrizedPrecondMatrix M A := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc CFC.sqrt A * (M * A) * (CFC.sqrt A)⁻¹
      = CFC.sqrt A * (M * (CFC.sqrt A * CFC.sqrt A)) * (CFC.sqrt A)⁻¹ := by rw [hsq]
    _ = (CFC.sqrt A * M * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = symmetrizedPrecondMatrix M A := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, symmetrizedPrecondMatrix_def]

/-- Real spectrum equality `spectrum ℝ (M * A) = spectrum ℝ (symmetrizedPrecondMatrix M A)`. -/
theorem spectrum_mul_eq_symmetrizedPrecondMatrix (M : Matrix V V ℝ) {A : Matrix V V ℝ}
    (hA : A.PosDef) : spectrum ℝ (M * A) = spectrum ℝ (symmetrizedPrecondMatrix M A) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  let B := CFC.sqrt A
  let e : Matrix V V ℝ ≃ₐ[ℝ] Matrix V V ℝ :=
    { toFun := fun X ↦ B * X * B⁻¹, invFun := fun X ↦ B⁻¹ * X * B
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]; rw [Matrix.nonsing_inv_mul B hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdet, Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv B hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hdet, Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc B⁻¹ B, Matrix.nonsing_inv_mul B hdet, Matrix.one_mul]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.mul_nonsing_inv B hdet] }
  simpa only [e, B, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
    conj_sqrt_mul_eq_symmetrizedPrecondMatrix M hA] using (AlgEquiv.spectrum_eq e (M * A)).symm

section NonemptySymmetrized
variable [Nonempty V]

/-- **Two-sided `A`-energy Rayleigh bounds from `symmetrizedPrecondMatrix M A`**. -/
theorem dotProduct_mulVec_mem_Icc_symmetrizedPrecondMatrix {M A : Matrix V V ℝ}
    (hM : M.PosDef) (hA : A.PosDef) (x : V → ℝ) :
    let hS := posDef_symmetrizedPrecondMatrix hM hA
    let lam_min := hS.isHermitian.isSymm.minEigenvalue
    let lam_max := hS.isHermitian.isSymm.maxEigenvalue
    0 < lam_min ∧ lam_min ≤ lam_max ∧
      lam_min * dotProduct x (A *ᵥ x) ≤ dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) ∧
      dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) ≤ lam_max * dotProduct x (A *ᵥ x) := by
  intro hS lam_min lam_max; let B := CFC.sqrt A
  have hsq : B * B = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have htr : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  let y : V → ℝ := B *ᵥ x
  have hy_norm : dotProduct y y = dotProduct x (A *ᵥ x) := by
    rw [dotProduct_mulVec_left_real, htr, Matrix.mulVec_mulVec, hsq]
  have hy_quad : dotProduct y (symmetrizedPrecondMatrix M A *ᵥ y) =
      dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) := by
    have hBy : B *ᵥ y = A *ᵥ x := by dsimp [y]; rw [Matrix.mulVec_mulVec, hsq]
    rw [symmetrizedPrecondMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_comm,
      dotProduct_mulVec_left_real, htr, dotProduct_comm, ← Matrix.mulVec_mulVec, hBy]
  have hlo := hS.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le y
  have hhi := hS.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul y
  rw [hy_norm, hy_quad] at hlo hhi
  exact ⟨posDef_isSymm_minEigenvalue_pos hS,
    hS.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue, hlo, hhi⟩

/-- **`k`-step `A`-energy error bound for preconditioned damped Richardson**. -/
theorem energyNorm_iterate_precondRichardsonStep_symmetrized_le {M A : Matrix V V ℝ}
    (hM : M.PosDef) (hA : A.PosDef) (b x₀ : V → ℝ) (ξ : ℝ) (k : ℕ) :
    let hS := posDef_symmetrizedPrecondMatrix hM hA
    let lam_min := hS.isHermitian.isSymm.minEigenvalue
    let lam_max := hS.isHermitian.isSymm.maxEigenvalue
    A.energyNorm (WithLp.toLp 2 (A⁻¹ *ᵥ b - (Matrix.precondRichardsonStep M A b ξ)^[k] x₀)) ≤
      Matrix.precondRichardsonFactor ξ lam_min lam_max ^ k *
        A.energyNorm (WithLp.toLp 2 (A⁻¹ *ᵥ b - x₀)) := by
  intro hS lam_min lam_max
  exact Matrix.energyNorm_iterate_precondRichardsonStep_le hA hM.isHermitian.isSymm
    (fun x ↦ (dotProduct_mulVec_mem_Icc_symmetrizedPrecondMatrix hM hA x).2.2.1)
    (fun x ↦ (dotProduct_mulVec_mem_Icc_symmetrizedPrecondMatrix hM hA x).2.2.2) b x₀ ξ k

/-- **Preconditioned Richardson convergence window and unique optimal damping**. -/
theorem precondRichardson_symmetrized_optimal_rate {M A : Matrix V V ℝ}
    (hM : M.PosDef) (hA : A.PosDef) :
    let hS := posDef_symmetrizedPrecondMatrix hM hA
    let lam_min := hS.isHermitian.isSymm.minEigenvalue
    let lam_max := hS.isHermitian.isSymm.maxEigenvalue
    let ξ_star := Matrix.optimalRichardsonDamping lam_min lam_max
    (∀ ξ : ℝ, Matrix.precondRichardsonFactor ξ lam_min lam_max < 1 ↔
        0 < ξ ∧ ξ < 2 / lam_max) ∧
      Matrix.precondRichardsonFactor ξ_star lam_min lam_max = 1 - 2 / (1 + hS.spectralCond) ∧
      Matrix.precondRichardsonFactor ξ_star lam_min lam_max < 1 ∧
      (∀ ξ : ℝ, Matrix.precondRichardsonFactor ξ_star lam_min lam_max ≤
        Matrix.precondRichardsonFactor ξ lam_min lam_max) ∧
      (∀ ξ : ℝ, Matrix.precondRichardsonFactor ξ lam_min lam_max =
          Matrix.precondRichardsonFactor ξ_star lam_min lam_max ↔ ξ = ξ_star) := by
  intro hS lam_min lam_max ξ_star
  have hmin : 0 < lam_min := posDef_isSymm_minEigenvalue_pos hS
  have hle : lam_min ≤ lam_max := hS.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hmax : 0 < lam_max := lt_of_lt_of_le hmin hle
  have hsum : 0 < lam_min + lam_max := by linarith
  have hcond : Matrix.precondRichardsonFactor ξ_star lam_min lam_max =
      1 - 2 / (1 + hS.spectralCond) := by
    rw [Matrix.PosDef.spectralCond_def]
    exact Matrix.precondRichardsonFactor_optimalRichardsonDamping_eq_cond hmin hle
  have hlt1 : Matrix.precondRichardsonFactor ξ_star lam_min lam_max < 1 := by
    rw [Matrix.precondRichardsonFactor_lt_one_iff hmin hle]; dsimp only [ξ_star]
    refine ⟨by rw [Matrix.optimalRichardsonDamping_def]; positivity, ?_⟩
    rw [Matrix.optimalRichardsonDamping_def, div_lt_div_iff₀ hsum hmax]; linarith
  exact ⟨fun _ ↦ Matrix.precondRichardsonFactor_lt_one_iff hmin hle, hcond, hlt1,
    Matrix.optimalRichardsonDamping_le_precondRichardsonFactor hmin hle,
    fun _ ↦ Matrix.precondRichardsonFactor_eq_optimal_iff hmin hle⟩

/-- Algebraic identity `(√κ - 1) / (√κ + 1) = 1 - 2 / (1 + √κ)`. -/
theorem chebyshev_factor_eq_one_sub_two_div (κ : ℝ) :
    (Real.sqrt κ - 1) / (Real.sqrt κ + 1) = 1 - 2 / (1 + Real.sqrt κ) := by
  have hpos : 0 < 1 + Real.sqrt κ := by linarith [Real.sqrt_nonneg κ]
  have hpos' : Real.sqrt κ + 1 ≠ 0 := by linarith
  field_simp [hpos.ne', hpos']; ring

/-- Strict CG-versus-Richardson asymptotic rate improvement: for `1 < κ`,
`1 - 2 / (1 + √κ) < 1 - 2 / (1 + κ)`. -/
theorem chebyshev_factor_lt_optimalRichardson_factor {κ : ℝ} (hκ : 1 < κ) :
    1 - 2 / (1 + Real.sqrt κ) < 1 - 2 / (1 + κ) := by
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt (by linarith)
  have hdiv : 2 / (1 + κ) < 2 / (1 + Real.sqrt κ) :=
    div_lt_div_of_pos_left two_pos (by linarith) (by nlinarith)
  linarith

/-- **PCG Rayleigh equivalence from `symmetrizedPrecondMatrix M A`**: for SPD `M` and `A`, the
extremal eigenvalues `lam_min, lam_max` of `A^{1/2} M A^{1/2}` bound the generalized Rayleigh
quotient `⟪w, A w⟫ / ⟪w, M⁻¹ w⟫` for every `w : EuclideanSpace ℝ V`. -/
theorem rayleigh_pcg_mem_Icc_symmetrizedPrecondMatrix {M A : Matrix V V ℝ}
    (hM : M.PosDef) (hA : A.PosDef) :
    let hS := posDef_symmetrizedPrecondMatrix hM hA
    let lam_min := hS.isHermitian.isSymm.minEigenvalue
    let lam_max := hS.isHermitian.isSymm.maxEigenvalue
    ∀ w : EuclideanSpace ℝ V,
      lam_min * RCLike.re ⟪w, M⁻¹.toEuclideanLin w⟫_ℝ ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ∧
      RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ≤ lam_max * RCLike.re ⟪w, M⁻¹.toEuclideanLin w⟫_ℝ := by
  intro hS lam_min lam_max w
  let Ahat := A.pcgPrecondMatrix M
  have hAhat : Ahat.PosDef := Matrix.posDef_pcgPrecondMatrix hA hM
  let B_A := CFC.sqrt A
  let B_M := CFC.sqrt M
  have hBA_sq : B_A * B_A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hBM_sq : B_M * B_M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hBA_unit : IsUnit B_A := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hBM_unit : IsUnit B_M := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hBM_det : IsUnit B_M.det := (Matrix.isUnit_iff_isUnit_det _).mp hBM_unit
  have hBM_tr : B_Mᵀ = B_M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hBM_inv_tr : (B_M⁻¹)ᵀ = B_M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hBM_tr]
  have hMinv : M⁻¹ = B_M⁻¹ * B_M⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← hBM_sq,
      show B_M * B_M * (B_M⁻¹ * B_M⁻¹) = B_M * ((B_M * B_M⁻¹) * B_M⁻¹) by
        simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv _ hBM_det, Matrix.one_mul, Matrix.mul_nonsing_inv _ hBM_det]
  have hAhat_eig_mem : ∀ i : V,
      (by classical exact
        (Matrix.isHermitian_iff_isSymm.mpr hAhat.isHermitian.isSymm).eigenvalues i) ∈
        Set.Icc lam_min lam_max := by
    classical
    intro i
    let hH := Matrix.isHermitian_iff_isSymm.mpr hAhat.isHermitian.isSymm
    let v : V → ℝ := (hH.eigenvectorBasis i).ofLp
    have hv_norm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have : hH.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      simp [this] at hv_norm
    have hv_eig : Ahat *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    let z : V → ℝ := B_A *ᵥ (B_M *ᵥ v)
    have hz_ne : z ≠ 0 := by
      intro hz
      have hBA_inj : Function.Injective B_A.mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr hBA_unit
      have hBM_inj : Function.Injective B_M.mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr hBM_unit
      have h1 : B_M *ᵥ v = 0 := hBA_inj (by simpa [z] using hz)
      exact hv_ne (hBM_inj (by simpa using h1))
    have hz_eig : symmetrizedPrecondMatrix M A *ᵥ z = hH.eigenvalues i • z := by
      calc symmetrizedPrecondMatrix M A *ᵥ z
          = (B_A * M * B_A) *ᵥ (B_A *ᵥ (B_M *ᵥ v)) := by rw [symmetrizedPrecondMatrix_def]
        _ = (B_A * M * (B_A * B_A) * B_M) *ᵥ v := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (B_A * (B_M * B_M) * A * B_M) *ᵥ v := by rw [hBA_sq, hBM_sq]
        _ = B_A *ᵥ (B_M *ᵥ ((B_M * A * B_M) *ᵥ v)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = B_A *ᵥ (B_M *ᵥ (Ahat *ᵥ v)) := by
            rw [show Ahat = B_M * A * B_M from Matrix.pcgPrecondMatrix_def A M]
        _ = B_A *ᵥ (B_M *ᵥ (hH.eigenvalues i • v)) := by rw [hv_eig]
        _ = hH.eigenvalues i • z := by simp only [Matrix.mulVec_smul, z]
    exact hS.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hz_ne hz_eig
  have hmin_le : lam_min ≤ hAhat.isHermitian.isSymm.minEigenvalue := by
    rw [Matrix.IsSymm.minEigenvalue_def]
    exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact (hAhat_eig_mem i).1)
  have hmax_le : hAhat.isHermitian.isSymm.maxEigenvalue ≤ lam_max := by
    rw [Matrix.IsSymm.maxEigenvalue_def]
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact (hAhat_eig_mem i).2)
  let u : V → ℝ := B_M⁻¹ *ᵥ w.ofLp
  have hu_nonneg : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hu_norm : dotProduct u u = RCLike.re ⟪w, M⁻¹.toEuclideanLin w⟫_ℝ := by
    rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm (M⁻¹ *ᵥ w.ofLp)]
    dsimp only [u]
    rw [dotProduct_mulVec_left_real, hBM_inv_tr, Matrix.mulVec_mulVec, hMinv]
  have hu_quad : dotProduct u (Ahat *ᵥ u) = RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ := by
    have hBM_u : B_M *ᵥ u = w.ofLp := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBM_det, Matrix.one_mulVec]
    rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm (A *ᵥ w.ofLp),
      show Ahat = B_M * A * B_M from Matrix.pcgPrecondMatrix_def A M, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec_left_real, hBM_tr,
      dotProduct_comm, ← Matrix.mulVec_mulVec, hBM_u]
  have hlo := (mul_le_mul_of_nonneg_right hmin_le hu_nonneg).trans
    (hAhat.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le u)
  have hhi := (hAhat.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul u).trans
    (mul_le_mul_of_nonneg_right hmax_le hu_nonneg)
  rw [hu_norm, hu_quad] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Sharp Chebyshev convergence bound for Preconditioned Conjugate Gradients (`Matrix.pcgIterate`)
in `A.energyNorm`**: `‖x_k - x_*‖_A ≤ (2 * q ^ k / (1 + q ^ (2 * k))) * ‖x_0 - x_*‖_A` with
`q = 1 - 2 / (1 + √κ)` and `κ = spectralCond (symmetrizedPrecondMatrix M A)`. -/
theorem energyNorm_pcgIterate_symmetrized_sharp_le {M A : Matrix V V ℝ}
    (hM : M.PosDef) (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ V) (k : ℕ) :
    let hS := posDef_symmetrizedPrecondMatrix hM hA
    let x_star := A⁻¹.toEuclideanLin b
    let q := 1 - 2 / (1 + Real.sqrt hS.spectralCond)
    A.energyNorm (A.pcgIterate M b x₀ k - x_star) ≤
      (2 * q ^ k / (1 + q ^ (2 * k))) * A.energyNorm (x₀ - x_star) := by
  intro hS x_star q
  have hsharp := Matrix.energyNorm_pcgIterate_sub_le_chebyshev_sharp hA hM
    (posDef_isSymm_minEigenvalue_pos hS) hS.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
    (rayleigh_pcg_mem_Icc_symmetrizedPrecondMatrix hM hA) b x₀ k
  dsimp only at hsharp
  have hcond : hS.isHermitian.isSymm.maxEigenvalue / hS.isHermitian.isSymm.minEigenvalue =
      hS.spectralCond := (Matrix.PosDef.spectralCond_def hS).symm
  rwa [hcond, chebyshev_factor_eq_one_sub_two_div] at hsharp

/-- **Standard Chebyshev contraction bound for Preconditioned Conjugate Gradients
(`Matrix.pcgIterate`) in `A.energyNorm`**:
`‖x_k - x_*‖_A ≤ 2 * (1 - 2 / (1 + √κ)) ^ k * ‖x_0 - x_*‖_A`. -/
theorem energyNorm_pcgIterate_symmetrized_le {M A : Matrix V V ℝ}
    (hM : M.PosDef) (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ V) (k : ℕ) :
    let hS := posDef_symmetrizedPrecondMatrix hM hA
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.pcgIterate M b x₀ k - x_star) ≤
      2 * (1 - 2 / (1 + Real.sqrt hS.spectralCond)) ^ k * A.energyNorm (x₀ - x_star) := by
  intro hS x_star
  have hpcg := Matrix.energyNorm_pcgIterate_sub_le_chebyshev hA hM
    (posDef_isSymm_minEigenvalue_pos hS) hS.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
    (rayleigh_pcg_mem_Icc_symmetrizedPrecondMatrix hM hA) b x₀ k
  dsimp only at hpcg
  have hcond : hS.isHermitian.isSymm.maxEigenvalue / hS.isHermitian.isSymm.minEigenvalue =
      hS.spectralCond := (Matrix.PosDef.spectralCond_def hS).symm
  rwa [hcond, chebyshev_factor_eq_one_sub_two_div] at hpcg

/-- **Conjugate Gradient Chebyshev contraction rate** directly on `symmetrizedPrecondMatrix M A`. -/
theorem energyNorm_cgIterate_symmetrizedPrecondMatrix_le {M A : Matrix V V ℝ}
    (hM : M.PosDef) (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ V) (k : ℕ) :
    let S := symmetrizedPrecondMatrix M A
    let hS := posDef_symmetrizedPrecondMatrix hM hA
    let x_star := S⁻¹.toEuclideanLin b
    S.energyNorm (S.cgIterate b x₀ k - x_star) ≤
      2 * (1 - 2 / (1 + Real.sqrt hS.spectralCond)) ^ k * S.energyNorm (x₀ - x_star) := by
  intro S hS x_star
  let lam_min := hS.isHermitian.isSymm.minEigenvalue
  let lam_max := hS.isHermitian.isSymm.maxEigenvalue
  have hmin : 0 < lam_min := posDef_isSymm_minEigenvalue_pos hS
  have hle : lam_min ≤ lam_max := hS.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have heig : ∀ i : V,
      Matrix.IsHermitian.eigenvalues hS.isHermitian i ∈ Set.Icc lam_min lam_max := fun i ↦ by
    let v : V → ℝ := (hS.isHermitian.eigenvectorBasis i).ofLp
    have hv_norm : ‖hS.isHermitian.eigenvectorBasis i‖ = 1 :=
      hS.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have : hS.isHermitian.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      simp [this] at hv_norm
    exact hS.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
      (hS.isHermitian.mulVec_eigenvectorBasis i)
  have hcg := Matrix.energyNorm_cgIterate_sub_le_chebyshev hS hmin hle heig b x₀ k
  have hcond : lam_max / lam_min = hS.spectralCond := (Matrix.PosDef.spectralCond_def hS).symm
  dsimp only at hcg; rwa [hcond, chebyshev_factor_eq_one_sub_two_div] at hcg

end NonemptySymmetrized
end SymmetrizedPrecond

/-! ### 2. Continuous Hilbert-Curve Locality and Exponent Optimality -/

section HilbertLocality

/-- **Continuous Hilbert-curve locality on uniform `P`-partitions**: for `1 ≤ d`, `1 ≤ P`, and
`k < P`, `[k / P, (k + 1) / P] ⊆ [0, 1]` maps into `[0, 1]^d` with Euclidean diameter bounded by
`2 * √(d + 3) * (P⁻¹) ^ (1 / d)`. -/
theorem norm_hilbertCurve_sub_le_of_mem_partition_Icc {d P k : ℕ} (hd : 1 ≤ d) (hP : 1 ≤ P)
    (hk : k < P) {x y : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) / (P : ℝ)) (((k : ℝ) + 1) / (P : ℝ)))
    (hy : y ∈ Set.Icc ((k : ℝ) / (P : ℝ)) (((k : ℝ) + 1) / (P : ℝ))) :
    Set.Icc ((k : ℝ) / (P : ℝ)) (((k : ℝ) + 1) / (P : ℝ)) ⊆ Set.Icc 0 1 ∧
      (∀ j : Fin d, HilbertCurve.hilbertCurve d x j ∈ Set.Icc 0 1) ∧
      (∀ j : Fin d, HilbertCurve.hilbertCurve d y j ∈ Set.Icc 0 1) ∧
      ‖HilbertCurve.hilbertCurve d x - HilbertCurve.hilbertCurve d y‖ ≤
        2 * Real.sqrt ((d : ℝ) + 3) * ((P : ℝ)⁻¹) ^ (1 / (d : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_le : (k : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hsub : Set.Icc ((k : ℝ) / (P : ℝ)) (((k : ℝ) + 1) / (P : ℝ)) ⊆ Set.Icc 0 1 :=
    fun t ht ↦ ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hP_pos.le) ht.1,
      ht.2.trans ((div_le_one hP_pos).mpr hk_le)⟩
  have habs : |x - y| ≤ ((k : ℝ) + 1) / (P : ℝ) - (k : ℝ) / (P : ℝ) :=
    abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hdist : |x - y| ≤ (P : ℝ)⁻¹ :=
    habs.trans_eq (by rw [← sub_div, add_sub_cancel_left, one_div])
  have hrpow : |x - y| ^ (1 / (d : ℝ)) ≤ ((P : ℝ)⁻¹) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (abs_nonneg _) hdist (by positivity)
  have hhold := HilbertCurve.norm_hilbertCurve_sub_le_of_mem_Icc hd (hsub hx) (hsub hy)
  exact ⟨hsub, HilbertCurve.hilbertCurve_mem_unitCube d x,
    HilbertCurve.hilbertCurve_mem_unitCube d y,
    hhold.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))⟩

/-- **Space-filling surjectivity, `1 / d`-Hölder partition locality, exponent optimality, and
nowhere differentiability of `HilbertCurve.hilbertCurve d`** (`1 ≤ d`, `1 ≤ P`). -/
theorem hilbertCurve_partition_locality_and_optimality {d P : ℕ} (hd : 1 ≤ d) (hP : 1 ≤ P) :
    Set.SurjOn (HilbertCurve.hilbertCurve d) (Set.Icc 0 1)
        {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Set.Icc 0 1} ∧
      (∀ k < P, ∀ x ∈ Set.Icc ((k : ℝ) / (P : ℝ)) (((k : ℝ) + 1) / (P : ℝ)),
        ∀ y ∈ Set.Icc ((k : ℝ) / (P : ℝ)) (((k : ℝ) + 1) / (P : ℝ)),
          ‖HilbertCurve.hilbertCurve d x - HilbertCurve.hilbertCurve d y‖ ≤
            2 * Real.sqrt ((d : ℝ) + 3) * ((P : ℝ)⁻¹) ^ (1 / (d : ℝ))) ∧
      (∀ (α C : ℝ), 1 / (d : ℝ) < α →
        ¬ ∃ f : ℝ → EuclideanSpace ℝ (Fin d),
          {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Set.Icc 0 1} ⊆ f '' Set.Icc 0 1 ∧
            ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, ‖f x - f y‖ ≤ C * |x - y| ^ α) ∧
      (2 ≤ d → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ DifferentiableWithinAt ℝ (HilbertCurve.hilbertCurve d) (Set.Icc 0 1) t) := by
  exact ⟨HilbertCurve.surjOn_hilbertCurve_Icc d,
    fun _ hk _ hx _ hy ↦ (norm_hilbertCurve_sub_le_of_mem_partition_Icc hd hP hk hx hy).2.2.2,
    fun _ _ hα ↦ HilbertCurve.not_exists_holder_gt_inv_dim_surjOn hd hα,
    fun hd2 _ ht ↦ HilbertCurve.not_differentiableWithinAt_hilbertCurve_Icc hd2 ht⟩

end HilbertLocality

/-! ### 3. End-to-End Anisotropic Model-Problem Convergence and Concrete Witness -/

section EndToEndModelProblem

/-- **End-to-end Hilbert-SFC two-level domain-decomposition theorem for `modelStiffnessMatrix`**:
for `1 ≤ d`, `l : Fin d → ℕ`, `1 ≤ P`, `P ≤ interiorGridDOF l`, `1 ≤ q`, and
`q ≤ interiorGridDOF l / P`, `modelStiffnessMatrix l` and `hilbertGridEquiv l` yield an exact
fine-level partition of unity, SPD unweighted and `ω_i`-weighted two-level additive and balanced
preconditioners with strict optimal-Richardson energy contraction and `A.pcgIterate` Chebyshev
contraction in `A.energyNorm` for all `γ : ℝ`, and uniform half-integer weight coincidence
`D_i = ω_i • 1 = (2 * γ + 1)⁻¹ • 1` with SPD `D_i`-weighted two-level operators for all
`n ≤ P - 1`. -/
theorem hilbertSFC_twoLevel_modelStiffnessMatrix_convergence {d P q : ℕ} (hd : 1 ≤ d)
    (l : Fin d → ℕ) (hP : 1 ≤ P) (hPN : P ≤ interiorGridDOF l) (hq : 1 ≤ q)
    (hqN : q ≤ interiorGridDOF l / P) :
    let σ : Fin (interiorGridDOF l) ≃ (∀ j : Fin d, Fin (anisoInteriorCount l j)) :=
      hilbertGridEquiv l
    let A := modelStiffnessMatrix l
    A.PosDef ∧
      (∀ γ : ℝ,
        let M_bal := sfcTwoLevelBalancedInv σ P hP q γ
          (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A
        Matrix.IsAlgebraicPartitionOfUnity (sfcFineRestriction σ P hP γ)
          (sfcMultiplicityWeight σ P hP γ) ∧
        (sfcTwoLevelAdditiveInv σ P hP q γ (fun _ ↦ 1) A).PosDef ∧
        (sfcTwoLevelAdditiveInv σ P hP q γ
          (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A).PosDef ∧
        (sfcTwoLevelBalancedInv σ P hP q γ (fun _ ↦ 1) A).PosDef ∧
        M_bal.PosDef ∧
        (M_bal * A) *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ 1) ∧
        ∃ hS : (symmetrizedPrecondMatrix M_bal A).PosDef,
          let lam_min := hS.isHermitian.isSymm.minEigenvalue
          let lam_max := hS.isHermitian.isSymm.maxEigenvalue
          let ξ_star := Matrix.optimalRichardsonDamping lam_min lam_max
          Matrix.precondRichardsonFactor ξ_star lam_min lam_max =
              1 - 2 / (1 + hS.spectralCond) ∧
            Matrix.precondRichardsonFactor ξ_star lam_min lam_max < 1 ∧
            ∀ (b x₀ : EuclideanSpace ℝ (∀ j : Fin d, Fin (anisoInteriorCount l j))) (k : ℕ),
              A.energyNorm (A.pcgIterate M_bal b x₀ k - A⁻¹.toEuclideanLin b) ≤
                2 * (1 - 2 / (1 + Real.sqrt hS.spectralCond)) ^ k *
                  A.energyNorm (x₀ - A⁻¹.toEuclideanLin b)) ∧
      (∀ n ≤ P - 1,
        let γ := (n : ℝ) / 2
        (∀ i : Fin P,
          sfcMultiplicityWeight σ P hP γ i = sfcScalarWeight σ P hP hPN γ i • 1 ∧
            sfcScalarWeight σ P hP hPN γ i •
                (1 : Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ) =
              (2 * γ + 1)⁻¹ • 1) ∧
        (sfcTwoLevelAdditiveInv σ P hP q γ (sfcMultiplicityWeight σ P hP γ) A).PosDef ∧
        (sfcTwoLevelBalancedInv σ P hP q γ (sfcMultiplicityWeight σ P hP γ) A).PosDef) := by
  intro σ A; have hA : A.PosDef := posDef_modelStiffnessMatrix hd l
  have : Nonempty (∀ j : Fin d, Fin (anisoInteriorCount l j)) :=
    ⟨σ ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_trans hP hPN)⟩⟩
  refine ⟨hA, fun γ ↦ ?_, fun n hn ↦ ?_⟩
  · have hbal_pd := posDef_sfcTwoLevelBalancedInv_scalar hP hPN hq hqN σ γ hA
    have ⟨_, hcond, hlt1, _, _⟩ := precondRichardson_symmetrized_optimal_rate hbal_pd hA
    exact ⟨isAlgebraicPartitionOfUnity_sfcMultiplicityWeight hP σ γ,
      posDef_sfcTwoLevelAdditiveInv_unweighted hP hq hqN σ γ hA,
      posDef_sfcTwoLevelAdditiveInv_scalar hP hPN hq hqN σ γ hA,
      posDef_sfcTwoLevelBalancedInv_unweighted hP hq hqN σ γ hA, hbal_pd,
      sfcTwoLevelBalancedInv_mul_mulVec_one hP hq hqN σ γ _ hA,
      ⟨posDef_symmetrizedPrecondMatrix hbal_pd hA, hcond, hlt1,
        energyNorm_pcgIterate_symmetrized_le hbal_pd hA⟩⟩
  · exact ⟨sfcMultiplicityWeight_eq_sfcScalarWeight_half_nat hP hPN hn σ,
      posDef_sfcTwoLevelAdditiveInv_multiplicity_half_nat hP hq hqN hn σ hA,
      posDef_sfcTwoLevelBalancedInv_multiplicity_half_nat hP hq hqN hn σ hA⟩

/-- **Concrete `2`-dimensional Hilbert-SFC model-problem joint witness**: on `d = 2`, `l = (2, 2)`
(`9` interior nodes, `Nontrivial`), `P = 3`, `q = 1`, and `γ = 1 / 2` (`n = 1 ≤ P - 1`), all
hypotheses and conclusions — including the `A.pcgIterate` Chebyshev contraction bound — hold
simultaneously for `modelStiffnessMatrix l` and `hilbertGridEquiv l`. -/
theorem exists_hilbertSFC_twoLevelBalanced_modelProblem_witness :
    let l : Fin 2 → ℕ := fun _ ↦ 2
    let hP : 1 ≤ 3 := by decide
    let σ : Fin (interiorGridDOF l) ≃ (∀ j : Fin 2, Fin (anisoInteriorCount l j)) :=
      hilbertGridEquiv l
    let A := modelStiffnessMatrix l
    let D := sfcMultiplicityWeight σ 3 hP (1 / 2)
    let M_bal := sfcTwoLevelBalancedInv σ 3 hP 1 (1 / 2) D A
    Nontrivial (∀ j : Fin 2, Fin (anisoInteriorCount l j)) ∧
      interiorGridDOF l = 9 ∧
      1 ≤ interiorGridDOF l / 3 ∧
      ∃ hPN : 3 ≤ interiorGridDOF l,
        A.PosDef ∧
        (∀ v, sfcOverlapCount σ 3 hP (1 / 2) v = 2) ∧
        Matrix.IsAlgebraicPartitionOfUnity (sfcFineRestriction σ 3 hP (1 / 2)) D ∧
        (∀ i : Fin 3,
          D i = sfcScalarWeight σ 3 hP hPN (1 / 2) i • 1 ∧
            sfcScalarWeight σ 3 hP hPN (1 / 2) i = 1 / 2) ∧
        (sfcTwoLevelAdditiveInv σ 3 hP 1 (1 / 2) D A).PosDef ∧
        M_bal.PosDef ∧
        (M_bal * A) *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ 1) ∧
        ∃ hS : (symmetrizedPrecondMatrix M_bal A).PosDef,
          let lam_min := hS.isHermitian.isSymm.minEigenvalue
          let lam_max := hS.isHermitian.isSymm.maxEigenvalue
          let ξ_star := Matrix.optimalRichardsonDamping lam_min lam_max
          Matrix.precondRichardsonFactor ξ_star lam_min lam_max =
              1 - 2 / (1 + hS.spectralCond) ∧
            Matrix.precondRichardsonFactor ξ_star lam_min lam_max < 1 ∧
            ∀ (b x₀ : EuclideanSpace ℝ (∀ j : Fin 2, Fin (anisoInteriorCount l j))) (k : ℕ),
              A.energyNorm (A.pcgIterate M_bal b x₀ k - A⁻¹.toEuclideanLin b) ≤
                2 * (1 - 2 / (1 + Real.sqrt hS.spectralCond)) ^ k *
                  A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) := by
  intro l hP σ A D M_bal
  have hdof : interiorGridDOF l = 9 := by rw [interiorGridDOF_def, Fin.prod_univ_two]; norm_num [l]
  have hPN : 3 ≤ interiorGridDOF l := by omega
  have hqN : 1 ≤ interiorGridDOF l / 3 := by omega
  have hnt : Nontrivial (∀ j : Fin 2, Fin (anisoInteriorCount l j)) := by
    refine ⟨σ ⟨0, by omega⟩, σ ⟨1, by omega⟩, fun h ↦ ?_⟩
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val (σ.injective h); omega
  have : Nonempty (∀ j : Fin 2, Fin (anisoInteriorCount l j)) := ⟨σ ⟨0, by omega⟩⟩
  have hhalf : ((1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) := by norm_num
  have ⟨hA, hgen, hhalf_gen⟩ :=
    hilbertSFC_twoLevel_modelStiffnessMatrix_convergence (by decide) l hP hPN (by decide) hqN
  have ⟨hcoinc_n, hadd_n, hbal_n⟩ := hhalf_gen 1 (by decide)
  rw [hhalf] at hcoinc_n hadd_n hbal_n
  have ⟨_, hcond, hlt1, _, _⟩ := precondRichardson_symmetrized_optimal_rate hbal_n hA
  refine ⟨hnt, hdof, hqN, hPN, hA, fun v ↦ ?_, (hgen (1 / 2)).1, fun i ↦ ⟨(hcoinc_n i).1, ?_⟩,
    hadd_n, hbal_n, sfcTwoLevelBalancedInv_mul_mulVec_one hP (by decide) hqN σ (1 / 2) D hA,
    ⟨posDef_symmetrizedPrecondMatrix hbal_n hA, hcond, hlt1,
      energyNorm_pcgIterate_symmetrized_le hbal_n hA⟩⟩
  · rw [← hhalf]; exact sfcOverlapCount_half_nat hP (by decide : 1 ≤ 3 - 1) σ v
  · have h2 := sfcScalarWeight_half_nat hP hPN (by decide : 1 ≤ 3 - 1) σ i
    rw [hhalf] at h2; linarith

end EndToEndModelProblem

end Papers.arxiv_2110_11211
