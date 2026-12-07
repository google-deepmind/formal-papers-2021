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

public import PaperLib.NumericalAnalysis.FiniteDifference.MultidimLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.BalancedSchwarz
public import Papers.arxiv_2110_11211.CombinationMethod

/-!
# Anisotropic Finite-Difference Dirichlet Model Problem, Pre-Scaling, and Reaction-Shift Bounds

Formalizes the anisotropic finite-difference Dirichlet model problem of Section 3.2 (`method.tex`)
and the symmetric diagonal pre-scaling, unit-energy normalization, and extreme anisotropic
`(L₀, 1, …, 1)` reaction-shift conditioning reduction of Section 4 (`experiments.tex`) from
M. Griebel, M. A. Schweitzer, and L. Troska, *"A dimension-oblivious domain decomposition method
based on space-filling curves"*, SISC 2023 (`arXiv:2110.11211v3`) under standard Lean axioms:

1. **Anisotropic finite-difference Dirichlet stiffness matrix**: directional mesh spacing
   `Papers.arxiv_2110_11211.anisoMeshSpacing` (`h_j = 2^{-l_j}`), interior node count per axis
   `Papers.arxiv_2110_11211.anisoInteriorCount` (`2^{l_j} - 1`) whose product equals
   `Papers.arxiv_2110_11211.interiorGridDOF`, assembled stiffness matrix
   `Papers.arxiv_2110_11211.modelStiffnessMatrix`, symmetry, positive definiteness for `1 ≤ d`
   (with `d = 0` sharpness), constant diagonal `∑_j 2^{2 l_j + 1}`, and exact tensor-product DST-I
   diagonalization with closed-form eigenvalues `Papers.arxiv_2110_11211.modelDirichletEig`.
2. **Symmetric Jacobi diagonal pre-scaling and unit-energy initial iterate**: pre-scaled matrix
   `Papers.arxiv_2110_11211.preScaledModelMatrix` (`Tᵀ A T` with `T = diag(A)^{-1/2}`),
   symmetry, positive definiteness, unit diagonal entries, linear-system equivalence, exact
   equivalence between untransformed `A`-energy error and transformed `Â`-energy error, and
   unit-energy initial guess normalization `Papers.arxiv_2110_11211.unitEnergyNormalize`.
3. **Anisotropic `(L₀, 1, …, 1)` reaction-shift conditioning reduction**: extreme anisotropic
   level vector `Papers.arxiv_2110_11211.anisoExtremeLevel`, exact submatrix reduction to the
   1D Dirichlet Laplacian shifted by `8 d • 1` (matching `-∂²/∂x₁² + 8 (D - 1) I` in total
   dimension `D = d + 1`), weak conditioning monotonicity for `1 ≤ L₀`, and strict conditioning
   improvement for `1 ≤ d` and `2 ≤ L₀` (with `d = 0` sharpness).

## Main declarations

- `Papers.arxiv_2110_11211.anisoMeshSpacing`, `Papers.arxiv_2110_11211.anisoMeshSpacing_pos`,
  `Papers.arxiv_2110_11211.anisoMeshSpacing_eq_inv_two_pow`
- `Papers.arxiv_2110_11211.anisoInteriorCount`,
  `Papers.arxiv_2110_11211.anisoInteriorCount_pos`,
  `Papers.arxiv_2110_11211.prod_anisoInteriorCount_eq_interiorGridDOF`,
  `Papers.arxiv_2110_11211.card_anisoInteriorGrid_eq_interiorGridDOF`
- `Papers.arxiv_2110_11211.modelStiffnessMatrix`,
  `Papers.arxiv_2110_11211.isSymm_modelStiffnessMatrix`,
  `Papers.arxiv_2110_11211.posDef_modelStiffnessMatrix`,
  `Papers.arxiv_2110_11211.not_posDef_modelStiffnessMatrix_zero`,
  `Papers.arxiv_2110_11211.modelStiffnessMatrix_apply_same`,
  `Papers.arxiv_2110_11211.modelDirichletEig`,
  `Papers.arxiv_2110_11211.modelDirichletEig_pos`,
  `Papers.arxiv_2110_11211.modelStiffnessMatrix_eq_dstOne_diagonal`
- `Papers.arxiv_2110_11211.preScaledModelMatrix`,
  `Papers.arxiv_2110_11211.posDef_preScaledModelMatrix`,
  `Papers.arxiv_2110_11211.preScaledModelMatrix_apply_same`,
  `Papers.arxiv_2110_11211.preScaledModelMatrix_mulVec_iff`,
  `Papers.arxiv_2110_11211.energyNorm_preScaledModelMatrix_sub`,
  `Papers.arxiv_2110_11211.unitEnergyNormalize`,
  `Papers.arxiv_2110_11211.energyNorm_unitEnergyNormalize`
- `Papers.arxiv_2110_11211.anisoExtremeLevel`,
  `Papers.arxiv_2110_11211.anisoExtremeGridEquiv`,
  `Papers.arxiv_2110_11211.modelStiffnessMatrix_anisoExtremeLevel_submatrix`,
  `Papers.arxiv_2110_11211.spectralCond_modelStiffnessMatrix_anisoExtremeLevel_le`,
  `Papers.arxiv_2110_11211.spectralCond_modelStiffnessMatrix_anisoExtremeLevel_lt`,
  `Papers.arxiv_2110_11211.spectralCond_modelStiffnessMatrix_anisoExtremeLevel_zero_eq`

## Source correspondence

- `method.tex`:
  - Lines 121–136, ``: `anisoMeshSpacing`, `anisoInteriorCount`,
    `prod_anisoInteriorCount_eq_interiorGridDOF`, `card_anisoInteriorGrid_eq_interiorGridDOF`,
    `modelStiffnessMatrix`.
- `experiments.tex`:
  - Lines 9–17: `modelStiffnessMatrix`, `isSymm_modelStiffnessMatrix`,
    `posDef_modelStiffnessMatrix`, `modelStiffnessMatrix_apply_same`, `modelDirichletEig`,
    `modelDirichletEig_pos`, `modelStiffnessMatrix_eq_dstOne_diagonal`, `preScaledModelMatrix`,
    `posDef_preScaledModelMatrix`, `preScaledModelMatrix_apply_same`,
    `preScaledModelMatrix_mulVec_iff`, `energyNorm_preScaledModelMatrix_sub`.
  - Line 18: `unitEnergyNormalize`, `energyNorm_unitEnergyNormalize`.
  - Line 189: `anisoExtremeLevel`, `anisoExtremeLevel_mem_combiLayerLevels_zero`,
    `modelStiffnessMatrix_anisoExtremeLevel_submatrix`,
    `spectralCond_modelStiffnessMatrix_anisoExtremeLevel_le`,
    `spectralCond_modelStiffnessMatrix_anisoExtremeLevel_lt`,
    `spectralCond_modelStiffnessMatrix_anisoExtremeLevel_zero_eq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2110_11211

/-! ### 1. Anisotropic Finite-Difference Dirichlet Stiffness Matrix -/

section AnisotropicModelStiffness

/-- Directional mesh spacing `h_j = 2^{-l_j}` along coordinate axis `j` for an anisotropic level
vector `l : Fin d → ℕ`. -/
noncomputable def anisoMeshSpacing {d : ℕ} (l : Fin d → ℕ) (j : Fin d) : ℝ :=
  (2 : ℝ) ^ (-(l j : ℤ))

/-- Definitional unfolding of `anisoMeshSpacing`. -/
theorem anisoMeshSpacing_def {d : ℕ} (l : Fin d → ℕ) (j : Fin d) :
    anisoMeshSpacing l j = (2 : ℝ) ^ (-(l j : ℤ)) := by rfl

/-- Every directional mesh spacing `anisoMeshSpacing l j = 2^{-l_j}` is strictly positive. -/
@[simp] theorem anisoMeshSpacing_pos {d : ℕ} (l : Fin d → ℕ) (j : Fin d) :
    0 < anisoMeshSpacing l j := by rw [anisoMeshSpacing_def]; positivity

/-- Every directional mesh spacing `anisoMeshSpacing l j` is nonzero. -/
theorem anisoMeshSpacing_ne_zero {d : ℕ} (l : Fin d → ℕ) (j : Fin d) :
    anisoMeshSpacing l j ≠ 0 := (anisoMeshSpacing_pos l j).ne'

/-- Expresses `anisoMeshSpacing l j` as the dyadic reciprocal `1 / 2^{l_j}`. -/
theorem anisoMeshSpacing_eq_inv_two_pow {d : ℕ} (l : Fin d → ℕ) (j : Fin d) :
    anisoMeshSpacing l j = 1 / (2 : ℝ) ^ l j := by
  rw [anisoMeshSpacing_def, zpow_neg, zpow_natCast, one_div]

/-- Number of interior Dirichlet grid nodes `2^{l_j} - 1` along coordinate axis `j` for an
anisotropic level vector `l : Fin d → ℕ`. -/
@[expose] def anisoInteriorCount {d : ℕ} (l : Fin d → ℕ) (j : Fin d) : ℕ := 2 ^ l j - 1

/-- Definitional unfolding of `anisoInteriorCount`. -/
theorem anisoInteriorCount_def {d : ℕ} (l : Fin d → ℕ) (j : Fin d) :
    anisoInteriorCount l j = 2 ^ l j - 1 := by rfl

/-- At level `0` along every coordinate axis, `anisoInteriorCount` equals `0`. -/
@[simp, grind =] theorem anisoInteriorCount_zero_level {d : ℕ} (j : Fin d) :
    anisoInteriorCount (fun _ : Fin d ↦ 0) j = 0 := by rfl

/-- Adding `1` to `anisoInteriorCount l j` recovers `2^{l_j}` for every `l` and `j`. -/
@[simp, grind =] theorem anisoInteriorCount_add_one {d : ℕ} (l : Fin d → ℕ) (j : Fin d) :
    anisoInteriorCount l j + 1 = 2 ^ l j := by
  rw [anisoInteriorCount_def]; have h1 : 1 ≤ 2 ^ l j := Nat.one_le_two_pow; omega

/-- Any coordinate axis with level `1 ≤ l j` has at least one interior grid node. -/
theorem anisoInteriorCount_pos {d : ℕ} {l : Fin d → ℕ} {j : Fin d} (hl : 1 ≤ l j) :
    0 < anisoInteriorCount l j := by
  rw [anisoInteriorCount_def]
  have h2 : 2 ^ 1 ≤ 2 ^ l j := Nat.pow_le_pow_right (by decide) hl
  omega

/-- The product of interior node counts `anisoInteriorCount l j` across all `d` axes equals
`interiorGridDOF l`. -/
theorem prod_anisoInteriorCount_eq_interiorGridDOF {d : ℕ} (l : Fin d → ℕ) :
    (∏ j : Fin d, anisoInteriorCount l j) = interiorGridDOF l := by
  rw [interiorGridDOF_def]
  exact Finset.prod_congr rfl fun j _ ↦ anisoInteriorCount_def l j

/-- Cardinality of the tensor-product interior grid `∀ j : Fin d, Fin (anisoInteriorCount l j)`
equals `interiorGridDOF l`. -/
theorem card_anisoInteriorGrid_eq_interiorGridDOF {d : ℕ} (l : Fin d → ℕ) :
    Fintype.card (∀ j : Fin d, Fin (anisoInteriorCount l j)) = interiorGridDOF l := by
  simp only [Fintype.card_pi, Fintype.card_fin, prod_anisoInteriorCount_eq_interiorGridDOF]

/-- Assembled `d`-dimensional finite-difference Dirichlet Laplacian stiffness matrix on the
anisotropic interior grid `∀ j : Fin d, Fin (anisoInteriorCount l j)` with mesh spacings
`anisoMeshSpacing l`. -/
noncomputable def modelStiffnessMatrix {d : ℕ} (l : Fin d → ℕ) :
    Matrix (∀ j : Fin d, Fin (anisoInteriorCount l j))
      (∀ j : Fin d, Fin (anisoInteriorCount l j)) ℝ :=
  Matrix.multidimDirichletLaplacian (anisoInteriorCount l) (anisoMeshSpacing l)

/-- Definitional unfolding of `modelStiffnessMatrix`. -/
theorem modelStiffnessMatrix_def {d : ℕ} (l : Fin d → ℕ) :
    modelStiffnessMatrix l =
      Matrix.multidimDirichletLaplacian (anisoInteriorCount l) (anisoMeshSpacing l) := by
  rfl

/-- `modelStiffnessMatrix l` is symmetric for every dimension `d` and level vector `l`. -/
theorem isSymm_modelStiffnessMatrix {d : ℕ} (l : Fin d → ℕ) :
    (modelStiffnessMatrix l).IsSymm := by
  rw [modelStiffnessMatrix_def]
  exact Matrix.isSymm_multidimDirichletLaplacian (anisoInteriorCount l) (anisoMeshSpacing l)

/-- `modelStiffnessMatrix l` is symmetric positive definite whenever `1 ≤ d`. -/
theorem posDef_modelStiffnessMatrix {d : ℕ} (hd : 1 ≤ d) (l : Fin d → ℕ) :
    (modelStiffnessMatrix l).PosDef := by
  rw [modelStiffnessMatrix_def]
  exact Matrix.posDef_multidimDirichletLaplacian
    (anisoInteriorCount l) hd (anisoMeshSpacing_pos l)

/-- Sharpness of `1 ≤ d` in `posDef_modelStiffnessMatrix`: at `d = 0`, `modelStiffnessMatrix l` is
the `1 × 1` zero matrix and hence not positive definite. -/
theorem not_posDef_modelStiffnessMatrix_zero (l : Fin 0 → ℕ) :
    ¬ (modelStiffnessMatrix l).PosDef := by
  rw [modelStiffnessMatrix_def]
  exact Matrix.not_posDef_multidimDirichletLaplacian_zero _ _

/-- Constant positive diagonal of `modelStiffnessMatrix l`: at every interior grid node `x`,
`modelStiffnessMatrix l x x = ∑ j : Fin d, 2^{2 l_j + 1}`. -/
@[simp, grind =]
theorem modelStiffnessMatrix_apply_same {d : ℕ} (l : Fin d → ℕ)
    (x : ∀ j : Fin d, Fin (anisoInteriorCount l j)) :
    modelStiffnessMatrix l x x = ∑ j : Fin d, (2 : ℝ) ^ (2 * l j + 1) := by
  rw [modelStiffnessMatrix_def, Matrix.multidimDirichletLaplacian_apply_same]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [anisoMeshSpacing_eq_inv_two_pow, one_div, inv_pow, div_inv_eq_mul, ← pow_mul, mul_comm,
    ← pow_succ, Nat.mul_comm]

/-- Closed-form Dirichlet sine-mode eigenvalue of `modelStiffnessMatrix l` at mode multi-index
`k : ∀ j : Fin d, Fin (anisoInteriorCount l j)`:
`Λ_l(k) = ∑_{j = 0}^{d - 1} 4 · 2^{2 l_j} sin²(((k_j + 1) π) / 2^{l_j + 1})`. -/
noncomputable def modelDirichletEig {d : ℕ} (l : Fin d → ℕ)
    (k : ∀ j : Fin d, Fin (anisoInteriorCount l j)) : ℝ :=
  ∑ j : Fin d,
    4 * (2 : ℝ) ^ (2 * l j) *
      Real.sin ((((k j).1 + 1 : ℝ) * Real.pi) / (2 : ℝ) ^ (l j + 1)) ^ 2

/-- Definitional unfolding of `modelDirichletEig`. -/
theorem modelDirichletEig_def {d : ℕ} (l : Fin d → ℕ)
    (k : ∀ j : Fin d, Fin (anisoInteriorCount l j)) :
    modelDirichletEig l k =
      ∑ j : Fin d,
        4 * (2 : ℝ) ^ (2 * l j) *
          Real.sin ((((k j).1 + 1 : ℝ) * Real.pi) / (2 : ℝ) ^ (l j + 1)) ^ 2 := by
  rfl

/-- `modelDirichletEig l` agrees with `Matrix.multidimDirichletEig` specialized to
`anisoInteriorCount l` and `anisoMeshSpacing l`. -/
theorem modelDirichletEig_eq_multidimDirichletEig {d : ℕ} (l : Fin d → ℕ)
    (k : ∀ j : Fin d, Fin (anisoInteriorCount l j)) :
    modelDirichletEig l k =
      Matrix.multidimDirichletEig (anisoInteriorCount l) (anisoMeshSpacing l) k := by
  rw [modelDirichletEig_def, Matrix.multidimDirichletEig_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [anisoMeshSpacing_eq_inv_two_pow, one_div, inv_inv, ← pow_mul, Matrix.poissonTridiagEig_def]
  have hden : 2 * ((anisoInteriorCount l j : ℝ) + 1) = (2 : ℝ) ^ (l j + 1) := by
    have hnat : ((anisoInteriorCount l j + 1 : ℕ) : ℝ) = ((2 ^ l j : ℕ) : ℝ) :=
      congrArg Nat.cast (anisoInteriorCount_add_one l j)
    push_cast at hnat; rw [hnat, pow_succ']
  rw [hden]; ring

/-- Every Dirichlet sine-mode eigenvalue `modelDirichletEig l k` is strictly positive whenever
`1 ≤ d`. -/
theorem modelDirichletEig_pos {d : ℕ} (hd : 1 ≤ d) (l : Fin d → ℕ)
    (k : ∀ j : Fin d, Fin (anisoInteriorCount l j)) : 0 < modelDirichletEig l k := by
  rw [modelDirichletEig_eq_multidimDirichletEig]
  exact Matrix.multidimDirichletEig_pos hd (anisoMeshSpacing_pos l) k

/-- Exact eigenvector equation for `modelStiffnessMatrix l` in the orthonormal tensor-product
DST-I basis `Matrix.multidimDstOne (anisoInteriorCount l)`. -/
theorem modelStiffnessMatrix_mulVec_dstOne {d : ℕ} (l : Fin d → ℕ)
    (k : ∀ j : Fin d, Fin (anisoInteriorCount l j)) :
    modelStiffnessMatrix l *ᵥ (fun x ↦ Matrix.multidimDstOne (anisoInteriorCount l) x k) =
      modelDirichletEig l k • (fun x ↦ Matrix.multidimDstOne (anisoInteriorCount l) x k) := by
  rw [modelStiffnessMatrix_def, modelDirichletEig_eq_multidimDirichletEig]
  exact Matrix.multidimDirichletLaplacian_mulVec_multidimDstOne _ _ k

/-- **Exact orthonormal tensor-product DST-I diagonalization of `modelStiffnessMatrix l`**:
`modelStiffnessMatrix l = Q_l * diagonal (modelDirichletEig l) * Q_l` where
`Q_l = Matrix.multidimDstOne (anisoInteriorCount l)` is symmetric and orthogonal. -/
theorem modelStiffnessMatrix_eq_dstOne_diagonal {d : ℕ} (l : Fin d → ℕ) :
    modelStiffnessMatrix l =
      Matrix.multidimDstOne (anisoInteriorCount l) * Matrix.diagonal (modelDirichletEig l) *
        Matrix.multidimDstOne (anisoInteriorCount l) := by
  rw [modelStiffnessMatrix_def, funext (modelDirichletEig_eq_multidimDirichletEig l),
    Matrix.multidimDirichletLaplacian_eq_multidimDstOne_mul_diagonal]

end AnisotropicModelStiffness

/-! ### 2. Symmetric Jacobi Diagonal Pre-Scaling and Unit-Energy Initial Guess -/

section DiagonalPreScaling

/-- Symmetrically diagonally pre-scaled finite-difference stiffness matrix
`Â = Tᵀ A T` with `T = Matrix.diagPreScale (modelStiffnessMatrix l)`. -/
noncomputable def preScaledModelMatrix {d : ℕ} (l : Fin d → ℕ) :
    Matrix (∀ j : Fin d, Fin (anisoInteriorCount l j))
      (∀ j : Fin d, Fin (anisoInteriorCount l j)) ℝ :=
  (Matrix.diagPreScale (modelStiffnessMatrix l))ᵀ *
    modelStiffnessMatrix l *
    Matrix.diagPreScale (modelStiffnessMatrix l)

/-- Definitional unfolding of `preScaledModelMatrix`. -/
theorem preScaledModelMatrix_def {d : ℕ} (l : Fin d → ℕ) :
    preScaledModelMatrix l =
      (Matrix.diagPreScale (modelStiffnessMatrix l))ᵀ * modelStiffnessMatrix l *
        Matrix.diagPreScale (modelStiffnessMatrix l) := by rfl

/-- `preScaledModelMatrix l` is symmetric for every `d` and `l`. -/
theorem isSymm_preScaledModelMatrix {d : ℕ} (l : Fin d → ℕ) :
    (preScaledModelMatrix l).IsSymm := by
  rw [Matrix.IsSymm, preScaledModelMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_modelStiffnessMatrix l).eq, Matrix.mul_assoc]

/-- For `1 ≤ d`, the Jacobi diagonal pre-scaling matrix
`Matrix.diagPreScale (modelStiffnessMatrix l)` is invertible. -/
theorem isUnit_diagPreScale_modelStiffnessMatrix {d : ℕ} (hd : 1 ≤ d) (l : Fin d → ℕ) :
    IsUnit (Matrix.diagPreScale (modelStiffnessMatrix l)) :=
  Matrix.isUnit_diagPreScale (posDef_modelStiffnessMatrix hd l)

/-- For `1 ≤ d`, the diagonally pre-scaled stiffness matrix `preScaledModelMatrix l` is symmetric
positive definite. -/
theorem posDef_preScaledModelMatrix {d : ℕ} (hd : 1 ≤ d) (l : Fin d → ℕ) :
    (preScaledModelMatrix l).PosDef := by
  rw [preScaledModelMatrix_def]
  exact Matrix.posDef_diagPreScale_congr (posDef_modelStiffnessMatrix hd l)

/-- **Unit diagonal normalization**: for `1 ≤ d`, every diagonal entry of `preScaledModelMatrix l`
equals `1`. -/
@[simp, grind =] theorem preScaledModelMatrix_apply_same {d : ℕ} (hd : 1 ≤ d) (l : Fin d → ℕ)
    (x : ∀ j : Fin d, Fin (anisoInteriorCount l j)) : preScaledModelMatrix l x x = 1 := by
  rw [preScaledModelMatrix_def]
  exact Matrix.diagPreScale_congr_apply_same (posDef_modelStiffnessMatrix hd l) x

/-- **Pre-scaled linear-system equivalence**: for `1 ≤ d`, a transformed vector `x_hat` solves
`Â *ᵥ x_hat = Tᵀ *ᵥ b` if and only if `x = T *ᵥ x_hat` solves the untransformed system
`A *ᵥ x = b`. -/
theorem preScaledModelMatrix_mulVec_iff {d : ℕ} (hd : 1 ≤ d) (l : Fin d → ℕ)
    (x_hat b : (∀ j : Fin d, Fin (anisoInteriorCount l j)) → ℝ) :
    preScaledModelMatrix l *ᵥ x_hat =
        (Matrix.diagPreScale (modelStiffnessMatrix l))ᵀ *ᵥ b ↔
      modelStiffnessMatrix l *ᵥ
        (Matrix.diagPreScale (modelStiffnessMatrix l) *ᵥ x_hat) = b := by
  let T := Matrix.diagPreScale (modelStiffnessMatrix l)
  have hT : IsUnit T := isUnit_diagPreScale_modelStiffnessMatrix hd l
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT
  have hinv : T⁻¹ *ᵥ (T *ᵥ x_hat) = x_hat := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hdet, Matrix.one_mulVec]
  rw [preScaledModelMatrix_def, ← hinv,
    Matrix.congruence_mulVec_inv_eq_iff hT (modelStiffnessMatrix l) (T *ᵥ x_hat) b, hinv]

/-- Inverse-coordinate form of `preScaledModelMatrix_mulVec_iff`: for `1 ≤ d`, `x` solves
`A *ᵥ x = b` if and only if `x_hat = T⁻¹ *ᵥ x` solves `Â *ᵥ x_hat = Tᵀ *ᵥ b`. -/
theorem preScaledModelMatrix_mulVec_inv_iff {d : ℕ} (hd : 1 ≤ d) (l : Fin d → ℕ)
    (x b : (∀ j : Fin d, Fin (anisoInteriorCount l j)) → ℝ) :
    preScaledModelMatrix l *ᵥ
        ((Matrix.diagPreScale (modelStiffnessMatrix l))⁻¹ *ᵥ x) =
        (Matrix.diagPreScale (modelStiffnessMatrix l))ᵀ *ᵥ b ↔
      modelStiffnessMatrix l *ᵥ x = b := by
  rw [preScaledModelMatrix_def]
  exact Matrix.congruence_mulVec_inv_eq_iff
    (isUnit_diagPreScale_modelStiffnessMatrix hd l) (modelStiffnessMatrix l) x b

/-- **Energy-error equivalence under Jacobi diagonal pre-scaling**: for `1 ≤ d`, the transformed
`Â`-energy norm of `T⁻¹ x - T⁻¹ x_k` equals the untransformed `A`-energy norm of `x - x_k`. -/
theorem energyNorm_preScaledModelMatrix_sub {d : ℕ} (hd : 1 ≤ d) (l : Fin d → ℕ)
    (x x_k : EuclideanSpace ℝ (∀ j : Fin d, Fin (anisoInteriorCount l j))) :
    (preScaledModelMatrix l).energyNorm
        ((Matrix.diagPreScale (modelStiffnessMatrix l))⁻¹.toEuclideanLin x -
          (Matrix.diagPreScale (modelStiffnessMatrix l))⁻¹.toEuclideanLin x_k) =
      (modelStiffnessMatrix l).energyNorm (x - x_k) := by
  rw [preScaledModelMatrix_def]
  exact Matrix.energyNorm_congruence_toEuclideanLin_sub
    (isUnit_diagPreScale_modelStiffnessMatrix hd l) (modelStiffnessMatrix l) x x_k

/-- Rescales a candidate initial iterate `x_tilde : EuclideanSpace ℝ I` by the reciprocal of its
`A`-energy norm: `x⁰ = (‖x_tilde‖_A)⁻¹ • x_tilde`. -/
noncomputable def unitEnergyNormalize {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x_tilde : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  (A.energyNorm x_tilde)⁻¹ • x_tilde

/-- Definitional unfolding of `unitEnergyNormalize`. -/
theorem unitEnergyNormalize_def {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x_tilde : EuclideanSpace ℝ I) :
    unitEnergyNormalize A x_tilde = (A.energyNorm x_tilde)⁻¹ • x_tilde := by rfl

/-- Normalizing the zero vector yields zero. -/
@[simp, grind =] theorem unitEnergyNormalize_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : unitEnergyNormalize A 0 = 0 := by simp [unitEnergyNormalize_def]

/-- **Unit-energy normalization**: for any symmetric positive definite matrix `A` and nonzero
vector `x_tilde ≠ 0`, `unitEnergyNormalize A x_tilde` has exact `A`-energy norm `1`. -/
theorem energyNorm_unitEnergyNormalize {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {x_tilde : EuclideanSpace ℝ I} (hx : x_tilde ≠ 0) :
    A.energyNorm (unitEnergyNormalize A x_tilde) = 1 := by
  have hne : A.energyNorm x_tilde ≠ 0 := (Matrix.energyNorm_eq_zero_iff hA).not.mpr hx
  have hnn : 0 ≤ A.energyNorm x_tilde := A.energyNorm_nonneg x_tilde
  rw [unitEnergyNormalize_def, Matrix.energyNorm_smul hA, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg hnn, inv_mul_cancel₀ hne]

end DiagonalPreScaling

/-! ### 3. Anisotropic `(L₀, 1, …, 1)` Reaction-Shift Reduction and Strict Conditioning Bound -/

section AnisotropicReactionShift

/-- Extreme anisotropic level vector `(L₀, 1, …, 1) : Fin (d + 1) → ℕ` in total dimension
`D = d + 1`, with level `L₀` along axis `0` and `1` along all `d = D - 1` transverse axes. -/
@[expose] def anisoExtremeLevel (d L₀ : ℕ) : Fin (d + 1) → ℕ := Fin.cons L₀ (fun _ ↦ 1)

/-- Definitional unfolding of `anisoExtremeLevel`. -/
theorem anisoExtremeLevel_def (d L₀ : ℕ) :
    anisoExtremeLevel d L₀ = Fin.cons L₀ (fun _ ↦ 1) := by rfl

/-- Coordinate `0` of `anisoExtremeLevel d L₀` equals `L₀`. -/
@[simp, grind =] theorem anisoExtremeLevel_zero (d L₀ : ℕ) :
    anisoExtremeLevel d L₀ 0 = L₀ := by rfl

/-- Every positive coordinate `r.succ` of `anisoExtremeLevel d L₀` equals `1`. -/
@[simp, grind =] theorem anisoExtremeLevel_succ (d L₀ : ℕ) (r : Fin d) :
    anisoExtremeLevel d L₀ r.succ = 1 := by rfl

/-- For `1 ≤ L`, the extreme anisotropic level vector `anisoExtremeLevel d L` belongs to layer `0`
of the `(d + 1)`-dimensional combination technique at level `L`. -/
theorem anisoExtremeLevel_mem_combiLayerLevels_zero {d L : ℕ} (hL : 1 ≤ L) :
    anisoExtremeLevel d L ∈ combiLayerLevels (d + 1) L 0 := by
  rw [mem_combiLayerLevels]
  refine ⟨fun j ↦ Fin.cases hL (fun _ ↦ le_rfl) j, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [anisoExtremeLevel_zero, anisoExtremeLevel_succ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Interior node counts of `anisoExtremeLevel d L₀` equal `Fin.cons (2 ^ L₀ - 1) (fun _ ↦ 1)`. -/
theorem anisoInteriorCount_anisoExtremeLevel (d L₀ : ℕ) :
    anisoInteriorCount (anisoExtremeLevel d L₀) = Fin.cons (2 ^ L₀ - 1) (fun _ : Fin d ↦ 1) := by
  funext j
  exact Fin.cases rfl (fun _ ↦ rfl) j

/-- Directional mesh spacings of `anisoExtremeLevel d L₀` equal
`Fin.cons (2^{-L₀}) (fun _ ↦ 1 / 2)`. -/
theorem anisoMeshSpacing_anisoExtremeLevel (d L₀ : ℕ) :
    anisoMeshSpacing (anisoExtremeLevel d L₀) =
      Fin.cons ((2 : ℝ) ^ (-(L₀ : ℤ))) (fun _ : Fin d ↦ (1 / 2 : ℝ)) := by
  funext j
  refine Fin.cases rfl (fun r ↦ ?_) j
  simp only [anisoMeshSpacing_def, anisoExtremeLevel_succ, Fin.cons_succ]
  norm_num

/-- Canonical equivalence between the interior grid of `anisoExtremeLevel d L₀` and the 1D grid
`Fin (2 ^ L₀ - 1)`, projecting onto coordinate `0` and embedding `i ↦ (i, 0, …, 0)`. -/
def anisoExtremeGridEquiv (d L₀ : ℕ) :
    (∀ j : Fin (d + 1), Fin (anisoInteriorCount (anisoExtremeLevel d L₀) j)) ≃
      Fin (2 ^ L₀ - 1) where
  toFun x := x 0
  invFun i :=
    Fin.cons (α := fun j ↦ Fin (anisoInteriorCount (anisoExtremeLevel d L₀) j)) i
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩)
  left_inv x := by
    funext j
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · simp
    · change (⟨0, Nat.zero_lt_one⟩ : Fin 1) = x r.succ
      exact Subsingleton.elim _ _
  right_inv _ := rfl

/-- Definitional forward map of `anisoExtremeGridEquiv`. -/
theorem anisoExtremeGridEquiv_def (d L₀ : ℕ) :
    ⇑(anisoExtremeGridEquiv d L₀) = fun x ↦ x 0 := by
  ext x
  rfl

/-- Evaluation of `anisoExtremeGridEquiv d L₀` projects onto coordinate `0`. -/
@[simp, grind =]
theorem anisoExtremeGridEquiv_apply (d L₀ : ℕ)
    (x : ∀ j : Fin (d + 1), Fin (anisoInteriorCount (anisoExtremeLevel d L₀) j)) :
    anisoExtremeGridEquiv d L₀ x = x 0 := by
  rfl

/-- Inverse evaluation of `anisoExtremeGridEquiv d L₀` embeds `i` as `(i, 0, …, 0)`. -/
@[simp, grind =]
theorem anisoExtremeGridEquiv_symm_apply (d L₀ : ℕ) (i : Fin (2 ^ L₀ - 1)) (j : Fin (d + 1)) :
    (anisoExtremeGridEquiv d L₀).symm i j =
      Fin.cons (n := d) (α := fun k ↦ Fin (anisoInteriorCount (anisoExtremeLevel d L₀) k)) i
        (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) j := by
  rfl

private lemma multidimDirichletLaplacian_submatrix_cast {n : ℕ} {m m' : Fin n → ℕ} (hm : m = m')
    {h h' : Fin n → ℝ} (hh : h = h') :
    (Matrix.multidimDirichletLaplacian m h).submatrix
        (fun x j ↦ Fin.cast (congr_fun hm.symm j) (x j))
        (fun x j ↦ Fin.cast (congr_fun hm.symm j) (x j)) =
      Matrix.multidimDirichletLaplacian m' h' := by
  subst hm; subst hh; rfl

private lemma spectralCond_multidimDirichletLaplacian_congr {n : ℕ} {m m' : Fin n → ℕ}
    (hm : m = m') {h h' : Fin n → ℝ} (hh : h = h') (hn : 1 ≤ n)
    (hh_pos : ∀ j, 0 < h j) (hh'_pos : ∀ j, 0 < h' j) :
    (Matrix.posDef_multidimDirichletLaplacian m hn hh_pos).spectralCond =
      (Matrix.posDef_multidimDirichletLaplacian m' hn hh'_pos).spectralCond := by
  subst hm; subst hh; rfl

/-- **Exact `(L₀, 1, …, 1)` reaction-shift stiffness reduction**: reindexing
`modelStiffnessMatrix (anisoExtremeLevel d L₀)` along `(anisoExtremeGridEquiv d L₀).symm` (which
aligns with `(Matrix.anisoOneGridEquiv (2 ^ L₀ - 1) d).symm` via
`anisoInteriorCount_anisoExtremeLevel`) yields the 1D Dirichlet Laplacian
`Matrix.dirichletLaplacian1D (2 ^ L₀ - 1) (2^{-L₀})` plus the diagonal reaction shift
`(8 * d) • 1` (`8 (D - 1) I` in total dimension `D = d + 1`). -/
theorem modelStiffnessMatrix_anisoExtremeLevel_submatrix (d L₀ : ℕ) :
    (modelStiffnessMatrix (anisoExtremeLevel d L₀)).submatrix
        (anisoExtremeGridEquiv d L₀).symm (anisoExtremeGridEquiv d L₀).symm =
      Matrix.dirichletLaplacian1D (2 ^ L₀ - 1) ((2 : ℝ) ^ (-(L₀ : ℤ))) +
        ((8 : ℝ) * (d : ℝ)) • 1 := by
  have hm := anisoInteriorCount_anisoExtremeLevel d L₀
  have hh := anisoMeshSpacing_anisoExtremeLevel d L₀
  let castGrid :
      (∀ j : Fin (d + 1), Fin (Fin.cons (α := fun _ ↦ ℕ) (2 ^ L₀ - 1) (fun _ ↦ 1) j)) →
        ∀ j : Fin (d + 1), Fin (anisoInteriorCount (anisoExtremeLevel d L₀) j) :=
    fun x j ↦ Fin.cast (congr_fun hm.symm j) (x j)
  have hcomp :
      (anisoExtremeGridEquiv d L₀).symm =
        castGrid ∘ (Matrix.anisoOneGridEquiv (2 ^ L₀ - 1) d).symm := by
    funext i j
    simp only [Function.comp_apply, castGrid, anisoExtremeGridEquiv_symm_apply,
      Matrix.anisoOneGridEquiv_symm_apply]
    exact Fin.cases rfl (fun _ ↦ rfl) j
  rw [modelStiffnessMatrix_def, hcomp, ← Matrix.submatrix_submatrix,
    multidimDirichletLaplacian_submatrix_cast hm hh,
    Matrix.multidimDirichletLaplacian_submatrix_anisoOneGridEquiv]

/-- **Weak conditioning bound for `modelStiffnessMatrix (anisoExtremeLevel d L₀)`**: for all `d`
and `1 ≤ L₀`, the spectral condition number of the `(d + 1)`-dimensional stiffness matrix at
levels `(L₀, 1, …, 1)` does not exceed that of the 1D Dirichlet Laplacian with `2 ^ L₀ - 1`
interior nodes. -/
theorem spectralCond_modelStiffnessMatrix_anisoExtremeLevel_le (d : ℕ) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) :
    (posDef_modelStiffnessMatrix (Nat.succ_pos d) (anisoExtremeLevel d L₀)).spectralCond ≤
      (Matrix.posDef_dirichletLaplacian1D (2 ^ L₀ - 1)
        (by positivity : ((2 : ℝ) ^ (-(L₀ : ℤ))) ≠ 0)).spectralCond := by
  have h2 : 2 ^ 1 ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by decide) hL₀
  have hh₀ : (0 : ℝ) < (2 : ℝ) ^ (-(L₀ : ℤ)) := by positivity
  exact (spectralCond_multidimDirichletLaplacian_congr
    (anisoInteriorCount_anisoExtremeLevel d L₀) (anisoMeshSpacing_anisoExtremeLevel d L₀)
    (Nat.succ_pos d) (anisoMeshSpacing_pos (anisoExtremeLevel d L₀))
    (Fin.cases (motive := fun j ↦
      0 < Fin.cons (α := fun _ ↦ ℝ) ((2 : ℝ) ^ (-(L₀ : ℤ))) (fun _ ↦ (1 / 2 : ℝ)) j)
      hh₀ (fun _ ↦ by norm_num))).trans_le
    (Matrix.spectralCond_multidimDirichletLaplacian_anisoOne_le d (by omega) hh₀)

/-- **Strict conditioning improvement for `modelStiffnessMatrix (anisoExtremeLevel d L₀)`**:
whenever `1 ≤ d` (`D = d + 1 ≥ 2`) and `2 ≤ L₀` (`2 ^ L₀ - 1 ≥ 3` interior points), the positive
reaction shift `8 d • 1` strictly decreases the spectral condition number relative to the 1D
Dirichlet Laplacian. -/
theorem spectralCond_modelStiffnessMatrix_anisoExtremeLevel_lt {d L₀ : ℕ} (hd : 1 ≤ d)
    (hL₀ : 2 ≤ L₀) :
    (posDef_modelStiffnessMatrix (Nat.succ_pos d) (anisoExtremeLevel d L₀)).spectralCond <
      (Matrix.posDef_dirichletLaplacian1D (2 ^ L₀ - 1)
        (by positivity : ((2 : ℝ) ^ (-(L₀ : ℤ))) ≠ 0)).spectralCond := by
  have h4 : 2 ^ 2 ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by decide) hL₀
  have hh₀ : (0 : ℝ) < (2 : ℝ) ^ (-(L₀ : ℤ)) := by positivity
  exact (spectralCond_multidimDirichletLaplacian_congr
    (anisoInteriorCount_anisoExtremeLevel d L₀) (anisoMeshSpacing_anisoExtremeLevel d L₀)
    (Nat.succ_pos d) (anisoMeshSpacing_pos (anisoExtremeLevel d L₀))
    (Fin.cases (motive := fun j ↦
      0 < Fin.cons (α := fun _ ↦ ℝ) ((2 : ℝ) ^ (-(L₀ : ℤ))) (fun _ ↦ (1 / 2 : ℝ)) j)
      hh₀ (fun _ ↦ by norm_num))).trans_lt
    (Matrix.spectralCond_multidimDirichletLaplacian_anisoOne_lt hd (by omega) hh₀)

/-- Sharpness of `1 ≤ d` in `spectralCond_modelStiffnessMatrix_anisoExtremeLevel_lt`: at `d = 0`
(total dimension `D = 1`, zero transverse axes), the reaction shift vanishes and the spectral
condition numbers are equal. -/
theorem spectralCond_modelStiffnessMatrix_anisoExtremeLevel_zero_eq (L₀ : ℕ) :
    (posDef_modelStiffnessMatrix (Nat.succ_pos 0) (anisoExtremeLevel 0 L₀)).spectralCond =
      (Matrix.posDef_dirichletLaplacian1D (2 ^ L₀ - 1)
        (by positivity : ((2 : ℝ) ^ (-(L₀ : ℤ))) ≠ 0)).spectralCond := by
  let hM := posDef_modelStiffnessMatrix (Nat.succ_pos 0) (anisoExtremeLevel 0 L₀)
  let h1D := Matrix.posDef_dirichletLaplacian1D (2 ^ L₀ - 1)
    (by positivity : ((2 : ℝ) ^ (-(L₀ : ℤ))) ≠ 0)
  let e := (anisoExtremeGridEquiv 0 L₀).symm
  have hsub := modelStiffnessMatrix_anisoExtremeLevel_submatrix 0 L₀
  simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero] at hsub
  rw [← hM.spectralCond_submatrix_equiv e]
  have hcongr : ∀ {B₁ B₂ : Matrix (Fin (2 ^ L₀ - 1)) (Fin (2 ^ L₀ - 1)) ℝ}
      (h₁ : B₁.PosDef) (h₂ : B₂.PosDef), B₁ = B₂ → h₁.spectralCond = h₂.spectralCond := by
    intro B₁ B₂ h₁ h₂ hB; subst hB; rfl
  exact hcongr (hM.submatrix e.injective) h1D hsub

end AnisotropicReactionShift

end Papers.arxiv_2110_11211
