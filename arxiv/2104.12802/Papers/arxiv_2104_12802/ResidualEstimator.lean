module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Chellappa, Lihong Feng, Valentin de
   la Rubia, Peter Benner, "Inf-Sup-Constant-Free State Error Estimator for Model Order
   Reduction of Parametric Systems in Electromagnetics", arXiv:2104.12802 (v3),
   https://arxiv.org/abs/2104.12802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_12802.ParametricSystem
public import PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov

/-!
# Residual-System Reduced-Order State Error Estimator

This module formalizes the residual-system reduced-order state error estimator $\tilde{e}$ and
its rigorous reliability and degeneracy theory from Section 3 (`sec:new_erest`,
`subsec:comp_errest`, Remarks 2–3, Algorithm 1 Step 9) and the right-hand side scaling invariance
remark from Section 5 (Remark 4) of Chellappa, Feng, de la Rubia, and Benner
(`arXiv:2104.12802v3`), proved under standard Lean axioms.

## Main declarations

- `IsResidualRomSol`, `isResidualRomSol_def`, `isResidualRomSol_iff`,
  `isResidualRomSol_iff_mulVec`, `isResidualRomSol_eq_inv_iff`,
  `existsUnique_isResidualRomSol_of_isUnit`, `liftReducedVec_isResidualRomSol_eq`,
  `isFomSol_linearResidual_error`, `galerkinRhs_residualOfEstimator_eq_zero`.
- `norm_error_sub_le_proposed_and_le_add`, `norm_error_sub_le_proposed_and_le_add_realEmbed`,
  `residualOfEstimator_eq_toEuclideanLin_error`, `sub_estimator_eq_inv_residualOfEstimator`,
  `proposedEstimator_eq_error_norm_of_residualOfEstimator_eq_zero`,
  `norm_sub_estimator_sandwich_singularValues`,
  `norm_error_sub_le_add_inv_minSingularValue_mul_norm_resOfEst`.
- `inv_toEuclideanLin_linearResidual_eq`, `error_eq_inv_rhs_sub_liftReducedVec`,
  `error_sub_two_basis_diff_eq`, `liftReducedVec_galerkinRhs_eq_of_mem_range`,
  `liftReducedVec_eq_error_of_mem_range`, `exact_estimator_of_x_mem_range_and_subspace`.
- `proposedEstimator_eq_zero_of_range_le`, `proposedEstimator_eq_zero_of_eq`,
  `proposedEstimator_eq_zero_of_range_sub_and_le_sup`.
- `isFomSol_smul_right`, `isGalerkinRomSol_smul_right`, `liftReducedVec_smul`,
  `linearResidual_smul`, `isResidualRomSol_smul`,
  `rhs_scaling_recovery_and_effectivity_invariant`, `multiInput_rhs_scaling_invariance`.
- `exists_residualEstimator_exact_and_collapse_witness_fin_two`.

## Source correspondence

- `InfSup_Free_Error_Estimation_MPITemplate.tex`
  (`arXiv:2104.12802v3`):
  - Eqs. (`eq:sys_resi`), (`eq:rom_sys_resi`), (`eq:err_prop`):
    `isFomSol_linearResidual_error`, `IsResidualRomSol`, `isResidualRomSol_def`,
    `isResidualRomSol_iff`, `isResidualRomSol_iff_mulVec`, `isResidualRomSol_eq_inv_iff`,
    `existsUnique_isResidualRomSol_of_isUnit`, `liftReducedVec_isResidualRomSol_eq`.
  - Theorem 1 (`thm:errestm_rigor`, `eq:err_bound`) & Remark 2:
    `norm_error_sub_le_proposed_and_le_add`,
    `norm_error_sub_le_proposed_and_le_add_realEmbed`.
  - Algorithm 1 Step 9 residual-of-residual indicator `r_e = r - A ẽ`:
    `galerkinRhs_residualOfEstimator_eq_zero`, `residualOfEstimator_eq_toEuclideanLin_error`,
    `sub_estimator_eq_inv_residualOfEstimator`,
    `proposedEstimator_eq_error_norm_of_residualOfEstimator_eq_zero`,
    `norm_sub_estimator_sandwich_singularValues`,
    `norm_error_sub_le_add_inv_minSingularValue_mul_norm_resOfEst`.
  - Sec. `\label{subsec:comp_errest}`, Eqs. (`eq:trj_e`), (`eq:trj_e2`), (`eq:Ve`):
    `inv_toEuclideanLin_linearResidual_eq`, `error_eq_inv_rhs_sub_liftReducedVec`,
    `error_sub_two_basis_diff_eq`, `liftReducedVec_galerkinRhs_eq_of_mem_range`,
    `liftReducedVec_eq_error_of_mem_range`, `exact_estimator_of_x_mem_range_and_subspace`.
  - Theorem 2 (collapse when `V_e = V` or `range V_e ≤ range V`):
    `proposedEstimator_eq_zero_of_range_le`, `proposedEstimator_eq_zero_of_eq`,
    `proposedEstimator_eq_zero_of_range_sub_and_le_sup`.
  - Sec. `\label{sec:numer}` Remark 4 (RHS scaling invariance):
    `rhs_scaling_recovery_and_effectivity_invariant`, `multiInput_rhs_scaling_invariance`.
  - Remark 3 & non-vacuity witness on `Fin 2` over `ℂ`:
    `exists_residualEstimator_exact_and_collapse_witness_fin_two`.

## Formalization Notes

None for the Section 3 and Remark 4 statements formalized in this module (making explicit the
invertibility `IsUnit (galerkinMatrix A V_e)` and `IsUnit A` assumptions used in the
paper's inverse formulas, and `[NeZero n]` for the indexed minimal singular value).
-/

public section

namespace Papers.arxiv_2104_12802

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Residual Full-Order System, Residual ROM, and Proposed Estimator -/

section ResidualRom

/-- **Residual full-order equation**: when `A x = b`, the state error
`e = x - xHat` satisfies the residual system `A e = r = A.linearResidual b xHat`. -/
theorem isFomSol_linearResidual_error {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} {b x : EuclideanSpace 𝕜 n} (hx : IsFomSol A b x)
    (xHat : EuclideanSpace 𝕜 n) :
    IsFomSol A (A.linearResidual b xHat) (x - xHat) :=
  isFomSol_iff.mpr (linearResidual_eq_toEuclideanLin_error hx xHat).symm

/-- **Residual reduced-order model solution predicate**:
$\tilde{A} z_e = \tilde{r}$, where $\tilde{A} = V_e^{\top} A V_e$ and
$\tilde{r} = V_e^{\top} r$ with $r = b - A \hat{x}$. The lifted vector
$\tilde{e} = V_e z_e = \mathrm{liftReducedVec}\ V_e\ z_e$ gives the proposed estimator
$\|\tilde{e}\|$. -/
def IsResidualRomSol {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype ell]
    [DecidableEq ell] [RCLike 𝕜] (A : Matrix n n 𝕜) (b xHat : EuclideanSpace 𝕜 n)
    (V_e : Matrix n ell 𝕜) (z_e : EuclideanSpace 𝕜 ell) : Prop :=
  IsGalerkinRomSol A (A.linearResidual b xHat) V_e z_e

/-- Definitional unfolding of `IsResidualRomSol`. -/
theorem isResidualRomSol_def {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype ell]
    [DecidableEq ell] [RCLike 𝕜] (A : Matrix n n 𝕜) (b xHat : EuclideanSpace 𝕜 n)
    (V_e : Matrix n ell 𝕜) (z_e : EuclideanSpace 𝕜 ell) :
    IsResidualRomSol A b xHat V_e z_e ↔
      IsGalerkinRomSol A (A.linearResidual b xHat) V_e z_e := by
  rfl

/-- Characterization of `IsResidualRomSol` in `EuclideanSpace 𝕜 ell`. -/
@[simp, grind =]
theorem isResidualRomSol_iff {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype ell]
    [DecidableEq ell] [RCLike 𝕜] {A : Matrix n n 𝕜} {b xHat : EuclideanSpace 𝕜 n}
    {V_e : Matrix n ell 𝕜} {z_e : EuclideanSpace 𝕜 ell} :
    IsResidualRomSol A b xHat V_e z_e ↔
      (galerkinMatrix A V_e).toEuclideanLin z_e = galerkinRhs (A.linearResidual b xHat) V_e :=
  isResidualRomSol_def A b xHat V_e z_e |>.trans isGalerkinRomSol_iff

/-- Matrix-vector characterization of `IsResidualRomSol`. -/
theorem isResidualRomSol_iff_mulVec {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype ell]
    [DecidableEq ell] [RCLike 𝕜] {A : Matrix n n 𝕜} {b xHat : EuclideanSpace 𝕜 n}
    {V_e : Matrix n ell 𝕜} {z_e : EuclideanSpace 𝕜 ell} :
    IsResidualRomSol A b xHat V_e z_e ↔
      galerkinMatrix A V_e *ᵥ z_e.ofLp = V_eᵀ *ᵥ (A.linearResidual b xHat).ofLp :=
  (isResidualRomSol_def A b xHat V_e z_e).trans isGalerkinRomSol_iff_mulVec

/-- When `galerkinMatrix A V_e` is invertible, `IsResidualRomSol A b xHat V_e z_e` holds iff
`z_e = (galerkinMatrix A V_e)⁻¹.toEuclideanLin (galerkinRhs (A.linearResidual b xHat) V_e)`. -/
theorem isResidualRomSol_eq_inv_iff {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype ell]
    [DecidableEq ell] [RCLike 𝕜] {A : Matrix n n 𝕜} {b xHat : EuclideanSpace 𝕜 n}
    {V_e : Matrix n ell 𝕜} (hA_e : IsUnit (galerkinMatrix A V_e))
    {z_e : EuclideanSpace 𝕜 ell} :
    IsResidualRomSol A b xHat V_e z_e ↔
      z_e =
        (galerkinMatrix A V_e)⁻¹.toEuclideanLin (galerkinRhs (A.linearResidual b xHat) V_e) :=
  (isResidualRomSol_def A b xHat V_e z_e).trans (isGalerkinRomSol_eq_inv_iff hA_e)

/-- When `galerkinMatrix A V_e` is invertible, there is a unique residual ROM solution `z_e`. -/
theorem existsUnique_isResidualRomSol_of_isUnit {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype ell] [DecidableEq ell] [RCLike 𝕜] {A : Matrix n n 𝕜}
    (b xHat : EuclideanSpace 𝕜 n) {V_e : Matrix n ell 𝕜}
    (hA_e : IsUnit (galerkinMatrix A V_e)) :
    ∃! z_e : EuclideanSpace 𝕜 ell, IsResidualRomSol A b xHat V_e z_e := by
  refine ⟨(galerkinMatrix A V_e)⁻¹.toEuclideanLin (galerkinRhs (A.linearResidual b xHat) V_e),
    (isResidualRomSol_eq_inv_iff hA_e).mpr rfl, ?_⟩
  intro z_e hze
  exact (isResidualRomSol_eq_inv_iff hA_e).mp hze

/-- Explicit lifted formula for $\tilde{e} = V_e \tilde{A}^{-1} V_e^{\top} r$ when
`galerkinMatrix A V_e` is invertible. -/
theorem liftReducedVec_isResidualRomSol_eq {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype ell] [DecidableEq ell] [RCLike 𝕜] {A : Matrix n n 𝕜} {b xHat : EuclideanSpace 𝕜 n}
    {V_e : Matrix n ell 𝕜} (hA_e : IsUnit (galerkinMatrix A V_e))
    {z_e : EuclideanSpace 𝕜 ell} (hze : IsResidualRomSol A b xHat V_e z_e) :
    liftReducedVec V_e z_e =
      liftReducedVec V_e
        ((galerkinMatrix A V_e)⁻¹.toEuclideanLin (galerkinRhs (A.linearResidual b xHat) V_e)) :=
  congrArg (liftReducedVec V_e) ((isResidualRomSol_eq_inv_iff hA_e).mp hze)

/-- **Galerkin orthogonality for the residual-of-residual (`r_e`)**: for any solution `z_e` to
the residual ROM, $V_e^{\top} r_e = 0$ where $r_e = r - A \tilde{e}$. -/
theorem galerkinRhs_residualOfEstimator_eq_zero {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype ell] [DecidableEq ell] [RCLike 𝕜] {A : Matrix n n 𝕜} {b xHat : EuclideanSpace 𝕜 n}
    {V_e : Matrix n ell 𝕜} {z_e : EuclideanSpace 𝕜 ell}
    (hze : IsResidualRomSol A b xHat V_e z_e) :
    galerkinRhs (A.linearResidual (A.linearResidual b xHat) (liftReducedVec V_e z_e)) V_e = 0 :=
  galerkinRhs_linearResidual_eq_zero ((isResidualRomSol_def A b xHat V_e z_e).mp hze)

end ResidualRom

/-! ### 2. Rigorous Error Bounds (Theorem 1, Remark 2) and `r_e` Singular-Value Sandwich -/

section RigorousBounds

private lemma norm_sub_le_and_le_norm_add {E : Type*} [SeminormedAddCommGroup E] (e eTilde : E) :
    0 ≤ ‖e - eTilde‖ ∧ ‖eTilde‖ - ‖e - eTilde‖ ≤ ‖e‖ ∧ ‖e‖ ≤ ‖eTilde‖ + ‖e - eTilde‖ := by
  refine ⟨norm_nonneg _, ?_, ?_⟩
  · have h : ‖eTilde‖ - ‖e‖ ≤ ‖e - eTilde‖ := by
      simpa only [norm_sub_rev] using norm_sub_norm_le eTilde e
    linarith
  · calc
      ‖e‖ = ‖eTilde + (e - eTilde)‖ := by rw [add_sub_cancel]
      _ ≤ ‖eTilde‖ + ‖e - eTilde‖ := norm_add_le _ _

/-- **Triangle-inequality error envelope**: over any `RCLike` scalar field `𝕜` (covering both
real and complex projection matrices `V`, `V_e`), for any state `x`, reduced approximation
`liftReducedVec V z`, and residual-ROM lift `liftReducedVec V_e z_e`, the error
`e := x - liftReducedVec V z` and estimator `eTilde := liftReducedVec V_e z_e` satisfy
`‖eTilde‖ - γ ≤ ‖e‖ ≤ ‖eTilde‖ + γ` with `γ := ‖e - eTilde‖ ≥ 0`. -/
theorem norm_error_sub_le_proposed_and_le_add {n r ell 𝕜 : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype ell] [DecidableEq ell] [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) (z : EuclideanSpace 𝕜 r)
    (V_e : Matrix n ell 𝕜) (z_e : EuclideanSpace 𝕜 ell) :
    let e := x - liftReducedVec V z
    let eTilde := liftReducedVec V_e z_e
    let γ := ‖e - eTilde‖
    0 ≤ γ ∧ ‖eTilde‖ - γ ≤ ‖e‖ ∧ ‖e‖ ≤ ‖eTilde‖ + γ :=
  norm_sub_le_and_le_norm_add (x - liftReducedVec V z) (liftReducedVec V_e z_e)

/-- Real-projection-embedded specialization of the triangle-inequality error envelope over `ℂ` for
real bases `V : Matrix n r ℝ` and `V_e : Matrix n ell ℝ` embedded via `realEmbedMatrix`. -/
theorem norm_error_sub_le_proposed_and_le_add_realEmbed {n r ell : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype ell] [DecidableEq ell]
    (x : EuclideanSpace ℂ n) (V : Matrix n r ℝ) (z : EuclideanSpace ℂ r)
    (V_e : Matrix n ell ℝ) (z_e : EuclideanSpace ℂ ell) :
    let e := x - liftReducedVec (realEmbedMatrix V) z
    let eTilde := liftReducedVec (realEmbedMatrix V_e) z_e
    let γ := ‖e - eTilde‖
    0 ≤ γ ∧ ‖eTilde‖ - γ ≤ ‖e‖ ∧ ‖e‖ ≤ ‖eTilde‖ + γ :=
  norm_error_sub_le_proposed_and_le_add x (realEmbedMatrix V) z (realEmbedMatrix V_e) z_e

/-- **Residual-of-residual identity**: when `A x = b`, the residual
`r_e := r - A eTilde = A.linearResidual (A.linearResidual b xHat) eTilde` equals
`A ((x - xHat) - eTilde)`. -/
theorem residualOfEstimator_eq_toEuclideanLin_error {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} {b x : EuclideanSpace 𝕜 n} (hx : IsFomSol A b x)
    (xHat eTilde : EuclideanSpace 𝕜 n) :
    A.linearResidual (A.linearResidual b xHat) eTilde = A.toEuclideanLin ((x - xHat) - eTilde) :=
  linearResidual_eq_toEuclideanLin_error (isFomSol_linearResidual_error hx xHat) eTilde

/-- Inverted residual-of-residual identity: for invertible `A` and exact FOM solution `A x = b`,
`(x - xHat) - eTilde = A⁻¹.toEuclideanLin (A.linearResidual (A.linearResidual b xHat) eTilde)`. -/
theorem sub_estimator_eq_inv_residualOfEstimator {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) {b x : EuclideanSpace 𝕜 n}
    (hx : IsFomSol A b x) (xHat eTilde : EuclideanSpace 𝕜 n) :
    (x - xHat) - eTilde =
      A⁻¹.toEuclideanLin (A.linearResidual (A.linearResidual b xHat) eTilde) :=
  error_eq_inv_linearResidual hA (isFomSol_linearResidual_error hx xHat) eTilde

/-- If `A` is invertible, `A x = b`, and the residual-of-residual `r_e` vanishes, then
`eTilde = x - xHat` and `‖eTilde‖ = ‖x - xHat‖`. -/
theorem proposedEstimator_eq_error_norm_of_residualOfEstimator_eq_zero {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) {b x : EuclideanSpace 𝕜 n}
    (hx : IsFomSol A b x) {xHat eTilde : EuclideanSpace 𝕜 n}
    (hr : A.linearResidual (A.linearResidual b xHat) eTilde = 0) :
    eTilde = x - xHat ∧ ‖eTilde‖ = ‖x - xHat‖ := by
  have hdiff : (x - xHat) - eTilde = 0 := by
    rw [sub_estimator_eq_inv_residualOfEstimator hA hx xHat eTilde, hr, map_zero]
  have heq : eTilde = x - xHat := (sub_eq_zero.mp hdiff).symm
  exact ⟨heq, congrArg norm heq⟩

/-- **Singular-value sandwich for the residual-of-residual error `e - eTilde`**: for nonsingular
`A : Matrix (Fin n) (Fin n) 𝕜` with `[NeZero n]` and FOM solution `A x = b`,
$$\sigma_{\max}(A)^{-1} \|r_e\|_2 \le \|(x - \hat{x}) - \tilde{e}\|_2
\le \sigma_{\min}(A)^{-1} \|r_e\|_2.$$ -/
theorem norm_sub_estimator_sandwich_singularValues {n : ℕ} {𝕜 : Type*} [NeZero n] [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b x : EuclideanSpace 𝕜 (Fin n)}
    (hx : IsFomSol A b x) (xHat eTilde : EuclideanSpace 𝕜 (Fin n)) :
    ((toEuclideanLin A).singularValues 0)⁻¹ *
        ‖A.linearResidual (A.linearResidual b xHat) eTilde‖ ≤ ‖(x - xHat) - eTilde‖ ∧
      ‖(x - xHat) - eTilde‖ ≤
        ((toEuclideanLin A).singularValues (n - 1))⁻¹ *
          ‖A.linearResidual (A.linearResidual b xHat) eTilde‖ := by
  have hs := norm_sub_sandwich_singularValues hA (isFomSol_linearResidual_error hx xHat) eTilde
  refine ⟨hs.2.2.1, ?_⟩
  simpa only [stdErrorEstimator_def] using hs.2.2.2

/-- **Residual-of-residual singular-value reliability bound**: bounding `γ = ‖e - eTilde‖`
by `σ_min(A)⁻¹ * ‖r_e‖` gives
`‖eTilde‖ - σ_min(A)⁻¹ * ‖r_e‖ ≤ ‖e‖ ≤ ‖eTilde‖ + σ_min(A)⁻¹ * ‖r_e‖`. -/
theorem norm_error_sub_le_add_inv_minSingularValue_mul_norm_resOfEst
    {n r ell : ℕ} {𝕜 : Type*} [NeZero n] [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A)
    {b x : EuclideanSpace 𝕜 (Fin n)} (hx : IsFomSol A b x)
    (V : Matrix (Fin n) (Fin r) 𝕜) (z : EuclideanSpace 𝕜 (Fin r))
    (V_e : Matrix (Fin n) (Fin ell) 𝕜) (z_e : EuclideanSpace 𝕜 (Fin ell)) :
    let e := x - liftReducedVec V z
    let eTilde := liftReducedVec V_e z_e
    let r_e := A.linearResidual (A.linearResidual b (liftReducedVec V z)) eTilde
    let δ_e := ((toEuclideanLin A).singularValues (n - 1))⁻¹ * ‖r_e‖
    ‖eTilde‖ - δ_e ≤ ‖e‖ ∧ ‖e‖ ≤ ‖eTilde‖ + δ_e := by
  have h1 := norm_error_sub_le_proposed_and_le_add x V z V_e z_e
  have hγ := (norm_sub_estimator_sandwich_singularValues hA hx (liftReducedVec V z)
    (liftReducedVec V_e z_e)).2
  exact ⟨by linarith [h1.2.1, hγ], by linarith [h1.2.2, hγ]⟩

end RigorousBounds

/-! ### 3. Trajectory Decomposition (`eq:trj_e`, `eq:trj_e2`) and Exactness on `range V_e` -/

section TrajectoryAndExactness

/-- Action of `A⁻¹` on the residual `r = b - A xHat` simplifies to `A⁻¹ b - xHat`. -/
theorem inv_toEuclideanLin_linearResidual_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (b xHat : EuclideanSpace 𝕜 n) :
    A⁻¹.toEuclideanLin (A.linearResidual b xHat) = A⁻¹.toEuclideanLin b - xHat := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.linearResidual_def, map_sub]
  change A⁻¹ *ᵥ b.ofLp - A⁻¹ *ᵥ (A *ᵥ xHat.ofLp) = A⁻¹ *ᵥ b.ofLp - xHat.ofLp
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- **Trajectory decomposition**: for invertible `A` and exact FOM solution
`A x = b`, `x - liftReducedVec V z = A⁻¹.toEuclideanLin b - liftReducedVec V z`. -/
theorem error_eq_inv_rhs_sub_liftReducedVec {n r 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A)
    {b x : EuclideanSpace 𝕜 n} (hx : IsFomSol A b x) (V : Matrix n r 𝕜)
    (z : EuclideanSpace 𝕜 r) :
    x - liftReducedVec V z = A⁻¹.toEuclideanLin b - liftReducedVec V z := by
  rw [(isFomSol_eq_inv_iff hA).mp hx]

/-- **Two-basis trajectory approximation deviation**: comparing the true error
`e = A⁻¹ b - V z` with `V_r z_r - V z` leaves exactly `x - V_r z_r`. -/
theorem error_sub_two_basis_diff_eq {n r r' 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype r'] [DecidableEq r'] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A)
    {b x : EuclideanSpace 𝕜 n} (hx : IsFomSol A b x) (V : Matrix n r 𝕜)
    (z : EuclideanSpace 𝕜 r) (V_r : Matrix n r' 𝕜) (z_r : EuclideanSpace 𝕜 r') :
    (A⁻¹.toEuclideanLin b - liftReducedVec V z) -
        (liftReducedVec V_r z_r - liftReducedVec V z) = x - liftReducedVec V_r z_r ∧
      ‖(x - liftReducedVec V z) - (liftReducedVec V_r z_r - liftReducedVec V z)‖ =
        ‖x - liftReducedVec V_r z_r‖ := by
  rw [← error_eq_inv_rhs_sub_liftReducedVec hA hx V z]
  exact ⟨sub_sub_sub_cancel_right x (liftReducedVec V_r z_r) (liftReducedVec V z),
    congrArg norm (sub_sub_sub_cancel_right x (liftReducedVec V_r z_r) (liftReducedVec V z))⟩

/-- If `V_r` has orthonormal columns (`V_rᵀ * V_r = 1`) and
`x.ofLp ∈ LinearMap.range V_r.mulVecLin`, then the Galerkin projection `z_r := galerkinRhs x V_r`
reconstructs `V_r z_r = x` exactly. -/
theorem liftReducedVec_galerkinRhs_eq_of_mem_range {n r 𝕜 : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [RCLike 𝕜] {V_r : Matrix n r 𝕜} (hV_r : V_rᵀ * V_r = 1)
    {x : EuclideanSpace 𝕜 n} (hx : x.ofLp ∈ LinearMap.range V_r.mulVecLin) :
    liftReducedVec V_r (galerkinRhs x V_r) = x := by
  obtain ⟨w, hw⟩ := hx
  apply WithLp.ofLp_injective 2
  rw [ofLp_liftReducedVec, ofLp_galerkinRhs]
  change V_r *ᵥ (V_rᵀ *ᵥ x.ofLp) = x.ofLp
  have hxw : V_r *ᵥ w = x.ofLp := hw
  have hmul : V_rᵀ *ᵥ (V_r *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hV_r, Matrix.one_mulVec]
  rw [← hxw, hmul]

/-- **Exactness on `LinearMap.range V_e.mulVecLin`**: whenever `A x = b`, `galerkinMatrix A V_e`
is invertible, `z_e` solves the residual ROM, and the true error `(x - xHat).ofLp` lies in the
column space of `V_e`, the proposed estimator equals `x - xHat` identically (`γ = 0` and
`‖eTilde‖ = ‖x - xHat‖`). -/
theorem liftReducedVec_eq_error_of_mem_range {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype ell] [DecidableEq ell] [RCLike 𝕜] {A : Matrix n n 𝕜} {b x xHat : EuclideanSpace 𝕜 n}
    (hx : IsFomSol A b x) {V_e : Matrix n ell 𝕜} (hA_e : IsUnit (galerkinMatrix A V_e))
    {z_e : EuclideanSpace 𝕜 ell} (hze : IsResidualRomSol A b xHat V_e z_e)
    (hrange : (x - xHat).ofLp ∈ LinearMap.range V_e.mulVecLin) :
    liftReducedVec V_e z_e = x - xHat ∧
      ‖(x - xHat) - liftReducedVec V_e z_e‖ = 0 ∧
      ‖liftReducedVec V_e z_e‖ = ‖x - xHat‖ := by
  obtain ⟨w, hw⟩ := hrange
  have hwe : V_e *ᵥ w = (x - xHat).ofLp := hw
  have hres_mv : (A.linearResidual b xHat).ofLp = A *ᵥ (x - xHat).ofLp := by
    have h := congrArg WithLp.ofLp (linearResidual_eq_toEuclideanLin_error hx xHat)
    exact h
  have hzw : IsResidualRomSol A b xHat V_e (WithLp.toLp 2 w) := by
    rw [isResidualRomSol_iff_mulVec, galerkinMatrix_def]
    change (V_eᵀ * A * V_e) *ᵥ w = V_eᵀ *ᵥ (A.linearResidual b xHat).ofLp
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hwe, hres_mv]
  have hz_eq : z_e = WithLp.toLp 2 w := by
    rw [(isResidualRomSol_eq_inv_iff hA_e).mp hze, (isResidualRomSol_eq_inv_iff hA_e).mp hzw]
  have hlifted : liftReducedVec V_e z_e = x - xHat := by
    apply WithLp.ofLp_injective 2
    rw [hz_eq, ofLp_liftReducedVec]
    exact hwe
  refine ⟨hlifted, ?_, congrArg norm hlifted⟩
  rw [hlifted, sub_self, norm_zero]

/-- **Exactness via subspace enclosure**: if `x` lies in `range V_r`, and both `range V_r` and
`range V` are contained in `range V_e`, then the residual ROM estimator recovers
`x - liftReducedVec V z` exactly. -/
theorem exact_estimator_of_x_mem_range_and_subspace {n r r' ell 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype r'] [Fintype ell] [DecidableEq ell]
    [RCLike 𝕜] {A : Matrix n n 𝕜} {b x : EuclideanSpace 𝕜 n} (hx : IsFomSol A b x)
    {V : Matrix n r 𝕜} {z : EuclideanSpace 𝕜 r} {V_r : Matrix n r' 𝕜} {V_e : Matrix n ell 𝕜}
    (hx_range : x.ofLp ∈ LinearMap.range V_r.mulVecLin)
    (hsub_r : LinearMap.range V_r.mulVecLin ≤ LinearMap.range V_e.mulVecLin)
    (hsub_v : LinearMap.range V.mulVecLin ≤ LinearMap.range V_e.mulVecLin)
    (hA_e : IsUnit (galerkinMatrix A V_e)) {z_e : EuclideanSpace 𝕜 ell}
    (hze : IsResidualRomSol A b (liftReducedVec V z) V_e z_e) :
    liftReducedVec V_e z_e = x - liftReducedVec V z ∧
      ‖liftReducedVec V_e z_e‖ = ‖x - liftReducedVec V z‖ := by
  have hx_e : x.ofLp ∈ LinearMap.range V_e.mulVecLin := hsub_r hx_range
  have hxHat_e : (liftReducedVec V z).ofLp ∈ LinearMap.range V_e.mulVecLin := by
    rw [ofLp_liftReducedVec]
    exact hsub_v ⟨z.ofLp, rfl⟩
  have herr_e : (x - liftReducedVec V z).ofLp ∈ LinearMap.range V_e.mulVecLin :=
    Submodule.sub_mem _ hx_e hxHat_e
  have hexact := liftReducedVec_eq_error_of_mem_range hx hA_e hze herr_e
  exact ⟨hexact.1, hexact.2.2⟩

end TrajectoryAndExactness

/-! ### 4. Estimator Collapse When `V_e = V` or `range V_e ≤ range V` (Theorem 2) -/

section TheoremTwoCollapse

/-- **Estimator collapse under subspace inclusion**: for any residual basis `V_e` whose column
space is contained in `LinearMap.range V.mulVecLin` with invertible `galerkinMatrix A V_e`,
Galerkin orthogonality forces `z_e = 0`, `liftReducedVec V_e z_e = 0`, and
`‖liftReducedVec V_e z_e‖ = 0`. -/
theorem proposedEstimator_eq_zero_of_range_le {n r ell 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype ell] [DecidableEq ell] [RCLike 𝕜] {A : Matrix n n 𝕜}
    {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜} {z : EuclideanSpace 𝕜 r}
    {V_e : Matrix n ell 𝕜} {z_e : EuclideanSpace 𝕜 ell}
    (hz : IsGalerkinRomSol A b V z)
    (hsub : LinearMap.range V_e.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hA_e : IsUnit (galerkinMatrix A V_e))
    (hze : IsResidualRomSol A b (liftReducedVec V z) V_e z_e) :
    z_e = 0 ∧ liftReducedVec V_e z_e = 0 ∧ ‖liftReducedVec V_e z_e‖ = 0 := by
  classical
  obtain ⟨M, hM⟩ := Matrix.exists_eq_mul_of_range_le hsub
  have hr_V : Vᵀ *ᵥ (A.linearResidual b (liftReducedVec V z)).ofLp = 0 := by
    have h0 := congrArg WithLp.ofLp (galerkinRhs_linearResidual_eq_zero hz)
    rwa [ofLp_galerkinRhs] at h0
  have hr_Ve : galerkinRhs (A.linearResidual b (liftReducedVec V z)) V_e = 0 := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_galerkinRhs]
    change V_eᵀ *ᵥ (A.linearResidual b (liftReducedVec V z)).ofLp = 0
    rw [hM, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hr_V, Matrix.mulVec_zero]
  have hz_e0 : z_e = 0 := by
    rw [(isResidualRomSol_eq_inv_iff hA_e).mp hze, hr_Ve, map_zero]
  refine ⟨hz_e0, ?_, ?_⟩
  · rw [hz_e0, liftReducedVec_zero]
  · rw [hz_e0, liftReducedVec_zero, norm_zero]

/-- **Estimator collapse for equal primary and residual bases (`V_e = V`)**: if `V_e = V` and
`galerkinMatrix A V` is invertible, then the residual ROM yields `z_e = 0`,
`liftReducedVec V z_e = 0`, and `‖liftReducedVec V z_e‖ = 0`. -/
theorem proposedEstimator_eq_zero_of_eq {n r 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [RCLike 𝕜] {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n}
    {V : Matrix n r 𝕜} {z z_e : EuclideanSpace 𝕜 r}
    (hz : IsGalerkinRomSol A b V z) (hAhat : IsUnit (galerkinMatrix A V))
    (hze : IsResidualRomSol A b (liftReducedVec V z) V z_e) :
    z_e = 0 ∧ liftReducedVec V z_e = 0 ∧ ‖liftReducedVec V z_e‖ = 0 :=
  proposedEstimator_eq_zero_of_range_le hz le_rfl hAhat hze

/-- Corollary explaining why `V_r = V` (or `range V_r ≤ range V`) makes `V_e = orth([V_r, V])`
collapse: if `range V_r ≤ range V` and `range V_e ≤ range V_r ⊔ range V`, then `z_e = 0` and
`‖liftReducedVec V_e z_e‖ = 0`. -/
theorem proposedEstimator_eq_zero_of_range_sub_and_le_sup {n r r' ell 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype r'] [Fintype ell] [DecidableEq ell]
    [RCLike 𝕜] {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜}
    {z : EuclideanSpace 𝕜 r} {V_r : Matrix n r' 𝕜} {V_e : Matrix n ell 𝕜}
    {z_e : EuclideanSpace 𝕜 ell} (hz : IsGalerkinRomSol A b V z)
    (hr_sub : LinearMap.range V_r.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (he_sub : LinearMap.range V_e.mulVecLin ≤
      LinearMap.range V_r.mulVecLin ⊔ LinearMap.range V.mulVecLin)
    (hA_e : IsUnit (galerkinMatrix A V_e))
    (hze : IsResidualRomSol A b (liftReducedVec V z) V_e z_e) :
    z_e = 0 ∧ liftReducedVec V_e z_e = 0 ∧ ‖liftReducedVec V_e z_e‖ = 0 :=
  proposedEstimator_eq_zero_of_range_le hz (he_sub.trans (sup_le hr_sub le_rfl)) hA_e hze

end TheoremTwoCollapse

/-! ### 5. Right-Hand Side Scaling Invariance (Remark 4) -/

section RhsScaling

/-- Scaling the right-hand side `b` by `α` scales any FOM solution `x` by `α`. -/
theorem isFomSol_smul_right {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (α : 𝕜)
    {A : Matrix n n 𝕜} {b x : EuclideanSpace 𝕜 n} (hx : IsFomSol A b x) :
    IsFomSol A (α • b) (α • x) := by
  rw [isFomSol_iff, map_smul, isFomSol_iff.mp hx]

/-- Scaling the right-hand side `b` by `α` scales any Galerkin ROM solution `z` by `α`. -/
theorem isGalerkinRomSol_smul_right {n r 𝕜 : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [RCLike 𝕜] (α : 𝕜) {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜}
    {z : EuclideanSpace 𝕜 r} (hz : IsGalerkinRomSol A b V z) :
    IsGalerkinRomSol A (α • b) V (α • z) := by
  rw [isGalerkinRomSol_iff, map_smul, galerkinRhs_smul_left, isGalerkinRomSol_iff.mp hz]

/-- Lifting a scaled reduced vector equals scaling the lifted vector. -/
theorem liftReducedVec_smul {n r 𝕜 : Type*} [Fintype r] [DecidableEq r] [RCLike 𝕜]
    (V : Matrix n r 𝕜) (α : 𝕜) (z : EuclideanSpace 𝕜 r) :
    liftReducedVec V (α • z) = α • liftReducedVec V z := by
  rw [liftReducedVec_def, liftReducedVec_def, map_smul]

/-- Scaling both `b` and `xHat` by `α` scales the linear residual `A.linearResidual b xHat`
by `α`. -/
theorem linearResidual_smul {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) (α : 𝕜) (b xHat : EuclideanSpace 𝕜 n) :
    A.linearResidual (α • b) (α • xHat) = α • A.linearResidual b xHat := by
  rw [Matrix.linearResidual_def, Matrix.linearResidual_def, map_smul, smul_sub]

/-- Scaling `b` and `xHat` by `α` scales any residual ROM solution `z_e` by `α`. -/
theorem isResidualRomSol_smul {n ell 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype ell]
    [DecidableEq ell] [RCLike 𝕜] (α : 𝕜) {A : Matrix n n 𝕜} {b xHat : EuclideanSpace 𝕜 n}
    {V_e : Matrix n ell 𝕜} {z_e : EuclideanSpace 𝕜 ell}
    (hze : IsResidualRomSol A b xHat V_e z_e) :
    IsResidualRomSol A (α • b) (α • xHat) V_e (α • z_e) := by
  rw [isResidualRomSol_def, linearResidual_smul]
  exact isGalerkinRomSol_smul_right α ((isResidualRomSol_def A b xHat V_e z_e).mp hze)

/-- **Right-hand side scaling invariance and lossless recovery**: scaling the right-hand side `b`
by nonzero `c⁻¹` scales `x`, `z`, `xHat := liftReducedVec V z`, `r`, `z_e`, and
`eTilde := liftReducedVec V_e z_e` by `c⁻¹`, rescaling by `c` recovers `x` and `xHat`
losslessly, and both the raw ratio `‖eTilde_scaled‖ / ‖e_scaled‖` and `estimatorEffectivity`
remain invariant. -/
theorem rhs_scaling_recovery_and_effectivity_invariant {n r ell 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype ell] [DecidableEq ell] [RCLike 𝕜]
    {c : 𝕜} (hc : c ≠ 0) {A : Matrix n n 𝕜} {b x : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜}
    {z : EuclideanSpace 𝕜 r} {V_e : Matrix n ell 𝕜} {z_e : EuclideanSpace 𝕜 ell}
    (hx : IsFomSol A b x) (hz : IsGalerkinRomSol A b V z)
    (hze : IsResidualRomSol A b (liftReducedVec V z) V_e z_e) :
    let xHat := liftReducedVec V z
    let e := x - xHat
    let eTilde := liftReducedVec V_e z_e
    IsFomSol A (c⁻¹ • b) (c⁻¹ • x) ∧
      IsGalerkinRomSol A (c⁻¹ • b) V (c⁻¹ • z) ∧
      liftReducedVec V (c⁻¹ • z) = c⁻¹ • xHat ∧
      A.linearResidual (c⁻¹ • b) (c⁻¹ • xHat) = c⁻¹ • A.linearResidual b xHat ∧
      IsResidualRomSol A (c⁻¹ • b) (c⁻¹ • xHat) V_e (c⁻¹ • z_e) ∧
      liftReducedVec V_e (c⁻¹ • z_e) = c⁻¹ • eTilde ∧
      c • (c⁻¹ • x) = x ∧
      c • (c⁻¹ • xHat) = xHat ∧
      ‖c⁻¹ • eTilde‖ / ‖c⁻¹ • e‖ = ‖eTilde‖ / ‖e‖ ∧
      estimatorEffectivity ‖c⁻¹ • eTilde‖ ‖c⁻¹ • e‖ = estimatorEffectivity ‖eTilde‖ ‖e‖ := by
  have hcinv_pos : 0 < ‖c⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hc)
  have hcinv_ne : ‖c⁻¹‖ ≠ 0 := hcinv_pos.ne'
  refine ⟨isFomSol_smul_right c⁻¹ hx, isGalerkinRomSol_smul_right c⁻¹ hz,
    liftReducedVec_smul V c⁻¹ z, linearResidual_smul A c⁻¹ b (liftReducedVec V z),
    isResidualRomSol_smul c⁻¹ hze, liftReducedVec_smul V_e c⁻¹ z_e,
    smul_inv_smul₀ hc x, smul_inv_smul₀ hc (liftReducedVec V z), ?_, ?_⟩
  · rw [norm_smul, norm_smul, mul_div_mul_left _ _ hcinv_ne]
  · rw [estimatorEffectivity_def, estimatorEffectivity_def, norm_smul, norm_smul]
    simp only [mul_pos_iff_of_pos_left hcinv_pos, mul_div_mul_left _ _ hcinv_ne]

private lemma finset_sup'_mul_left {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {a : ℝ} (ha : 0 < a) (f g : α → ℝ) (hfg : ∀ x ∈ s, f x = a * g x) :
    Finset.sup' s hs f = a * Finset.sup' s hs g := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ fun x hx ↦ ?_
    rw [hfg x hx]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' g hx) ha.le
  · rw [← le_div_iff₀' ha]
    refine Finset.sup'_le hs _ fun x hx ↦ ?_
    rw [le_div_iff₀' ha, ← hfg x hx]
    exact Finset.le_sup' f hx

/-- **Multi-port right-hand side scaling invariance**: scaling the multi-port RHS
`B : P → Matrix (Fin n) (Fin p) 𝕜` by nonzero `c⁻¹` scales `X`, `Z`, `maxPortStateError`, and
`maxEstimatorValue` by `‖c⁻¹‖`, preserves `c • (c⁻¹ • XHat μ) = XHat μ`, and leaves the
multi-port `estimatorEffectivity` invariant. -/
theorem multiInput_rhs_scaling_invariance {P : Type*} {n r p : ℕ} [NeZero p] {𝕜 : Type*}
    [RCLike 𝕜] {c : 𝕜} (hc : c ≠ 0) (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (A : P → Matrix (Fin n) (Fin n) 𝕜) (B X : P → Matrix (Fin n) (Fin p) 𝕜)
    (V : Matrix (Fin n) (Fin r) 𝕜) (Z : P → Matrix (Fin r) (Fin p) 𝕜)
    (Δ : P → Fin p → ℝ)
    (hX : ∀ μ ∈ Ξ, IsMultiInputFomSol (A μ) (B μ) (X μ))
    (hZ : ∀ μ ∈ Ξ, IsMultiInputGalerkinRomSol (A μ) (B μ) V (Z μ)) :
    let XHat := fun μ ↦ V * Z μ
    let X_sc := fun μ ↦ c⁻¹ • X μ
    let XHat_sc := fun μ ↦ V * (c⁻¹ • Z μ)
    let Δ_sc := fun μ j ↦ ‖c⁻¹‖ * Δ μ j
    (∀ μ ∈ Ξ, IsMultiInputFomSol (A μ) (c⁻¹ • B μ) (X_sc μ)) ∧
      (∀ μ ∈ Ξ, IsMultiInputGalerkinRomSol (A μ) (c⁻¹ • B μ) V (c⁻¹ • Z μ)) ∧
      (∀ μ, c • XHat_sc μ = XHat μ) ∧
      maxPortStateError Ξ hΞ X_sc XHat_sc = ‖c⁻¹‖ * maxPortStateError Ξ hΞ X XHat ∧
      maxEstimatorValue Ξ hΞ Δ_sc = ‖c⁻¹‖ * maxEstimatorValue Ξ hΞ Δ ∧
      estimatorEffectivity (maxEstimatorValue Ξ hΞ Δ_sc) (maxPortStateError Ξ hΞ X_sc XHat_sc) =
        estimatorEffectivity (maxEstimatorValue Ξ hΞ Δ) (maxPortStateError Ξ hΞ X XHat) := by
  have hcinv_pos : 0 < ‖c⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hc)
  have hcinv_ne : ‖c⁻¹‖ ≠ 0 := hcinv_pos.ne'
  have hX_sc : ∀ μ ∈ Ξ, IsMultiInputFomSol (A μ) (c⁻¹ • B μ) (c⁻¹ • X μ) := fun μ hμ ↦ by
    rw [isMultiInputFomSol_iff, Matrix.mul_smul, isMultiInputFomSol_iff.mp (hX μ hμ)]
  have hZ_sc : ∀ μ ∈ Ξ, IsMultiInputGalerkinRomSol (A μ) (c⁻¹ • B μ) V (c⁻¹ • Z μ) :=
    fun μ hμ ↦ by
      rw [isMultiInputGalerkinRomSol_iff, Matrix.mul_smul,
        isMultiInputGalerkinRomSol_iff.mp (hZ μ hμ), galerkinMatrixRhs_def, galerkinMatrixRhs_def,
        Matrix.mul_smul]
  have hrec : ∀ μ, c • (V * (c⁻¹ • Z μ)) = V * Z μ := fun μ ↦ by
    rw [Matrix.mul_smul, smul_inv_smul₀ hc]
  have hcol_norm : ∀ μ : P, ∀ j : Fin p,
      ‖WithLp.toLp 2 ((c⁻¹ • X μ).col j - (V * (c⁻¹ • Z μ)).col j)‖ =
        ‖c⁻¹‖ * ‖WithLp.toLp 2 ((X μ).col j - (V * Z μ).col j)‖ := fun μ j ↦ by
    have heq : WithLp.toLp 2 ((c⁻¹ • X μ).col j - (V * (c⁻¹ • Z μ)).col j) =
        c⁻¹ • WithLp.toLp 2 ((X μ).col j - (V * Z μ).col j) := by
      apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mul_smul, smul_sub]
    rw [heq, norm_smul]
  have hmax_err : maxPortStateError Ξ hΞ (fun μ ↦ c⁻¹ • X μ) (fun μ ↦ V * (c⁻¹ • Z μ)) =
      ‖c⁻¹‖ * maxPortStateError Ξ hΞ X (fun μ ↦ V * Z μ) := by
    rw [maxPortStateError_def, maxPortStateError_def]
    exact finset_sup'_mul_left _ _ hcinv_pos _ _ fun q _ ↦ hcol_norm q.1 q.2
  have hmax_est : maxEstimatorValue Ξ hΞ (fun μ j ↦ ‖c⁻¹‖ * Δ μ j) =
      ‖c⁻¹‖ * maxEstimatorValue Ξ hΞ Δ := by
    rw [maxEstimatorValue_def, maxEstimatorValue_def]
    exact finset_sup'_mul_left _ _ hcinv_pos _ _ fun _ _ ↦ rfl
  refine ⟨hX_sc, hZ_sc, hrec, hmax_err, hmax_est, ?_⟩
  rw [estimatorEffectivity_def, estimatorEffectivity_def, hmax_err, hmax_est]
  simp only [mul_pos_iff_of_pos_left hcinv_pos, mul_div_mul_left _ _ hcinv_ne]

end RhsScaling

/-! ### 6. Concrete Non-Vacuity, Exactness, Collapse, and Remark 3 Witness (`Fin 2` over `ℂ`) -/

section Witnesses

private lemma fin_two_col_rank_one {M : Matrix (Fin 2) (Fin 1) ℂ} (h0 : M 0 0 = 1) :
    M.rank = 1 := by
  refine le_antisymm (Matrix.rank_le_width M) ?_
  let L : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ i ↦ if i = 0 then 1 else 0
  have hLM : L * M = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [L, Matrix.mul_apply, h0]
  simpa [hLM, Matrix.rank_one] using Matrix.rank_mul_le_right L M

/-- **Concrete `Fin 2` over `ℂ` witness for exactness, collapse, and two-ROM underestimation**:
exhibits a nonsingular complex system `A x = b` and rank-1 real-embedded ROM `V z` with nonzero
true error `‖e‖ = 1 > 0` such that:
1. Taking `V_e = 1` gives `IsUnit (galerkinMatrix A V_e)`,
   `IsResidualRomSol A b (V z) V_e z_e1`, exact recovery `liftReducedVec V_e z_e1 = e`
   (`γ = 0`), and `‖liftReducedVec V_e z_e1‖ = ‖e‖ > 0`.
2. Setting `V_e = V` gives `IsResidualRomSol A b (V z) V z_e0` with collapsed estimator
   `‖liftReducedVec V z_e0‖ = 0`.
3. Pairing `V` with a distinct rank-1 real-embedded ROM `V_r` (`V_r.rank = 1`,
   `range V_r ≠ range V`, and `range V_r ⊔ range V = range V_e`) yields a two-ROM heuristic
   `‖V_r z_r - V z‖` that strictly underestimates `‖e‖` (`‖V_r z_r - V z‖ < ‖e‖`). -/
theorem exists_residualEstimator_exact_and_collapse_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b x : EuclideanSpace ℂ (Fin 2))
      (V V_r : Matrix (Fin 2) (Fin 1) ℂ) (V_e : Matrix (Fin 2) (Fin 2) ℂ)
      (z z_r z_e0 : EuclideanSpace ℂ (Fin 1)) (z_e1 : EuclideanSpace ℂ (Fin 2)),
      IsUnit A ∧ IsFomSol A b x ∧
      V.rank = 1 ∧ IsUnit (galerkinMatrix A V) ∧ IsGalerkinRomSol A b V z ∧
      0 < ‖x - liftReducedVec V z‖ ∧
      IsUnit (galerkinMatrix A V_e) ∧
      IsResidualRomSol A b (liftReducedVec V z) V_e z_e1 ∧
      liftReducedVec V_e z_e1 = x - liftReducedVec V z ∧
      ‖(x - liftReducedVec V z) - liftReducedVec V_e z_e1‖ = 0 ∧
      ‖liftReducedVec V_e z_e1‖ = ‖x - liftReducedVec V z‖ ∧
      IsResidualRomSol A b (liftReducedVec V z) V z_e0 ∧
      ‖liftReducedVec V z_e0‖ = 0 ∧
      V_r.rank = 1 ∧
      LinearMap.range V_r.mulVecLin ≠ LinearMap.range V.mulVecLin ∧
      LinearMap.range V_r.mulVecLin ⊔ LinearMap.range V.mulVecLin =
        LinearMap.range V_e.mulVecLin ∧
      IsUnit (galerkinMatrix A V_r) ∧ IsGalerkinRomSol A b V_r z_r ∧
      ‖liftReducedVec V_r z_r - liftReducedVec V z‖ < ‖x - liftReducedVec V z‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), Complex.I]
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -Complex.I]
  let V : Matrix (Fin 2) (Fin 1) ℂ :=
    realEmbedMatrix (Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0)
  let V_r : Matrix (Fin 2) (Fin 1) ℂ :=
    realEmbedMatrix (Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else (1 / 2 : ℝ))
  let V_e : Matrix (Fin 2) (Fin 2) ℂ := 1
  let z : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let d : ℂ := 2 + (1 / 4 : ℂ) * Complex.I
  let z_r : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![(5 / 2 : ℂ) / d]
  let z_e0 : EuclideanSpace ℂ (Fin 1) := 0
  let z_e1 : EuclideanSpace ℂ (Fin 2) := x - liftReducedVec V z
  have hd_ne : d ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [d] at hre
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
  have hx : IsFomSol A b x := by
    rw [isFomSol_iff_mulVec]
    ext i; fin_cases i <;> simp [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hV_rank : V.rank = 1 := fin_two_col_rank_one (by simp [V])
  have hAhat : IsUnit (galerkinMatrix A V) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have heq : galerkinMatrix A V = Matrix.of (fun _ _ ↦ (2 : ℂ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [galerkinMatrix_apply, A, V, dotProduct, mulVec, Fin.sum_univ_two]
    rw [heq, Matrix.det_unique]; simp [isUnit_iff_ne_zero]
  have hz : IsGalerkinRomSol A b V z := by
    rw [isGalerkinRomSol_iff_mulVec]; ext i; fin_cases i
    simp [galerkinMatrix_apply, A, b, V, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hxHat_ofLp : (liftReducedVec V z).ofLp = ![1, 0] := by
    rw [ofLp_liftReducedVec]; ext i; fin_cases i <;> simp [V, z, Matrix.mulVec, dotProduct]
  have herr_ofLp : (x - liftReducedVec V z).ofLp = ![0, -Complex.I] := by
    ext i; fin_cases i
    · change x.ofLp 0 - (liftReducedVec V z).ofLp 0 = 0; rw [hxHat_ofLp]; simp [x]
    · change x.ofLp 1 - (liftReducedVec V z).ofLp 1 = -Complex.I; rw [hxHat_ofLp]; simp [x]
  have herr_norm : ‖x - liftReducedVec V z‖ = 1 := by
    have hsq : ‖x - liftReducedVec V z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(x - liftReducedVec V z).ofLp 0‖ ^ 2 + ‖(x - liftReducedVec V z).ofLp 1‖ ^ 2 = 1
      rw [herr_ofLp]; simp
    nlinarith [norm_nonneg (x - liftReducedVec V z)]
  have hAe_unit : IsUnit (galerkinMatrix A V_e) := by
    have heq : galerkinMatrix A V_e = A := by rw [galerkinMatrix_def]; simp [V_e]
    rwa [heq]
  have hze1 : IsResidualRomSol A b (liftReducedVec V z) V_e z_e1 := by
    rw [isResidualRomSol_iff_mulVec, galerkinMatrix_def]
    simp only [V_e, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec]
    have hres :=
      congrArg WithLp.ofLp (linearResidual_eq_toEuclideanLin_error hx (liftReducedVec V z))
    exact hres.symm
  have hlifted1 : liftReducedVec V_e z_e1 = x - liftReducedVec V z := by
    apply WithLp.ofLp_injective 2; rw [ofLp_liftReducedVec]; simp [V_e, z_e1]
  have hze0 : IsResidualRomSol A b (liftReducedVec V z) V z_e0 := by
    rw [isResidualRomSol_iff_mulVec]
    have h0 := congrArg WithLp.ofLp (galerkinRhs_linearResidual_eq_zero hz)
    rw [ofLp_galerkinRhs] at h0
    change galerkinMatrix A V *ᵥ (0 : Fin 1 → ℂ) =
      Vᵀ *ᵥ (A.linearResidual b (liftReducedVec V z)).ofLp
    rw [Matrix.mulVec_zero, h0]; rfl
  have hcoll := proposedEstimator_eq_zero_of_eq hz hAhat hze0
  have hVr_rank : V_r.rank = 1 := fin_two_col_rank_one (by simp [V_r])
  have hVr_ne_V : LinearMap.range V_r.mulVecLin ≠ LinearMap.range V.mulVecLin := by
    intro heq
    obtain ⟨u, hu⟩ : V_r *ᵥ ![1] ∈ LinearMap.range V.mulVecLin := heq ▸ ⟨![1], rfl⟩
    have h1 := congrFun hu 1
    simp [V, V_r, Matrix.mulVec, dotProduct] at h1
  have hspan_eq :
      LinearMap.range V_r.mulVecLin ⊔ LinearMap.range V.mulVecLin =
        LinearMap.range V_e.mulVecLin := by
    refine le_antisymm (le_top.trans_eq ?_) ?_
    · symm; rw [eq_top_iff]; exact fun v _ ↦ ⟨v, by simp [V_e]⟩
    · rintro v ⟨w, rfl⟩
      change V_e *ᵥ w ∈ LinearMap.range V_r.mulVecLin ⊔ LinearMap.range V.mulVecLin
      have hv_eq : V_e *ᵥ w = (w 0 - 2 * w 1) • (V *ᵥ ![1]) + (2 * w 1) • (V_r *ᵥ ![1]) := by
        ext i; fin_cases i <;>
          simp [V, V_r, V_e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨![1], rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left ⟨![1], rfl⟩))
  have heq_Ar : galerkinMatrix A V_r = Matrix.of (fun _ _ ↦ d) := by
    ext i j; fin_cases i; fin_cases j
    simp [galerkinMatrix_apply, A, V_r, d, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hAhat_r : IsUnit (galerkinMatrix A V_r) := by
    rw [Matrix.isUnit_iff_isUnit_det, heq_Ar, Matrix.det_unique]
    simpa [isUnit_iff_ne_zero] using hd_ne
  have hzr : IsGalerkinRomSol A b V_r z_r := by
    rw [isGalerkinRomSol_iff_mulVec]; ext i; fin_cases i
    change (galerkinMatrix A V_r *ᵥ z_r.ofLp) 0 = (V_rᵀ *ᵥ b.ofLp) 0
    have hmul : (galerkinMatrix A V_r *ᵥ z_r.ofLp) 0 = d * ((5 / 2 : ℂ) / d) := by
      rw [heq_Ar]; simp [z_r, Matrix.mulVec, dotProduct]
    have hrhs : (V_rᵀ *ᵥ b.ofLp) 0 = (5 / 2 : ℂ) := by
      simp [V_r, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hmul, mul_div_cancel₀ _ hd_ne, hrhs]
  have hheur_lt : ‖liftReducedVec V_r z_r - liftReducedVec V z‖ < ‖x - liftReducedVec V z‖ := by
    rw [herr_norm]
    have hdiff0 : (liftReducedVec V_r z_r - liftReducedVec V z).ofLp 0 =
        ((1 / 2 : ℂ) - (1 / 4 : ℂ) * Complex.I) / d := by
      change (liftReducedVec V_r z_r).ofLp 0 - (liftReducedVec V z).ofLp 0 = _
      rw [ofLp_liftReducedVec, hxHat_ofLp]
      have h0 : (V_r *ᵥ z_r.ofLp) 0 = (5 / 2 : ℂ) / d := by
        simp [V_r, z_r, Matrix.mulVec, dotProduct]
      rw [h0]; change (5 / 2 : ℂ) / d - 1 = _; field_simp [hd_ne]; simp [d]; ring
    have hdiff1 : (liftReducedVec V_r z_r - liftReducedVec V z).ofLp 1 = (5 / 4 : ℂ) / d := by
      change (liftReducedVec V_r z_r).ofLp 1 - (liftReducedVec V z).ofLp 1 = _
      rw [ofLp_liftReducedVec, hxHat_ofLp]
      have h1 : (V_r *ᵥ z_r.ofLp) 1 = (1 / 2 : ℂ) * ((5 / 2 : ℂ) / d) := by
        simp [V_r, z_r, Matrix.mulVec, dotProduct]
      rw [h1]; change (1 / 2 : ℂ) * ((5 / 2 : ℂ) / d) - 0 = (5 / 4 : ℂ) / d; ring
    have hd_sq : ‖d‖ ^ 2 = (65 : ℝ) / 16 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [d]; norm_num
    have h0_sq : ‖(liftReducedVec V_r z_r - liftReducedVec V z).ofLp 0‖ ^ 2 =
        ((5 : ℝ) / 16) / ((65 : ℝ) / 16) := by
      rw [hdiff0, norm_div, div_pow, hd_sq, Complex.sq_norm, Complex.normSq_apply]; norm_num
    have h1_sq : ‖(liftReducedVec V_r z_r - liftReducedVec V z).ofLp 1‖ ^ 2 =
        ((25 : ℝ) / 16) / ((65 : ℝ) / 16) := by
      rw [hdiff1, norm_div, div_pow, hd_sq, Complex.sq_norm, Complex.normSq_apply]; norm_num
    have hsq_lt : ‖liftReducedVec V_r z_r - liftReducedVec V z‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(liftReducedVec V_r z_r - liftReducedVec V z).ofLp 0‖ ^ 2 +
        ‖(liftReducedVec V_r z_r - liftReducedVec V z).ofLp 1‖ ^ 2 < 1
      rw [h0_sq, h1_sq]; norm_num
    nlinarith [norm_nonneg (liftReducedVec V_r z_r - liftReducedVec V z)]
  refine ⟨A, b, x, V, V_r, V_e, z, z_r, z_e0, z_e1, hA, hx, hV_rank, hAhat, hz,
    by rw [herr_norm]; exact zero_lt_one, hAe_unit, hze1, hlifted1, ?_, congrArg norm hlifted1,
    hze0, hcoll.2.2, hVr_rank, hVr_ne_V, hspan_eq, hAhat_r, hzr, hheur_lt⟩
  rw [hlifted1, sub_self, norm_zero]

end Witnesses

end Papers.arxiv_2104_12802
