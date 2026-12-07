module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fasma Diele, Carmela Marangi, Cristiano Tamborrino, Cristina Tarantino,
"Novel energy-preserving splitting integration for Hamiltonian Monte Carlo method",
arXiv:2107.02654 (v3), https://arxiv.org/abs/2107.02654.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Energy-Preserving Splitting Integrators for Gaussian Hamiltonian Monte Carlo

Formalization of the multivariate block-diagonal symplectic framework, univariate Störmer–Verlet
analysis, the one-parameter second-order splitting family `nSP2S`, its exact energy-preservation
and stability theory, and the rescaled multivariate energy-preserving generalization from
Sections 3.2 and 4.1–4.3 of Diele, Marangi, Tamborrino, and Tarantino (`arXiv:2107.02654v3`).

## Main declarations
- **Multivariate Gaussian Hamiltonian & block-diagonal maps**:
  `Papers.arxiv_2107_02654.multivariateHamiltonian`, `Papers.arxiv_2107_02654.sigmaVec`,
  `Papers.arxiv_2107_02654.diagSq`, `Papers.arxiv_2107_02654.massBlockDiag`,
  `Papers.arxiv_2107_02654.multivariateHamiltonian_eq_quadraticForm`,
  `Papers.arxiv_2107_02654.multiLinearMap`, `Papers.arxiv_2107_02654.momentumFlipMulti`,
  `Papers.arxiv_2107_02654.multiLinearMap_mem_symplecticGroup`,
  `Papers.arxiv_2107_02654.det_multiLinearMap`, `Papers.arxiv_2107_02654.multiLinearMap_reversible`,
  `Papers.arxiv_2107_02654.auxMatrixKMulti`, `Papers.arxiv_2107_02654.energyErrorMatrixMulti`,
  `Papers.arxiv_2107_02654.energyErrorMatrixMulti_eq_of_E_eq_zero`,
  `Papers.arxiv_2107_02654.multivariateHamiltonian_step_sub`,
  `Papers.arxiv_2107_02654.multi_energy_preserving_of_E_eq_zero`.
- **Separable splitting flows & Störmer–Verlet**:
  `Papers.arxiv_2107_02654.phiQUni`, `Papers.arxiv_2107_02654.phiPUni`,
  `Papers.arxiv_2107_02654.stormerVerletUni`, `Papers.arxiv_2107_02654.stormerVerletPosUni`,
  `Papers.arxiv_2107_02654.stormerVerletUni_eq_splittingStep`,
  `Papers.arxiv_2107_02654.stormerVerletPosUni_eq_splittingStep`,
  `Papers.arxiv_2107_02654.svP`, `Papers.arxiv_2107_02654.svE`, `Papers.arxiv_2107_02654.svQ`,
  `Papers.arxiv_2107_02654.svMatrix`, `Papers.arxiv_2107_02654.stormerVerletUni_eq_mulVec`,
  `Papers.arxiv_2107_02654.svMatrix_eq_tildeM`, `Papers.arxiv_2107_02654.det_svMatrix`,
  `Papers.arxiv_2107_02654.sv_stable`, `Papers.arxiv_2107_02654.svE_expectation_factor`,
  `Papers.arxiv_2107_02654.sv_not_energy_preserving`.
- **One-parameter family `nSP2S`**:
  `nsp2sWeights`, `isConsistentWeights_nsp2sWeights`,
  `Papers.arxiv_2107_02654.isTimeSymmetricWeights_nsp2sWeights`, `Papers.arxiv_2107_02654.nsp2sUni`,
  `Papers.arxiv_2107_02654.nsp2sUni_eq_splittingStep`,
  `isSymplecticFDerivAt_nsp2sUni`, `nsp2sUni_neg_self`,
  `Papers.arxiv_2107_02654.nsp2sUni_zero`, `Papers.arxiv_2107_02654.nsp2sUni_half`,
  `nsp2sP`, `nsp2sE`, `nsp2sQ`,
  `Papers.arxiv_2107_02654.nsp2sMatrix`, `Papers.arxiv_2107_02654.nsp2sUni_eq_mulVec`,
  `Papers.arxiv_2107_02654.nsp2sMatrix_eq_tildeM`, `Papers.arxiv_2107_02654.det_nsp2sMatrix`,
  `Papers.arxiv_2107_02654.nsp2sQ_sec42_discrepancy`, `Papers.arxiv_2107_02654.nsp2sP_sub_one`,
  `Papers.arxiv_2107_02654.nsp2sP_add_one`,
  `Papers.arxiv_2107_02654.nsp2s_stable_of_stability_interval`,
  `Papers.arxiv_2107_02654.energyPolyR`, `Papers.arxiv_2107_02654.thm_Th1_energy_preserving`,
  `bMin`, `bMax`, `stepSizeHb`,
  `Papers.arxiv_2107_02654.thm_Th2_energy_preserving`,
  `Papers.arxiv_2107_02654.thm_Th2_strict_stability`,
  `Papers.arxiv_2107_02654.thm_Th2_boundary_quarter`,
  `Papers.arxiv_2107_02654.phiQTildeUni`, `Papers.arxiv_2107_02654.phiPTildeUni`,
  `Papers.arxiv_2107_02654.nsp2sTildeUni`, `Papers.arxiv_2107_02654.nsp2sTildeUni_eq_nsp2sUni`,
  `Papers.arxiv_2107_02654.thm_corollary_tilde_energy_preserving`,
  `Papers.arxiv_2107_02654.thm_corollary_tilde_strict_stability`.
- **Multivariate rescaled `nSP2S` integrator**:
  `Papers.arxiv_2107_02654.phiQTildeMulti`, `Papers.arxiv_2107_02654.phiPTildeMulti`,
  `Papers.arxiv_2107_02654.nsp2sTildeMulti`, `Papers.arxiv_2107_02654.phiQMulti`,
  `Papers.arxiv_2107_02654.phiPMulti`, `Papers.arxiv_2107_02654.nsp2sMulti`,
  `Papers.arxiv_2107_02654.nsp2sTildeMulti_eq_mulVec`,
  `Papers.arxiv_2107_02654.thm_multi_nsp2sTilde`.

## Source correspondence
- `SplittingHMC_New.tex` (`arXiv:2107.02654v3`):
  - Section 3.2 (`\label{sec:3.2}`, `\label{eq:Hmulti}`, `\label{eq:tildeMmulti}`,
    `\label{eq:energy_error_2d}`, `\label{eq:matcalEsigmahb}`):
    `multivariateHamiltonian` through `multi_energy_preserving_of_E_eq_zero`.
  - Section 4.1 (`\label{sec:4.1}`, `\label{eq:stormer-verlet}`):
    `phiQUni` through `sv_not_energy_preserving`.
  - Section 4.2 (`\label{sec:4.2}`, `\label{composition_2old}`, `\label{eq:econh}`,
    `\label{eq:stability}`, `\label{Th1}`, `\label{eq:rdib}`, `\label{Th2}`, `\label{hr}`,
    `\label{corollary}`, `\label{composition_2tilde}`):
    `nsp2sWeights` through `thm_corollary_tilde_strict_stability`.
  - Section 4.3 (`\label{sec:4.3}`, `\label{th:multi}`, `\label{composition_3}`):
    `phiQTildeMulti` through `thm_multi_nsp2sTilde`.

## Formalization notes
- In `\label{eq:matcalEsigmahb}`, the displayed blocks omit inverse exponents on $D_\alpha$ and
  $D_\beta$; we formalize the exact $(\mathcal{K}_{2d}^{(h)})^T \mathcal{K}_{2d}^{(h)} -
  \mathcal{D}_{2d}^{-1}$ formula with $D_\alpha^{-1}$ and $D_\beta^{-1}$.
- In Section 4.1, strict stability $\mathrm{p}_h^2 - 1 < 0$ holds for $0 < h_\sigma < 2$.
- In Section 4.2, the displayed $\mathrm{q}_h$ swaps $\sigma^2$ and $1$ in its numerators relative
  to $\sigma = \beta / \alpha$ and Section 4.3; we use the exact Section 4.3 formula (`nsp2sQ`) and
  prove the discrepancy in `nsp2sQ_sec42_discrepancy`.
- In `\label{Th2}`, `\label{corollary}`, and `\label{th:multi}`, at $b = 1 / 4$ one has
  $h_{1/4} = \sqrt{8}$, $\mathrm{p}_h = -1$, and $\mathcal{M} = -I$ (energy-preserving and
  period-$2$ Lyapunov-bounded), while strict $\mathrm{p}_h^2 - 1 < 0$ and strict
  `\label{eq:stability}` hold on $(3 - \sqrt{5}) / 4 < b < 1 / 4$.
- In Section 4.2, `nsp2sUni` at $b = 0$ is position SV and at $b = 1 / 2$ is velocity SV.
-/

@[expose] public section

namespace Papers.arxiv_2107_02654

open Matrix

/-! ### 1. Multivariate Gaussian Hamiltonian and Block-Diagonal Maps -/

section MultivariateGaussian
variable {d : ℕ}

/-- Multivariate Gaussian Hamiltonian
$H(q, p) = \frac{1}{2}\left(\sum_j q_j^2 / \alpha_j^2 + \sum_j p_j^2 / \beta_j^2\right)$. -/
noncomputable def multivariateHamiltonian (α β q p : Fin d → ℝ) : ℝ :=
  (1 / 2) * (∑ j : Fin d, q j ^ 2 / α j ^ 2 + ∑ j : Fin d, p j ^ 2 / β j ^ 2)
lemma multivariateHamiltonian_def (α β q p : Fin d → ℝ) :
    multivariateHamiltonian α β q p =
      (1 / 2) * (∑ j : Fin d, q j ^ 2 / α j ^ 2 + ∑ j : Fin d, p j ^ 2 / β j ^ 2) := rfl
@[simp, grind =] lemma multivariateHamiltonian_apply (α β q p : Fin d → ℝ) :
    multivariateHamiltonian α β q p =
      (1 / 2) * (∑ j : Fin d, q j ^ 2 / α j ^ 2 + ∑ j : Fin d, p j ^ 2 / β j ^ 2) := rfl

/-- Ratio vector $\sigma_j = \beta_j / \alpha_j$ for $\Sigma = D_\beta^{1/2} D_\alpha^{-1/2}$. -/
noncomputable def sigmaVec (α β : Fin d → ℝ) : Fin d → ℝ := fun j ↦ β j / α j
lemma sigmaVec_def (α β : Fin d → ℝ) : sigmaVec α β = fun j ↦ β j / α j := rfl
@[simp, grind =] lemma sigmaVec_apply (α β : Fin d → ℝ) (j : Fin d) :
    sigmaVec α β j = β j / α j := rfl

/-- Diagonal matrix $D_v = \mathrm{diag}(v_j^2)$ of squared standard deviations. -/
def diagSq (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun j ↦ v j ^ 2)
lemma diagSq_def (v : Fin d → ℝ) : diagSq v = Matrix.diagonal (fun j ↦ v j ^ 2) := rfl
@[simp, grind =] lemma diagSq_apply (v : Fin d → ℝ) (i j : Fin d) :
    diagSq v i j = if i = j then v i ^ 2 else 0 := Matrix.diagonal_apply (fun k ↦ v k ^ 2) i j

/-- Block-diagonal covariance/mass matrix $\mathcal{D}_{2d} = \mathrm{diag}(D_\alpha, D_\beta)$. -/
def massBlockDiag (α β : Fin d → ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (diagSq α) 0 0 (diagSq β)
lemma massBlockDiag_def (α β : Fin d → ℝ) :
    massBlockDiag α β = Matrix.fromBlocks (diagSq α) 0 0 (diagSq β) := rfl
@[simp, grind =] lemma massBlockDiag_inl_inl (α β : Fin d → ℝ) (i j : Fin d) :
    massBlockDiag α β (Sum.inl i) (Sum.inl j) = diagSq α i j := rfl
@[simp, grind =] lemma massBlockDiag_inl_inr (α β : Fin d → ℝ) (i j : Fin d) :
    massBlockDiag α β (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma massBlockDiag_inr_inl (α β : Fin d → ℝ) (i j : Fin d) :
    massBlockDiag α β (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma massBlockDiag_inr_inr (α β : Fin d → ℝ) (i j : Fin d) :
    massBlockDiag α β (Sum.inr i) (Sum.inr j) = diagSq β i j := rfl

/-- Explicit inverse of `massBlockDiag α β` when every entry of `α` and `β` is nonzero. -/
theorem massBlockDiag_inv {α β : Fin d → ℝ} (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0) :
    (massBlockDiag α β)⁻¹ =
      Matrix.fromBlocks (Matrix.diagonal fun j ↦ (α j ^ 2)⁻¹) 0 0
        (Matrix.diagonal fun j ↦ (β j ^ 2)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [massBlockDiag_def, diagSq_def, diagSq_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
  have h1 : (fun j ↦ α j ^ 2 * (α j ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) := by
    funext j; exact mul_inv_cancel₀ (pow_ne_zero 2 (hα j))
  have h2 : (fun j ↦ β j ^ 2 * (β j ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) := by
    funext j; exact mul_inv_cancel₀ (pow_ne_zero 2 (hβ j))
  rw [h1, h2, Matrix.diagonal_one, Matrix.fromBlocks_one]

/-- The multivariate Gaussian Hamiltonian equals the quadratic form
$\frac{1}{2} Y^T \mathcal{D}_{2d}^{-1} Y$ for nonzero standard deviations `α`, `β`. -/
theorem multivariateHamiltonian_eq_quadraticForm {α β : Fin d → ℝ}
    (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0) (q p : Fin d → ℝ) :
    multivariateHamiltonian α β q p =
      (1 / 2) * dotProduct (Sum.elim q p) ((massBlockDiag α β)⁻¹ *ᵥ Sum.elim q p) := by
  rw [massBlockDiag_inv hα hβ, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_diagonal,
    dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    multivariateHamiltonian_apply]
  congr 1; congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring

/-- Block-diagonal linear integrator matrix
$\mathcal{M}_{2d} = \begin{pmatrix} P & E + \Sigma^{-1} Q \\ E - \Sigma Q & P \end{pmatrix}$. -/
noncomputable def multiLinearMap (P Q E σ : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal P) (Matrix.diagonal fun j ↦ E j + (σ j)⁻¹ * Q j)
    (Matrix.diagonal fun j ↦ E j - σ j * Q j) (Matrix.diagonal P)
lemma multiLinearMap_def (P Q E σ : Fin d → ℝ) :
    multiLinearMap P Q E σ =
      Matrix.fromBlocks (Matrix.diagonal P) (Matrix.diagonal fun j ↦ E j + (σ j)⁻¹ * Q j)
        (Matrix.diagonal fun j ↦ E j - σ j * Q j) (Matrix.diagonal P) := rfl
@[simp, grind =] lemma multiLinearMap_inl_inl (P Q E σ : Fin d → ℝ) (i j : Fin d) :
    multiLinearMap P Q E σ (Sum.inl i) (Sum.inl j) = Matrix.diagonal P i j := rfl
@[simp, grind =] lemma multiLinearMap_inl_inr (P Q E σ : Fin d → ℝ) (i j : Fin d) :
    multiLinearMap P Q E σ (Sum.inl i) (Sum.inr j) =
      Matrix.diagonal (fun k ↦ E k + (σ k)⁻¹ * Q k) i j := rfl
@[simp, grind =] lemma multiLinearMap_inr_inl (P Q E σ : Fin d → ℝ) (i j : Fin d) :
    multiLinearMap P Q E σ (Sum.inr i) (Sum.inl j) =
      Matrix.diagonal (fun k ↦ E k - σ k * Q k) i j := rfl
@[simp, grind =] lemma multiLinearMap_inr_inr (P Q E σ : Fin d → ℝ) (i j : Fin d) :
    multiLinearMap P Q E σ (Sum.inr i) (Sum.inr j) = Matrix.diagonal P i j := rfl

/-- Explicit action of `multiLinearMap P Q E σ` on a stacked phase-space vector `Sum.elim q p`. -/
theorem multiLinearMap_mulVec (P Q E σ q p : Fin d → ℝ) :
    multiLinearMap P Q E σ *ᵥ Sum.elim q p =
      Sum.elim (fun j ↦ P j * q j + (E j + (σ j)⁻¹ * Q j) * p j)
        (fun j ↦ (E j - σ j * Q j) * q j + P j * p j) := by
  funext x; cases x <;> simp [multiLinearMap_def, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal]

/-- Momentum-flip involution $\mathrm{diag}(I_d, -I_d)$ on $2d$-dimensional phase space. -/
def momentumFlipMulti (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)
lemma momentumFlipMulti_def (d : ℕ) :
    momentumFlipMulti d = Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (-1) := rfl
@[simp, grind =] lemma momentumFlipMulti_inl_inl (i j : Fin d) :
    momentumFlipMulti d (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl
@[simp, grind =] lemma momentumFlipMulti_inl_inr (i j : Fin d) :
    momentumFlipMulti d (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma momentumFlipMulti_inr_inl (i j : Fin d) :
    momentumFlipMulti d (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma momentumFlipMulti_inr_inr (i j : Fin d) :
    momentumFlipMulti d (Sum.inr i) (Sum.inr j) = (-1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

/-- The momentum-flip matrix is an involution: `momentumFlipMulti d * momentumFlipMulti d = 1`. -/
@[simp, grind =] theorem momentumFlipMulti_mul_self (d : ℕ) :
    momentumFlipMulti d * momentumFlipMulti d = 1 := by
  rw [momentumFlipMulti_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

/-- Under the componentwise unit-determinant condition
$P_j^2 - (E_j + \sigma_j^{-1} Q_j)(E_j - \sigma_j Q_j) = 1$, `multiLinearMap P Q E σ` lies in
`Matrix.symplecticGroup (Fin d) ℝ`. -/
theorem multiLinearMap_mem_symplecticGroup {P Q E σ : Fin d → ℝ}
    (hdet : ∀ j, P j ^ 2 - (E j + (σ j)⁻¹ * Q j) * (E j - σ j * Q j) = 1) :
    multiLinearMap P Q E σ ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  rw [multiLinearMap_def, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq]; ring
    · simp [Matrix.diagonal_transpose, hij]
  · ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq]; ring
    · simp [Matrix.diagonal_transpose, hij]
  · ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← hdet i]; ring
    · simp [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, hij]

/-- Under the componentwise unit-determinant condition, `multiLinearMap P Q E σ` has
determinant `1`. -/
theorem det_multiLinearMap {P Q E σ : Fin d → ℝ}
    (hdet : ∀ j, P j ^ 2 - (E j + (σ j)⁻¹ * Q j) * (E j - σ j * Q j) = 1) :
    (multiLinearMap P Q E σ).det = 1 :=
  SymplecticGroup.det_eq_one (multiLinearMap_mem_symplecticGroup hdet)

/-- Under the componentwise unit-determinant condition, `multiLinearMap P Q E σ` is
momentum-flip reversible: `M * R * M = R`. -/
theorem multiLinearMap_reversible {P Q E σ : Fin d → ℝ}
    (hdet : ∀ j, P j ^ 2 - (E j + (σ j)⁻¹ * Q j) * (E j - σ j * Q j) = 1) :
    multiLinearMap P Q E σ * momentumFlipMulti d * multiLinearMap P Q E σ =
      momentumFlipMulti d := by
  rw [multiLinearMap_def, momentumFlipMulti_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, add_zero, zero_add, Matrix.neg_mul,
    Matrix.diagonal_mul_diagonal]
  congr 1
  · ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← hdet i]; ring
    · simp [hij]
  · ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq,
        Matrix.zero_apply]; ring
    · simp [hij]
  · ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq,
        Matrix.zero_apply]; ring
    · simp [hij]
  · ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← hdet i]; ring
    · simp [hij]

/-- Auxiliary scaled matrix $\mathcal{K}_{2d} = \mathcal{D}_{2d}^{-1/2} \mathcal{M}_{2d}$. -/
noncomputable def auxMatrixKMulti (α β P Q E : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun j ↦ P j / α j) (Matrix.diagonal fun j ↦ E j / α j + Q j / β j)
    (Matrix.diagonal fun j ↦ E j / β j - Q j / α j) (Matrix.diagonal fun j ↦ P j / β j)
lemma auxMatrixKMulti_def (α β P Q E : Fin d → ℝ) :
    auxMatrixKMulti α β P Q E =
      Matrix.fromBlocks
        (Matrix.diagonal fun j ↦ P j / α j) (Matrix.diagonal fun j ↦ E j / α j + Q j / β j)
        (Matrix.diagonal fun j ↦ E j / β j - Q j / α j) (Matrix.diagonal fun j ↦ P j / β j) := rfl

/-- Factorization $\mathcal{K}_{2d} = \mathrm{diag}(D_\alpha^{-1/2}, D_\beta^{-1/2})
\mathcal{M}_{2d}$ for nonzero standard deviations `α`, `β`. -/
theorem auxMatrixKMulti_eq_mul {α β : Fin d → ℝ} (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (P Q E : Fin d → ℝ) :
    auxMatrixKMulti α β P Q E =
      Matrix.fromBlocks (Matrix.diagonal fun j ↦ (α j)⁻¹) 0 0
        (Matrix.diagonal fun j ↦ (β j)⁻¹) * multiLinearMap P Q E (sigmaVec α β) := by
  rw [auxMatrixKMulti_def, multiLinearMap_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal, sigmaVec_apply]
  congr 1 <;> congr 1 <;> funext j
  · field_simp [hα j]
  · field_simp [hα j, hβ j]
  · field_simp [hα j, hβ j]
  · field_simp [hβ j]

/-- Exact multivariate energy-error matrix
$\mathcal{E}_{2d} = \mathcal{K}_{2d}^T \mathcal{K}_{2d} - \mathcal{D}_{2d}^{-1}$. -/
noncomputable def energyErrorMatrixMulti (α β P Q E : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  (auxMatrixKMulti α β P Q E)ᵀ * auxMatrixKMulti α β P Q E - (massBlockDiag α β)⁻¹
lemma energyErrorMatrixMulti_def (α β P Q E : Fin d → ℝ) :
    energyErrorMatrixMulti α β P Q E =
      (auxMatrixKMulti α β P Q E)ᵀ * auxMatrixKMulti α β P Q E - (massBlockDiag α β)⁻¹ := rfl

/-- When `E = 0`, `energyErrorMatrixMulti` simplifies to the block-diagonal matrix with diagonal
entries $(P_j^2 + Q_j^2 - 1) / \alpha_j^2$ and $(P_j^2 + Q_j^2 - 1) / \beta_j^2$. -/
theorem energyErrorMatrixMulti_eq_of_E_eq_zero {α β : Fin d → ℝ}
    (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0) (P Q : Fin d → ℝ) :
    energyErrorMatrixMulti α β P Q 0 =
      Matrix.fromBlocks
        (Matrix.diagonal fun j ↦ (P j ^ 2 + Q j ^ 2 - 1) / α j ^ 2) 0 0
        (Matrix.diagonal fun j ↦ (P j ^ 2 + Q j ^ 2 - 1) / β j ^ 2) := by
  rw [energyErrorMatrixMulti_def, auxMatrixKMulti_def, massBlockDiag_inv hα hβ,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Pi.zero_apply, zero_div,
    zero_add, zero_sub, neg_zero, add_zero]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij]
  · field_simp [hα j]; ring
  · field_simp [hα j, hβ j]; ring
  · field_simp [hα j, hβ j]; ring
  · field_simp [hβ j]; ring

/-- One-step energy error identity
$H(\mathcal{M}_{2d} Y) - H(Y) = \frac{1}{2} Y^T \mathcal{E}_{2d} Y$ for nonzero `α`, `β`. -/
theorem multivariateHamiltonian_step_sub {α β : Fin d → ℝ}
    (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0) (P Q E q p : Fin d → ℝ) :
    let y := Sum.elim q p
    let y' := multiLinearMap P Q E (sigmaVec α β) *ᵥ y
    multivariateHamiltonian α β (y' ∘ Sum.inl) (y' ∘ Sum.inr) -
        multivariateHamiltonian α β q p =
      (1 / 2) * dotProduct y (energyErrorMatrixMulti α β P Q E *ᵥ y) := by
  intro y y'
  have hy' : Sum.elim (y' ∘ Sum.inl) (y' ∘ Sum.inr) = y' := by funext x; cases x <;> rfl
  rw [multivariateHamiltonian_eq_quadraticForm hα hβ,
    multivariateHamiltonian_eq_quadraticForm hα hβ, hy']
  set S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal fun j ↦ (α j)⁻¹) 0 0 (Matrix.diagonal fun j ↦ (β j)⁻¹)
  have hS_sq : Sᵀ * S = (massBlockDiag α β)⁻¹ := by
    rw [massBlockDiag_inv hα hβ]
    simp only [S, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.diagonal_transpose,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.diagonal_mul_diagonal]
    congr 1 <;> congr 1 <;> funext j <;> field_simp [hα j, hβ j]
  have hK : auxMatrixKMulti α β P Q E = S * multiLinearMap P Q E (sigmaVec α β) :=
    auxMatrixKMulti_eq_mul hα hβ P Q E
  have hAtA : ∀ (A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (u : Fin d ⊕ Fin d → ℝ),
      dotProduct u ((Aᵀ * A) *ᵥ u) = dotProduct (A *ᵥ u) (A *ᵥ u) := fun A u ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hquad : dotProduct y' ((massBlockDiag α β)⁻¹ *ᵥ y') =
      dotProduct y (((auxMatrixKMulti α β P Q E)ᵀ * auxMatrixKMulti α β P Q E) *ᵥ y) := by
    rw [← hS_sq, hAtA S y', hAtA (auxMatrixKMulti α β P Q E) y, hK, ← Matrix.mulVec_mulVec]
  rw [energyErrorMatrixMulti_def, Matrix.sub_mulVec, dotProduct_sub, hquad]; ring

/-- Multivariate exact energy preservation when `E = 0`: the error matrix vanishes and
`multiLinearMap P Q 0 (sigmaVec α β)` preserves `multivariateHamiltonian α β` for all `n` steps. -/
theorem multi_energy_preserving_of_E_eq_zero {α β P Q E : Fin d → ℝ}
    (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (hdet : ∀ j, P j ^ 2 - (E j + (sigmaVec α β j)⁻¹ * Q j) * (E j - sigmaVec α β j * Q j) = 1)
    (hE : E = 0) :
    energyErrorMatrixMulti α β P Q E = 0 ∧
      ∀ (n : ℕ) (q p : Fin d → ℝ),
        let step : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ) :=
          fun y ↦ multiLinearMap P Q E (sigmaVec α β) *ᵥ y
        let yn := step^[n] (Sum.elim q p)
        multivariateHamiltonian α β (yn ∘ Sum.inl) (yn ∘ Sum.inr) =
          multivariateHamiltonian α β q p := by
  subst hE
  have hEzero : energyErrorMatrixMulti α β P Q 0 = 0 := by
    rw [energyErrorMatrixMulti_eq_of_E_eq_zero hα hβ P Q]
    have hpq : ∀ j, P j ^ 2 + Q j ^ 2 - 1 = 0 := fun j ↦ by
      have hj := hdet j
      have hσ : sigmaVec α β j ≠ 0 := div_ne_zero (hβ j) (hα j)
      simp only [Pi.zero_apply, zero_add, zero_sub] at hj
      have hmul : (sigmaVec α β j)⁻¹ * Q j * -(sigmaVec α β j * Q j) = -(Q j ^ 2) := by
        field_simp [hσ]
      linarith
    have hd1 : Matrix.diagonal (fun j ↦ (P j ^ 2 + Q j ^ 2 - 1) / α j ^ 2) = 0 := by
      rw [← Matrix.diagonal_zero]; congr 1; funext j; rw [hpq j, zero_div]
    have hd2 : Matrix.diagonal (fun j ↦ (P j ^ 2 + Q j ^ 2 - 1) / β j ^ 2) = 0 := by
      rw [← Matrix.diagonal_zero]; congr 1; funext j; rw [hpq j, zero_div]
    rw [hd1, hd2, Matrix.fromBlocks_zero]
  refine ⟨hEzero, fun n q p ↦ ?_⟩
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    set yk := (fun y ↦ multiLinearMap P Q 0 (sigmaVec α β) *ᵥ y)^[k] (Sum.elim q p)
    have hyk : Sum.elim (yk ∘ Sum.inl) (yk ∘ Sum.inr) = yk := by funext x; cases x <;> rfl
    have hstep := multivariateHamiltonian_step_sub hα hβ P Q 0 (yk ∘ Sum.inl) (yk ∘ Sum.inr)
    simp only [hyk, hEzero, Matrix.zero_mulVec, dotProduct_zero, mul_zero, sub_eq_zero] at hstep
    exact hstep.trans ih

end MultivariateGaussian

/-! ### 2. Separable Splitting Flows and Störmer–Verlet Method -/

section StormerVerlet

/-- Univariate exact kick semiflow $\varphi^{[Q]}_t(q, p) = (q, p - (t / \alpha^2) q)$. -/
noncomputable def phiQUni (α t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.1, y.2 - t / α ^ 2 * y.1)
lemma phiQUni_def (α t : ℝ) (y : ℝ × ℝ) : phiQUni α t y = (y.1, y.2 - t / α ^ 2 * y.1) := rfl
@[simp, grind =] lemma phiQUni_fst (α t : ℝ) (y : ℝ × ℝ) : (phiQUni α t y).1 = y.1 := rfl
@[simp, grind =] lemma phiQUni_snd (α t : ℝ) (y : ℝ × ℝ) :
    (phiQUni α t y).2 = y.2 - t / α ^ 2 * y.1 := rfl

/-- Univariate exact drift semiflow $\varphi^{[P]}_t(q, p) = (q + (t / \beta^2) p, p)$. -/
noncomputable def phiPUni (β t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.1 + t / β ^ 2 * y.2, y.2)
lemma phiPUni_def (β t : ℝ) (y : ℝ × ℝ) : phiPUni β t y = (y.1 + t / β ^ 2 * y.2, y.2) := rfl
@[simp, grind =] lemma phiPUni_fst (β t : ℝ) (y : ℝ × ℝ) :
    (phiPUni β t y).1 = y.1 + t / β ^ 2 * y.2 := rfl
@[simp, grind =] lemma phiPUni_snd (β t : ℝ) (y : ℝ × ℝ) : (phiPUni β t y).2 = y.2 := rfl

/-- `phiQUni` corresponds to `SeparableSplitting.kickStep` under `Prod.swap`. -/
theorem phiQUni_eq_swap_kickStep (α t : ℝ) (y : ℝ × ℝ) :
    phiQUni α t y =
      Prod.swap (SeparableSplitting.kickStep (fun q ↦ -q / α ^ 2) t (Prod.swap y)) := by
  ext; · rfl
  · simp [SeparableSplitting.kickStep_def]; ring

/-- `phiPUni` corresponds to `SeparableSplitting.driftStep` under `Prod.swap`. -/
theorem phiPUni_eq_swap_driftStep (β t : ℝ) (y : ℝ × ℝ) :
    phiPUni β t y =
      Prod.swap (SeparableSplitting.driftStep (fun p ↦ p / β ^ 2) t (Prod.swap y)) := by
  ext; · simp [SeparableSplitting.driftStep_def]; ring
  · rfl

/-- Velocity Störmer–Verlet splitting map
$\Psi_h^{(SV)} = \varphi^{[Q]}_{h/2} \circ \varphi^{[P]}_h \circ \varphi^{[Q]}_{h/2}$. -/
noncomputable def stormerVerletUni (α β h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  phiQUni α (h / 2) ∘ phiPUni β h ∘ phiQUni α (h / 2)
lemma stormerVerletUni_def (α β h : ℝ) :
    stormerVerletUni α β h = phiQUni α (h / 2) ∘ phiPUni β h ∘ phiQUni α (h / 2) := rfl

/-- Position Störmer–Verlet splitting map
$\varphi^{[P]}_{h/2} \circ \varphi^{[Q]}_h \circ \varphi^{[P]}_{h/2}$. -/
noncomputable def stormerVerletPosUni (α β h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  phiPUni β (h / 2) ∘ phiQUni α h ∘ phiPUni β (h / 2)
lemma stormerVerletPosUni_def (α β h : ℝ) :
    stormerVerletPosUni α β h = phiPUni β (h / 2) ∘ phiQUni α h ∘ phiPUni β (h / 2) := rfl

/-- Velocity Störmer–Verlet coincides with `SeparableSplitting.splittingStep` using
`SeparableSplitting.leapfrogKDKWeights` conjugated by `Prod.swap`. -/
theorem stormerVerletUni_eq_splittingStep (α β h : ℝ) :
    stormerVerletUni α β h =
      Prod.swap ∘
        SeparableSplitting.splittingStep (fun p : ℝ ↦ p / β ^ 2) (fun q : ℝ ↦ -q / α ^ 2)
          SeparableSplitting.leapfrogKDKWeights h ∘ Prod.swap := by
  funext y
  simp only [stormerVerletUni_def, Function.comp_apply,
    SeparableSplitting.splittingStep_leapfrogKDK, Prod.swap_prod_mk, Prod.fst_swap,
    Prod.snd_swap, smul_eq_mul]
  ext <;> simp <;> ring

/-- Position Störmer–Verlet coincides with `SeparableSplitting.splittingStep` using
`SeparableSplitting.leapfrogDKDWeights` conjugated by `Prod.swap`. -/
theorem stormerVerletPosUni_eq_splittingStep (α β h : ℝ) :
    stormerVerletPosUni α β h =
      Prod.swap ∘
        SeparableSplitting.splittingStep (fun p : ℝ ↦ p / β ^ 2) (fun q : ℝ ↦ -q / α ^ 2)
          SeparableSplitting.leapfrogDKDWeights h ∘ Prod.swap := by
  funext y
  simp only [stormerVerletPosUni_def, Function.comp_apply,
    SeparableSplitting.splittingStep_leapfrogDKD, Prod.swap_prod_mk, Prod.fst_swap,
    Prod.snd_swap, smul_eq_mul]
  ext <;> simp <;> ring

/-- Diagonal coefficient $\mathrm{p}_h = 1 - h_\sigma^2 / 2$ of velocity Störmer–Verlet. -/
noncomputable def svP (hσ : ℝ) : ℝ := 1 - hσ ^ 2 / 2
lemma svP_def (hσ : ℝ) : svP hσ = 1 - hσ ^ 2 / 2 := rfl
@[simp, grind =] lemma svP_apply (hσ : ℝ) : svP hσ = 1 - hσ ^ 2 / 2 := rfl

/-- Energy-error coefficient $\mathrm{e}_h = \sigma h_\sigma^3 / (4 (\sigma^2 + 1))$ of
velocity Störmer–Verlet. -/
noncomputable def svE (hσ σ : ℝ) : ℝ := σ * hσ ^ 3 / (4 * (σ ^ 2 + 1))
lemma svE_def (hσ σ : ℝ) : svE hσ σ = σ * hσ ^ 3 / (4 * (σ ^ 2 + 1)) := rfl
@[simp, grind =] lemma svE_apply (hσ σ : ℝ) : svE hσ σ = σ * hσ ^ 3 / (4 * (σ ^ 2 + 1)) := rfl

/-- Off-diagonal coefficient $\mathrm{q}_h = h_\sigma - \sigma \mathrm{e}_h$ of velocity
Störmer–Verlet. -/
noncomputable def svQ (hσ σ : ℝ) : ℝ := hσ - σ * svE hσ σ
lemma svQ_def (hσ σ : ℝ) : svQ hσ σ = hσ - σ * svE hσ σ := rfl
@[simp, grind =] lemma svQ_apply (hσ σ : ℝ) : svQ hσ σ = hσ - σ * svE hσ σ := rfl

/-- Matrix representation of velocity Störmer–Verlet on the univariate Gaussian test problem. -/
noncomputable def svMatrix (h α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - h ^ 2 / (2 * α ^ 2 * β ^ 2)
    | 0, 1 => h / β ^ 2
    | 1, 0 => -h / α ^ 2 + h ^ 3 / (4 * α ^ 4 * β ^ 2)
    | 1, 1 => 1 - h ^ 2 / (2 * α ^ 2 * β ^ 2)
lemma svMatrix_def (h α β : ℝ) :
    svMatrix h α β =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - h ^ 2 / (2 * α ^ 2 * β ^ 2)
        | 0, 1 => h / β ^ 2
        | 1, 0 => -h / α ^ 2 + h ^ 3 / (4 * α ^ 4 * β ^ 2)
        | 1, 1 => 1 - h ^ 2 / (2 * α ^ 2 * β ^ 2) := rfl
@[simp, grind =] lemma svMatrix_00 (h α β : ℝ) :
    svMatrix h α β 0 0 = 1 - h ^ 2 / (2 * α ^ 2 * β ^ 2) := rfl
@[simp, grind =] lemma svMatrix_01 (h α β : ℝ) : svMatrix h α β 0 1 = h / β ^ 2 := rfl
@[simp, grind =] lemma svMatrix_10 (h α β : ℝ) :
    svMatrix h α β 1 0 = -h / α ^ 2 + h ^ 3 / (4 * α ^ 4 * β ^ 2) := rfl
@[simp, grind =] lemma svMatrix_11 (h α β : ℝ) :
    svMatrix h α β 1 1 = 1 - h ^ 2 / (2 * α ^ 2 * β ^ 2) := rfl

/-- Velocity Störmer–Verlet acts linearly via `svMatrix h α β`. -/
theorem stormerVerletUni_eq_mulVec (α β h q p : ℝ) :
    let y' := stormerVerletUni α β h (q, p)
    ![y'.1, y'.2] = svMatrix h α β *ᵥ ![q, p] := by
  ext i; fin_cases i <;>
    simp [stormerVerletUni_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Canonical `(p, q, e, σ)` decomposition of `svMatrix h α β` for nonzero `α`, `β`. -/
theorem svMatrix_eq_tildeM {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (h : ℝ) :
    let hσ := h / (α * β)
    let σ := β / α
    svMatrix h α β =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => svP hσ
        | 0, 1 => svE hσ σ + σ⁻¹ * svQ hσ σ
        | 1, 0 => svE hσ σ - σ * svQ hσ σ
        | 1, 1 => svP hσ := by
  ext i j
  have hden : (β / α) ^ 2 + 1 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp only [svMatrix_def, Matrix.of_apply, svP_apply, svQ_apply, svE_apply] <;>
    field_simp [hα, hβ, hden] <;> ring

/-- Velocity Störmer–Verlet is area-preserving: `det (svMatrix h α β) = 1`. -/
theorem det_svMatrix (h α β : ℝ) : (svMatrix h α β).det = 1 := by
  rw [Matrix.det_fin_two]; simp only [svMatrix_00, svMatrix_01, svMatrix_10, svMatrix_11]; ring

/-- Velocity Störmer–Verlet is strictly stable ($\mathrm{p}_h^2 - 1 < 0$) for
$0 < h < 2 \alpha \beta$ with $\alpha, \beta > 0$. -/
theorem sv_stable {α β h : ℝ} (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h) (hbound : h < 2 * α * β) :
    svP (h / (α * β)) ^ 2 - 1 < 0 := by
  have hab : 0 < α * β := mul_pos hα hβ
  have hhσ_pos : 0 < h / (α * β) := div_pos hh hab
  have hhσ_lt : h / (α * β) < 2 := (div_lt_iff₀ hab).mpr (by linarith)
  have hsq_pos : 0 < (h / (α * β)) ^ 2 := sq_pos_of_pos hhσ_pos
  have hsq_lt : (h / (α * β)) ^ 2 < 4 := by nlinarith
  have hfac : svP (h / (α * β)) ^ 2 - 1 =
      (h / (α * β)) ^ 2 * ((h / (α * β)) ^ 2 - 4) / 4 := by simp only [svP_apply]; ring
  rw [hfac]; nlinarith

/-- Exact algebraic expectation factor
$\frac{1}{2}(\sigma + \sigma^{-1})^2 \mathrm{e}_h^2 = \frac{1}{32} h_\sigma^6$ ($\sigma \ne 0$). -/
theorem svE_expectation_factor {σ : ℝ} (hσ0 : σ ≠ 0) (hσ : ℝ) :
    (1 / 2) * (σ + σ⁻¹) ^ 2 * svE hσ σ ^ 2 = (1 / 32) * hσ ^ 6 := by
  have hden : σ ^ 2 + 1 ≠ 0 := by positivity
  simp only [svE_apply]; field_simp [hσ0, hden]; ring

/-- Velocity Störmer–Verlet does not preserve the univariate Gaussian Hamiltonian for any
nonzero `α`, `β`, `h`. -/
theorem sv_not_energy_preserving {α β h : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hh : h ≠ 0) :
    ∃ q p : ℝ,
      let y' := stormerVerletUni α β h (q, p)
      (1 / 2) * (y'.1 ^ 2 / α ^ 2 + y'.2 ^ 2 / β ^ 2) ≠
        (1 / 2) * (q ^ 2 / α ^ 2 + p ^ 2 / β ^ 2) := by
  refine ⟨0, β, ?_⟩
  intro y' heq
  have hdiff : (1 / 2) * (y'.1 ^ 2 / α ^ 2 + y'.2 ^ 2 / β ^ 2) -
      (1 / 2) * (0 ^ 2 / α ^ 2 + β ^ 2 / β ^ 2) = (h / (α * β)) ^ 4 / 8 := by
    simp only [y', stormerVerletUni_def, Function.comp_apply, phiQUni_fst, phiQUni_snd,
      phiPUni_fst, phiPUni_snd]
    field_simp [hα, hβ]; ring
  have hfrac : h / (α * β) ≠ 0 := div_ne_zero hh (mul_ne_zero hα hβ)
  have hpos : 0 < (h / (α * β)) ^ 4 / 8 := by positivity
  linarith

end StormerVerlet

/-! ### 3. One-Parameter Family `nSP2S` -/

section NSP2S

/-- Five-stage weight list for the one-parameter splitting family `nSP2S`. -/
noncomputable def nsp2sWeights (b : ℝ) : List (ℝ ⊕ ℝ) :=
  [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b]
lemma nsp2sWeights_def (b : ℝ) :
    nsp2sWeights b =
      [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b] := rfl

/-- The `nSP2S` weight list is first-order consistent for every real parameter `b`. -/
theorem isConsistentWeights_nsp2sWeights (b : ℝ) :
    SeparableSplitting.IsConsistentWeights (nsp2sWeights b) := by
  rw [SeparableSplitting.isConsistentWeights_iff, nsp2sWeights_def]
  constructor <;>
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, Sum.elim_inl, id_eq, List.sum_cons,
      List.sum_nil]
  · norm_num
  · ring

/-- The `nSP2S` weight list is palindromic (time-symmetric) for every real parameter `b`. -/
theorem isTimeSymmetricWeights_nsp2sWeights (b : ℝ) :
    SeparableSplitting.IsTimeSymmetricWeights (nsp2sWeights b) := rfl

/-- One-parameter second-order splitting map `nSP2S`:
$\Psi_h^{(b)} = \varphi^{[Q]}_{b h} \circ \varphi^{[P]}_{h/2} \circ
\varphi^{[Q]}_{(1 - 2 b) h} \circ \varphi^{[P]}_{h/2} \circ \varphi^{[Q]}_{b h}$. -/
noncomputable def nsp2sUni (α β b h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  phiQUni α (b * h) ∘ phiPUni β (h / 2) ∘ phiQUni α ((1 - 2 * b) * h) ∘
    phiPUni β (h / 2) ∘ phiQUni α (b * h)
lemma nsp2sUni_def (α β b h : ℝ) :
    nsp2sUni α β b h =
      phiQUni α (b * h) ∘ phiPUni β (h / 2) ∘ phiQUni α ((1 - 2 * b) * h) ∘
        phiPUni β (h / 2) ∘ phiQUni α (b * h) := rfl

/-- Exact correspondence between `nsp2sUni` and `SeparableSplitting.splittingStep` with
`nsp2sWeights b` conjugated by `Prod.swap`. -/
theorem nsp2sUni_eq_splittingStep (α β b h : ℝ) :
    nsp2sUni α β b h =
      Prod.swap ∘
        SeparableSplitting.splittingStep (fun p : ℝ ↦ p / β ^ 2) (fun q : ℝ ↦ -q / α ^ 2)
          (nsp2sWeights b) h ∘ Prod.swap := by
  funext y
  simp only [nsp2sUni_def, nsp2sWeights_def, Function.comp_apply,
    SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr,
    SeparableSplitting.driftStep_def, SeparableSplitting.kickStep_def,
    Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap, smul_eq_mul]
  ext <;> simp <;> ring

private lemma isSymplecticFDerivAt_swap_conj {Φ : ℝ × ℝ → ℝ × ℝ} {y : ℝ × ℝ}
    (hΦ : SeparableSplitting.IsSymplecticFDerivAt Φ (Prod.swap y)) :
    SeparableSplitting.IsSymplecticFDerivAt (Prod.swap ∘ Φ ∘ Prod.swap) y := by
  rcases hΦ with ⟨L, hL, hsym⟩
  let sw : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hsw_eq : (sw : ℝ × ℝ → ℝ × ℝ) = Prod.swap := by funext z; rfl
  have hsw_deriv : ∀ z : ℝ × ℝ, HasFDerivAt Prod.swap sw z := fun z ↦ by
    rw [← hsw_eq]; exact sw.hasFDerivAt
  refine ⟨sw.comp (L.comp sw), (hsw_deriv (Φ (Prod.swap y))).comp y (hL.comp y (hsw_deriv y)), ?_⟩
  intro u v
  have h1 := hsym (Prod.swap u) (Prod.swap v)
  simp only [SeparableSplitting.pairingSymplecticForm_apply, ContinuousLinearMap.comp_apply,
    hsw_eq, Prod.fst_swap, Prod.snd_swap, RCLike.inner_apply, conj_trivial] at h1 ⊢
  linarith

/-- Every `nSP2S` map `nsp2sUni α β b h` is Fréchet symplectic at every point of `ℝ × ℝ`,
derived directly from `SeparableSplitting.isSymplecticFDerivAt_splittingStep`. -/
theorem isSymplecticFDerivAt_nsp2sUni (α β b h : ℝ) (y : ℝ × ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt (nsp2sUni α β b h) y := by
  rw [nsp2sUni_eq_splittingStep]
  refine isSymplecticFDerivAt_swap_conj ?_
  refine SeparableSplitting.isSymplecticFDerivAt_splittingStep ?_ ?_ (nsp2sWeights b) h
    (Prod.swap y)
  · intro p
    refine ⟨(1 / β ^ 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ, ?_, fun u v ↦ ?_⟩
    · have hfun : (fun x : ℝ ↦ x / β ^ 2) = fun x ↦ (1 / β ^ 2 : ℝ) • x := by
        funext x; simp only [smul_eq_mul]; ring
      rw [hfun]; exact (hasFDerivAt_id (𝕜 := ℝ) p).const_smul (1 / β ^ 2 : ℝ)
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial]; ring
  · intro q
    refine ⟨(-1 / α ^ 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ, ?_, fun u v ↦ ?_⟩
    · have hfun : (fun x : ℝ ↦ -x / α ^ 2) = fun x ↦ (-1 / α ^ 2 : ℝ) • x := by
        funext x; simp only [smul_eq_mul]; ring
      rw [hfun]; exact (hasFDerivAt_id (𝕜 := ℝ) q).const_smul (-1 / α ^ 2 : ℝ)
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial]; ring

/-- Exact time-reversibility of `nsp2sUni`: stepping by `h` then `-h` recovers the initial state. -/
theorem nsp2sUni_neg_self (α β b h : ℝ) (y : ℝ × ℝ) :
    nsp2sUni α β b (-h) (nsp2sUni α β b h y) = y := by
  rw [nsp2sUni_eq_splittingStep, nsp2sUni_eq_splittingStep]
  simp only [Function.comp_apply, Prod.swap_swap]
  rw [(isTimeSymmetricWeights_nsp2sWeights b).splittingStep_neg_self]
  exact Prod.swap_swap y

/-- At `b = 0`, `nsp2sUni` reduces to the position Störmer–Verlet integrator. -/
theorem nsp2sUni_zero (α β h : ℝ) : nsp2sUni α β 0 h = stormerVerletPosUni α β h := by
  funext y; ext <;> simp [nsp2sUni_def, stormerVerletPosUni_def]

/-- At `b = 1 / 2`, `nsp2sUni` reduces to the velocity Störmer–Verlet integrator. -/
theorem nsp2sUni_half (α β h : ℝ) : nsp2sUni α β (1 / 2) h = stormerVerletUni α β h := by
  funext y; ext <;> simp [nsp2sUni_def, stormerVerletUni_def] <;> ring

/-- Diagonal coefficient $\mathrm{p}_h = 1 - h_\sigma^2 / 2 + \frac{1}{4} b (1 - 2 b) h_\sigma^4$
of `nSP2S`. -/
noncomputable def nsp2sP (b hσ : ℝ) : ℝ := 1 - hσ ^ 2 / 2 + hσ ^ 4 / 4 * b * (1 - 2 * b)
lemma nsp2sP_def (b hσ : ℝ) :
    nsp2sP b hσ = 1 - hσ ^ 2 / 2 + hσ ^ 4 / 4 * b * (1 - 2 * b) := rfl
@[simp, grind =] lemma nsp2sP_apply (b hσ : ℝ) :
    nsp2sP b hσ = 1 - hσ ^ 2 / 2 + hσ ^ 4 / 4 * b * (1 - 2 * b) := rfl

/-- Energy-error coefficient $\mathrm{e}_h(b)$ of `nSP2S`. -/
noncomputable def nsp2sE (b hσ σ : ℝ) : ℝ :=
  hσ ^ 3 * σ / (4 * (σ ^ 2 + 1)) * (2 * b ^ 3 * hσ ^ 2 - b ^ 2 * hσ ^ 2 - 4 * b ^ 2 + 6 * b - 1)
lemma nsp2sE_def (b hσ σ : ℝ) :
    nsp2sE b hσ σ =
      hσ ^ 3 * σ / (4 * (σ ^ 2 + 1)) *
        (2 * b ^ 3 * hσ ^ 2 - b ^ 2 * hσ ^ 2 - 4 * b ^ 2 + 6 * b - 1) := rfl
@[simp, grind =] lemma nsp2sE_apply (b hσ σ : ℝ) :
    nsp2sE b hσ σ =
      hσ ^ 3 * σ / (4 * (σ ^ 2 + 1)) *
        (2 * b ^ 3 * hσ ^ 2 - b ^ 2 * hσ ^ 2 - 4 * b ^ 2 + 6 * b - 1) := rfl

/-- Off-diagonal coefficient $\mathrm{q}_h(b)$ of `nSP2S` (corrected Section 4.3 formula for
$\sigma = \beta / \alpha$). -/
noncomputable def nsp2sQ (b hσ σ : ℝ) : ℝ :=
  σ ^ 2 * b ^ 2 * (1 - 2 * b) / (4 * (σ ^ 2 + 1)) * hσ ^ 5 +
    (4 * σ ^ 2 * b ^ 2 + 2 * b - 4 * b * σ ^ 2 - 1) / (4 * (σ ^ 2 + 1)) * hσ ^ 3 + hσ
lemma nsp2sQ_def (b hσ σ : ℝ) :
    nsp2sQ b hσ σ =
      σ ^ 2 * b ^ 2 * (1 - 2 * b) / (4 * (σ ^ 2 + 1)) * hσ ^ 5 +
        (4 * σ ^ 2 * b ^ 2 + 2 * b - 4 * b * σ ^ 2 - 1) / (4 * (σ ^ 2 + 1)) * hσ ^ 3 + hσ := rfl
@[simp, grind =] lemma nsp2sQ_apply (b hσ σ : ℝ) :
    nsp2sQ b hσ σ =
      σ ^ 2 * b ^ 2 * (1 - 2 * b) / (4 * (σ ^ 2 + 1)) * hσ ^ 5 +
        (4 * σ ^ 2 * b ^ 2 + 2 * b - 4 * b * σ ^ 2 - 1) / (4 * (σ ^ 2 + 1)) * hσ ^ 3 + hσ := rfl

/-- Explicit $2 \times 2$ linear matrix of `nsp2sUni α β b h`. -/
noncomputable def nsp2sMatrix (b h α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let hσ := h / (α * β)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => nsp2sP b hσ
    | 0, 1 => h / β ^ 2 * (1 - (1 - 2 * b) / 4 * hσ ^ 2)
    | 1, 0 => h / α ^ 2 * (-1 + b * (1 - b) * hσ ^ 2 - b ^ 2 * (1 - 2 * b) / 4 * hσ ^ 4)
    | 1, 1 => nsp2sP b hσ
lemma nsp2sMatrix_def (b h α β : ℝ) :
    nsp2sMatrix b h α β =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => nsp2sP b (h / (α * β))
        | 0, 1 => h / β ^ 2 * (1 - (1 - 2 * b) / 4 * (h / (α * β)) ^ 2)
        | 1, 0 =>
          h / α ^ 2 *
            (-1 + b * (1 - b) * (h / (α * β)) ^ 2 -
              b ^ 2 * (1 - 2 * b) / 4 * (h / (α * β)) ^ 4)
        | 1, 1 => nsp2sP b (h / (α * β)) := rfl
@[simp, grind =] lemma nsp2sMatrix_00 (b h α β : ℝ) :
    nsp2sMatrix b h α β 0 0 = nsp2sP b (h / (α * β)) := rfl
@[simp, grind =] lemma nsp2sMatrix_01 (b h α β : ℝ) :
    nsp2sMatrix b h α β 0 1 = h / β ^ 2 * (1 - (1 - 2 * b) / 4 * (h / (α * β)) ^ 2) := rfl
@[simp, grind =] lemma nsp2sMatrix_10 (b h α β : ℝ) :
    nsp2sMatrix b h α β 1 0 =
      h / α ^ 2 * (-1 + b * (1 - b) * (h / (α * β)) ^ 2 -
        b ^ 2 * (1 - 2 * b) / 4 * (h / (α * β)) ^ 4) := rfl
@[simp, grind =] lemma nsp2sMatrix_11 (b h α β : ℝ) :
    nsp2sMatrix b h α β 1 1 = nsp2sP b (h / (α * β)) := rfl

/-- `nsp2sUni α β b h` acts linearly via `nsp2sMatrix b h α β`. -/
theorem nsp2sUni_eq_mulVec (α β b h q p : ℝ) :
    let y' := nsp2sUni α β b h (q, p)
    ![y'.1, y'.2] = nsp2sMatrix b h α β *ᵥ ![q, p] := by
  ext i; fin_cases i <;>
    simp [nsp2sUni_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Canonical `(p, q, e, σ)` decomposition of `nsp2sMatrix b h α β` for nonzero `α`, `β`. -/
theorem nsp2sMatrix_eq_tildeM {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (b h : ℝ) :
    let hσ := h / (α * β)
    let σ := β / α
    nsp2sMatrix b h α β =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => nsp2sP b hσ
        | 0, 1 => nsp2sE b hσ σ + σ⁻¹ * nsp2sQ b hσ σ
        | 1, 0 => nsp2sE b hσ σ - σ * nsp2sQ b hσ σ
        | 1, 1 => nsp2sP b hσ := by
  ext i j
  have hden : (β / α) ^ 2 + 1 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp only [nsp2sMatrix_def, Matrix.of_apply, nsp2sP_apply, nsp2sE_apply, nsp2sQ_apply] <;>
    field_simp [hα, hβ, hden] <;> ring

/-- `nsp2sMatrix b h α β` has unit determinant for all `b`, `h`, `α`, `β`. -/
theorem det_nsp2sMatrix (b h α β : ℝ) : (nsp2sMatrix b h α β).det = 1 := by
  by_cases hα : α = 0
  · subst hα; rw [Matrix.det_fin_two]; simp
  by_cases hβ : β = 0
  · subst hβ; rw [Matrix.det_fin_two]; simp
  rw [Matrix.det_fin_two]
  simp only [nsp2sMatrix_00, nsp2sMatrix_01, nsp2sMatrix_10, nsp2sMatrix_11, nsp2sP_apply]
  field_simp [hα, hβ]; ring

/-- Componentwise unit-determinant identity for `(nsp2sP, nsp2sQ, nsp2sE)` when `σ ≠ 0`. -/
theorem nsp2s_det_identity {σ : ℝ} (hσ0 : σ ≠ 0) (b hσ : ℝ) :
    nsp2sP b hσ ^ 2 - (nsp2sE b hσ σ + σ⁻¹ * nsp2sQ b hσ σ) *
      (nsp2sE b hσ σ - σ * nsp2sQ b hσ σ) = 1 := by
  have hden : σ ^ 2 + 1 ≠ 0 := by positivity
  simp only [nsp2sP_apply, nsp2sE_apply, nsp2sQ_apply]; field_simp [hσ0, hden]; ring

/-- Counterexample showing that Section 4.2's displayed $\mathrm{q}_h$ formula differs from the
exact `nsp2sQ` formula at $\sigma = 3 / 2$, $b = 1 / 5$, $h_\sigma = 1 / 6$. -/
theorem nsp2sQ_sec42_discrepancy :
    let σ : ℝ := 3 / 2
    let b : ℝ := 1 / 5
    let hσ : ℝ := 1 / 6
    b ^ 2 * (1 - 2 * b) / (4 * (σ ^ 2 + 1)) * hσ ^ 5 +
        (4 * b ^ 2 + 2 * b * σ ^ 2 - 4 * b - σ ^ 2) / (4 * (σ ^ 2 + 1)) * hσ ^ 3 + hσ ≠
      nsp2sQ b hσ σ := by simp only [nsp2sQ_apply]; norm_num

/-- Factorized form of `nsp2sP b hσ - 1`. -/
theorem nsp2sP_sub_one (b hσ : ℝ) :
    nsp2sP b hσ - 1 = -(1 / 2) * hσ ^ 2 * (1 - (1 / 2) * b * (1 - 2 * b) * hσ ^ 2) := by
  simp only [nsp2sP_apply]; ring

/-- Factorized form of `nsp2sP b hσ + 1`. -/
theorem nsp2sP_add_one (b hσ : ℝ) :
    nsp2sP b hσ + 1 = (1 / 2) * (2 - b * hσ ^ 2) * (2 - (1 / 2 - b) * hσ ^ 2) := by
  simp only [nsp2sP_apply]; ring

/-- Strict stability of `nSP2S` ($\mathrm{p}_h^2 - 1 < 0$) on the open stability interval
$0 < h_\sigma < \min\{\sqrt{2 / b}, \sqrt{2 / (1 / 2 - b)}\}$ for $0 < b < 1 / 2$. -/
theorem nsp2s_stable_of_stability_interval {b hσ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1 / 2) (hh0 : 0 < hσ)
    (hh_lt : hσ < min (Real.sqrt (2 / b)) (Real.sqrt (2 / (1 / 2 - b)))) :
    nsp2sP b hσ ^ 2 - 1 < 0 := by
  have h1 : hσ < Real.sqrt (2 / b) := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have h2 : hσ < Real.sqrt (2 / (1 / 2 - b)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have hsq1 : hσ ^ 2 < 2 / b := by
    calc hσ ^ 2 < Real.sqrt (2 / b) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / b)]) h1
      _ = 2 / b := Real.sq_sqrt (by positivity)
  have hsq2 : hσ ^ 2 < 2 / (1 / 2 - b) := by
    have hpos : 0 ≤ 2 / (1 / 2 - b) := div_nonneg (by norm_num) (by linarith)
    calc hσ ^ 2 < Real.sqrt (2 / (1 / 2 - b)) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / (1 / 2 - b))]) h2
      _ = 2 / (1 / 2 - b) := Real.sq_sqrt hpos
  have hb_mul : b * hσ ^ 2 < 2 := by have := (lt_div_iff₀ hb0).mp hsq1; linarith
  have hhalf_mul : (1 / 2 - b) * hσ ^ 2 < 2 := by
    have := (lt_div_iff₀ (by linarith : 0 < 1 / 2 - b)).mp hsq2; linarith
  have hadd_pos : 0 < nsp2sP b hσ + 1 := by rw [nsp2sP_add_one]; nlinarith
  have hprod_lt : (1 / 2) * b * (1 - 2 * b) * hσ ^ 2 < 1 := by
    have heq : (1 / 2) * b * (1 - 2 * b) * hσ ^ 2 = (1 / 2 - b) * (b * hσ ^ 2) := by ring
    rw [heq]; nlinarith
  have hsub_neg : nsp2sP b hσ - 1 < 0 := by
    rw [nsp2sP_sub_one]; have hsq_pos : 0 < hσ ^ 2 := sq_pos_of_pos hh0; nlinarith
  have hfac : nsp2sP b hσ ^ 2 - 1 = (nsp2sP b hσ - 1) * (nsp2sP b hσ + 1) := by ring
  rw [hfac]; nlinarith

/-- Cubic energy-error polynomial
$R(b, h) = 2 (h / (\alpha \beta))^2 b^3 - (4 + (h / (\alpha \beta))^2) b^2 + 6 b - 1$. -/
noncomputable def energyPolyR (α β b h : ℝ) : ℝ :=
  2 * (h / (α * β)) ^ 2 * b ^ 3 - (4 + (h / (α * β)) ^ 2) * b ^ 2 + 6 * b - 1
lemma energyPolyR_def (α β b h : ℝ) :
    energyPolyR α β b h =
      2 * (h / (α * β)) ^ 2 * b ^ 3 - (4 + (h / (α * β)) ^ 2) * b ^ 2 + 6 * b - 1 := rfl
@[simp, grind =] lemma energyPolyR_apply (α β b h : ℝ) :
    energyPolyR α β b h =
      2 * (h / (α * β)) ^ 2 * b ^ 3 - (4 + (h / (α * β)) ^ 2) * b ^ 2 + 6 * b - 1 := rfl

/-- Factorization of `nsp2sE` in terms of `energyPolyR`. -/
theorem nsp2sE_eq_mul_energyPolyR (α β b h : ℝ) :
    nsp2sE b (h / (α * β)) (β / α) =
      (h / (α * β)) ^ 3 * (β / α) / (4 * ((β / α) ^ 2 + 1)) * energyPolyR α β b h := by
  simp only [nsp2sE_apply, energyPolyR_apply]; ring

/-- Every real root of `energyPolyR α β b h = 0` is strictly positive. -/
theorem energyPolyR_root_pos {α β b h : ℝ} (hR : energyPolyR α β b h = 0) : 0 < b := by
  by_contra hle; push Not at hle
  have hsq : 0 ≤ (h / (α * β)) ^ 2 := sq_nonneg _
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hb3 : b ^ 3 ≤ 0 := by nlinarith
  have hneg : energyPolyR α β b h ≤ -1 := by simp only [energyPolyR_apply]; nlinarith
  linarith

/-- Univariate energy preservation for `nsp2sUni` when `energyPolyR α β b h = 0`:
`nsp2sE = 0` and every `n`-step iterate preserves $\frac{1}{2}(q^2 / \alpha^2 + p^2 / \beta^2)$. -/
theorem thm_Th1_energy_preserving {α β b h : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hR : energyPolyR α β b h = 0) :
    nsp2sE b (h / (α * β)) (β / α) = 0 ∧
      ∀ (n : ℕ) (q p : ℝ),
        let yn := (nsp2sUni α β b h)^[n] (q, p)
        (1 / 2) * (yn.1 ^ 2 / α ^ 2 + yn.2 ^ 2 / β ^ 2) =
          (1 / 2) * (q ^ 2 / α ^ 2 + p ^ 2 / β ^ 2) := by
  have hE : nsp2sE b (h / (α * β)) (β / α) = 0 := by
    rw [nsp2sE_eq_mul_energyPolyR, hR, mul_zero]
  refine ⟨hE, fun n q p ↦ ?_⟩
  have h1step : ∀ u v : ℝ,
      let y' := nsp2sUni α β b h (u, v)
      (1 / 2) * (y'.1 ^ 2 / α ^ 2 + y'.2 ^ 2 / β ^ 2) =
        (1 / 2) * (u ^ 2 / α ^ 2 + v ^ 2 / β ^ 2) := by
    intro u v; dsimp only
    have hσ0 : β / α ≠ 0 := div_ne_zero hβ hα
    have hmv := nsp2sUni_eq_mulVec α β b h u v
    have hm := nsp2sMatrix_eq_tildeM hα hβ b h
    have hq' : (nsp2sUni α β b h (u, v)).1 =
        nsp2sP b (h / (α * β)) * u + ((β / α)⁻¹ * nsp2sQ b (h / (α * β)) (β / α)) * v := by
      have h0 := congrFun hmv 0
      simp only [Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
      rw [hm] at h0
      simp only [Matrix.of_apply] at h0
      rw [hE, zero_add] at h0; exact h0
    have hp' : (nsp2sUni α β b h (u, v)).2 =
        (-(β / α * nsp2sQ b (h / (α * β)) (β / α))) * u + nsp2sP b (h / (α * β)) * v := by
      have h1 := congrFun hmv 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_fin_one] at h1
      rw [hm] at h1
      simp only [Matrix.of_apply] at h1
      rw [hE, zero_sub] at h1; exact h1
    have hpq : nsp2sP b (h / (α * β)) ^ 2 + nsp2sQ b (h / (α * β)) (β / α) ^ 2 - 1 = 0 := by
      have hdet := nsp2s_det_identity hσ0 b (h / (α * β))
      rw [hE, zero_add, zero_sub] at hdet
      have hmul : (β / α)⁻¹ * nsp2sQ b (h / (α * β)) (β / α) *
          -(β / α * nsp2sQ b (h / (α * β)) (β / α)) =
          -(nsp2sQ b (h / (α * β)) (β / α) ^ 2) := by field_simp [hσ0]
      linarith
    rw [hq', hp']
    have hdiff :
        (1 / 2) * ((nsp2sP b (h / (α * β)) * u +
              (β / α)⁻¹ * nsp2sQ b (h / (α * β)) (β / α) * v) ^ 2 / α ^ 2 +
            (-(β / α * nsp2sQ b (h / (α * β)) (β / α)) * u +
              nsp2sP b (h / (α * β)) * v) ^ 2 / β ^ 2) -
          (1 / 2) * (u ^ 2 / α ^ 2 + v ^ 2 / β ^ 2) =
        (1 / 2) * (nsp2sP b (h / (α * β)) ^ 2 + nsp2sQ b (h / (α * β)) (β / α) ^ 2 - 1) *
          (u ^ 2 / α ^ 2 + v ^ 2 / β ^ 2) := by field_simp [hα, hβ]; ring
    rw [hpq, mul_zero, zero_mul] at hdiff; linarith
  induction n with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply']; exact (h1step _ _).trans ih

/-- Lower endpoint $b_{\min} = (3 - \sqrt{5}) / 4$ of the energy-preserving parameter interval. -/
noncomputable def bMin : ℝ := (3 - Real.sqrt 5) / 4
lemma bMin_def : bMin = (3 - Real.sqrt 5) / 4 := rfl

/-- Upper endpoint $b_{\max} = 1 / 4$ of the stable energy-preserving parameter interval. -/
noncomputable def bMax : ℝ := 1 / 4
lemma bMax_def : bMax = 1 / 4 := rfl

/-- Dimensionless energy-preserving step size
$h_b = \sqrt{(4 b^2 - 6 b + 1) / (b^2 (2 b - 1))}$. -/
noncomputable def stepSizeHb (b : ℝ) : ℝ :=
  Real.sqrt ((4 * b ^ 2 - 6 * b + 1) / (b ^ 2 * (2 * b - 1)))
lemma stepSizeHb_def (b : ℝ) :
    stepSizeHb b = Real.sqrt ((4 * b ^ 2 - 6 * b + 1) / (b ^ 2 * (2 * b - 1))) := rfl

private lemma bMin_pos : 0 < bMin := by
  rw [bMin_def]
  have h : Real.sqrt 5 < 3 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < 3 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  linarith

private lemma quad_neg_of_bMin_lt {b : ℝ} (hb_lo : bMin < b) (hb_hi : b < 1 / 2) :
    4 * b ^ 2 - 6 * b + 1 < 0 := by
  have hfac : 4 * b ^ 2 - 6 * b + 1 =
      4 * (b - (3 - Real.sqrt 5) / 4) * (b - (3 + Real.sqrt 5) / 4) := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith
  rw [hfac]
  have h1 : 0 < b - (3 - Real.sqrt 5) / 4 := by rw [bMin_def] at hb_lo; linarith
  have h2 : b - (3 + Real.sqrt 5) / 4 < 0 := by
    have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); linarith
  nlinarith

/-- Squared step size identity for `stepSizeHb b` when `bMin < b < 1 / 2`. -/
theorem stepSizeHb_sq {b : ℝ} (hb_lo : bMin < b) (hb_hi : b < 1 / 2) :
    stepSizeHb b ^ 2 = (4 * b ^ 2 - 6 * b + 1) / (b ^ 2 * (2 * b - 1)) := by
  have hb0 : 0 < b := lt_trans bMin_pos hb_lo
  have hnum : 4 * b ^ 2 - 6 * b + 1 < 0 := quad_neg_of_bMin_lt hb_lo hb_hi
  have hden : b ^ 2 * (2 * b - 1) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hb0) (by linarith)
  rw [stepSizeHb_def, Real.sq_sqrt (le_of_lt (div_pos_of_neg_of_neg hnum hden))]

/-- Strict positivity of `stepSizeHb b` for `bMin < b < 1 / 2`. -/
theorem stepSizeHb_pos {b : ℝ} (hb_lo : bMin < b) (hb_hi : b < 1 / 2) :
    0 < stepSizeHb b := by
  have hb0 : 0 < b := lt_trans bMin_pos hb_lo
  have hnum : 4 * b ^ 2 - 6 * b + 1 < 0 := quad_neg_of_bMin_lt hb_lo hb_hi
  have hden : b ^ 2 * (2 * b - 1) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hb0) (by linarith)
  rw [stepSizeHb_def]; exact Real.sqrt_pos.mpr (div_pos_of_neg_of_neg hnum hden)

/-- `h = α * β * stepSizeHb b` annihilates `energyPolyR` for `bMin < b < 1 / 2` and `α, β ≠ 0`. -/
theorem energyPolyR_stepSizeHb {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hb_lo : bMin < b) (hb_hi : b < 1 / 2) :
    energyPolyR α β b (α * β * stepSizeHb b) = 0 := by
  have hb0 : b ≠ 0 := ne_of_gt (lt_trans bMin_pos hb_lo)
  have h2b : 2 * b - 1 ≠ 0 := by linarith
  have hdiv : α * β * stepSizeHb b / (α * β) = stepSizeHb b := by field_simp [hα, hβ]
  simp only [energyPolyR_apply, hdiv, stepSizeHb_sq hb_lo hb_hi]
  field_simp [hb0, h2b]; ring

/-- Closed-form identity `nsp2sP b (stepSizeHb b) + 1 = (1 - 4 * b) ^ 2 / (4 * b ^ 3)` for
`bMin < b < 1 / 2`. -/
theorem nsp2sP_stepSizeHb_add_one {b : ℝ} (hb_lo : bMin < b) (hb_hi : b < 1 / 2) :
    nsp2sP b (stepSizeHb b) + 1 = (1 - 4 * b) ^ 2 / (4 * b ^ 3) := by
  have hb0 : b ≠ 0 := ne_of_gt (lt_trans bMin_pos hb_lo)
  have h2b : 2 * b - 1 ≠ 0 := by linarith
  have h4 : stepSizeHb b ^ 4 = stepSizeHb b ^ 2 * stepSizeHb b ^ 2 := by ring
  rw [nsp2sP_apply, h4, stepSizeHb_sq hb_lo hb_hi]
  set u := 4 * b ^ 2 - 6 * b + 1
  set v := 2 * b - 1
  have hden0 : b ^ 2 * v * 2 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb0) h2b) (by norm_num)
  have hden1 : b ^ 2 * v * (b ^ 2 * v) * 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb0) h2b)
      (mul_ne_zero (pow_ne_zero 2 hb0) h2b)) (by norm_num)
  have hden3 : 4 * b ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hb0)
  rw [div_div, div_mul_div_comm, div_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hsub : 1 - u / (b ^ 2 * v * 2) = (b ^ 2 * v * 2 - u) / (b ^ 2 * v * 2) := by
    rw [sub_div, div_self hden0]
  rw [hsub, div_add_div _ _ hden0 hden1, div_add_one (mul_ne_zero hden0 hden1),
    div_eq_div_iff (mul_ne_zero hden0 hden1) hden3]
  simp only [u, v]; ring

/-- Closed-form identity
`1 - nsp2sP b (stepSizeHb b) = (6 * b - 4 * b ^ 2 - 1) * (1 - 2 * b) / (4 * b ^ 3)` for
`bMin < b < 1 / 2`. -/
theorem one_sub_nsp2sP_stepSizeHb {b : ℝ} (hb_lo : bMin < b) (hb_hi : b < 1 / 2) :
    1 - nsp2sP b (stepSizeHb b) = (6 * b - 4 * b ^ 2 - 1) * (1 - 2 * b) / (4 * b ^ 3) := by
  have hb0 : b ≠ 0 := ne_of_gt (lt_trans bMin_pos hb_lo)
  have hsub : 1 - nsp2sP b (stepSizeHb b) = 2 - (nsp2sP b (stepSizeHb b) + 1) := by ring
  rw [hsub, nsp2sP_stepSizeHb_add_one hb_lo hb_hi]; field_simp [hb0]; ring

/-- Exact energy preservation of `nsp2sUni` at step size `h = α * β * stepSizeHb b` for all
`bMin < b ≤ 1 / 4` and all `n` iterates. -/
theorem thm_Th2_energy_preserving {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hb_lo : bMin < b) (hb_hi : b ≤ 1 / 4) :
    nsp2sE b (stepSizeHb b) (β / α) = 0 ∧
      ∀ (n : ℕ) (q p : ℝ),
        let yn := (nsp2sUni α β b (α * β * stepSizeHb b))^[n] (q, p)
        (1 / 2) * (yn.1 ^ 2 / α ^ 2 + yn.2 ^ 2 / β ^ 2) =
          (1 / 2) * (q ^ 2 / α ^ 2 + p ^ 2 / β ^ 2) := by
  have hb_half : b < 1 / 2 := by linarith
  have h1 := thm_Th1_energy_preserving hα hβ (energyPolyR_stepSizeHb hα hβ hb_lo hb_half)
  have hdiv : α * β * stepSizeHb b / (α * β) = stepSizeHb b := by field_simp [hα, hβ]
  rwa [hdiv] at h1

/-- Strict stability of `nSP2S` at `stepSizeHb b` on the open interval `bMin < b < 1 / 4`. -/
theorem thm_Th2_strict_stability {b : ℝ} (hb_lo : bMin < b) (hb_hi : b < 1 / 4) :
    stepSizeHb b < min (Real.sqrt (2 / b)) (Real.sqrt (2 / (1 / 2 - b))) ∧
      nsp2sP b (stepSizeHb b) ^ 2 - 1 < 0 := by
  have hb0 : 0 < b := lt_trans bMin_pos hb_lo
  have hb_half : b < 1 / 2 := by linarith
  have hdiff : 2 / (1 / 2 - b) - stepSizeHb b ^ 2 = (1 - 4 * b) / b ^ 2 := by
    rw [stepSizeHb_sq hb_lo hb_half]
    have hb0' : b ≠ 0 := ne_of_gt hb0
    have h2b : 2 * b - 1 ≠ 0 := by linarith
    have hrew : (2 : ℝ) / (1 / 2 - b) = (-4) / (2 * b - 1) := by
      rw [div_eq_div_iff (by linarith) h2b]; ring
    rw [hrew]; field_simp [hb0', h2b]; ring
  have hlt1 : stepSizeHb b ^ 2 < 2 / (1 / 2 - b) := by
    have hpos : 0 < (1 - 4 * b) / b ^ 2 := div_pos (by linarith) (sq_pos_of_pos hb0)
    linarith
  have hlt2 : 2 / (1 / 2 - b) < 2 / b := div_lt_div_of_pos_left (by norm_num) hb0 (by linarith)
  have hlt_sqrt1 : stepSizeHb b < Real.sqrt (2 / (1 / 2 - b)) := by
    calc stepSizeHb b = Real.sqrt (stepSizeHb b ^ 2) :=
          (Real.sqrt_sq (le_of_lt (stepSizeHb_pos hb_lo hb_half))).symm
      _ < Real.sqrt (2 / (1 / 2 - b)) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt1
  have hlt_sqrt2 : stepSizeHb b < Real.sqrt (2 / b) :=
    lt_trans hlt_sqrt1 (Real.sqrt_lt_sqrt (div_nonneg (by norm_num) (by linarith)) hlt2)
  have hmin : stepSizeHb b < min (Real.sqrt (2 / b)) (Real.sqrt (2 / (1 / 2 - b))) :=
    lt_min hlt_sqrt2 hlt_sqrt1
  exact ⟨hmin, nsp2s_stable_of_stability_interval hb0 hb_half (stepSizeHb_pos hb_lo hb_half) hmin⟩

/-- Sharpness at the upper boundary `b = 1 / 4`: `stepSizeHb (1 / 4) = Real.sqrt 8` attains the
stability threshold, `nsp2sP (1 / 4) (stepSizeHb (1 / 4)) = -1`, and `nsp2sMatrix = -1`. -/
theorem thm_Th2_boundary_quarter {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    stepSizeHb (1 / 4) = Real.sqrt 8 ∧
      stepSizeHb (1 / 4) =
        min (Real.sqrt (2 / (1 / 4))) (Real.sqrt (2 / (1 / 2 - 1 / 4))) ∧
      nsp2sP (1 / 4) (stepSizeHb (1 / 4)) = -1 ∧
      nsp2sMatrix (1 / 4) (α * β * stepSizeHb (1 / 4)) α β = -1 := by
  have hhb : stepSizeHb (1 / 4) = Real.sqrt 8 := by rw [stepSizeHb_def]; congr 1; norm_num
  have hmin : stepSizeHb (1 / 4) =
      min (Real.sqrt (2 / (1 / 4))) (Real.sqrt (2 / (1 / 2 - 1 / 4))) := by
    rw [hhb, show (2 : ℝ) / (1 / 4) = 8 by norm_num,
      show (2 : ℝ) / (1 / 2 - 1 / 4) = 8 by norm_num, min_self]
  have hsq : stepSizeHb (1 / 4) ^ 2 = 8 := by rw [hhb, Real.sq_sqrt (by norm_num)]
  have h4 : stepSizeHb (1 / 4) ^ 4 = 64 := by
    calc stepSizeHb (1 / 4) ^ 4 = (stepSizeHb (1 / 4) ^ 2) ^ 2 := by ring
      _ = 64 := by rw [hsq]; norm_num
  have hP : nsp2sP (1 / 4) (stepSizeHb (1 / 4)) = -1 := by
    simp only [nsp2sP_apply, h4, hsq]; norm_num
  have hdiv : α * β * stepSizeHb (1 / 4) / (α * β) = stepSizeHb (1 / 4) := by field_simp [hα, hβ]
  have hM : nsp2sMatrix (1 / 4) (α * β * stepSizeHb (1 / 4)) α β = -1 := by
    ext i j; fin_cases i <;> fin_cases j
    · change nsp2sMatrix (1 / 4) (α * β * stepSizeHb (1 / 4)) α β 0 0 = (-1 : Matrix _ _ ℝ) 0 0
      rw [nsp2sMatrix_00, hdiv, hP, Matrix.neg_apply, Matrix.one_apply_eq]
    · change nsp2sMatrix (1 / 4) (α * β * stepSizeHb (1 / 4)) α β 0 1 = (-1 : Matrix _ _ ℝ) 0 1
      rw [nsp2sMatrix_01, hdiv, hsq, Matrix.neg_apply,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero]; ring
    · change nsp2sMatrix (1 / 4) (α * β * stepSizeHb (1 / 4)) α β 1 0 = (-1 : Matrix _ _ ℝ) 1 0
      rw [nsp2sMatrix_10, hdiv, hsq, h4, Matrix.neg_apply,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero]; ring
    · change nsp2sMatrix (1 / 4) (α * β * stepSizeHb (1 / 4)) α β 1 1 = (-1 : Matrix _ _ ℝ) 1 1
      rw [nsp2sMatrix_11, hdiv, hP, Matrix.neg_apply, Matrix.one_apply_eq]
  exact ⟨hhb, hmin, hP, hM⟩

/-- Rescaled univariate kick semiflow $\tilde{\varphi}^{[Q]}_t(q, p) = (q, p - t \sigma q)$. -/
def phiQTildeUni (σ t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.1, y.2 - t * σ * y.1)
lemma phiQTildeUni_def (σ t : ℝ) (y : ℝ × ℝ) : phiQTildeUni σ t y = (y.1, y.2 - t * σ * y.1) := rfl
@[simp, grind =] lemma phiQTildeUni_fst (σ t : ℝ) (y : ℝ × ℝ) : (phiQTildeUni σ t y).1 = y.1 := rfl
@[simp, grind =] lemma phiQTildeUni_snd (σ t : ℝ) (y : ℝ × ℝ) :
    (phiQTildeUni σ t y).2 = y.2 - t * σ * y.1 := rfl

/-- Rescaled univariate drift semiflow
$\tilde{\varphi}^{[P]}_t(q, p) = (q + t \sigma^{-1} p, p)$. -/
noncomputable def phiPTildeUni (σ t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.1 + t * σ⁻¹ * y.2, y.2)
lemma phiPTildeUni_def (σ t : ℝ) (y : ℝ × ℝ) :
    phiPTildeUni σ t y = (y.1 + t * σ⁻¹ * y.2, y.2) := rfl
@[simp, grind =] lemma phiPTildeUni_fst (σ t : ℝ) (y : ℝ × ℝ) :
    (phiPTildeUni σ t y).1 = y.1 + t * σ⁻¹ * y.2 := rfl
@[simp, grind =] lemma phiPTildeUni_snd (σ t : ℝ) (y : ℝ × ℝ) :
    (phiPTildeUni σ t y).2 = y.2 := rfl

/-- Rescaled univariate `nSP2S` splitting map $\tilde{\Psi}_h^{(b)}$. -/
noncomputable def nsp2sTildeUni (σ b h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  phiQTildeUni σ (b * h) ∘ phiPTildeUni σ (h / 2) ∘ phiQTildeUni σ ((1 - 2 * b) * h) ∘
    phiPTildeUni σ (h / 2) ∘ phiQTildeUni σ (b * h)
lemma nsp2sTildeUni_def (σ b h : ℝ) :
    nsp2sTildeUni σ b h =
      phiQTildeUni σ (b * h) ∘ phiPTildeUni σ (h / 2) ∘ phiQTildeUni σ ((1 - 2 * b) * h) ∘
        phiPTildeUni σ (h / 2) ∘ phiQTildeUni σ (b * h) := rfl

/-- Equivalence between `nsp2sTildeUni (β / α) b h` and `nsp2sUni α β b (α * β * h)` for
nonzero `α`, `β`. -/
theorem nsp2sTildeUni_eq_nsp2sUni {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (b h : ℝ) :
    nsp2sTildeUni (β / α) b h = nsp2sUni α β b (α * β * h) := by
  have hQ : ∀ t y, phiQTildeUni (β / α) t y = phiQUni α (α * β * t) y := fun t y ↦ by
    ext; · rfl
    · simp only [phiQTildeUni_snd, phiQUni_snd]; field_simp [hα]
  have hP : ∀ t y, phiPTildeUni (β / α) t y = phiPUni β (α * β * t) y := fun t y ↦ by
    ext; · simp only [phiPTildeUni_fst, phiPUni_fst]; field_simp [hα, hβ]
    · rfl
  funext y; simp only [nsp2sTildeUni_def, nsp2sUni_def, Function.comp_apply, hQ, hP]
  rw [show α * β * (b * h) = b * (α * β * h) by ring,
    show α * β * (h / 2) = α * β * h / 2 by ring,
    show α * β * ((1 - 2 * b) * h) = (1 - 2 * b) * (α * β * h) by ring]

/-- Exact energy preservation of `nsp2sTildeUni` at `stepSizeHb b` for `bMin < b ≤ 1 / 4`. -/
theorem thm_corollary_tilde_energy_preserving {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hb_lo : bMin < b) (hb_hi : b ≤ 1 / 4) (n : ℕ) (q p : ℝ) :
    let yn := (nsp2sTildeUni (β / α) b (stepSizeHb b))^[n] (q, p)
    (1 / 2) * (yn.1 ^ 2 / α ^ 2 + yn.2 ^ 2 / β ^ 2) =
      (1 / 2) * (q ^ 2 / α ^ 2 + p ^ 2 / β ^ 2) := by
  rw [nsp2sTildeUni_eq_nsp2sUni hα hβ]
  exact (thm_Th2_energy_preserving hα hβ hb_lo hb_hi).2 n q p

/-- Strict stability of `nsp2sTildeUni` at `stepSizeHb b` for `bMin < b < 1 / 4`. -/
theorem thm_corollary_tilde_strict_stability {b : ℝ} (hb_lo : bMin < b) (hb_hi : b < 1 / 4) :
    nsp2sP b (stepSizeHb b) ^ 2 - 1 < 0 :=
  (thm_Th2_strict_stability hb_lo hb_hi).2

end NSP2S

/-! ### 4. Multivariate Rescaled `nSP2S` Integrator -/

section MultivariateNSP2S
variable {d : ℕ}

/-- Multivariate rescaled kick semiflow
$\tilde{\varphi}^{[\mathbf{Q}]}_t(q, p) = (q, p - t \Sigma q)$. -/
def phiQTildeMulti (σ : Fin d → ℝ) (t : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) := (y.1, fun j ↦ y.2 j - t * σ j * y.1 j)
lemma phiQTildeMulti_def (σ : Fin d → ℝ) (t : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) :
    phiQTildeMulti σ t y = (y.1, fun j ↦ y.2 j - t * σ j * y.1 j) := rfl
@[simp, grind =] lemma phiQTildeMulti_fst (σ : Fin d → ℝ) (t : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) : (phiQTildeMulti σ t y).1 = y.1 := rfl
@[simp, grind =] lemma phiQTildeMulti_snd (σ : Fin d → ℝ) (t : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) (j : Fin d) :
    (phiQTildeMulti σ t y).2 j = y.2 j - t * σ j * y.1 j := rfl

/-- Multivariate rescaled drift semiflow
$\tilde{\varphi}^{[\mathbf{P}]}_t(q, p) = (q + t \Sigma^{-1} p, p)$. -/
noncomputable def phiPTildeMulti (σ : Fin d → ℝ) (t : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) := (fun j ↦ y.1 j + t * (σ j)⁻¹ * y.2 j, y.2)
lemma phiPTildeMulti_def (σ : Fin d → ℝ) (t : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) :
    phiPTildeMulti σ t y = (fun j ↦ y.1 j + t * (σ j)⁻¹ * y.2 j, y.2) := rfl
@[simp, grind =] lemma phiPTildeMulti_fst (σ : Fin d → ℝ) (t : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) (j : Fin d) :
    (phiPTildeMulti σ t y).1 j = y.1 j + t * (σ j)⁻¹ * y.2 j := rfl
@[simp, grind =] lemma phiPTildeMulti_snd (σ : Fin d → ℝ) (t : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) : (phiPTildeMulti σ t y).2 = y.2 := rfl

/-- Multivariate rescaled `nSP2S` splitting integrator $\tilde{\Psi}_h^{(b)}$. -/
noncomputable def nsp2sTildeMulti (σ : Fin d → ℝ) (b h : ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
  phiQTildeMulti σ (b * h) ∘ phiPTildeMulti σ (h / 2) ∘
    phiQTildeMulti σ ((1 - 2 * b) * h) ∘ phiPTildeMulti σ (h / 2) ∘ phiQTildeMulti σ (b * h)
lemma nsp2sTildeMulti_def (σ : Fin d → ℝ) (b h : ℝ) :
    nsp2sTildeMulti σ b h =
      phiQTildeMulti σ (b * h) ∘ phiPTildeMulti σ (h / 2) ∘
        phiQTildeMulti σ ((1 - 2 * b) * h) ∘ phiPTildeMulti σ (h / 2) ∘
        phiQTildeMulti σ (b * h) := rfl

/-- Unrescaled multivariate kick semiflow
$\varphi^{[\mathbf{Q}]}_t(q, p) = (q, p - t D_\alpha^{-1} q)$. -/
noncomputable def phiQMulti (α : Fin d → ℝ) (t : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) := (y.1, fun j ↦ y.2 j - t / α j ^ 2 * y.1 j)
lemma phiQMulti_def (α : Fin d → ℝ) (t : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) :
    phiQMulti α t y = (y.1, fun j ↦ y.2 j - t / α j ^ 2 * y.1 j) := rfl
@[simp, grind =] lemma phiQMulti_fst (α : Fin d → ℝ) (t : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) : (phiQMulti α t y).1 = y.1 := rfl
@[simp, grind =] lemma phiQMulti_snd (α : Fin d → ℝ) (t : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) (j : Fin d) :
    (phiQMulti α t y).2 j = y.2 j - t / α j ^ 2 * y.1 j := rfl

/-- Unrescaled multivariate drift semiflow
$\varphi^{[\mathbf{P}]}_t(q, p) = (q + t D_\beta^{-1} p, p)$. -/
noncomputable def phiPMulti (β : Fin d → ℝ) (t : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) := (fun j ↦ y.1 j + t / β j ^ 2 * y.2 j, y.2)
lemma phiPMulti_def (β : Fin d → ℝ) (t : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) :
    phiPMulti β t y = (fun j ↦ y.1 j + t / β j ^ 2 * y.2 j, y.2) := rfl
@[simp, grind =] lemma phiPMulti_fst (β : Fin d → ℝ) (t : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) (j : Fin d) :
    (phiPMulti β t y).1 j = y.1 j + t / β j ^ 2 * y.2 j := rfl
@[simp, grind =] lemma phiPMulti_snd (β : Fin d → ℝ) (t : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) : (phiPMulti β t y).2 = y.2 := rfl

/-- Unrescaled multivariate `nSP2S` splitting integrator on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
noncomputable def nsp2sMulti (α β : Fin d → ℝ) (b h : ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
  phiQMulti α (b * h) ∘ phiPMulti β (h / 2) ∘ phiQMulti α ((1 - 2 * b) * h) ∘
    phiPMulti β (h / 2) ∘ phiQMulti α (b * h)
lemma nsp2sMulti_def (α β : Fin d → ℝ) (b h : ℝ) :
    nsp2sMulti α β b h =
      phiQMulti α (b * h) ∘ phiPMulti β (h / 2) ∘ phiQMulti α ((1 - 2 * b) * h) ∘
        phiPMulti β (h / 2) ∘ phiQMulti α (b * h) := rfl

/-- Coordinatewise decoupling of `nsp2sTildeMulti` into `nsp2sTildeUni` on each mode `j`. -/
theorem nsp2sTildeMulti_coord (σ : Fin d → ℝ) (b h : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) (j : Fin d) :
    ((nsp2sTildeMulti σ b h y).1 j, (nsp2sTildeMulti σ b h y).2 j) =
      nsp2sTildeUni (σ j) b h (y.1 j, y.2 j) := rfl

/-- Coordinatewise decoupling of `nsp2sMulti` into `nsp2sUni` on each mode `j`. -/
theorem nsp2sMulti_coord (α β : Fin d → ℝ) (b h : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) (j : Fin d) :
    ((nsp2sMulti α β b h y).1 j, (nsp2sMulti α β b h y).2 j) =
      nsp2sUni (α j) (β j) b h (y.1 j, y.2 j) := rfl

/-- Matrix representation of `nsp2sTildeMulti` via `multiLinearMap` when every `σ j ≠ 0`. -/
theorem nsp2sTildeMulti_eq_mulVec {σ : Fin d → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (b h : ℝ) (q p : Fin d → ℝ) :
    Sum.elim (nsp2sTildeMulti σ b h (q, p)).1 (nsp2sTildeMulti σ b h (q, p)).2 =
      multiLinearMap (fun _ ↦ nsp2sP b h) (fun j ↦ nsp2sQ b h (σ j))
        (fun j ↦ nsp2sE b h (σ j)) σ *ᵥ Sum.elim q p := by
  rw [multiLinearMap_mulVec]; funext x; cases x with
  | inl j =>
    have hden : σ j ^ 2 + 1 ≠ 0 := by positivity
    simp only [Sum.elim_inl, nsp2sTildeMulti_def, Function.comp_apply, phiQTildeMulti_fst,
      phiQTildeMulti_snd, phiPTildeMulti_fst, phiPTildeMulti_snd, nsp2sP_apply, nsp2sE_apply,
      nsp2sQ_apply]
    field_simp [hσ j, hden]; ring
  | inr j =>
    have hden : σ j ^ 2 + 1 ≠ 0 := by positivity
    simp only [Sum.elim_inr, nsp2sTildeMulti_def, Function.comp_apply, phiQTildeMulti_fst,
      phiQTildeMulti_snd, phiPTildeMulti_fst, phiPTildeMulti_snd, nsp2sP_apply, nsp2sE_apply,
      nsp2sQ_apply]
    field_simp [hσ j, hden]; ring

/-- Multivariate rescaled `nSP2S` energy-preserving integrator theorem: for nonzero `α`, `β` and
`bMin < b ≤ 1 / 4` with `σ = sigmaVec α β` and `h_b = stepSizeHb b`, the associated linear map
`M` is symplectic (with `det = 1`) and momentum-flip reversible, `nsp2sTildeMulti σ b h_b`
preserves `multivariateHamiltonian α β` for all `n` iterates, is strictly stable
(`nsp2sP b h_b ^ 2 - 1 < 0`) for `b < 1 / 4`, and satisfies `M = -1` at `b = 1 / 4`. -/
theorem thm_multi_nsp2sTilde {α β : Fin d → ℝ} (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0)
    {b : ℝ} (hb_lo : bMin < b) (hb_hi : b ≤ 1 / 4) :
    let σ := sigmaVec α β
    let h_b := stepSizeHb b
    let M := multiLinearMap (fun _ ↦ nsp2sP b h_b) (fun j ↦ nsp2sQ b h_b (σ j))
      (fun j ↦ nsp2sE b h_b (σ j)) σ
    M ∈ Matrix.symplecticGroup (Fin d) ℝ ∧
      M.det = 1 ∧
      M * momentumFlipMulti d * M = momentumFlipMulti d ∧
      (∀ (n : ℕ) (q p : Fin d → ℝ),
        let yn := (nsp2sTildeMulti σ b h_b)^[n] (q, p)
        multivariateHamiltonian α β yn.1 yn.2 = multivariateHamiltonian α β q p) ∧
      (b < 1 / 4 → nsp2sP b h_b ^ 2 - 1 < 0) ∧
      (b = 1 / 4 → M = -1) := by
  intro σ h_b M
  have hσ : ∀ j, σ j ≠ 0 := fun j ↦ div_ne_zero (hβ j) (hα j)
  have hdet : ∀ j, nsp2sP b h_b ^ 2 -
      (nsp2sE b h_b (σ j) + (σ j)⁻¹ * nsp2sQ b h_b (σ j)) *
        (nsp2sE b h_b (σ j) - σ j * nsp2sQ b h_b (σ j)) = 1 :=
    fun j ↦ nsp2s_det_identity (hσ j) b h_b
  have hsymp : M ∈ Matrix.symplecticGroup (Fin d) ℝ := multiLinearMap_mem_symplecticGroup hdet
  have hdet1 : M.det = 1 := det_multiLinearMap hdet
  have hrev : M * momentumFlipMulti d * M = momentumFlipMulti d := multiLinearMap_reversible hdet
  have hE : (fun j ↦ nsp2sE b h_b (σ j)) = 0 := by
    funext j; exact (thm_Th2_energy_preserving (hα j) (hβ j) hb_lo hb_hi).1
  have hiter : ∀ (n : ℕ) (q p : Fin d → ℝ),
      let yn := (nsp2sTildeMulti σ b h_b)^[n] (q, p)
      Sum.elim yn.1 yn.2 = (fun y ↦ M *ᵥ y)^[n] (Sum.elim q p) := by
    intro n q p
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rw [nsp2sTildeMulti_eq_mulVec hσ b h_b, ih]
  have henergy : ∀ (n : ℕ) (q p : Fin d → ℝ),
      let yn := (nsp2sTildeMulti σ b h_b)^[n] (q, p)
      multivariateHamiltonian α β yn.1 yn.2 = multivariateHamiltonian α β q p := by
    intro n q p
    have hmp : multivariateHamiltonian α β
        (((fun y ↦ M *ᵥ y)^[n] (Sum.elim q p)) ∘ Sum.inl)
        (((fun y ↦ M *ᵥ y)^[n] (Sum.elim q p)) ∘ Sum.inr) =
        multivariateHamiltonian α β q p :=
      (multi_energy_preserving_of_E_eq_zero hα hβ hdet hE).2 n q p
    have hyn := hiter n q p
    have h1 : ((fun y ↦ M *ᵥ y)^[n] (Sum.elim q p)) ∘ Sum.inl =
        ((nsp2sTildeMulti σ b h_b)^[n] (q, p)).1 := by rw [← hyn]; rfl
    have h2 : ((fun y ↦ M *ᵥ y)^[n] (Sum.elim q p)) ∘ Sum.inr =
        ((nsp2sTildeMulti σ b h_b)^[n] (q, p)).2 := by rw [← hyn]; rfl
    rwa [h1, h2] at hmp
  have hstab : b < 1 / 4 → nsp2sP b h_b ^ 2 - 1 < 0 := fun hlt ↦
    (thm_Th2_strict_stability hb_lo hlt).2
  have hbdry : b = 1 / 4 → M = -1 := by
    intro hb4; subst hb4
    have hhb : stepSizeHb (1 / 4) = Real.sqrt 8 := by rw [stepSizeHb_def]; congr 1; norm_num
    have hsq : stepSizeHb (1 / 4) ^ 2 = 8 := by rw [hhb, Real.sq_sqrt (by norm_num)]
    have hP : nsp2sP (1 / 4) (stepSizeHb (1 / 4)) = -1 := by
      have h4 : stepSizeHb (1 / 4) ^ 4 = (stepSizeHb (1 / 4) ^ 2) ^ 2 := by ring
      simp only [nsp2sP_apply, h4, hsq]; norm_num
    have hQ : ∀ j, nsp2sQ (1 / 4) (stepSizeHb (1 / 4)) (σ j) = 0 := by
      intro j
      have hEj : nsp2sE (1 / 4) (stepSizeHb (1 / 4)) (σ j) = 0 := congrFun hE j
      have hdj := hdet j; simp only [h_b] at hdj; rw [hP, hEj, zero_add, zero_sub] at hdj
      have hmul : (σ j)⁻¹ * nsp2sQ (1 / 4) (stepSizeHb (1 / 4)) (σ j) *
          -(σ j * nsp2sQ (1 / 4) (stepSizeHb (1 / 4)) (σ j)) =
          -(nsp2sQ (1 / 4) (stepSizeHb (1 / 4)) (σ j) ^ 2) := by field_simp [hσ j]
      exact sq_eq_zero_iff.mp (by linarith)
    have hEj : ∀ j, nsp2sE (1 / 4) (stepSizeHb (1 / 4)) (σ j) = 0 := fun j ↦ congrFun hE j
    simp only [M, h_b, multiLinearMap_def, hP, hEj, hQ, mul_zero, add_zero, sub_zero,
      Matrix.diagonal_zero]
    ext x y; cases x with
    | inl i =>
      cases y with
      | inl j => by_cases hij : i = j <;> simp [hij]
      | inr j => simp
    | inr i =>
      cases y with
      | inl j => simp
      | inr j => by_cases hij : i = j <;> simp [hij]
  exact ⟨hsymp, hdet1, hrev, henergy, hstab, hbdry⟩

end MultivariateNSP2S

end Papers.arxiv_2107_02654
