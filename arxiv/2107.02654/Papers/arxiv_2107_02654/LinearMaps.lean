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

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Univariate Gaussian Hamiltonian Dynamics and Reversible Linear Maps

Formalization of Sections 2 and 3.1 of Fasma Diele, Carmela Marangi, Cristiano Tamborrino, and
Cristina Tarantino, *Novel energy-preserving splitting integration for Hamiltonian Monte Carlo
method* (`arXiv:2107.02654v3`, `SplittingHMC_New.tex`).

## Main declarations

* **Univariate Gaussian Hamiltonian and exact flow**: `univariateHamiltonian`,
  `Papers.arxiv_2107_02654.univariateMassDiag`, `Papers.arxiv_2107_02654.univariateExactFlow`,
  `Papers.arxiv_2107_02654.hasDerivAt_univariateExactFlow_pos`,
  `Papers.arxiv_2107_02654.hasDerivAt_univariateExactFlow_mom`,
  `det_univariateExactFlow`, `univariateExactFlow_add`,
  `Papers.arxiv_2107_02654.univariateExactFlow_periodic`,
  `Papers.arxiv_2107_02654.univariateHamiltonian_univariateExactFlow`.
* **Symplectic and momentum-flip reversible `2 × 2` linear maps**:
  `Papers.arxiv_2107_02654.momentumFlip2`, `Papers.arxiv_2107_02654.IsMomentumFlipReversible2`,
  `Papers.arxiv_2107_02654.isMomentumFlipReversible2_iff_mul`,
  `Papers.arxiv_2107_02654.isMomentumFlipReversible2_iff_diag_eq`,
  `Papers.arxiv_2107_02654.linearMap2`, `Papers.arxiv_2107_02654.paramP`,
  `Papers.arxiv_2107_02654.paramQ`, `Papers.arxiv_2107_02654.paramE`,
  `Papers.arxiv_2107_02654.linearMap2_param_eq`, `Papers.arxiv_2107_02654.det_linearMap2`,
  `Papers.arxiv_2107_02654.charpoly_linearMap2`,
  `Papers.arxiv_2107_02654.norm_eq_one_of_root_charpoly_lt`,
  `Papers.arxiv_2107_02654.exists_real_root_abs_gt_one_of_sq_gt_one`.
* **Energy error matrices and preservation**: `Papers.arxiv_2107_02654.auxMatrixK2`,
  `Papers.arxiv_2107_02654.energyErrorMatrix2`,
  `Papers.arxiv_2107_02654.auxMatrixK2_transpose_mul_self_sub_inv`,
  `Papers.arxiv_2107_02654.energyErrorStep_linearMap2_eq_half_dotProduct`,
  `Papers.arxiv_2107_02654.univariate_energy_preserving_of_e_eq_zero`.
* **Chebyshev `N`-step powers**: `Papers.arxiv_2107_02654.linearMap2_pow`.
* **Expected energy error over Gaussian variables**: `Papers.arxiv_2107_02654.gaussianJointMeasure`,
  `Papers.arxiv_2107_02654.toVec2`, `Papers.arxiv_2107_02654.energyErrorStep`,
  `Papers.arxiv_2107_02654.energyErrorN`, `Papers.arxiv_2107_02654.expectation_energyErrorStep`,
  `Papers.arxiv_2107_02654.expectation_energyErrorN`,
  `Papers.arxiv_2107_02654.expectation_energyErrorN_eq_zero_iff`,
  `Papers.arxiv_2107_02654.expectation_energyErrorN_linear_counterexample`.
* **Shadow Hamiltonian representation**: `Papers.arxiv_2107_02654.shadowAngle`,
  `Papers.arxiv_2107_02654.shadowRatio`, `Papers.arxiv_2107_02654.rhoFactor`,
  `Papers.arxiv_2107_02654.two_mul_sin_sq_shadowAngle_mul_rhoFactor`,
  `Papers.arxiv_2107_02654.expectation2_energyErrorStep`,
  `Papers.arxiv_2107_02654.expectation2_energyErrorN`,
  `Papers.arxiv_2107_02654.expectation2_linear_counterexample`.

## Source correspondence

* Section 2 (`\label{arm_osctest}`, lines 177–203): unit harmonic oscillator periodicity
  (`univariateExactFlow_periodic_unit`) and momentum-flip reversibility
  (`IsMomentumFlipReversible2`).
* Section 3.1 (`\label{eq:arm_general}`, lines 250–273): univariate Gaussian Hamiltonian, mass
  matrix `D₂`, and exact flow `F^(t, σ)`.
* Section 3.1 (`\label{eq:tildeM}`, `\label{det1}`, `\label{eq:matcalE}`, lines 275–347):
  parametrization `M₂(p, q, e, σ)`, stability eigenvalues, `K₂`, and `E₂`.
* Theorem `\label{thm:univariatecase}` (lines 349–356): `univariate_energy_preserving_of_e_eq_zero`.
* Theorem `\label{eq:expectation1}` (lines 358–383): `expectation_energyErrorStep`,
  `expectation_energyErrorN`, `expectation_energyErrorN_eq_zero_iff`, and
  `expectation_energyErrorN_linear_counterexample`.
* Theorem `\label{thm:expectation2}` (lines 420–431): `shadowAngle`, `shadowRatio`, `rhoFactor`,
  `expectation2_energyErrorStep`, `expectation2_energyErrorN`, and
  `expectation2_linear_counterexample`.

## Formalization notes

* In `\eqref{eq:expect}` (line 346), `\Delta_2^{(N)} := H(Y_N) - H(Y_0)` telescopes over
  `n = 0, ..., N - 1` rather than `n = 0, ..., N`.
* In Theorems `\label{eq:expectation1}` (lines 358–367) and `\label{thm:expectation2}` (lines
  420–424), the linear-in-`N` formulas `(N / 2) (σ + σ⁻¹)² e²` and `N sin²(h_χ) ρ(h)` hold at
  `N = 1` (and `N = 0`), while for general `N : ℕ` the exact expectations are
  `(1 / 2) (U_{N - 1}(p))² (σ + σ⁻¹)² e²` and `sin²(N h_χ) ρ(h)` because `M^n Y₀` does not
  preserve `𝓝(0, α²) ⊗ 𝓝(0, β²)` when `e ≠ 0`; similarly, vanishing for `N ≥ 2` requires
  `U_{N - 1}(p) ≠ 0`. Both linear-in-`N` formulas are refuted at `N = 2`
  (`p = 1 / 2`, `q = 7 / 8`, `e = 1 / 8`, `α = β = 1`) in
  `expectation_energyErrorN_linear_counterexample` and `expectation2_linear_counterexample`, and
  vanishing with `e ≠ 0` at `N = 2` is shown in `expectation_energyErrorN_zero_with_e_ne_zero`.
* In Theorem `\label{thm:expectation2}` (line 421), the stability hypothesis is written
  `|M₂| < 1`, whereas the proof (line 429) uses `|p_h| < 1` (since `det M₂ = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2107_02654

open Matrix MeasureTheory ProbabilityTheory

private lemma matrix_fin_two_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  exact ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩

section UnivariateHamiltonian

/-- Univariate Gaussian Hamiltonian `(1 / 2) * (Y 0 ^ 2 / α ^ 2 + Y 1 ^ 2 / β ^ 2)`. -/
noncomputable def univariateHamiltonian (α β : ℝ) (Y : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (Y 0 ^ 2 / α ^ 2 + Y 1 ^ 2 / β ^ 2)

theorem univariateHamiltonian_def (α β : ℝ) (Y : Fin 2 → ℝ) :
    univariateHamiltonian α β Y = (1 / 2) * (Y 0 ^ 2 / α ^ 2 + Y 1 ^ 2 / β ^ 2) := rfl

@[simp, grind =]
theorem univariateHamiltonian_zero (α β : ℝ) : univariateHamiltonian α β 0 = 0 := by
  simp [univariateHamiltonian]

@[simp, grind =]
theorem univariateHamiltonian_neg (α β : ℝ) (Y : Fin 2 → ℝ) :
    univariateHamiltonian α β (-Y) = univariateHamiltonian α β Y := by
  simp [univariateHamiltonian]

/-- The `2 × 2` diagonal mass matrix `diag(α ^ 2, β ^ 2)`. -/
def univariateMassDiag (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![α ^ 2, β ^ 2]

theorem univariateMassDiag_def (α β : ℝ) :
    univariateMassDiag α β = Matrix.diagonal ![α ^ 2, β ^ 2] := rfl

@[simp, grind =]
theorem univariateMassDiag_apply_zero_zero (α β : ℝ) :
    univariateMassDiag α β 0 0 = α ^ 2 := by simp [univariateMassDiag]

@[simp, grind =]
theorem univariateMassDiag_apply_zero_one (α β : ℝ) :
    univariateMassDiag α β 0 1 = 0 := by simp [univariateMassDiag]

@[simp, grind =]
theorem univariateMassDiag_apply_one_zero (α β : ℝ) :
    univariateMassDiag α β 1 0 = 0 := by simp [univariateMassDiag]

@[simp, grind =]
theorem univariateMassDiag_apply_one_one (α β : ℝ) :
    univariateMassDiag α β 1 1 = β ^ 2 := by simp [univariateMassDiag]

/-- Inverse of `univariateMassDiag α β` for nonzero `α` and `β`. -/
theorem univariateMassDiag_inv {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (univariateMassDiag α β)⁻¹ = Matrix.diagonal ![(α ^ 2)⁻¹, (β ^ 2)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [univariateMassDiag_def, Matrix.diagonal_mul_diagonal]
  apply matrix_fin_two_ext <;> simp [hα, hβ]

/-- Matrix quadratic form for `univariateHamiltonian` when `α ≠ 0` and `β ≠ 0`. -/
theorem univariateHamiltonian_eq_half_dotProduct {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (Y : Fin 2 → ℝ) :
    univariateHamiltonian α β Y = (1 / 2) * dotProduct Y ((univariateMassDiag α β)⁻¹ *ᵥ Y) := by
  rw [univariateHamiltonian_def, univariateMassDiag_inv hα hβ]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Scaled-ratio expression for `univariateHamiltonian` when `α ≠ 0` and `β ≠ 0`. -/
theorem univariateHamiltonian_eq_sigma {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (Y : Fin 2 → ℝ) :
    univariateHamiltonian α β Y =
      (1 / (2 * α * β)) * ((β / α) * Y 0 ^ 2 + Y 1 ^ 2 / (β / α)) := by
  rw [univariateHamiltonian_def]; field_simp

/-- Exact solution flow matrix `F^(t/(αβ), β/α)` of the univariate Gaussian Hamiltonian ODE. -/
noncomputable def univariateExactFlow (t α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let σ := β / α
  let hσ := t / (α * β)
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => Real.cos hσ
    | 0, 1 => σ⁻¹ * Real.sin hσ
    | 1, 0 => -σ * Real.sin hσ
    | _, _ => Real.cos hσ

theorem univariateExactFlow_def (t α β : ℝ) :
    univariateExactFlow t α β = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => Real.cos (t / (α * β))
      | 0, 1 => (β / α)⁻¹ * Real.sin (t / (α * β))
      | 1, 0 => -(β / α) * Real.sin (t / (α * β))
      | _, _ => Real.cos (t / (α * β)) := rfl

@[simp, grind =]
theorem univariateExactFlow_apply_zero_zero (t α β : ℝ) :
    univariateExactFlow t α β 0 0 = Real.cos (t / (α * β)) := rfl

@[simp, grind =]
theorem univariateExactFlow_apply_zero_one (t α β : ℝ) :
    univariateExactFlow t α β 0 1 = (β / α)⁻¹ * Real.sin (t / (α * β)) := rfl

@[simp, grind =]
theorem univariateExactFlow_apply_one_zero (t α β : ℝ) :
    univariateExactFlow t α β 1 0 = -(β / α) * Real.sin (t / (α * β)) := rfl

@[simp, grind =]
theorem univariateExactFlow_apply_one_one (t α β : ℝ) :
    univariateExactFlow t α β 1 1 = Real.cos (t / (α * β)) := rfl

@[simp, grind =]
theorem univariateExactFlow_zero_time (α β : ℝ) : univariateExactFlow 0 α β = 1 := by
  apply matrix_fin_two_ext <;> simp

/-- Position component `Q(t) = (univariateExactFlow t α β *ᵥ Y₀) 0` satisfies
`dQ/dt = P(t) / β ^ 2` when `α ≠ 0` and `β ≠ 0`. -/
theorem hasDerivAt_univariateExactFlow_pos {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (Y₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (univariateExactFlow s α β *ᵥ Y₀) 0)
      ((univariateExactFlow t α β *ᵥ Y₀) 1 / β ^ 2) t := by
  have hdiv : HasDerivAt (fun s ↦ s / (α * β)) (α * β)⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const (α * β)
  have hcomb := (((Real.hasDerivAt_cos _).comp t hdiv).mul_const (Y₀ 0)).add
    ((((Real.hasDerivAt_sin _).comp t hdiv).const_mul (β / α)⁻¹).mul_const (Y₀ 1))
  have heq : (fun s ↦ (univariateExactFlow s α β *ᵥ Y₀) 0) =
      fun s ↦ Real.cos (s / (α * β)) * Y₀ 0 + (β / α)⁻¹ * Real.sin (s / (α * β)) * Y₀ 1 := by
    ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  refine hcomb.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, univariateExactFlow_apply_one_zero,
    univariateExactFlow_apply_one_one]
  field_simp

/-- Momentum component `P(t) = (univariateExactFlow t α β *ᵥ Y₀) 1` satisfies
`dP/dt = -Q(t) / α ^ 2` when `α ≠ 0` and `β ≠ 0`. -/
theorem hasDerivAt_univariateExactFlow_mom {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (Y₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (univariateExactFlow s α β *ᵥ Y₀) 1)
      (-((univariateExactFlow t α β *ᵥ Y₀) 0) / α ^ 2) t := by
  have hdiv : HasDerivAt (fun s ↦ s / (α * β)) (α * β)⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const (α * β)
  have hcomb := ((((Real.hasDerivAt_sin _).comp t hdiv).const_mul (-(β / α))).mul_const
    (Y₀ 0)).add (((Real.hasDerivAt_cos _).comp t hdiv).mul_const (Y₀ 1))
  have heq : (fun s ↦ (univariateExactFlow s α β *ᵥ Y₀) 1) =
      fun s ↦ -(β / α) * Real.sin (s / (α * β)) * Y₀ 0 + Real.cos (s / (α * β)) * Y₀ 1 := by
    ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  refine hcomb.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, univariateExactFlow_apply_zero_zero,
    univariateExactFlow_apply_zero_one]
  field_simp; ring

/-- Determinant of `univariateExactFlow t α β` equals `1` when `α ≠ 0` and `β ≠ 0`. -/
theorem det_univariateExactFlow {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (t : ℝ) :
    (univariateExactFlow t α β).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [univariateExactFlow_apply_zero_zero, univariateExactFlow_apply_zero_one,
    univariateExactFlow_apply_one_zero, univariateExactFlow_apply_one_one]
  have hσ : β / α ≠ 0 := div_ne_zero hβ hα
  calc
    Real.cos (t / (α * β)) * Real.cos (t / (α * β)) -
        (β / α)⁻¹ * Real.sin (t / (α * β)) * (-(β / α) * Real.sin (t / (α * β)))
      = Real.cos (t / (α * β)) ^ 2 + ((β / α)⁻¹ * (β / α)) * Real.sin (t / (α * β)) ^ 2 := by
        ring
    _ = Real.cos (t / (α * β)) ^ 2 + Real.sin (t / (α * β)) ^ 2 := by
        rw [inv_mul_cancel₀ hσ, one_mul]
    _ = 1 := Real.cos_sq_add_sin_sq _

/-- Group property `F(t₁ + t₂) = F(t₁) * F(t₂)` of `univariateExactFlow` for `α ≠ 0`, `β ≠ 0`. -/
theorem univariateExactFlow_add {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (t₁ t₂ : ℝ) :
    univariateExactFlow (t₁ + t₂) α β =
      univariateExactFlow t₁ α β * univariateExactFlow t₂ α β := by
  apply matrix_fin_two_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, univariateExactFlow_apply_zero_zero,
      univariateExactFlow_apply_zero_one, univariateExactFlow_apply_one_zero,
      univariateExactFlow_apply_one_one]
  · rw [add_div, Real.cos_add]; field_simp; ring
  · rw [add_div, Real.sin_add]; ring
  · rw [add_div, Real.sin_add]; ring
  · rw [add_div, Real.cos_add]; field_simp; ring

/-- Periodicity of `univariateExactFlow` with period `2 * π * α * β` for `α ≠ 0`, `β ≠ 0`. -/
theorem univariateExactFlow_periodic {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (t : ℝ) :
    univariateExactFlow (t + 2 * Real.pi * α * β) α β = univariateExactFlow t α β := by
  have harg : (t + 2 * Real.pi * α * β) / (α * β) = t / (α * β) + 2 * Real.pi := by field_simp
  apply matrix_fin_two_ext <;> simp [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Unit harmonic oscillator periodicity (`α = β = 1`): period `2 * π`. -/
theorem univariateExactFlow_periodic_unit (t : ℝ) :
    univariateExactFlow (t + 2 * Real.pi) 1 1 = univariateExactFlow t 1 1 := by
  simpa using univariateExactFlow_periodic one_ne_zero one_ne_zero t

/-- Conservation of `univariateHamiltonian` along `univariateExactFlow` for `α ≠ 0`, `β ≠ 0`. -/
theorem univariateHamiltonian_univariateExactFlow {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (t : ℝ) (Y : Fin 2 → ℝ) :
    univariateHamiltonian α β (univariateExactFlow t α β *ᵥ Y) = univariateHamiltonian α β Y := by
  rw [univariateHamiltonian_def, univariateHamiltonian_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, univariateExactFlow_apply_zero_zero,
    univariateExactFlow_apply_zero_one, univariateExactFlow_apply_one_zero,
    univariateExactFlow_apply_one_one]
  set c := Real.cos (t / (α * β))
  set s := Real.sin (t / (α * β))
  have hcs := Real.cos_sq_add_sin_sq (t / (α * β))
  have hdiff : (c * Y 0 + (β / α)⁻¹ * s * Y 1) ^ 2 / α ^ 2 +
      (-(β / α) * s * Y 0 + c * Y 1) ^ 2 / β ^ 2 - (Y 0 ^ 2 / α ^ 2 + Y 1 ^ 2 / β ^ 2) = 0 := by
    calc
      _ = (c ^ 2 + s ^ 2 - 1) * (Y 0 ^ 2 / α ^ 2 + Y 1 ^ 2 / β ^ 2) := by field_simp; ring
      _ = 0 := by rw [hcs, sub_self, zero_mul]
  linarith

end UnivariateHamiltonian

section LinearMaps2x2

/-- The `2 × 2` momentum-flip involution `diag(1, -1)`. -/
def momentumFlip2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]

theorem momentumFlip2_def : momentumFlip2 = Matrix.diagonal ![1, -1] := rfl

@[simp, grind =] theorem momentumFlip2_apply_zero_zero : momentumFlip2 0 0 = 1 := by
  simp [momentumFlip2]

@[simp, grind =] theorem momentumFlip2_apply_zero_one : momentumFlip2 0 1 = 0 := by
  simp [momentumFlip2]

@[simp, grind =] theorem momentumFlip2_apply_one_zero : momentumFlip2 1 0 = 0 := by
  simp [momentumFlip2]

@[simp, grind =] theorem momentumFlip2_apply_one_one : momentumFlip2 1 1 = -1 := by
  simp [momentumFlip2]

@[simp, grind =]
theorem momentumFlip2_mul_self : momentumFlip2 * momentumFlip2 = 1 := by
  apply matrix_fin_two_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem momentumFlip2_mulVec_zero (Y : Fin 2 → ℝ) : (momentumFlip2 *ᵥ Y) 0 = Y 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem momentumFlip2_mulVec_one (Y : Fin 2 → ℝ) : (momentumFlip2 *ᵥ Y) 1 = -Y 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem momentumFlip2_mulVec_cancel (Y : Fin 2 → ℝ) :
    momentumFlip2 *ᵥ (momentumFlip2 *ᵥ Y) = Y := by
  rw [Matrix.mulVec_mulVec, momentumFlip2_mul_self, Matrix.one_mulVec]

@[simp, grind =]
theorem univariateHamiltonian_momentumFlip2 (α β : ℝ) (Y : Fin 2 → ℝ) :
    univariateHamiltonian α β (momentumFlip2 *ᵥ Y) = univariateHamiltonian α β Y := by
  simp [univariateHamiltonian]

/-- Momentum-flip reversibility of a `2 × 2` matrix `M`:
`M *ᵥ Y₁ = Y₂ ↔ M *ᵥ (momentumFlip2 *ᵥ Y₂) = momentumFlip2 *ᵥ Y₁`. -/
def IsMomentumFlipReversible2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ Y₁ Y₂ : Fin 2 → ℝ, M *ᵥ Y₁ = Y₂ ↔ M *ᵥ (momentumFlip2 *ᵥ Y₂) = momentumFlip2 *ᵥ Y₁

theorem isMomentumFlipReversible2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMomentumFlipReversible2 M ↔
      ∀ Y₁ Y₂ : Fin 2 → ℝ, M *ᵥ Y₁ = Y₂ ↔ M *ᵥ (momentumFlip2 *ᵥ Y₂) = momentumFlip2 *ᵥ Y₁ :=
  Iff.rfl

/-- Equivalence of momentum-flip reversibility with `M * momentumFlip2 * M = momentumFlip2`. -/
@[simp, grind =]
theorem isMomentumFlipReversible2_iff_mul (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMomentumFlipReversible2 M ↔ M * momentumFlip2 * M = momentumFlip2 := by
  constructor
  · intro h
    ext i j
    have hj := congrFun ((h (Pi.single j 1) (M *ᵥ Pi.single j 1)).mp rfl) i
    rw [Matrix.mulVec_mulVec (Pi.single j 1) momentumFlip2 M,
      Matrix.mulVec_mulVec (Pi.single j 1) M (momentumFlip2 * M), ← Matrix.mul_assoc,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hj
    exact hj
  · intro h Y₁ Y₂
    constructor
    · intro h12; rw [← h12]; simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h]
    · intro h21
      have hmul := congrArg (fun v ↦ (M * momentumFlip2) *ᵥ v) h21
      rw [Matrix.mulVec_mulVec (momentumFlip2 *ᵥ Y₂) (M * momentumFlip2) M, h,
        Matrix.mulVec_mulVec Y₂ momentumFlip2 momentumFlip2, momentumFlip2_mul_self,
        Matrix.one_mulVec, Matrix.mulVec_mulVec Y₁ (M * momentumFlip2) momentumFlip2,
        Matrix.mul_assoc M momentumFlip2 momentumFlip2, momentumFlip2_mul_self,
        Matrix.mul_one] at hmul
      exact hmul.symm

/-- For `M` with `M.det = 1`, momentum-flip reversibility is equivalent to `M 0 0 = M 1 1`. -/
theorem isMomentumFlipReversible2_iff_diag_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    IsMomentumFlipReversible2 M ↔ M 0 0 = M 1 1 := by
  rw [isMomentumFlipReversible2_iff_mul, Matrix.det_fin_two] at *
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, momentumFlip2_apply_zero_zero,
      momentumFlip2_apply_zero_one, momentumFlip2_apply_one_zero,
      momentumFlip2_apply_one_one] at h00 h01 h10 h11
    by_contra hne
    have hsub : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr hne
    have h00z : M 0 0 = 0 := (mul_eq_zero.mp (by linear_combination h00 - hdet)).resolve_right hsub
    have h01z : M 0 1 = 0 := (mul_eq_zero.mp (by linear_combination h01)).resolve_right hsub
    have h10z : M 1 0 = 0 := (mul_eq_zero.mp (by linear_combination h10)).resolve_right hsub
    have h11z : M 1 1 = 0 := (mul_eq_zero.mp (by linear_combination hdet + h11)).resolve_right hsub
    simp [h00z, h01z, h10z, h11z] at hdet
  · intro hdiag
    apply matrix_fin_two_ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, momentumFlip2_apply_zero_zero,
        momentumFlip2_apply_zero_one, momentumFlip2_apply_one_zero,
        momentumFlip2_apply_one_one]
    · linear_combination hdet + M 0 0 * hdiag
    · linear_combination M 0 1 * hdiag
    · linear_combination M 1 0 * hdiag
    · linear_combination -hdet + M 1 1 * hdiag

/-- Parametrized `2 × 2` linear map `M₂(p, q, e, σ)` with entries
`[[p, e + σ⁻¹ * q], [e - σ * q, p]]`. -/
noncomputable def linearMap2 (p q e σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => p | 0, 1 => e + σ⁻¹ * q | 1, 0 => e - σ * q | _, _ => p

theorem linearMap2_def (p q e σ : ℝ) :
    linearMap2 p q e σ = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => p | 0, 1 => e + σ⁻¹ * q | 1, 0 => e - σ * q | _, _ => p := rfl

@[simp, grind =]
theorem linearMap2_apply_zero_zero (p q e σ : ℝ) : linearMap2 p q e σ 0 0 = p := rfl

@[simp, grind =]
theorem linearMap2_apply_zero_one (p q e σ : ℝ) :
    linearMap2 p q e σ 0 1 = e + σ⁻¹ * q := rfl

@[simp, grind =]
theorem linearMap2_apply_one_zero (p q e σ : ℝ) :
    linearMap2 p q e σ 1 0 = e - σ * q := rfl

@[simp, grind =]
theorem linearMap2_apply_one_one (p q e σ : ℝ) : linearMap2 p q e σ 1 1 = p := rfl

/-- Exact flow `univariateExactFlow t α β` as `linearMap2` with `e = 0`. -/
theorem univariateExactFlow_eq_linearMap2 (t α β : ℝ) :
    univariateExactFlow t α β =
      linearMap2 (Real.cos (t / (α * β))) (Real.sin (t / (α * β))) 0 (β / α) := by
  apply matrix_fin_two_ext <;> simp

/-- Diagonal parameter `p = M 0 0` of a `2 × 2` matrix `M`. -/
def paramP (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0

theorem paramP_def (M : Matrix (Fin 2) (Fin 2) ℝ) : paramP M = M 0 0 := rfl

/-- Skew parameter `q = (σ / (σ ^ 2 + 1)) * (M 0 1 - M 1 0)` of a `2 × 2` matrix `M`. -/
noncomputable def paramQ (σ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (σ / (σ ^ 2 + 1)) * (M 0 1 - M 1 0)

theorem paramQ_def (σ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    paramQ σ M = (σ / (σ ^ 2 + 1)) * (M 0 1 - M 1 0) := rfl

/-- Energy-error parameter `e = (1 / (σ ^ 2 + 1)) * (σ ^ 2 * M 0 1 + M 1 0)` of a `2 × 2`
matrix `M`. -/
noncomputable def paramE (σ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / (σ ^ 2 + 1)) * (σ ^ 2 * M 0 1 + M 1 0)

theorem paramE_def (σ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    paramE σ M = (1 / (σ ^ 2 + 1)) * (σ ^ 2 * M 0 1 + M 1 0) := rfl

@[simp, grind =]
theorem paramP_linearMap2 (p q e σ : ℝ) : paramP (linearMap2 p q e σ) = p := rfl

@[simp, grind =]
theorem paramQ_linearMap2 {σ : ℝ} (hσ : σ ≠ 0) (p q e : ℝ) :
    paramQ σ (linearMap2 p q e σ) = q := by
  rw [paramQ_def, linearMap2_apply_zero_one, linearMap2_apply_one_zero]
  have hpos : σ ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

@[simp, grind =]
theorem paramE_linearMap2 (p q e σ : ℝ) : paramE σ (linearMap2 p q e σ) = e := by
  rw [paramE_def, linearMap2_apply_zero_one, linearMap2_apply_one_zero]
  have hpos : σ ^ 2 + 1 ≠ 0 := by positivity
  by_cases hσ : σ = 0
  · subst hσ; simp
  · field_simp; ring

/-- Reconstruction of any `2 × 2` matrix `M` with `M 0 0 = M 1 1` as
`linearMap2 (paramP M) (paramQ σ M) (paramE σ M) σ` for `σ ≠ 0`. -/
theorem linearMap2_param_eq {σ : ℝ} (hσ : σ ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdiag : M 0 0 = M 1 1) :
    linearMap2 (paramP M) (paramQ σ M) (paramE σ M) σ = M := by
  have hpos : σ ^ 2 + 1 ≠ 0 := by positivity
  apply matrix_fin_two_ext <;> simp only [linearMap2_apply_zero_zero, linearMap2_apply_zero_one,
    linearMap2_apply_one_zero, linearMap2_apply_one_one, paramP_def, paramQ_def, paramE_def]
  · field_simp; ring
  · field_simp; ring
  · exact hdiag

/-- Determinant identity `(linearMap2 p q e σ).det = p ^ 2 - (e + σ⁻¹ * q) * (e - σ * q)`. -/
theorem det_linearMap2 (p q e σ : ℝ) :
    (linearMap2 p q e σ).det = p ^ 2 - (e + σ⁻¹ * q) * (e - σ * q) := by
  rw [Matrix.det_fin_two]; simp [sq]

/-- Trace of `linearMap2 p q e σ` equals `2 * p`. -/
theorem trace_linearMap2 (p q e σ : ℝ) : (linearMap2 p q e σ).trace = 2 * p := by
  simp [Matrix.trace, Fin.sum_univ_two, two_mul]

/-- Any unit-determinant `linearMap2 p q e σ` is momentum-flip reversible. -/
theorem isMomentumFlipReversible2_linearMap2 {p q e σ : ℝ}
    (hdet : (linearMap2 p q e σ).det = 1) :
    IsMomentumFlipReversible2 (linearMap2 p q e σ) :=
  (isMomentumFlipReversible2_iff_diag_eq hdet).mpr rfl

/-- Characteristic polynomial of `linearMap2 p q e σ` when its determinant is `1`. -/
theorem charpoly_linearMap2 {p q e σ : ℝ} (hdet : (linearMap2 p q e σ).det = 1) :
    (linearMap2 p q e σ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * p) * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_linearMap2, hdet, map_one]

/-- When `p ^ 2 < 1`, every complex root `lam` of `lam ^ 2 - 2 * p * lam + 1 = 0` has
`‖lam‖ = 1`. -/
theorem norm_eq_one_of_root_charpoly_lt {p : ℝ} (hp : p ^ 2 < 1) {lam : ℂ}
    (hroot : lam ^ 2 - 2 * (p : ℂ) * lam + 1 = 0) : ‖lam‖ = 1 := by
  set s : ℝ := Real.sqrt (1 - p ^ 2)
  have hsC : (s : ℂ) ^ 2 = 1 - (p : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt (by linarith)
  have hsq : (lam - (p : ℂ)) ^ 2 = (Complex.I * (s : ℂ)) ^ 2 := by
    calc
      (lam - (p : ℂ)) ^ 2 = (p : ℂ) ^ 2 - 1 + (lam ^ 2 - 2 * (p : ℂ) * lam + 1) := by ring
      _ = -(1 - (p : ℂ) ^ 2) := by rw [hroot, add_zero]; ring
      _ = (Complex.I * (s : ℂ)) ^ 2 := by rw [mul_pow, Complex.I_sq, hsC]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have hlam : lam = (p : ℂ) + (s : ℂ) * Complex.I := by linear_combination hpos
    rw [← sq_eq_sq₀ (norm_nonneg lam) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq, hlam,
      Complex.normSq_add_mul_I]
    linarith [Real.sq_sqrt (show 0 ≤ 1 - p ^ 2 by linarith)]
  · have hlam : lam = (p : ℂ) + (-s : ℂ) * Complex.I := by linear_combination hneg
    rw [← sq_eq_sq₀ (norm_nonneg lam) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq, hlam,
      ← Complex.ofReal_neg, Complex.normSq_add_mul_I]
    linarith [Real.sq_sqrt (show 0 ≤ 1 - p ^ 2 by linarith)]

/-- When `p ^ 2 > 1`, `lam ^ 2 - 2 * p * lam + 1 = 0` has a real root with `1 < |lam|`. -/
theorem exists_real_root_abs_gt_one_of_sq_gt_one {p : ℝ} (hp : 1 < p ^ 2) :
    ∃ lam : ℝ, lam ^ 2 - 2 * p * lam + 1 = 0 ∧ 1 < |lam| := by
  have hs_pos : 0 < Real.sqrt (p ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : Real.sqrt (p ^ 2 - 1) ^ 2 = p ^ 2 - 1 := Real.sq_sqrt (by linarith)
  by_cases hp0 : 0 ≤ p
  · refine ⟨p + Real.sqrt (p ^ 2 - 1), by linear_combination hs_sq, ?_⟩
    have hp1 : 1 < p := by nlinarith
    rw [abs_of_pos (by linarith)]; linarith
  · refine ⟨p - Real.sqrt (p ^ 2 - 1), by linear_combination hs_sq, ?_⟩
    have hp1 : p < -1 := by nlinarith
    rw [abs_of_neg (by linarith)]; linarith

/-- Auxiliary matrix `K₂ = diag(α⁻¹, β⁻¹) * M₂(p, q, e, β / α)`. -/
noncomputable def auxMatrixK2 (p q e α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => p / α | 0, 1 => e / α + q / β | 1, 0 => e / β - q / α | _, _ => p / β

theorem auxMatrixK2_def (p q e α β : ℝ) :
    auxMatrixK2 p q e α β = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => p / α | 0, 1 => e / α + q / β | 1, 0 => e / β - q / α | _, _ => p / β := rfl

@[simp, grind =]
theorem auxMatrixK2_apply_zero_zero (p q e α β : ℝ) : auxMatrixK2 p q e α β 0 0 = p / α := rfl

@[simp, grind =]
theorem auxMatrixK2_apply_zero_one (p q e α β : ℝ) :
    auxMatrixK2 p q e α β 0 1 = e / α + q / β := rfl

@[simp, grind =]
theorem auxMatrixK2_apply_one_zero (p q e α β : ℝ) :
    auxMatrixK2 p q e α β 1 0 = e / β - q / α := rfl

@[simp, grind =]
theorem auxMatrixK2_apply_one_one (p q e α β : ℝ) : auxMatrixK2 p q e α β 1 1 = p / β := rfl

/-- Factorization `K₂ = diag(α⁻¹, β⁻¹) * M₂(p, q, e, β / α)` for nonzero `α` and `β`. -/
theorem auxMatrixK2_eq_diag_mul_linearMap2 (p q e : ℝ) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    auxMatrixK2 p q e α β = Matrix.diagonal ![α⁻¹, β⁻¹] * linearMap2 p q e (β / α) := by
  apply matrix_fin_two_ext <;> simp <;> field_simp

/-- The symmetric energy error matrix `E₂` associated with `M₂(p, q, e, β / α)`. -/
noncomputable def energyErrorMatrix2 (p q e α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => (p ^ 2 - 1) / α ^ 2 + (e / β - q / α) ^ 2
    | 0, 1 => (1 / α ^ 2 + 1 / β ^ 2) * e * p
    | 1, 0 => (1 / α ^ 2 + 1 / β ^ 2) * e * p
    | _, _ => (p ^ 2 - 1) / β ^ 2 + (e / α + q / β) ^ 2

theorem energyErrorMatrix2_def (p q e α β : ℝ) :
    energyErrorMatrix2 p q e α β = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => (p ^ 2 - 1) / α ^ 2 + (e / β - q / α) ^ 2
      | 0, 1 => (1 / α ^ 2 + 1 / β ^ 2) * e * p
      | 1, 0 => (1 / α ^ 2 + 1 / β ^ 2) * e * p
      | _, _ => (p ^ 2 - 1) / β ^ 2 + (e / α + q / β) ^ 2 := rfl

@[simp, grind =]
theorem energyErrorMatrix2_apply_zero_zero (p q e α β : ℝ) :
    energyErrorMatrix2 p q e α β 0 0 = (p ^ 2 - 1) / α ^ 2 + (e / β - q / α) ^ 2 := rfl

@[simp, grind =]
theorem energyErrorMatrix2_apply_zero_one (p q e α β : ℝ) :
    energyErrorMatrix2 p q e α β 0 1 = (1 / α ^ 2 + 1 / β ^ 2) * e * p := rfl

@[simp, grind =]
theorem energyErrorMatrix2_apply_one_zero (p q e α β : ℝ) :
    energyErrorMatrix2 p q e α β 1 0 = (1 / α ^ 2 + 1 / β ^ 2) * e * p := rfl

@[simp, grind =]
theorem energyErrorMatrix2_apply_one_one (p q e α β : ℝ) :
    energyErrorMatrix2 p q e α β 1 1 = (p ^ 2 - 1) / β ^ 2 + (e / α + q / β) ^ 2 := rfl

/-- Algebraic matrix identity `K₂ᵀ * K₂ - D₂⁻¹ = E₂` for nonzero `α` and `β`. -/
theorem auxMatrixK2_transpose_mul_self_sub_inv (p q e : ℝ) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (auxMatrixK2 p q e α β)ᵀ * auxMatrixK2 p q e α β - (univariateMassDiag α β)⁻¹ =
      energyErrorMatrix2 p q e α β := by
  rw [univariateMassDiag_inv hα hβ]
  apply matrix_fin_two_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> · field_simp; ring

/-- Single-step energy error identity:
`H(M₂(p, q, e, β / α) *ᵥ Y) - H(Y) = (1 / 2) * Y ⬝ᵥ (E₂ *ᵥ Y)` for nonzero `α` and `β`. -/
theorem energyErrorStep_linearMap2_eq_half_dotProduct (p q e : ℝ) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (Y : Fin 2 → ℝ) :
    univariateHamiltonian α β (linearMap2 p q e (β / α) *ᵥ Y) - univariateHamiltonian α β Y =
      (1 / 2) * dotProduct Y (energyErrorMatrix2 p q e α β *ᵥ Y) := by
  rw [univariateHamiltonian_def, univariateHamiltonian_def]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp; ring

end LinearMaps2x2

section UnivariateEnergyPreserving

/-- A volume-preserving and momentum-flip reversible `2 × 2` linear map `M₂(p, q, e, β / α)` with
`e = 0` satisfies `E₂ = 0` and preserves `univariateHamiltonian α β` for all `n : ℕ`. -/
theorem univariate_energy_preserving_of_e_eq_zero {p q e α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdet : (linearMap2 p q e (β / α)).det = 1) (he : e = 0) :
    energyErrorMatrix2 p q e α β = 0 ∧
      ∀ (Y : Fin 2 → ℝ) (n : ℕ),
        univariateHamiltonian α β ((linearMap2 p q e (β / α) ^ n) *ᵥ Y) =
          univariateHamiltonian α β Y := by
  subst he
  rw [det_linearMap2] at hdet
  have hσ : β / α ≠ 0 := div_ne_zero hβ hα
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have hmul : (0 + (β / α)⁻¹ * q) * (0 - (β / α) * q) = -q ^ 2 := by
      calc
        _ = -(((β / α)⁻¹ * (β / α)) * q ^ 2) := by ring
        _ = -q ^ 2 := by rw [inv_mul_cancel₀ hσ, one_mul]
    linarith
  have hE : energyErrorMatrix2 p q 0 α β = 0 := by
    apply matrix_fin_two_ext
    · simp only [energyErrorMatrix2_apply_zero_zero, Matrix.zero_apply, zero_div, zero_sub, neg_sq]
      rw [show (p ^ 2 - 1) / α ^ 2 + (q / α) ^ 2 = (p ^ 2 + q ^ 2 - 1) / α ^ 2 by
        field_simp; ring, hpq, sub_self, zero_div]
    · simp
    · simp
    · simp only [energyErrorMatrix2_apply_one_one, Matrix.zero_apply, zero_div, zero_add]
      rw [show (p ^ 2 - 1) / β ^ 2 + (q / β) ^ 2 = (p ^ 2 + q ^ 2 - 1) / β ^ 2 by
        field_simp; ring, hpq, sub_self, zero_div]
  refine ⟨hE, fun Y n ↦ ?_⟩
  have hstep : ∀ Z : Fin 2 → ℝ,
      univariateHamiltonian α β (linearMap2 p q 0 (β / α) *ᵥ Z) =
        univariateHamiltonian α β Z := by
    intro Z
    have hdiff := energyErrorStep_linearMap2_eq_half_dotProduct p q 0 hα hβ Z
    rw [hE, Matrix.zero_mulVec, dotProduct_zero, mul_zero, sub_eq_zero] at hdiff
    exact hdiff
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, hstep, ih]

end UnivariateEnergyPreserving

section ChebyshevPowers

private lemma linearMap2_sq_eq {p q e σ : ℝ} (hdet : (linearMap2 p q e σ).det = 1) :
    (linearMap2 p q e σ) ^ 2 = (2 * p) • linearMap2 p q e σ - 1 := by
  rw [det_linearMap2] at hdet
  rw [sq]
  apply matrix_fin_two_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Exact `N`-step matrix power via Chebyshev polynomials: whenever
`(linearMap2 p q e σ).det = 1`, `(linearMap2 p q e σ) ^ N` has parameters
`(T_N(p), U_{N-1}(p) * q, U_{N-1}(p) * e)`. -/
theorem linearMap2_pow {p q e σ : ℝ} (hdet : (linearMap2 p q e σ).det = 1) (N : ℕ) :
    (linearMap2 p q e σ) ^ N =
      linearMap2 ((Polynomial.Chebyshev.T ℝ N).eval p)
        ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p * q)
        ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p * e) σ := by
  induction N using Nat.twoStepInduction with
  | zero => apply matrix_fin_two_ext <;> simp
  | one => apply matrix_fin_two_ext <;> simp
  | more k ih0 ih1 =>
    have hpow : (linearMap2 p q e σ) ^ (k + 2) =
        (2 * p) • (linearMap2 p q e σ) ^ (k + 1) - (linearMap2 p q e σ) ^ k := by
      calc
        _ = (linearMap2 p q e σ) ^ 2 * (linearMap2 p q e σ) ^ k := by rw [← pow_add, add_comm 2 k]
        _ = ((2 * p) • linearMap2 p q e σ - 1) * (linearMap2 p q e σ) ^ k := by
            rw [linearMap2_sq_eq hdet]
        _ = (2 * p) • (linearMap2 p q e σ) ^ (k + 1) - (linearMap2 p q e σ) ^ k := by
            rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ']
    rw [hpow, ih0, ih1]
    have hU : (Polynomial.Chebyshev.U ℝ ((↑(k + 2) : ℤ) - 1)).eval p =
        2 * p * (Polynomial.Chebyshev.U ℝ ((↑(k + 1) : ℤ) - 1)).eval p -
          (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval p := by
      have hrec := congrArg (Polynomial.eval p) (Polynomial.Chebyshev.U_add_two ℝ ((k : ℤ) - 1))
      rw [show ((k : ℤ) - 1) + 2 = (↑(k + 2) : ℤ) - 1 by omega,
        show ((k : ℤ) - 1) + 1 = (↑(k + 1) : ℤ) - 1 by omega] at hrec
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] using hrec
    apply matrix_fin_two_ext
    · simp
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, linearMap2_apply_zero_one]
      rw [hU]; ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, linearMap2_apply_one_zero]
      rw [hU]; ring
    · simp

/-- Any nonnegative integer power of a determinant-1 `linearMap2` has determinant `1`. -/
theorem det_linearMap2_pow {p q e σ : ℝ} (hdet : (linearMap2 p q e σ).det = 1) (N : ℕ) :
    ((linearMap2 p q e σ) ^ N).det = 1 := by
  rw [Matrix.det_pow, hdet, one_pow]

end ChebyshevPowers

section Expectation1

/-- Joint Gaussian probability measure `𝓝(0, α²) ⊗ 𝓝(0, β²)` on `ℝ × ℝ`. -/
noncomputable def gaussianJointMeasure (α β : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (NNReal.mk (α ^ 2) (sq_nonneg α))).prod
    (gaussianReal 0 (NNReal.mk (β ^ 2) (sq_nonneg β)))

theorem gaussianJointMeasure_def (α β : ℝ) :
    gaussianJointMeasure α β = (gaussianReal 0 (NNReal.mk (α ^ 2) (sq_nonneg α))).prod
      (gaussianReal 0 (NNReal.mk (β ^ 2) (sq_nonneg β))) := rfl

/-- Product of two Gaussian distributions is a probability measure. -/
instance instIsProbabilityMeasureGaussianJointMeasure (α β : ℝ) :
    IsProbabilityMeasure (gaussianJointMeasure α β) := by
  rw [gaussianJointMeasure_def]; infer_instance

/-- Converts a pair `(q, p) : ℝ × ℝ` to a column vector `![q, p] : Fin 2 → ℝ`. -/
def toVec2 (z : ℝ × ℝ) : Fin 2 → ℝ := ![z.1, z.2]

theorem toVec2_def (z : ℝ × ℝ) : toVec2 z = ![z.1, z.2] := rfl

@[simp, grind =] theorem toVec2_zero (z : ℝ × ℝ) : toVec2 z 0 = z.1 := rfl

@[simp, grind =] theorem toVec2_one (z : ℝ × ℝ) : toVec2 z 1 = z.2 := rfl

private lemma integrable_sq_gaussianReal (s : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))) :=
  (memLp_id_gaussianReal (μ := 0) (v := NNReal.mk (s ^ 2) (sq_nonneg s)) 2).integrable_sq

private lemma integral_sq_gaussianReal (s : ℝ) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))) = s ^ 2 := by
  have hmean : (gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s)))[id] = 0 :=
    integral_id_gaussianReal
  have hvar := variance_of_integral_eq_zero measurable_id.aemeasurable hmean
  simpa [NNReal.coe_mk] using hvar.symm.trans variance_id_gaussianReal

private lemma integrable_fst_sq_gaussianJointMeasure (α β : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (gaussianJointMeasure α β) := by
  rw [gaussianJointMeasure_def]; exact (integrable_sq_gaussianReal α).comp_fst _

private lemma integrable_snd_sq_gaussianJointMeasure (α β : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (gaussianJointMeasure α β) := by
  rw [gaussianJointMeasure_def]; exact (integrable_sq_gaussianReal β).comp_snd _

private lemma integrable_fst_mul_snd_gaussianJointMeasure (α β : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) (gaussianJointMeasure α β) := by
  rw [gaussianJointMeasure_def]
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (NNReal.mk (α ^ 2) (sq_nonneg α))) :=
    (memLp_id_gaussianReal (μ := 0) (v := NNReal.mk (α ^ 2) (sq_nonneg α)) 1).integrable le_rfl
  have h2 : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 (NNReal.mk (β ^ 2) (sq_nonneg β))) :=
    (memLp_id_gaussianReal (μ := 0) (v := NNReal.mk (β ^ 2) (sq_nonneg β)) 1).integrable le_rfl
  exact h1.mul_prod h2

/-- Second moment of position under `gaussianJointMeasure α β`: `E[Q₀²] = α²`. -/
theorem integral_fst_sq_gaussianJointMeasure (α β : ℝ) :
    ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(gaussianJointMeasure α β) = α ^ 2 := by
  rw [gaussianJointMeasure_def, integral_fun_fst (fun x : ℝ ↦ x ^ 2), probReal_univ,
    one_smul, integral_sq_gaussianReal]

/-- Second moment of momentum under `gaussianJointMeasure α β`: `E[P₀²] = β²`. -/
theorem integral_snd_sq_gaussianJointMeasure (α β : ℝ) :
    ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(gaussianJointMeasure α β) = β ^ 2 := by
  rw [gaussianJointMeasure_def, integral_fun_snd (fun y : ℝ ↦ y ^ 2), probReal_univ,
    one_smul, integral_sq_gaussianReal]

/-- Cross moment of independent zero-mean Gaussian variables: `E[Q₀ P₀] = 0`. -/
theorem integral_fst_mul_snd_gaussianJointMeasure (α β : ℝ) :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂(gaussianJointMeasure α β) = 0 := by
  rw [gaussianJointMeasure_def, integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
    integral_id_gaussianReal, zero_mul]

/-- Single-step energy error `H(M Y) - H(Y)` at phase-space point `z`. -/
noncomputable def energyErrorStep (M : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (z : ℝ × ℝ) : ℝ :=
  univariateHamiltonian α β (M *ᵥ toVec2 z) - univariateHamiltonian α β (toVec2 z)

theorem energyErrorStep_def (M : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (z : ℝ × ℝ) :
    energyErrorStep M α β z =
      univariateHamiltonian α β (M *ᵥ toVec2 z) - univariateHamiltonian α β (toVec2 z) := rfl

/-- `N`-step energy error `H(M ^ N Y) - H(Y)` at phase-space point `z`. -/
noncomputable def energyErrorN (M : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (α β : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  univariateHamiltonian α β ((M ^ N) *ᵥ toVec2 z) - univariateHamiltonian α β (toVec2 z)

theorem energyErrorN_def (M : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (α β : ℝ) (z : ℝ × ℝ) :
    energyErrorN M N α β z =
      univariateHamiltonian α β ((M ^ N) *ᵥ toVec2 z) - univariateHamiltonian α β (toVec2 z) := rfl

@[simp, grind =]
theorem energyErrorN_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (z : ℝ × ℝ) :
    energyErrorN M 0 α β z = 0 := by simp [energyErrorN]

@[simp, grind =]
theorem energyErrorN_one (M : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (z : ℝ × ℝ) :
    energyErrorN M 1 α β z = energyErrorStep M α β z := by simp [energyErrorN, energyErrorStep]

private lemma energyErrorStep_linearMap2_expand (p q e : ℝ) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (z : ℝ × ℝ) :
    energyErrorStep (linearMap2 p q e (β / α)) α β z =
      (1 / 2) * ((p ^ 2 - 1) / α ^ 2 + (e / β - q / α) ^ 2) * z.1 ^ 2 +
        ((1 / α ^ 2 + 1 / β ^ 2) * e * p) * (z.1 * z.2) +
        (1 / 2) * ((p ^ 2 - 1) / β ^ 2 + (e / α + q / β) ^ 2) * z.2 ^ 2 := by
  rw [energyErrorStep_def, energyErrorStep_linearMap2_eq_half_dotProduct p q e hα hβ (toVec2 z)]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Exact single-step expectation of the energy error over `gaussianJointMeasure α β`:
`E[Δ₂^(0, h)] = (1 / 2) * (β / α + (β / α)⁻¹) ^ 2 * e ^ 2` for `α ≠ 0`, `β ≠ 0`, and
`(linearMap2 p q e (β / α)).det = 1`. -/
theorem expectation_energyErrorStep {p q e α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdet : (linearMap2 p q e (β / α)).det = 1) :
    ∫ z : ℝ × ℝ, energyErrorStep (linearMap2 p q e (β / α)) α β z ∂(gaussianJointMeasure α β) =
      (1 / 2) * (β / α + (β / α)⁻¹) ^ 2 * e ^ 2 := by
  simp_rw [energyErrorStep_linearMap2_expand p q e hα hβ]
  set c₁ := (1 / 2) * ((p ^ 2 - 1) / α ^ 2 + (e / β - q / α) ^ 2)
  set c₂ := (1 / α ^ 2 + 1 / β ^ 2) * e * p
  set c₃ := (1 / 2) * ((p ^ 2 - 1) / β ^ 2 + (e / α + q / β) ^ 2)
  have hi1 : Integrable (fun z : ℝ × ℝ ↦ c₁ * z.1 ^ 2) (gaussianJointMeasure α β) :=
    (integrable_fst_sq_gaussianJointMeasure α β).const_mul c₁
  have hi2 : Integrable (fun z : ℝ × ℝ ↦ c₂ * (z.1 * z.2)) (gaussianJointMeasure α β) :=
    (integrable_fst_mul_snd_gaussianJointMeasure α β).const_mul c₂
  have hi3 : Integrable (fun z : ℝ × ℝ ↦ c₃ * z.2 ^ 2) (gaussianJointMeasure α β) :=
    (integrable_snd_sq_gaussianJointMeasure α β).const_mul c₃
  have hi12 : Integrable (fun z : ℝ × ℝ ↦ c₁ * z.1 ^ 2 + c₂ * (z.1 * z.2))
      (gaussianJointMeasure α β) := hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_fst_sq_gaussianJointMeasure,
    integral_fst_mul_snd_gaussianJointMeasure, integral_snd_sq_gaussianJointMeasure]
  rw [det_linearMap2] at hdet
  have hp2 : p ^ 2 - 1 = (e + (β / α)⁻¹ * q) * (e - (β / α) * q) := by linarith
  have hcomb : ((p ^ 2 - 1) / α ^ 2 + (e / β - q / α) ^ 2) * α ^ 2 +
      ((p ^ 2 - 1) / β ^ 2 + (e / α + q / β) ^ 2) * β ^ 2 =
      2 * (p ^ 2 - 1) + ((β / α)⁻¹ * e - q) ^ 2 + ((β / α) * e + q) ^ 2 := by
    field_simp; ring
  calc
    c₁ * α ^ 2 + c₂ * 0 + c₃ * β ^ 2
      = (1 / 2) * (((p ^ 2 - 1) / α ^ 2 + (e / β - q / α) ^ 2) * α ^ 2 +
          ((p ^ 2 - 1) / β ^ 2 + (e / α + q / β) ^ 2) * β ^ 2) := by simp only [c₁, c₃]; ring
    _ = (1 / 2) * (2 * ((e + (β / α)⁻¹ * q) * (e - (β / α) * q)) +
          ((β / α)⁻¹ * e - q) ^ 2 + ((β / α) * e + q) ^ 2) := by rw [hcomb, hp2]
    _ = (1 / 2) * (β / α + (β / α)⁻¹) ^ 2 * e ^ 2 := by field_simp; ring

private lemma sigma_add_inv_sq_pos {σ : ℝ} (hσ : σ ≠ 0) : 0 < (σ + σ⁻¹) ^ 2 := by
  have hsq : (σ + σ⁻¹) ^ 2 = (σ - σ⁻¹) ^ 2 + 4 := by
    calc
      (σ + σ⁻¹) ^ 2 = (σ - σ⁻¹) ^ 2 + 4 * (σ * σ⁻¹) := by ring
      _ = (σ - σ⁻¹) ^ 2 + 4 := by rw [mul_inv_cancel₀ hσ, mul_one]
  linarith [sq_nonneg (σ - σ⁻¹)]

/-- Single-step vanishing criterion: the expected energy error vanishes iff `e = 0`. -/
theorem expectation_energyErrorStep_eq_zero_iff {p q e α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdet : (linearMap2 p q e (β / α)).det = 1) :
    ∫ z : ℝ × ℝ, energyErrorStep (linearMap2 p q e (β / α)) α β z ∂(gaussianJointMeasure α β) =
      0 ↔ e = 0 := by
  rw [expectation_energyErrorStep hα hβ hdet]
  have hpos : 0 < (1 / 2 : ℝ) * (β / α + (β / α)⁻¹) ^ 2 :=
    mul_pos (by norm_num) (sigma_add_inv_sq_pos (div_ne_zero hβ hα))
  rw [mul_eq_zero, or_iff_right hpos.ne', sq_eq_zero_iff]

/-- Exact `N`-step expectation of `energyErrorN` over `gaussianJointMeasure α β`:
`E[Δ₂^(N)] = (1 / 2) * (U_{N - 1}(p)) ^ 2 * (β / α + (β / α)⁻¹) ^ 2 * e ^ 2`. -/
theorem expectation_energyErrorN {p q e α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdet : (linearMap2 p q e (β / α)).det = 1) (N : ℕ) :
    ∫ z : ℝ × ℝ, energyErrorN (linearMap2 p q e (β / α)) N α β z ∂(gaussianJointMeasure α β) =
      (1 / 2) * ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p) ^ 2 *
        (β / α + (β / α)⁻¹) ^ 2 * e ^ 2 := by
  have hpow := linearMap2_pow hdet N
  have hdetN : (linearMap2 ((Polynomial.Chebyshev.T ℝ N).eval p)
      ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p * q)
      ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p * e) (β / α)).det = 1 := by
    rw [← hpow]; exact det_linearMap2_pow hdet N
  have heq : (fun z : ℝ × ℝ ↦ energyErrorN (linearMap2 p q e (β / α)) N α β z) =
      fun z : ℝ × ℝ ↦ energyErrorStep (linearMap2 ((Polynomial.Chebyshev.T ℝ N).eval p)
        ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p * q)
        ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p * e) (β / α)) α β z := by
    ext z; simp only [energyErrorN_def, energyErrorStep_def, hpow]
  rw [heq, expectation_energyErrorStep hα hβ hdetN]; ring

/-- Vanishing criterion for the `N`-step expected energy error when `U_{N - 1}(p) ≠ 0`. -/
theorem expectation_energyErrorN_eq_zero_iff {p q e α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdet : (linearMap2 p q e (β / α)).det = 1) {N : ℕ}
    (hU : (Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p ≠ 0) :
    ∫ z : ℝ × ℝ, energyErrorN (linearMap2 p q e (β / α)) N α β z ∂(gaussianJointMeasure α β) =
      0 ↔ e = 0 := by
  rw [expectation_energyErrorN hα hβ hdet N]
  have hpos : 0 < (1 / 2 : ℝ) * ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p) ^ 2 *
      (β / α + (β / α)⁻¹) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hU))
      (sigma_add_inv_sq_pos (div_ne_zero hβ hα))
  rw [mul_eq_zero, or_iff_right hpos.ne', sq_eq_zero_iff]

/-- Counterexample at `N = 2`, `α = β = 1`, `p = 1 / 2`, `q = 7 / 8`, `e = 1 / 8` refuting the
linear-in-`N` formula `(N / 2) * (σ + σ⁻¹) ^ 2 * e ^ 2` (`1 / 32 ≠ 1 / 16`). -/
theorem expectation_energyErrorN_linear_counterexample :
    (linearMap2 (1 / 2) (7 / 8) (1 / 8) (1 / 1)).det = 1 ∧
      ∫ z : ℝ × ℝ,
        energyErrorN (linearMap2 (1 / 2) (7 / 8) (1 / 8) (1 / 1)) 2 1 1 z
          ∂(gaussianJointMeasure 1 1) ≠
      ((2 : ℕ) : ℝ) / 2 * ((1 / 1 : ℝ) + (1 / 1 : ℝ)⁻¹) ^ 2 * (1 / 8 : ℝ) ^ 2 := by
  have hdet : (linearMap2 (1 / 2) (7 / 8) (1 / 8) (1 / 1)).det = 1 := by
    rw [det_linearMap2]; norm_num
  refine ⟨hdet, ?_⟩
  rw [expectation_energyErrorN one_ne_zero one_ne_zero hdet 2]
  have hU : (Polynomial.Chebyshev.U ℝ (((2 : ℕ) : ℤ) - 1)).eval (1 / 2 : ℝ) = 1 := by
    norm_num [Polynomial.Chebyshev.U_one]
  rw [hU]; norm_num

/-- Sharpness witness at `N = 2` where `E[Δ₂^(2)] = 0` holds with `e = 3 / 4 ≠ 0` because
`U₁(0) = 0`. -/
theorem expectation_energyErrorN_zero_with_e_ne_zero :
    (linearMap2 0 (5 / 4) (3 / 4) (1 / 1)).det = 1 ∧ (3 / 4 : ℝ) ≠ 0 ∧
      ∫ z : ℝ × ℝ,
        energyErrorN (linearMap2 0 (5 / 4) (3 / 4) (1 / 1)) 2 1 1 z
          ∂(gaussianJointMeasure 1 1) = 0 := by
  have hdet : (linearMap2 0 (5 / 4) (3 / 4) (1 / 1)).det = 1 := by
    rw [det_linearMap2]; norm_num
  refine ⟨hdet, by norm_num, ?_⟩
  rw [expectation_energyErrorN one_ne_zero one_ne_zero hdet 2]
  have hU : (Polynomial.Chebyshev.U ℝ (((2 : ℕ) : ℤ) - 1)).eval (0 : ℝ) = 0 := by
    norm_num [Polynomial.Chebyshev.U_one]
  rw [hU]; norm_num

end Expectation1

section Expectation2

/-- Shadow rotation angle `h_χ = arccos p` for `|p| < 1`. -/
noncomputable def shadowAngle (p : ℝ) : ℝ := Real.arccos p

theorem shadowAngle_def (p : ℝ) : shadowAngle p = Real.arccos p := rfl

/-- Shadow variance ratio `χ_h = (σ * q - e) / √(1 - p ^ 2)` for `|p| < 1`. -/
noncomputable def shadowRatio (p q e σ : ℝ) : ℝ := (σ * q - e) / Real.sqrt (1 - p ^ 2)

theorem shadowRatio_def (p q e σ : ℝ) :
    shadowRatio p q e σ = (σ * q - e) / Real.sqrt (1 - p ^ 2) := rfl

/-- Energy-error factor `ρ(h) = (1 / 2) * (σ * χ_h⁻¹ - (σ * χ_h⁻¹)⁻¹) ^ 2`. -/
noncomputable def rhoFactor (p q e σ : ℝ) : ℝ :=
  (1 / 2) * (σ * (shadowRatio p q e σ)⁻¹ - (σ * (shadowRatio p q e σ)⁻¹)⁻¹) ^ 2

theorem rhoFactor_def (p q e σ : ℝ) :
    rhoFactor p q e σ =
      (1 / 2) * (σ * (shadowRatio p q e σ)⁻¹ - (σ * (shadowRatio p q e σ)⁻¹)⁻¹) ^ 2 := rfl

private lemma det_eq_one_sub_sq {p q e σ : ℝ} (hdet : (linearMap2 p q e σ).det = 1) :
    (e + σ⁻¹ * q) * (σ * q - e) = 1 - p ^ 2 := by
  rw [det_linearMap2] at hdet; linarith

/-- Nonvanishing of `shadowRatio p q e σ` under `|p| < 1` and `(linearMap2 p q e σ).det = 1`. -/
theorem shadowRatio_ne_zero {p q e σ : ℝ} (hp : |p| < 1)
    (hdet : (linearMap2 p q e σ).det = 1) : shadowRatio p q e σ ≠ 0 := by
  have hp2 : p ^ 2 < 1 := by nlinarith [abs_lt.mp hp]
  have hsqrt_pos : 0 < Real.sqrt (1 - p ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hprod := det_eq_one_sub_sq hdet
  have hnum_ne : σ * q - e ≠ 0 := fun hzero ↦ by rw [hzero, mul_zero] at hprod; linarith
  rw [shadowRatio_def]; exact div_ne_zero hnum_ne hsqrt_pos.ne'

/-- Reciprocal `(shadowRatio p q e σ)⁻¹ = (e + σ⁻¹ * q) / √(1 - p ^ 2)` under `|p| < 1` and
`(linearMap2 p q e σ).det = 1`. -/
theorem shadowRatio_inv {p q e σ : ℝ} (hp : |p| < 1)
    (hdet : (linearMap2 p q e σ).det = 1) :
    (shadowRatio p q e σ)⁻¹ = (e + σ⁻¹ * q) / Real.sqrt (1 - p ^ 2) := by
  have hp2 : p ^ 2 < 1 := by nlinarith [abs_lt.mp hp]
  have hsqrt_sq : Real.sqrt (1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by linarith)
  have hprod := det_eq_one_sub_sq hdet
  refine inv_eq_of_mul_eq_one_right ?_
  rw [shadowRatio_def, div_mul_div_comm, mul_comm (σ * q - e) (e + σ⁻¹ * q), hprod, ← sq,
    hsqrt_sq]
  exact div_self (by linarith)

/-- Algebraic bridge `2 * sin²(shadowAngle p) * rhoFactor p q e σ = (σ + σ⁻¹) ^ 2 * e ^ 2`
when `|p| < 1`, `σ ≠ 0`, and `(linearMap2 p q e σ).det = 1`. -/
theorem two_mul_sin_sq_shadowAngle_mul_rhoFactor {p q e σ : ℝ} (hp : |p| < 1) (hσ : σ ≠ 0)
    (hdet : (linearMap2 p q e σ).det = 1) :
    2 * (Real.sin (shadowAngle p)) ^ 2 * rhoFactor p q e σ = (σ + σ⁻¹) ^ 2 * e ^ 2 := by
  have hp2 : p ^ 2 < 1 := by nlinarith [abs_lt.mp hp]
  have hsqrt_ne : Real.sqrt (1 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsin : Real.sin (shadowAngle p) = Real.sqrt (1 - p ^ 2) := by
    rw [shadowAngle_def, Real.sin_arccos]
  have hchi_inv := shadowRatio_inv hp hdet
  have hdiff : σ * (shadowRatio p q e σ)⁻¹ - (σ * (shadowRatio p q e σ)⁻¹)⁻¹ =
      (σ + σ⁻¹) * e / Real.sqrt (1 - p ^ 2) := by
    rw [mul_inv, inv_inv, hchi_inv, shadowRatio_def]; field_simp; ring
  rw [rhoFactor_def, hdiff, hsin]
  calc
    2 * Real.sqrt (1 - p ^ 2) ^ 2 *
        ((1 / 2) * ((σ + σ⁻¹) * e / Real.sqrt (1 - p ^ 2)) ^ 2)
      = Real.sqrt (1 - p ^ 2) ^ 2 * ((σ + σ⁻¹) ^ 2 * e ^ 2 / Real.sqrt (1 - p ^ 2) ^ 2) := by
        ring
    _ = (σ + σ⁻¹) ^ 2 * e ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hsqrt_ne)

/-- Single-step shadow-Hamiltonian expectation formula when `α ≠ 0`, `β ≠ 0`, `|p| < 1`, and
`(linearMap2 p q e (β / α)).det = 1`. -/
theorem expectation2_energyErrorStep {p q e α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hp : |p| < 1)
    (hdet : (linearMap2 p q e (β / α)).det = 1) :
    ∫ z : ℝ × ℝ, energyErrorStep (linearMap2 p q e (β / α)) α β z ∂(gaussianJointMeasure α β) =
      (Real.sin (shadowAngle p)) ^ 2 * rhoFactor p q e (β / α) := by
  rw [expectation_energyErrorStep hα hβ hdet]
  have hbridge := two_mul_sin_sq_shadowAngle_mul_rhoFactor hp (div_ne_zero hβ hα) hdet
  linarith

/-- Exact repaired `N`-step shadow-Hamiltonian expectation formula:
`E[Δ₂^(N)] = sin²(N * shadowAngle p) * rhoFactor p q e (β / α)` for all `N : ℕ` when `α ≠ 0`,
`β ≠ 0`, `|p| < 1`, and `(linearMap2 p q e (β / α)).det = 1`. -/
theorem expectation2_energyErrorN {p q e α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hp : |p| < 1)
    (hdet : (linearMap2 p q e (β / α)).det = 1) (N : ℕ) :
    ∫ z : ℝ × ℝ, energyErrorN (linearMap2 p q e (β / α)) N α β z ∂(gaussianJointMeasure α β) =
      (Real.sin ((N : ℝ) * shadowAngle p)) ^ 2 * rhoFactor p q e (β / α) := by
  rw [expectation_energyErrorN hα hβ hdet N]
  have hbridge := two_mul_sin_sq_shadowAngle_mul_rhoFactor hp (div_ne_zero hβ hα) hdet
  have hcos : Real.cos (shadowAngle p) = p := by
    rw [shadowAngle_def]
    exact Real.cos_arccos (neg_le_of_abs_le hp.le) (le_of_abs_le hp.le)
  have hU : (Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p * Real.sin (shadowAngle p) =
      Real.sin ((N : ℝ) * shadowAngle p) := by
    have htrig := Polynomial.Chebyshev.U_real_cos (shadowAngle p) ((N : ℤ) - 1)
    rw [hcos] at htrig
    simpa using htrig
  calc
    (1 / 2) * ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p) ^ 2 *
        (β / α + (β / α)⁻¹) ^ 2 * e ^ 2
      = ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p) ^ 2 *
          ((1 / 2) * ((β / α + (β / α)⁻¹) ^ 2 * e ^ 2)) := by ring
    _ = ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p) ^ 2 *
          ((Real.sin (shadowAngle p)) ^ 2 * rhoFactor p q e (β / α)) := by
        rw [← hbridge]; ring
    _ = ((Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval p * Real.sin (shadowAngle p)) ^ 2 *
          rhoFactor p q e (β / α) := by ring
    _ = (Real.sin ((N : ℝ) * shadowAngle p)) ^ 2 * rhoFactor p q e (β / α) := by rw [hU]

/-- Counterexample at `N = 2`, `α = β = 1`, `p = 1 / 2`, `q = 7 / 8`, `e = 1 / 8` refuting the
linear-in-`N` shadow formula `N * sin²(shadowAngle p) * rhoFactor p q e σ` (`1 / 32 ≠ 1 / 16`). -/
theorem expectation2_linear_counterexample :
    |(1 / 2 : ℝ)| < 1 ∧ (linearMap2 (1 / 2) (7 / 8) (1 / 8) (1 / 1)).det = 1 ∧
      ∫ z : ℝ × ℝ,
        energyErrorN (linearMap2 (1 / 2) (7 / 8) (1 / 8) (1 / 1)) 2 1 1 z
          ∂(gaussianJointMeasure 1 1) ≠
      (2 : ℝ) * (Real.sin (shadowAngle (1 / 2))) ^ 2 *
        rhoFactor (1 / 2) (7 / 8) (1 / 8) (1 / 1) := by
  have hp : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hdet : (linearMap2 (1 / 2) (7 / 8) (1 / 8) (1 / 1)).det = 1 := by
    rw [det_linearMap2]; norm_num
  refine ⟨hp, hdet, ?_⟩
  have hlhs : ∫ z : ℝ × ℝ,
      energyErrorN (linearMap2 (1 / 2) (7 / 8) (1 / 8) (1 / 1)) 2 1 1 z
        ∂(gaussianJointMeasure 1 1) = 1 / 32 := by
    rw [expectation_energyErrorN one_ne_zero one_ne_zero hdet 2]
    have hU : (Polynomial.Chebyshev.U ℝ (((2 : ℕ) : ℤ) - 1)).eval (1 / 2 : ℝ) = 1 := by
      norm_num [Polynomial.Chebyshev.U_one]
    rw [hU]; norm_num
  have hbridge := two_mul_sin_sq_shadowAngle_mul_rhoFactor (p := (1 / 2 : ℝ)) (q := (7 / 8 : ℝ))
    (e := (1 / 8 : ℝ)) (σ := (1 / 1 : ℝ)) hp (by norm_num) hdet
  have hrhs : (2 : ℝ) * (Real.sin (shadowAngle (1 / 2))) ^ 2 *
      rhoFactor (1 / 2) (7 / 8) (1 / 8) (1 / 1) = 1 / 16 := by linarith
  rw [hlhs, hrhs]; norm_num

end Expectation2

end Papers.arxiv_2107_02654
