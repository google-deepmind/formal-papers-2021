module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.UhlmannFidelity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Single-Mode Bogoliubov Thermal Exponential Fidelity

This module formalizes the $2 \times 2$ Bogoliubov thermal block exponential evaluation and the
exact single-mode Uhlmann fidelity formula in terms of the hyperbolic-trigonometric parameters
$u_k(\rho \mid \sigma)$ and $v_k(\rho \mid \sigma)$ from Section 4 (``) of
Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity Susceptibility for Integrable
Spin Chains at Finite Temperature: Exact Results*, New J. Phys. 23, 093033 (2021)
(`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.modeTracelessBlock`: $2 \times 2$ traceless real symmetric mode
  generator $\begin{pmatrix} -c & s \\ s & c \end{pmatrix}$.
* `Papers.arxiv_2105_05055.modeFidelityU`, `Papers.arxiv_2105_05055.modeFidelityV`: repaired
  Bogoliubov thermal parameters $u_k$ and $v_k$ with hyperbolic arguments
  $\beta_1 \epsilon_1 \pm \beta_2 \epsilon_2$.
* `Papers.arxiv_2105_05055.modeFidelityULiteral`,
  `Papers.arxiv_2105_05055.modeFidelityVLiteral`: literal printed expressions with halved
  hyperbolic arguments $(\beta_1 \epsilon_1 \pm \beta_2 \epsilon_2) / 2$.
* `Papers.arxiv_2105_05055.exp_neg_two_mul_smul_modeTracelessBlock`: closed-form exponential
  $\exp(-2\beta\,\mathrm{modeTracelessBlock}(\epsilon\cos\vartheta, \epsilon\sin\vartheta)) =
  \cosh(2\beta\epsilon) I_2 - \sinh(2\beta\epsilon)\,\mathrm{modeTracelessBlock}(\cos\vartheta,
  \sin\vartheta)$.
* `Papers.arxiv_2105_05055.re_trace_mul_exp_modeTracelessBlock_add_two`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_exp_modeTracelessBlock`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_fromBlocks_exp_modeTracelessBlock_one`:
  exact $2 \times 2$ and $4 \times 4$ single-mode thermal Uhlmann fidelity formulas
  $F(\tilde\rho_k^{(p)}, \tilde\sigma_k^{(p)}) = \sqrt{u_k^2 + v_k^2}$ and
  $F(\tilde\rho_k, \tilde\sigma_k) = \sqrt{u_k^2 + v_k^2} + 2$.
* `Papers.arxiv_2105_05055.modeFidelityLiteral_sq_ne_uhlmannFidelity_sq`: counterexample showing
  that the literal halved arguments fail even for identical single-mode thermal states at
  $\beta = \epsilon = 1, \vartheta = 0$.

## Source correspondence

* Section 4 (``), single-mode Bogoliubov thermal exponential evaluation and $u_k,
  v_k$ trace formula: `modeTracelessBlock`, `modeFidelityU`, `modeFidelityV`,
  `modeFidelityULiteral`, `modeFidelityVLiteral`, `exp_neg_two_mul_smul_modeTracelessBlock`,
  `re_trace_mul_exp_modeTracelessBlock_add_two`, `uhlmannFidelity_exp_modeTracelessBlock`,
  `uhlmannFidelity_fromBlocks_exp_modeTracelessBlock_one`,
  `modeFidelityLiteral_sq_ne_uhlmannFidelity_sq`.

## Formalization Notes

* In Section 4 (``), the parameters $u_k(\rho \mid \sigma)$ and
  $v_k(\rho \mid \sigma)$ are printed with hyperbolic arguments
  $(\beta^\rho \epsilon_k^\rho \pm \beta^\sigma \epsilon_k^\sigma)/2$. Because the mode thermal
  matrices $\tilde\rho_k^{(p)}$ and $\tilde\sigma_k^{(p)}$ carry $-2\beta^\rho$ and $-2\beta^\sigma$
  in the matrix exponential (giving eigenvalues $e^{\pm 2\beta^\rho \epsilon_k^\rho}$ and trace
  $2\cosh(2\beta^\rho \epsilon_k^\rho)$), the exact single-mode identity
  $1 + \cosh(2a \pm 2b) = 2\cosh^2(a \pm b)$ produces hyperbolic arguments
  $\beta_1 \epsilon_1 \pm \beta_2 \epsilon_2$ without division by $2$ (`modeFidelityU`,
  `modeFidelityV`). Evaluating the literal halved-argument expressions (`modeFidelityULiteral`,
  `modeFidelityVLiteral`) fails even for identical single-mode states at
  $\beta = \epsilon = 1, \vartheta = 0$ (`modeFidelityLiteral_sq_ne_uhlmannFidelity_sq`).
-/

public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2105_05055

section SingleModeThermal

/-- Repaired Bogoliubov thermal parameter
$u(\beta_1, \epsilon_1, \vartheta_1, \beta_2, \epsilon_2, \vartheta_2) =
2\cosh(\beta_1 \epsilon_1 + \beta_2 \epsilon_2)\cos((\vartheta_1 - \vartheta_2)/2)$. -/
def modeFidelityU (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) : ℝ :=
  2 * Real.cosh (β₁ * ε₁ + β₂ * ε₂) * Real.cos ((ϑ₁ - ϑ₂) / 2)

/-- Definitional expansion of `modeFidelityU`. -/
theorem modeFidelityU_def (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    modeFidelityU β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ =
      2 * Real.cosh (β₁ * ε₁ + β₂ * ε₂) * Real.cos ((ϑ₁ - ϑ₂) / 2) := by rfl

/-- Repaired Bogoliubov thermal parameter
$v(\beta_1, \epsilon_1, \vartheta_1, \beta_2, \epsilon_2, \vartheta_2) =
2\cosh(\beta_1 \epsilon_1 - \beta_2 \epsilon_2)\sin((\vartheta_1 - \vartheta_2)/2)$. -/
def modeFidelityV (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) : ℝ :=
  2 * Real.cosh (β₁ * ε₁ - β₂ * ε₂) * Real.sin ((ϑ₁ - ϑ₂) / 2)

/-- Definitional expansion of `modeFidelityV`. -/
theorem modeFidelityV_def (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    modeFidelityV β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ =
      2 * Real.cosh (β₁ * ε₁ - β₂ * ε₂) * Real.sin ((ϑ₁ - ϑ₂) / 2) := by rfl

/-- Literal printed Bogoliubov thermal parameter with halved hyperbolic argument:
$2\cosh((\beta_1 \epsilon_1 + \beta_2 \epsilon_2)/2)\cos((\vartheta_1 - \vartheta_2)/2)$. -/
def modeFidelityULiteral (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) : ℝ :=
  2 * Real.cosh ((β₁ * ε₁ + β₂ * ε₂) / 2) * Real.cos ((ϑ₁ - ϑ₂) / 2)

/-- Definitional expansion of `modeFidelityULiteral`. -/
theorem modeFidelityULiteral_def (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    modeFidelityULiteral β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ =
      2 * Real.cosh ((β₁ * ε₁ + β₂ * ε₂) / 2) * Real.cos ((ϑ₁ - ϑ₂) / 2) := by rfl

/-- Literal printed Bogoliubov thermal parameter with halved hyperbolic argument:
$2\cosh((\beta_1 \epsilon_1 - \beta_2 \epsilon_2)/2)\sin((\vartheta_1 - \vartheta_2)/2)$. -/
def modeFidelityVLiteral (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) : ℝ :=
  2 * Real.cosh ((β₁ * ε₁ - β₂ * ε₂) / 2) * Real.sin ((ϑ₁ - ϑ₂) / 2)

/-- Definitional expansion of `modeFidelityVLiteral`. -/
theorem modeFidelityVLiteral_def (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    modeFidelityVLiteral β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ =
      2 * Real.cosh ((β₁ * ε₁ - β₂ * ε₂) / 2) * Real.sin ((ϑ₁ - ϑ₂) / 2) := by rfl

/-- Symmetry of $u^2 + v^2$ under swapping `(β₁, ε₁, ϑ₁)` and `(β₂, ε₂, ϑ₂)`. -/
theorem modeFidelityU_sq_add_modeFidelityV_sq_symm (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    modeFidelityU β₂ ε₂ ϑ₂ β₁ ε₁ ϑ₁ ^ 2 + modeFidelityV β₂ ε₂ ϑ₂ β₁ ε₁ ϑ₁ ^ 2 =
      modeFidelityU β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2 + modeFidelityV β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2 := by
  rw [modeFidelityU_def, modeFidelityV_def, modeFidelityU_def, modeFidelityV_def]
  have ha : β₂ * ε₂ + β₁ * ε₁ = β₁ * ε₁ + β₂ * ε₂ := by ring
  have hb : β₂ * ε₂ - β₁ * ε₁ = -(β₁ * ε₁ - β₂ * ε₂) := by ring
  have hφ : (ϑ₂ - ϑ₁) / 2 = -((ϑ₁ - ϑ₂) / 2) := by ring
  rw [ha, hb, hφ, Real.cosh_neg, Real.cos_neg, Real.sin_neg]
  ring

/-- Lower bound $4 \le u^2 + v^2$ for all real parameters. -/
theorem four_le_modeFidelityU_sq_add_modeFidelityV_sq (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    4 ≤ modeFidelityU β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2 + modeFidelityV β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2 := by
  rw [modeFidelityU_def, modeFidelityV_def]
  set φ := (ϑ₁ - ϑ₂) / 2
  have hc1 : 1 ≤ Real.cosh (β₁ * ε₁ + β₂ * ε₂) ^ 2 := by
    nlinarith [Real.one_le_cosh (β₁ * ε₁ + β₂ * ε₂)]
  have hc2 : 1 ≤ Real.cosh (β₁ * ε₁ - β₂ * ε₂) ^ 2 := by
    nlinarith [Real.one_le_cosh (β₁ * ε₁ - β₂ * ε₂)]
  have h1 : 4 * Real.cos φ ^ 2 ≤ (2 * Real.cosh (β₁ * ε₁ + β₂ * ε₂) * Real.cos φ) ^ 2 := by
    have hsq : (2 * Real.cosh (β₁ * ε₁ + β₂ * ε₂) * Real.cos φ) ^ 2 =
        4 * Real.cosh (β₁ * ε₁ + β₂ * ε₂) ^ 2 * Real.cos φ ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg (Real.cos φ)]
  have h2 : 4 * Real.sin φ ^ 2 ≤ (2 * Real.cosh (β₁ * ε₁ - β₂ * ε₂) * Real.sin φ) ^ 2 := by
    have hsq : (2 * Real.cosh (β₁ * ε₁ - β₂ * ε₂) * Real.sin φ) ^ 2 =
        4 * Real.cosh (β₁ * ε₁ - β₂ * ε₂) ^ 2 * Real.sin φ ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg (Real.sin φ)]
  have hcs : 4 * Real.cos φ ^ 2 + 4 * Real.sin φ ^ 2 = 4 := by
    linarith [Real.cos_sq_add_sin_sq φ]
  linarith

/-- The $2 \times 2$ traceless real symmetric mode generator
$\begin{pmatrix} -c & s \\ s & c \end{pmatrix}$ with $c = \epsilon \cos \vartheta$ and
$s = \epsilon \sin \vartheta$. -/
def modeTracelessBlock (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (-c : ℂ)
    | 0, 1 => (s : ℂ)
    | 1, 0 => (s : ℂ)
    | 1, 1 => (c : ℂ)

/-- Definitional expansion of `modeTracelessBlock`. -/
theorem modeTracelessBlock_def (c s : ℝ) :
    modeTracelessBlock c s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (-c : ℂ)
      | 0, 1 => (s : ℂ)
      | 1, 0 => (s : ℂ)
      | 1, 1 => (c : ℂ) := by rfl

@[simp, grind =]
theorem modeTracelessBlock_apply_zero_zero (c s : ℝ) :
    modeTracelessBlock c s 0 0 = (-c : ℂ) := by rfl

@[simp, grind =]
theorem modeTracelessBlock_apply_zero_one (c s : ℝ) :
    modeTracelessBlock c s 0 1 = (s : ℂ) := by rfl

@[simp, grind =]
theorem modeTracelessBlock_apply_one_zero (c s : ℝ) :
    modeTracelessBlock c s 1 0 = (s : ℂ) := by rfl

@[simp, grind =]
theorem modeTracelessBlock_apply_one_one (c s : ℝ) :
    modeTracelessBlock c s 1 1 = (c : ℂ) := by rfl

@[simp]
theorem trace_modeTracelessBlock (c s : ℝ) :
    (modeTracelessBlock c s).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem isHermitian_modeTracelessBlock (c s : ℝ) :
    (modeTracelessBlock c s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Real scalar multiplication scales the parameters `(c, s)` of `modeTracelessBlock`. -/
theorem smul_modeTracelessBlock (r c s : ℝ) :
    (r : ℂ) • modeTracelessBlock c s = modeTracelessBlock (r * c) (r * s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_neg]

/-- The unit Bogoliubov generator `modeTracelessBlock (cos ϑ) (sin ϑ)` squares to the identity. -/
theorem modeTracelessBlock_trig_mul_self (ϑ : ℝ) :
    modeTracelessBlock (Real.cos ϑ) (Real.sin ϑ) *
      modeTracelessBlock (Real.cos ϑ) (Real.sin ϑ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · norm_cast
    linarith [Real.cos_sq_add_sin_sq ϑ]
  · ring
  · ring
  · norm_cast
    linarith [Real.cos_sq_add_sin_sq ϑ]

/-- The trace of the product of two unit Bogoliubov generators at angles `ϑ₁, ϑ₂` equals
`2 * cos (ϑ₁ - ϑ₂)`. -/
theorem trace_modeTracelessBlock_trig_mul (ϑ₁ ϑ₂ : ℝ) :
    (modeTracelessBlock (Real.cos ϑ₁) (Real.sin ϑ₁) *
      modeTracelessBlock (Real.cos ϑ₂) (Real.sin ϑ₂)).trace =
      (2 * Real.cos (ϑ₁ - ϑ₂) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    modeTracelessBlock_apply_zero_zero, modeTracelessBlock_apply_zero_one,
    modeTracelessBlock_apply_one_zero, modeTracelessBlock_apply_one_one]
  norm_cast
  rw [Real.cos_sub]
  ring

private lemma exp_real_smul_involutive {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B * B = 1) (t : ℝ) :
    exp ((t : ℂ) • B) = (Real.cosh t : ℂ) • 1 + (Real.sinh t : ℂ) • B := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  have hreal_smul (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : (r : ℂ) • M = r • M := by
    ext i j; simp [Complex.real_smul]
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    exp (s • (-B)) * (Real.cosh s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sinh s • B)
  have hg_deriv (s : ℝ) : HasDerivAt g 0 s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ exp (r • (-B))) (exp (s • (-B)) * (-B)) s :=
      hasDerivAt_exp_smul_const (-B) s
    have hcosh : HasDerivAt (fun r : ℝ ↦ Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (Real.sinh s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) s :=
      (Real.hasDerivAt_cosh s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hsinh : HasDerivAt (fun r : ℝ ↦ Real.sinh r • B)
        (Real.cosh s • B) s :=
      (Real.hasDerivAt_sinh s).smul_const B
    have h2 : HasDerivAt
        (fun r : ℝ ↦ Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sinh r • B)
        (B * (Real.cosh s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sinh s • B)) s := by
      refine (hcosh.add hsinh).congr_deriv ?_
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hB, add_comm]
    refine (h1.mul h2).congr_deriv ?_
    simp [Matrix.mul_assoc]
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hg_const
  have hinv : exp (t • B) * exp (t • (-B)) = 1 := by
    rw [smul_neg]
    exact Matrix.exp_mul_exp_neg (t • B)
  rw [hreal_smul t B, hreal_smul (Real.cosh t) 1, hreal_smul (Real.sinh t) B]
  calc
    exp (t • B) = exp (t • B) * 1 := by rw [Matrix.mul_one]
    _ = exp (t • B) * g t := by rw [hg_const]
    _ = (exp (t • B) * exp (t • (-B))) *
          (Real.cosh t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sinh t • B) := by
      dsimp only [g]; rw [Matrix.mul_assoc]
    _ = Real.cosh t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sinh t • B := by
      rw [hinv, Matrix.one_mul]

/-- Single-mode thermal matrix exponential evaluation:
$\exp(-2\beta\,\mathrm{modeTracelessBlock}(\epsilon\cos\vartheta, \epsilon\sin\vartheta)) =
\cosh(2\beta\epsilon) I_2 - \sinh(2\beta\epsilon)\,\mathrm{modeTracelessBlock}(\cos\vartheta,
\sin\vartheta)$. -/
theorem exp_neg_two_mul_smul_modeTracelessBlock (β ε ϑ : ℝ) :
    exp ((-2 * β : ℂ) • modeTracelessBlock (ε * Real.cos ϑ) (ε * Real.sin ϑ)) =
      (Real.cosh (2 * β * ε) : ℂ) • 1 -
        (Real.sinh (2 * β * ε) : ℂ) • modeTracelessBlock (Real.cos ϑ) (Real.sin ϑ) := by
  have harg : (-2 * β : ℂ) • modeTracelessBlock (ε * Real.cos ϑ) (ε * Real.sin ϑ) =
      ((-2 * β * ε : ℝ) : ℂ) • modeTracelessBlock (Real.cos ϑ) (Real.sin ϑ) := by
    rw [← smul_modeTracelessBlock ε (Real.cos ϑ) (Real.sin ϑ), smul_smul]
    congr 1
    push_cast
    ring
  rw [harg, exp_real_smul_involutive (modeTracelessBlock_trig_mul_self ϑ) (-2 * β * ε)]
  have hc : Real.cosh (-2 * β * ε) = Real.cosh (2 * β * ε) := by
    rw [show (-2 * β * ε : ℝ) = -(2 * β * ε) by ring, Real.cosh_neg]
  have hs : Real.sinh (-2 * β * ε) = -Real.sinh (2 * β * ε) := by
    rw [show (-2 * β * ε : ℝ) = -(2 * β * ε) by ring, Real.sinh_neg]
  rw [hc, hs, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]

/-- Positive semidefiniteness of the single-mode positive-parity thermal exponential
$\tilde\rho_k^{(p)} = \exp(-2\beta\,\mathrm{modeTracelessBlock}(\epsilon\cos\vartheta,
\epsilon\sin\vartheta))$. -/
theorem posSemidef_exp_neg_two_mul_smul_modeTracelessBlock (β ε ϑ : ℝ) :
    (exp ((-2 * β : ℂ) • modeTracelessBlock (ε * Real.cos ϑ) (ε * Real.sin ϑ))).PosSemidef := by
  have hsmul : ((-2 * β : ℂ) • modeTracelessBlock (ε * Real.cos ϑ) (ε * Real.sin ϑ)) =
      (-2 * β : ℝ) • modeTracelessBlock (ε * Real.cos ϑ) (ε * Real.sin ϑ) := by
    ext i j
    simp [Complex.real_smul]
  have hH : ((-2 * β : ℂ) • modeTracelessBlock (ε * Real.cos ϑ) (ε * Real.sin ϑ)).IsHermitian := by
    rw [hsmul]
    exact (isHermitian_modeTracelessBlock _ _).smul (IsSelfAdjoint.all (-2 * β))
  exact hH.posDef_exp.posSemidef

/-- Unimodularity of the single-mode positive-parity thermal exponential:
$\det \exp(-2\beta\,\mathrm{modeTracelessBlock}(\epsilon\cos\vartheta, \epsilon\sin\vartheta)) = 1$.
-/
theorem det_exp_neg_two_mul_smul_modeTracelessBlock (β ε ϑ : ℝ) :
    (exp ((-2 * β : ℂ) • modeTracelessBlock (ε * Real.cos ϑ) (ε * Real.sin ϑ))).det = 1 := by
  rw [Matrix.det_exp, Matrix.trace_smul, trace_modeTracelessBlock, smul_zero, NormedSpace.exp_zero]

/-- Single-mode thermal trace identity:
for $\tilde\rho^{(p)} = \exp(-2\beta_1\,\mathrm{modeTracelessBlock}(\epsilon_1\cos\vartheta_1,
\epsilon_1\sin\vartheta_1))$ and $\tilde\sigma^{(p)} =
\exp(-2\beta_2\,\mathrm{modeTracelessBlock}(\epsilon_2\cos\vartheta_2,
\epsilon_2\sin\vartheta_2))$,
$\mathrm{Re}\,\mathrm{Tr}(\tilde\rho^{(p)} \tilde\sigma^{(p)}) + 2 =
u(\beta_1,\epsilon_1,\vartheta_1,\beta_2,\epsilon_2,\vartheta_2)^2 +
v(\beta_1,\epsilon_1,\vartheta_1,\beta_2,\epsilon_2,\vartheta_2)^2$. -/
theorem re_trace_mul_exp_modeTracelessBlock_add_two (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    let ρp := exp ((-2 * β₁ : ℂ) • modeTracelessBlock (ε₁ * Real.cos ϑ₁) (ε₁ * Real.sin ϑ₁))
    let σp := exp ((-2 * β₂ : ℂ) • modeTracelessBlock (ε₂ * Real.cos ϑ₂) (ε₂ * Real.sin ϑ₂))
    RCLike.re (ρp * σp).trace + 2 =
      modeFidelityU β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2 + modeFidelityV β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2 := by
  intro ρp σp
  dsimp only [ρp, σp]
  rw [exp_neg_two_mul_smul_modeTracelessBlock, exp_neg_two_mul_smul_modeTracelessBlock]
  set B₁ := modeTracelessBlock (Real.cos ϑ₁) (Real.sin ϑ₁)
  set B₂ := modeTracelessBlock (Real.cos ϑ₂) (Real.sin ϑ₂)
  set c₁ := Real.cosh (2 * β₁ * ε₁)
  set s₁ := Real.sinh (2 * β₁ * ε₁)
  set c₂ := Real.cosh (2 * β₂ * ε₂)
  set s₂ := Real.sinh (2 * β₂ * ε₂)
  have hmul :
      ((c₁ : ℂ) • 1 - (s₁ : ℂ) • B₁) * ((c₂ : ℂ) • 1 - (s₂ : ℂ) • B₂) =
        (c₁ * c₂ : ℂ) • 1 - (c₁ * s₂ : ℂ) • B₂ - (s₁ * c₂ : ℂ) • B₁ +
          (s₁ * s₂ : ℂ) • (B₁ * B₂) := by
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul,
      mul_comm (c₂ : ℂ), mul_comm (s₂ : ℂ)]
    abel
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    simp [Matrix.trace]
  have htr_re :
      RCLike.re (((c₁ : ℂ) • 1 - (s₁ : ℂ) • B₁) * ((c₂ : ℂ) • 1 - (s₂ : ℂ) • B₂)).trace =
        2 * c₁ * c₂ + 2 * s₁ * s₂ * Real.cos (ϑ₁ - ϑ₂) := by
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr1, trace_modeTracelessBlock,
      trace_modeTracelessBlock, trace_modeTracelessBlock_trig_mul]
    simp only [smul_eq_mul, mul_zero, sub_zero]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    norm_cast
    rw [RCLike.re_eq_complex_re, Complex.ofReal_re]
    ring
  rw [htr_re, modeFidelityU_def, modeFidelityV_def]
  dsimp only [c₁, s₁, c₂, s₂]
  set a := β₁ * ε₁
  set b := β₂ * ε₂
  set φ := (ϑ₁ - ϑ₂) / 2
  have ha2 : 2 * β₁ * ε₁ = 2 * a := by ring
  have hb2 : 2 * β₂ * ε₂ = 2 * b := by ring
  have hφ2 : ϑ₁ - ϑ₂ = 2 * φ := by ring
  rw [ha2, hb2, hφ2, Real.cosh_two_mul, Real.sinh_two_mul, Real.cosh_two_mul, Real.sinh_two_mul,
    Real.cos_two_mul', Real.cosh_add, Real.cosh_sub]
  have hid_a : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
  have hid_b : Real.cosh b ^ 2 - Real.sinh b ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq b
  have hid_φ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  linear_combination
    -2 * (Real.cosh b ^ 2 - Real.sinh b ^ 2) * hid_a - 2 * hid_b -
      4 * (Real.cosh a ^ 2 * Real.cosh b ^ 2 + Real.sinh a ^ 2 * Real.sinh b ^ 2) * hid_φ

/-- Single-mode thermal exponential Uhlmann fidelity:
for $\tilde\rho^{(p)} = \exp(-2\beta_1\,\mathrm{modeTracelessBlock}(\epsilon_1\cos\vartheta_1,
\epsilon_1\sin\vartheta_1))$ and $\tilde\sigma^{(p)} =
\exp(-2\beta_2\,\mathrm{modeTracelessBlock}(\epsilon_2\cos\vartheta_2,
\epsilon_2\sin\vartheta_2))$,
$F(\tilde\rho^{(p)}, \tilde\sigma^{(p)}) = \sqrt{u(\beta_1,\epsilon_1,\vartheta_1,
\beta_2,\epsilon_2,\vartheta_2)^2 + v(\beta_1,\epsilon_1,\vartheta_1,
\beta_2,\epsilon_2,\vartheta_2)^2}$. -/
theorem uhlmannFidelity_exp_modeTracelessBlock (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    let ρp := exp ((-2 * β₁ : ℂ) • modeTracelessBlock (ε₁ * Real.cos ϑ₁) (ε₁ * Real.sin ϑ₁))
    let σp := exp ((-2 * β₂ : ℂ) • modeTracelessBlock (ε₂ * Real.cos ϑ₂) (ε₂ * Real.sin ϑ₂))
    uhlmannFidelity ρp σp =
      Real.sqrt (modeFidelityU β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2 + modeFidelityV β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2) := by
  intro ρp σp
  have hρp : ρp.PosSemidef := posSemidef_exp_neg_two_mul_smul_modeTracelessBlock β₁ ε₁ ϑ₁
  have hσp : σp.PosSemidef := posSemidef_exp_neg_two_mul_smul_modeTracelessBlock β₂ ε₂ ϑ₂
  have hdet : (ρp * σp).det = 1 := by
    rw [Matrix.det_mul, det_exp_neg_two_mul_smul_modeTracelessBlock,
      det_exp_neg_two_mul_smul_modeTracelessBlock, mul_one]
  rw [uhlmannFidelity_fin_two_eq_sqrt_re_trace_add_two hρp hσp hdet,
    re_trace_mul_exp_modeTracelessBlock_add_two]

/-- Single-mode full $4 \times 4$ thermal block fidelity:
$F(\tilde\rho^{(p)} \oplus \mathbb{I}_2, \tilde\sigma^{(p)} \oplus \mathbb{I}_2) =
\sqrt{u^2 + v^2} + 2$. -/
theorem uhlmannFidelity_fromBlocks_exp_modeTracelessBlock_one (β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ : ℝ) :
    let ρp := exp ((-2 * β₁ : ℂ) • modeTracelessBlock (ε₁ * Real.cos ϑ₁) (ε₁ * Real.sin ϑ₁))
    let σp := exp ((-2 * β₂ : ℂ) • modeTracelessBlock (ε₂ * Real.cos ϑ₂) (ε₂ * Real.sin ϑ₂))
    uhlmannFidelity (Matrix.fromBlocks ρp 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (Matrix.fromBlocks σp 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Real.sqrt (modeFidelityU β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2 + modeFidelityV β₁ ε₁ ϑ₁ β₂ ε₂ ϑ₂ ^ 2) +
        2 := by
  intro ρp σp
  rw [uhlmannFidelity_fromBlocks_zero
      (posSemidef_exp_neg_two_mul_smul_modeTracelessBlock β₁ ε₁ ϑ₁) Matrix.PosSemidef.one
      (posSemidef_exp_neg_two_mul_smul_modeTracelessBlock β₂ ε₂ ϑ₂) Matrix.PosSemidef.one,
    uhlmannFidelity_exp_modeTracelessBlock, uhlmannFidelity_one_fin_two]

/-- Counterexample to the literal halved hyperbolic arguments: for identical single-mode thermal
states with $\beta = \epsilon = 1, \vartheta = 0$, the true fidelity equals $2\cosh 2$, whereas
`modeFidelityULiteral` and `modeFidelityVLiteral` give $2\cosh 1$. -/
theorem modeFidelityLiteral_sq_ne_uhlmannFidelity_sq :
    let ρp := exp ((-2 * (1 : ℝ) : ℂ) • modeTracelessBlock (1 * Real.cos 0) (1 * Real.sin 0))
    uhlmannFidelity ρp ρp ≠
      Real.sqrt (modeFidelityULiteral 1 1 0 1 1 0 ^ 2 + modeFidelityVLiteral 1 1 0 1 1 0 ^ 2) := by
  intro ρp heq
  rw [uhlmannFidelity_exp_modeTracelessBlock] at heq
  simp only [modeFidelityU_def, modeFidelityV_def, modeFidelityULiteral_def,
    modeFidelityVLiteral_def, mul_one, sub_self, zero_div, Real.cos_zero,
    Real.sin_zero, mul_zero, sq] at heq
  have h1 : Real.sqrt ((2 * Real.cosh (1 + 1)) * (2 * Real.cosh (1 + 1)) + 0) =
      2 * Real.cosh 2 := by
    rw [add_zero, Real.sqrt_mul_self (by positivity)]
    norm_num
  have h2 : Real.sqrt ((2 * Real.cosh ((1 + 1) / 2)) * (2 * Real.cosh ((1 + 1) / 2)) + 0) =
      2 * Real.cosh 1 := by
    rw [add_zero, Real.sqrt_mul_self (by positivity)]
    norm_num
  rw [h1, h2] at heq
  have h1gt : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr (by norm_num)
  have hcosh2 : Real.cosh 2 = Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 := by
    simpa using Real.cosh_two_mul (1 : ℝ)
  nlinarith [Real.cosh_sq_sub_sinh_sq 1]

end SingleModeThermal

end Papers.arxiv_2105_05055
