module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rahul Ghosh,
"Position-dependent mass Dirac equation and local Fermi velocity",
arXiv:2107.01668 (v2), https://arxiv.org/abs/2107.01668,
DOI: https://doi.org/10.1088/1751-8121/ac3ce0.
Original paper copyright (c) 2021 Rahul Ghosh, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# `(1+1)`-Dirac Equation with Localized Fermi Velocity and SUSY Transformation

This module formalizes Sections 2 and 3 of Rahul Ghosh, *Position-dependent mass Dirac equation
and local Fermi velocity* (`arXiv:2107.01668v2`, `main.tex`,
lines 91–171):

1. Pauli matrices $\sigma_x, \sigma_y, \sigma_z$ (Eq. (2.2)) and the constant-velocity
   `(1+1)`-Dirac Hamiltonian $H_D = v_f \sigma_x p_x + \sigma_y W(x) + \sigma_z m v_f^2 + V(x)$
   (Eq. (2.1), ``).
2. The localized Fermi-velocity `(1+1)`-Dirac Hamiltonian (Eqs. (3.1)–(3.2), ``,
   ``), its matrix representation, and formal self-adjointness (Hermiticity)
   with respect to the two-component spinor $L^2$ inner product on compact intervals.
3. Coupled first-order spinor equations (Eqs. (3.3)–(3.5)) and exact second-order component
   disentanglement for general position-dependent $D_\pm(x) = E \pm m(x) v_f(x)^2 - V(x)$
   (Eqs. (3.6)–(3.7)).
4. Mustafa's invariant $m(x) v_f(x)^2 = m_0 v_0^2$ with $V(x) = 0$, the uncoupled
   position-dependent mass Dirac equations (Eqs. (3.8)–(3.9), ``,
   ``), first-order intertwining operator factorizations, and converse spinor
   reconstruction.
5. The point canonical coordinate transformation $y(x) = \int^x dz / v_f(z) + c$ and wavefunction
   transformation $\psi_\pm(x) = v_f(x)^{-1/2} \Phi_\pm(y(x))$ mapping Eqs. (3.8)–(3.9) into the
   extended supersymmetric partner Schrödinger equations (Eqs. (3.10)–(3.12), ``).
-/

public section

namespace Papers.arxiv_2107_01668

noncomputable section

open Complex Matrix MeasureTheory

/-! ### Section 2: Spinors, Pauli Matrices, and Constant-Velocity `(1+1)`-Dirac Operator -/

/-- A two-component complex Dirac spinor $(\psi_+, \psi_-)^T \in \mathbb{C}^2$. -/
abbrev Spinor : Type := Fin 2 → ℂ

/-- Pointwise Hermitian inner product
$\langle u, v \rangle = \overline{u_0} v_0 + \overline{u_1} v_1$ on two-component spinors. -/
def spinorInner (u v : Spinor) : ℂ :=
  starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1

@[simp]
theorem spinorInner_apply (u v : Spinor) :
    spinorInner u v = starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1 := by
  rfl

theorem spinorInner_zero_left (v : Spinor) : spinorInner 0 v = 0 := by
  simp [spinorInner]

theorem spinorInner_zero_right (u : Spinor) : spinorInner u 0 = 0 := by
  simp [spinorInner]

/-- Pauli matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
(`main.tex`, Eq. (2.2)). -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli matrix $\sigma_y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$
(`main.tex`, Eq. (2.2)). -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix $\sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$
(`main.tex`, Eq. (2.2)). -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

theorem pauliX_def : pauliX = !![0, 1; 1, 0] := by rfl
theorem pauliY_def : pauliY = !![0, -Complex.I; Complex.I, 0] := by rfl
theorem pauliZ_def : pauliZ = !![1, 0; 0, -1] := by rfl

@[simp]
theorem pauliX_mulVec (v : Spinor) : pauliX.mulVec v = ![v 1, v 0] := by
  ext i
  fin_cases i
  · simp [pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem pauliY_mulVec (v : Spinor) :
    pauliY.mulVec v = ![-Complex.I * v 1, Complex.I * v 0] := by
  ext i
  fin_cases i
  · simp [pauliY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [pauliY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem pauliZ_mulVec (v : Spinor) : pauliZ.mulVec v = ![v 0, -v 1] := by
  ext i
  fin_cases i
  · simp [pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- All three Pauli matrices in Eq. (2.2) are Hermitian ($A^\dagger = A$) and
involutive ($A^2 = I$). -/
theorem pauli_hermitian_and_involutive :
    pauliX.conjTranspose = pauliX ∧
      pauliY.conjTranspose = pauliY ∧
      pauliZ.conjTranspose = pauliZ ∧
      pauliX * pauliX = 1 ∧
      pauliY * pauliY = 1 ∧
      pauliZ * pauliZ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliX, conjTranspose]
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliY, conjTranspose]
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliZ, conjTranspose]
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliX]
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliY]
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliZ]

/-- Standard Pauli anticommutation and commutation relations used in spinor disentanglement. -/
theorem pauli_anticomm_and_comm :
    pauliX * pauliY + pauliY * pauliX = 0 ∧
      pauliY * pauliZ + pauliZ * pauliY = 0 ∧
      pauliZ * pauliX + pauliX * pauliZ = 0 ∧
      pauliX * pauliY - pauliY * pauliX = (2 * Complex.I) • pauliZ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliX, pauliY]
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliY, pauliZ]
  · ext i j; fin_cases i
    all_goals fin_cases j; all_goals simp [pauliZ, pauliX]
  · ext i j
    fin_cases i
    · fin_cases j
      · simp [pauliX, pauliY, pauliZ]
        ring
      · simp [pauliX, pauliY, pauliZ]
    · fin_cases j
      · simp [pauliX, pauliY, pauliZ]
      · simp [pauliX, pauliY, pauliZ]
        ring

/-- One-dimensional quantum momentum operator $p_x f(x) = -i\hbar f'(x)$ on scalar wavefunctions. -/
def momentumScalarOp (hbar : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(Complex.I * (hbar : ℂ)) * deriv f x

@[simp]
theorem momentumScalarOp_apply (hbar : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    momentumScalarOp hbar f x = -(Complex.I * (hbar : ℂ)) * deriv f x := by
  rfl

/-- Componentwise momentum operator $p_x \psi(x) = -i\hbar \psi'(x)$ on spinor wavefunctions. -/
def momentumSpinorOp (hbar : ℝ) (ψ : ℝ → Spinor) (x : ℝ) : Spinor :=
  fun j => momentumScalarOp hbar (fun z => ψ z j) x

/-- Constant-velocity `(1+1)`-Dirac Hamiltonian
$H_D = v_f \sigma_x p_x + \sigma_y W(x) + \sigma_z m v_f^2 + \mathds{1} V(x)$
(`main.tex`, Eq. (2.1), ``). -/
def constVelocityDiracOp (hbar vf m : ℝ) (V W : ℝ → ℝ) (ψ : ℝ → Spinor) (x : ℝ) : Spinor :=
  (vf : ℂ) • pauliX.mulVec (momentumSpinorOp hbar ψ x) +
    (W x : ℂ) • pauliY.mulVec (ψ x) +
    ((m * vf ^ 2 : ℝ) : ℂ) • pauliZ.mulVec (ψ x) +
    (V x : ℂ) • ψ x

theorem constVelocityDiracOp_components (hbar vf m : ℝ) (V W : ℝ → ℝ)
    (ψ : ℝ → Spinor) (x : ℝ) :
    constVelocityDiracOp hbar vf m V W ψ x 0 =
        ((m * vf ^ 2 + V x : ℝ) : ℂ) * ψ x 0 +
          (-(Complex.I * (hbar : ℂ)) * (vf : ℂ) * deriv (fun z => ψ z 1) x -
            Complex.I * (W x : ℂ) * ψ x 1) ∧
      constVelocityDiracOp hbar vf m V W ψ x 1 =
        (-(Complex.I * (hbar : ℂ)) * (vf : ℂ) * deriv (fun z => ψ z 0) x +
            Complex.I * (W x : ℂ) * ψ x 0) +
          ((-m * vf ^ 2 + V x : ℝ) : ℂ) * ψ x 1 := by
  constructor
  · simp only [constVelocityDiracOp, Pi.add_apply, Pi.smul_apply, pauliX_mulVec, pauliY_mulVec,
      pauliZ_mulVec, Matrix.cons_val_zero, momentumSpinorOp, momentumScalarOp_apply, smul_eq_mul]
    push_cast
    ring
  · simp only [constVelocityDiracOp, Pi.add_apply, Pi.smul_apply, pauliX_mulVec, pauliY_mulVec,
      pauliZ_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero, momentumSpinorOp,
      momentumScalarOp_apply, smul_eq_mul]
    push_cast
    ring

/-! ### Section 3: Localized Fermi Velocity Hamiltonian and Hermiticity -/

/-- Symmetrically ordered localized Fermi-velocity momentum operator
$\sqrt{v_f(x)}\, p_x (\sqrt{v_f}\, f)(x) = -i\hbar \sqrt{v_f(x)} \frac{d}{dx}(\sqrt{v_f(x)} f(x))$
appearing in `main.tex`, Eqs. (3.1)–(3.2). -/
def modulatedMomentumOp (hbar : ℝ) (vf : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(Complex.I * (hbar : ℂ)) * (Real.sqrt (vf x) : ℂ) *
    deriv (fun z => (Real.sqrt (vf z) : ℂ) * f z) x

@[simp]
theorem modulatedMomentumOp_apply (hbar : ℝ) (vf : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    modulatedMomentumOp hbar vf f x =
      -(Complex.I * (hbar : ℂ)) * (Real.sqrt (vf x) : ℂ) *
        deriv (fun z => (Real.sqrt (vf z) : ℂ) * f z) x := by
  rfl

/-- Componentwise modulated momentum operator $\sqrt{v_f(x)} p_x \sqrt{v_f(x)}$ on spinors. -/
def modulatedMomentumSpinorOp (hbar : ℝ) (vf : ℝ → ℝ) (ψ : ℝ → Spinor) (x : ℝ) : Spinor :=
  fun j => modulatedMomentumOp hbar vf (fun z => ψ z j) x

/-- Modulated `(1+1)`-Dirac Hamiltonian without electrostatic potential ($V = 0$):
$H_D = \sqrt{v_f(x)} \sigma_x p_x \sqrt{v_f(x)} + \sigma_y W(x) + \sigma_z m(x) v_f(x)^2$
(`main.tex`, Eq. (3.1), ``). -/
def diracHamiltonianV0Op (hbar : ℝ) (vf m W : ℝ → ℝ) (ψ : ℝ → Spinor) (x : ℝ) : Spinor :=
  pauliX.mulVec (modulatedMomentumSpinorOp hbar vf ψ x) +
    (W x : ℂ) • pauliY.mulVec (ψ x) +
    ((m x * vf x ^ 2 : ℝ) : ℂ) • pauliZ.mulVec (ψ x)

/-- Full modulated `(1+1)`-Dirac Hamiltonian including electrostatic potential $V(x)$:
$H_D = \sqrt{v_f(x)} \sigma_x p_x \sqrt{v_f(x)} + \sigma_y W(x) + \sigma_z m(x) v_f(x)^2 + V(x)$
(`main.tex`, Eq. (3.2), ``). -/
def diracHamiltonianOp (hbar : ℝ) (vf m V W : ℝ → ℝ) (ψ : ℝ → Spinor) (x : ℝ) : Spinor :=
  diracHamiltonianV0Op hbar vf m W ψ x + (V x : ℂ) • ψ x

theorem diracHamiltonianOp_zero_potential (hbar : ℝ) (vf m W : ℝ → ℝ)
    (ψ : ℝ → Spinor) (x : ℝ) :
    diracHamiltonianOp hbar vf m (fun _ => 0) W ψ x = diracHamiltonianV0Op hbar vf m W ψ x := by
  simp [diracHamiltonianOp]

/-- Exact matrix-component representation of $H_D$ matching `main.tex`, Eq. (3.2)
(``). -/
theorem diracHamiltonianOp_matrix_components (hbar : ℝ) (vf m V W : ℝ → ℝ)
    (ψ : ℝ → Spinor) (x : ℝ) :
    diracHamiltonianOp hbar vf m V W ψ x 0 =
        ((m x * vf x ^ 2 + V x : ℝ) : ℂ) * ψ x 0 +
          (modulatedMomentumOp hbar vf (fun z => ψ z 1) x - Complex.I * (W x : ℂ) * ψ x 1) ∧
      diracHamiltonianOp hbar vf m V W ψ x 1 =
        (modulatedMomentumOp hbar vf (fun z => ψ z 0) x + Complex.I * (W x : ℂ) * ψ x 0) +
          ((-m x * vf x ^ 2 + V x : ℝ) : ℂ) * ψ x 1 := by
  constructor
  · simp only [diracHamiltonianOp, diracHamiltonianV0Op, Pi.add_apply, Pi.smul_apply,
      pauliX_mulVec, pauliY_mulVec, pauliZ_mulVec, Matrix.cons_val_zero,
      modulatedMomentumSpinorOp, smul_eq_mul]
    push_cast
    ring
  · simp only [diracHamiltonianOp, diracHamiltonianV0Op, Pi.add_apply, Pi.smul_apply,
      pauliX_mulVec, pauliY_mulVec, pauliZ_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero,
      modulatedMomentumSpinorOp, smul_eq_mul]
    push_cast
    ring

/-- When $v_f(x) = v_0 \ge 0$ and $m(x) = m_0$ are constant, the modulated Dirac Hamiltonian
(Eq. (3.2)) reduces identically to the constant-velocity Dirac Hamiltonian (Eq. (2.1)). -/
theorem diracHamiltonianOp_const_eq (hbar v₀ m₀ : ℝ) (hv₀ : 0 ≤ v₀) (V W : ℝ → ℝ)
    (ψ : ℝ → Spinor) (x : ℝ) :
    diracHamiltonianOp hbar (fun _ => v₀) (fun _ => m₀) V W ψ x =
      constVelocityDiracOp hbar v₀ m₀ V W ψ x := by
  have hmod : ∀ j : Fin 2,
      modulatedMomentumOp hbar (fun _ => v₀) (fun z => ψ z j) x =
        (v₀ : ℂ) * momentumScalarOp hbar (fun z => ψ z j) x := by
    intro j
    simp only [modulatedMomentumOp_apply, momentumScalarOp_apply, deriv_const_mul_field']
    have hsq : (Real.sqrt v₀ : ℂ) * (Real.sqrt v₀ : ℂ) = (v₀ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hv₀
    calc
      -(Complex.I * (hbar : ℂ)) * (Real.sqrt v₀ : ℂ) *
          ((Real.sqrt v₀ : ℂ) * deriv (fun z => ψ z j) x)
        = -(Complex.I * (hbar : ℂ)) * ((Real.sqrt v₀ : ℂ) * (Real.sqrt v₀ : ℂ)) *
            deriv (fun z => ψ z j) x := by ring
      _ = (v₀ : ℂ) * (-(Complex.I * (hbar : ℂ)) * deriv (fun z => ψ z j) x) := by
            rw [hsq]; ring
  ext j
  rcases diracHamiltonianOp_matrix_components hbar (fun _ => v₀) (fun _ => m₀) V W ψ x with
    ⟨hd0, hd1⟩
  rcases constVelocityDiracOp_components hbar v₀ m₀ V W ψ x with ⟨hc0, hc1⟩
  fin_cases j
  · change diracHamiltonianOp hbar (fun _ => v₀) (fun _ => m₀) V W ψ x 0 =
      constVelocityDiracOp hbar v₀ m₀ V W ψ x 0
    rw [hd0, hc0, hmod 1]
    simp only [momentumScalarOp_apply]
    ring
  · change diracHamiltonianOp hbar (fun _ => v₀) (fun _ => m₀) V W ψ x 1 =
      constVelocityDiracOp hbar v₀ m₀ V W ψ x 1
    rw [hd1, hc1, hmod 0]
    simp only [momentumScalarOp_apply]
    ring

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => (g z : ℂ)) (g' : ℂ) x := by
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg

/-- Product-rule expansion
$\sqrt{v_f(x)} \partial_x (\sqrt{v_f(x)} f(x)) = v_f(x) f'(x) + \frac{1}{2} v_f'(x) f(x)$
for positive differentiable Fermi velocity $v_f(x) > 0$. -/
theorem sqrt_mul_deriv_sqrt_mul {vf : ℝ → ℝ} {f : ℝ → ℂ} {x : ℝ}
    (hvf_pos : 0 < vf x) (hvf : DifferentiableAt ℝ vf x) (hf : DifferentiableAt ℝ f x) :
    (Real.sqrt (vf x) : ℂ) * deriv (fun z => (Real.sqrt (vf z) : ℂ) * f z) x =
      (vf x : ℂ) * deriv f x + ((1 / 2 * deriv vf x : ℝ) : ℂ) * f x := by
  have hsqrt_real : HasDerivAt (fun z => Real.sqrt (vf z))
      (deriv vf x / (2 * Real.sqrt (vf x))) x :=
    hvf.hasDerivAt.sqrt hvf_pos.ne'
  have hsqrt_c : HasDerivAt (fun z => (Real.sqrt (vf z) : ℂ))
      (((deriv vf x / (2 * Real.sqrt (vf x)) : ℝ) : ℂ)) x :=
    hasDerivAt_ofReal_comp hsqrt_real
  have hprod : HasDerivAt (fun z => (Real.sqrt (vf z) : ℂ) * f z)
      ((((deriv vf x / (2 * Real.sqrt (vf x)) : ℝ) : ℂ) * f x +
        (Real.sqrt (vf x) : ℂ) * deriv f x)) x :=
    hsqrt_c.mul hf.hasDerivAt
  rw [hprod.deriv]
  have hsq_ne : (Real.sqrt (vf x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hvf_pos).ne'
  have hsq_pow : (Real.sqrt (vf x) : ℂ) ^ 2 = (vf x : ℂ) := by
    exact_mod_cast Real.sq_sqrt hvf_pos.le
  push_cast
  field_simp [hsq_ne]
  linear_combination (2 * deriv f x) * hsq_pow

/-- Expanded first-order form of `modulatedMomentumOp` when $v_f(x) > 0$. -/
theorem modulatedMomentumOp_expanded {hbar : ℝ} {vf : ℝ → ℝ} {f : ℝ → ℂ} {x : ℝ}
    (hvf_pos : 0 < vf x) (hvf : DifferentiableAt ℝ vf x) (hf : DifferentiableAt ℝ f x) :
    modulatedMomentumOp hbar vf f x =
      -(Complex.I * (hbar : ℂ)) *
        ((vf x : ℂ) * deriv f x + ((1 / 2 * deriv vf x : ℝ) : ℂ) * f x) := by
  rw [modulatedMomentumOp_apply, mul_assoc, sqrt_mul_deriv_sqrt_mul hvf_pos hvf hf]

/-- Formal self-adjointness (Hermiticity) of the modulated momentum operator
$\sqrt{v_f(x)} p_x \sqrt{v_f(x)}$ on $[a, b]$ under vanishing endpoint conditions. -/
theorem modulatedMomentumOp_hermitian_on_interval (hbar a b : ℝ) (vf : ℝ → ℝ) (f g : ℝ → ℂ)
    (hvf_pos : ∀ x, 0 < vf x) (hvf : ContDiff ℝ 1 vf)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hbc : (f a = 0 ∧ f b = 0) ∨ (g a = 0 ∧ g b = 0)) :
    ∫ x in a..b, starRingEnd ℂ (f x) * modulatedMomentumOp hbar vf g x =
      ∫ x in a..b, starRingEnd ℂ (modulatedMomentumOp hbar vf f x) * g x := by
  let F : ℝ → ℂ := fun x => (Real.sqrt (vf x) : ℂ) * f x
  let G : ℝ → ℂ := fun x => (Real.sqrt (vf x) : ℂ) * g x
  have hsqrt_diff : ∀ x, DifferentiableAt ℝ (fun z => Real.sqrt (vf z)) x := fun x =>
    ((hvf.differentiable one_ne_zero x).hasDerivAt.sqrt (hvf_pos x).ne').differentiableAt
  have hsqrt_cont : Continuous (fun z => (Real.sqrt (vf z) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hvf.continuous)
  have hF_deriv : ∀ x, HasDerivAt F (deriv F x) x := by
    intro x
    have hc : DifferentiableAt ℝ (fun z => (Real.sqrt (vf z) : ℂ)) x :=
      (hasDerivAt_ofReal_comp (hsqrt_diff x).hasDerivAt).differentiableAt
    exact (hc.mul (hf.differentiable one_ne_zero x)).hasDerivAt
  have hG_deriv : ∀ x, HasDerivAt G (deriv G x) x := by
    intro x
    have hc : DifferentiableAt ℝ (fun z => (Real.sqrt (vf z) : ℂ)) x :=
      (hasDerivAt_ofReal_comp (hsqrt_diff x).hasDerivAt).differentiableAt
    exact (hc.mul (hg.differentiable one_ne_zero x)).hasDerivAt
  have hstarF_deriv : ∀ x, HasDerivAt (fun z => starRingEnd ℂ (F z))
      (starRingEnd ℂ (deriv F x)) x := by
    intro x
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hF_deriv x)
  have hderiv_v : Continuous (deriv vf) := hvf.continuous_deriv_one
  have hF'_cont : Continuous (deriv F) := by
    have h_eq : deriv F = fun x =>
        (((deriv vf x / (2 * Real.sqrt (vf x)) : ℝ) : ℂ) * f x +
          (Real.sqrt (vf x) : ℂ) * deriv f x) := by
      ext x
      have hprod : HasDerivAt F
          (((deriv vf x / (2 * Real.sqrt (vf x)) : ℝ) : ℂ) * f x +
            (Real.sqrt (vf x) : ℂ) * deriv f x) x :=
        (hasDerivAt_ofReal_comp ((hvf.differentiable one_ne_zero x).hasDerivAt.sqrt
          (hvf_pos x).ne')).mul (hf.differentiable one_ne_zero x).hasDerivAt
      exact hprod.deriv
    rw [h_eq]
    have hdenom_ne : ∀ x, 2 * Real.sqrt (vf x) ≠ 0 :=
      fun x => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hvf_pos x)).ne'
    have h1 : Continuous (fun x => ((deriv vf x / (2 * Real.sqrt (vf x)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (hderiv_v.div (continuous_const.mul (Real.continuous_sqrt.comp hvf.continuous)) hdenom_ne)
    exact (h1.mul hf.continuous).add (hsqrt_cont.mul hf.continuous_deriv_one)
  have hG'_cont : Continuous (deriv G) := by
    have h_eq : deriv G = fun x =>
        (((deriv vf x / (2 * Real.sqrt (vf x)) : ℝ) : ℂ) * g x +
          (Real.sqrt (vf x) : ℂ) * deriv g x) := by
      ext x
      have hprod : HasDerivAt G
          (((deriv vf x / (2 * Real.sqrt (vf x)) : ℝ) : ℂ) * g x +
            (Real.sqrt (vf x) : ℂ) * deriv g x) x :=
        (hasDerivAt_ofReal_comp ((hvf.differentiable one_ne_zero x).hasDerivAt.sqrt
          (hvf_pos x).ne')).mul (hg.differentiable one_ne_zero x).hasDerivAt
      exact hprod.deriv
    rw [h_eq]
    have hdenom_ne : ∀ x, 2 * Real.sqrt (vf x) ≠ 0 :=
      fun x => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hvf_pos x)).ne'
    have h1 : Continuous (fun x => ((deriv vf x / (2 * Real.sqrt (vf x)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (hderiv_v.div (continuous_const.mul (Real.continuous_sqrt.comp hvf.continuous)) hdenom_ne)
    exact (h1.mul hg.continuous).add (hsqrt_cont.mul hg.continuous_deriv_one)
  have hconjF'_int : IntervalIntegrable (fun x => starRingEnd ℂ (deriv F x)) volume a b :=
    (Complex.continuous_conj.comp hF'_cont).intervalIntegrable a b
  have hG'_int : IntervalIntegrable (deriv G) volume a b := hG'_cont.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hstarF_deriv x) (fun x _ => hG_deriv x) hconjF'_int hG'_int
  have hbdry : starRingEnd ℂ (F b) * G b - starRingEnd ℂ (F a) * G a = 0 := by
    rcases hbc with ⟨hfa, hfb⟩ | ⟨hga, hgb⟩
    · simp [F, hfa, hfb]
    · simp [G, hga, hgb]
  rw [hbdry, zero_sub] at hibp
  have hlhs : (fun x => starRingEnd ℂ (f x) * modulatedMomentumOp hbar vf g x) =
      fun x => -(Complex.I * (hbar : ℂ)) * (starRingEnd ℂ (F x) * deriv G x) := by
    ext x
    simp only [modulatedMomentumOp_apply, F, G, map_mul, Complex.conj_ofReal]
    ring
  have hrhs : (fun x => starRingEnd ℂ (modulatedMomentumOp hbar vf f x) * g x) =
      fun x => (Complex.I * (hbar : ℂ)) * (starRingEnd ℂ (deriv F x) * G x) := by
    ext x
    simp only [modulatedMomentumOp_apply, F, G, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  rw [hlhs, hrhs, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp]
  ring

/-- Formal self-adjointness (Hermiticity) of the full modulated `(1+1)`-Dirac Hamiltonian $H_D$
(Eq. (3.2)) on $[a, b]$ under vanishing spinor boundary conditions. -/
theorem diracHamiltonianOp_hermitian_on_interval (hbar a b : ℝ) (vf m V W : ℝ → ℝ)
    (φ ψ : ℝ → Spinor)
    (hvf_pos : ∀ x, 0 < vf x) (hvf : ContDiff ℝ 1 vf)
    (hm : Continuous m) (hV : Continuous V) (hW : Continuous W)
    (hφ0 : ContDiff ℝ 1 (fun x => φ x 0)) (hφ1 : ContDiff ℝ 1 (fun x => φ x 1))
    (hψ0 : ContDiff ℝ 1 (fun x => ψ x 0)) (hψ1 : ContDiff ℝ 1 (fun x => ψ x 1))
    (hbc : (φ a = 0 ∧ φ b = 0) ∨ (ψ a = 0 ∧ ψ b = 0)) :
    ∫ x in a..b, spinorInner (φ x) (diracHamiltonianOp hbar vf m V W ψ x) =
      ∫ x in a..b, spinorInner (diracHamiltonianOp hbar vf m V W φ x) (ψ x) := by
  have hbc01 : ((φ a 0 = 0 ∧ φ b 0 = 0) ∨ (ψ a 1 = 0 ∧ ψ b 1 = 0)) ∧
      ((φ a 1 = 0 ∧ φ b 1 = 0) ∨ (ψ a 0 = 0 ∧ ψ b 0 = 0)) := by
    rcases hbc with ⟨hφa, hφb⟩ | ⟨hψa, hψb⟩
    · exact ⟨Or.inl ⟨congr_fun hφa 0, congr_fun hφb 0⟩,
        Or.inl ⟨congr_fun hφa 1, congr_fun hφb 1⟩⟩
    · exact ⟨Or.inr ⟨congr_fun hψa 1, congr_fun hψb 1⟩,
        Or.inr ⟨congr_fun hψa 0, congr_fun hψb 0⟩⟩
  have hm01 := modulatedMomentumOp_hermitian_on_interval hbar a b vf
    (fun x => φ x 0) (fun x => ψ x 1) hvf_pos hvf hφ0 hψ1 hbc01.1
  have hm10 := modulatedMomentumOp_hermitian_on_interval hbar a b vf
    (fun x => φ x 1) (fun x => ψ x 0) hvf_pos hvf hφ1 hψ0 hbc01.2
  have hmod_cont : ∀ (g : ℝ → ℂ), ContDiff ℝ 1 g →
      Continuous (fun x => modulatedMomentumOp hbar vf g x) := by
    intro g hg
    have h_eq : (fun x => modulatedMomentumOp hbar vf g x) = fun x =>
        -(Complex.I * (hbar : ℂ)) *
          ((vf x : ℂ) * deriv g x + ((1 / 2 * deriv vf x : ℝ) : ℂ) * g x) := by
      ext x
      exact modulatedMomentumOp_expanded (hvf_pos x) (hvf.differentiable one_ne_zero x)
        (hg.differentiable one_ne_zero x)
    rw [h_eq]
    refine continuous_const.mul ?_
    refine ((Complex.continuous_ofReal.comp hvf.continuous).mul hg.continuous_deriv_one).add ?_
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul hvf.continuous_deriv_one)).mul hg.continuous
  let p01 : ℝ → ℂ := fun x =>
    starRingEnd ℂ (φ x 0) * modulatedMomentumOp hbar vf (fun z => ψ z 1) x
  let p10 : ℝ → ℂ := fun x =>
    starRingEnd ℂ (φ x 1) * modulatedMomentumOp hbar vf (fun z => ψ z 0) x
  let q01 : ℝ → ℂ := fun x =>
    starRingEnd ℂ (modulatedMomentumOp hbar vf (fun z => φ z 0) x) * ψ x 1
  let q10 : ℝ → ℂ := fun x =>
    starRingEnd ℂ (modulatedMomentumOp hbar vf (fun z => φ z 1) x) * ψ x 0
  let algTerm : ℝ → ℂ := fun x =>
    ((m x * vf x ^ 2 + V x : ℝ) : ℂ) * (starRingEnd ℂ (φ x 0) * ψ x 0) +
      ((-m x * vf x ^ 2 + V x : ℝ) : ℂ) * (starRingEnd ℂ (φ x 1) * ψ x 1) +
      Complex.I * (W x : ℂ) *
        (starRingEnd ℂ (φ x 1) * ψ x 0 - starRingEnd ℂ (φ x 0) * ψ x 1)
  have hlhs_eq : (fun x => spinorInner (φ x) (diracHamiltonianOp hbar vf m V W ψ x)) =
      fun x => (p01 x + p10 x) + algTerm x := by
    ext x
    rcases diracHamiltonianOp_matrix_components hbar vf m V W ψ x with ⟨h0, h1⟩
    simp only [spinorInner_apply, h0, h1, p01, p10, algTerm]
    ring
  have hrhs_eq : (fun x => spinorInner (diracHamiltonianOp hbar vf m V W φ x) (ψ x)) =
      fun x => (q10 x + q01 x) + algTerm x := by
    ext x
    rcases diracHamiltonianOp_matrix_components hbar vf m V W φ x with ⟨h0, h1⟩
    simp only [spinorInner_apply, h0, h1, q01, q10, algTerm, map_add, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hp01_int : IntervalIntegrable p01 volume a b :=
    ((Complex.continuous_conj.comp hφ0.continuous).mul
      (hmod_cont _ hψ1)).intervalIntegrable a b
  have hp10_int : IntervalIntegrable p10 volume a b :=
    ((Complex.continuous_conj.comp hφ1.continuous).mul
      (hmod_cont _ hψ0)).intervalIntegrable a b
  have hq01_int : IntervalIntegrable q01 volume a b :=
    ((Complex.continuous_conj.comp (hmod_cont _ hφ0)).mul
      hψ1.continuous).intervalIntegrable a b
  have hq10_int : IntervalIntegrable q10 volume a b :=
    ((Complex.continuous_conj.comp (hmod_cont _ hφ1)).mul
      hψ0.continuous).intervalIntegrable a b
  have halg_cont : Continuous algTerm := by
    have hm1 : Continuous (fun x => ((m x * vf x ^ 2 + V x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hm.mul (hvf.continuous.pow 2)).add hV)
    have hm2 : Continuous (fun x => ((-m x * vf x ^ 2 + V x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (((hm.neg).mul (hvf.continuous.pow 2)).add hV)
    have hw : Continuous (fun x => Complex.I * (W x : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hW)
    refine ((hm1.mul ((Complex.continuous_conj.comp hφ0.continuous).mul hψ0.continuous)).add
      (hm2.mul ((Complex.continuous_conj.comp hφ1.continuous).mul hψ1.continuous))).add ?_
    exact hw.mul (((Complex.continuous_conj.comp hφ1.continuous).mul hψ0.continuous).sub
      ((Complex.continuous_conj.comp hφ0.continuous).mul hψ1.continuous))
  have halg_int : IntervalIntegrable algTerm volume a b := halg_cont.intervalIntegrable a b
  rw [hlhs_eq, hrhs_eq,
    intervalIntegral.integral_add (hp01_int.add hp10_int) halg_int,
    intervalIntegral.integral_add (hq10_int.add hq01_int) halg_int,
    intervalIntegral.integral_add hp01_int hp10_int,
    intervalIntegral.integral_add hq10_int hq01_int]
  change (∫ x in a..b, p01 x) + (∫ x in a..b, p10 x) + ∫ x in a..b, algTerm x =
    (∫ x in a..b, q10 x) + (∫ x in a..b, q01 x) + ∫ x in a..b, algTerm x
  rw [hm01, hm10]
  ring

/-! ### Section 3: Coupled Spinor System and Component Disentanglement (Eqs. (3.3)–(3.7)) -/

/-- Shifted energy factor $D_+(x) = E + m(x) v_f(x)^2 - V(x)$ (`main.tex`, line 134). -/
def diracShiftedPlus (E : ℝ) (m vf V : ℝ → ℝ) (x : ℝ) : ℝ :=
  E + m x * vf x ^ 2 - V x

/-- Shifted energy factor $D_-(x) = E - m(x) v_f(x)^2 - V(x)$ (`main.tex`, line 134). -/
def diracShiftedMinus (E : ℝ) (m vf V : ℝ → ℝ) (x : ℝ) : ℝ :=
  E - m x * vf x ^ 2 - V x

@[simp]
theorem diracShiftedPlus_apply (E : ℝ) (m vf V : ℝ → ℝ) (x : ℝ) :
    diracShiftedPlus E m vf V x = E + m x * vf x ^ 2 - V x := by rfl

@[simp]
theorem diracShiftedMinus_apply (E : ℝ) (m vf V : ℝ → ℝ) (x : ℝ) :
    diracShiftedMinus E m vf V x = E - m x * vf x ^ 2 - V x := by rfl

/-- First-order intertwining operator $\mathcal{A}_+ = -i \sqrt{v_f} \partial_x \sqrt{v_f} + i W$
in natural units $\hbar = 1$ (`main.tex`, Eq. (3.5), line 132). -/
def intertwiningPlus (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  modulatedMomentumOp 1 vf f x + Complex.I * (W x : ℂ) * f x

/-- First-order intertwining operator $\mathcal{A}_- = -i \sqrt{v_f} \partial_x \sqrt{v_f} - i W$
in natural units $\hbar = 1$ (`main.tex`, Eq. (3.4), line 131). -/
def intertwiningMinus (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  modulatedMomentumOp 1 vf f x - Complex.I * (W x : ℂ) * f x

@[simp]
theorem intertwiningPlus_apply (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    intertwiningPlus vf W f x = modulatedMomentumOp 1 vf f x + Complex.I * (W x : ℂ) * f x := by
  rfl

@[simp]
theorem intertwiningMinus_apply (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    intertwiningMinus vf W f x = modulatedMomentumOp 1 vf f x - Complex.I * (W x : ℂ) * f x := by
  rfl

/-- Stationary `(1+1)`-Dirac spinor eigenvalue equation $H_D \psi(x) = E \psi(x)$ in natural
units $\hbar = 1$ (`main.tex`, Eq. (3.3), lines 124–126). -/
def IsDiracEigenstate (vf m V W : ℝ → ℝ) (E : ℝ) (ψ : ℝ → Spinor) : Prop :=
  ∀ x, diracHamiltonianOp 1 vf m V W ψ x = (E : ℂ) • ψ x

theorem isDiracEigenstate_def (vf m V W : ℝ → ℝ) (E : ℝ) (ψ : ℝ → Spinor) :
    IsDiracEigenstate vf m V W E ψ ↔
      ∀ x, diracHamiltonianOp 1 vf m V W ψ x = (E : ℂ) • ψ x := by
  rfl

/-- Equivalence between the matrix `(1+1)`-Dirac eigenvalue equation (Eq. (3.3)) and the coupled
first-order spinor system (Eqs. (3.4)–(3.5)) in natural units $\hbar = 1$. -/
theorem isDiracEigenstate_iff_coupledSystem (vf m V W : ℝ → ℝ) (E : ℝ) (ψ : ℝ → Spinor) :
    IsDiracEigenstate vf m V W E ψ ↔
      (∀ x, intertwiningMinus vf W (fun z => ψ z 1) x =
          (diracShiftedMinus E m vf V x : ℂ) * ψ x 0) ∧
        (∀ x, intertwiningPlus vf W (fun z => ψ z 0) x =
          (diracShiftedPlus E m vf V x : ℂ) * ψ x 1) := by
  constructor
  · intro h
    constructor
    · intro x
      have hx0 := congr_fun (h x) 0
      rcases diracHamiltonianOp_matrix_components 1 vf m V W ψ x with ⟨hd0, _⟩
      rw [hd0, Pi.smul_apply, smul_eq_mul] at hx0
      simp only [intertwiningMinus_apply, diracShiftedMinus_apply]
      push_cast at hx0 ⊢
      linear_combination hx0
    · intro x
      have hx1 := congr_fun (h x) 1
      rcases diracHamiltonianOp_matrix_components 1 vf m V W ψ x with ⟨_, hd1⟩
      rw [hd1, Pi.smul_apply, smul_eq_mul] at hx1
      simp only [intertwiningPlus_apply, diracShiftedPlus_apply]
      push_cast at hx1 ⊢
      linear_combination hx1
  · rintro ⟨hm, hp⟩ x
    ext j
    rcases diracHamiltonianOp_matrix_components 1 vf m V W ψ x with ⟨hd0, hd1⟩
    fin_cases j
    · change diracHamiltonianOp 1 vf m V W ψ x 0 = (E : ℂ) * ψ x 0
      have hm_x := hm x
      simp only [intertwiningMinus_apply, diracShiftedMinus_apply] at hm_x
      rw [hd0]
      push_cast at hm_x ⊢
      linear_combination hm_x
    · change diracHamiltonianOp 1 vf m V W ψ x 1 = (E : ℂ) * ψ x 1
      have hp_x := hp x
      simp only [intertwiningPlus_apply, diracShiftedPlus_apply] at hp_x
      rw [hd1]
      push_cast at hp_x ⊢
      linear_combination hp_x

/-- Exact general variable-$D_+$ disentanglement of the upper spinor component $\psi_+$
(`main.tex`, Eq. (3.6), lines 137–138). -/
theorem upperComponent_disentangled_general (vf W Dp Dm : ℝ → ℝ) (ψp ψm : ℝ → ℂ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hDp_ne : ∀ z, Dp z ≠ 0)
    (hvf2 : ContDiff ℝ 2 vf) (hW1 : ContDiff ℝ 1 W) (hDp1 : ContDiff ℝ 1 Dp)
    (hψp2 : ContDiff ℝ 2 ψp)
    (hc1 : intertwiningMinus vf W ψm x = (Dm x : ℂ) * ψp x)
    (hc2 : ∀ z, intertwiningPlus vf W ψp z = (Dp z : ℂ) * ψm z) :
    -((vf x ^ 2 / Dp x : ℝ) : ℂ) * deriv (deriv ψp) x -
        ((deriv (fun z => vf z ^ 2 / Dp z) x : ℝ) : ℂ) * deriv ψp x +
        (((1 / Dp x * (W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x) +
            vf x * deriv (fun z => W z / Dp z) x -
            1 / 2 * vf x * deriv vf x * deriv (fun z => 1 / Dp z) x : ℝ)) : ℂ) * ψp x =
      (Dm x : ℂ) * ψp x := by
  have hvf_d1 : Differentiable ℝ vf := hvf2.differentiable two_ne_zero
  have hvf'_d1 : Differentiable ℝ (deriv vf) := hvf2.differentiable_deriv_two
  have hW_d1 : Differentiable ℝ W := hW1.differentiable one_ne_zero
  have hDp_d1 : Differentiable ℝ Dp := hDp1.differentiable one_ne_zero
  have hψp_d1 : Differentiable ℝ ψp := hψp2.differentiable two_ne_zero
  have hψp'_d1 : Differentiable ℝ (deriv ψp) := hψp2.differentiable_deriv_two
  have hψm_eq : ψm = fun z =>
      (-Complex.I / (Dp z : ℂ)) *
        ((vf z : ℂ) * deriv ψp z + ((1 / 2 * deriv vf z - W z : ℝ) : ℂ) * ψp z) := by
    ext z
    have hz := hc2 z
    rw [intertwiningPlus_apply,
      modulatedMomentumOp_expanded (hvf_pos z) (hvf_d1 z) (hψp_d1 z)] at hz
    have hDp_c : (Dp z : ℂ) ≠ 0 := by exact_mod_cast hDp_ne z
    apply mul_left_cancel₀ hDp_c
    rw [← hz]
    push_cast
    field_simp [hDp_c]
    ring
  have hinvDp : HasDerivAt (fun z => 1 / Dp z) (-deriv Dp x / Dp x ^ 2) x := by
    have hq := (hasDerivAt_const x (1 : ℝ)).div (hDp_d1 x).hasDerivAt (hDp_ne x)
    convert hq using 1
    ring
  have hvf2_div_Dp : deriv (fun z => vf z ^ 2 / Dp z) x =
      (2 * vf x * deriv vf x * Dp x - vf x ^ 2 * deriv Dp x) / Dp x ^ 2 := by
    have hpow2 : HasDerivAt (fun z => vf z ^ 2) (2 * vf x * deriv vf x) x := by
      have hm := (hvf_d1 x).hasDerivAt.mul (hvf_d1 x).hasDerivAt
      convert hm using 1
      · ext z; simp [sq]
      · ring
    exact (hpow2.div (hDp_d1 x).hasDerivAt (hDp_ne x)).deriv
  have hW_div_Dp : deriv (fun z => W z / Dp z) x =
      (deriv W x * Dp x - W x * deriv Dp x) / Dp x ^ 2 := by
    exact ((hW_d1 x).hasDerivAt.div (hDp_d1 x).hasDerivAt (hDp_ne x)).deriv
  let numF : ℝ → ℂ := fun z =>
    (vf z : ℂ) * deriv ψp z + ((1 / 2 * deriv vf z - W z : ℝ) : ℂ) * ψp z
  have hnumF_deriv : HasDerivAt numF
      (((deriv vf x : ℝ) : ℂ) * deriv ψp x + (vf x : ℂ) * deriv (deriv ψp) x +
        (((1 / 2 * deriv (deriv vf) x - deriv W x : ℝ) : ℂ) * ψp x +
          ((1 / 2 * deriv vf x - W x : ℝ) : ℂ) * deriv ψp x)) x := by
    have h1 := (hasDerivAt_ofReal_comp (hvf_d1 x).hasDerivAt).mul (hψp'_d1 x).hasDerivAt
    have h2_real : HasDerivAt (fun z => 1 / 2 * deriv vf z - W z)
        (1 / 2 * deriv (deriv vf) x - deriv W x) x :=
      ((hvf'_d1 x).hasDerivAt.const_mul (1 / 2)).sub (hW_d1 x).hasDerivAt
    have h2 := (hasDerivAt_ofReal_comp h2_real).mul (hψp_d1 x).hasDerivAt
    exact h1.add h2
  have hfac_deriv : HasDerivAt (fun z => -Complex.I / (Dp z : ℂ))
      (Complex.I * ((deriv Dp x : ℝ) : ℂ) / (Dp x : ℂ) ^ 2) x := by
    have hcDp := hasDerivAt_ofReal_comp (hDp_d1 x).hasDerivAt
    have hq := (hasDerivAt_const x (-Complex.I)).div hcDp (by exact_mod_cast hDp_ne x)
    convert hq using 1
    ring
  have hψm_hasDeriv : HasDerivAt ψm
      ((Complex.I * ((deriv Dp x : ℝ) : ℂ) / (Dp x : ℂ) ^ 2) * numF x +
        (-Complex.I / (Dp x : ℂ)) *
          (((deriv vf x : ℝ) : ℂ) * deriv ψp x + (vf x : ℂ) * deriv (deriv ψp) x +
            (((1 / 2 * deriv (deriv vf) x - deriv W x : ℝ) : ℂ) * ψp x +
              ((1 / 2 * deriv vf x - W x : ℝ) : ℂ) * deriv ψp x))) x := by
    rw [hψm_eq]
    exact hfac_deriv.mul hnumF_deriv
  have hlhs_expand : intertwiningMinus vf W ψm x =
      -Complex.I * ((vf x : ℂ) * deriv ψm x + ((1 / 2 * deriv vf x : ℝ) : ℂ) * ψm x) -
        Complex.I * (W x : ℂ) * ψm x := by
    rw [intertwiningMinus_apply,
      modulatedMomentumOp_expanded (hvf_pos x) (hvf_d1 x) hψm_hasDeriv.differentiableAt]
    simp
  rw [← hc1, hlhs_expand, hψm_hasDeriv.deriv,
    show ψm x = (-Complex.I / (Dp x : ℂ)) * numF x from congr_fun hψm_eq x,
    hvf2_div_Dp, hW_div_Dp, hinvDp.deriv]
  have hDp_c : (Dp x : ℂ) ≠ 0 := by exact_mod_cast hDp_ne x
  dsimp only [numF]
  push_cast
  field_simp [hDp_c]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact general variable-$D_-$ disentanglement of the lower spinor component $\psi_-$
(`main.tex`, Eq. (3.7), lines 143–144). -/
theorem lowerComponent_disentangled_general (vf W Dp Dm : ℝ → ℝ) (ψp ψm : ℝ → ℂ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hDm_ne : ∀ z, Dm z ≠ 0)
    (hvf2 : ContDiff ℝ 2 vf) (hW1 : ContDiff ℝ 1 W) (hDm1 : ContDiff ℝ 1 Dm)
    (hψm2 : ContDiff ℝ 2 ψm)
    (hc1 : ∀ z, intertwiningMinus vf W ψm z = (Dm z : ℂ) * ψp z)
    (hc2 : intertwiningPlus vf W ψp x = (Dp x : ℂ) * ψm x) :
    -((vf x ^ 2 / Dm x : ℝ) : ℂ) * deriv (deriv ψm) x -
        ((deriv (fun z => vf z ^ 2 / Dm z) x : ℝ) : ℂ) * deriv ψm x +
        (((1 / Dm x * (W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x) -
            vf x * deriv (fun z => W z / Dm z) x -
            1 / 2 * vf x * deriv vf x * deriv (fun z => 1 / Dm z) x : ℝ)) : ℂ) * ψm x =
      (Dp x : ℂ) * ψm x := by
  have hm_eq : ∀ z, intertwiningPlus vf (fun t => -W t) ψm z = (Dm z : ℂ) * ψp z := by
    intro z
    simpa [intertwiningPlus_apply, intertwiningMinus_apply, sub_eq_add_neg] using hc1 z
  have hp_eq : intertwiningMinus vf (fun t => -W t) ψp x = (Dp x : ℂ) * ψm x := by
    simpa [intertwiningPlus_apply, intertwiningMinus_apply, sub_eq_add_neg] using hc2
  have hmain := upperComponent_disentangled_general vf (fun t => -W t) Dm Dp ψm ψp x
    hvf_pos hDm_ne hvf2 hW1.neg hDm1 hψm2 hp_eq hm_eq
  have hnegW : deriv (fun z => -W z / Dm z) x = -deriv (fun z => W z / Dm z) x := by
    let q : ℝ → ℝ := fun z => W z / Dm z
    have heq : (fun z => -W z / Dm z) = -q := by ext z; simp [q]; ring
    rw [heq]
    exact deriv.neg
  rw [hnegW] at hmain
  convert hmain using 2
  push_cast
  ring

/-! ### Section 3: Mustafa's Invariant, Uncoupled PDM Dirac Equations & SUSY Intertwining -/

/-- Mustafa's invariant mass-velocity relation $m(x) v_f(x)^2 = m_0 v_0^2$
(`main.tex`, line 146). -/
def MustafaInvariant (m vf : ℝ → ℝ) (m₀ v₀ : ℝ) : Prop :=
  ∀ x, m x * vf x ^ 2 = m₀ * v₀ ^ 2

@[simp]
theorem mustafaInvariant_iff (m vf : ℝ → ℝ) (m₀ v₀ : ℝ) :
    MustafaInvariant m vf m₀ v₀ ↔ ∀ x, m x * vf x ^ 2 = m₀ * v₀ ^ 2 := by
  rfl

/-- Any nowhere-vanishing spatially varying Fermi velocity profile $v_f(x) \neq 0$ admits an exact
position-dependent mass profile $m(x) = m_0 v_0^2 / v_f(x)^2$ satisfying Mustafa's invariant. -/
theorem mustafaInvariant_inverseSquareMass (vf : ℝ → ℝ) (m₀ v₀ : ℝ) (hvf : ∀ x, vf x ≠ 0) :
    MustafaInvariant (fun x => m₀ * v₀ ^ 2 / vf x ^ 2) vf m₀ v₀ := by
  intro x
  have hne : vf x ≠ 0 := hvf x
  field_simp [hne]

/-- Concrete spatially varying realization of Mustafa's invariant on $v_f(x) = x^2 + 1$. -/
theorem mustafaInvariant_quadraticVelocity (m₀ v₀ : ℝ) :
    MustafaInvariant (fun x => m₀ * v₀ ^ 2 / (x ^ 2 + 1) ^ 2) (fun x => x ^ 2 + 1) m₀ v₀ :=
  mustafaInvariant_inverseSquareMass (fun x => x ^ 2 + 1) m₀ v₀ (fun x => by positivity)

/-- Upper uncoupled second-order PDM Dirac operator
$-v_f^2 \psi_+'' - (v_f^2)' \psi_+' + (W^2 - \frac{1}{4}(v_f')^2 - \frac{1}{2}v_f v_f'' +
v_f W')\psi_+$ (`main.tex`, Eq. (3.8), ``). -/
def pdmDiracUpperOp (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((vf x ^ 2 : ℝ) : ℂ) * deriv (deriv f) x -
    ((deriv (fun z => vf z ^ 2) x : ℝ) : ℂ) * deriv f x +
    (((W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x +
        vf x * deriv W x : ℝ)) : ℂ) * f x

/-- Lower uncoupled second-order PDM Dirac operator
$-v_f^2 \psi_-'' - (v_f^2)' \psi_-' + (W^2 - \frac{1}{4}(v_f')^2 - \frac{1}{2}v_f v_f'' -
v_f W')\psi_-$ (`main.tex`, Eq. (3.9), ``). -/
def pdmDiracLowerOp (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((vf x ^ 2 : ℝ) : ℂ) * deriv (deriv f) x -
    ((deriv (fun z => vf z ^ 2) x : ℝ) : ℂ) * deriv f x +
    (((W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x -
        vf x * deriv W x : ℝ)) : ℂ) * f x

/-- Real-valued upper uncoupled PDM Dirac operator on $\psi_+ : \mathbb{R} \to \mathbb{R}$. -/
def pdmDiracUpperRealOp (vf W ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -vf x ^ 2 * deriv (deriv ψ) x -
    deriv (fun z => vf z ^ 2) x * deriv ψ x +
    (W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x +
      vf x * deriv W x) * ψ x

/-- Real-valued lower uncoupled PDM Dirac operator on $\psi_- : \mathbb{R} \to \mathbb{R}$. -/
def pdmDiracLowerRealOp (vf W ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -vf x ^ 2 * deriv (deriv ψ) x -
    deriv (fun z => vf z ^ 2) x * deriv ψ x +
    (W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x -
      vf x * deriv W x) * ψ x

@[simp]
theorem pdmDiracUpperOp_apply (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    pdmDiracUpperOp vf W f x =
      -((vf x ^ 2 : ℝ) : ℂ) * deriv (deriv f) x -
        ((deriv (fun z => vf z ^ 2) x : ℝ) : ℂ) * deriv f x +
        (((W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x +
            vf x * deriv W x : ℝ)) : ℂ) * f x := by
  rfl

@[simp]
theorem pdmDiracLowerOp_apply (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    pdmDiracLowerOp vf W f x =
      -((vf x ^ 2 : ℝ) : ℂ) * deriv (deriv f) x -
        ((deriv (fun z => vf z ^ 2) x : ℝ) : ℂ) * deriv f x +
        (((W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x -
            vf x * deriv W x : ℝ)) : ℂ) * f x := by
  rfl

@[simp]
theorem pdmDiracUpperRealOp_apply (vf W ψ : ℝ → ℝ) (x : ℝ) :
    pdmDiracUpperRealOp vf W ψ x =
      -vf x ^ 2 * deriv (deriv ψ) x -
        deriv (fun z => vf z ^ 2) x * deriv ψ x +
        (W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x +
          vf x * deriv W x) * ψ x := by
  rfl

@[simp]
theorem pdmDiracLowerRealOp_apply (vf W ψ : ℝ → ℝ) (x : ℝ) :
    pdmDiracLowerRealOp vf W ψ x =
      -vf x ^ 2 * deriv (deriv ψ) x -
        deriv (fun z => vf z ^ 2) x * deriv ψ x +
        (W x ^ 2 - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x -
          vf x * deriv W x) * ψ x := by
  rfl

/-- Compatibility between real and complex upper PDM Dirac operators. -/
theorem pdmDiracUpperOp_ofReal (vf W ψ : ℝ → ℝ) (x : ℝ) (hψ : ContDiff ℝ 2 ψ) :
    pdmDiracUpperOp vf W (fun z => (ψ z : ℂ)) x = (pdmDiracUpperRealOp vf W ψ x : ℂ) := by
  have hd1 : deriv (fun z => (ψ z : ℂ)) = fun z => ((deriv ψ z : ℝ) : ℂ) := by
    ext z
    exact (hasDerivAt_ofReal_comp (hψ.differentiable two_ne_zero z).hasDerivAt).deriv
  have hψ' : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hd2 : deriv (deriv (fun z => (ψ z : ℂ))) x = ((deriv (deriv ψ) x : ℝ) : ℂ) := by
    rw [hd1]
    exact (hasDerivAt_ofReal_comp (hψ' x).hasDerivAt).deriv
  simp only [pdmDiracUpperOp, pdmDiracUpperRealOp, hd2, congr_fun hd1 x]
  push_cast
  ring

/-- Compatibility between real and complex lower PDM Dirac operators. -/
theorem pdmDiracLowerOp_ofReal (vf W ψ : ℝ → ℝ) (x : ℝ) (hψ : ContDiff ℝ 2 ψ) :
    pdmDiracLowerOp vf W (fun z => (ψ z : ℂ)) x = (pdmDiracLowerRealOp vf W ψ x : ℂ) := by
  have hd1 : deriv (fun z => (ψ z : ℂ)) = fun z => ((deriv ψ z : ℝ) : ℂ) := by
    ext z
    exact (hasDerivAt_ofReal_comp (hψ.differentiable two_ne_zero z).hasDerivAt).deriv
  have hψ' : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hd2 : deriv (deriv (fun z => (ψ z : ℂ))) x = ((deriv (deriv ψ) x : ℝ) : ℂ) := by
    rw [hd1]
    exact (hasDerivAt_ofReal_comp (hψ' x).hasDerivAt).deriv
  simp only [pdmDiracLowerOp, pdmDiracLowerRealOp, hd2, congr_fun hd1 x]
  push_cast
  ring

/-- Supersymmetric operator factorization $\mathcal{A}_- \mathcal{A}_+ = H_{\mathrm{PDM},+}$
for the upper uncoupled PDM Dirac operator (Eq. (3.8)). -/
theorem intertwiningMinus_comp_intertwiningPlus (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf) (hW1 : ContDiff ℝ 1 W)
    (hf2 : ContDiff ℝ 2 f) :
    intertwiningMinus vf W (intertwiningPlus vf W f) x = pdmDiracUpperOp vf W f x := by
  have h_eq : intertwiningPlus vf W f = fun z =>
      -Complex.I * ((vf z : ℂ) * deriv f z + ((1 / 2 * deriv vf z - W z : ℝ) : ℂ) * f z) := by
    ext z
    rw [intertwiningPlus_apply,
      modulatedMomentumOp_expanded (hvf_pos z) (hvf2.differentiable two_ne_zero z)
        (hf2.differentiable two_ne_zero z)]
    push_cast
    ring
  have hvf_d1 : Differentiable ℝ vf := hvf2.differentiable two_ne_zero
  have hvf'_d1 : Differentiable ℝ (deriv vf) := hvf2.differentiable_deriv_two
  have hW_d1 : Differentiable ℝ W := hW1.differentiable one_ne_zero
  have hf_d1 : Differentiable ℝ f := hf2.differentiable two_ne_zero
  have hf'_d1 : Differentiable ℝ (deriv f) := hf2.differentiable_deriv_two
  let g : ℝ → ℂ := fun z =>
    (vf z : ℂ) * deriv f z + ((1 / 2 * deriv vf z - W z : ℝ) : ℂ) * f z
  have hg_deriv : HasDerivAt g
      (((deriv vf x : ℝ) : ℂ) * deriv f x + (vf x : ℂ) * deriv (deriv f) x +
        (((1 / 2 * deriv (deriv vf) x - deriv W x : ℝ) : ℂ) * f x +
          ((1 / 2 * deriv vf x - W x : ℝ) : ℂ) * deriv f x)) x := by
    have h1 := (hasDerivAt_ofReal_comp (hvf_d1 x).hasDerivAt).mul (hf'_d1 x).hasDerivAt
    have h2r : HasDerivAt (fun z => 1 / 2 * deriv vf z - W z)
        (1 / 2 * deriv (deriv vf) x - deriv W x) x :=
      ((hvf'_d1 x).hasDerivAt.const_mul (1 / 2)).sub (hW_d1 x).hasDerivAt
    exact h1.add ((hasDerivAt_ofReal_comp h2r).mul (hf_d1 x).hasDerivAt)
  have hAf_deriv : HasDerivAt (intertwiningPlus vf W f)
      (-Complex.I * (((deriv vf x : ℝ) : ℂ) * deriv f x + (vf x : ℂ) * deriv (deriv f) x +
        (((1 / 2 * deriv (deriv vf) x - deriv W x : ℝ) : ℂ) * f x +
          ((1 / 2 * deriv vf x - W x : ℝ) : ℂ) * deriv f x))) x := by
    rw [h_eq]
    exact hg_deriv.const_mul (-Complex.I)
  have hvf2_deriv : deriv (fun z => vf z ^ 2) x = 2 * vf x * deriv vf x := by
    have hp2 : HasDerivAt (fun z => vf z ^ 2) (2 * vf x * deriv vf x) x := by
      have hm := (hvf_d1 x).hasDerivAt.mul (hvf_d1 x).hasDerivAt
      convert hm using 1
      · ext z; simp [sq]
      · ring
    exact hp2.deriv
  rw [intertwiningMinus_apply,
    modulatedMomentumOp_expanded (hvf_pos x) (hvf_d1 x) hAf_deriv.differentiableAt,
    hAf_deriv.deriv, congr_fun h_eq x, pdmDiracUpperOp, hvf2_deriv]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Supersymmetric operator factorization $\mathcal{A}_+ \mathcal{A}_- = H_{\mathrm{PDM},-}$
for the lower uncoupled PDM Dirac operator (Eq. (3.9)). -/
theorem intertwiningPlus_comp_intertwiningMinus (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf) (hW1 : ContDiff ℝ 1 W)
    (hf2 : ContDiff ℝ 2 f) :
    intertwiningPlus vf W (intertwiningMinus vf W f) x = pdmDiracLowerOp vf W f x := by
  have h := intertwiningMinus_comp_intertwiningPlus vf (fun t => -W t) f x
    hvf_pos hvf2 hW1.neg hf2
  have hplus : intertwiningPlus vf (fun t => -W t) f = intertwiningMinus vf W f := by
    ext z
    simp [intertwiningPlus_apply, intertwiningMinus_apply, sub_eq_add_neg]
  have hminus : intertwiningMinus vf (fun t => -W t) (intertwiningMinus vf W f) x =
      intertwiningPlus vf W (intertwiningMinus vf W f) x := by
    simp [intertwiningPlus_apply, intertwiningMinus_apply, sub_eq_add_neg]
  have hnegW : deriv (fun t => -W t) x = -deriv W x := by
    change deriv (-W) x = -deriv W x
    exact deriv.neg
  rw [hplus, hminus] at h
  rw [h]
  simp only [pdmDiracUpperOp, pdmDiracLowerOp, hnegW]
  push_cast
  ring

/-- First-order supersymmetric intertwining relation
$\mathcal{A}_+ (H_{\mathrm{PDM},+} f) = H_{\mathrm{PDM},-} (\mathcal{A}_+ f)$. -/
theorem intertwiningPlus_pdmDiracUpper (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf3 : ContDiff ℝ 3 vf) (hW2 : ContDiff ℝ 2 W)
    (hf3 : ContDiff ℝ 3 f) :
    intertwiningPlus vf W (pdmDiracUpperOp vf W f) x =
      pdmDiracLowerOp vf W (intertwiningPlus vf W f) x := by
  have hvf2 : ContDiff ℝ 2 vf := hvf3.of_le (by decide)
  have hW1 : ContDiff ℝ 1 W := hW2.of_le (by decide)
  have hf2 : ContDiff ℝ 2 f := hf3.of_le (by decide)
  have hupper_eq : pdmDiracUpperOp vf W f =
      intertwiningMinus vf W (intertwiningPlus vf W f) := by
    ext z
    exact (intertwiningMinus_comp_intertwiningPlus vf W f z hvf_pos hvf2 hW1 hf2).symm
  have hAf_eq : intertwiningPlus vf W f = fun z =>
      -Complex.I * ((vf z : ℂ) * deriv f z + ((1 / 2 * deriv vf z - W z : ℝ) : ℂ) * f z) := by
    ext z
    rw [intertwiningPlus_apply,
      modulatedMomentumOp_expanded (hvf_pos z) (hvf2.differentiable two_ne_zero z)
        (hf2.differentiable two_ne_zero z)]
    push_cast
    ring
  have hAf2 : ContDiff ℝ 2 (intertwiningPlus vf W f) := by
    rw [hAf_eq]
    have hvf_c2 : ContDiff ℝ 2 (fun z => (vf z : ℂ)) := Complex.ofRealCLM.contDiff.comp hvf2
    have hdf_c2 : ContDiff ℝ 2 (deriv f) := (show ContDiff ℝ (2 + 1) f from hf3).deriv'
    have hdvf_c2 : ContDiff ℝ 2 (deriv vf) := (show ContDiff ℝ (2 + 1) vf from hvf3).deriv'
    have hsub_c2 : ContDiff ℝ 2 (fun z => ((1 / 2 * deriv vf z - W z : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hdvf_c2).sub hW2)
    exact contDiff_const.mul ((hvf_c2.mul hdf_c2).add (hsub_c2.mul hf2))
  rw [hupper_eq, intertwiningPlus_comp_intertwiningMinus vf W _ x hvf_pos hvf2 hW1 hAf2]

/-- Dual first-order supersymmetric intertwining relation
$\mathcal{A}_- (H_{\mathrm{PDM},-} f) = H_{\mathrm{PDM},+} (\mathcal{A}_- f)$. -/
theorem intertwiningMinus_pdmDiracLower (vf W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf3 : ContDiff ℝ 3 vf) (hW2 : ContDiff ℝ 2 W)
    (hf3 : ContDiff ℝ 3 f) :
    intertwiningMinus vf W (pdmDiracLowerOp vf W f) x =
      pdmDiracUpperOp vf W (intertwiningMinus vf W f) x := by
  have hvf2 : ContDiff ℝ 2 vf := hvf3.of_le (by decide)
  have hW1 : ContDiff ℝ 1 W := hW2.of_le (by decide)
  have hf2 : ContDiff ℝ 2 f := hf3.of_le (by decide)
  have hlower_eq : pdmDiracLowerOp vf W f =
      intertwiningPlus vf W (intertwiningMinus vf W f) := by
    ext z
    exact (intertwiningPlus_comp_intertwiningMinus vf W f z hvf_pos hvf2 hW1 hf2).symm
  have hAf_eq : intertwiningMinus vf W f = fun z =>
      -Complex.I * ((vf z : ℂ) * deriv f z + ((1 / 2 * deriv vf z + W z : ℝ) : ℂ) * f z) := by
    ext z
    rw [intertwiningMinus_apply,
      modulatedMomentumOp_expanded (hvf_pos z) (hvf2.differentiable two_ne_zero z)
        (hf2.differentiable two_ne_zero z)]
    push_cast
    ring
  have hAf2 : ContDiff ℝ 2 (intertwiningMinus vf W f) := by
    rw [hAf_eq]
    have hvf_c2 : ContDiff ℝ 2 (fun z => (vf z : ℂ)) := Complex.ofRealCLM.contDiff.comp hvf2
    have hdf_c2 : ContDiff ℝ 2 (deriv f) := (show ContDiff ℝ (2 + 1) f from hf3).deriv'
    have hdvf_c2 : ContDiff ℝ 2 (deriv vf) := (show ContDiff ℝ (2 + 1) vf from hvf3).deriv'
    have hsub_c2 : ContDiff ℝ 2 (fun z => ((1 / 2 * deriv vf z + W z : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hdvf_c2).add hW2)
    exact contDiff_const.mul ((hvf_c2.mul hdf_c2).add (hsub_c2.mul hf2))
  rw [hlower_eq, intertwiningMinus_comp_intertwiningPlus vf W _ x hvf_pos hvf2 hW1 hAf2]

/-- Under Mustafa's invariant $m(x) v_f(x)^2 = m_0 v_0^2$ and $V(x) = 0$, every stationary
Dirac spinor eigenstate $\psi = (\psi_+, \psi_-)^T$ satisfies both uncoupled second-order
PDM Dirac equations (Eqs. (3.8) and (3.9), ``, ``). -/
theorem diracEigenstate_uncoupled_equations (vf m W : ℝ → ℝ) (m₀ v₀ E : ℝ) (ψ : ℝ → Spinor)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf) (hW1 : ContDiff ℝ 1 W)
    (hψ0 : ContDiff ℝ 2 (fun z => ψ z 0)) (hψ1 : ContDiff ℝ 2 (fun z => ψ z 1))
    (hmust : MustafaInvariant m vf m₀ v₀)
    (heig : IsDiracEigenstate vf m (fun _ => 0) W E ψ) :
    (∀ x, pdmDiracUpperOp vf W (fun z => ψ z 0) x =
        ((E ^ 2 - m₀ ^ 2 * v₀ ^ 4 : ℝ) : ℂ) * ψ x 0) ∧
      (∀ x, pdmDiracLowerOp vf W (fun z => ψ z 1) x =
        ((E ^ 2 - m₀ ^ 2 * v₀ ^ 4 : ℝ) : ℂ) * ψ x 1) := by
  rcases (isDiracEigenstate_iff_coupledSystem vf m (fun _ => 0) W E ψ).mp heig with ⟨hc1, hc2⟩
  have hDp : ∀ z, diracShiftedPlus E m vf (fun _ => 0) z = E + m₀ * v₀ ^ 2 := by
    intro z; simp [diracShiftedPlus, hmust z]
  have hDm : ∀ z, diracShiftedMinus E m vf (fun _ => 0) z = E - m₀ * v₀ ^ 2 := by
    intro z; simp [diracShiftedMinus, hmust z]
  constructor
  · intro x
    rw [← intertwiningMinus_comp_intertwiningPlus vf W (fun z => ψ z 0) x hvf_pos hvf2 hW1 hψ0]
    have hfun : intertwiningPlus vf W (fun z => ψ z 0) =
        fun z => ((E + m₀ * v₀ ^ 2 : ℝ) : ℂ) * ψ z 1 := by
      ext z; rw [hc2 z, hDp z]
    have hlin : intertwiningMinus vf W (fun z => ((E + m₀ * v₀ ^ 2 : ℝ) : ℂ) * ψ z 1) x =
        ((E + m₀ * v₀ ^ 2 : ℝ) : ℂ) * intertwiningMinus vf W (fun z => ψ z 1) x := by
      simp only [intertwiningMinus_apply, modulatedMomentumOp_apply]
      have hmul : (fun z => (Real.sqrt (vf z) : ℂ) * (((E + m₀ * v₀ ^ 2 : ℝ) : ℂ) * ψ z 1)) =
          fun z => ((E + m₀ * v₀ ^ 2 : ℝ) : ℂ) * ((Real.sqrt (vf z) : ℂ) * ψ z 1) := by
        ext z; ring
      rw [hmul, deriv_const_mul_field']
      ring
    rw [hfun, hlin, hc1 x, hDm x]
    push_cast
    ring
  · intro x
    rw [← intertwiningPlus_comp_intertwiningMinus vf W (fun z => ψ z 1) x hvf_pos hvf2 hW1 hψ1]
    have hfun : intertwiningMinus vf W (fun z => ψ z 1) =
        fun z => ((E - m₀ * v₀ ^ 2 : ℝ) : ℂ) * ψ z 0 := by
      ext z; rw [hc1 z, hDm z]
    have hlin : intertwiningPlus vf W (fun z => ((E - m₀ * v₀ ^ 2 : ℝ) : ℂ) * ψ z 0) x =
        ((E - m₀ * v₀ ^ 2 : ℝ) : ℂ) * intertwiningPlus vf W (fun z => ψ z 0) x := by
      simp only [intertwiningPlus_apply, modulatedMomentumOp_apply]
      have hmul : (fun z => (Real.sqrt (vf z) : ℂ) * (((E - m₀ * v₀ ^ 2 : ℝ) : ℂ) * ψ z 0)) =
          fun z => ((E - m₀ * v₀ ^ 2 : ℝ) : ℂ) * ((Real.sqrt (vf z) : ℂ) * ψ z 0) := by
        ext z; ring
      rw [hmul, deriv_const_mul_field']
      ring
    rw [hfun, hlin, hc2 x, hDp x]
    push_cast
    ring

/-- Converse spinor reconstruction: any solution $\psi_+$ of the upper uncoupled PDM Dirac
equation (Eq. (3.8)) with $E + m_0 v_0^2 \neq 0$ lifts to a full two-component `(1+1)`-Dirac
spinor eigenstate via $\psi_- = (E + m_0 v_0^2)^{-1} \mathcal{A}_+ \psi_+$. -/
theorem isDiracEigenstate_of_upper_pdm (vf m W : ℝ → ℝ) (m₀ v₀ E : ℝ) (ψp : ℝ → ℂ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf) (hW1 : ContDiff ℝ 1 W)
    (hψp2 : ContDiff ℝ 2 ψp) (hmust : MustafaInvariant m vf m₀ v₀)
    (hDp_ne : E + m₀ * v₀ ^ 2 ≠ 0)
    (hupper : ∀ x, pdmDiracUpperOp vf W ψp x = ((E ^ 2 - m₀ ^ 2 * v₀ ^ 4 : ℝ) : ℂ) * ψp x) :
    IsDiracEigenstate vf m (fun _ => 0) W E
      (fun x => ![ψp x, (((E + m₀ * v₀ ^ 2 : ℝ) : ℂ)⁻¹) * intertwiningPlus vf W ψp x]) := by
  rw [isDiracEigenstate_iff_coupledSystem]
  have hc_ne : ((E + m₀ * v₀ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hDp_ne
  constructor
  · intro x
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, diracShiftedMinus_apply, hmust x,
      sub_zero]
    have hlin : intertwiningMinus vf W
        (fun z => (((E + m₀ * v₀ ^ 2 : ℝ) : ℂ)⁻¹) * intertwiningPlus vf W ψp z) x =
        (((E + m₀ * v₀ ^ 2 : ℝ) : ℂ)⁻¹) *
          intertwiningMinus vf W (intertwiningPlus vf W ψp) x := by
      simp only [intertwiningMinus_apply, modulatedMomentumOp_apply]
      have hmul : (fun z => (Real.sqrt (vf z) : ℂ) *
            ((((E + m₀ * v₀ ^ 2 : ℝ) : ℂ)⁻¹) * intertwiningPlus vf W ψp z)) =
          fun z => (((E + m₀ * v₀ ^ 2 : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt (vf z) : ℂ) * intertwiningPlus vf W ψp z) := by
        ext z; ring
      rw [hmul, deriv_const_mul_field']
      ring
    rw [hlin, intertwiningMinus_comp_intertwiningPlus vf W ψp x hvf_pos hvf2 hW1 hψp2, hupper x]
    push_cast
    push_cast at hc_ne
    field_simp [hc_ne]
    ring
  · intro x
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, diracShiftedPlus_apply, hmust x, sub_zero]
    field_simp [hc_ne]

/-- Explicit non-constant spatially varying producer for `IsDiracEigenstate` on $v_f(x) = x^2 + 1$
with zero pseudoscalar potential $W = 0$ and Mustafa mass $m(x) = m_0 / (x^2 + 1)^2$. -/
theorem isDiracEigenstate_quadraticVelocity (m₀ : ℝ) :
    IsDiracEigenstate (fun x => x ^ 2 + 1) (fun x => m₀ / (x ^ 2 + 1) ^ 2)
      (fun _ => 0) (fun _ => 0) m₀
      (fun x => ![(1 / Real.sqrt (x ^ 2 + 1) : ℂ), 0]) := by
  have hvf_pos : ∀ z : ℝ, 0 < z ^ 2 + 1 := fun z => by positivity
  let ψp : ℝ → ℂ := fun x => (1 / Real.sqrt (x ^ 2 + 1) : ℂ)
  have hψp_zero_A : ∀ x, intertwiningPlus (fun z => z ^ 2 + 1) (fun _ => 0) ψp x = 0 := by
    intro x
    simp only [intertwiningPlus_apply, modulatedMomentumOp_apply, ψp]
    have hprod : (fun z : ℝ =>
          (Real.sqrt (z ^ 2 + 1) : ℂ) * (1 / Real.sqrt (z ^ 2 + 1) : ℂ)) =
        fun _ => (1 : ℂ) := by
      ext z
      have hne : (Real.sqrt (z ^ 2 + 1) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hvf_pos z)).ne'
      field_simp [hne]
    rw [hprod, deriv_const]
    simp
  rw [isDiracEigenstate_iff_coupledSystem]
  constructor
  · intro x
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, diracShiftedMinus_apply, sub_zero]
    have hmust : (m₀ / (x ^ 2 + 1) ^ 2) * (x ^ 2 + 1) ^ 2 = m₀ := by
      have hne : (x ^ 2 + 1 : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    rw [hmust, sub_self]
    simp [intertwiningMinus_apply, modulatedMomentumOp_apply]
  · intro x
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
    exact hψp_zero_A x

/-! ### Section 3: Point Canonical Transformation & Extended SUSY Equations (Eqs. (3.10)–(3.12)) -/

/-- Point canonical wavefunction transformation $\psi_\pm(x) = v_f(x)^{-1/2} \Phi_\pm(y(x))$
(`main.tex`, Eq. (3.10), line 157). -/
def pctWavefunction (vf y Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / Real.sqrt (vf x) * Φ (y x)

@[simp]
theorem pctWavefunction_apply (vf y Φ : ℝ → ℝ) (x : ℝ) :
    pctWavefunction vf y Φ x = 1 / Real.sqrt (vf x) * Φ (y x) := by
  rfl

/-- Integral realization of the point canonical coordinate
$y(x) = \int_{x_0}^x \frac{dz}{v_f(z)} + c$ (`main.tex`, Eq. (3.11), line 161). -/
def pctCoordinateIntegral (vf : ℝ → ℝ) (x₀ c x : ℝ) : ℝ :=
  (∫ z in x₀..x, 1 / vf z) + c

/-- Fundamental Theorem of Calculus verification that $y(x) = \int_{x_0}^x \frac{dz}{v_f(z)} + c$
satisfies $y'(x) = 1 / v_f(x)$ everywhere for continuous nowhere-vanishing $v_f$. -/
theorem deriv_pctCoordinateIntegral (vf : ℝ → ℝ) (x₀ c x : ℝ)
    (hvf_cont : Continuous vf) (hvf_ne : ∀ z, vf z ≠ 0) :
    deriv (pctCoordinateIntegral vf x₀ c) x = 1 / vf x := by
  have hcont : Continuous (fun z => 1 / vf z) :=
    continuous_const.div hvf_cont hvf_ne
  have hftc : HasDerivAt (fun u => ∫ z in x₀..u, 1 / vf z) (1 / vf x) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hcont.intervalIntegrable x₀ x) (hcont.stronglyMeasurableAtFilter volume (nhds x))
      hcont.continuousAt).hasDerivAt
  have hadd : HasDerivAt (pctCoordinateIntegral vf x₀ c) (1 / vf x) x :=
    hftc.add_const c
  exact hadd.deriv

/-- Extended supersymmetric partner potential $V_+(x) = W(x)^2 + v_f(x) W'(x)$ appearing in
`main.tex`, Eq. (3.12) (``, line 165). -/
def extendedSusyPartnerPlus (vf W : ℝ → ℝ) (x : ℝ) : ℝ :=
  W x ^ 2 + vf x * deriv W x

/-- Extended supersymmetric partner potential $V_-(x) = W(x)^2 - v_f(x) W'(x)$ appearing in
`main.tex`, Eq. (3.12) (``, line 165). -/
def extendedSusyPartnerMinus (vf W : ℝ → ℝ) (x : ℝ) : ℝ :=
  W x ^ 2 - vf x * deriv W x

@[simp]
theorem extendedSusyPartnerPlus_apply (vf W : ℝ → ℝ) (x : ℝ) :
    extendedSusyPartnerPlus vf W x = W x ^ 2 + vf x * deriv W x := by rfl

@[simp]
theorem extendedSusyPartnerMinus_apply (vf W : ℝ → ℝ) (x : ℝ) :
    extendedSusyPartnerMinus vf W x = W x ^ 2 - vf x * deriv W x := by rfl

/-- Reduction of the extended SUSY partner potentials to standard constant-$v_f$ SUSY partner
potentials $W(x)^2 \pm v_0 W'(x)$ (`main.tex`, line 167). -/
theorem extendedSusyPartner_const_velocity (v₀ : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    extendedSusyPartnerPlus (fun _ => v₀) W x = W x ^ 2 + v₀ * deriv W x ∧
      extendedSusyPartnerMinus (fun _ => v₀) W x = W x ^ 2 - v₀ * deriv W x := by
  exact ⟨rfl, rfl⟩

/-- Master point canonical operator identity for the upper component: under
$\psi_+(x) = v_f(x)^{-1/2} \Phi_+(y(x))$ with $y'(x) = 1 / v_f(x)$, the PDM kinetic and ordering
terms cancel identically to yield $v_f(x)^{-1/2} [-\Phi_+''(y(x)) + (W^2 + v_f W') \Phi_+(y(x))]$
(`main.tex`, Eqs. (3.8) and (3.10)–(3.12), ``). -/
theorem pdmDiracUpperRealOp_pctWavefunction (vf W y Φ : ℝ → ℝ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf)
    (hy_deriv : ∀ z, HasDerivAt y (1 / vf z) z)
    (hΦ1 : Differentiable ℝ Φ) (hΦ2 : DifferentiableAt ℝ (deriv Φ) (y x)) :
    pdmDiracUpperRealOp vf W (pctWavefunction vf y Φ) x =
      1 / Real.sqrt (vf x) *
        (-deriv (deriv Φ) (y x) + extendedSusyPartnerPlus vf W x * Φ (y x)) := by
  have hvf_d1 : Differentiable ℝ vf := hvf2.differentiable two_ne_zero
  have hvf'_d1 : Differentiable ℝ (deriv vf) := hvf2.differentiable_deriv_two
  have hinv_sqrt : ∀ z, HasDerivAt (fun t => 1 / Real.sqrt (vf t))
      (-deriv vf z / (2 * vf z * Real.sqrt (vf z))) z := by
    intro z
    have hsq_pos : 0 < Real.sqrt (vf z) := Real.sqrt_pos.mpr (hvf_pos z)
    have hs := (hvf_d1 z).hasDerivAt.sqrt (hvf_pos z).ne'
    have hi : HasDerivAt (fun t => 1 / Real.sqrt (vf t))
        ((0 * Real.sqrt (vf z) - 1 * (deriv vf z / (2 * Real.sqrt (vf z)))) /
          Real.sqrt (vf z) ^ 2) z :=
      (hasDerivAt_const z (1 : ℝ)).div hs hsq_pos.ne'
    convert hi using 1
    have hmul : Real.sqrt (vf z) ^ 2 = vf z := Real.sq_sqrt (hvf_pos z).le
    have hne : Real.sqrt (vf z) ≠ 0 := hsq_pos.ne'
    have hvf_ne : vf z ≠ 0 := (hvf_pos z).ne'
    rw [hmul]
    field_simp [hne, hvf_ne]
    ring
  have hΦy : ∀ z, HasDerivAt (fun t => Φ (y t)) (deriv Φ (y z) * (1 / vf z)) z :=
    fun z => (hΦ1 (y z)).hasDerivAt.comp z (hy_deriv z)
  have hψ_deriv_all : ∀ z, HasDerivAt (pctWavefunction vf y Φ)
      ((-deriv vf z / (2 * vf z * Real.sqrt (vf z))) * Φ (y z) +
        (1 / Real.sqrt (vf z)) * (deriv Φ (y z) * (1 / vf z))) z :=
    fun z => (hinv_sqrt z).mul (hΦy z)
  have hψ'_eq : deriv (pctWavefunction vf y Φ) = fun z =>
      (-deriv vf z / (2 * vf z * Real.sqrt (vf z))) * Φ (y z) +
        (1 / (vf z * Real.sqrt (vf z))) * deriv Φ (y z) := by
    ext z
    rw [(hψ_deriv_all z).deriv]
    ring
  have hdenom_deriv : HasDerivAt (fun z => vf z * Real.sqrt (vf z))
      (3 / 2 * deriv vf x * Real.sqrt (vf x)) x := by
    have hs := (hvf_d1 x).hasDerivAt.sqrt (hvf_pos x).ne'
    have hm := (hvf_d1 x).hasDerivAt.mul hs
    convert hm using 1
    have hsq_pos : 0 < Real.sqrt (vf x) := Real.sqrt_pos.mpr (hvf_pos x)
    have hne : Real.sqrt (vf x) ≠ 0 := hsq_pos.ne'
    have hmul : Real.sqrt (vf x) ^ 2 = vf x := Real.sq_sqrt (hvf_pos x).le
    field_simp [hne]
    linear_combination deriv vf x * hmul
  have hdenom_ne : vf x * Real.sqrt (vf x) ≠ 0 :=
    mul_ne_zero (hvf_pos x).ne' (Real.sqrt_pos.mpr (hvf_pos x)).ne'
  have h2denom_ne : 2 * vf x * Real.sqrt (vf x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (hvf_pos x).ne') (Real.sqrt_pos.mpr (hvf_pos x)).ne'
  have hcoeff1 : HasDerivAt (fun z => -deriv vf z / (2 * vf z * Real.sqrt (vf z)))
      ((-deriv (deriv vf) x * (2 * vf x * Real.sqrt (vf x)) -
        (-deriv vf x) * (3 * deriv vf x * Real.sqrt (vf x))) /
        (2 * vf x * Real.sqrt (vf x)) ^ 2) x := by
    have h2d : HasDerivAt (fun z => 2 * (vf z * Real.sqrt (vf z)))
        (2 * (3 / 2 * deriv vf x * Real.sqrt (vf x))) x := hdenom_deriv.const_mul 2
    have h2d' : HasDerivAt (fun z => 2 * vf z * Real.sqrt (vf z))
        (3 * deriv vf x * Real.sqrt (vf x)) x := by
      convert h2d using 1
      · ext z; ring
      · ring
    exact (hvf'_d1 x).hasDerivAt.neg.div h2d' h2denom_ne
  have hcoeff2 : HasDerivAt (fun z => 1 / (vf z * Real.sqrt (vf z)))
      (-(3 / 2 * deriv vf x * Real.sqrt (vf x)) / (vf x * Real.sqrt (vf x)) ^ 2) x := by
    have hq := (hasDerivAt_const x (1 : ℝ)).div hdenom_deriv hdenom_ne
    convert hq using 1
    ring
  have hΦ'_comp : HasDerivAt (fun z => deriv Φ (y z))
      (deriv (deriv Φ) (y x) * (1 / vf x)) x :=
    hΦ2.hasDerivAt.comp x (hy_deriv x)
  have hψ'' : HasDerivAt (deriv (pctWavefunction vf y Φ))
      (((-deriv (deriv vf) x * (2 * vf x * Real.sqrt (vf x)) -
          (-deriv vf x) * (3 * deriv vf x * Real.sqrt (vf x))) /
          (2 * vf x * Real.sqrt (vf x)) ^ 2) * Φ (y x) +
        (-deriv vf x / (2 * vf x * Real.sqrt (vf x))) * (deriv Φ (y x) * (1 / vf x)) +
        ((-(3 / 2 * deriv vf x * Real.sqrt (vf x)) / (vf x * Real.sqrt (vf x)) ^ 2) *
            deriv Φ (y x) +
          (1 / (vf x * Real.sqrt (vf x))) * (deriv (deriv Φ) (y x) * (1 / vf x)))) x := by
    rw [hψ'_eq]
    exact (hcoeff1.mul (hΦy x)).add (hcoeff2.mul hΦ'_comp)
  have hvf2_deriv : deriv (fun z => vf z ^ 2) x = 2 * vf x * deriv vf x := by
    have hp2 : HasDerivAt (fun z => vf z ^ 2) (2 * vf x * deriv vf x) x := by
      have hm := (hvf_d1 x).hasDerivAt.mul (hvf_d1 x).hasDerivAt
      convert hm using 1
      · ext z; simp [sq]
      · ring
    exact hp2.deriv
  rw [pdmDiracUpperRealOp, pctWavefunction_apply, hψ''.deriv, congr_fun hψ'_eq x, hvf2_deriv,
    extendedSusyPartnerPlus_apply]
  have hsq_pos : 0 < Real.sqrt (vf x) := Real.sqrt_pos.mpr (hvf_pos x)
  have hsq_ne : Real.sqrt (vf x) ≠ 0 := hsq_pos.ne'
  have hvf_ne : vf x ≠ 0 := (hvf_pos x).ne'
  field_simp [hsq_ne, hvf_ne]
  ring

/-- Master point canonical operator identity for the lower component: under
$\psi_-(x) = v_f(x)^{-1/2} \Phi_-(y(x))$ with $y'(x) = 1 / v_f(x)$, the lower PDM Dirac operator
transforms identically into $v_f(x)^{-1/2} [-\Phi_-''(y(x)) + (W^2 - v_f W') \Phi_-(y(x))]$
(`main.tex`, Eqs. (3.9) and (3.10)–(3.12), ``). -/
theorem pdmDiracLowerRealOp_pctWavefunction (vf W y Φ : ℝ → ℝ) (x : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf)
    (hy_deriv : ∀ z, HasDerivAt y (1 / vf z) z)
    (hΦ1 : Differentiable ℝ Φ) (hΦ2 : DifferentiableAt ℝ (deriv Φ) (y x)) :
    pdmDiracLowerRealOp vf W (pctWavefunction vf y Φ) x =
      1 / Real.sqrt (vf x) *
        (-deriv (deriv Φ) (y x) + extendedSusyPartnerMinus vf W x * Φ (y x)) := by
  have h := pdmDiracUpperRealOp_pctWavefunction vf (fun t => -W t) y Φ x
    hvf_pos hvf2 hy_deriv hΦ1 hΦ2
  have hnegW : deriv (fun t => -W t) x = -deriv W x := by
    change deriv (-W) x = -deriv W x
    exact deriv.neg
  have hlhs : pdmDiracUpperRealOp vf (fun t => -W t) (pctWavefunction vf y Φ) x =
      pdmDiracLowerRealOp vf W (pctWavefunction vf y Φ) x := by
    simp only [pdmDiracUpperRealOp, pdmDiracLowerRealOp, hnegW]
    ring
  have hrhs : extendedSusyPartnerPlus vf (fun t => -W t) x = extendedSusyPartnerMinus vf W x := by
    simp only [extendedSusyPartnerPlus_apply, extendedSusyPartnerMinus_apply, hnegW]
    ring
  rw [hlhs, hrhs] at h
  exact h

/-- Pointwise equivalence between the uncoupled PDM Dirac equations (Eqs. (3.8)–(3.9)) and the
extended SUSY partner Schrödinger equations (Eq. (3.12), ``). -/
theorem pctWavefunction_eigenEq_iff (vf W y Φp Φm : ℝ → ℝ) (E m₀ v₀ : ℝ)
    (hvf_pos : ∀ z, 0 < vf z) (hvf2 : ContDiff ℝ 2 vf)
    (hy_deriv : ∀ z, HasDerivAt y (1 / vf z) z)
    (hΦp : ContDiff ℝ 2 Φp) (hΦm : ContDiff ℝ 2 Φm) :
    ((∀ x, pdmDiracUpperRealOp vf W (pctWavefunction vf y Φp) x =
          (E ^ 2 - m₀ ^ 2 * v₀ ^ 4) * pctWavefunction vf y Φp x) ∧
        (∀ x, pdmDiracLowerRealOp vf W (pctWavefunction vf y Φm) x =
          (E ^ 2 - m₀ ^ 2 * v₀ ^ 4) * pctWavefunction vf y Φm x)) ↔
      ((∀ x, -deriv (deriv Φp) (y x) + extendedSusyPartnerPlus vf W x * Φp (y x) =
          (E ^ 2 - m₀ ^ 2 * v₀ ^ 4) * Φp (y x)) ∧
        (∀ x, -deriv (deriv Φm) (y x) + extendedSusyPartnerMinus vf W x * Φm (y x) =
          (E ^ 2 - m₀ ^ 2 * v₀ ^ 4) * Φm (y x))) := by
  have hΦp1 : Differentiable ℝ Φp := hΦp.differentiable two_ne_zero
  have hΦp' : Differentiable ℝ (deriv Φp) := hΦp.differentiable_deriv_two
  have hΦm1 : Differentiable ℝ Φm := hΦm.differentiable two_ne_zero
  have hΦm' : Differentiable ℝ (deriv Φm) := hΦm.differentiable_deriv_two
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hx := hp x
      rw [pdmDiracUpperRealOp_pctWavefunction vf W y Φp x hvf_pos hvf2 hy_deriv hΦp1 (hΦp' (y x)),
        pctWavefunction_apply, ← mul_left_comm] at hx
      have hfac : (1 / Real.sqrt (vf x)) ≠ 0 :=
        one_div_ne_zero (Real.sqrt_pos.mpr (hvf_pos x)).ne'
      exact mul_left_cancel₀ hfac hx
    · have hx := hm x
      rw [pdmDiracLowerRealOp_pctWavefunction vf W y Φm x hvf_pos hvf2 hy_deriv hΦm1 (hΦm' (y x)),
        pctWavefunction_apply, ← mul_left_comm] at hx
      have hfac : (1 / Real.sqrt (vf x)) ≠ 0 :=
        one_div_ne_zero (Real.sqrt_pos.mpr (hvf_pos x)).ne'
      exact mul_left_cancel₀ hfac hx
  · rintro ⟨hp, hm⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [pdmDiracUpperRealOp_pctWavefunction vf W y Φp x hvf_pos hvf2 hy_deriv hΦp1 (hΦp' (y x)),
        hp x, pctWavefunction_apply]
      ring
    · rw [pdmDiracLowerRealOp_pctWavefunction vf W y Φm x hvf_pos hvf2 hy_deriv hΦm1 (hΦm' (y x)),
        hm x, pctWavefunction_apply]
      ring

end

end Papers.arxiv_2107_01668

end
