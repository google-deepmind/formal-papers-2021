module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Hennings, Milena Petkovic, Tom
   Streubel, "On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization
   and Simulation of Regulating Valves in Gas Networks", arXiv:2112.09622,
   https://arxiv.org/abs/2112.09622. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IsothermalFlow.Basic
public import PaperLib.Analysis.ODE.PipeFlow.Momentum
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Isothermal Gas Pipe PDEs, Real Gas Factors, and Spatial Discretizations

Formalizes cylindrical gas pipe geometry, real-gas compressibility polynomials, bracket positivity,
isothermal Euler PDEs (`χ = 0, 1`) and constant-velocity linearization, left-right/trapezoidal/
space-continuous pipe ODE discretizations, and flow-pressure sensitivity inequalities.

## Main declarations

- **Pipe parameters & real-gas state**: `GasPipe`, `GasPipe.{area, kappa, secantSlope, friction}`,
  `GasPipe.{zEval, zDerivEval, IsPhysical, area_pos, kappa_pos, friction_pos}`,
  `GasPipe.{IsRealGasState, abs_velocity_eq_of_isRealGasState, frictionTerm_eq_of_isRealGasState}`.
- **Bracket term & gas factors**: `bracketTerm`, `bracketTerm_pos_iff`, `constGasFactor`,
  `soundSpeedGasFactor`, `linearGasFactor`, `papayGasFactor`, `bracketTerm_constGasFactor_pos`,
  `bracketTerm_soundSpeedGasFactor_pos`, `bracketTerm_linearGasFactor_pos`,
  `bracketTerm_papayGasFactor_pos`, `bracketTerm_linear_zero_sharpness`.
- **Isothermal Euler PDE, discretizations & sensitivities**: `GasPipe.continuityRHS`,
  `GasPipe.{momentumRHS, linearizedMomentumRHS, IsIsothermalEulerSolOn, IsLinearizedPipeSolOn}`,
  `GasPipe.isIsothermalEulerSolOn_zero_iff_isLinearizedPipeSolOn`,
  `GasPipe.{IsLeftRightODESolOn, IsTrapezoidalODESolOn, IsSpaceContinuousODESolOn}`,
  `GasPipe.{deriv_pos_of_isSpaceContinuousODESolOn, deriv_neg_of_isSpaceContinuousODESolOn}`,
  `GasPipe.{derivR_pos_of_isLeftRightODESolOn, derivR_neg_of_isLeftRightODESolOn}`,
  `GasPipe.{derivSum_pos_of_isTrapezoidalODESolOn, derivSum_neg_of_isTrapezoidalODESolOn}`,
  and non-vacuity witnesses.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2112.09622v1`, 2021-12-17):
- Section 2.1 (Equations `(1a)`–`(1b)`, `(2)`, `(3)`, and `(1b'')`, lines 169--212).
- Section 2.3 (Equations `(6a)`–`(6b)` and `(7a)`–`(7b)`, lines 244--264).
- Section 3.1 (Equations `(8a)`–`(8b)` and `(9a)`–`(9b)`, lines 273--306, 356--363).

## Formalization Notes

- `bracketTerm_pos_iff` includes the physical non-vanishing hypothesis `z.eval p ≠ 0` (sharpness
  is proved in `bracketTerm_linear_zero_sharpness`: for $z(p) = 1 - p$ at $p = 1$,
  $p \cdot \partial_p z(p) < z(p)$ holds while `bracketTerm z 1 = 0`).
-/

public section

namespace Papers.arxiv_2112_09622

open PaperLib

/-! ### 1. Cylindrical Pipe Geometry and Thermodynamic Parameters -/

/-- Geometric, thermodynamic, and elevation parameters of a perfectly cylindrical gas pipe,
together with a polynomial compressibility model $z(p)$ for the real gas factor. -/
@[ext]
structure GasPipe where
  /-- Longitudinal pipe length $L$ (in $\mathrm{m}$). -/
  length : ℝ
  /-- Inner circular pipe diameter $D$ (in $\mathrm{m}$). -/
  diameter : ℝ
  /-- Wall surface roughness $r$ in length units consistent with `diameter`. -/
  roughness : ℝ
  /-- Specific gas constant $R_s$. -/
  gasConst : ℝ
  /-- Time-constant absolute gas temperature $T$. -/
  temperature : ℝ
  /-- Gravitational acceleration $g$. -/
  gravity : ℝ
  /-- Elevation $h_\ell$ at the left endpoint $x = 0$. -/
  heightLeft : ℝ
  /-- Elevation $h_r$ at the right endpoint $x = L$. -/
  heightRight : ℝ
  /-- Polynomial real gas compressibility factor $z(p)$. -/
  zPoly : Polynomial ℝ

namespace GasPipe

/-- Cross-sectional area $A = \pi D^2 / 4$ of the cylindrical pipe `P`. -/
noncomputable def area (P : GasPipe) : ℝ := PipeFlow.crossSectionArea P.diameter
/-- Definitional expansion of `GasPipe.area`. -/
theorem area_def (P : GasPipe) : P.area = PipeFlow.crossSectionArea P.diameter := by rfl

/-- Thermodynamic shorthand $\kappa = R_s T / A$ for pipe `P`. -/
noncomputable def kappa (P : GasPipe) : ℝ := P.gasConst * P.temperature / P.area
/-- Definitional expansion of `GasPipe.kappa`. -/
theorem kappa_def (P : GasPipe) : P.kappa = P.gasConst * P.temperature / P.area := by rfl

/-- Secant elevation slope $\delta h = (h_r - h_\ell) / L$ of pipe `P`. -/
noncomputable def secantSlope (P : GasPipe) : ℝ := (P.heightRight - P.heightLeft) / P.length
/-- Definitional expansion of `GasPipe.secantSlope`. -/
theorem secantSlope_def (P : GasPipe) :
    P.secantSlope = (P.heightRight - P.heightLeft) / P.length := by rfl

/-- Nikuradse turbulent friction factor $\lambda = (-2 \log_{10}(r / (3.71 D)))^{-2}$. -/
noncomputable def friction (P : GasPipe) : ℝ :=
  PipeFlow.nikuradseFriction (P.roughness / P.diameter)
/-- Definitional expansion of `GasPipe.friction`. -/
theorem friction_def (P : GasPipe) :
    P.friction = PipeFlow.nikuradseFriction (P.roughness / P.diameter) := by rfl

/-- Explicit Nikuradse turbulent friction formula
$\lambda = 1 / (-2 \log_{10}(r / (3.71 D)))^2$. -/
theorem friction_eq_nikuradse (P : GasPipe) :
    P.friction = 1 / (-2 * Real.logb 10 (P.roughness / (3.71 * P.diameter))) ^ 2 := by
  rw [friction_def, PipeFlow.nikuradseFriction_def, div_div, mul_comm P.diameter 3.71]

/-- Evaluation $z(p)$ of the pipe's polynomial gas factor at pressure `p`. -/
noncomputable def zEval (P : GasPipe) (p : ℝ) : ℝ := P.zPoly.eval p
/-- Definitional expansion of `GasPipe.zEval`. -/
theorem zEval_def (P : GasPipe) (p : ℝ) : P.zEval p = P.zPoly.eval p := by rfl

/-- Evaluation $\partial_p z(p)$ of the derivative of the pipe's polynomial gas factor at `p`. -/
noncomputable def zDerivEval (P : GasPipe) (p : ℝ) : ℝ := (Polynomial.derivative P.zPoly).eval p
/-- Definitional expansion of `GasPipe.zDerivEval`. -/
theorem zDerivEval_def (P : GasPipe) (p : ℝ) :
    P.zDerivEval p = (Polynomial.derivative P.zPoly).eval p := by rfl

/-- Physical parameter regime for a cylindrical gas pipe: positive length, diameter, roughness,
gas constant, and temperature, with sub-critical relative roughness $r / D < 3.71$. -/
def IsPhysical (P : GasPipe) : Prop :=
  0 < P.length ∧ 0 < P.diameter ∧ 0 < P.roughness ∧ P.roughness / P.diameter < 3.71 ∧
    0 < P.gasConst ∧ 0 < P.temperature

@[simp, grind =]
theorem isPhysical_iff (P : GasPipe) :
    P.IsPhysical ↔ 0 < P.length ∧ 0 < P.diameter ∧ 0 < P.roughness ∧
      P.roughness / P.diameter < 3.71 ∧ 0 < P.gasConst ∧ 0 < P.temperature := by rfl

/-- Under `P.IsPhysical`, the pipe cross-sectional area `P.area` is strictly positive. -/
theorem area_pos {P : GasPipe} (hP : P.IsPhysical) : 0 < P.area :=
  PipeFlow.crossSectionArea_pos hP.2.1

/-- Under `P.IsPhysical`, the thermodynamic parameter `P.kappa` is strictly positive. -/
theorem kappa_pos {P : GasPipe} (hP : P.IsPhysical) : 0 < P.kappa := by
  rw [kappa_def]
  exact div_pos (mul_pos hP.2.2.2.2.1 hP.2.2.2.2.2) (area_pos hP)

/-- Under `P.IsPhysical`, the Nikuradse friction factor `P.friction` is strictly positive. -/
theorem friction_pos {P : GasPipe} (hP : P.IsPhysical) : 0 < P.friction := by
  rw [friction_def]
  exact PipeFlow.nikuradseFriction_pos (div_pos hP.2.2.1 hP.2.1) hP.2.2.2.1

/-! ### 2. Real Gas State Equation and Velocity Identity -/

/-- The real gas equation of state $p = R_s T \rho z(p)$ coupled with the mass-flow relation
$q = A \rho v$ for pipe `P`. -/
def IsRealGasState (P : GasPipe) (p q ρ v : ℝ) : Prop :=
  p = P.gasConst * P.temperature * ρ * P.zEval p ∧ q = P.area * ρ * v

/-- Definitional equality for `GasPipe.IsRealGasState`. -/
theorem isRealGasState_def (P : GasPipe) (p q ρ v : ℝ) :
    P.IsRealGasState p q ρ v =
      (p = P.gasConst * P.temperature * ρ * P.zEval p ∧ q = P.area * ρ * v) := by rfl

@[simp, grind =]
theorem isRealGasState_iff (P : GasPipe) (p q ρ v : ℝ) :
    P.IsRealGasState p q ρ v ↔
      p = P.gasConst * P.temperature * ρ * P.zEval p ∧ q = P.area * ρ * v := by rfl

/-- From `P.IsRealGasState p q ρ v` under positive diameter, gas constant, temperature, pressure,
density, and gas factor, the speed satisfies $|v| = z(p) \kappa |q| / p$. -/
theorem abs_velocity_eq_of_isRealGasState {P : GasPipe} {p q ρ v : ℝ}
    (hD : 0 < P.diameter) (hR : 0 < P.gasConst) (hT : 0 < P.temperature)
    (hp : 0 < p) (hρ : 0 < ρ) (hz : 0 < P.zEval p) (hstate : P.IsRealGasState p q ρ v) :
    |v| = P.zEval p * P.kappa * |q| / p := by
  rcases hstate with ⟨hp_eq, hq_eq⟩
  have hA : 0 < P.area := PipeFlow.crossSectionArea_pos hD
  have hq_abs : |q| = P.area * ρ * |v| := by
    rw [hq_eq, abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hρ]
  have hmul : |v| * (P.gasConst * P.temperature * ρ * P.zEval p) =
      P.zEval p * (P.gasConst * P.temperature / P.area) * (P.area * ρ * |v|) := by
    field_simp [hR.ne', hT.ne', hA.ne', hρ.ne', hz.ne']
  rw [eq_div_iff hp.ne', hq_abs, kappa_def]
  conv_lhs => rw [hp_eq]
  exact hmul

/-- Under `P.IsRealGasState p q ρ v` and positivity assumptions, the nonlinear Darcy--Weisbach
friction term equals the velocity-linearized friction term $\frac{\lambda}{2 D} q |v|$. -/
theorem frictionTerm_eq_of_isRealGasState {P : GasPipe} {p q ρ v : ℝ}
    (hD : 0 < P.diameter) (hR : 0 < P.gasConst) (hT : 0 < P.temperature)
    (hp : 0 < p) (hρ : 0 < ρ) (hz : 0 < P.zEval p) (hstate : P.IsRealGasState p q ρ v) :
    P.friction / (2 * P.diameter) * P.kappa * P.zEval p * (IsothermalFlow.signedSq q / p) =
      P.friction / (2 * P.diameter) * (q * |v|) := by
  have hv := abs_velocity_eq_of_isRealGasState hD hR hT hp hρ hz hstate
  rw [hv, IsothermalFlow.signedSq_def]
  ring

end GasPipe

/-! ### 3. Bracket Term and Real Gas Factor Models -/

/-- Compressibility bracket term
$B_z(p) = z(p)^2 / (z(p) - p \cdot \partial_p z(p))$ for a polynomial gas factor `z`. -/
noncomputable def bracketTerm (z : Polynomial ℝ) (p : ℝ) : ℝ :=
  z.eval p ^ 2 / (z.eval p - p * (Polynomial.derivative z).eval p)

/-- Definitional expansion of `bracketTerm`. -/
theorem bracketTerm_def (z : Polynomial ℝ) (p : ℝ) :
    bracketTerm z p = z.eval p ^ 2 / (z.eval p - p * (Polynomial.derivative z).eval p) := by rfl

/-- When `z.eval p ≠ 0`, `bracketTerm z p` is strictly positive if and only if
`p * (Polynomial.derivative z).eval p < z.eval p`. -/
theorem bracketTerm_pos_iff {z : Polynomial ℝ} {p : ℝ} (hz : z.eval p ≠ 0) :
    0 < bracketTerm z p ↔ p * (Polynomial.derivative z).eval p < z.eval p := by
  rw [bracketTerm_def, div_pos_iff_of_pos_left (sq_pos_of_ne_zero hz), sub_pos]

/-- Constant real gas factor model $z(p) = z_0$. -/
noncomputable def constGasFactor (z₀ : ℝ) : Polynomial ℝ := Polynomial.C z₀
/-- Definitional expansion of `constGasFactor`. -/
theorem constGasFactor_def (z₀ : ℝ) : constGasFactor z₀ = Polynomial.C z₀ := by rfl
@[simp, grind =] theorem constGasFactor_eval (z₀ p : ℝ) : (constGasFactor z₀).eval p = z₀ := by
  simp [constGasFactor_def]
@[simp] theorem derivative_constGasFactor (z₀ : ℝ) :
    Polynomial.derivative (constGasFactor z₀) = 0 := by simp [constGasFactor_def]

/-- Acoustic constant real gas factor $z_0 = c^2 / (R_s T)$ for sound speed `c` and pipe `P`. -/
noncomputable def soundSpeedGasFactor (P : GasPipe) (c : ℝ) : Polynomial ℝ :=
  constGasFactor (c ^ 2 / (P.gasConst * P.temperature))
/-- Definitional expansion of `soundSpeedGasFactor`. -/
theorem soundSpeedGasFactor_def (P : GasPipe) (c : ℝ) :
    soundSpeedGasFactor P c = constGasFactor (c ^ 2 / (P.gasConst * P.temperature)) := by rfl

/-- Linear AGA real gas factor model $z(p) = z_0 + z_1 p$. -/
noncomputable def linearGasFactor (z₀ z₁ : ℝ) : Polynomial ℝ :=
  Polynomial.C z₀ + Polynomial.C z₁ * Polynomial.X
/-- Definitional expansion of `linearGasFactor`. -/
theorem linearGasFactor_def (z₀ z₁ : ℝ) :
    linearGasFactor z₀ z₁ = Polynomial.C z₀ + Polynomial.C z₁ * Polynomial.X := by rfl
@[simp, grind =] theorem linearGasFactor_eval (z₀ z₁ p : ℝ) :
    (linearGasFactor z₀ z₁).eval p = z₀ + z₁ * p := by simp [linearGasFactor_def]
@[simp] theorem derivative_linearGasFactor (z₀ z₁ : ℝ) :
    Polynomial.derivative (linearGasFactor z₀ z₁) = Polynomial.C z₁ := by simp [linearGasFactor_def]

/-- Quadratic Papay real gas factor model $z(p) = z_0 + z_1 p + z_2 p^2$. -/
noncomputable def papayGasFactor (z₀ z₁ z₂ : ℝ) : Polynomial ℝ :=
  Polynomial.C z₀ + Polynomial.C z₁ * Polynomial.X + Polynomial.C z₂ * Polynomial.X ^ 2
/-- Definitional expansion of `papayGasFactor`. -/
theorem papayGasFactor_def (z₀ z₁ z₂ : ℝ) :
    papayGasFactor z₀ z₁ z₂ =
      Polynomial.C z₀ + Polynomial.C z₁ * Polynomial.X + Polynomial.C z₂ * Polynomial.X ^ 2 := by
  rfl
@[simp, grind =] theorem papayGasFactor_eval (z₀ z₁ z₂ p : ℝ) :
    (papayGasFactor z₀ z₁ z₂).eval p = z₀ + z₁ * p + z₂ * p ^ 2 := by simp [papayGasFactor_def]
@[simp] theorem derivative_papayGasFactor (z₀ z₁ z₂ : ℝ) :
    Polynomial.derivative (papayGasFactor z₀ z₁ z₂) =
      Polynomial.C z₁ + Polynomial.C (2 * z₂) * Polynomial.X := by
  rw [papayGasFactor_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, zero_mul,
    Polynomial.derivative_X_pow]
  norm_num; ring

/-- For a constant gas factor with `0 < z₀`, `bracketTerm (constGasFactor z₀) p > 0`. -/
theorem bracketTerm_constGasFactor_pos {z₀ : ℝ} (hz₀ : 0 < z₀) (p : ℝ) :
    0 < bracketTerm (constGasFactor z₀) p := by
  have hz : (constGasFactor z₀).eval p ≠ 0 := by simp [hz₀.ne']
  rw [bracketTerm_pos_iff hz]
  simpa using hz₀

/-- For `soundSpeedGasFactor P c` with `0 < c`, `0 < P.gasConst`, and `0 < P.temperature`,
`0 < bracketTerm (soundSpeedGasFactor P c) p`. -/
theorem bracketTerm_soundSpeedGasFactor_pos {P : GasPipe} {c : ℝ} (hc : 0 < c)
    (hR : 0 < P.gasConst) (hT : 0 < P.temperature) (p : ℝ) :
    0 < bracketTerm (soundSpeedGasFactor P c) p := by
  rw [soundSpeedGasFactor_def]
  exact bracketTerm_constGasFactor_pos (div_pos (sq_pos_of_ne_zero hc.ne') (mul_pos hR hT)) p

/-- For the linear gas factor $z(p) = z_0 + z_1 p$, $z(p) - p \cdot \partial_p z(p) = z_0$. -/
theorem linearGasFactor_sub_mul_deriv (z₀ z₁ p : ℝ) :
    (linearGasFactor z₀ z₁).eval p -
      p * (Polynomial.derivative (linearGasFactor z₀ z₁)).eval p = z₀ := by
  simp; ring

/-- For the linear gas factor with `0 < z₀` and `(linearGasFactor z₀ z₁).eval p ≠ 0`,
`0 < bracketTerm (linearGasFactor z₀ z₁) p`. -/
theorem bracketTerm_linearGasFactor_pos {z₀ z₁ p : ℝ} (hz₀ : 0 < z₀)
    (hz : (linearGasFactor z₀ z₁).eval p ≠ 0) :
    0 < bracketTerm (linearGasFactor z₀ z₁) p := by
  rw [bracketTerm_pos_iff hz]
  linarith [linearGasFactor_sub_mul_deriv z₀ z₁ p]

/-- For the quadratic Papay gas factor $z(p) = z_0 + z_1 p + z_2 p^2$,
$z(p) - p \cdot \partial_p z(p) = z_0 - z_2 p^2$. -/
theorem papayGasFactor_sub_mul_deriv (z₀ z₁ z₂ p : ℝ) :
    (papayGasFactor z₀ z₁ z₂).eval p -
      p * (Polynomial.derivative (papayGasFactor z₀ z₁ z₂)).eval p = z₀ - z₂ * p ^ 2 := by
  simp; ring

/-- On `z₂ * p ^ 2 < z₀` with `(papayGasFactor z₀ z₁ z₂).eval p ≠ 0`,
`0 < bracketTerm (papayGasFactor z₀ z₁ z₂) p`. -/
theorem bracketTerm_papayGasFactor_pos {z₀ z₁ z₂ p : ℝ} (hrange : z₂ * p ^ 2 < z₀)
    (hz : (papayGasFactor z₀ z₁ z₂).eval p ≠ 0) :
    0 < bracketTerm (papayGasFactor z₀ z₁ z₂) p := by
  rw [bracketTerm_pos_iff hz]
  linarith [papayGasFactor_sub_mul_deriv z₀ z₁ z₂ p]

/-- Sharpness witness for `z.eval p ≠ 0` in `bracketTerm_pos_iff`: for $z(p) = 1 - p$ at $p = 1$,
$p \cdot z'(p) < z(p)$ holds while $z(1) = 0$ forces `bracketTerm z 1 = 0`. -/
theorem bracketTerm_linear_zero_sharpness :
    (linearGasFactor 1 (-1)).eval 1 = 0 ∧
      1 * (Polynomial.derivative (linearGasFactor 1 (-1))).eval 1 <
        (linearGasFactor 1 (-1)).eval 1 ∧
      bracketTerm (linearGasFactor 1 (-1)) 1 = 0 := by
  simp [bracketTerm_def]

/-! ### 4. Isothermal Euler PDE and Velocity Linearization -/

namespace GasPipe

/-- Right-hand side $-B_z(p) \kappa \partial_x q$ of the isothermal Euler continuity equation. -/
noncomputable def continuityRHS (P : GasPipe) (p dqx : ℝ) : ℝ :=
  -bracketTerm P.zPoly p * P.kappa * dqx
/-- Definitional expansion of `GasPipe.continuityRHS`. -/
theorem continuityRHS_def (P : GasPipe) (p dqx : ℝ) :
    P.continuityRHS p dqx = -bracketTerm P.zPoly p * P.kappa * dqx := by rfl

/-- Right-hand side
$A \partial_x p + \frac{\lambda}{2 D} \kappa z(p) \frac{q|q|}{p}
  + \delta h \frac{g}{\kappa} \frac{p}{z(p)}$
of the isothermal Euler momentum equation for pipe `P`. -/
noncomputable def momentumRHS (P : GasPipe) (p q dpx : ℝ) : ℝ :=
  P.area * dpx +
    P.friction / (2 * P.diameter) * P.kappa * P.zEval p * (IsothermalFlow.signedSq q / p) +
    P.secantSlope * (P.gravity / P.kappa) * (p / P.zEval p)
/-- Definitional expansion of `GasPipe.momentumRHS`. -/
theorem momentumRHS_def (P : GasPipe) (p q dpx : ℝ) :
    P.momentumRHS p q dpx = P.area * dpx +
      P.friction / (2 * P.diameter) * P.kappa * P.zEval p * (IsothermalFlow.signedSq q / p) +
      P.secantSlope * (P.gravity / P.kappa) * (p / P.zEval p) := by rfl

/-- Right-hand side
$A \partial_x p + \frac{\lambda}{2 D} q |\bar v| + \delta h \frac{g}{\kappa} \frac{p}{z(p)}$
of the velocity-linearized momentum equation for pipe `P`. -/
noncomputable def linearizedMomentumRHS (P : GasPipe) (vBarAbs p q dpx : ℝ) : ℝ :=
  P.area * dpx + P.friction / (2 * P.diameter) * (q * vBarAbs) +
    P.secantSlope * (P.gravity / P.kappa) * (p / P.zEval p)
/-- Definitional expansion of `GasPipe.linearizedMomentumRHS`. -/
theorem linearizedMomentumRHS_def (P : GasPipe) (vBarAbs p q dpx : ℝ) :
    P.linearizedMomentumRHS vBarAbs p q dpx = P.area * dpx +
      P.friction / (2 * P.diameter) * (q * vBarAbs) +
      P.secantSlope * (P.gravity / P.kappa) * (p / P.zEval p) := by rfl

/-- Classical solution predicate on `[0, P.length] × I` for the isothermal Euler pipe PDE with
time-scaling switch `χ` (`χ = 1` for ISO2, `χ = 0` for ISO3). When `χ = 0`, no time derivative of
`q` is required. -/
def IsIsothermalEulerSolOn (P : GasPipe) (χ : ℝ) (I : Set ℝ) (p q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, ∃ dpDt dqDt dpDx dqDx : ℝ,
    HasDerivWithinAt (fun τ ↦ p x τ) dpDt I t ∧
    (χ ≠ 0 → HasDerivWithinAt (fun τ ↦ q x τ) dqDt I t) ∧
    HasDerivWithinAt (fun ξ ↦ p ξ t) dpDx (Set.Icc 0 P.length) x ∧
    HasDerivWithinAt (fun ξ ↦ q ξ t) dqDx (Set.Icc 0 P.length) x ∧
    dpDt = P.continuityRHS (p x t) dqDx ∧ χ * dqDt = P.momentumRHS (p x t) (q x t) dpDx

@[simp, grind =]
theorem isIsothermalEulerSolOn_iff (P : GasPipe) (χ : ℝ) (I : Set ℝ) (p q : ℝ → ℝ → ℝ) :
    P.IsIsothermalEulerSolOn χ I p q ↔
      ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, ∃ dpDt dqDt dpDx dqDx : ℝ,
        HasDerivWithinAt (fun τ ↦ p x τ) dpDt I t ∧
        (χ ≠ 0 → HasDerivWithinAt (fun τ ↦ q x τ) dqDt I t) ∧
        HasDerivWithinAt (fun ξ ↦ p ξ t) dpDx (Set.Icc 0 P.length) x ∧
        HasDerivWithinAt (fun ξ ↦ q ξ t) dqDx (Set.Icc 0 P.length) x ∧
        dpDt = P.continuityRHS (p x t) dqDx ∧ χ * dqDt = P.momentumRHS (p x t) (q x t) dpDx :=
  by rfl

/-- Solution predicate on `[0, P.length] × I` for the velocity-linearized pipe PDE with
prescribed velocity profile `vBar`. -/
def IsLinearizedPipeSolOn (P : GasPipe) (vBar : ℝ → ℝ → ℝ) (I : Set ℝ)
    (p q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, ∃ dpDt dpDx dqDx : ℝ,
    HasDerivWithinAt (fun τ ↦ p x τ) dpDt I t ∧
    HasDerivWithinAt (fun ξ ↦ p ξ t) dpDx (Set.Icc 0 P.length) x ∧
    HasDerivWithinAt (fun ξ ↦ q ξ t) dqDx (Set.Icc 0 P.length) x ∧
    dpDt = P.continuityRHS (p x t) dqDx ∧
    0 = P.linearizedMomentumRHS |vBar x t| (p x t) (q x t) dpDx

@[simp, grind =]
theorem isLinearizedPipeSolOn_iff (P : GasPipe) (vBar : ℝ → ℝ → ℝ) (I : Set ℝ)
    (p q : ℝ → ℝ → ℝ) :
    P.IsLinearizedPipeSolOn vBar I p q ↔
      ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, ∃ dpDt dpDx dqDx : ℝ,
        HasDerivWithinAt (fun τ ↦ p x τ) dpDt I t ∧
        HasDerivWithinAt (fun ξ ↦ p ξ t) dpDx (Set.Icc 0 P.length) x ∧
        HasDerivWithinAt (fun ξ ↦ q ξ t) dqDx (Set.Icc 0 P.length) x ∧
        dpDt = P.continuityRHS (p x t) dqDx ∧
        0 = P.linearizedMomentumRHS |vBar x t| (p x t) (q x t) dpDx := by rfl

/-- Equivalence between the `χ = 0` isothermal Euler PDE and the velocity-linearized pipe PDE
when `P.IsRealGasState (p x t) (q x t) (ρ x t) (vBar x t)` holds pointwise with positive diameter,
gas constant, temperature, pressure, density, and gas factor. -/
theorem isIsothermalEulerSolOn_zero_iff_isLinearizedPipeSolOn
    {P : GasPipe} {I : Set ℝ} {p q ρ vBar : ℝ → ℝ → ℝ}
    (hD : 0 < P.diameter) (hR : 0 < P.gasConst) (hT : 0 < P.temperature)
    (hp_pos : ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, 0 < p x t)
    (hρ_pos : ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, 0 < ρ x t)
    (hz_pos : ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, 0 < P.zEval (p x t))
    (hstate : ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I,
      P.IsRealGasState (p x t) (q x t) (ρ x t) (vBar x t)) :
    P.IsIsothermalEulerSolOn 0 I p q ↔ P.IsLinearizedPipeSolOn vBar I p q := by
  have hmom_eq : ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, ∀ dpDx : ℝ,
      P.momentumRHS (p x t) (q x t) dpDx =
        P.linearizedMomentumRHS |vBar x t| (p x t) (q x t) dpDx := by
    intro x hx t ht dpDx
    rw [momentumRHS_def, linearizedMomentumRHS_def,
      frictionTerm_eq_of_isRealGasState hD hR hT (hp_pos x hx t ht)
        (hρ_pos x hx t ht) (hz_pos x hx t ht) (hstate x hx t ht)]
  constructor
  · intro h x hx t ht
    obtain ⟨dpDt, _, dpDx, dqDx, hpt, _, hpx, hqx, hcont, hmom⟩ := h x hx t ht
    rw [zero_mul, hmom_eq x hx t ht dpDx] at hmom
    exact ⟨dpDt, dpDx, dqDx, hpt, hpx, hqx, hcont, hmom⟩
  · intro h x hx t ht
    obtain ⟨dpDt, dpDx, dqDx, hpt, hpx, hqx, hcont, hmom⟩ := h x hx t ht
    refine ⟨dpDt, 0, dpDx, dqDx, hpt, (fun h0 ↦ absurd rfl h0), hpx, hqx, hcont, ?_⟩
    rw [zero_mul, hmom_eq x hx t ht dpDx]
    exact hmom

private lemma continuityRHS_constGasFactor (P : GasPipe) {z₀ : ℝ}
    (hz : P.zPoly = constGasFactor z₀) (hz₀ : z₀ ≠ 0) (p dqx : ℝ) :
    P.continuityRHS p dqx = -z₀ * P.kappa * dqx := by
  rw [continuityRHS_def, hz, bracketTerm_def]
  simp only [constGasFactor_eval, derivative_constGasFactor, Polynomial.eval_zero, mul_zero,
    sub_zero]
  rw [show z₀ ^ 2 / z₀ = z₀ by rw [sq, mul_div_cancel_right₀ _ hz₀]]

/-- Additivity of `IsLinearizedPipeSolOn` under a nonzero constant real gas factor $z(p) = z_0$. -/
theorem isLinearizedPipeSolOn_add {P : GasPipe} {z₀ : ℝ}
    (hz : P.zPoly = constGasFactor z₀) (hz₀ : z₀ ≠ 0)
    {vBar : ℝ → ℝ → ℝ} {I : Set ℝ} {p₁ q₁ p₂ q₂ : ℝ → ℝ → ℝ}
    (h₁ : P.IsLinearizedPipeSolOn vBar I p₁ q₁)
    (h₂ : P.IsLinearizedPipeSolOn vBar I p₂ q₂) :
    P.IsLinearizedPipeSolOn vBar I (p₁ + p₂) (q₁ + q₂) := by
  intro x hx t ht
  obtain ⟨dpDt₁, dpDx₁, dqDx₁, hpt₁, hpx₁, hqx₁, hcont₁, hmom₁⟩ := h₁ x hx t ht
  obtain ⟨dpDt₂, dpDx₂, dqDx₂, hpt₂, hpx₂, hqx₂, hcont₂, hmom₂⟩ := h₂ x hx t ht
  refine ⟨dpDt₁ + dpDt₂, dpDx₁ + dpDx₂, dqDx₁ + dqDx₂,
    hpt₁.add hpt₂, hpx₁.add hpx₂, hqx₁.add hqx₂, ?_, ?_⟩
  · rw [continuityRHS_constGasFactor P hz hz₀] at hcont₁ hcont₂ ⊢
    rw [hcont₁, hcont₂]
    ring
  · simp only [Pi.add_apply, linearizedMomentumRHS_def, zEval_def, hz, constGasFactor_eval]
      at hmom₁ hmom₂ ⊢
    have hsum :
        P.area * (dpDx₁ + dpDx₂) +
            P.friction / (2 * P.diameter) * ((q₁ x t + q₂ x t) * |vBar x t|) +
            P.secantSlope * (P.gravity / P.kappa) * ((p₁ x t + p₂ x t) / z₀) =
          (P.area * dpDx₁ + P.friction / (2 * P.diameter) * (q₁ x t * |vBar x t|) +
            P.secantSlope * (P.gravity / P.kappa) * (p₁ x t / z₀)) +
          (P.area * dpDx₂ + P.friction / (2 * P.diameter) * (q₂ x t * |vBar x t|) +
            P.secantSlope * (P.gravity / P.kappa) * (p₂ x t / z₀)) := by
      ring
    rw [hsum, ← hmom₁, ← hmom₂, add_zero]

/-- Scalar homogeneity of `IsLinearizedPipeSolOn` under a nonzero constant real gas factor
$z(p) = z_0$. -/
theorem isLinearizedPipeSolOn_smul {P : GasPipe} {z₀ : ℝ}
    (hz : P.zPoly = constGasFactor z₀) (hz₀ : z₀ ≠ 0)
    {vBar : ℝ → ℝ → ℝ} {I : Set ℝ} (c : ℝ) {p q : ℝ → ℝ → ℝ}
    (h : P.IsLinearizedPipeSolOn vBar I p q) :
    P.IsLinearizedPipeSolOn vBar I (c • p) (c • q) := by
  intro x hx t ht
  obtain ⟨dpDt, dpDx, dqDx, hpt, hpx, hqx, hcont, hmom⟩ := h x hx t ht
  refine ⟨c * dpDt, c * dpDx, c * dqDx, hpt.const_mul c, hpx.const_mul c, hqx.const_mul c,
    ?_, ?_⟩
  · rw [continuityRHS_constGasFactor P hz hz₀] at hcont ⊢
    rw [hcont]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, linearizedMomentumRHS_def, zEval_def, hz,
      constGasFactor_eval] at hmom ⊢
    have hmul :
        P.area * (c * dpDx) +
            P.friction / (2 * P.diameter) * (c * q x t * |vBar x t|) +
            P.secantSlope * (P.gravity / P.kappa) * (c * p x t / z₀) =
          c * (P.area * dpDx + P.friction / (2 * P.diameter) * (q x t * |vBar x t|) +
            P.secantSlope * (P.gravity / P.kappa) * (p x t / z₀)) := by
      ring
    rw [hmul, ← hmom, mul_zero]

/-! ### 5. Spatial Discretizations and Flow-Pressure Sensitivities -/

/-- Left-right spatial discretization of the pipe equations on time set `I`. -/
def IsLeftRightODESolOn (P : GasPipe) (I : Set ℝ) (pL pR qL qR : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∃ dpR : ℝ, HasDerivWithinAt pR dpR I t ∧
    dpR = P.continuityRHS (pR t) ((qR t - qL t) / P.length) ∧
    0 = P.momentumRHS (pL t) (qL t) ((pR t - pL t) / P.length)

@[simp, grind =]
theorem isLeftRightODESolOn_iff (P : GasPipe) (I : Set ℝ) (pL pR qL qR : ℝ → ℝ) :
    P.IsLeftRightODESolOn I pL pR qL qR ↔
      ∀ t ∈ I, ∃ dpR : ℝ, HasDerivWithinAt pR dpR I t ∧
        dpR = P.continuityRHS (pR t) ((qR t - qL t) / P.length) ∧
        0 = P.momentumRHS (pL t) (qL t) ((pR t - pL t) / P.length) := by rfl

/-- Trapezoidal spatial discretization of the pipe equations on time set `I`. -/
def IsTrapezoidalODESolOn (P : GasPipe) (I : Set ℝ) (pL pR qL qR : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∃ dpL dpR : ℝ, HasDerivWithinAt pL dpL I t ∧ HasDerivWithinAt pR dpR I t ∧
    dpR + dpL = -(bracketTerm P.zPoly (pL t) + bracketTerm P.zPoly (pR t)) * P.kappa *
      ((qR t - qL t) / P.length) ∧
    0 = P.area * ((pR t - pL t) / P.length) +
      P.friction / (2 * P.diameter) * P.kappa *
        (P.zEval (pL t) * (IsothermalFlow.signedSq (qL t) / pL t) +
          P.zEval (pR t) * (IsothermalFlow.signedSq (qR t) / pR t)) +
      P.secantSlope * (P.gravity / P.kappa) *
        (pL t / P.zEval (pL t) + pR t / P.zEval (pR t))

@[simp, grind =]
theorem isTrapezoidalODESolOn_iff (P : GasPipe) (I : Set ℝ) (pL pR qL qR : ℝ → ℝ) :
    P.IsTrapezoidalODESolOn I pL pR qL qR ↔
      ∀ t ∈ I, ∃ dpL dpR : ℝ, HasDerivWithinAt pL dpL I t ∧ HasDerivWithinAt pR dpR I t ∧
        dpR + dpL = -(bracketTerm P.zPoly (pL t) + bracketTerm P.zPoly (pR t)) * P.kappa *
          ((qR t - qL t) / P.length) ∧
        0 = P.area * ((pR t - pL t) / P.length) +
          P.friction / (2 * P.diameter) * P.kappa *
            (P.zEval (pL t) * (IsothermalFlow.signedSq (qL t) / pL t) +
              P.zEval (pR t) * (IsothermalFlow.signedSq (qR t) / pR t)) +
          P.secantSlope * (P.gravity / P.kappa) *
            (pL t / P.zEval (pL t) + pR t / P.zEval (pR t)) := by rfl

/-- Space-continuous precursor DAE on `[0, P.length] × I` using endpoint secant differences. -/
def IsSpaceContinuousODESolOn (P : GasPipe) (I : Set ℝ) (p q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, ∃ dpDt : ℝ,
    HasDerivWithinAt (fun τ ↦ p x τ) dpDt I t ∧
    dpDt = P.continuityRHS (p x t) ((q P.length t - q 0 t) / P.length) ∧
    0 = P.momentumRHS (p x t) (q x t) ((p P.length t - p 0 t) / P.length)

@[simp, grind =]
theorem isSpaceContinuousODESolOn_iff (P : GasPipe) (I : Set ℝ) (p q : ℝ → ℝ → ℝ) :
    P.IsSpaceContinuousODESolOn I p q ↔
      ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ I, ∃ dpDt : ℝ,
        HasDerivWithinAt (fun τ ↦ p x τ) dpDt I t ∧
        dpDt = P.continuityRHS (p x t) ((q P.length t - q 0 t) / P.length) ∧
        0 = P.momentumRHS (p x t) (q x t) ((p P.length t - p 0 t) / P.length) := by rfl

private lemma neg_mul_div_pos_of_lt {B κ L qL qR : ℝ}
    (hB : 0 < B) (hκ : 0 < κ) (hL : 0 < L) (hq : qR < qL) :
    0 < -B * κ * ((qR - qL) / L) := by
  have hdiv : (qR - qL) / L < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hq) hL
  have hprod : 0 < B * κ := mul_pos hB hκ
  nlinarith

private lemma neg_mul_div_neg_of_lt {B κ L qL qR : ℝ}
    (hB : 0 < B) (hκ : 0 < κ) (hL : 0 < L) (hq : qL < qR) :
    -B * κ * ((qR - qL) / L) < 0 := by
  have hdiv : 0 < (qR - qL) / L := div_pos (sub_pos.mpr hq) hL
  have hprod : 0 < B * κ := mul_pos hB hκ
  nlinarith

/-- Sensitivity for `IsSpaceContinuousODESolOn`: `q P.length t < q 0 t` implies `0 < dp`. -/
theorem deriv_pos_of_isSpaceContinuousODESolOn {P : GasPipe} {I : Set ℝ} {p q : ℝ → ℝ → ℝ}
    {x t dp : ℝ} (hsol : P.IsSpaceContinuousODESolOn I p q)
    (hx : x ∈ Set.Icc 0 P.length) (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hderiv : HasDerivWithinAt (fun τ ↦ p x τ) dp I t) (hB : 0 < bracketTerm P.zPoly (p x t))
    (hκ : 0 < P.kappa) (hL : 0 < P.length) (hq : q P.length t < q 0 t) : 0 < dp := by
  obtain ⟨dpDt, hdpDt, hcont, _⟩ := hsol x hx t ht
  rw [show dp = dpDt by rw [← hderiv.derivWithin hI, ← hdpDt.derivWithin hI], hcont,
    continuityRHS_def]
  exact neg_mul_div_pos_of_lt hB hκ hL hq

/-- Sensitivity for `IsSpaceContinuousODESolOn`: `q 0 t < q P.length t` implies `dp < 0`. -/
theorem deriv_neg_of_isSpaceContinuousODESolOn {P : GasPipe} {I : Set ℝ} {p q : ℝ → ℝ → ℝ}
    {x t dp : ℝ} (hsol : P.IsSpaceContinuousODESolOn I p q)
    (hx : x ∈ Set.Icc 0 P.length) (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hderiv : HasDerivWithinAt (fun τ ↦ p x τ) dp I t) (hB : 0 < bracketTerm P.zPoly (p x t))
    (hκ : 0 < P.kappa) (hL : 0 < P.length) (hq : q 0 t < q P.length t) : dp < 0 := by
  obtain ⟨dpDt, hdpDt, hcont, _⟩ := hsol x hx t ht
  rw [show dp = dpDt by rw [← hderiv.derivWithin hI, ← hdpDt.derivWithin hI], hcont,
    continuityRHS_def]
  exact neg_mul_div_neg_of_lt hB hκ hL hq

/-- Sensitivity for `IsLeftRightODESolOn`: `qR t < qL t` implies `0 < dpR`. -/
theorem derivR_pos_of_isLeftRightODESolOn {P : GasPipe} {I : Set ℝ} {pL pR qL qR : ℝ → ℝ}
    {t dpR : ℝ} (hsol : P.IsLeftRightODESolOn I pL pR qL qR) (ht : t ∈ I)
    (hI : UniqueDiffWithinAt ℝ I t) (hderiv : HasDerivWithinAt pR dpR I t)
    (hB : 0 < bracketTerm P.zPoly (pR t)) (hκ : 0 < P.kappa) (hL : 0 < P.length)
    (hq : qR t < qL t) : 0 < dpR := by
  obtain ⟨dpR', hdpR', hcont, _⟩ := hsol t ht
  rw [show dpR = dpR' by rw [← hderiv.derivWithin hI, ← hdpR'.derivWithin hI], hcont,
    continuityRHS_def]
  exact neg_mul_div_pos_of_lt hB hκ hL hq

/-- Sensitivity for `IsLeftRightODESolOn`: `qL t < qR t` implies `dpR < 0`. -/
theorem derivR_neg_of_isLeftRightODESolOn {P : GasPipe} {I : Set ℝ} {pL pR qL qR : ℝ → ℝ}
    {t dpR : ℝ} (hsol : P.IsLeftRightODESolOn I pL pR qL qR) (ht : t ∈ I)
    (hI : UniqueDiffWithinAt ℝ I t) (hderiv : HasDerivWithinAt pR dpR I t)
    (hB : 0 < bracketTerm P.zPoly (pR t)) (hκ : 0 < P.kappa) (hL : 0 < P.length)
    (hq : qL t < qR t) : dpR < 0 := by
  obtain ⟨dpR', hdpR', hcont, _⟩ := hsol t ht
  rw [show dpR = dpR' by rw [← hderiv.derivWithin hI, ← hdpR'.derivWithin hI], hcont,
    continuityRHS_def]
  exact neg_mul_div_neg_of_lt hB hκ hL hq

/-- Sensitivity for `IsTrapezoidalODESolOn`: `qR t < qL t` implies `0 < dpL + dpR`. -/
theorem derivSum_pos_of_isTrapezoidalODESolOn {P : GasPipe} {I : Set ℝ} {pL pR qL qR : ℝ → ℝ}
    {t dpL dpR : ℝ} (hsol : P.IsTrapezoidalODESolOn I pL pR qL qR) (ht : t ∈ I)
    (hI : UniqueDiffWithinAt ℝ I t) (hderivL : HasDerivWithinAt pL dpL I t)
    (hderivR : HasDerivWithinAt pR dpR I t) (hBL : 0 < bracketTerm P.zPoly (pL t))
    (hBR : 0 < bracketTerm P.zPoly (pR t)) (hκ : 0 < P.kappa) (hL : 0 < P.length)
    (hq : qR t < qL t) : 0 < dpL + dpR := by
  obtain ⟨dpL', dpR', hdpL', hdpR', hcont, _⟩ := hsol t ht
  rw [show dpL = dpL' by rw [← hderivL.derivWithin hI, ← hdpL'.derivWithin hI],
    show dpR = dpR' by rw [← hderivR.derivWithin hI, ← hdpR'.derivWithin hI], add_comm, hcont]
  exact neg_mul_div_pos_of_lt (add_pos hBL hBR) hκ hL hq

/-- Sensitivity for `IsTrapezoidalODESolOn`: `qL t < qR t` implies `dpL + dpR < 0`. -/
theorem derivSum_neg_of_isTrapezoidalODESolOn {P : GasPipe} {I : Set ℝ} {pL pR qL qR : ℝ → ℝ}
    {t dpL dpR : ℝ} (hsol : P.IsTrapezoidalODESolOn I pL pR qL qR) (ht : t ∈ I)
    (hI : UniqueDiffWithinAt ℝ I t) (hderivL : HasDerivWithinAt pL dpL I t)
    (hderivR : HasDerivWithinAt pR dpR I t) (hBL : 0 < bracketTerm P.zPoly (pL t))
    (hBR : 0 < bracketTerm P.zPoly (pR t)) (hκ : 0 < P.kappa) (hL : 0 < P.length)
    (hq : qL t < qR t) : dpL + dpR < 0 := by
  obtain ⟨dpL', dpR', hdpL', hdpR', hcont, _⟩ := hsol t ht
  rw [show dpL = dpL' by rw [← hderivL.derivWithin hI, ← hdpL'.derivWithin hI],
    show dpR = dpR' by rw [← hderivR.derivWithin hI, ← hdpR'.derivWithin hI], add_comm, hcont]
  exact neg_mul_div_neg_of_lt (add_pos hBL hBR) hκ hL hq

end GasPipe

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def downhillPipe (p₀ : ℝ) : GasPipe where
  length := 1; diameter := 1; roughness := 1; gasConst := 1; temperature := 1; gravity := 1
  heightLeft := PipeFlow.nikuradseFriction 1 / 2 * (1 / PipeFlow.crossSectionArea 1) ^ 2 / p₀ ^ 2
  heightRight := 0; zPoly := constGasFactor 1

private lemma downhillPipe_isPhysical (p₀ : ℝ) : (downhillPipe p₀).IsPhysical := by
  rw [GasPipe.isPhysical_iff]; dsimp [downhillPipe]; norm_num

private lemma downhillPipe_momentumRHS_zero {p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    (downhillPipe p₀).momentumRHS p₀ 1 0 = 0 := by
  rw [GasPipe.momentumRHS_def, GasPipe.kappa_def, GasPipe.area_def, GasPipe.friction_def,
    GasPipe.secantSlope_def, GasPipe.zEval_def]
  dsimp [downhillPipe]
  have hA : PipeFlow.crossSectionArea 1 ≠ 0 := (PipeFlow.crossSectionArea_pos (by norm_num)).ne'
  simp only [constGasFactor_eval, IsothermalFlow.signedSq_def]
  norm_num; field_simp [hA, hp₀]; ring

private lemma downhillPipe_isIsothermalEulerSolOn_const (χ : ℝ) {p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    (downhillPipe p₀).IsIsothermalEulerSolOn χ (Set.Icc 0 1) (fun _ _ ↦ p₀) (fun _ _ ↦ 1) := by
  intro x _ t _
  refine ⟨0, 0, 0, 0, hasDerivWithinAt_const t (Set.Icc 0 1) p₀,
    fun _ ↦ hasDerivWithinAt_const t (Set.Icc 0 1) 1,
    hasDerivWithinAt_const x (Set.Icc 0 (downhillPipe p₀).length) p₀,
    hasDerivWithinAt_const x (Set.Icc 0 (downhillPipe p₀).length) 1,
    by simp [GasPipe.continuityRHS_def], ?_⟩
  rw [mul_zero]
  exact (downhillPipe_momentumRHS_zero hp₀).symm

private noncomputable def flatPipe : GasPipe where
  length := 1; diameter := 1; roughness := 1; gasConst := 1; temperature := 1
  gravity := 1; heightLeft := 0; heightRight := 0; zPoly := constGasFactor 1

private lemma flatPipe_isPhysical : flatPipe.IsPhysical := by
  rw [GasPipe.isPhysical_iff]; dsimp [flatPipe]; norm_num

/-- Non-vacuity witness for `IsIsothermalEulerSolOn P 0` (ISO3) with positive pressure and flow. -/
theorem exists_isIsothermalEulerSolOn_zero :
    ∃ (P : GasPipe) (p q : ℝ → ℝ → ℝ), P.IsPhysical ∧ (∀ x t, 0 < p x t) ∧
      (∀ x t, 0 < q x t) ∧ P.IsIsothermalEulerSolOn 0 (Set.Icc 0 1) p q :=
  ⟨downhillPipe 1, fun _ _ ↦ 1, fun _ _ ↦ 1, downhillPipe_isPhysical 1,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    downhillPipe_isIsothermalEulerSolOn_const 0 one_ne_zero⟩

/-- Non-vacuity witness for `IsIsothermalEulerSolOn P 1` (ISO2) with positive pressure and flow. -/
theorem exists_isIsothermalEulerSolOn_one :
    ∃ (P : GasPipe) (p q : ℝ → ℝ → ℝ), P.IsPhysical ∧ (∀ x t, 0 < p x t) ∧
      (∀ x t, 0 < q x t) ∧ P.IsIsothermalEulerSolOn 1 (Set.Icc 0 1) p q :=
  ⟨downhillPipe 1, fun _ _ ↦ 1, fun _ _ ↦ 1, downhillPipe_isPhysical 1,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    downhillPipe_isIsothermalEulerSolOn_const 1 one_ne_zero⟩

/-- Non-vacuity witness for `IsLinearizedPipeSolOn` on a physical horizontal pipe with a
strictly decreasing linear pressure profile $p(x, t) = (c + 1) - c x$ and flow `q = 1`. -/
theorem exists_isLinearizedPipeSolOn :
    ∃ (P : GasPipe) (vBar p q : ℝ → ℝ → ℝ), P.IsPhysical ∧
      (∀ x ∈ Set.Icc 0 P.length, ∀ t, 0 < p x t) ∧ (∀ x t, 0 < q x t) ∧
      p P.length 0 < p 0 0 ∧ P.IsLinearizedPipeSolOn vBar (Set.Icc 0 1) p q := by
  let c : ℝ := flatPipe.friction / (2 * flatPipe.diameter) / flatPipe.area
  have hD : flatPipe.diameter = 1 := rfl
  have hL : flatPipe.length = 1 := rfl
  have hA_pos : 0 < flatPipe.area := GasPipe.area_pos flatPipe_isPhysical
  have hf_pos : 0 < flatPipe.friction := GasPipe.friction_pos flatPipe_isPhysical
  have hc_pos : 0 < c := by dsimp [c]; rw [hD]; positivity
  refine ⟨flatPipe, fun _ _ ↦ 1, fun x _ ↦ (c + 1) - c * x, fun _ _ ↦ 1,
    flatPipe_isPhysical, ?_, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · intro x hx t
    have hx1 : x ≤ 1 := by simpa [hL] using hx.2
    nlinarith [hx.1]
  · rw [hL]; linarith
  · intro x _ t _
    have hlin :
        HasDerivWithinAt (fun ξ ↦ (c + 1) - c * ξ) (-c) (Set.Icc 0 flatPipe.length) x := by
      have h1 : HasDerivWithinAt (fun ξ ↦ c * ξ) c (Set.Icc 0 flatPipe.length) x := by
        simpa using (hasDerivWithinAt_id x (Set.Icc 0 flatPipe.length)).const_mul c
      simpa using h1.const_sub (c + 1)
    refine ⟨0, -c, 0, hasDerivWithinAt_const t (Set.Icc 0 1) ((c + 1) - c * x),
      hlin, hasDerivWithinAt_const x (Set.Icc 0 flatPipe.length) 1,
      by simp [GasPipe.continuityRHS_def], ?_⟩
    have hh : flatPipe.secantSlope = 0 := by rw [GasPipe.secantSlope_def]; simp [flatPipe]
    rw [GasPipe.linearizedMomentumRHS_def, hh]
    simp only [abs_one, mul_one, zero_mul, add_zero]
    dsimp [c]; rw [hD]; field_simp [hA_pos.ne']; ring

/-- Non-vacuity witness for `IsLeftRightODESolOn` with positive pressure and `pR t < pL t`. -/
theorem exists_isLeftRightODESolOn :
    ∃ (P : GasPipe) (pL pR qL qR : ℝ → ℝ), P.IsPhysical ∧ (∀ t, 0 < pL t) ∧
      (∀ t, 0 < pR t) ∧ (∀ t, pR t < pL t) ∧ (∀ t, 0 < qL t) ∧
      P.IsLeftRightODESolOn (Set.Icc 0 1) pL pR qL qR := by
  let L₀ : ℝ := 4 * PipeFlow.crossSectionArea 1 ^ 2 / PipeFlow.nikuradseFriction 1
  let P : GasPipe :=
    { length := L₀, diameter := 1, roughness := 1, gasConst := 1, temperature := 1,
      gravity := 1, heightLeft := 0, heightRight := 0, zPoly := constGasFactor 1 }
  have hA_pos : 0 < PipeFlow.crossSectionArea 1 := PipeFlow.crossSectionArea_pos (by norm_num)
  have hf_pos : 0 < PipeFlow.nikuradseFriction 1 :=
    PipeFlow.nikuradseFriction_pos (by norm_num) (by norm_num)
  have hP : P.IsPhysical := by
    rw [GasPipe.isPhysical_iff]
    refine ⟨by dsimp [P, L₀]; positivity, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  refine ⟨P, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    hP, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  intro t _
  refine ⟨0, hasDerivWithinAt_const t (Set.Icc 0 1) 1, by simp [GasPipe.continuityRHS_def], ?_⟩
  rw [GasPipe.momentumRHS_def, GasPipe.kappa_def, GasPipe.area_def, GasPipe.friction_def,
    GasPipe.secantSlope_def, GasPipe.zEval_def]
  simp only [P, L₀, constGasFactor_eval, IsothermalFlow.signedSq_def]
  norm_num; field_simp [hA_pos.ne', hf_pos.ne']; ring

/-- Non-vacuity witness for `IsTrapezoidalODESolOn` with positive pressure and flow. -/
theorem exists_isTrapezoidalODESolOn :
    ∃ (P : GasPipe) (pL pR qL qR : ℝ → ℝ), P.IsPhysical ∧ (∀ t, 0 < pL t) ∧
      (∀ t, 0 < pR t) ∧ (∀ t, 0 < qL t) ∧
      P.IsTrapezoidalODESolOn (Set.Icc 0 1) pL pR qL qR := by
  refine ⟨downhillPipe 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    downhillPipe_isPhysical 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, ?_⟩
  intro t _
  refine ⟨0, 0, hasDerivWithinAt_const t (Set.Icc 0 1) 1,
    hasDerivWithinAt_const t (Set.Icc 0 1) 1, by simp, ?_⟩
  rw [GasPipe.secantSlope_def, GasPipe.zEval_def, GasPipe.kappa_def,
    GasPipe.area_def, GasPipe.friction_def]
  dsimp [downhillPipe]
  have hA : PipeFlow.crossSectionArea 1 ≠ 0 := (PipeFlow.crossSectionArea_pos (by norm_num)).ne'
  simp only [constGasFactor_eval, IsothermalFlow.signedSq_def]
  norm_num; field_simp [hA]; ring

/-- Non-vacuity witness for `IsSpaceContinuousODESolOn` with positive pressure and flow. -/
theorem exists_isSpaceContinuousODESolOn :
    ∃ (P : GasPipe) (p q : ℝ → ℝ → ℝ), P.IsPhysical ∧ (∀ x t, 0 < p x t) ∧
      (∀ x t, 0 < q x t) ∧ P.IsSpaceContinuousODESolOn (Set.Icc 0 1) p q := by
  refine ⟨downhillPipe 1, fun _ _ ↦ 1, fun _ _ ↦ 1, downhillPipe_isPhysical 1,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩
  intro _ _ t _
  refine ⟨0, hasDerivWithinAt_const t (Set.Icc 0 1) 1, by simp [GasPipe.continuityRHS_def], ?_⟩
  simpa [GasPipe.momentumRHS_def] using (downhillPipe_momentumRHS_zero one_ne_zero).symm


end Witnesses

end Papers.arxiv_2112_09622

end
