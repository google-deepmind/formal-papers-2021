module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.OUIntegrals
public import Papers.arxiv_2101_03446.ShiftedODEProcess
public import Papers.arxiv_2101_03446.GibbsMeasure

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Probability.StrongLaw

/-!
# Derivative-Free Numerical Schemes and Quasi-Symplecticity

Formalizes every numerical method, splitting derivation, quasi-symplectic Jacobian determinant,
and strong-error Monte Carlo estimator defined across Section 1.2, Sections 3.3–3.4, Section 4,
Section 5, and Section 7 of `arXiv:2101.03446`:

* **SORT method (`def:sort_method`, Section 3.3)**: `sortStep`, `sortChain`, and exact reduction
  to the simplified 3-stage Nyström/Runge–Kutta scheme (`sortStepZero`) in the frictionless
  noiseless limit `γ = 0, σ = 0` (`L683–687`).
* **SOFA method (`def:sofa_method`, Section 3.4)**: Forest–Ruth parameter `sofaPhi`, exact flow
  operators `sofaFlowA` and `sofaFlowB`, `sofaStep`, `sofaChain`, exact Forest–Ruth 7-stage
  operator-splitting factorization (`L706`), and constant phase-volume Jacobian determinant
  `det D(sofaStep) = exp (-γ * d * h)` on `ℝ^{2d}` (`L714–719`, showing quasi-symplecticity in
  the sense of Milstein–Tretyakov; note the `d`-dimensional trace/determinant exponent `d` on
  scalar blocks `e^{c} I_d`).
* **Log-ODE method (`def:logODE`, Section 4)**: `logOdeField`, `logOdeFlow`, `logOdeStep`,
  `logOdeChain`, and exact equivalence to the shifted ODE method at `K_n = 0` (`L782`, `L852`).
* **Strang splitting (`def:strang`), OBABO (`def:OBABO`), randomized midpoint
  (`def:randomized_midpoint`), left-point (`def:left_point`), and SORT-midpoint (`Section 7`)**:
  step maps and discrete chains driven by `ouWienerInt` and `ouDoubleInt`.
* **Strong error Monte Carlo estimator (`Section 5`, `eq:strong_estimator`)**:
  `strongErrorEstimator`, `strongErrorLimit`, and strong-law almost-sure convergence
  `tendsto_strongErrorEstimator_ae`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section ExponentialKernels

/-- Continuous extension of `(1 - e^{-x}) / x`, taking value `1` at `x = 0`. -/
noncomputable def expPhi1 (x : ℝ) : ℝ :=
  if x = 0 then 1 else (1 - Real.exp (-x)) / x

/-- Continuous extension of `(e^{-x} + x - 1) / x^2`, taking value `1 / 2` at `x = 0`. -/
noncomputable def expPhi2 (x : ℝ) : ℝ :=
  if x = 0 then 1 / 2 else (Real.exp (-x) + x - 1) / x ^ 2

@[simp]
lemma expPhi1_zero : expPhi1 0 = 1 := by simp [expPhi1]

@[simp]
lemma expPhi2_zero : expPhi2 0 = 1 / 2 := by simp [expPhi2]

lemma expPhi1_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    expPhi1 x = (1 - Real.exp (-x)) / x := by
  simp [expPhi1, hx]

lemma expPhi2_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    expPhi2 x = (Real.exp (-x) + x - 1) / x ^ 2 := by
  simp [expPhi2, hx]

lemma mul_expPhi1_eq {γ h : ℝ} (hγ : γ ≠ 0) (hh : h ≠ 0) :
    h * expPhi1 (γ * h) = (1 - Real.exp (-γ * h)) / γ := by
  have hγh : γ * h ≠ 0 := mul_ne_zero hγ hh
  rw [expPhi1_of_ne_zero hγh, neg_mul]
  field_simp

lemma div_expPhi1_eq {γ h : ℝ} (hγ : γ ≠ 0) (hh : h ≠ 0) :
    expPhi1 (γ * h) = (1 - Real.exp (-γ * h)) / (γ * h) := by
  rw [expPhi1_of_ne_zero (mul_ne_zero hγ hh), neg_mul]

lemma sq_mul_expPhi2_eq {γ h : ℝ} (hγ : γ ≠ 0) (hh : h ≠ 0) :
    h ^ 2 * expPhi2 (γ * h) = (Real.exp (-γ * h) + γ * h - 1) / γ ^ 2 := by
  have hγh : γ * h ≠ 0 := mul_ne_zero hγ hh
  rw [expPhi2_of_ne_zero hγh, neg_mul]
  field_simp

end ExponentialKernels

section SORTMethod

/-- One step of the **SORT method** (`def:sort_method`, Shifted ODE with Runge–Kutta-Three),
written with smooth `expPhi1` / `expPhi2` kernels so both `γ ≠ 0` (matching `L323–330` verbatim)
and the Hamiltonian limit `γ = 0` (`L683–687`) are defined simultaneously. -/
noncomputable def sortStep {d : ℕ} (γ σ u h : ℝ) (f : Euc d → ℝ)
    (W_n H_n K_n : Euc d) (z : Euc2 d) : Euc2 d :=
  let x := z 0
  let v := z 1
  let v1 := v + σ • (H_n + (6 : ℝ) • K_n)
  let c1_half := (h / 2) * expPhi1 ((1 / 2) * γ * h)
  let c2_half := (h / 2) ^ 2 * expPhi2 ((1 / 2) * γ * h)
  let x1 := x + c1_half • v1 - (c2_half * u) • gradient f x +
    ((c2_half / h) * σ) • (W_n - (12 : ℝ) • K_n)
  let c1 := h * expPhi1 (γ * h)
  let c2 := h ^ 2 * expPhi2 (γ * h)
  let x_next := x + c1 • v1 -
    c2 • (((1 / 3 : ℝ) * u) • gradient f x + ((2 / 3 : ℝ) * u) • gradient f x1) +
    ((c2 / h) * σ) • (W_n - (12 : ℝ) • K_n)
  let v2 := Real.exp (-γ * h) • v1 -
    ((1 / 6 : ℝ) * Real.exp (-γ * h) * u * h) • gradient f x -
    ((2 / 3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * γ * h) * u * h) • gradient f x1 -
    ((1 / 6 : ℝ) * u * h) • gradient f x_next +
    (expPhi1 (γ * h) * σ) • (W_n - (12 : ℝ) • K_n)
  let v_next := v2 - σ • (H_n - (6 : ℝ) • K_n)
  vec2 x_next v_next

/-- Discrete SORT chain `{(\overrightarrow{x}_n, \overrightarrow{v}_n)}_{n ≥ 0}` (`def:sort_method`)
with `σ = √(2 γ u)`. -/
noncomputable def sortChain {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 =>
      let h := stepSize t n
      let W_n := W (t (n + 1)) - W (t n)
      let H_n := brownianH W (t n) (t (n + 1))
      let K_n := brownianK W (t n) (t (n + 1))
      sortStep γ (sigmaVal γ u) u h f W_n H_n K_n (sortChain γ u f t W z₀ n)

/-- Exact literal formula of `sortStep` for `γ ≠ 0` and `h ≠ 0` (`def:sort_method`, `L323–330`). -/
theorem sortStep_eq_literal {d : ℕ} {γ σ u h : ℝ} (hγ : γ ≠ 0) (hh : h ≠ 0) (f : Euc d → ℝ)
    (W_n H_n K_n : Euc d) (z : Euc2 d) :
    sortStep γ σ u h f W_n H_n K_n z =
      let x := z 0
      let v := z 1
      let v1 := v + σ • (H_n + (6 : ℝ) • K_n)
      let x1 := x + ((1 - Real.exp (-(1 / 2 : ℝ) * γ * h)) / γ) • v1 -
        (((Real.exp (-(1 / 2 : ℝ) * γ * h) + (1 / 2 : ℝ) * γ * h - 1) / γ ^ 2) * u) •
          gradient f x +
        (((Real.exp (-(1 / 2 : ℝ) * γ * h) + (1 / 2 : ℝ) * γ * h - 1) / (γ ^ 2 * h)) * σ) •
          (W_n - (12 : ℝ) • K_n)
      let x_next := x + ((1 - Real.exp (-γ * h)) / γ) • v1 -
        ((Real.exp (-γ * h) + γ * h - 1) / γ ^ 2) •
          (((1 / 3 : ℝ) * u) • gradient f x + ((2 / 3 : ℝ) * u) • gradient f x1) +
        (((Real.exp (-γ * h) + γ * h - 1) / (γ ^ 2 * h)) * σ) • (W_n - (12 : ℝ) • K_n)
      let v2 := Real.exp (-γ * h) • v1 -
        ((1 / 6 : ℝ) * Real.exp (-γ * h) * u * h) • gradient f x -
        ((2 / 3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * γ * h) * u * h) • gradient f x1 -
        ((1 / 6 : ℝ) * u * h) • gradient f x_next +
        (((1 - Real.exp (-γ * h)) / (γ * h)) * σ) • (W_n - (12 : ℝ) • K_n)
      vec2 x_next (v2 - σ • (H_n - (6 : ℝ) • K_n)) := by
  have hγh : γ * h ≠ 0 := mul_ne_zero hγ hh
  have hγh2 : (1 / 2 : ℝ) * γ * h ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hγ) hh
  have hc1h : (h / 2) * expPhi1 ((1 / 2) * γ * h) =
      (1 - Real.exp (-(1 / 2 : ℝ) * γ * h)) / γ := by
    rw [expPhi1_of_ne_zero hγh2]
    have hex : -((1 / 2 : ℝ) * γ * h) = -(1 / 2 : ℝ) * γ * h := by ring
    rw [hex]
    field_simp
  have hc2h : (h / 2) ^ 2 * expPhi2 ((1 / 2) * γ * h) =
      (Real.exp (-(1 / 2 : ℝ) * γ * h) + (1 / 2 : ℝ) * γ * h - 1) / γ ^ 2 := by
    rw [expPhi2_of_ne_zero hγh2]
    have hex : -((1 / 2 : ℝ) * γ * h) = -(1 / 2 : ℝ) * γ * h := by ring
    rw [hex]
    field_simp
  have hc2h_div : (h / 2) ^ 2 * expPhi2 ((1 / 2) * γ * h) / h =
      (Real.exp (-(1 / 2 : ℝ) * γ * h) + (1 / 2 : ℝ) * γ * h - 1) / (γ ^ 2 * h) := by
    rw [hc2h, div_div]
  have hc1 : h * expPhi1 (γ * h) = (1 - Real.exp (-γ * h)) / γ := mul_expPhi1_eq hγ hh
  have hc2 : h ^ 2 * expPhi2 (γ * h) = (Real.exp (-γ * h) + γ * h - 1) / γ ^ 2 :=
    sq_mul_expPhi2_eq hγ hh
  have hc2_div : h ^ 2 * expPhi2 (γ * h) / h =
      (Real.exp (-γ * h) + γ * h - 1) / (γ ^ 2 * h) := by
    rw [hc2, div_div]
  have hv_phi : expPhi1 (γ * h) = (1 - Real.exp (-γ * h)) / (γ * h) := div_expPhi1_eq hγ hh
  dsimp only [sortStep]
  rw [hc1h, hc2h_div, hc2h, hc1, hc2_div, hc2, hv_phi]

/-- Simplified 3-stage Hamiltonian Runge–Kutta/Nyström scheme (`Section 3.3`, `L683–686`). -/
noncomputable def sortHamiltonianStep {d : ℕ} (u h : ℝ) (f : Euc d → ℝ) (z : Euc2 d) : Euc2 d :=
  let x := z 0
  let v := z 1
  let x_half := x + ((1 / 2 : ℝ) * h) • v - ((1 / 8 : ℝ) * u * h ^ 2) • gradient f x
  let x_next := x + h • v - ((1 / 6 : ℝ) * u * h ^ 2) • gradient f x -
    ((1 / 3 : ℝ) * u * h ^ 2) • gradient f x_half
  let v_next := v - ((1 / 6 : ℝ) * u * h) • gradient f x -
    ((2 / 3 : ℝ) * u * h) • gradient f x_half -
    ((1 / 6 : ℝ) * u * h) • gradient f x_next
  vec2 x_next v_next

/-- **Section 3.3 derivation identity (`L683–687`)**: when `γ = 0` and `σ = 0`, `sortStep`
reduces identically to the simplified third-order Runge–Kutta method `sortHamiltonianStep`. -/
theorem sortStep_zero_zero_eq_sortHamiltonianStep {d : ℕ} (u h : ℝ) (f : Euc d → ℝ)
    (W_n H_n K_n : Euc d) (z : Euc2 d) :
    sortStep 0 0 u h f W_n H_n K_n z = sortHamiltonianStep u h f z := by
  have hc1h : (h / 2) * expPhi1 ((1 / 2) * 0 * h) = (1 / 2 : ℝ) * h := by
    simp [expPhi1]; ring
  have hc2h : (h / 2) ^ 2 * expPhi2 ((1 / 2) * 0 * h) * u = (1 / 8 : ℝ) * u * h ^ 2 := by
    simp [expPhi2]; ring
  have hc1 : h * expPhi1 (0 * h) = h := by simp [expPhi1]
  have hc2 : h ^ 2 * expPhi2 (0 * h) = (1 / 2 : ℝ) * h ^ 2 := by simp [expPhi2]; ring
  apply vec2_ext
  · dsimp only [sortStep, sortHamiltonianStep]
    rw [hc1h, hc2h, hc1, hc2]
    simp only [zero_smul, add_zero, mul_zero, vec2_zero]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · dsimp only [sortStep, sortHamiltonianStep]
    rw [hc1h, hc2h, hc1, hc2]
    simp only [zero_mul, mul_zero, neg_zero, Real.exp_zero, mul_one, one_smul, zero_smul, add_zero,
      sub_zero, vec2_one]
    have hx_eq : z 0 + h • z 1 -
        ((1 / 2 : ℝ) * h ^ 2) •
          (((1 / 3 : ℝ) * u) • gradient f (z 0) +
            ((2 / 3 : ℝ) * u) •
              gradient f (z 0 + ((1 / 2 : ℝ) * h) • z 1 -
                ((1 / 8 : ℝ) * u * h ^ 2) • gradient f (z 0))) =
        z 0 + h • z 1 - ((1 / 6 : ℝ) * u * h ^ 2) • gradient f (z 0) -
          ((1 / 3 : ℝ) * u * h ^ 2) •
            gradient f (z 0 + ((1 / 2 : ℝ) * h) • z 1 -
              ((1 / 8 : ℝ) * u * h ^ 2) • gradient f (z 0)) := by
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hx_eq]

end SORTMethod

section SOFAMethod

/-- Forest–Ruth fourth-order splitting constant `φ = (-1 + 2^{1/3}) / (2 (2 - 2^{1/3}))`
(`def:sofa_method`, `L352`, `L710`). -/
noncomputable def sofaPhi : ℝ :=
  (-1 + (2 : ℝ) ^ ((1 : ℝ) / 3)) / (2 * (2 - (2 : ℝ) ^ ((1 : ℝ) / 3)))

/-- Exact drift-transport subflow `φ_t^A(x, v) = (x + v h t, v)` (`Section 3.4`, `L700`). -/
noncomputable def sofaFlowA {d : ℕ} (h t : ℝ) (z : Euc2 d) : Euc2 d :=
  vec2 (z 0 + (h * t) • z 1) (z 1)

/-- Exact velocity-kick/damping subflow `φ_t^B(x, v)` (`Section 3.4`, `L701`), written with
`t * expPhi1 (γ * h * t)` so it is smooth across `γ * h * t = 0` and agrees verbatim with
`(1 - e^{-γ h t}) / (γ h)` whenever `γ * h * t ≠ 0`. -/
noncomputable def sofaFlowB {d : ℕ} (γ σ u h : ℝ) (f : Euc d → ℝ) (W_n K_n : Euc d)
    (t : ℝ) (z : Euc2 d) : Euc2 d :=
  let c := t * expPhi1 (γ * h * t)
  vec2 (z 0)
    (Real.exp (-γ * h * t) • z 1 +
      c • (-(u * h) • gradient f (z 0) + σ • (W_n - (12 : ℝ) • K_n)))

lemma sofaFlowB_eq_literal {d : ℕ} {γ σ u h t : ℝ} (hγ : γ ≠ 0) (hh : h ≠ 0) (ht : t ≠ 0)
    (f : Euc d → ℝ) (W_n K_n : Euc d) (z : Euc2 d) :
    sofaFlowB γ σ u h f W_n K_n t z =
      vec2 (z 0)
        (Real.exp (-γ * h * t) • z 1 +
          ((1 - Real.exp (-γ * h * t)) / (γ * h)) •
            (-(u * h) • gradient f (z 0) + σ • (W_n - (12 : ℝ) • K_n))) := by
  have hprod : γ * h * t ≠ 0 := mul_ne_zero (mul_ne_zero hγ hh) ht
  have hc : t * expPhi1 (γ * h * t) = (1 - Real.exp (-γ * h * t)) / (γ * h) := by
    rw [expPhi1_of_ne_zero hprod]
    have hneg : -(γ * h * t) = -γ * h * t := by ring
    rw [hneg]
    field_simp
  dsimp only [sofaFlowB]
  rw [hc]

/-- Initial shift `(x, v) ↦ (x, v + σ (H_n + 6 K_n))` in `def:sofa_method`. -/
noncomputable def sofaPreShift {d : ℕ} (σ : ℝ) (H_n K_n : Euc d) (z : Euc2 d) : Euc2 d :=
  vec2 (z 0) (z 1 + σ • (H_n + (6 : ℝ) • K_n))

/-- Final shift `(x, v) ↦ (x, v - σ (H_n - 6 K_n))` in `def:sofa_method`. -/
noncomputable def sofaPostShift {d : ℕ} (σ : ℝ) (H_n K_n : Euc d) (z : Euc2 d) : Euc2 d :=
  vec2 (z 0) (z 1 - σ • (H_n - (6 : ℝ) • K_n))

/-- One step of the **SOFA method** (`def:sofa_method`, Shifted ODE with Fourth-order splitting
Applied, `L340–348`). -/
noncomputable def sofaStep {d : ℕ} (γ σ u h : ℝ) (f : Euc d → ℝ)
    (W_n H_n K_n : Euc d) (z : Euc2 d) : Euc2 d :=
  let φ := sofaPhi
  let c_half := (1 / 2 + φ) * expPhi1 (γ * h * (1 / 2 + φ))
  let c_neg := (-φ) * expPhi1 (γ * h * (-φ))
  let x0 := z 0
  let v0 := z 1 + σ • (H_n + (6 : ℝ) • K_n)
  let v1 := Real.exp (-γ * (1 / 2 + φ) * h) • v0 +
    c_half • (-(u * h) • gradient f x0 + σ • (W_n - (12 : ℝ) • K_n))
  let x1 := x0 + ((1 + 2 * φ) * h) • v1
  let v2 := Real.exp (γ * φ * h) • v1 +
    c_neg • (-(u * h) • gradient f x1 + σ • (W_n - (12 : ℝ) • K_n))
  let x2 := x1 - ((1 + 4 * φ) * h) • v2
  let v3 := Real.exp (γ * φ * h) • v2 +
    c_neg • (-(u * h) • gradient f x2 + σ • (W_n - (12 : ℝ) • K_n))
  let x_next := x2 + ((1 + 2 * φ) * h) • v3
  let v4 := Real.exp (-γ * (1 / 2 + φ) * h) • v3 +
    c_half • (-(u * h) • gradient f x_next + σ • (W_n - (12 : ℝ) • K_n))
  let v_next := v4 - σ • (H_n - (6 : ℝ) • K_n)
  vec2 x_next v_next

/-- Discrete SOFA chain `{(\overrightarrow{x}_n, \overrightarrow{v}_n)}_{n ≥ 0}` (`def:sofa_method`)
with `σ = √(2 γ u)`. -/
noncomputable def sofaChain {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 =>
      let h := stepSize t n
      let W_n := W (t (n + 1)) - W (t n)
      let H_n := brownianH W (t n) (t (n + 1))
      let K_n := brownianK W (t n) (t (n + 1))
      sofaStep γ (sigmaVal γ u) u h f W_n H_n K_n (sofaChain γ u f t W z₀ n)

/-- **Forest–Ruth operator-splitting factorization of SOFA (`L706`)**: `sofaStep` is the exact
7-stage palindromic composition of `sofaFlowB` and `sofaFlowA` sandwiched between `sofaPreShift`
and `sofaPostShift`. -/
theorem sofaStep_eq_forestRuth_composition {d : ℕ} (γ σ u h : ℝ) (f : Euc d → ℝ)
    (W_n H_n K_n : Euc d) (z : Euc2 d) :
    sofaStep γ σ u h f W_n H_n K_n z =
      (sofaPostShift σ H_n K_n ∘
        sofaFlowB γ σ u h f W_n K_n (1 / 2 + sofaPhi) ∘
        sofaFlowA h (1 + 2 * sofaPhi) ∘
        sofaFlowB γ σ u h f W_n K_n (-sofaPhi) ∘
        sofaFlowA h (-1 - 4 * sofaPhi) ∘
        sofaFlowB γ σ u h f W_n K_n (-sofaPhi) ∘
        sofaFlowA h (1 + 2 * sofaPhi) ∘
        sofaFlowB γ σ u h f W_n K_n (1 / 2 + sofaPhi) ∘
        sofaPreShift σ H_n K_n) z := by
  have he1 : -γ * (1 / 2 + sofaPhi) * h = -γ * h * (1 / 2 + sofaPhi) := by ring
  have he2 : γ * sofaPhi * h = -γ * h * (-sofaPhi) := by ring
  have ha1 : (1 + 2 * sofaPhi) * h = h * (1 + 2 * sofaPhi) := by ring
  have ha2 : ∀ (x v : Euc d),
      x - ((1 + 4 * sofaPhi) * h) • v = x + (h * (-1 - 4 * sofaPhi)) • v := fun x v ↦ by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  dsimp only [Function.comp_apply, sofaStep, sofaPreShift, sofaPostShift, sofaFlowA, sofaFlowB]
  simp only [vec2_zero, vec2_one]
  rw [he1, he2, ha1]
  congr 2 <;> rw [ha2]

/-! ### Phase-volume Jacobian determinant of SOFA (`Section 3.4`, `L714–719`) -/

private lemma pi_single_inl_inr {d : ℕ} (j i : Fin d) :
    (Pi.single (finSumFinEquiv (Sum.inl j)) (1 : ℝ) : Fin (d + d) → ℝ)
      (finSumFinEquiv (Sum.inr i)) = 0 :=
  Pi.single_eq_of_ne (fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h).symm) 1

private lemma pi_single_inr_inl {d : ℕ} (j i : Fin d) :
    (Pi.single (finSumFinEquiv (Sum.inr j)) (1 : ℝ) : Fin (d + d) → ℝ)
      (finSumFinEquiv (Sum.inl i)) = 0 :=
  Pi.single_eq_of_ne (fun h ↦ Sum.inr_ne_inl (finSumFinEquiv.injective h).symm) 1

private noncomputable def upperBlockOp {d : ℕ} (c : ℝ) : Euc2 d →L[ℝ] Euc2 d where
  toFun z := vec2 (z 0 + c • z 1) (z 1)
  map_add' a b := by apply vec2_ext <;> simp [smul_add, add_add_add_comm]
  map_smul' r a := by apply vec2_ext <;> simp [smul_add, smul_comm r c]
  cont := continuous_vec2.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).const_smul c)).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1))

private noncomputable def lowerBlockOp {d : ℕ} (a : ℝ) (T : Euc d →L[ℝ] Euc d) :
    Euc2 d →L[ℝ] Euc2 d where
  toFun z := vec2 (z 0) (T (z 0) + a • z 1)
  map_add' u v := by apply vec2_ext <;> simp [map_add, smul_add, add_add_add_comm]
  map_smul' r u := by
    apply vec2_ext
    · simp
    · simp only [vec2_one, RingHom.id_apply, vec2_smul, PiLp.smul_apply, map_smul, smul_add]
      rw [smul_comm]
  cont := continuous_vec2.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).prodMk
      ((T.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0)).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).const_smul a)))

private lemma det_upperBlock_euc {d : ℕ} (c : ℝ) :
    LinearMap.det (((euc2SumEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((upperBlockOp c).comp
        (euc2SumEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap) = 1 := by
  let E := euc2SumEquiv d
  let L := upperBlockOp (d := d) c
  let b := (EuclideanSpace.basisFun (Fin (d + d)) ℝ).toBasis
  let M_op := (E.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap
  rw [← LinearMap.det_toMatrix b M_op]
  have hmat : LinearMap.toMatrix b b M_op =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ)
          (c • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    ext k l
    obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨sl, rfl⟩ := finSumFinEquiv.surjective l
    simp only [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_apply, PiLp.basisFun_repr, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    change E (L (E.symm (WithLp.toLp 2 (Pi.single (finSumFinEquiv sl) 1)))) (finSumFinEquiv sk) = _
    cases sk with
    | inl i =>
        cases sl with
        | inl j =>
            simp only [E, L, upperBlockOp, euc2SumEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inl,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_zero,
              PiLp.add_apply, PiLp.smul_apply, euc2SumEquiv_symm_zero, euc2SumEquiv_symm_one,
              smul_eq_mul, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
            have h1 : (Pi.single (finSumFinEquiv (Sum.inl j)) (1 : ℝ) : Fin (d + d) → ℝ)
                (finSumFinEquiv (Sum.inl i)) = if i = j then 1 else 0 := by
              by_cases hij : i = j
              · subst hij; simp
              · rw [Pi.single_eq_of_ne (fun h ↦ hij (Sum.inl.inj (finSumFinEquiv.injective h)))]
                simp [hij]
            rw [h1, pi_single_inl_inr j i]; ring
        | inr j =>
            simp only [E, L, upperBlockOp, euc2SumEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inl,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_zero,
              PiLp.add_apply, PiLp.smul_apply, euc2SumEquiv_symm_zero, euc2SumEquiv_symm_one,
              smul_eq_mul, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply]
            have h2 : (Pi.single (finSumFinEquiv (Sum.inr j)) (1 : ℝ) : Fin (d + d) → ℝ)
                (finSumFinEquiv (Sum.inr i)) = if i = j then 1 else 0 := by
              by_cases hij : i = j
              · subst hij; simp
              · rw [Pi.single_eq_of_ne (fun h ↦ hij (Sum.inr.inj (finSumFinEquiv.injective h)))]
                simp [hij]
            rw [pi_single_inr_inl j i, h2]; ring
    | inr i =>
        cases sl with
        | inl j =>
            simp only [E, L, upperBlockOp, euc2SumEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inr,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_one,
              euc2SumEquiv_symm_one, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            exact pi_single_inl_inr j i
        | inr j =>
            simp only [E, L, upperBlockOp, euc2SumEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inr,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_one,
              euc2SumEquiv_symm_one, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij; simp
            · rw [Pi.single_eq_of_ne (fun h ↦ hij (Sum.inr.inj (finSumFinEquiv.injective h)))]
              simp [hij]
  rw [hmat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private lemma det_lowerBlock_euc {d : ℕ} (a : ℝ) (T : Euc d →L[ℝ] Euc d) :
    LinearMap.det (((euc2SumEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((lowerBlockOp a T).comp
        (euc2SumEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap) =
      a ^ d := by
  let E := euc2SumEquiv d
  let L := lowerBlockOp a T
  let b := (EuclideanSpace.basisFun (Fin (d + d)) ℝ).toBasis
  let bd := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M_op := (E.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap
  rw [← LinearMap.det_toMatrix b M_op]
  have hmat : LinearMap.toMatrix b b M_op =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0
          (LinearMap.toMatrix bd bd T.toLinearMap)
          (a • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    ext k l
    obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨sl, rfl⟩ := finSumFinEquiv.surjective l
    simp only [LinearMap.toMatrix_apply, b, bd, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_apply, PiLp.basisFun_repr, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    change E (L (E.symm (WithLp.toLp 2 (Pi.single (finSumFinEquiv sl) 1)))) (finSumFinEquiv sk) = _
    cases sk with
    | inl i =>
        cases sl with
        | inl j =>
            simp only [E, L, lowerBlockOp, euc2SumEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inl,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_zero,
              euc2SumEquiv_symm_zero, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij; simp
            · rw [Pi.single_eq_of_ne (fun h ↦ hij (Sum.inl.inj (finSumFinEquiv.injective h)))]
              simp [hij]
        | inr j =>
            simp only [E, L, lowerBlockOp, euc2SumEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inl,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_zero,
              euc2SumEquiv_symm_zero, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            exact pi_single_inr_inl j i
    | inr i =>
        cases sl with
        | inl j =>
            simp only [E, L, lowerBlockOp, euc2SumEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inr,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_one,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₁]
            have hs0 : E.symm (WithLp.toLp 2 (Pi.single (finSumFinEquiv (Sum.inl j)) 1)) 0 =
                PiLp.single 2 j (1 : ℝ) := by
              ext m
              simp only [E, euc2SumEquiv_symm_zero, PiLp.single_apply]
              by_cases hmj : m = j
              · subst hmj; simp
              · rw [Pi.single_eq_of_ne (fun h ↦ hmj (Sum.inl.inj (finSumFinEquiv.injective h)))]
                simp [hmj]
            have hs1 : E.symm (WithLp.toLp 2 (Pi.single (finSumFinEquiv (Sum.inl j)) 1)) 1 = 0 := by
              ext m
              simp only [E, euc2SumEquiv_symm_one, PiLp.zero_apply]
              exact pi_single_inl_inr j m
            rw [hs0, hs1]
            simp [LinearMap.toMatrix_apply, PiLp.basisFun_apply, PiLp.basisFun_repr]
        | inr j =>
            simp only [E, L, lowerBlockOp, euc2SumEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inr,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_one,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₂,
              Matrix.smul_apply, Matrix.one_apply]
            have hs0 : E.symm (WithLp.toLp 2 (Pi.single (finSumFinEquiv (Sum.inr j)) 1)) 0 = 0 := by
              ext m
              simp only [E, euc2SumEquiv_symm_zero, PiLp.zero_apply]
              exact pi_single_inr_inl j m
            rw [hs0, map_zero]
            simp only [euc2SumEquiv_symm_one, PiLp.zero_apply, zero_add]
            by_cases hij : i = j
            · subst hij; simp
            · rw [Pi.single_eq_of_ne (fun h ↦ hij (Sum.inr.inj (finSumFinEquiv.injective h)))]
              simp [hij]
  rw [hmat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma hasFDerivAt_sofaFlowA {d : ℕ} (h t : ℝ) (z : Euc2 d) :
    HasFDerivAt (sofaFlowA h t) (upperBlockOp (h * t)) z :=
  (upperBlockOp (d := d) (h * t)).hasFDerivAt

private lemma hasFDerivAt_sofaFlowB {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    (γ σ u h : ℝ) (W_n K_n : Euc d) (t : ℝ) (z : Euc2 d) :
    HasFDerivAt (sofaFlowB γ σ u h f W_n K_n t)
      (lowerBlockOp (Real.exp (-γ * h * t))
        (-((t * expPhi1 (γ * h * t)) * (u * h)) • hessianOperator f (z 0))) z := by
  let c := t * expPhi1 (γ * h * t)
  let p0 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 0
  let p1 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 1
  let j0 : Euc d →L[ℝ] Euc2 d :=
    { toFun := fun x ↦ vec2 x 0
      map_add' := fun a b ↦ by apply vec2_ext <;> simp
      map_smul' := fun r a ↦ by apply vec2_ext <;> simp
      cont := continuous_vec2.comp (continuous_id.prodMk continuous_const) }
  let j1 : Euc d →L[ℝ] Euc2 d :=
    { toFun := fun v ↦ vec2 0 v
      map_add' := fun a b ↦ by apply vec2_ext <;> simp
      map_smul' := fun r a ↦ by apply vec2_ext <;> simp
      cont := continuous_vec2.comp (continuous_const.prodMk continuous_id) }
  have hp0 : HasFDerivAt p0 p0 z := p0.hasFDerivAt
  have hp1 : HasFDerivAt p1 p1 z := p1.hasFDerivAt
  have hj0 : HasFDerivAt j0 j0 (p0 z) := j0.hasFDerivAt
  have hd_grad : HasFDerivAt (fun w : Euc2 d ↦ gradient f (p0 w))
      ((hessianOperator f (z 0)).comp p0) z := by
    have hz0 : p0 z = z 0 := rfl
    exact hz0 ▸ (hf.hasFDerivAt_hessian (p0 z)).comp z hp0
  have hd_v : HasFDerivAt
      (fun w : Euc2 d ↦ Real.exp (-γ * h * t) • p1 w +
        c • (-(u * h) • gradient f (p0 w) + σ • (W_n - (12 : ℝ) • K_n)))
      (Real.exp (-γ * h * t) • p1 + c • (-(u * h) • ((hessianOperator f (z 0)).comp p0))) z := by
    have h1 := hp1.const_smul (Real.exp (-γ * h * t))
    have h2 := ((hd_grad.const_smul (-(u * h))).add_const
      (σ • (W_n - (12 : ℝ) • K_n))).const_smul c
    exact h1.add h2
  have hj1 : HasFDerivAt j1 j1
      (Real.exp (-γ * h * t) • p1 z +
        c • (-(u * h) • gradient f (p0 z) + σ • (W_n - (12 : ℝ) • K_n))) := j1.hasFDerivAt
  have hd_tot := (hj0.comp z hp0).add (hj1.comp z hd_v)
  refine (hd_tot.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_fderiv ?_
  · apply vec2_ext <;> simp [j0, j1, p0, p1, sofaFlowB, c]
  · ext w : 1
    apply vec2_ext
    · simp [j0, j1, p0, p1, lowerBlockOp]
    · simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, j0, j1, p0, p1,
        lowerBlockOp, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vec2_one,
        PiLp.add_apply, zero_add, PiLp.proj_apply]
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c]
      ring

/-- **Quasi-symplectic phase-volume Jacobian determinant of SOFA (`Section 3.4`, `L714–719`)**:
for any `C^2` potential `HasULDBounds m M f`, the Jacobian determinant of `sofaStep` on
`ℝ^{2d} ≃ Euc (d + d)` is `exp (-γ * d * h)`, independent of the state `z = (x_n, v_n)` and noise
vectors `(W_n, H_n, K_n)` (specializing to `1` in the Hamiltonian case `γ = 0` and to `exp (-γ h)`
for `d = 1`; in general dimension `d`, each scalar velocity scaling `e^{c} I_d` on `ℝ^d` has
determinant `e^{d c}`). -/
theorem det_fderiv_sofaStep_eq_exp {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    (γ σ u h : ℝ) (W_n H_n K_n : Euc d) (z : Euc2 d) :
    let E := euc2SumEquiv d
    LinearMap.det
      ((fderiv ℝ (E ∘ sofaStep γ σ u h f W_n H_n K_n ∘ E.symm) (E z)).toLinearMap) =
      Real.exp (-γ * (d : ℝ) * h) := by
  intro E
  let EL := E.toContinuousLinearEquiv.toContinuousLinearMap
  let ER := E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let conj : (Euc2 d →L[ℝ] Euc2 d) → (Euc (d + d) →ₗ[ℝ] Euc (d + d)) :=
    fun L ↦ (EL.comp (L.comp ER)).toLinearMap
  have hconj_comp : ∀ L₁ L₂ : Euc2 d →L[ℝ] Euc2 d,
      conj (L₁.comp L₂) = (conj L₁).comp (conj L₂) := fun L₁ L₂ ↦ by
    ext y; simp [conj, EL, ER]
  let s0 := sofaPreShift σ H_n K_n
  let b1 := sofaFlowB γ σ u h f W_n K_n (1 / 2 + sofaPhi)
  let a1 := sofaFlowA (d := d) h (1 + 2 * sofaPhi)
  let b2 := sofaFlowB γ σ u h f W_n K_n (-sofaPhi)
  let a2 := sofaFlowA (d := d) h (-1 - 4 * sofaPhi)
  let s1 := sofaPostShift σ H_n K_n
  have hs0 : ∀ w : Euc2 d, HasFDerivAt s0 (ContinuousLinearMap.id ℝ (Euc2 d)) w := fun w ↦ by
    have heq : s0 = fun q ↦ q + vec2 0 (σ • (H_n + (6 : ℝ) • K_n)) := by
      ext q : 1; apply vec2_ext <;> simp [s0, sofaPreShift]
    rw [heq]; exact (hasFDerivAt_id w).add_const _
  have hs1 : ∀ w : Euc2 d, HasFDerivAt s1 (ContinuousLinearMap.id ℝ (Euc2 d)) w := fun w ↦ by
    have heq : s1 = fun q ↦ q - vec2 0 (σ • (H_n - (6 : ℝ) • K_n)) := by
      ext q : 1; apply vec2_ext <;> simp [s1, sofaPostShift]
    rw [heq]; exact (hasFDerivAt_id w).sub_const _
  let z1 := s0 z
  let z2 := b1 z1
  let z3 := a1 z2
  let z4 := b2 z3
  let z5 := a2 z4
  let z6 := b2 z5
  let z7 := a1 z6
  let z8 := b1 z7
  have hd0 := hs0 z
  have hd1 := (hasFDerivAt_sofaFlowB hf γ σ u h W_n K_n (1 / 2 + sofaPhi) z1).comp z hd0
  have hd2 := (hasFDerivAt_sofaFlowA h (1 + 2 * sofaPhi) z2).comp z hd1
  have hd3 := (hasFDerivAt_sofaFlowB hf γ σ u h W_n K_n (-sofaPhi) z3).comp z hd2
  have hd4 := (hasFDerivAt_sofaFlowA h (-1 - 4 * sofaPhi) z4).comp z hd3
  have hd5 := (hasFDerivAt_sofaFlowB hf γ σ u h W_n K_n (-sofaPhi) z5).comp z hd4
  have hd6 := (hasFDerivAt_sofaFlowA h (1 + 2 * sofaPhi) z6).comp z hd5
  have hd7 := (hasFDerivAt_sofaFlowB hf γ σ u h W_n K_n (1 / 2 + sofaPhi) z7).comp z hd6
  have hd_chain := (hs1 z8).comp z hd7
  have hER : HasFDerivAt ER ER (E z) := ER.hasFDerivAt
  have hEz : ER (E z) = z := E.symm_apply_apply z
  have hd_inner := (hEz ▸ hd_chain).comp (E z) hER
  have hd_comp := EL.hasFDerivAt.comp (E z) hd_inner
  have hd_full : HasFDerivAt (E ∘ sofaStep γ σ u h f W_n H_n K_n ∘ E.symm) _ (E z) :=
    hd_comp.congr_of_eventuallyEq (.of_forall fun y ↦ by
      change E (sofaStep γ σ u h f W_n H_n K_n (E.symm y)) =
        EL ((s1 ∘ b1 ∘ a1 ∘ b2 ∘ a2 ∘ b2 ∘ a1 ∘ b1 ∘ s0) (ER y))
      rw [sofaStep_eq_forestRuth_composition]
      rfl)
  rw [hd_full.fderiv]
  change LinearMap.det (conj _) = _
  simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hconj_comp,
    LinearMap.det_comp]
  simp only [conj, EL, ER, E, det_lowerBlock_euc, det_upperBlock_euc, one_mul,
    ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

end SOFAMethod

section LogODEAndSplittingSchemes

/-- Rescaled `[0, 1]` vector field of the **log-ODE method for ULD** (`Section 4`, `eq:logODE`,
`L844–848`). -/
noncomputable def logOdeField {d : ℕ} (γ u h : ℝ) (f : Euc d → ℝ) (W_n H_n : Euc d)
    (z : Euc2 d) : Euc2 d :=
  let σ := sigmaVal γ u
  vec2 (h • z 1 + (σ * h) • H_n)
    (h • (-γ • z 1 - u • gradient f (z 0)) + σ • W_n - (γ * σ * h) • H_n)

/-- Exact correspondence (`L782`, `L852`): the `[t_n, t_{n+1}]` shifted ODE vector field
`shiftedOdeField` at `K_n = 0`, rescaled by `h`, coincides identically with `logOdeField`. -/
theorem h_smul_shiftedOdeField_zero_eq_logOdeField {d : ℕ} (γ u : ℝ) {h : ℝ} (hh : h ≠ 0)
    (f : Euc d → ℝ) (W_n H_n : Euc d) (z : Euc2 d) :
    h • shiftedOdeField γ u h f W_n H_n 0 z = logOdeField γ u h f W_n H_n z := by
  apply vec2_ext
  · rw [PiLp.smul_apply, shiftedOdeField_zero]
    simp only [smul_zero, add_zero, logOdeField, vec2_zero]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [PiLp.smul_apply, shiftedOdeField_one]
    simp only [smul_zero, add_zero, sub_zero, logOdeField, vec2_one]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring

lemma lipschitzWith_logOdeField {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u h : ℝ) (W_n H_n : Euc d) :
    LipschitzWith ⟨|h| * (1 + |γ| + |u| * M), by have := hf.hM; positivity⟩
      (logOdeField γ u h f W_n H_n) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : logOdeField γ u h f W_n H_n z₁ - logOdeField γ u h f W_n H_n z₂ =
      h • (uldDrift γ u f z₁ - uldDrift γ u f z₂) := by
    apply vec2_ext
    · simp [logOdeField, uldDrift_def, smul_sub]
    · ext i
      simp only [logOdeField, uldDrift_def, vec2_one, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have hL := (lipschitzWith_uldDrift hf γ u).dist_le_mul z₁ z₂
  simp only [dist_eq_norm] at hL ⊢
  calc |h| * ‖uldDrift γ u f z₁ - uldDrift γ u f z₂‖
      ≤ |h| * ((1 + |γ| + |u| * M) * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left hL (abs_nonneg h)
    _ = |h| * (1 + |γ| + |u| * M) * ‖z₁ - z₂‖ := by ring

/-- Continuous `[0, 1]` trajectory `(Q_s^n, P_s^n)` of the log-ODE method (`eq:logODE`). -/
noncomputable def logOdeFlow {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n : Euc d) (z : Euc2 d) (s : ℝ) : Euc2 d :=
  ODE.globalSolution (logOdeField γ u h f W_n H_n)
    (lipschitzWith_logOdeField hf γ u h W_n H_n) z s

/-- One step `(Q_1^n, P_1^n)` of the log-ODE method (`Section 4`, `L841`). -/
noncomputable def logOdeStep {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u h : ℝ) (W_n H_n : Euc d) (z : Euc2 d) : Euc2 d :=
  logOdeFlow hf γ u h W_n H_n z 1

/-- Discrete log-ODE chain on time grid `t`. -/
noncomputable def logOdeChain {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 =>
      let h := stepSize t n
      let W_n := W (t (n + 1)) - W (t n)
      let H_n := brownianH W (t n) (t (n + 1))
      logOdeStep hf γ u h W_n H_n (logOdeChain hf γ u t W z₀ n)

/-- **Equivalence of log-ODE and `K_n = 0` shifted ODE (`Section 4`, `L782`, `L852`)**:
`logOdeStep` equals `shiftedStepMap` evaluated at `K_n = 0`. -/
theorem logOdeStep_eq_shiftedStepMap_zero {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {h : ℝ} (hh : h ≠ 0) (W_n H_n : Euc d) (z : Euc2 d) :
    logOdeStep hf γ u h W_n H_n z = shiftedStepMap hf γ u h W_n H_n 0 z := by
  let ψ : ℝ → Euc2 d := fun s ↦ arcFlowFrom hf γ u h W_n H_n 0 z (s * h)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (logOdeField γ u h f W_n H_n (ψ s)) s := fun s ↦ by
    have hc : HasDerivAt (fun τ ↦ τ * h) h s := by simpa using (hasDerivAt_id s).mul_const h
    have hd := (hasDerivAt_arcFlowFrom hf γ u h W_n H_n 0 z (s * h)).scomp s hc
    exact hd.congr_deriv (h_smul_shiftedOdeField_zero_eq_logOdeField γ u hh f W_n H_n (ψ s))
  have heq := ODE.eq_globalSolution (logOdeField γ u h f W_n H_n)
    (lipschitzWith_logOdeField hf γ u h W_n H_n) hψ_deriv
  have hψ0 : ψ 0 = z := by simp [ψ]
  rw [hψ0] at heq
  have h1 := (congrFun heq 1).symm
  simpa [logOdeStep, logOdeFlow, ψ, shiftedStepMap_def] using h1

/-- One step of the **Strang splitting method** (`def:strang`, `L858–870`), using `ouDoubleInt`
and `ouWienerInt` for the physical Brownian motion subflow on `[t_n, t_{n+1}]`. -/
noncomputable def strangStep {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (s t : ℝ) (z : Euc2 d) : Euc2 d :=
  let h := t - s
  let σ := sigmaVal γ u
  let v1 := z 1 - ((1 / 2 : ℝ) * u * h) • gradient f (z 0)
  let x_next := z 0 + (h * expPhi1 (γ * h)) • v1 + σ • ouDoubleInt W γ s t
  let v2 := Real.exp (-γ * h) • v1 + σ • ouWienerInt W γ s t
  let v_next := v2 - ((1 / 2 : ℝ) * u * h) • gradient f x_next
  vec2 x_next v_next

/-- Discrete Strang splitting chain (`def:strang`). -/
noncomputable def strangChain {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 => strangStep γ u f W (t n) (t (n + 1)) (strangChain γ u f t W z₀ n)

/-- One step of the **(unadjusted) OBABO scheme** (`def:OBABO`, `L907–918`), returning the pair
`((x_{n+1}, v_{n+1}), x_{n+1/2})`. -/
noncomputable def obaboStepWithMidpoint {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (s t : ℝ) (z : Euc2 d) : Euc2 d × Euc d :=
  let h := t - s
  let mid := s + (1 / 2 : ℝ) * h
  let σ := sigmaVal γ u
  let v0 := Real.exp (-(1 / 2 : ℝ) * γ * h) • z 1 + σ • ouWienerInt W γ s mid
  let v1 := v0 - ((1 / 2 : ℝ) * u * h) • gradient f (z 0)
  let x_next := z 0 + h • v1
  let v2 := v1 - ((1 / 2 : ℝ) * u * h) • gradient f x_next
  let v_next := Real.exp (-(1 / 2 : ℝ) * γ * h) • v2 + σ • ouWienerInt W γ mid t
  let x_mid := z 0 + ((1 / 4 : ℝ) * h) • (v0 + v1)
  (vec2 x_next v_next, x_mid)

/-- Main state step `(x_{n+1}, v_{n+1})` of OBABO (`def:OBABO`). -/
noncomputable def obaboStep {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (s t : ℝ) (z : Euc2 d) : Euc2 d :=
  (obaboStepWithMidpoint γ u f W s t z).1

/-- Discrete OBABO chain (`def:OBABO`). -/
noncomputable def obaboChain {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 => obaboStep γ u f W (t n) (t (n + 1)) (obaboChain γ u f t W z₀ n)

/-- Midpoint sequence `x_{n + 1/2}` of OBABO (`L916`). -/
noncomputable def obaboMidpoint {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (n : ℕ) : Euc d :=
  (obaboStepWithMidpoint γ u f W (t n) (t (n + 1)) (obaboChain γ u f t W z₀ n)).2

/-- One step of the **randomized midpoint method** (`def:randomized_midpoint`, `L933–943`) for a
midpoint parameter `α_n ∈ [0, 1]`. -/
noncomputable def randomizedMidpointStep {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (s t α_n : ℝ) (z : Euc2 d) : Euc2 d :=
  let h := t - s
  let σ := sigmaVal γ u
  let x1 := z 0 + ((α_n * h) * expPhi1 (γ * α_n * h)) • z 1 -
    (u * (α_n * h) ^ 2 * expPhi2 (γ * α_n * h)) • gradient f (z 0) +
    σ • ouDoubleInt W γ s (s + α_n * h)
  let x_next := z 0 + (h * expPhi1 (γ * h)) • z 1 -
    (u * h * ((1 - α_n) * h * expPhi1 (γ * (1 - α_n) * h))) • gradient f x1 +
    σ • ouDoubleInt W γ s t
  let v_next := Real.exp (-γ * h) • z 1 -
    (u * Real.exp (-γ * (1 - α_n) * h) * h) • gradient f x1 +
    σ • ouWienerInt W γ s t
  vec2 x_next v_next

/-- Discrete randomized midpoint chain (`def:randomized_midpoint`). -/
noncomputable def randomizedMidpointChain {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ)
    (W : ℝ → Euc d) (α_seq : ℕ → ℝ) (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 =>
      randomizedMidpointStep γ u f W (t n) (t (n + 1)) (α_seq n)
        (randomizedMidpointChain γ u f t W α_seq z₀ n)

/-- One step of the **left-point method** (exponential Euler, `def:left_point`, `L956–964`). -/
noncomputable def leftPointStep {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (s t : ℝ) (z : Euc2 d) : Euc2 d :=
  let h := t - s
  let σ := sigmaVal γ u
  let x_next := z 0 + (h * expPhi1 (γ * h)) • z 1 -
    (h ^ 2 * expPhi2 (γ * h) * u) • gradient f (z 0) +
    σ • ouDoubleInt W γ s t
  let v_next := Real.exp (-γ * h) • z 1 -
    (h * expPhi1 (γ * h) * u) • gradient f (z 0) +
    σ • ouWienerInt W γ s t
  vec2 x_next v_next

/-- Discrete left-point chain (`def:left_point`). -/
noncomputable def leftPointChain {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 => leftPointStep γ u f W (t n) (t (n + 1)) (leftPointChain γ u f t W z₀ n)

/-- One step of the **SORT-like method with midpoint computation** (`Section 7`, `L1043–1058`),
where the stochastic integrals in `x_n^{(1)}`, `x_{n+1/2}`, `x_{n+1}`, and `v_{n+1}` are expressed
via `ouDoubleInt` and `ouWienerInt` using the Fubini identity (`L891`,
`ouDuhamel_eq_integral`) and the algebraic identity
`(e^{-γ τ} + γ τ - 1) / (γ^2 h) = τ / (γ h) - (1 - e^{-γ τ}) / (γ^2 h)`. -/
noncomputable def sortMidpointStep {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (s t : ℝ) (z : Euc2 d) : Euc2 d × Euc d :=
  let h := t - s
  let mid := s + (1 / 2 : ℝ) * h
  let σ := sigmaVal γ u
  let c1_half := (h / 2) * expPhi1 ((1 / 2) * γ * h)
  let c2_half := (h / 2) ^ 2 * expPhi2 ((1 / 2) * γ * h)
  let c1 := h * expPhi1 (γ * h)
  let c2 := h ^ 2 * expPhi2 (γ * h)
  let I_lin := (1 / (γ * h)) • ∫ τ in s..t, (W τ - W s)
  let I_ou := ouDoubleInt W γ s t
  let noise_x1 := σ • ((3 / 2 : ℝ) • (I_lin - (1 / (γ * h)) • I_ou) - (1 / 4 : ℝ) • I_ou)
  let x1 := z 0 + c1_half • z 1 - (c2_half * u) • gradient f (z 0) + noise_x1
  let x_mid := z 0 + c1_half • z 1 -
    c2_half • (((2 / 3 : ℝ) * u) • gradient f (z 0) + ((1 / 3 : ℝ) * u) • gradient f x1) +
    σ • ouDoubleInt W γ s mid
  let x_next := z 0 + c1 • z 1 -
    c2 • (((1 / 3 : ℝ) * u) • gradient f (z 0) + ((2 / 3 : ℝ) * u) • gradient f x1) +
    σ • I_ou
  let v_next := Real.exp (-γ * h) • z 1 -
    ((1 / 6 : ℝ) * Real.exp (-γ * h) * u * h) • gradient f (z 0) -
    ((2 / 3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * γ * h) * u * h) • gradient f x1 -
    ((1 / 6 : ℝ) * u * h) • gradient f x_next +
    σ • ouWienerInt W γ s t
  (vec2 x_next v_next, x_mid)

/-- Discrete SORT-midpoint chain (`Section 7`, `L1045`). -/
noncomputable def sortMidpointChain {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) : ℕ → Euc2 d
  | 0 => z₀
  | n + 1 => (sortMidpointStep γ u f W (t n) (t (n + 1)) (sortMidpointChain γ u f t W z₀ n)).1

end LogODEAndSplittingSchemes

section StrongErrorEstimator

/-- **Strong error Monte Carlo estimator** `S_{N, n}` (`Section 5`, `eq:strong_estimator`, `L987`):
root-mean-square Euclidean discrepancy across `n` coupled coarse/fine sample pairs
`(θ_{N, i}^h, θ_{2N, i}^{h/2})`. -/
noncomputable def strongErrorEstimator {d : ℕ} (n : ℕ)
    (θCoarse θFine : ℕ → Euc d) : ℝ :=
  √(((n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ‖θCoarse i - θFine i‖ ^ 2)

/-- Asymptotic `L_2` limit `S_N = ‖θ_N^h - θ_{2N}^{h/2}‖_{L_2}` (`Section 5` Remark, `L995`). -/
noncomputable def strongErrorLimit {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θCoarse θFine : Ω → Euc d) : ℝ :=
  lpNorm P 2 (fun a ↦ θCoarse a - θFine a)

/-- **Strong law of large numbers for `strongErrorEstimator` (`Section 5` Remark, `L993–997`)**:
for i.i.d. square-integrable coupled coarse/fine approximations `(θCoarse i, θFine i)`,
`S_{N, n} → S_N` almost surely as `n → ∞`. -/
theorem tendsto_strongErrorEstimator_ae {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θCoarse θFine : ℕ → Ω → Euc d}
    (hL2 : MemLp (fun a ↦ θCoarse 0 a - θFine 0 a) 2 P)
    (hindep : Pairwise (Function.onFun (fun X Y ↦ IndepFun X Y P)
      (fun i a ↦ ‖θCoarse i a - θFine i a‖ ^ 2)))
    (hident : ∀ i : ℕ, IdentDistrib (fun a ↦ ‖θCoarse i a - θFine i a‖ ^ 2)
      (fun a ↦ ‖θCoarse 0 a - θFine 0 a‖ ^ 2) P P) :
    ∀ᵐ a ∂P, Tendsto (fun n : ℕ ↦ strongErrorEstimator n (θCoarse · a) (θFine · a))
      atTop (𝓝 (strongErrorLimit P (θCoarse 0) (θFine 0))) := by
  let X : ℕ → Ω → ℝ := fun i a ↦ ‖θCoarse i a - θFine i a‖ ^ 2
  have hint : Integrable (X 0) P := hL2.norm.integrable_sq
  have hslln := strong_law_ae_real X hint hindep hident
  filter_upwards [hslln] with a ha
  unfold strongErrorEstimator strongErrorLimit
  rw [lpNorm_eq_sqrt_integral]
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp ha).congr fun n ↦ by
    simp only [Function.comp_apply, X, div_eq_inv_mul]

end StrongErrorEstimator

end Papers.arxiv_2101_03446
