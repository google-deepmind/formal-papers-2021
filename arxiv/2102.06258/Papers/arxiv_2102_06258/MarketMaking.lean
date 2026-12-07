module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2102_06258.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Market Making Stochastic Control, Discretization, and ESN Least-Squares Policy Iteration

This module formalizes Section 5 of *Using Echo State Networks to Approximate Value Functions
for Control* (`arXiv:2102.06258v2`): the continuous-time infinite-horizon linear-quadratic
market making control problem, its discrete-time reformulation for general time step `ε > 0`
and `ε = 1`, the continuous-time limit as `ε → 0⁺`, the discrete transition operator and
invariant Gaussian distribution, the causal market making reward functional, the Tikhonov
regularized temporal-difference least-squares solver, and the one-step offline policy iteration
procedure (Algorithm 3).

## Main declarations

- `mmContRate`, `mmContValue`, `mmContControl`, `mmContHJB`: continuous-time Riccati feedback
  rate (with the repaired `4 * α * β` discriminant term), quadratic value function, optimal
  linear feedback control, and Hamilton–Jacobi–Bellman operator.
- `mmCont_hjb_le`, `mmCont_hjb_eq_iff`, `mmCont_invariant_ornsteinUhlenbeckKernel`: HJB
  verification theorem, identification with the Ornstein–Uhlenbeck infinitesimal generator, and
  invariance of `𝒩(0, σ² / (2h))` under the Ornstein–Uhlenbeck transition kernel.
- `mmDiscQuad`, `mmDiscGain`, `mmDiscConst`, `mmDiscValue`, `mmDiscControl`, `mmDiscParamP`:
  exact discrete-time Riccati solution for general timestep `ε > 0` and discount `γ ∈ (0, 1)`,
  together with the `ε = 1` specialization matching the paper's parameter `p` (with the
  repaired optimal control gain `k₁ = γ p / (1 + γ p) = p - β / α`).
- `mmDisc_bellman_le`, `mmDisc_bellman_eq_iff`: discrete Bellman optimality verification via
  Gaussian second-moment integration.
- `tendsto_mmDiscQuad_nhdsWithin_zero`, `tendsto_mmDiscGain_nhdsWithin_zero`,
  `tendsto_mmDiscValue_nhdsWithin_zero`: convergence of the discrete Riccati coefficients,
  optimal control, and value function to the continuous-time solution as `ε → 0⁺`.
- `mmStationaryVar`, `mmTransitionOp`, `mmStationaryDensity`, `mm_gaussian_map_add_invariant`,
  `mmTransitionOp_mmStationaryDensity`: measure-level and exact pointwise density invariance of
  `𝒩(0, σ² / (k(2 - k)))` under the linear-Gaussian transition operator.
- `mmRewardFunctional`, `isCausalFunctional_mmRewardFunctional`, `mmDesignMatrix`,
  `mmLsqObjective`, `mmTrainedReadout`, `mm_lsq_normal_eq`, `mmOneStepAlgorithm`: causal reward
  functional, Tikhonov least-squares normal-equation equivalence, and Algorithm 3.

## Source correspondence

- `main.tex:1137-1164`: Section 5.1 (continuous-time market making LQR, HJB, OU invariant law).
- `main.tex:1168-1202`: Section 5.2 (discrete-time market making, `ε → 0⁺` limit, `ε = 1`,
  transition operator `𝒯`, invariant Gaussian density `s*`).
- `main.tex:1210-1328`: Section 5.3 (ESN reward functional, Tikhonov TD least-squares,
  Algorithm 3).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Matrix ProbabilityTheory

namespace Papers.arxiv_2102_06258

public section

/-! ### Part 1: Continuous-time market making problem -/

/-- Optimal continuous-time feedback rate `h = (-α δ + √(α² δ² + 4 α β)) / (2 α)` solving the
quadratic Riccati equation `α h² + α δ h - β = 0`. -/
noncomputable def mmContRate (α β δ : ℝ) : ℝ :=
  (-α * δ + Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β)) / (2 * α)

/-- Definitional equation for `mmContRate`. -/
theorem mmContRate_def (α β δ : ℝ) :
    mmContRate α β δ = (-α * δ + Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β)) / (2 * α) := by rfl

/-- For `α > 0` and `β > 0`, the continuous-time Riccati feedback rate is strictly positive. -/
theorem mmContRate_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ : ℝ) :
    0 < mmContRate α β δ := by
  rw [mmContRate_def]
  have hdisc : (α * δ) ^ 2 < α ^ 2 * δ ^ 2 + 4 * α * β := by nlinarith
  have hsqrt : |α * δ| < Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have hnum : 0 < -α * δ + Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β) := by
    have habs : α * δ ≤ |α * δ| := le_abs_self _
    linarith
  exact div_pos hnum (by positivity)

/-- For `α > 0` and `β > 0`, the sum `mmContRate α β δ + δ` is strictly positive. -/
theorem mmContRate_add_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ : ℝ) :
    0 < mmContRate α β δ + δ := by
  rw [mmContRate_def]
  have hdisc : (α * δ) ^ 2 < α ^ 2 * δ ^ 2 + 4 * α * β := by nlinarith
  have hsqrt : |α * δ| < Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have hnum : 0 < α * δ + Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β) := by
    have habs : -(α * δ) ≤ |α * δ| := neg_le_abs _
    linarith
  have h2α : 0 < 2 * α := by positivity
  have heq : (-α * δ + Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β)) / (2 * α) + δ =
      (α * δ + Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β)) / (2 * α) := by
    field_simp [h2α.ne']
    ring
  rw [heq]
  exact div_pos hnum h2α

/-- The continuous-time feedback rate solves the Riccati equation `α h² + α δ h - β = 0`. -/
theorem mmContRate_riccati {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ : ℝ) :
    α * (mmContRate α β δ) ^ 2 + α * δ * mmContRate α β δ - β = 0 := by
  rw [mmContRate_def]
  set s := Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β)
  have hnn : 0 ≤ α ^ 2 * δ ^ 2 + 4 * α * β := by nlinarith [sq_nonneg (α * δ)]
  have hsq : s ^ 2 = α ^ 2 * δ ^ 2 + 4 * α * β := Real.sq_sqrt hnn
  have h2α : (2 * α) ≠ 0 := by positivity
  field_simp [h2α]
  nlinarith

/-- `mmContRate α β δ` is the unique positive root of `α h² + α δ h - β = 0`. -/
theorem mmContRate_unique_pos {α β δ h : ℝ} (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h)
    (hric : α * h ^ 2 + α * δ * h - β = 0) : h = mmContRate α β δ := by
  have hric' := mmContRate_riccati hα hβ δ
  have hfac : α * (h - mmContRate α β δ) * (h + mmContRate α β δ + δ) = 0 := by
    nlinarith
  have hpos : 0 < h + mmContRate α β δ + δ := by
    have := mmContRate_add_pos hα hβ δ
    linarith
  have hmul_ne : α * (h + mmContRate α β δ + δ) ≠ 0 := by positivity
  have hdiff : h - mmContRate α β δ = 0 := by
    have : (α * (h + mmContRate α β δ + δ)) * (h - mmContRate α β δ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hmul_ne
  linarith

/-- Continuous-time optimal value function `v(y) = -α h y² + (r - α h σ²) / δ`. -/
noncomputable def mmContValue (α β δ σ r y : ℝ) : ℝ :=
  -α * mmContRate α β δ * y ^ 2 + (r - α * mmContRate α β δ * σ ^ 2) / δ

/-- Definitional equation for `mmContValue`. -/
theorem mmContValue_def (α β δ σ r : ℝ) :
    mmContValue α β δ σ r =
      fun y ↦ -α * mmContRate α β δ * y ^ 2 + (r - α * mmContRate α β δ * σ ^ 2) / δ := by rfl

/-- Pointwise evaluation formula for `mmContValue`. -/
lemma mmContValue_apply (α β δ σ r y : ℝ) :
    mmContValue α β δ σ r y =
      -α * mmContRate α β δ * y ^ 2 + (r - α * mmContRate α β δ * σ ^ 2) / δ := by rfl

/-- Continuous-time optimal linear feedback control `π*(y) = -h y`. -/
noncomputable def mmContControl (α β δ y : ℝ) : ℝ :=
  -(mmContRate α β δ) * y

/-- Definitional equation for `mmContControl`. -/
theorem mmContControl_def (α β δ : ℝ) :
    mmContControl α β δ = fun y ↦ -(mmContRate α β δ) * y := by rfl

/-- Pointwise evaluation formula for `mmContControl`. -/
@[simp]
lemma mmContControl_apply (α β δ y : ℝ) :
    mmContControl α β δ y = -(mmContRate α β δ * y) := by
  rw [mmContControl, neg_mul]

/-- Exact first derivative of the continuous-time value function. -/
theorem hasDerivAt_mmContValue (α β δ σ r y : ℝ) :
    HasDerivAt (mmContValue α β δ σ r) (-2 * α * mmContRate α β δ * y) y := by
  rw [mmContValue_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have h2 := h1.const_mul (-α * mmContRate α β δ)
  have h3 := h2.add_const ((r - α * mmContRate α β δ * σ ^ 2) / δ)
  convert h3 using 1
  ring

/-- Formula for `deriv (mmContValue α β δ σ r)`. -/
theorem deriv_mmContValue (α β δ σ r y : ℝ) :
    deriv (mmContValue α β δ σ r) y = -2 * α * mmContRate α β δ * y :=
  (hasDerivAt_mmContValue α β δ σ r y).deriv

/-- Exact second derivative of the continuous-time value function. -/
theorem hasDerivAt_deriv_mmContValue (α β δ σ r y : ℝ) :
    HasDerivAt (deriv (mmContValue α β δ σ r)) (-2 * α * mmContRate α β δ) y := by
  have hfun : deriv (mmContValue α β δ σ r) = fun t ↦ (-2 * α * mmContRate α β δ) * t := by
    ext t
    exact deriv_mmContValue α β δ σ r t
  rw [hfun]
  simpa using (hasDerivAt_id y).const_mul (-2 * α * mmContRate α β δ)

/-- Formula for the second derivative `deriv (deriv (mmContValue α β δ σ r))`. -/
theorem deriv_deriv_mmContValue (α β δ σ r y : ℝ) :
    deriv (deriv (mmContValue α β δ σ r)) y = -2 * α * mmContRate α β δ :=
  (hasDerivAt_deriv_mmContValue α β δ σ r y).deriv

/-- Continuous-time Hamilton–Jacobi–Bellman Hamiltonian for the market making problem. -/
noncomputable def mmContHJB (α β σ r : ℝ) (v : ℝ → ℝ) (y π : ℝ) : ℝ :=
  r - α * π ^ 2 - β * y ^ 2 + π * deriv v y + (1 / 2) * σ ^ 2 * deriv (deriv v) y

/-- Definitional equation for `mmContHJB`. -/
theorem mmContHJB_def (α β σ r : ℝ) (v : ℝ → ℝ) :
    mmContHJB α β σ r v =
      fun y π ↦
        r - α * π ^ 2 - β * y ^ 2 + π * deriv v y + (1 / 2) * σ ^ 2 * deriv (deriv v) y := by rfl

/-- Exact quadratic completion identity for the continuous-time HJB operator applied to
`mmContValue`. -/
theorem mmContHJB_mmContValue_eq {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (σ r y π : ℝ) :
    mmContHJB α β σ r (mmContValue α β δ σ r) y π =
      δ * mmContValue α β δ σ r y - α * (π - mmContControl α β δ y) ^ 2 := by
  rw [mmContHJB, deriv_mmContValue, deriv_deriv_mmContValue, mmContValue_apply,
    mmContControl_apply]
  have hric := mmContRate_riccati hα hβ δ
  have hδ0 : δ ≠ 0 := hδ.ne'
  field_simp [hδ0]
  nlinarith

/-- HJB verification inequality: `mmContHJB` at `mmContValue` is bounded above by
`δ * mmContValue` for every state `y` and control `π`. -/
theorem mmCont_hjb_le {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (σ r y π : ℝ) :
    mmContHJB α β σ r (mmContValue α β δ σ r) y π ≤ δ * mmContValue α β δ σ r y := by
  rw [mmContHJB_mmContValue_eq hα hβ hδ]
  have hsq : 0 ≤ α * (π - mmContControl α β δ y) ^ 2 := by positivity
  linarith

/-- HJB optimality characterization: equality holds in the HJB inequality if and only if
`π = mmContControl α β δ y`. -/
theorem mmCont_hjb_eq_iff {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (σ r y π : ℝ) :
    mmContHJB α β σ r (mmContValue α β δ σ r) y π = δ * mmContValue α β δ σ r y ↔
      π = mmContControl α β δ y := by
  rw [mmContHJB_mmContValue_eq hα hβ hδ]
  constructor
  · intro heq
    have hsq : (π - mmContControl α β δ y) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hπ
    rw [hπ, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]

/-- Under the optimal linear feedback control `π*(y) = -h y`, the HJB Hamiltonian agrees with the
running profit plus the Ornstein–Uhlenbeck infinitesimal generator. -/
theorem mmContHJB_opt_eq_ornsteinUhlenbeckGenerator (α β δ σ r y : ℝ) :
    mmContHJB α β σ r (mmContValue α β δ σ r) y (mmContControl α β δ y) =
      r - α * (mmContControl α β δ y) ^ 2 - β * y ^ 2 +
        ProbabilityTheory.ornsteinUhlenbeckGenerator (mmContRate α β δ) 0 σ
          (mmContValue α β δ σ r) y := by
  rw [mmContHJB, ProbabilityTheory.ornsteinUhlenbeckGenerator_apply, mmContControl_apply]
  ring

/-- The optimal controlled Ornstein–Uhlenbeck generator satisfies the discounted Poisson equation
`r - α (π*(y))² - β y² + 𝓛 v(y) = δ v(y)`. -/
theorem mmCont_ornsteinUhlenbeckGenerator_eq {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (σ r y : ℝ) :
    r - α * (mmContControl α β δ y) ^ 2 - β * y ^ 2 +
        ProbabilityTheory.ornsteinUhlenbeckGenerator (mmContRate α β δ) 0 σ
          (mmContValue α β δ σ r) y =
      δ * mmContValue α β δ σ r y := by
  rw [← mmContHJB_opt_eq_ornsteinUhlenbeckGenerator, (mmCont_hjb_eq_iff hα hβ hδ σ r y _).mpr rfl]

/-- Identification of the Ornstein–Uhlenbeck stationary measure of the optimally controlled
inventory process as `𝒩(0, σ² / (2 h))`. -/
theorem mmCont_ornsteinUhlenbeckStationaryMeasure (α β δ σ : ℝ) :
    ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure (mmContRate α β δ) 0 σ =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * mmContRate α β δ))) :=
  ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure_def (mmContRate α β δ) 0 σ

/-- Invariance of the Gaussian distribution `𝒩(0, σ² / (2 h))` under the Ornstein–Uhlenbeck
transition kernel of the optimally controlled inventory process. -/
theorem mmCont_invariant_ornsteinUhlenbeckKernel {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 ≤ t) (δ σ : ℝ) :
    (ProbabilityTheory.ornsteinUhlenbeckKernel (mmContRate α β δ) 0 σ t).Invariant
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * mmContRate α β δ)))) := by
  rw [← mmCont_ornsteinUhlenbeckStationaryMeasure]
  exact ProbabilityTheory.invariant_ornsteinUhlenbeckKernel (mmContRate_pos hα hβ δ) ht 0 σ

/-! ### Part 2: Discretized market making problem -/

/-- Exact discrete-time Riccati quadratic value coefficient `A_ε` for timestep `ε > 0` and
discount factor `γ ∈ (0, 1)`. -/
noncomputable def mmDiscQuad (α β γ ε : ℝ) : ℝ :=
  ((α * (γ - 1) + ε ^ 2 * β * γ) +
    Real.sqrt ((α * (γ - 1) + ε ^ 2 * β * γ) ^ 2 + 4 * ε ^ 2 * α * β * γ)) / (2 * ε * γ)

/-- Definitional equation for `mmDiscQuad`. -/
theorem mmDiscQuad_def (α β γ ε : ℝ) :
    mmDiscQuad α β γ ε =
      ((α * (γ - 1) + ε ^ 2 * β * γ) +
        Real.sqrt ((α * (γ - 1) + ε ^ 2 * β * γ) ^ 2 + 4 * ε ^ 2 * α * β * γ)) /
        (2 * ε * γ) := by rfl

/-- Exact discrete-time optimal linear feedback gain `k_ε = γ A_ε / (α + ε γ A_ε)`. -/
noncomputable def mmDiscGain (α β γ ε : ℝ) : ℝ :=
  (γ * mmDiscQuad α β γ ε) / (α + ε * γ * mmDiscQuad α β γ ε)

/-- Definitional equation for `mmDiscGain`. -/
theorem mmDiscGain_def (α β γ ε : ℝ) :
    mmDiscGain α β γ ε =
      (γ * mmDiscQuad α β γ ε) / (α + ε * γ * mmDiscQuad α β γ ε) := by rfl

/-- Constant term `B_ε = ε (r - γ A_ε σ²) / (1 - γ)` in the discrete-time value function. -/
noncomputable def mmDiscConst (α β γ σ r ε : ℝ) : ℝ :=
  ε * (r - γ * mmDiscQuad α β γ ε * σ ^ 2) / (1 - γ)

/-- Definitional equation for `mmDiscConst`. -/
theorem mmDiscConst_def (α β γ σ r ε : ℝ) :
    mmDiscConst α β γ σ r ε =
      ε * (r - γ * mmDiscQuad α β γ ε * σ ^ 2) / (1 - γ) := by rfl

/-- Discrete-time optimal value function `v_ε(y) = -A_ε y² + B_ε`. -/
noncomputable def mmDiscValue (α β γ σ r ε y : ℝ) : ℝ :=
  -mmDiscQuad α β γ ε * y ^ 2 + mmDiscConst α β γ σ r ε

/-- Definitional equation for `mmDiscValue`. -/
theorem mmDiscValue_def (α β γ σ r ε : ℝ) :
    mmDiscValue α β γ σ r ε =
      fun y ↦ -mmDiscQuad α β γ ε * y ^ 2 + mmDiscConst α β γ σ r ε := by rfl

/-- Pointwise evaluation formula for `mmDiscValue`. -/
lemma mmDiscValue_apply (α β γ σ r ε y : ℝ) :
    mmDiscValue α β γ σ r ε y = -mmDiscQuad α β γ ε * y ^ 2 + mmDiscConst α β γ σ r ε := by rfl

/-- Discrete-time optimal linear feedback control `π*_ε(y) = -k_ε y`. -/
noncomputable def mmDiscControl (α β γ ε y : ℝ) : ℝ :=
  -(mmDiscGain α β γ ε) * y

/-- Definitional equation for `mmDiscControl`. -/
theorem mmDiscControl_def (α β γ ε : ℝ) :
    mmDiscControl α β γ ε = fun y ↦ -(mmDiscGain α β γ ε) * y := by rfl

/-- Pointwise evaluation formula for `mmDiscControl`. -/
@[simp]
lemma mmDiscControl_apply (α β γ ε y : ℝ) :
    mmDiscControl α β γ ε y = -(mmDiscGain α β γ ε * y) := by
  rw [mmDiscControl, neg_mul]

/-- Unit-timestep quadratic value parameter `p` appearing in the `ε = 1` value function. -/
noncomputable def mmDiscParamP (α β γ : ℝ) : ℝ :=
  ((α * (γ - 1) + γ * β) +
    Real.sqrt ((α * (γ - 1) + γ * β) ^ 2 + 4 * α * β * γ)) / (2 * γ * α)

/-- Definitional equation for `mmDiscParamP`. -/
theorem mmDiscParamP_def (α β γ : ℝ) :
    mmDiscParamP α β γ =
      ((α * (γ - 1) + γ * β) +
        Real.sqrt ((α * (γ - 1) + γ * β) ^ 2 + 4 * α * β * γ)) / (2 * γ * α) := by rfl

/-- For `α, β, γ, ε > 0`, the discrete Riccati quadratic coefficient `mmDiscQuad` is positive. -/
theorem mmDiscQuad_pos {α β γ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) :
    0 < mmDiscQuad α β γ ε := by
  rw [mmDiscQuad_def]
  set b := α * (γ - 1) + ε ^ 2 * β * γ
  have h4 : 0 < 4 * ε ^ 2 * α * β * γ := by positivity
  have hlt : b ^ 2 < b ^ 2 + 4 * ε ^ 2 * α * β * γ := by linarith
  have hsqrt : |b| < Real.sqrt (b ^ 2 + 4 * ε ^ 2 * α * β * γ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hnum : 0 < b + Real.sqrt (b ^ 2 + 4 * ε ^ 2 * α * β * γ) := by
    have habs : -b ≤ |b| := neg_le_abs b
    linarith
  exact div_pos hnum (by positivity)

/-- The discrete quadratic coefficient satisfies the Riccati equation
`ε γ A² + (α (1 - γ) - ε² β γ) A - ε α β = 0`. -/
theorem mmDiscQuad_riccati {α β γ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) :
    ε * γ * (mmDiscQuad α β γ ε) ^ 2 +
      (α * (1 - γ) - ε ^ 2 * β * γ) * mmDiscQuad α β γ ε - ε * α * β = 0 := by
  rw [mmDiscQuad_def]
  set b := α * (γ - 1) + ε ^ 2 * β * γ
  set s := Real.sqrt (b ^ 2 + 4 * ε ^ 2 * α * β * γ)
  have hnn : 0 ≤ b ^ 2 + 4 * ε ^ 2 * α * β * γ := by positivity
  have hsq : s ^ 2 = b ^ 2 + 4 * ε ^ 2 * α * β * γ := Real.sq_sqrt hnn
  have hden : (2 * ε * γ) ≠ 0 := by positivity
  have hneg : α * (1 - γ) - ε ^ 2 * β * γ = -b := by
    simp only [b]
    ring
  rw [hneg]
  field_simp [hden]
  nlinarith

/-- For `α, β, γ, ε > 0`, the discrete optimal feedback gain `mmDiscGain` is positive. -/
theorem mmDiscGain_pos {α β γ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) :
    0 < mmDiscGain α β γ ε := by
  rw [mmDiscGain_def]
  have hA := mmDiscQuad_pos hα hβ hγ hε
  exact div_pos (by positivity) (by positivity)

/-- For `α, β, γ, ε > 0`, the dimensionless feedback gain satisfies `ε * mmDiscGain < 1`. -/
theorem mmDiscGain_mul_lt_one {α β γ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hε : 0 < ε) : ε * mmDiscGain α β γ ε < 1 := by
  rw [mmDiscGain_def]
  have hA := mmDiscQuad_pos hα hβ hγ hε
  have hden : 0 < α + ε * γ * mmDiscQuad α β γ ε := by positivity
  rw [mul_div_assoc', div_lt_one hden]
  linarith

/-- At unit timestep `ε = 1`, `mmDiscQuad α β γ 1` equals `α * mmDiscParamP α β γ`. -/
theorem mmDiscQuad_one_eq {α : ℝ} (hα : α ≠ 0) (β γ : ℝ) :
    mmDiscQuad α β γ 1 = α * mmDiscParamP α β γ := by
  rw [mmDiscQuad_def, mmDiscParamP_def]
  have h1 : α * (γ - 1) + 1 ^ 2 * β * γ = α * (γ - 1) + γ * β := by ring
  have h2 : 4 * 1 ^ 2 * α * β * γ = 4 * α * β * γ := by ring
  rw [h1, h2]
  by_cases hγ : γ = 0
  · simp [hγ]
  · field_simp [hα, hγ]

/-- At unit timestep `ε = 1`, `mmDiscGain` equals `γ p / (1 + γ p)`. -/
theorem mmDiscGain_one_eq {α : ℝ} (hα : 0 < α) (β γ : ℝ) :
    mmDiscGain α β γ 1 = (γ * mmDiscParamP α β γ) / (1 + γ * mmDiscParamP α β γ) := by
  rw [mmDiscGain_def, mmDiscQuad_one_eq hα.ne' β γ]
  have hα0 : α ≠ 0 := hα.ne'
  calc
    γ * (α * mmDiscParamP α β γ) / (α + 1 * γ * (α * mmDiscParamP α β γ))
        = (α * (γ * mmDiscParamP α β γ)) / (α * (1 + γ * mmDiscParamP α β γ)) := by ring
    _ = (γ * mmDiscParamP α β γ) / (1 + γ * mmDiscParamP α β γ) :=
        mul_div_mul_left _ _ hα0

/-- At unit timestep `ε = 1`, the optimal feedback gain also satisfies `k₁ = p - β / α`. -/
theorem mmDiscGain_one_eq_sub {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    mmDiscGain α β γ 1 = mmDiscParamP α β γ - β / α := by
  have hA := mmDiscQuad_pos hα hβ hγ zero_lt_one
  have hric := mmDiscQuad_riccati hα hβ hγ zero_lt_one
  have hden : α + 1 * γ * mmDiscQuad α β γ 1 ≠ 0 := by positivity
  have hα0 : α ≠ 0 := hα.ne'
  rw [mmDiscGain_def]
  have hquad : mmDiscParamP α β γ = mmDiscQuad α β γ 1 / α := by
    rw [mmDiscQuad_one_eq hα0 β γ, mul_div_cancel_left₀ _ hα0]
  rw [hquad]
  field_simp [hden, hα0]
  linarith

/-- At unit timestep `ε = 1`, `mmDiscValue` agrees identically with the formula
`-α p y² + (r - γ α p σ²) / (1 - γ)`. -/
theorem mmDiscValue_one_eq {α : ℝ} (hα : α ≠ 0) (β γ σ r y : ℝ) :
    mmDiscValue α β γ σ r 1 y =
      -α * mmDiscParamP α β γ * y ^ 2 + (r - γ * α * mmDiscParamP α β γ * σ ^ 2) / (1 - γ) := by
  rw [mmDiscValue_apply, mmDiscConst_def, mmDiscQuad_one_eq hα β γ]
  ring

/-! #### Gaussian second-moment lemma and discrete Bellman optimality -/

/-- The second moment of the standard normal distribution `𝒩(0, 1)` equals `1`. -/
theorem integral_sq_gaussianReal_zero_one :
    ∫ w : ℝ, w ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa using hvar

/-- Second moment of an affine transformation `a + b W` of `W ~ 𝒩(0, 1)`. -/
theorem integral_affine_sq_gaussianReal_zero_one (a b : ℝ) :
    ∫ w : ℝ, (a + b * w) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = a ^ 2 + b ^ 2 := by
  have hint1 : Integrable (fun w : ℝ ↦ w) (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (ProbabilityTheory.memLp_id_gaussianReal 1)
  have hint2 : Integrable (fun w : ℝ ↦ w ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hlin : Integrable (fun w : ℝ ↦ a ^ 2 + 2 * a * b * w)
      (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_const (a ^ 2)).add (hint1.const_mul (2 * a * b))
  have hexp : (fun w : ℝ ↦ (a + b * w) ^ 2) =
      fun w : ℝ ↦ (a ^ 2 + 2 * a * b * w) + b ^ 2 * w ^ 2 := by
    ext w
    ring
  rw [hexp, integral_add hlin (hint2.const_mul (b ^ 2)),
    integral_add (integrable_const (a ^ 2)) (hint1.const_mul (2 * a * b)),
    integral_const, integral_const_mul, integral_const_mul,
    ProbabilityTheory.integral_id_gaussianReal, integral_sq_gaussianReal_zero_one]
  simp

/-- Second moment of a single Euler–Maruyama market making inventory step. -/
theorem integral_mmDiscStep_sq_gaussianReal {ε : ℝ} (hε : 0 ≤ ε) (y π σ : ℝ) :
    ∫ w : ℝ, (y + ε * π + σ * Real.sqrt ε * w) ^ 2
        ∂(ProbabilityTheory.gaussianReal 0 1) =
      (y + ε * π) ^ 2 + ε * σ ^ 2 := by
  rw [integral_affine_sq_gaussianReal_zero_one (y + ε * π) (σ * Real.sqrt ε), mul_pow,
    Real.sq_sqrt hε]
  ring

/-- Expected one-step continuation value under `W ~ 𝒩(0, 1)`. -/
theorem integral_mmDiscValue_step {ε : ℝ} (hε : 0 ≤ ε) (α β γ σ r y π : ℝ) :
    ∫ w : ℝ, mmDiscValue α β γ σ r ε (y + ε * π + σ * Real.sqrt ε * w)
        ∂(ProbabilityTheory.gaussianReal 0 1) =
      -mmDiscQuad α β γ ε * ((y + ε * π) ^ 2 + ε * σ ^ 2) + mmDiscConst α β γ σ r ε := by
  have hint1 : Integrable (fun w : ℝ ↦ w) (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (ProbabilityTheory.memLp_id_gaussianReal 1)
  have hint2 : Integrable (fun w : ℝ ↦ w ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hintSq : Integrable (fun w : ℝ ↦ (y + ε * π + σ * Real.sqrt ε * w) ^ 2)
      (ProbabilityTheory.gaussianReal 0 1) := by
    have heq : (fun w : ℝ ↦ (y + ε * π + σ * Real.sqrt ε * w) ^ 2) =
        fun w : ℝ ↦
          ((y + ε * π) ^ 2 + (2 * (y + ε * π) * (σ * Real.sqrt ε)) * w) +
            (σ * Real.sqrt ε) ^ 2 * w ^ 2 := by
      ext w
      ring
    rw [heq]
    exact ((integrable_const _).add (hint1.const_mul _)).add (hint2.const_mul _)
  simp_rw [mmDiscValue_apply]
  rw [integral_add (hintSq.const_mul (-mmDiscQuad α β γ ε)) (integrable_const _),
    integral_const_mul, integral_mmDiscStep_sq_gaussianReal hε, integral_const]
  simp

/-- Exact quadratic completion identity for the discrete-time Bellman operator applied to
`mmDiscValue`. -/
theorem mmDisc_bellman_eq {α β γ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : 0 < ε) (σ r y π : ℝ) :
    ε * (r - α * π ^ 2 - β * y ^ 2) +
        γ * ∫ w, mmDiscValue α β γ σ r ε (y + ε * π + σ * Real.sqrt ε * w)
          ∂(ProbabilityTheory.gaussianReal 0 1) =
      mmDiscValue α β γ σ r ε y -
        ε * (α + ε * γ * mmDiscQuad α β γ ε) * (π - mmDiscControl α β γ ε y) ^ 2 := by
  rw [integral_mmDiscValue_step hε.le, mmDiscValue_apply, mmDiscControl_apply, mmDiscConst_def,
    mmDiscGain_def]
  have hA := mmDiscQuad_pos hα hβ hγ0 hε
  have hric := mmDiscQuad_riccati hα hβ hγ0 hε
  have h1γ : (1 - γ) ≠ 0 := by linarith
  have hden : (α + ε * γ * mmDiscQuad α β γ ε) ≠ 0 := by positivity
  field_simp [h1γ, hden]
  linear_combination (1 - γ) * y ^ 2 * hric

/-- Discrete-time Bellman optimality inequality for all `ε > 0`, `γ ∈ (0, 1)`, and controls `π`. -/
theorem mmDisc_bellman_le {α β γ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : 0 < ε) (σ r y π : ℝ) :
    ε * (r - α * π ^ 2 - β * y ^ 2) +
        γ * ∫ w, mmDiscValue α β γ σ r ε (y + ε * π + σ * Real.sqrt ε * w)
          ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      mmDiscValue α β γ σ r ε y := by
  rw [mmDisc_bellman_eq hα hβ hγ0 hγ1 hε]
  have hA := mmDiscQuad_pos hα hβ hγ0 hε
  have hsq : 0 ≤ ε * (α + ε * γ * mmDiscQuad α β γ ε) * (π - mmDiscControl α β γ ε y) ^ 2 := by
    positivity
  linarith

/-- Discrete-time Bellman optimality characterization: equality holds if and only if
`π = mmDiscControl α β γ ε y`. -/
theorem mmDisc_bellman_eq_iff {α β γ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hε : 0 < ε) (σ r y π : ℝ) :
    ε * (r - α * π ^ 2 - β * y ^ 2) +
        γ * ∫ w, mmDiscValue α β γ σ r ε (y + ε * π + σ * Real.sqrt ε * w)
          ∂(ProbabilityTheory.gaussianReal 0 1) =
      mmDiscValue α β γ σ r ε y ↔ π = mmDiscControl α β γ ε y := by
  rw [mmDisc_bellman_eq hα hβ hγ0 hγ1 hε]
  have hA := mmDiscQuad_pos hα hβ hγ0 hε
  have hc : 0 < ε * (α + ε * γ * mmDiscQuad α β γ ε) := by positivity
  constructor
  · intro heq
    have hsq : (π - mmDiscControl α β γ ε y) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hπ
    rw [hπ, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]

/-! #### Continuous-time limit as `ε → 0⁺` -/

private lemma tendsto_exp_neg_mul_sub_one_div_nhdsWithin_zero (δ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (Real.exp (-δ * ε) - 1) / ε) (𝓝[>] 0) (𝓝 (-δ)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-δ * t)) (-δ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -δ * t) (-δ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-δ)
    simpa using h1.exp
  have hslope := hderiv.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp [div_eq_inv_mul]

private lemma tendsto_exp_neg_mul_nhdsWithin_zero (δ : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.exp (-δ * ε)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun ε : ℝ ↦ Real.exp (-δ * ε)) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Convergence of the discrete Riccati quadratic coefficient `A_ε` to `α * h` as `ε → 0⁺`. -/
theorem tendsto_mmDiscQuad_nhdsWithin_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ : ℝ) :
    Tendsto (fun ε : ℝ ↦ mmDiscQuad α β (Real.exp (-δ * ε)) ε)
      (𝓝[>] 0) (𝓝 (α * mmContRate α β δ)) := by
  have hq := tendsto_exp_neg_mul_sub_one_div_nhdsWithin_zero δ
  have hexp := tendsto_exp_neg_mul_nhdsWithin_zero δ
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  let g : ℝ → ℝ := fun ε ↦ α * ((Real.exp (-δ * ε) - 1) / ε) + ε * β * Real.exp (-δ * ε)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (-α * δ)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ α * ((Real.exp (-δ * ε) - 1) / ε)) (𝓝[>] 0) (𝓝 (α * (-δ))) :=
      hq.const_mul α
    have h2 : Tendsto (fun ε : ℝ ↦ ε * β * Real.exp (-δ * ε)) (𝓝[>] 0) (𝓝 (0 * β * 1)) :=
      (hid.mul_const β).mul hexp
    simpa [g] using h1.add h2
  have hrad : Tendsto (fun ε : ℝ ↦ g ε ^ 2 + 4 * α * β * Real.exp (-δ * ε))
      (𝓝[>] 0) (𝓝 (α ^ 2 * δ ^ 2 + 4 * α * β)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ g ε ^ 2) (𝓝[>] 0) (𝓝 ((-α * δ) ^ 2)) := hg.pow 2
    have h2 : Tendsto (fun ε : ℝ ↦ 4 * α * β * Real.exp (-δ * ε)) (𝓝[>] 0) (𝓝 (4 * α * β * 1)) :=
      hexp.const_mul (4 * α * β)
    have hadd := h1.add h2
    convert hadd using 2
    ring
  have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt (g ε ^ 2 + 4 * α * β * Real.exp (-δ * ε)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β))) :=
    (Real.continuous_sqrt.tendsto _).comp hrad
  have hden : Tendsto (fun ε : ℝ ↦ 2 * Real.exp (-δ * ε)) (𝓝[>] 0) (𝓝 2) := by
    simpa using hexp.const_mul (2 : ℝ)
  have hlim : Tendsto
      (fun ε : ℝ ↦ (g ε + Real.sqrt (g ε ^ 2 + 4 * α * β * Real.exp (-δ * ε))) /
        (2 * Real.exp (-δ * ε)))
      (𝓝[>] 0) (𝓝 ((-α * δ + Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β)) / 2)) :=
    (hg.add hsqrt).div hden (by norm_num)
  have htarget : (-α * δ + Real.sqrt (α ^ 2 * δ ^ 2 + 4 * α * β)) / 2 =
      α * mmContRate α β δ := by
    rw [mmContRate_def]
    field_simp [hα.ne']
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hε0 : ε ≠ 0 := hεpos.ne'
  rw [mmDiscQuad_def]
  have hlin : α * (Real.exp (-δ * ε) - 1) + ε ^ 2 * β * Real.exp (-δ * ε) = ε * g ε := by
    simp only [g]
    field_simp [hε0]
  have hsq_eq :
      Real.sqrt ((α * (Real.exp (-δ * ε) - 1) + ε ^ 2 * β * Real.exp (-δ * ε)) ^ 2 +
          4 * ε ^ 2 * α * β * Real.exp (-δ * ε)) =
        ε * Real.sqrt (g ε ^ 2 + 4 * α * β * Real.exp (-δ * ε)) := by
    rw [hlin]
    have hfac : (ε * g ε) ^ 2 + 4 * ε ^ 2 * α * β * Real.exp (-δ * ε) =
        ε ^ 2 * (g ε ^ 2 + 4 * α * β * Real.exp (-δ * ε)) := by ring
    have hrad_nonneg : 0 ≤ g ε ^ 2 + 4 * α * β * Real.exp (-δ * ε) := by positivity
    rw [hfac, Real.sqrt_mul' _ hrad_nonneg, Real.sqrt_sq hεpos.le]
  rw [hsq_eq, hlin]
  have hfact : (ε * g ε + ε * Real.sqrt (g ε ^ 2 + 4 * α * β * Real.exp (-δ * ε))) /
      (2 * ε * Real.exp (-δ * ε)) =
      (ε * (g ε + Real.sqrt (g ε ^ 2 + 4 * α * β * Real.exp (-δ * ε)))) /
        (ε * (2 * Real.exp (-δ * ε))) := by ring
  rw [hfact, mul_div_mul_left _ _ hε0]

/-- Convergence of the discrete optimal feedback gain `k_ε` to the continuous-time rate `h`
as `ε → 0⁺`. -/
theorem tendsto_mmDiscGain_nhdsWithin_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ : ℝ) :
    Tendsto (fun ε : ℝ ↦ mmDiscGain α β (Real.exp (-δ * ε)) ε)
      (𝓝[>] 0) (𝓝 (mmContRate α β δ)) := by
  have hA := tendsto_mmDiscQuad_nhdsWithin_zero hα hβ δ
  have hexp := tendsto_exp_neg_mul_nhdsWithin_zero δ
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun ε : ℝ ↦ Real.exp (-δ * ε) * mmDiscQuad α β (Real.exp (-δ * ε)) ε)
      (𝓝[>] 0) (𝓝 (α * mmContRate α β δ)) := by
    simpa [one_mul] using hexp.mul hA
  have hden : Tendsto
      (fun ε : ℝ ↦ α + ε * Real.exp (-δ * ε) * mmDiscQuad α β (Real.exp (-δ * ε)) ε)
      (𝓝[>] 0) (𝓝 α) := by
    simpa using tendsto_const_nhds.add ((hid.mul hexp).mul hA)
  have hdiv : Tendsto
      (fun ε : ℝ ↦ (Real.exp (-δ * ε) * mmDiscQuad α β (Real.exp (-δ * ε)) ε) /
        (α + ε * Real.exp (-δ * ε) * mmDiscQuad α β (Real.exp (-δ * ε)) ε))
      (𝓝[>] 0) (𝓝 ((α * mmContRate α β δ) / α)) := hnum.div hden hα.ne'
  rw [mul_div_cancel_left₀ _ hα.ne'] at hdiv
  simpa only [mmDiscGain_def] using hdiv

/-- Pointwise convergence of the discrete optimal control to the continuous-time optimal control
as `ε → 0⁺`. -/
theorem tendsto_mmDiscControl_nhdsWithin_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ y : ℝ) :
    Tendsto (fun ε : ℝ ↦ mmDiscControl α β (Real.exp (-δ * ε)) ε y)
      (𝓝[>] 0) (𝓝 (mmContControl α β δ y)) := by
  have hk := (tendsto_mmDiscGain_nhdsWithin_zero hα hβ δ).mul_const y |>.neg
  simpa [mmDiscControl_apply, mmContControl_apply] using hk

/-- Pointwise convergence of the discrete optimal value function to the continuous-time value
function as `ε → 0⁺`. -/
theorem tendsto_mmDiscValue_nhdsWithin_zero {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (σ r y : ℝ) :
    Tendsto (fun ε : ℝ ↦ mmDiscValue α β (Real.exp (-δ * ε)) σ r ε y)
      (𝓝[>] 0) (𝓝 (mmContValue α β δ σ r y)) := by
  have hA := tendsto_mmDiscQuad_nhdsWithin_zero hα hβ δ
  have hexp := tendsto_exp_neg_mul_nhdsWithin_zero δ
  have hq : Tendsto (fun ε : ℝ ↦ (1 - Real.exp (-δ * ε)) / ε) (𝓝[>] 0) (𝓝 δ) := by
    have hneg : Tendsto (fun ε : ℝ ↦ -((Real.exp (-δ * ε) - 1) / ε)) (𝓝[>] 0) (𝓝 δ) := by
      simpa using (tendsto_exp_neg_mul_sub_one_div_nhdsWithin_zero δ).neg
    exact hneg.congr fun ε ↦ by ring
  have hnum : Tendsto
      (fun ε : ℝ ↦ r - Real.exp (-δ * ε) * mmDiscQuad α β (Real.exp (-δ * ε)) ε * σ ^ 2)
      (𝓝[>] 0) (𝓝 (r - α * mmContRate α β δ * σ ^ 2)) := by
    simpa [one_mul] using tendsto_const_nhds.sub ((hexp.mul hA).mul_const (σ ^ 2))
  have hconst_lim : Tendsto
      (fun ε : ℝ ↦ (r - Real.exp (-δ * ε) * mmDiscQuad α β (Real.exp (-δ * ε)) ε * σ ^ 2) /
        ((1 - Real.exp (-δ * ε)) / ε))
      (𝓝[>] 0) (𝓝 ((r - α * mmContRate α β δ * σ ^ 2) / δ)) := hnum.div hq hδ.ne'
  have hconst : Tendsto (fun ε : ℝ ↦ mmDiscConst α β (Real.exp (-δ * ε)) σ r ε)
      (𝓝[>] 0) (𝓝 ((r - α * mmContRate α β δ * σ ^ 2) / δ)) := by
    refine hconst_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := (show (0 : ℝ) < ε from hε).ne'
    have hexp_lt : Real.exp (-δ * ε) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [show (0 : ℝ) < ε from hε]
    have h1m : (1 - Real.exp (-δ * ε)) ≠ 0 := by linarith
    rw [mmDiscConst_def]
    field_simp [hε0, h1m]
  have hquad : Tendsto (fun ε : ℝ ↦ -mmDiscQuad α β (Real.exp (-δ * ε)) ε * y ^ 2)
      (𝓝[>] 0) (𝓝 (-α * mmContRate α β δ * y ^ 2)) := by
    simpa [neg_mul] using (hA.neg).mul_const (y ^ 2)
  simpa [mmDiscValue_apply, mmContValue_apply] using hquad.add hconst

/-! #### Discrete transition operator and invariant Gaussian density -/

/-- Stationary variance `σ² / (k (2 - k))` of the discrete AR(1) inventory process
`Y_{n+1} = (1 - k) Y_n + σ W_n`. -/
noncomputable def mmStationaryVar (k σ : ℝ) : ℝ≥0 :=
  Real.toNNReal (σ ^ 2 / (k * (2 - k)))

/-- Definitional equation for `mmStationaryVar`. -/
theorem mmStationaryVar_def (k σ : ℝ) :
    mmStationaryVar k σ = Real.toNNReal (σ ^ 2 / (k * (2 - k))) := by rfl

/-- Real coercion of `mmStationaryVar k σ` when `k ∈ (0, 2)`. -/
theorem coe_mmStationaryVar {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) (σ : ℝ) :
    (mmStationaryVar k σ : ℝ) = σ ^ 2 / (k * (2 - k)) := by
  rw [mmStationaryVar_def, Real.coe_toNNReal]
  have hden : 0 < k * (2 - k) := mul_pos hk.1 (sub_pos.mpr hk.2)
  positivity

/-- For `k ∈ (0, 2)` and `σ > 0`, `mmStationaryVar k σ` is nonzero. -/
theorem mmStationaryVar_ne_zero {k σ : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) (hσ : 0 < σ) :
    mmStationaryVar k σ ≠ 0 := by
  intro h0
  have hcoe : (mmStationaryVar k σ : ℝ) = 0 := by simpa using congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h0
  rw [coe_mmStationaryVar hk σ] at hcoe
  have hden : 0 < k * (2 - k) := mul_pos hk.1 (sub_pos.mpr hk.2)
  have hpos : 0 < σ ^ 2 / (k * (2 - k)) := div_pos (sq_pos_of_pos hσ) hden
  linarith

/-- Variance fixed-point equation `(1 - k)² v + σ² = v` for `v = mmStationaryVar k σ`. -/
theorem mmStationaryVar_fixed {k σ : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) :
    NNReal.mk ((1 - k) ^ 2) (sq_nonneg _) * mmStationaryVar k σ + Real.toNNReal (σ ^ 2) =
      mmStationaryVar k σ := by
  apply NNReal.eq
  have hden : k * (2 - k) ≠ 0 := (mul_pos hk.1 (sub_pos.mpr hk.2)).ne'
  change (1 - k) ^ 2 * (mmStationaryVar k σ : ℝ) + (Real.toNNReal (σ ^ 2) : ℝ) =
    (mmStationaryVar k σ : ℝ)
  rw [coe_mmStationaryVar hk σ, Real.coe_toNNReal _ (sq_nonneg σ)]
  calc
    (1 - k) ^ 2 * (σ ^ 2 / (k * (2 - k))) + σ ^ 2
        = ((1 - k) ^ 2 + k * (2 - k)) * (σ ^ 2 / (k * (2 - k))) := by
            rw [add_mul, mul_div_cancel₀ _ hden]
    _ = σ ^ 2 / (k * (2 - k)) := by
            rw [show (1 - k) ^ 2 + k * (2 - k) = 1 by ring, one_mul]

/-- Discrete-time transition integral operator `(𝒯 s)(y) = ∫ p(y | x) s(x) dx` for
`Y_{n+1} = (1 - k) Y_n + σ W_n`. -/
noncomputable def mmTransitionOp (k σ : ℝ) (s : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, ProbabilityTheory.gaussianPDFReal ((1 - k) * x) (Real.toNNReal (σ ^ 2)) y * s x

/-- Definitional equation for `mmTransitionOp`. -/
theorem mmTransitionOp_def (k σ : ℝ) (s : ℝ → ℝ) :
    mmTransitionOp k σ s =
      fun y ↦ ∫ x,
        ProbabilityTheory.gaussianPDFReal ((1 - k) * x) (Real.toNNReal (σ ^ 2)) y * s x := by rfl

/-- Stationary Gaussian probability density `s*(y)` of the controlled discrete inventory process. -/
noncomputable def mmStationaryDensity (k σ y : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (mmStationaryVar k σ) y

/-- Definitional equation for `mmStationaryDensity`. -/
theorem mmStationaryDensity_def (k σ : ℝ) :
    mmStationaryDensity k σ =
      fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (mmStationaryVar k σ) y := by rfl

/-- Explicit closed form of `mmStationaryDensity` matching
`(√(k(2 - k)) / (√(2 π) σ)) * exp(-y² k(2 - k) / (2 σ²))`. -/
theorem mmStationaryDensity_eq_explicit {k σ : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) (hσ : 0 < σ)
    (y : ℝ) :
    mmStationaryDensity k σ y =
      (Real.sqrt (k * (2 - k)) / (Real.sqrt (2 * Real.pi) * σ)) *
        Real.exp (-(y ^ 2 * k * (2 - k)) / (2 * σ ^ 2)) := by
  rw [mmStationaryDensity, ProbabilityTheory.gaussianPDFReal_def]
  simp only [coe_mmStationaryVar hk σ, sub_zero]
  have hden_pos : 0 < k * (2 - k) := mul_pos hk.1 (sub_pos.mpr hk.2)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpref :
      (Real.sqrt (2 * Real.pi * (σ ^ 2 / (k * (2 - k)))))⁻¹ =
        Real.sqrt (k * (2 - k)) / (Real.sqrt (2 * Real.pi) * σ) := by
    rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_mul hpi_pos.le,
      Real.sqrt_sq hσ.le, inv_div]
  have hexp :
      -y ^ 2 / (2 * (σ ^ 2 / (k * (2 - k)))) = -(y ^ 2 * k * (2 - k)) / (2 * σ ^ 2) := by
    have hden0 : k * (2 - k) ≠ 0 := hden_pos.ne'
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp [hden0, hσ0]
  rw [hpref, hexp]

/-- Measure-level invariance of `𝒩(0, σ² / (k(2 - k)))` under linear scaling by `1 - k` and
convolution with independent Gaussian noise `𝒩(0, σ²)`. -/
theorem mm_gaussian_map_add_invariant {k σ : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) :
    ((ProbabilityTheory.gaussianReal 0 (mmStationaryVar k σ)).map ((1 - k) * ·)) ∗
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)) =
      ProbabilityTheory.gaussianReal 0 (mmStationaryVar k σ) := by
  rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero,
    ProbabilityTheory.gaussianReal_conv_gaussianReal, add_zero, mmStationaryVar_fixed hk]

/-- Random-variable form of measure invariance: if `X ~ 𝒩(0, σ² / (k(2 - k)))` and
`N ~ 𝒩(0, σ²)` are independent, then `(1 - k) X + N ~ 𝒩(0, σ² / (k(2 - k)))`. -/
theorem mm_gaussian_hasLaw_invariant {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {k σ : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) {X N : Ω → ℝ}
    (hXN : ProbabilityTheory.IndepFun X N P)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 (mmStationaryVar k σ)) P)
    (hN : ProbabilityTheory.HasLaw N
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (1 - k) * X ω + N ω)
      (ProbabilityTheory.gaussianReal 0 (mmStationaryVar k σ)) P := by
  have hX' : ProbabilityTheory.HasLaw (fun ω ↦ (1 - k) * X ω)
      (ProbabilityTheory.gaussianReal 0
        (NNReal.mk ((1 - k) ^ 2) (sq_nonneg _) * mmStationaryVar k σ)) P := by
    simpa [mul_zero] using ProbabilityTheory.gaussianReal_const_mul hX (1 - k)
  have hXN' : ProbabilityTheory.IndepFun (fun ω ↦ (1 - k) * X ω) N P :=
    hXN.comp (measurable_const_mul (1 - k)) measurable_id
  have hmap := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hXN' hX' hN
  refine ⟨hX'.aemeasurable.add hN.aemeasurable, ?_⟩
  simpa [Pi.add_def, add_zero, mmStationaryVar_fixed hk] using hmap

/-- Detailed-balance identity for the discrete linear-Gaussian transition kernel and stationary
density: `p(y | x) s*(x) = s*(y) p(x | y)`. -/
theorem mmTransitionKernel_detailed_balance {k σ : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) (hσ : 0 < σ)
    (x y : ℝ) :
    ProbabilityTheory.gaussianPDFReal ((1 - k) * x) (Real.toNNReal (σ ^ 2)) y *
        mmStationaryDensity k σ x =
      mmStationaryDensity k σ y *
        ProbabilityTheory.gaussianPDFReal ((1 - k) * y) (Real.toNNReal (σ ^ 2)) x := by
  simp_rw [mmStationaryDensity, ProbabilityTheory.gaussianPDFReal_def]
  simp only [coe_mmStationaryVar hk σ, Real.coe_toNNReal _ (sq_nonneg σ), sub_zero]
  have hden0 : k * (2 - k) ≠ 0 := (mul_pos hk.1 (sub_pos.mpr hk.2)).ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hexp :
      -(y - (1 - k) * x) ^ 2 / (2 * σ ^ 2) + -x ^ 2 / (2 * (σ ^ 2 / (k * (2 - k)))) =
        -y ^ 2 / (2 * (σ ^ 2 / (k * (2 - k)))) + -(x - (1 - k) * y) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hden0, hσ0]
    ring
  rw [mul_mul_mul_comm, ← Real.exp_add, hexp, Real.exp_add]
  ring

/-- Exact pointwise fixed-point theorem: `𝒯 s* = s*` for all `k ∈ (0, 2)` and `σ > 0`. -/
theorem mmTransitionOp_mmStationaryDensity {k σ : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) (hσ : 0 < σ)
    (y : ℝ) :
    mmTransitionOp k σ (mmStationaryDensity k σ) y = mmStationaryDensity k σ y := by
  rw [mmTransitionOp]
  have hcongr :
      (fun x : ℝ ↦
        ProbabilityTheory.gaussianPDFReal ((1 - k) * x) (Real.toNNReal (σ ^ 2)) y *
          mmStationaryDensity k σ x) =
      fun x : ℝ ↦
        mmStationaryDensity k σ y *
          ProbabilityTheory.gaussianPDFReal ((1 - k) * y) (Real.toNNReal (σ ^ 2)) x := by
    ext x
    exact mmTransitionKernel_detailed_balance hk hσ x y
  rw [hcongr, integral_const_mul]
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by
    intro h0
    have hcoe : (Real.toNNReal (σ ^ 2) : ℝ) = 0 := by
      simpa using congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) h0
    rw [Real.coe_toNNReal _ (sq_nonneg σ)] at hcoe
    nlinarith
  rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one ((1 - k) * y) hv, mul_one]

/-- The unit-timestep optimal feedback gain `mmDiscGain α β γ 1` lies in `(0, 2)`. -/
theorem mmDiscGain_one_mem_Ioo {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    mmDiscGain α β γ 1 ∈ Set.Ioo (0 : ℝ) 2 := by
  refine ⟨mmDiscGain_pos hα hβ hγ zero_lt_one, ?_⟩
  have hlt := mmDiscGain_mul_lt_one hα hβ hγ zero_lt_one
  linarith

/-- Specialization of measure invariance to the unit-timestep optimal gain
`k₁ = mmDiscGain α β γ 1`. -/
theorem mmDisc_gaussian_map_add_invariant {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (σ : ℝ) :
    ((ProbabilityTheory.gaussianReal 0 (mmStationaryVar (mmDiscGain α β γ 1) σ)).map
          ((1 - mmDiscGain α β γ 1) * ·)) ∗
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)) =
      ProbabilityTheory.gaussianReal 0 (mmStationaryVar (mmDiscGain α β γ 1) σ) :=
  mm_gaussian_map_add_invariant (mmDiscGain_one_mem_Ioo hα hβ hγ)

/-- Specialization of the density fixed-point theorem `𝒯 s* = s*` to the unit-timestep optimal
gain `k₁ = mmDiscGain α β γ 1`. -/
theorem mmDisc_transitionOp_stationaryDensity {α β γ σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hσ : 0 < σ) (y : ℝ) :
    mmTransitionOp (mmDiscGain α β γ 1) σ (mmStationaryDensity (mmDiscGain α β γ 1) σ) y =
      mmStationaryDensity (mmDiscGain α β γ 1) σ y :=
  mmTransitionOp_mmStationaryDensity (mmDiscGain_one_mem_Ioo hα hβ hγ) hσ y

/-! ### Part 3: ESN least-squares reformulation and one-step offline policy iteration -/

/-- Market making reward functional `ℛ(z) = -(α a_{-1}² + β y₀²)` on two-sided
`(inventory, action)` sequences `z ∈ (ℝ²)ℤ`. -/
def mmRewardFunctional (α β : ℝ) (z : SeqSpace 2) : ℝ :=
  -(α * (z (-1) 1) ^ 2 + β * (z 0 0) ^ 2)

/-- Definitional equation for `mmRewardFunctional`. -/
theorem mmRewardFunctional_def (α β : ℝ) :
    mmRewardFunctional α β = fun z ↦ -(α * (z (-1) 1) ^ 2 + β * (z 0 0) ^ 2) := by rfl

/-- Pointwise evaluation formula for `mmRewardFunctional`. -/
@[simp]
lemma mmRewardFunctional_apply (α β : ℝ) (z : SeqSpace 2) :
    mmRewardFunctional α β z = -(α * (z (-1) 1) ^ 2 + β * (z 0 0) ^ 2) := by rfl

/-- The market making reward functional is causal: it depends only on coordinates at times
`k ≤ 0`. -/
theorem isCausalFunctional_mmRewardFunctional (α β : ℝ) :
    IsCausalFunctional (mmRewardFunctional α β) := by
  rw [isCausalFunctional_iff]
  intro z y hzy
  have hm1 : z (-1) = y (-1) := hzy (-1) (by omega)
  have h0 : z 0 = y 0 := hzy 0 le_rfl
  simp [mmRewardFunctional_apply, hm1, h0]

/-- The market making reward functional is continuous on `(ℝ²)ℤ`. -/
theorem continuous_mmRewardFunctional (α β : ℝ) :
    Continuous (mmRewardFunctional α β) := by
  rw [mmRewardFunctional_def]
  have h1 : Continuous (fun z : SeqSpace 2 ↦ z (-1) 1) :=
    (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp (continuous_apply (-1 : ℤ))
  have h2 : Continuous (fun z : SeqSpace 2 ↦ z 0 0) :=
    (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp (continuous_apply (0 : ℤ))
  fun_prop

/-- Temporal-difference design matrix `Ξ ∈ ℝ^{ℓ × n}` whose `k`-th row is
`(x_k - γ x_{k+1})ᵀ`. -/
def mmDesignMatrix {ℓ n : ℕ} (γ : ℝ) (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin ℓ) (Fin n) ℝ :=
  Matrix.of fun k j ↦ x k.castSucc j - γ * x k.succ j

/-- Entrywise evaluation of `mmDesignMatrix`. -/
@[simp]
lemma mmDesignMatrix_apply {ℓ n : ℕ} (γ : ℝ) (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n))
    (k : Fin ℓ) (j : Fin n) :
    mmDesignMatrix γ x k j = x k.castSucc j - γ * x k.succ j := by rfl

/-- Regularized temporal-difference least-squares objective
`∑_{k=0}^{ℓ-1} (⟨W, x_k - γ x_{k+1}⟩ - u_k)² + λ ‖W‖²`. -/
noncomputable def mmLsqObjective {ℓ n : ℕ} (γ lam : ℝ)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin ℓ))
    (W : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin ℓ, (inner ℝ W (x k.castSucc - γ • x k.succ) - u k) ^ 2 + lam * ‖W‖ ^ 2

/-- Definitional equation for `mmLsqObjective`. -/
theorem mmLsqObjective_def {ℓ n : ℕ} (γ lam : ℝ)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin ℓ)) :
    mmLsqObjective γ lam x u =
      fun W ↦ ∑ k : Fin ℓ, (inner ℝ W (x k.castSucc - γ • x k.succ) - u k) ^ 2 + lam * ‖W‖ ^ 2 :=
  by rfl

/-- Each coordinate of `(mmDesignMatrix γ x).toEuclideanLin W` equals
`⟨W, x_k - γ x_{k+1}⟩`. -/
theorem mmDesignMatrix_toEuclideanLin_apply {ℓ n : ℕ} (γ : ℝ)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (W : EuclideanSpace ℝ (Fin n)) (k : Fin ℓ) :
    (mmDesignMatrix γ x).toEuclideanLin W k = inner ℝ W (x k.castSucc - γ • x k.succ) := by
  have h1 : (mmDesignMatrix γ x).toEuclideanLin W k =
      ∑ j : Fin n, mmDesignMatrix γ x k j * W j := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, mmDesignMatrix_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]

/-- Identification of `mmLsqObjective` with `Matrix.tikhonovObjective`. -/
theorem mmLsqObjective_eq_tikhonovObjective {ℓ n : ℕ} (γ lam : ℝ)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin ℓ))
    (W : EuclideanSpace ℝ (Fin n)) :
    mmLsqObjective γ lam x u W = (mmDesignMatrix γ x).tikhonovObjective u lam W := by
  rw [mmLsqObjective, Matrix.tikhonovObjective_def,
    EuclideanSpace.norm_sq_eq ((mmDesignMatrix γ x).toEuclideanLin W - u)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, mmDesignMatrix_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]

/-- Tikhonov regularized temporal-difference readout vector
`W = (Ξᵀ Ξ + λ I)⁻¹ Ξᵀ u`. -/
noncomputable def mmTrainedReadout {ℓ n : ℕ} (γ lam : ℝ)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin ℓ)) :
    EuclideanSpace ℝ (Fin n) :=
  ((mmDesignMatrix γ x).tikhonovMatrix lam).toEuclideanLin u

/-- Definitional equation for `mmTrainedReadout`. -/
theorem mmTrainedReadout_def {ℓ n : ℕ} (γ lam : ℝ)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin ℓ)) :
    mmTrainedReadout γ lam x u =
      ((mmDesignMatrix γ x).tikhonovMatrix lam).toEuclideanLin u := by rfl

/-- Explicit normal-equation matrix formula `W = ((Ξᵀ Ξ + λ I)⁻¹ Ξᵀ) u`. -/
theorem mmTrainedReadout_eq_inv_mul {ℓ n : ℕ} (γ lam : ℝ)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin ℓ)) :
    let Ξ := mmDesignMatrix γ x
    mmTrainedReadout γ lam x u = ((Ξᵀ * Ξ + lam • 1)⁻¹ * Ξᵀ).toEuclideanLin u := by
  intro Ξ
  rw [mmTrainedReadout_def, Matrix.tikhonovMatrix_def]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The trained readout satisfies the Tikhonov normal equations
`(Ξᵀ Ξ + λ I) W = Ξᵀ u` whenever `λ > 0`. -/
theorem mmTrainedReadout_normal_eq {ℓ n : ℕ} (γ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin ℓ)) :
    let Ξ := mmDesignMatrix γ x
    (Ξᵀ * Ξ + lam • 1).toEuclideanLin (mmTrainedReadout γ lam x u) = Ξᵀ.toEuclideanLin u := by
  intro Ξ
  have hstat := Matrix.tikhonovMatrix_stationary_eq Ξ u hlam
  dsimp only at hstat
  have hconj : Ξᴴ = Ξᵀ := Matrix.conjTranspose_eq_transpose_of_trivial Ξ
  rw [hconj, map_sub] at hstat
  have hadd : (Ξᵀ * Ξ + lam • 1).toEuclideanLin (mmTrainedReadout γ lam x u) =
      Ξᵀ.toEuclideanLin (Ξ.toEuclideanLin (mmTrainedReadout γ lam x u)) +
        lam • mmTrainedReadout γ lam x u := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rw [hadd]
  have hsub : Ξᵀ.toEuclideanLin (Ξ.toEuclideanLin (mmTrainedReadout γ lam x u)) +
      lam • mmTrainedReadout γ lam x u - Ξᵀ.toEuclideanLin u = 0 := by
    rw [mmTrainedReadout_def]
    simpa [sub_add_eq_add_sub] using hstat
  exact sub_eq_zero.mp hsub

/-- Tikhonov normal-equation minimizer equivalence: for `λ > 0`, a readout vector `W` globally
minimizes the regularized TD least-squares objective if and only if
`W = mmTrainedReadout γ lam x u`. -/
theorem mm_lsq_normal_eq {ℓ n : ℕ} (γ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin ℓ))
    (W : EuclideanSpace ℝ (Fin n)) :
    (∀ W' : EuclideanSpace ℝ (Fin n),
        mmLsqObjective γ lam x u W ≤ mmLsqObjective γ lam x u W') ↔
      W = mmTrainedReadout γ lam x u := by
  have hleast := Matrix.isLeast_tikhonovObjective (mmDesignMatrix γ x) u hlam
  constructor
  · intro hmin
    have hle1 : (mmDesignMatrix γ x).tikhonovObjective u lam W ≤
        (mmDesignMatrix γ x).tikhonovObjective u lam (mmTrainedReadout γ lam x u) := by
      simpa [mmLsqObjective_eq_tikhonovObjective] using hmin (mmTrainedReadout γ lam x u)
    have hle2 : (mmDesignMatrix γ x).tikhonovObjective u lam (mmTrainedReadout γ lam x u) ≤
        (mmDesignMatrix γ x).tikhonovObjective u lam W :=
      hleast.2 ⟨W, rfl⟩
    exact (Matrix.tikhonovObjective_eq_iff (mmDesignMatrix γ x) u hlam W).mp (le_antisymm hle1 hle2)
  · intro hW W'
    rw [hW, mmLsqObjective_eq_tikhonovObjective, mmLsqObjective_eq_tikhonovObjective,
      mmTrainedReadout_def]
    exact hleast.2 ⟨W', rfl⟩

/-- Pack an `(inventory, action)` pair `(y, a)` into `EuclideanSpace ℝ (Fin 2)`. -/
def mmPairVec (y a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y, a]

/-- Coordinate evaluation of `mmPairVec` at index `0`. -/
@[simp]
lemma mmPairVec_zero (y a : ℝ) : mmPairVec y a 0 = y := by rfl

/-- Coordinate evaluation of `mmPairVec` at index `1`. -/
@[simp]
lemma mmPairVec_one (y a : ℝ) : mmPairVec y a 1 = a := by rfl

/-- Reservoir state trajectory `x₀, x₁, ..., x_ℓ` driven by an input sequence `z : Fin ℓ → ℝ²`
under the ESN state update `x_{k+1} = σ(A x_k + C z_k + ζ)`. -/
noncomputable def mmCollectStates {ℓ n : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : Fin ℓ → EuclideanSpace ℝ (Fin 2)) :
    Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction x₀ fun k xk ↦ p.update xk (z k)

/-- Initial state of `mmCollectStates`. -/
@[simp]
lemma mmCollectStates_zero {ℓ n : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : Fin ℓ → EuclideanSpace ℝ (Fin 2)) :
    mmCollectStates p x₀ z 0 = x₀ := by
  simp [mmCollectStates]

/-- Recursive update step of `mmCollectStates`. -/
@[simp]
lemma mmCollectStates_succ {ℓ n : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : Fin ℓ → EuclideanSpace ℝ (Fin 2)) (k : Fin ℓ) :
    mmCollectStates p x₀ z k.succ = p.update (mmCollectStates p x₀ z k.castSucc) (z k) := by
  simp [mmCollectStates]

/-- Predicted value `Wᵀ σ(A x + C (y, a) + ζ)` of taking action `a` at state `(x, y)`. -/
noncomputable def mmActionScore {n : ℕ} (p : ESNParams n 2)
    (W x : EuclideanSpace ℝ (Fin n)) (y a : ℝ) : ℝ :=
  inner ℝ W (p.update x (mmPairVec y a))

/-- Definitional equation for `mmActionScore`. -/
theorem mmActionScore_def {n : ℕ} (p : ESNParams n 2) (W x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    mmActionScore p W x y = fun a ↦ inner ℝ W (p.update x (mmPairVec y a)) := by rfl

/-- Deterministic index achieving the maximum of a real-valued function on `Fin (m + 1)`. -/
noncomputable def argmaxFin : {m : ℕ} → (Fin (m + 1) → ℝ) → Fin (m + 1)
  | 0, _ => 0
  | m + 1, f =>
    let i := argmaxFin (fun j : Fin (m + 1) ↦ f j.castSucc)
    if f i.castSucc < f (Fin.last (m + 1)) then Fin.last (m + 1) else i.castSucc

/-- `argmaxFin f` maximizes `f` over `Fin (m + 1)`. -/
theorem le_apply_argmaxFin : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (j : Fin (m + 1)),
    f j ≤ f (argmaxFin f)
  | 0, f, j => by
    have hj : j = 0 := Fin.ext (by omega)
    simp [argmaxFin, hj]
  | m + 1, f, j => by
    dsimp only [argmaxFin]
    set i := argmaxFin (fun k : Fin (m + 1) ↦ f k.castSucc)
    have ih : ∀ k : Fin (m + 1), f k.castSucc ≤ f i.castSucc :=
      fun k ↦ le_apply_argmaxFin (fun k : Fin (m + 1) ↦ f k.castSucc) k
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · split_ifs with hlt
      · exact le_rfl
      · exact le_of_not_gt hlt
    · split_ifs with hlt
      · exact (ih k).trans hlt.le
      · exact ih k

/-- Greedy trial action maximizing the ESN-predicted value `mmActionScore` over a nonempty finite
family of candidate actions `trials : Fin (m + 1) → ℝ`. -/
noncomputable def mmGreedyAction {n m : ℕ} (p : ESNParams n 2)
    (W x : EuclideanSpace ℝ (Fin n)) (y : ℝ) (trials : Fin (m + 1) → ℝ) : ℝ :=
  trials (argmaxFin fun i ↦ mmActionScore p W x y (trials i))

/-- Every greedy action is selected from the provided candidate trial actions. -/
theorem mmGreedyAction_mem {n m : ℕ} (p : ESNParams n 2)
    (W x : EuclideanSpace ℝ (Fin n)) (y : ℝ) (trials : Fin (m + 1) → ℝ) :
    ∃ i : Fin (m + 1), mmGreedyAction p W x y trials = trials i :=
  ⟨argmaxFin fun i ↦ mmActionScore p W x y (trials i), rfl⟩

/-- The greedy action achieves the maximum ESN-predicted value among all candidate trial actions. -/
theorem mmActionScore_le_mmGreedyAction {n m : ℕ} (p : ESNParams n 2)
    (W x : EuclideanSpace ℝ (Fin n)) (y : ℝ) (trials : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    mmActionScore p W x y (trials i) ≤
      mmActionScore p W x y (mmGreedyAction p W x y trials) :=
  le_apply_argmaxFin (fun j ↦ mmActionScore p W x y (trials j)) i

/-- Greedy rollout reservoir state trajectory starting from `xInit` under readout `W`. -/
noncomputable def mmRolloutStates {L n m : ℕ} (p : ESNParams n 2)
    (W xInit : EuclideanSpace ℝ (Fin n)) (y : Fin L → ℝ)
    (trials : Fin L → Fin (m + 1) → ℝ) : Fin (L + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction xInit fun k xk ↦
    p.update xk (mmPairVec (y k) (mmGreedyAction p W xk (y k) (trials k)))

/-- Initial state of `mmRolloutStates`. -/
@[simp]
lemma mmRolloutStates_zero {L n m : ℕ} (p : ESNParams n 2)
    (W xInit : EuclideanSpace ℝ (Fin n)) (y : Fin L → ℝ)
    (trials : Fin L → Fin (m + 1) → ℝ) :
    mmRolloutStates p W xInit y trials 0 = xInit := by
  rcases p with ⟨_, _, _⟩
  simp [mmRolloutStates]

/-- Recursive update step of `mmRolloutStates`. -/
@[simp]
lemma mmRolloutStates_succ {L n m : ℕ} (p : ESNParams n 2)
    (W xInit : EuclideanSpace ℝ (Fin n)) (y : Fin L → ℝ)
    (trials : Fin L → Fin (m + 1) → ℝ) (k : Fin L) :
    mmRolloutStates p W xInit y trials k.succ =
      p.update (mmRolloutStates p W xInit y trials k.castSucc)
        (mmPairVec (y k)
          (mmGreedyAction p W (mmRolloutStates p W xInit y trials k.castSucc) (y k)
            (trials k))) := by
  rcases p with ⟨_, _, _⟩
  simp [mmRolloutStates]

/-- One-step offline ESN policy iteration procedure for market making: collects training
reservoir states, solves the Tikhonov TD least-squares readout problem, and rolls out the
greedy improved policy over candidate trial actions. Returns `(W, xEval, aEval)`. -/
noncomputable def mmOneStepAlgorithm {ℓ L n m : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ lam : ℝ)
    (zTrain : Fin ℓ → EuclideanSpace ℝ (Fin 2)) (uTrain : EuclideanSpace ℝ (Fin ℓ))
    (yEval : Fin L → ℝ) (trials : Fin L → Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) × (Fin (L + 1) → EuclideanSpace ℝ (Fin n)) × (Fin L → ℝ) :=
  let xTrain := mmCollectStates p x₀ zTrain
  let W := mmTrainedReadout γ lam xTrain uTrain
  let xEval := mmRolloutStates p W (xTrain (Fin.last ℓ)) yEval trials
  let aEval := fun k : Fin L ↦ mmGreedyAction p W (xEval k.castSucc) (yEval k) (trials k)
  (W, xEval, aEval)

/-- End-to-end characterization of the one-step offline ESN policy iteration procedure:
the trained readout uniquely minimizes the Tikhonov TD objective, the rollout starts at the
terminal training reservoir state, every rollout action maximizes the predicted ESN value over
its trial set, and each rollout reservoir state follows the ESN update equation. -/
theorem mmOneStepAlgorithm_spec {ℓ L n m : ℕ} (p : ESNParams n 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (zTrain : Fin ℓ → EuclideanSpace ℝ (Fin 2)) (uTrain : EuclideanSpace ℝ (Fin ℓ))
    (yEval : Fin L → ℝ) (trials : Fin L → Fin (m + 1) → ℝ) :
    let res := mmOneStepAlgorithm p x₀ γ lam zTrain uTrain yEval trials
    let W := res.1
    let xEval := res.2.1
    let aEval := res.2.2
    (∀ W', mmLsqObjective γ lam (mmCollectStates p x₀ zTrain) uTrain W ≤
        mmLsqObjective γ lam (mmCollectStates p x₀ zTrain) uTrain W') ∧
      xEval 0 = mmCollectStates p x₀ zTrain (Fin.last ℓ) ∧
      (∀ (k : Fin L) (i : Fin (m + 1)),
        mmActionScore p W (xEval k.castSucc) (yEval k) (trials k i) ≤
          mmActionScore p W (xEval k.castSucc) (yEval k) (aEval k)) ∧
      (∀ k : Fin L,
        xEval k.succ = p.update (xEval k.castSucc) (mmPairVec (yEval k) (aEval k))) := by
  dsimp only [mmOneStepAlgorithm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mm_lsq_normal_eq γ hlam (mmCollectStates p x₀ zTrain) uTrain _).mpr rfl
  · exact mmRolloutStates_zero _ _ _ _ _
  · intro k i
    exact mmActionScore_le_mmGreedyAction p _ _ _ _ i
  · intro k
    exact mmRolloutStates_succ _ _ _ _ _ k

end

end Papers.arxiv_2102_06258
