module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, "A two-dimensional
   stabilized discontinuous Galerkin method on curvilinear embedded boundary grids",
   arXiv:2102.01857 (v2), https://arxiv.org/abs/2102.01857. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyFlux
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.ModalBasis
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Numerical Benchmarks, Ringleb Hodograph Analysis (Erratum 3), and Limiters

Formalization of the Section 6 numerical benchmarks, exact analytical reference solutions,
discrete error metrics, reflecting boundary flux, and shock/positivity limiters of
`arXiv:2102.01857v2` (`main.tex` §6):

1. **Discrete error metrics & steady-state stopping** (§6): `discreteL1Error`, `discreteLinfError`,
   `discreteL1Error_le_mul_discreteLinfError`, relative FV comparison errors `fvDomainError`
   ($E_d$) and `fvBoundaryError` ($E_b$), and `SatisfiesStoppingCriterion` at `10⁻¹³`.
2. **Solid body rotation** (§6.1): divergence-free angular velocity `sbrVelocity` ($\omega =
   2\pi/5$ around $(3/2, 3/2)$), zero boundary normal flux on concentric circles ($R_1 = 3/4$,
   $R_2 = 5/4$), `TauCeti.Real.erf` angular pulse `sbrPulse`, and exact characteristic rotation
   `sbrRotateBack` / `sbrExactSol` with radius invariance, period $T = 5$, and exact PDE proof.
3. **2D Euler, reflecting wall flux, Ringleb flow & Erratum 3** (§6.2): `reflectingWallFlux` and
   exact slip-wall collapse of `normalFlux (eulerFlux γ)`; `ringlebJ` with exact derivative
   $J'(c) = -(c^6(1 - c^2))^{-1}$ and strict antitonicity on $(0, 1)$; isentropic entropy
   invariance, Bernoulli total enthalpy invariance, velocity-magnitude identity, sonic-line
   characterization, streamline-parameter recovery, repaired isotach circle `(4 * ρ^2 * q^4)⁻¹`,
   and compiling counterexample refuting the printed `(4 * ρ^2 * k^4)⁻¹` equation.
4. **Five-obstacle pressure pulse scattering** (§6.3): `pulseObstacleAngle` and
   `pulseObstacleCenter` on `ZMod 5` at distance $5$ from $(10, 10)$ with exact $\mathbb{Z}_5$
   symmetry, and globally admissible rotationally invariant Gaussian state `pulseInitState`.
5. **Double Mach reflection, Mach-10 Rankine–Hugoniot & limiters** (§6.4): orthonormal $30^\circ$
   wedge frame; exact admissible states `dmrLeftState`, `dmrRightState` satisfying the Mach-10
   Rankine–Hugoniot jump and bridging to `CompressibleEuler.normalShockDensityRatio`,
   `normalShockPressureRatio`, and `normalShockEntropyLogJump_pos`; characteristic MC limiter
   (`minmod3`, `mcCharLimiter`), characteristic Barth–Jespersen limiter (`barthJespersenRatio`,
   `barthJespersenFactor`, `barthJespersenCharLimiter`), and Zhang–Shu density-then-pressure
   positivity limiter via concavity of `CompressibleEuler.eulerPressureOfCons`.

## Main declarations

* `discreteL1Error`, `discreteL1Error_nonneg`, `discreteL1Error_eq_zero_iff`,
  `discreteL1Error_triangle`, `discreteLinfError`, `discreteLinfError_nonneg`,
  `discreteLinfError_le_iff`, `discreteLinfError_eq_zero_iff`,
  `discreteL1Error_le_mul_discreteLinfError`, `fvDomainError`, `fvBoundaryError`,
  `SatisfiesStoppingCriterion`, `stoppingTol`, `satisfiesStoppingCriterion_pos_witness`,
  `satisfiesStoppingCriterion_neg_witness`.
* `sbrOmega`, `sbrVelocity`, `sbrVelocity_div_free`, `sbrVelocity_dot_radial`,
  `sbrNormalFlux_circle_eq_zero`, `sbrPulse`, `sbrPulse_neg`, `differentiable_sbrPulse`,
  `abs_sbrPulse_lt_one`, `sbrPulse_zero`, `sbrPulse_pos`, `sbrPulse_pos_of_abs_lt`,
  `sbrRotateBack`, `sbrRotateBack_radius_sq`, `sbrRotateBack_period`, `sbrExactSol`,
  `sbrExactSol_period`, `sbrExactSol_satisfies_pde`.
* `reflectingWallFlux`, `normalFlux_eulerFlux_eq_reflectingWallFlux`, `ringlebJ`,
  `hasDerivAt_ringlebJ`, `strictAntiOn_ringlebJ`, `ringlebSpeed`, `ringlebDensity`,
  `ringlebPressure`, `ringlebX`, `ringlebY`, `ringlebVelV`, `ringlebVelU`,
  `ringleb_isentropic_entropy`, `ringleb_bernoulli`, `ringleb_vel_sq_add`,
  `ringleb_mach_eq_one_iff`, `ringleb_isotach_circle`, `ringleb_streamline_k_eq`,
  `ringleb_literal_isotach_counterexample`.
* `pulseObstacleAngle`, `pulseObstacleCenter`, `pulseObstacleCenter_dist`,
  `pulseRotateAroundCenter`, `pulseObstacleCenter_zmod5_symmetry`, `pulseDecayCoeff`,
  `pulseInitPressure`, `pulseInitState`, `pulseInitState_rot_invariant`,
  `pulseInitState_mem_eulerAdmissibleSet`, `pulseInitPressure_half_max`.
* `dmrWedgeTangent`, `dmrWedgeNormal`, `norm_dmrWedgeTangent`, `norm_dmrWedgeNormal`,
  `inner_dmrWedgeTangent_dmrWedgeNormal`, `dmrLeftState`, `dmrRightState`,
  `dmrLeftState_mem_eulerAdmissibleSet`, `dmrRightState_mem_eulerAdmissibleSet`,
  `dmr_rankine_hugoniot`, `dmr_density_ratio_eq`, `dmr_pressure_ratio_eq`,
  `dmr_entropy_jump_pos`, `dmr_specificEntropy_lt`, `minmod3`, `mcCharLimiter`,
  `mcCharLimiter_const`, `mcCharLimiter_affine`, `barthJespersenRatio`, `barthJespersenFactor`,
  `barthJespersenCharLimiter`, `barthJespersenFactor_mem_Icc`, `barthJespersenFactor_range`,
  `barthJespersenFactor_eq_one_of_mem_Icc`, `barthJespersenCharLimiter_range`,
  `barthJespersenCharLimiter_eq_self`, `concaveOn_eulerPressureOfCons_posDensity`,
  `concaveOn_eulerPressureOfCons`, `concaveOn_eulerDensity`,
  `eulerDensityPositivityLimiter_spec`, `eulerPressurePositivityLimiter_spec`,
  `eulerTwoStagePositivityLimiter_spec`.

## Source correspondence

* `main.tex`:
  - `\label{sec:numex}`, `\label{eq:l1_linf_standard}` (lines 778–785): `discreteL1Error`,
    `discreteLinfError`, `discreteL1Error_le_mul_discreteLinfError`.
  - `\label{eq:fv_error}` (lines 830–834): `fvDomainError`, `fvBoundaryError`.
  - `\label{sec:solid}` (lines 793–815): `sbrOmega`, `sbrVelocity`, `sbrPulse`, `sbrRotateBack`,
    `sbrExactSol`, `sbrExactSol_period`, `sbrExactSol_satisfies_pde`.
  - `\label{eq:euler}`, `\label{eq:refl}`, `\label{eq:stopping}` (lines 1001–1063):
    `reflectingWallFlux`, `normalFlux_eulerFlux_eq_reflectingWallFlux`, `ringlebJ`,
    `hasDerivAt_ringlebJ`, `ringleb_isentropic_entropy`, `ringleb_bernoulli`,
    `ringleb_isotach_circle`, `ringleb_streamline_k_eq`, `ringleb_literal_isotach_counterexample`,
    `SatisfiesStoppingCriterion`, `stoppingTol`.
  - §6.3 (lines 1119–1163): `pulseObstacleAngle`, `pulseObstacleCenter`,
    `pulseObstacleCenter_zmod5_symmetry`, `pulseInitState`, `pulseInitState_mem_eulerAdmissibleSet`.
  - §6.4 (lines 1164–1205): `dmrWedgeTangent`, `dmrWedgeNormal`, `dmrLeftState`, `dmrRightState`,
    `dmr_rankine_hugoniot`, `dmr_density_ratio_eq`, `dmr_pressure_ratio_eq`,
    `dmr_entropy_jump_pos`, `mcCharLimiter`, `barthJespersenCharLimiter`,
    `concaveOn_eulerPressureOfCons`, `eulerTwoStagePositivityLimiter_spec`.

## Formalization notes

* **Erratum 3** (`main.tex` §6.2, line 1025): the printed implicit Ringleb isotach circle equation
  writes $(x - J/2 - s_x)^2 + (y - s_y)^2 = 1 / (4 \rho^2 k^4)$ instead of $1 / (4 \rho^2 q^4)$.
  Substituting the parametric curves $(x(k, q), y(k, q))$ (lines 1044–1045) gives
  $(x - J/2 - s_x)^2 + (y - s_y)^2 = 1 / (4 \rho^2 q^4)$ (`ringleb_isotach_circle`), while the
  printed $k^4$ formula fails at $(\gamma, s_x, s_y, k, c) = (7/5, 3/2, 0, 6/5, \sqrt{19/20})$
  (`ringleb_literal_isotach_counterexample`).
-/

public section

namespace Papers.arxiv_2102_01857

open MeasureTheory Set
open scoped Matrix

noncomputable section

/-! ### 1. Discrete Error Metrics and Steady-State Stopping Criterion -/

section DiscreteErrorMetrics

section L1AndLinf
variable {ι X : Type*} {Q : ι → Type*} [Fintype ι] [∀ i, Fintype (Q i)]

/-- Quadrature-weighted discrete $L_1$ error $\sum_i \sum_q w_{i,q} |U_i(x_{i,q}) - u(x_{i,q})|$. -/
def discreteL1Error (w : (i : ι) → Q i → ℝ) (pts : (i : ι) → Q i → X)
    (U : ι → X → ℝ) (u : X → ℝ) : ℝ := ∑ i, ∑ q, w i q * |U i (pts i q) - u (pts i q)|
theorem discreteL1Error_def (w : (i : ι) → Q i → ℝ) (pts : (i : ι) → Q i → X) :
    discreteL1Error w pts = fun U u ↦ ∑ i, ∑ q, w i q * |U i (pts i q) - u (pts i q)| := by rfl
@[simp, grind =] theorem discreteL1Error_apply (w : (i : ι) → Q i → ℝ) (pts : (i : ι) → Q i → X)
    (U : ι → X → ℝ) (u : X → ℝ) :
    discreteL1Error w pts U u = ∑ i, ∑ q, w i q * |U i (pts i q) - u (pts i q)| := by rfl
/-- Nonnegativity of `discreteL1Error` for nonnegative quadrature weights. -/
theorem discreteL1Error_nonneg {w : (i : ι) → Q i → ℝ} (hw : ∀ i q, 0 ≤ w i q)
    (pts : (i : ι) → Q i → X) (U : ι → X → ℝ) (u : X → ℝ) : 0 ≤ discreteL1Error w pts U u :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw i q) (abs_nonneg _)
/-- For positive weights, `discreteL1Error` vanishes iff `U` matches `u` at every node. -/
theorem discreteL1Error_eq_zero_iff {w : (i : ι) → Q i → ℝ} (hw : ∀ i q, 0 < w i q)
    (pts : (i : ι) → Q i → X) (U : ι → X → ℝ) (u : X → ℝ) :
    discreteL1Error w pts U u = 0 ↔ ∀ i q, U i (pts i q) = u (pts i q) := by
  rw [discreteL1Error_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw i q).le (abs_nonneg _)]
  refine ⟨fun h i q ↦ ?_, fun h i _ ↦
    Finset.sum_eq_zero fun q _ ↦ by rw [h i q, sub_self, abs_zero, mul_zero]⟩
  have hi := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hw i r).le (abs_nonneg _)] at hi
  rcases mul_eq_zero.mp (hi q (Finset.mem_univ q)) with hw0 | habs
  · exact absurd hw0 (hw i q).ne'
  · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
/-- Triangle inequality for `discreteL1Error` under nonnegative quadrature weights. -/
theorem discreteL1Error_triangle {w : (i : ι) → Q i → ℝ} (hw : ∀ i q, 0 ≤ w i q)
    (pts : (i : ι) → Q i → X) (U : ι → X → ℝ) (u v : X → ℝ) :
    discreteL1Error w pts U v ≤
      discreteL1Error w pts U u + discreteL1Error w pts (fun _ ↦ u) v := by
  simp only [discreteL1Error_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le (U i (pts i q)) (u (pts i q)) (v (pts i q))) (hw i q)
/-- Discrete $L_\infty$ error $\max_i \max_q |U_i(x_{i,q}) - u(x_{i,q})|$. -/
def discreteLinfError [Nonempty ι] [∀ i, Nonempty (Q i)] (pts : (i : ι) → Q i → X)
    (U : ι → X → ℝ) (u : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun q ↦ |U i (pts i q) - u (pts i q)|
theorem discreteLinfError_def [Nonempty ι] [∀ i, Nonempty (Q i)] (pts : (i : ι) → Q i → X) :
    discreteLinfError pts = fun U u ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun q ↦ |U i (pts i q) - u (pts i q)| := by rfl
@[simp, grind =] theorem discreteLinfError_apply [Nonempty ι] [∀ i, Nonempty (Q i)]
    (pts : (i : ι) → Q i → X) (U : ι → X → ℝ) (u : X → ℝ) :
    discreteLinfError pts U u = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun q ↦ |U i (pts i q) - u (pts i q)| := by rfl
/-- Pointwise dominance of `discreteLinfError` at every cell `i` and quadrature node `q`. -/
theorem le_discreteLinfError [Nonempty ι] [∀ i, Nonempty (Q i)] (pts : (i : ι) → Q i → X)
    (U : ι → X → ℝ) (u : X → ℝ) (i : ι) (q : Q i) :
    |U i (pts i q) - u (pts i q)| ≤ discreteLinfError pts U u :=
  (Finset.le_sup' (f := fun r : Q i ↦ |U i (pts i r) - u (pts i r)|) (Finset.mem_univ q)).trans
    (Finset.le_sup' (f := fun j : ι ↦
      Finset.univ.sup' Finset.univ_nonempty fun r : Q j ↦ |U j (pts j r) - u (pts j r)|)
      (Finset.mem_univ i))
/-- Nonnegativity of `discreteLinfError`. -/
theorem discreteLinfError_nonneg [Nonempty ι] [∀ i, Nonempty (Q i)] (pts : (i : ι) → Q i → X)
    (U : ι → X → ℝ) (u : X → ℝ) : 0 ≤ discreteLinfError pts U u := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨q₀⟩ := ‹∀ i, Nonempty (Q i)› i₀
  exact (abs_nonneg _).trans (le_discreteLinfError pts U u i₀ q₀)
/-- Upper-bound characterization of `discreteLinfError`. -/
theorem discreteLinfError_le_iff [Nonempty ι] [∀ i, Nonempty (Q i)] (pts : (i : ι) → Q i → X)
    (U : ι → X → ℝ) (u : X → ℝ) (M : ℝ) :
    discreteLinfError pts U u ≤ M ↔ ∀ i q, |U i (pts i q) - u (pts i q)| ≤ M := by
  simp only [discreteLinfError_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
/-- `discreteLinfError` vanishes iff `U` agrees with `u` at every quadrature point. -/
theorem discreteLinfError_eq_zero_iff [Nonempty ι] [∀ i, Nonempty (Q i)]
    (pts : (i : ι) → Q i → X) (U : ι → X → ℝ) (u : X → ℝ) :
    discreteLinfError pts U u = 0 ↔ ∀ i q, U i (pts i q) = u (pts i q) := by
  refine ⟨fun h i q ↦ sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm ((discreteLinfError_le_iff pts U u 0).mp h.le i q) (abs_nonneg _))),
    fun h ↦ le_antisymm
      ((discreteLinfError_le_iff pts U u 0).mpr fun i q ↦ by rw [h i q, sub_self, abs_zero])
      (discreteLinfError_nonneg pts U u)⟩
/-- $L_1$–$L_\infty$ comparison inequality for nonnegative quadrature weights. -/
theorem discreteL1Error_le_mul_discreteLinfError [Nonempty ι] [∀ i, Nonempty (Q i)]
    {w : (i : ι) → Q i → ℝ} (hw : ∀ i q, 0 ≤ w i q) (pts : (i : ι) → Q i → X)
    (U : ι → X → ℝ) (u : X → ℝ) :
    discreteL1Error w pts U u ≤ (∑ i, ∑ q, w i q) * discreteLinfError pts U u := by
  rw [discreteL1Error_apply]
  calc ∑ i, ∑ q, w i q * |U i (pts i q) - u (pts i q)|
      ≤ ∑ i, ∑ q, w i q * discreteLinfError pts U u :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (le_discreteLinfError pts U u i q) (hw i q)
    _ = (∑ i, ∑ q, w i q) * discreteLinfError pts U u := by simp_rw [← Finset.sum_mul]
end L1AndLinf

section FvComparisonErrors
variable {ι X : Type*}
/-- Relative domain $L_1$ finite-volume comparison error $E_d$. -/
def fvDomainError [Fintype ι] (vol : ι → ℝ) (centroid : ι → X)
    (Ubar : ι → ℝ) (u : X → ℝ) : ℝ :=
  (∑ i, |Ubar i - u (centroid i)| * vol i) / (∑ i, |u (centroid i)| * vol i)
theorem fvDomainError_def [Fintype ι] (vol : ι → ℝ) (centroid : ι → X) :
    fvDomainError vol centroid = fun Ubar u ↦
      (∑ i, |Ubar i - u (centroid i)| * vol i) / (∑ i, |u (centroid i)| * vol i) := by rfl
@[simp, grind =] theorem fvDomainError_apply [Fintype ι] (vol : ι → ℝ) (centroid : ι → X)
    (Ubar : ι → ℝ) (u : X → ℝ) :
    fvDomainError vol centroid Ubar u =
      (∑ i, |Ubar i - u (centroid i)| * vol i) / (∑ i, |u (centroid i)| * vol i) := by rfl
/-- Nonnegativity of `fvDomainError` for nonnegative cell volumes. -/
theorem fvDomainError_nonneg [Fintype ι] {vol : ι → ℝ} (hvol : ∀ i, 0 ≤ vol i)
    (centroid : ι → X) (Ubar : ι → ℝ) (u : X → ℝ) : 0 ≤ fvDomainError vol centroid Ubar u :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hvol i))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hvol i))
/-- `fvDomainError` vanishes whenever `Ubar i = u (centroid i)` for all cells `i`. -/
theorem fvDomainError_eq_zero_of_eq [Fintype ι] (vol : ι → ℝ) (centroid : ι → X)
    {Ubar : ι → ℝ} {u : X → ℝ} (h : ∀ i, Ubar i = u (centroid i)) :
    fvDomainError vol centroid Ubar u = 0 := by simp [h]
/-- Characterization of vanishing `fvDomainError` for positive volumes and denominator. -/
theorem fvDomainError_eq_zero_iff [Fintype ι] {vol : ι → ℝ} (hvol : ∀ i, 0 < vol i)
    (centroid : ι → X) (Ubar : ι → ℝ) {u : X → ℝ} (hden : 0 < ∑ i, |u (centroid i)| * vol i) :
    fvDomainError vol centroid Ubar u = 0 ↔ ∀ i, Ubar i = u (centroid i) := by
  rw [fvDomainError_apply, div_eq_zero_iff, or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hvol i).le]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [h i, sub_self, abs_zero, zero_mul]⟩
  rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with habs | hv
  · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · exact absurd hv (hvol i).ne'
/-- Relative boundary $L_1$ finite-volume comparison error $E_b$. -/
def fvBoundaryError (B : Finset ι) (bLen : ι → ℝ) (centroid : ι → X)
    (Ubar : ι → ℝ) (u : X → ℝ) : ℝ :=
  (∑ i ∈ B, |Ubar i - u (centroid i)| * bLen i) / (∑ i ∈ B, |u (centroid i)| * bLen i)
theorem fvBoundaryError_def (B : Finset ι) (bLen : ι → ℝ) (centroid : ι → X) :
    fvBoundaryError B bLen centroid = fun Ubar u ↦
      (∑ i ∈ B, |Ubar i - u (centroid i)| * bLen i) / (∑ i ∈ B, |u (centroid i)| * bLen i) := by rfl
@[simp, grind =] theorem fvBoundaryError_apply (B : Finset ι) (bLen : ι → ℝ) (centroid : ι → X)
    (Ubar : ι → ℝ) (u : X → ℝ) :
    fvBoundaryError B bLen centroid Ubar u =
      (∑ i ∈ B, |Ubar i - u (centroid i)| * bLen i) / (∑ i ∈ B, |u (centroid i)| * bLen i) := by rfl
/-- Nonnegativity of `fvBoundaryError` for nonnegative boundary-segment lengths. -/
theorem fvBoundaryError_nonneg {B : Finset ι} {bLen : ι → ℝ} (hb : ∀ i ∈ B, 0 ≤ bLen i)
    (centroid : ι → X) (Ubar : ι → ℝ) (u : X → ℝ) : 0 ≤ fvBoundaryError B bLen centroid Ubar u :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (abs_nonneg _) (hb i hi))
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (abs_nonneg _) (hb i hi))
/-- `fvBoundaryError` vanishes whenever `Ubar i = u (centroid i)` for every `i ∈ B`. -/
theorem fvBoundaryError_eq_zero_of_eq {B : Finset ι} (bLen : ι → ℝ) (centroid : ι → X)
    {Ubar : ι → ℝ} {u : X → ℝ} (h : ∀ i ∈ B, Ubar i = u (centroid i)) :
    fvBoundaryError B bLen centroid Ubar u = 0 := by
  rw [fvBoundaryError_apply,
    Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, sub_self, abs_zero, zero_mul], zero_div]
/-- Characterization of vanishing `fvBoundaryError` for positive lengths and denominator. -/
theorem fvBoundaryError_eq_zero_iff {B : Finset ι} {bLen : ι → ℝ} (hb : ∀ i ∈ B, 0 < bLen i)
    (centroid : ι → X) (Ubar : ι → ℝ) {u : X → ℝ}
    (hden : 0 < ∑ i ∈ B, |u (centroid i)| * bLen i) :
    fvBoundaryError B bLen centroid Ubar u = 0 ↔ ∀ i ∈ B, Ubar i = u (centroid i) := by
  rw [fvBoundaryError_apply, div_eq_zero_iff, or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (abs_nonneg _) (hb i hi).le]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ by rw [h i hi, sub_self, abs_zero, zero_mul]⟩
  rcases mul_eq_zero.mp (h i hi) with habs | hl
  · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · exact absurd hl (hb i hi).ne'
end FvComparisonErrors

section StoppingCriterion
/-- Steady-state stopping criterion $\max_i \|\mathbf{c}_i^{n+1} - \mathbf{c}_i^n\|_\infty <
\mathrm{tol}$ expressed entrywise over cells `i`, modal indices `k`, and components `comp`. -/
def SatisfiesStoppingCriterion {ι κ C : Type*} (cNext cCurr : ι → κ → C → ℝ) (tol : ℝ) : Prop :=
  ∀ i k comp, |cNext i k comp - cCurr i k comp| < tol
theorem satisfiesStoppingCriterion_def {ι κ C : Type*} (cNext cCurr : ι → κ → C → ℝ) (tol : ℝ) :
    SatisfiesStoppingCriterion cNext cCurr tol =
      ∀ i k comp, |cNext i k comp - cCurr i k comp| < tol := by rfl
@[simp, grind =] theorem satisfiesStoppingCriterion_iff {ι κ C : Type*}
    {cNext cCurr : ι → κ → C → ℝ} {tol : ℝ} :
    SatisfiesStoppingCriterion cNext cCurr tol ↔
      ∀ i k comp, |cNext i k comp - cCurr i k comp| < tol := Iff.rfl
/-- Default steady-state stopping tolerance $10^{-13}$ used in the Ringleb benchmark. -/
def stoppingTol : ℝ := (10 : ℝ) ^ (-13 : ℤ)
theorem stoppingTol_def : stoppingTol = (10 : ℝ) ^ (-13 : ℤ) := by rfl
/-- The default stopping tolerance $10^{-13}$ is strictly positive. -/
theorem stoppingTol_pos : 0 < stoppingTol := by rw [stoppingTol_def]; positivity
/-- Identical consecutive iterates satisfy any positive stopping tolerance. -/
theorem satisfiesStoppingCriterion_self {ι κ C : Type*} (c : ι → κ → C → ℝ) {tol : ℝ}
    (htol : 0 < tol) : SatisfiesStoppingCriterion c c tol := fun _ _ _ ↦ by simpa using htol
/-- Specialization of `satisfiesStoppingCriterion_self` to `stoppingTol = 10⁻¹³`. -/
theorem satisfiesStoppingCriterion_self_stoppingTol {ι κ C : Type*} (c : ι → κ → C → ℝ) :
    SatisfiesStoppingCriterion c c stoppingTol :=
  satisfiesStoppingCriterion_self c stoppingTol_pos
/-- Positive `[Nontrivial]` witness for `SatisfiesStoppingCriterion` at tolerance `10⁻¹³`. -/
theorem satisfiesStoppingCriterion_pos_witness :
    ∃ cNext cCurr : Fin 2 → Fin 2 → Fin 4 → ℝ,
      cNext ≠ cCurr ∧ SatisfiesStoppingCriterion cNext cCurr stoppingTol := by
  refine ⟨fun _ _ _ ↦ (10 : ℝ) ^ (-14 : ℤ), 0, fun h ↦ ?_, fun _ _ _ ↦ ?_⟩
  · have h0 := congrFun (congrFun (congrFun h 0) 0) 0; norm_num at h0
  · rw [stoppingTol_def]; norm_num
/-- Negative `[Nontrivial]` witness for `SatisfiesStoppingCriterion` at tolerance `10⁻¹³`. -/
theorem satisfiesStoppingCriterion_neg_witness :
    ∃ cNext cCurr : Fin 2 → Fin 2 → Fin 4 → ℝ,
      ¬ SatisfiesStoppingCriterion cNext cCurr stoppingTol := by
  refine ⟨fun _ _ _ ↦ (10 : ℝ) ^ (-12 : ℤ), 0, fun h ↦ ?_⟩
  have h0 := h 0 0 0; rw [stoppingTol_def] at h0; norm_num at h0
end StoppingCriterion

end DiscreteErrorMetrics

/-! ### 2. Solid Body Rotation (§6.1) -/

section SolidBodyRotation

/-- Solid-body angular velocity $\omega = 0.4 \pi = 2 \pi / 5$ (period $T = 5$). -/
def sbrOmega : ℝ := 2 * Real.pi / 5
theorem sbrOmega_def : sbrOmega = 2 * Real.pi / 5 := by rfl
/-- The solid-body angular velocity $\omega = 2\pi / 5$ is strictly positive. -/
theorem sbrOmega_pos : 0 < sbrOmega := by rw [sbrOmega_def]; positivity
/-- Counterclockwise solid-body velocity field around $(3/2, 3/2)$. -/
def sbrVelocity (p : ℝ × ℝ) : ℝ × ℝ := (-sbrOmega * (p.2 - 3 / 2), sbrOmega * (p.1 - 3 / 2))
theorem sbrVelocity_def :
    sbrVelocity = fun p ↦ (-sbrOmega * (p.2 - 3 / 2), sbrOmega * (p.1 - 3 / 2)) := by rfl
@[simp, grind =] theorem sbrVelocity_fst (p : ℝ × ℝ) :
    (sbrVelocity p).1 = -sbrOmega * (p.2 - 3 / 2) := by rfl
@[simp, grind =] theorem sbrVelocity_snd (p : ℝ × ℝ) :
    (sbrVelocity p).2 = sbrOmega * (p.1 - 3 / 2) := by rfl
/-- The solid-body velocity field is identically divergence-free. -/
theorem sbrVelocity_div_free (x y : ℝ) :
    deriv (fun x' ↦ (sbrVelocity (x', y)).1) x +
      deriv (fun y' ↦ (sbrVelocity (x, y')).2) y = 0 := by
  simp only [sbrVelocity_fst, sbrVelocity_snd, deriv_const, add_zero]
/-- Orthogonality of `sbrVelocity p` to the radial vector from $(3/2, 3/2)$. -/
theorem sbrVelocity_dot_radial (p : ℝ × ℝ) :
    (sbrVelocity p).1 * (p.1 - 3 / 2) + (sbrVelocity p).2 * (p.2 - 3 / 2) = 0 := by
  simp only [sbrVelocity_fst, sbrVelocity_snd]; ring
/-- Zero boundary normal flux on every circle centered at $(3/2, 3/2)$ ($R_1 = 3/4, R_2 = 5/4$). -/
theorem sbrNormalFlux_circle_eq_zero (p : ℝ × ℝ) (c u : ℝ) :
    ((sbrVelocity p).1 * u) * (c * (p.1 - 3 / 2)) +
      ((sbrVelocity p).2 * u) * (c * (p.2 - 3 / 2)) = 0 := by
  simp only [sbrVelocity_fst, sbrVelocity_snd]; ring
/-- Smooth angular pulse $w(\theta) = \frac{1}{2}[\mathrm{erf}(5(\pi/6-\theta)) +
\mathrm{erf}(5(\pi/6+\theta))]$. -/
def sbrPulse (θ : ℝ) : ℝ :=
  (1 / 2) * (TauCeti.Real.erf (5 * (Real.pi / 6 - θ)) +
    TauCeti.Real.erf (5 * (Real.pi / 6 + θ)))
theorem sbrPulse_def : sbrPulse = fun θ ↦ (1 / 2) *
    (TauCeti.Real.erf (5 * (Real.pi / 6 - θ)) + TauCeti.Real.erf (5 * (Real.pi / 6 + θ))) := by rfl
@[simp, grind =] theorem sbrPulse_apply (θ : ℝ) : sbrPulse θ = (1 / 2) *
    (TauCeti.Real.erf (5 * (Real.pi / 6 - θ)) + TauCeti.Real.erf (5 * (Real.pi / 6 + θ))) := by rfl
/-- Evenness of the angular pulse: $w(-\theta) = w(\theta)$. -/
theorem sbrPulse_neg (θ : ℝ) : sbrPulse (-θ) = sbrPulse θ := by
  simp only [sbrPulse_apply, sub_neg_eq_add, add_comm]
  rw [show -θ + Real.pi / 6 = Real.pi / 6 - θ by ring]
/-- Global differentiability of the angular pulse `sbrPulse`. -/
theorem differentiable_sbrPulse : Differentiable ℝ sbrPulse := by
  rw [sbrPulse_def]
  refine Differentiable.const_mul ?_ (1 / 2)
  exact (TauCeti.Real.differentiable_erf.comp
    ((differentiable_const (Real.pi / 6) |>.sub differentiable_id).const_mul 5)).add
    (TauCeti.Real.differentiable_erf.comp
      ((differentiable_const (Real.pi / 6) |>.add differentiable_id).const_mul 5))
/-- Strict uniform bound $|w(\theta)| < 1$ for every $\theta \in \mathbb{R}$. -/
theorem abs_sbrPulse_lt_one (θ : ℝ) : |sbrPulse θ| < 1 := by
  rw [sbrPulse_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := TauCeti.Real.abs_erf_lt_one (5 * (Real.pi / 6 - θ))
  have h2 := TauCeti.Real.abs_erf_lt_one (5 * (Real.pi / 6 + θ))
  linarith [abs_add_le (TauCeti.Real.erf (5 * (Real.pi / 6 - θ)))
    (TauCeti.Real.erf (5 * (Real.pi / 6 + θ)))]
/-- Peak value at $\theta = 0$: $w(0) = \mathrm{erf}(5\pi/6)$. -/
theorem sbrPulse_zero : sbrPulse 0 = TauCeti.Real.erf (5 * Real.pi / 6) := by
  rw [sbrPulse_apply, sub_zero, add_zero, show 5 * (Real.pi / 6) = 5 * Real.pi / 6 by ring]; ring
/-- Global strict positivity of `sbrPulse`: $w(\theta) > 0$ for all $\theta \in \mathbb{R}$. -/
theorem sbrPulse_pos (θ : ℝ) : 0 < sbrPulse θ := by
  rw [sbrPulse_apply]
  have hmono := TauCeti.Real.strictMono_erf
    (show 5 * (θ - Real.pi / 6) < 5 * (Real.pi / 6 + θ) by linarith [Real.pi_pos])
  rw [show 5 * (θ - Real.pi / 6) = -(5 * (Real.pi / 6 - θ)) by ring, TauCeti.Real.erf_neg] at hmono
  linarith
/-- Strict positivity of the pulse peak $w(0) > 0$. -/
theorem sbrPulse_zero_pos : 0 < sbrPulse 0 := sbrPulse_pos 0
/-- Strict positivity of `sbrPulse θ` on the pulse core $|\theta| < \pi/6$. -/
theorem sbrPulse_pos_of_abs_lt {θ : ℝ} (hθ : |θ| < Real.pi / 6) : 0 < sbrPulse θ := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hθ; rw [sbrPulse_apply]
  linarith [TauCeti.Real.erf_pos (show 0 < 5 * (Real.pi / 6 - θ) by linarith),
    TauCeti.Real.erf_pos (show 0 < 5 * (Real.pi / 6 + θ) by linarith)]
/-- Clockwise back-rotation by angle $\omega t$ around $(3/2, 3/2)$. -/
def sbrRotateBack (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (3 / 2 + (p.1 - 3 / 2) * Real.cos (sbrOmega * t) + (p.2 - 3 / 2) * Real.sin (sbrOmega * t),
    3 / 2 - (p.1 - 3 / 2) * Real.sin (sbrOmega * t) + (p.2 - 3 / 2) * Real.cos (sbrOmega * t))
theorem sbrRotateBack_def (t : ℝ) : sbrRotateBack t = fun p ↦
    (3 / 2 + (p.1 - 3 / 2) * Real.cos (sbrOmega * t) + (p.2 - 3 / 2) * Real.sin (sbrOmega * t),
      3 / 2 - (p.1 - 3 / 2) * Real.sin (sbrOmega * t) + (p.2 - 3 / 2) * Real.cos (sbrOmega * t)) :=
  by rfl
@[simp, grind =] theorem sbrRotateBack_fst (t : ℝ) (p : ℝ × ℝ) : (sbrRotateBack t p).1 =
    3 / 2 + (p.1 - 3 / 2) * Real.cos (sbrOmega * t) + (p.2 - 3 / 2) * Real.sin (sbrOmega * t) := by
      rfl
@[simp, grind =] theorem sbrRotateBack_snd (t : ℝ) (p : ℝ × ℝ) : (sbrRotateBack t p).2 =
    3 / 2 - (p.1 - 3 / 2) * Real.sin (sbrOmega * t) + (p.2 - 3 / 2) * Real.cos (sbrOmega * t) := by
      rfl
/-- At $t = 0$, `sbrRotateBack` is the identity map. -/
theorem sbrRotateBack_zero (p : ℝ × ℝ) : sbrRotateBack 0 p = p := by ext <;> simp
/-- Exact radius invariance of `sbrRotateBack` around $(3/2, 3/2)$. -/
theorem sbrRotateBack_radius_sq (t : ℝ) (p : ℝ × ℝ) :
    ((sbrRotateBack t p).1 - 3 / 2) ^ 2 + ((sbrRotateBack t p).2 - 3 / 2) ^ 2 =
      (p.1 - 3 / 2) ^ 2 + (p.2 - 3 / 2) ^ 2 := by
  simp only [sbrRotateBack_fst, sbrRotateBack_snd]
  linear_combination ((p.1 - 3 / 2) ^ 2 + (p.2 - 3 / 2) ^ 2) * Real.sin_sq_add_cos_sq (sbrOmega * t)
/-- Exact full-rotation period $T = 5$: `sbrRotateBack 5 p = p`. -/
theorem sbrRotateBack_period (p : ℝ × ℝ) : sbrRotateBack 5 p = p := by
  have h5 : sbrOmega * 5 = 2 * Real.pi := by rw [sbrOmega_def]; ring
  ext <;> simp [h5, Real.cos_two_pi, Real.sin_two_pi]
/-- Exact solid-body advection solution $u(x, y, t) = u_0(\mathrm{sbrRotateBack}(t, (x, y)))$. -/
def sbrExactSol (u₀ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ := u₀ (sbrRotateBack t p)
theorem sbrExactSol_def (u₀ : ℝ × ℝ → ℝ) : sbrExactSol u₀ = fun p t ↦ u₀ (sbrRotateBack t p) := by
  rfl
@[simp, grind =] theorem sbrExactSol_apply (u₀ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) :
    sbrExactSol u₀ p t = u₀ (sbrRotateBack t p) := by rfl
/-- Initial-condition recovery at $t = 0$. -/
theorem sbrExactSol_zero (u₀ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : sbrExactSol u₀ p 0 = u₀ p := by
  rw [sbrExactSol_apply, sbrRotateBack_zero]
/-- Exact periodicity after one solid-body revolution ($T = 5$): $u(x, y, 5) = u_0(x, y)$. -/
theorem sbrExactSol_period (u₀ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : sbrExactSol u₀ p 5 = u₀ p := by
  rw [sbrExactSol_apply, sbrRotateBack_period]
/-- **Exact conservative PDE satisfaction** for `sbrExactSol`: whenever `u₀` is Fréchet
differentiable at `sbrRotateBack t (x, y)`, $u_t + (v_x u)_x + (v_y u)_y = 0$. -/
theorem sbrExactSol_satisfies_pde {u₀ : ℝ × ℝ → ℝ} {x y t : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (sbrRotateBack t (x, y))) :
    deriv (fun τ ↦ sbrExactSol u₀ (x, y) τ) t +
      deriv (fun x' ↦ (sbrVelocity (x', y)).1 * sbrExactSol u₀ (x', y) t) x +
      deriv (fun y' ↦ (sbrVelocity (x, y')).2 * sbrExactSol u₀ (x, y') t) y = 0 := by
  set L := fderiv ℝ u₀ (sbrRotateBack t (x, y))
  set cs := Real.cos (sbrOmega * t)
  set sn := Real.sin (sbrOmega * t)
  have hL : HasFDerivAt u₀ L (sbrRotateBack t (x, y)) := hu₀.hasFDerivAt
  have hωt : HasDerivAt (fun τ ↦ sbrOmega * τ) sbrOmega t := by
    simpa using (hasDerivAt_id t).const_mul sbrOmega
  have hcos : HasDerivAt (fun τ ↦ Real.cos (sbrOmega * τ)) (-sn * sbrOmega) t :=
    (Real.hasDerivAt_cos (sbrOmega * t)).comp t hωt
  have hsin : HasDerivAt (fun τ ↦ Real.sin (sbrOmega * τ)) (cs * sbrOmega) t :=
    (Real.hasDerivAt_sin (sbrOmega * t)).comp t hωt
  have ht1 : HasDerivAt (fun τ ↦ (sbrRotateBack τ (x, y)).1)
      ((x - 3 / 2) * (-sn * sbrOmega) + (y - 3 / 2) * (cs * sbrOmega)) t :=
    ((hcos.const_mul (x - 3 / 2)).const_add (3 / 2)).fun_add (hsin.const_mul (y - 3 / 2))
  have ht2 : HasDerivAt (fun τ ↦ (sbrRotateBack τ (x, y)).2)
      (-((x - 3 / 2) * (cs * sbrOmega)) + (y - 3 / 2) * (-sn * sbrOmega)) t :=
    ((hsin.const_mul (x - 3 / 2)).const_sub (3 / 2)).fun_add (hcos.const_mul (y - 3 / 2))
  have hx1 : HasDerivAt (fun x' ↦ (sbrRotateBack t (x', y)).1) cs x := by
    simpa [sbrRotateBack_fst, cs] using
      ((((hasDerivAt_id x).sub_const (3 / 2)).mul_const cs).const_add (3 / 2)).add_const
        ((y - 3 / 2) * sn)
  have hx2 : HasDerivAt (fun x' ↦ (sbrRotateBack t (x', y)).2) (-sn) x := by
    simpa [sbrRotateBack_snd, sn] using
      ((((hasDerivAt_id x).sub_const (3 / 2)).mul_const sn).const_sub (3 / 2)).add_const
        ((y - 3 / 2) * cs)
  have hy1 : HasDerivAt (fun y' ↦ (sbrRotateBack t (x, y')).1) sn y := by
    simpa [sbrRotateBack_fst, sn] using
      (((hasDerivAt_id y).sub_const (3 / 2)).mul_const sn).const_add (3 / 2 + (x - 3 / 2) * cs)
  have hy2 : HasDerivAt (fun y' ↦ (sbrRotateBack t (x, y')).2) cs y := by
    simpa [sbrRotateBack_snd, cs] using
      (((hasDerivAt_id y).sub_const (3 / 2)).mul_const cs).const_add (3 / 2 - (x - 3 / 2) * sn)
  set vt : ℝ × ℝ := ((x - 3 / 2) * (-sn * sbrOmega) + (y - 3 / 2) * (cs * sbrOmega),
    -((x - 3 / 2) * (cs * sbrOmega)) + (y - 3 / 2) * (-sn * sbrOmega))
  have hdt : HasDerivAt (fun τ ↦ sbrExactSol u₀ (x, y) τ) (L vt) t :=
    hL.comp_hasDerivAt t (HasDerivAt.prodMk ht1 ht2)
  have hdx : HasDerivAt (fun x' ↦ (sbrVelocity (x', y)).1 * sbrExactSol u₀ (x', y) t)
      ((-sbrOmega * (y - 3 / 2)) * L (cs, -sn)) x :=
    (hL.comp_hasDerivAt x (HasDerivAt.prodMk hx1 hx2)).const_mul (-sbrOmega * (y - 3 / 2))
  have hdy : HasDerivAt (fun y' ↦ (sbrVelocity (x, y')).2 * sbrExactSol u₀ (x, y') t)
      ((sbrOmega * (x - 3 / 2)) * L (sn, cs)) y :=
    (hL.comp_hasDerivAt y (HasDerivAt.prodMk hy1 hy2)).const_mul (sbrOmega * (x - 3 / 2))
  rw [hdt.deriv, hdx.deriv, hdy.deriv]
  have hcomb : L vt + (-sbrOmega * (y - 3 / 2)) * L (cs, -sn) +
      (sbrOmega * (x - 3 / 2)) * L (sn, cs) =
      L (vt + (-sbrOmega * (y - 3 / 2)) • (cs, -sn) + (sbrOmega * (x - 3 / 2)) • (sn, cs)) := by
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hcomb, show vt + (-sbrOmega * (y - 3 / 2)) • (cs, -sn) +
    (sbrOmega * (x - 3 / 2)) • (sn, cs) = 0 by ext <;> simp [vt] <;> ring, map_zero]

end SolidBodyRotation

/-! ### 3. Reflecting Slip-Wall Flux, Ringleb Hodograph Flow, and Erratum 3 (§6.2) -/

section ReflectingWallAndRingleb

/-- Reflecting slip-wall normal flux $(0, P \mathbf{n}, 0)$ in arbitrary spatial dimension `d`. -/
def reflectingWallFlux {d : ℕ} (P : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (0, P • n, 0)
theorem reflectingWallFlux_def {d : ℕ} (P : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    reflectingWallFlux P n = (0, P • n, 0) := by rfl
@[simp, grind =] theorem reflectingWallFlux_fst {d : ℕ} (P : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : (reflectingWallFlux P n).1 = 0 := by rfl
@[simp, grind =] theorem reflectingWallFlux_momentum {d : ℕ} (P : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : (reflectingWallFlux P n).2.1 = P • n := by rfl
@[simp, grind =] theorem reflectingWallFlux_energy {d : ℕ} (P : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : (reflectingWallFlux P n).2.2 = 0 := by rfl

/-- **Exact slip-wall reduction of the multi-dimensional inviscid Euler normal flux**: whenever
$\rho \ne 0$ and $\langle \mathbf{u}, \mathbf{n} \rangle = 0$, `normalFlux (eulerFlux γ) n U`
collapses identically to `reflectingWallFlux (eulerPressureOfCons γ U) n`. -/
theorem normalFlux_eulerFlux_eq_reflectingWallFlux {d : ℕ} (γ : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hρ : U.1 ≠ 0) (hslip : inner ℝ (CompressibleEuler.velocityOfCons U) n = 0) :
    NumericalAnalysis.DiscontinuousGalerkin.normalFlux (CompressibleEuler.eulerFlux γ) n U =
      reflectingWallFlux (CompressibleEuler.eulerPressureOfCons γ U) n := by
  have hun : ∑ r : Fin d, n r * (U.2.1 r / U.1) = 0 := by
    rw [PiLp.inner_apply] at hslip
    simpa only [RCLike.inner_apply, conj_trivial,
      CompressibleEuler.velocityOfCons_apply] using hslip
  have hmn : ∑ r : Fin d, n r * U.2.1 r = 0 := by
    have hmul : (∑ r : Fin d, n r * (U.2.1 r / U.1)) * U.1 = 0 := by rw [hun, zero_mul]
    rw [Finset.sum_mul] at hmul
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm.trans hmul; field_simp [hρ]
  rw [NumericalAnalysis.DiscontinuousGalerkin.normalFlux_def, reflectingWallFlux_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, CompressibleEuler.eulerFlux_fst, hmn]
  · ext i
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
      CompressibleEuler.eulerFlux_momentum, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ r : Fin d, n r * (U.2.1 r / U.1 * U.2.1 i) = 0 := by
      calc ∑ r : Fin d, n r * (U.2.1 r / U.1 * U.2.1 i)
          = (∑ r : Fin d, n r * (U.2.1 r / U.1)) * U.2.1 i := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hun, zero_mul]
    have h2 : ∑ r : Fin d, n r * (CompressibleEuler.eulerPressureOfCons γ U *
        (if i = r then (1 : ℝ) else 0)) = CompressibleEuler.eulerPressureOfCons γ U * n i := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro r _ hr; simp [hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, zero_add, h2]
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, CompressibleEuler.eulerFlux_energy]
    calc ∑ r : Fin d, n r * ((U.2.2 + CompressibleEuler.eulerPressureOfCons γ U) * (U.2.1 r / U.1))
        = (U.2.2 + CompressibleEuler.eulerPressureOfCons γ U) *
            ∑ r : Fin d, n r * (U.2.1 r / U.1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hun, mul_zero]

/-- Auxiliary Ringleb hodograph function
$J(c) = c^{-1} + (3 c^3)^{-1} + (5 c^5)^{-1} - \frac{1}{2} \ln\bigl(\frac{1+c}{1-c}\bigr)$. -/
def ringlebJ (c : ℝ) : ℝ :=
  c⁻¹ + (3 * c ^ 3)⁻¹ + (5 * c ^ 5)⁻¹ - (1 / 2) * Real.log ((1 + c) / (1 - c))
theorem ringlebJ_def : ringlebJ = fun c ↦
    c⁻¹ + (3 * c ^ 3)⁻¹ + (5 * c ^ 5)⁻¹ - (1 / 2) * Real.log ((1 + c) / (1 - c)) := by rfl
@[simp, grind =] theorem ringlebJ_apply (c : ℝ) : ringlebJ c =
    c⁻¹ + (3 * c ^ 3)⁻¹ + (5 * c ^ 5)⁻¹ - (1 / 2) * Real.log ((1 + c) / (1 - c)) := by rfl

/-- Exact telescoping derivative $J'(c) = -(c^6 (1 - c^2))^{-1}$ on $(0, 1)$. -/
theorem hasDerivAt_ringlebJ {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt ringlebJ (-(c ^ 6 * (1 - c ^ 2))⁻¹) c := by
  have hc0 : c ≠ 0 := hc.1.ne'
  have h1p : 0 < 1 + c := by linarith [hc.1]
  have h1m : 0 < 1 - c := by linarith [hc.2]
  have h1c2 : 1 - c ^ 2 ≠ 0 := by nlinarith [hc.1, hc.2]
  have hd1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(c ^ 2)⁻¹) c := by simpa using hasDerivAt_inv hc0
  have hd3 : HasDerivAt (fun t : ℝ ↦ (3 * t ^ 3)⁻¹) (-(3 * (3 * c ^ 2)) / (3 * c ^ 3) ^ 2) c :=
    (show HasDerivAt (fun t : ℝ ↦ 3 * t ^ 3) (3 * (3 * c ^ 2)) c by
      simpa using (hasDerivAt_pow 3 c).const_mul (3 : ℝ)).inv (by positivity)
  have hd5 : HasDerivAt (fun t : ℝ ↦ (5 * t ^ 5)⁻¹) (-(5 * (5 * c ^ 4)) / (5 * c ^ 5) ^ 2) c :=
    (show HasDerivAt (fun t : ℝ ↦ 5 * t ^ 5) (5 * (5 * c ^ 4)) c by
      simpa using (hasDerivAt_pow 5 c).const_mul (5 : ℝ)).inv (by positivity)
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 c := by simpa using (hasDerivAt_id c).const_add 1
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) c := by simpa using (hasDerivAt_id c).const_sub 1
  have hdlog : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.log ((1 + t) / (1 - t)))
      ((1 / 2) * (((1 * (1 - c) - (1 + c) * (-1)) / (1 - c) ^ 2) / ((1 + c) / (1 - c)))) c :=
    ((hnum.div hden h1m.ne').log (div_pos h1p h1m).ne').const_mul (1 / 2)
  have hsum := ((hd1.fun_add hd3).fun_add hd5).fun_sub hdlog
  rw [← ringlebJ_def] at hsum; refine hsum.congr_deriv ?_
  field_simp [hc0, h1p.ne', h1m.ne', h1c2]; ring

/-- `ringlebJ` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_ringlebJ : StrictAntiOn ringlebJ (Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun c hc ↦ (hasDerivAt_ringlebJ hc).continuousAt.continuousWithinAt) fun c hc ↦ ?_
  rw [interior_Ioo] at hc; rw [(hasDerivAt_ringlebJ hc).deriv]
  exact neg_lt_zero.mpr (inv_pos.mpr (mul_pos (pow_pos hc.1 6) (by nlinarith [hc.1, hc.2])))

/-- Ringleb flow speed $q(\gamma, c) = \sqrt{2 (1 - c^2) / (\gamma - 1)}$. -/
def ringlebSpeed (γ c : ℝ) : ℝ := Real.sqrt (2 * (1 - c ^ 2) / (γ - 1))
theorem ringlebSpeed_def (γ : ℝ) :
    ringlebSpeed γ = fun c ↦ Real.sqrt (2 * (1 - c ^ 2) / (γ - 1)) := by rfl
@[simp, grind =] theorem ringlebSpeed_apply (γ c : ℝ) :
    ringlebSpeed γ c = Real.sqrt (2 * (1 - c ^ 2) / (γ - 1)) := by rfl
/-- Ringleb density $\rho(\gamma, c) = c^{2 / (\gamma - 1)}$. -/
def ringlebDensity (γ c : ℝ) : ℝ := c ^ (2 / (γ - 1))
theorem ringlebDensity_def (γ : ℝ) : ringlebDensity γ = fun c ↦ c ^ (2 / (γ - 1)) := by rfl
@[simp, grind =] theorem ringlebDensity_apply (γ c : ℝ) :
    ringlebDensity γ c = c ^ (2 / (γ - 1)) := by rfl
/-- Ringleb pressure $P(\gamma, c) = c^2 \rho(\gamma, c) / \gamma$. -/
def ringlebPressure (γ c : ℝ) : ℝ := c ^ 2 * ringlebDensity γ c / γ
theorem ringlebPressure_def (γ : ℝ) :
    ringlebPressure γ = fun c ↦ c ^ 2 * ringlebDensity γ c / γ := by rfl
@[simp, grind =] theorem ringlebPressure_apply (γ c : ℝ) :
    ringlebPressure γ c = c ^ 2 * ringlebDensity γ c / γ := by rfl
/-- Ringleb parametric $x$-coordinate. -/
def ringlebX (γ sx k c : ℝ) : ℝ :=
  (1 / (2 * ringlebDensity γ c)) * (1 / (ringlebSpeed γ c) ^ 2 - 2 / k ^ 2) + ringlebJ c / 2 + sx
theorem ringlebX_def (γ sx k : ℝ) : ringlebX γ sx k = fun c ↦
    (1 / (2 * ringlebDensity γ c)) * (1 / (ringlebSpeed γ c) ^ 2 - 2 / k ^ 2) +
      ringlebJ c / 2 + sx := by rfl
@[simp, grind =] theorem ringlebX_apply (γ sx k c : ℝ) : ringlebX γ sx k c =
    (1 / (2 * ringlebDensity γ c)) * (1 / (ringlebSpeed γ c) ^ 2 - 2 / k ^ 2) +
      ringlebJ c / 2 + sx := by rfl
/-- Ringleb parametric $y$-coordinate. -/
def ringlebY (γ sy k c : ℝ) : ℝ :=
  (1 / (k * ringlebSpeed γ c * ringlebDensity γ c)) *
    Real.sqrt (1 - (ringlebSpeed γ c) ^ 2 / k ^ 2) + sy
theorem ringlebY_def (γ sy k : ℝ) : ringlebY γ sy k = fun c ↦
    (1 / (k * ringlebSpeed γ c * ringlebDensity γ c)) *
      Real.sqrt (1 - (ringlebSpeed γ c) ^ 2 / k ^ 2) + sy := by rfl
@[simp, grind =] theorem ringlebY_apply (γ sy k c : ℝ) : ringlebY γ sy k c =
    (1 / (k * ringlebSpeed γ c * ringlebDensity γ c)) *
      Real.sqrt (1 - (ringlebSpeed γ c) ^ 2 / k ^ 2) + sy := by rfl
/-- Ringleb vertical velocity component $v = q^2 / k$. -/
def ringlebVelV (γ k c : ℝ) : ℝ := (ringlebSpeed γ c) ^ 2 / k
theorem ringlebVelV_def (γ k : ℝ) : ringlebVelV γ k = fun c ↦ (ringlebSpeed γ c) ^ 2 / k := by rfl
@[simp, grind =] theorem ringlebVelV_apply (γ k c : ℝ) :
    ringlebVelV γ k c = (ringlebSpeed γ c) ^ 2 / k := by rfl
/-- Ringleb horizontal velocity component $u = \sqrt{q^2 - v^2}$. -/
def ringlebVelU (γ k c : ℝ) : ℝ := Real.sqrt ((ringlebSpeed γ c) ^ 2 - (ringlebVelV γ k c) ^ 2)
theorem ringlebVelU_def (γ k : ℝ) : ringlebVelU γ k =
    fun c ↦ Real.sqrt ((ringlebSpeed γ c) ^ 2 - (ringlebVelV γ k c) ^ 2) := by rfl
@[simp, grind =] theorem ringlebVelU_apply (γ k c : ℝ) :
    ringlebVelU γ k c = Real.sqrt ((ringlebSpeed γ c) ^ 2 - (ringlebVelV γ k c) ^ 2) := by rfl
/-- Positivity of `ringlebSpeed γ c` for $\gamma > 1$ and $c \in (0, 1)$. -/
theorem ringlebSpeed_pos {γ c : ℝ} (hγ : 1 < γ) (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < ringlebSpeed γ c :=
  Real.sqrt_pos.mpr (div_pos (by nlinarith [hc.1, hc.2]) (sub_pos.mpr hγ))
/-- Positivity of `ringlebDensity γ c` for $c > 0$. -/
theorem ringlebDensity_pos (γ : ℝ) {c : ℝ} (hc : 0 < c) : 0 < ringlebDensity γ c :=
  Real.rpow_pos_of_pos hc _

/-- **Isentropic entropy invariance of Ringleb flow**: $P / \rho^\gamma = \gamma^{-1}$. -/
theorem ringleb_isentropic_entropy {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c) :
    ringlebPressure γ c / (ringlebDensity γ c) ^ γ = γ⁻¹ := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρg : 0 < (ringlebDensity γ c) ^ γ := Real.rpow_pos_of_pos (ringlebDensity_pos γ hc) γ
  have hpow : c ^ 2 * ringlebDensity γ c = (ringlebDensity γ c) ^ γ := by
    rw [ringlebDensity_apply, ← Real.rpow_two, ← Real.rpow_add hc, ← Real.rpow_mul hc.le]
    congr 1; field_simp [hγ1]; ring
  rw [ringlebPressure_apply, hpow]; field_simp [hρg.ne']

/-- **Bernoulli total enthalpy invariance**: $q^2 / 2 + c^2 / (\gamma - 1) = (\gamma - 1)^{-1}$. -/
theorem ringleb_bernoulli {γ c : ℝ} (hγ : 1 < γ) (hc : c ∈ Ioc (0 : ℝ) 1) :
    (ringlebSpeed γ c) ^ 2 / 2 + c ^ 2 / (γ - 1) = (γ - 1)⁻¹ := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [ringlebSpeed_apply, Real.sq_sqrt (div_nonneg (by nlinarith [hc.1, hc.2]) hγ1.le)]
  field_simp [hγ1.ne']; ring

/-- **Velocity-magnitude identity**: for $0 < q \le k$, $u^2 + v^2 = q^2$. -/
theorem ringleb_vel_sq_add {γ k c : ℝ} (hq : 0 < ringlebSpeed γ c)
    (hqk : ringlebSpeed γ c ≤ k) :
    (ringlebVelU γ k c) ^ 2 + (ringlebVelV γ k c) ^ 2 = (ringlebSpeed γ c) ^ 2 := by
  have hk : 0 < k := hq.trans_le hqk
  have hsub : 0 ≤ (ringlebSpeed γ c) ^ 2 - (ringlebVelV γ k c) ^ 2 := by
    rw [ringlebVelV_apply, div_pow, sub_nonneg, div_le_iff₀ (sq_pos_of_pos hk)]
    have hq2 : (ringlebSpeed γ c) ^ 2 ≤ k ^ 2 := sq_le_sq' (by linarith) hqk
    nlinarith [sq_nonneg (ringlebSpeed γ c)]
  rw [ringlebVelU_apply, Real.sq_sqrt hsub]; ring

/-- **Sonic-line characterization**: $q / c = 1 \iff c = \sqrt{2 / (\gamma + 1)}$. -/
theorem ringleb_mach_eq_one_iff {γ c : ℝ} (hγ : 1 < γ) (hc : c ∈ Ioc (0 : ℝ) 1) :
    ringlebSpeed γ c / c = 1 ↔ c = Real.sqrt (2 / (γ + 1)) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have harg : 0 ≤ 2 * (1 - c ^ 2) / (γ - 1) := div_nonneg (by nlinarith [hc.1, hc.2]) hγ1.le
  rw [div_eq_one_iff_eq hc.1.ne', ringlebSpeed_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : 2 * (1 - c ^ 2) / (γ - 1) = c ^ 2 := by
      have := congrArg (· ^ 2) h; rwa [Real.sq_sqrt harg] at this
    have hmul : 2 * (1 - c ^ 2) = c ^ 2 * (γ - 1) := (div_eq_iff hγ1.ne').mp hsq
    have hc2 : c ^ 2 = 2 / (γ + 1) := by rw [eq_div_iff hγp.ne']; linarith
    rw [← hc2, Real.sqrt_sq hc.1.le]
  · have hc2 : c ^ 2 = 2 / (γ + 1) := by rw [h, Real.sq_sqrt (div_pos two_pos hγp).le]
    have hval : 2 * (1 - c ^ 2) / (γ - 1) = c ^ 2 := by
      rw [hc2]; field_simp [hγ1.ne', hγp.ne']; ring
    rw [hval, Real.sqrt_sq hc.1.le]

/-- **Repaired Ringleb isotach circle identity (Erratum 3)**:
$(x - J/2 - s_x)^2 + (y - s_y)^2 = (4 \rho^2 q^4)^{-1}$. -/
theorem ringleb_isotach_circle {γ sx sy k c : ℝ} (hγ : 1 < γ) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hqk : ringlebSpeed γ c ≤ k) :
    (ringlebX γ sx k c - ringlebJ c / 2 - sx) ^ 2 + (ringlebY γ sy k c - sy) ^ 2 =
      (4 * (ringlebDensity γ c) ^ 2 * (ringlebSpeed γ c) ^ 4)⁻¹ := by
  have hq : 0 < ringlebSpeed γ c := ringlebSpeed_pos hγ hc
  have hk : 0 < k := hq.trans_le hqk
  have hρ : 0 < ringlebDensity γ c := ringlebDensity_pos γ hc.1
  have hrad : 0 ≤ 1 - (ringlebSpeed γ c) ^ 2 / k ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hk)]; exact sq_le_sq' (by linarith) hqk
  simp only [ringlebX_apply, ringlebY_apply, add_sub_cancel_right]
  rw [mul_pow, Real.sq_sqrt hrad]; field_simp [hρ.ne', hq.ne', hk.ne']; ring

/-- **Streamline-parameter recovery** matching `main.tex` line 1031. -/
theorem ringleb_streamline_k_eq {γ sx k c : ℝ} (hγ : 1 < γ) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hk : 0 < k) :
    Real.sqrt (2 / (((ringlebSpeed γ c) ^ 2)⁻¹ -
      2 * ringlebDensity γ c * (ringlebX γ sx k c - ringlebJ c / 2 - sx))) = k := by
  have hq : 0 < ringlebSpeed γ c := ringlebSpeed_pos hγ hc
  have hρ : 0 < ringlebDensity γ c := ringlebDensity_pos γ hc.1
  have hden : ((ringlebSpeed γ c) ^ 2)⁻¹ -
      2 * ringlebDensity γ c * (ringlebX γ sx k c - ringlebJ c / 2 - sx) = 2 / k ^ 2 := by
    rw [ringlebX_apply]; field_simp [hρ.ne', hq.ne', hk.ne']; ring
  rw [hden, div_div_eq_mul_div, mul_div_cancel_left₀ (k ^ 2) two_ne_zero, Real.sqrt_sq hk.le]

/-- **Erratum 3 compiling counterexample**: at $(\gamma, s_x, s_y, k, c) =
(7/5, 3/2, 0, 6/5, \sqrt{19/20})$ ($q = 1/2$), the repaired $(4 \rho^2 q^4)^{-1}$ circle equation
holds while the paper's literal $(4 \rho^2 k^4)^{-1}$ equation (`main.tex` line 1025) fails. -/
theorem ringleb_literal_isotach_counterexample :
    let γ : ℝ := 7 / 5; let sx : ℝ := 3 / 2; let sy : ℝ := 0
    let k : ℝ := 6 / 5; let c : ℝ := Real.sqrt (19 / 20)
    ringlebSpeed γ c = 1 / 2 ∧
      (ringlebX γ sx k c - ringlebJ c / 2 - sx) ^ 2 + (ringlebY γ sy k c - sy) ^ 2 =
        (4 * (ringlebDensity γ c) ^ 2 * (ringlebSpeed γ c) ^ 4)⁻¹ ∧
      (ringlebX γ sx k c - ringlebJ c / 2 - sx) ^ 2 + (ringlebY γ sy k c - sy) ^ 2 ≠
        (4 * (ringlebDensity γ c) ^ 2 * k ^ 4)⁻¹ := by
  intro γ sx sy k c
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_lt : c < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq : ringlebSpeed γ c = 1 / 2 := by
    rw [ringlebSpeed_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19 / 20),
      show 2 * (1 - 19 / 20 : ℝ) / (γ - 1) = (1 / 2) ^ 2 by norm_num [γ],
      Real.sqrt_sq (by norm_num)]
  have hrep := ringleb_isotach_circle (sx := sx) (sy := sy) (k := k)
    (by norm_num : (1 : ℝ) < γ) ⟨hc_pos, hc_lt⟩ (by rw [hq]; norm_num [k])
  refine ⟨hq, hrep, ?_⟩
  rw [hrep, hq]; intro heq
  have hρ : 0 < ringlebDensity γ c := ringlebDensity_pos γ hc_pos
  have hpow := mul_left_cancel₀ (show (4 : ℝ) * (ringlebDensity γ c) ^ 2 ≠ 0 by positivity)
    (inv_injective heq)
  norm_num [k] at hpow

end ReflectingWallAndRingleb

/-! ### 4. Five-Obstacle Pressure Pulse Scattering (§6.3) -/

section PressurePulseScattering

/-- Angular location $\varphi_k = 2 \pi k / 5 - 2 \pi / 3$ of obstacle `k : ZMod 5`. -/
def pulseObstacleAngle (k : ZMod 5) : ℝ := 2 * Real.pi * (k.val : ℝ) / 5 - 2 * Real.pi / 3
theorem pulseObstacleAngle_def : pulseObstacleAngle =
    fun k : ZMod 5 ↦ 2 * Real.pi * (k.val : ℝ) / 5 - 2 * Real.pi / 3 := by rfl
@[simp, grind =] theorem pulseObstacleAngle_apply (k : ZMod 5) :
    pulseObstacleAngle k = 2 * Real.pi * (k.val : ℝ) / 5 - 2 * Real.pi / 3 := by rfl
/-- Center $(10 + 5 \cos \varphi_k, 10 + 5 \sin \varphi_k)$ of obstacle `k : ZMod 5`. -/
def pulseObstacleCenter (k : ZMod 5) : ℝ × ℝ :=
  (10 + 5 * Real.cos (pulseObstacleAngle k), 10 + 5 * Real.sin (pulseObstacleAngle k))
theorem pulseObstacleCenter_def : pulseObstacleCenter = fun k : ZMod 5 ↦
    (10 + 5 * Real.cos (pulseObstacleAngle k), 10 + 5 * Real.sin (pulseObstacleAngle k)) := by rfl
@[simp, grind =] theorem pulseObstacleCenter_fst (k : ZMod 5) :
    (pulseObstacleCenter k).1 = 10 + 5 * Real.cos (pulseObstacleAngle k) := by rfl
@[simp, grind =] theorem pulseObstacleCenter_snd (k : ZMod 5) :
    (pulseObstacleCenter k).2 = 10 + 5 * Real.sin (pulseObstacleAngle k) := by rfl
/-- Every obstacle center lies at squared Euclidean distance $25$ from $(10, 10)$. -/
theorem pulseObstacleCenter_dist_sq (k : ZMod 5) :
    ((pulseObstacleCenter k).1 - 10) ^ 2 + ((pulseObstacleCenter k).2 - 10) ^ 2 = 25 := by
  simp only [pulseObstacleCenter_fst, pulseObstacleCenter_snd, add_sub_cancel_left]
  linear_combination 25 * Real.cos_sq_add_sin_sq (pulseObstacleAngle k)
/-- Every obstacle center lies at exact Euclidean distance $5$ from $(10, 10)$. -/
theorem pulseObstacleCenter_dist (k : ZMod 5) :
    Real.sqrt
      (((pulseObstacleCenter k).1 - 10) ^ 2 + ((pulseObstacleCenter k).2 - 10) ^ 2) = 5 := by
  rw [pulseObstacleCenter_dist_sq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
/-- Counterclockwise rotation by angle `α` around the pulse center $(10, 10)$. -/
def pulseRotateAroundCenter (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (10 + (p.1 - 10) * Real.cos α - (p.2 - 10) * Real.sin α,
    10 + (p.1 - 10) * Real.sin α + (p.2 - 10) * Real.cos α)
theorem pulseRotateAroundCenter_def (α : ℝ) : pulseRotateAroundCenter α = fun p ↦
    (10 + (p.1 - 10) * Real.cos α - (p.2 - 10) * Real.sin α,
      10 + (p.1 - 10) * Real.sin α + (p.2 - 10) * Real.cos α) := by rfl
@[simp, grind =] theorem pulseRotateAroundCenter_fst (α : ℝ) (p : ℝ × ℝ) :
    (pulseRotateAroundCenter α p).1 =
      10 + (p.1 - 10) * Real.cos α - (p.2 - 10) * Real.sin α := by rfl
@[simp, grind =] theorem pulseRotateAroundCenter_snd (α : ℝ) (p : ℝ × ℝ) :
    (pulseRotateAroundCenter α p).2 =
      10 + (p.1 - 10) * Real.sin α + (p.2 - 10) * Real.cos α := by rfl

private lemma pulseObstacleAngle_step (k : ZMod 5) :
    pulseObstacleAngle k + 2 * Real.pi / 5 = pulseObstacleAngle (k + 1) ∨
      pulseObstacleAngle k + 2 * Real.pi / 5 = pulseObstacleAngle (k + 1) + 2 * Real.pi := by
  have hk : k.val < 5 := k.val_lt
  have h1 : (1 : ZMod 5).val = 1 := rfl
  by_cases h4 : k.val < 4
  · left
    have hval : (k + 1).val = k.val + 1 := by
      rw [ZMod.val_add, h1, Nat.mod_eq_of_lt (by omega)]
    rw [pulseObstacleAngle_apply, pulseObstacleAngle_apply, hval, Nat.cast_add, Nat.cast_one]; ring
  · right
    have hk4 : k.val = 4 := by omega
    have hval : (k + 1).val = 0 := by rw [ZMod.val_add, h1, hk4]
    rw [pulseObstacleAngle_apply, pulseObstacleAngle_apply, hk4, hval]; push_cast; ring

/-- Exact $\mathbb{Z}_5$ rotational symmetry of the five obstacle centers around $(10, 10)$. -/
theorem pulseObstacleCenter_zmod5_symmetry (k : ZMod 5) :
    pulseRotateAroundCenter (2 * Real.pi / 5) (pulseObstacleCenter k) =
      pulseObstacleCenter (k + 1) := by
  have hcs : Real.cos (pulseObstacleAngle k + 2 * Real.pi / 5) =
      Real.cos (pulseObstacleAngle (k + 1)) ∧
      Real.sin (pulseObstacleAngle k + 2 * Real.pi / 5) =
      Real.sin (pulseObstacleAngle (k + 1)) := by
    rcases pulseObstacleAngle_step k with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl⟩
  ext
  · simp only [pulseRotateAroundCenter_fst, pulseObstacleCenter_fst, pulseObstacleCenter_snd,
      add_sub_cancel_left]
    rw [← hcs.1, Real.cos_add]; ring
  · simp only [pulseRotateAroundCenter_snd, pulseObstacleCenter_fst, pulseObstacleCenter_snd,
      add_sub_cancel_left]
    rw [← hcs.2, Real.sin_add]; ring

/-- Gaussian decay coefficient $b = \ln(2) / (1/5)^2$ of the smooth pressure pulse. -/
def pulseDecayCoeff : ℝ := Real.log 2 / (1 / 5 : ℝ) ^ 2
theorem pulseDecayCoeff_def : pulseDecayCoeff = Real.log 2 / (1 / 5 : ℝ) ^ 2 := by rfl
/-- Initial pressure field $P(x, y) = 1 / \gamma + 10^{-4} \exp(-b[(x - 10)^2 + (y - 10)^2])$. -/
def pulseInitPressure (p : ℝ × ℝ) : ℝ :=
  (7 / 5 : ℝ)⁻¹ + (10 : ℝ) ^ (-4 : ℤ) *
    Real.exp (-pulseDecayCoeff * ((p.1 - 10) ^ 2 + (p.2 - 10) ^ 2))
theorem pulseInitPressure_def : pulseInitPressure = fun p ↦ (7 / 5 : ℝ)⁻¹ + (10 : ℝ) ^ (-4 : ℤ) *
    Real.exp (-pulseDecayCoeff * ((p.1 - 10) ^ 2 + (p.2 - 10) ^ 2)) := by rfl
@[simp, grind =] theorem pulseInitPressure_apply (p : ℝ × ℝ) :
    pulseInitPressure p = (7 / 5 : ℝ)⁻¹ + (10 : ℝ) ^ (-4 : ℤ) *
      Real.exp (-pulseDecayCoeff * ((p.1 - 10) ^ 2 + (p.2 - 10) ^ 2)) := by rfl
/-- Conservative 2D Euler initial state $(\rho, \mathbf{0}, E)$ at $\gamma = 7/5$. -/
def pulseInitState (p : ℝ × ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1 - (7 / 5 : ℝ)⁻¹ + pulseInitPressure p, 0, pulseInitPressure p / (7 / 5 - 1))
theorem pulseInitState_def : pulseInitState = fun p ↦
    (1 - (7 / 5 : ℝ)⁻¹ + pulseInitPressure p, 0, pulseInitPressure p / (7 / 5 - 1)) := by rfl
@[simp, grind =] theorem pulseInitState_fst (p : ℝ × ℝ) :
    (pulseInitState p).1 = 1 - (7 / 5 : ℝ)⁻¹ + pulseInitPressure p := by rfl
@[simp, grind =] theorem pulseInitState_momentum (p : ℝ × ℝ) : (pulseInitState p).2.1 = 0 := by rfl
@[simp, grind =] theorem pulseInitState_energy (p : ℝ × ℝ) :
    (pulseInitState p).2.2 = pulseInitPressure p / (7 / 5 - 1) := by rfl
/-- Exact rotational invariance of `pulseInitState` around $(10, 10)$ for every angle `α : ℝ`. -/
theorem pulseInitState_rot_invariant (α : ℝ) (p : ℝ × ℝ) :
    pulseInitState (pulseRotateAroundCenter α p) = pulseInitState p := by
  have hr : ((pulseRotateAroundCenter α p).1 - 10) ^ 2 +
      ((pulseRotateAroundCenter α p).2 - 10) ^ 2 = (p.1 - 10) ^ 2 + (p.2 - 10) ^ 2 := by
    simp only [pulseRotateAroundCenter_fst, pulseRotateAroundCenter_snd]
    linear_combination ((p.1 - 10) ^ 2 + (p.2 - 10) ^ 2) * Real.cos_sq_add_sin_sq α
  have hp : pulseInitPressure (pulseRotateAroundCenter α p) = pulseInitPressure p := by
    simp only [pulseInitPressure_apply, hr]
  simp only [pulseInitState_def, hp]
/-- Exact polytropic pressure recovery for `pulseInitState` at $\gamma = 7/5$. -/
theorem eulerPressureOfCons_pulseInitState (p : ℝ × ℝ) :
    CompressibleEuler.eulerPressureOfCons (7 / 5) (pulseInitState p) = pulseInitPressure p := by
  rw [CompressibleEuler.eulerPressureOfCons_def, pulseInitState_momentum, pulseInitState_energy]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
  exact mul_div_cancel₀ _ (by norm_num)
/-- Global physical admissibility of `pulseInitState p` for every $p \in \mathbb{R}^2$. -/
theorem pulseInitState_mem_eulerAdmissibleSet (p : ℝ × ℝ) :
    pulseInitState p ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hp : 0 < pulseInitPressure p := by rw [pulseInitPressure_apply]; positivity
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, pulseInitState_fst, pulseInitState_momentum,
    pulseInitState_energy]
  refine ⟨by rw [pulseInitPressure_apply]; positivity, ?_⟩
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
  exact div_pos hp (by norm_num)
/-- Exact half-maximum pulse amplitude at radius $1/5$ from $(10, 10)$. -/
theorem pulseInitPressure_half_max {p : ℝ × ℝ}
    (hr : (p.1 - 10) ^ 2 + (p.2 - 10) ^ 2 = (1 / 5 : ℝ) ^ 2) :
    pulseInitPressure p - (7 / 5 : ℝ)⁻¹ =
      (1 / 2) * (pulseInitPressure (10, 10) - (7 / 5 : ℝ)⁻¹) := by
  simp only [pulseInitPressure_apply, hr, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, mul_zero, Real.exp_zero, mul_one, add_sub_cancel_left]
  rw [pulseDecayCoeff_def, neg_mul, div_mul_cancel₀ _ (by norm_num : ((1 / 5 : ℝ) ^ 2) ≠ 0),
    Real.exp_neg, Real.exp_log (by norm_num)]
  ring

end PressurePulseScattering

/-! ### 5. Double Mach Reflection, Exact Mach-10 Rankine–Hugoniot Jump, and Limiters (§6.4) -/

section DoubleMachReflection

/-- Unit tangent vector $(\sqrt{3}/2, 1/2)$ along the $30^\circ$ reflecting wedge. -/
def dmrWedgeTangent : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2]
theorem dmrWedgeTangent_def : dmrWedgeTangent = WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2] := by rfl
@[simp, grind =] theorem dmrWedgeTangent_zero : dmrWedgeTangent 0 = Real.sqrt 3 / 2 := by rfl
@[simp, grind =] theorem dmrWedgeTangent_one : dmrWedgeTangent 1 = 1 / 2 := by rfl
/-- Unit normal vector $(1/2, -\sqrt{3}/2)$ orthogonal to the $30^\circ$ reflecting wedge. -/
def dmrWedgeNormal : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(Real.sqrt 3 / 2)]
theorem dmrWedgeNormal_def : dmrWedgeNormal = WithLp.toLp 2 ![1 / 2, -(Real.sqrt 3 / 2)] := by rfl
@[simp, grind =] theorem dmrWedgeNormal_zero : dmrWedgeNormal 0 = 1 / 2 := by rfl
@[simp, grind =] theorem dmrWedgeNormal_one : dmrWedgeNormal 1 = -(Real.sqrt 3 / 2) := by rfl
/-- `dmrWedgeTangent` has unit Euclidean norm. -/
theorem norm_dmrWedgeTangent : ‖dmrWedgeTangent‖ = 1 := by
  have hsq : ‖dmrWedgeTangent‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dmrWedgeTangent_zero, dmrWedgeTangent_one,
      div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [norm_nonneg dmrWedgeTangent]
/-- `dmrWedgeNormal` has unit Euclidean norm. -/
theorem norm_dmrWedgeNormal : ‖dmrWedgeNormal‖ = 1 := by
  have hsq : ‖dmrWedgeNormal‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dmrWedgeNormal_zero, dmrWedgeNormal_one,
      neg_sq, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [norm_nonneg dmrWedgeNormal]
/-- `dmrWedgeTangent` and `dmrWedgeNormal` are orthogonal. -/
theorem inner_dmrWedgeTangent_dmrWedgeNormal : inner ℝ dmrWedgeTangent dmrWedgeNormal = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, dmrWedgeTangent_zero, dmrWedgeTangent_one,
    dmrWedgeNormal_zero, dmrWedgeNormal_one]; ring

/-- Post-shock (left) conservative Euler state at $\gamma = 7/5$: $(8, (66, 0), 1127/2)$. -/
def dmrLeftState : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (8, WithLp.toLp 2 ![66, 0], 1127 / 2)
theorem dmrLeftState_def : dmrLeftState = (8, WithLp.toLp 2 ![66, 0], 1127 / 2) := by rfl
@[simp, grind =] theorem dmrLeftState_fst : dmrLeftState.1 = 8 := by rfl
@[simp, grind =] theorem dmrLeftState_momentum :
    dmrLeftState.2.1 = WithLp.toLp 2 ![66, 0] := by rfl
@[simp, grind =] theorem dmrLeftState_energy : dmrLeftState.2.2 = 1127 / 2 := by rfl
/-- Pre-shock (right) conservative Euler state at $\gamma = 7/5$: $(7/5, (0, 0), 5/2)$. -/
def dmrRightState : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (7 / 5, 0, 5 / 2)
theorem dmrRightState_def : dmrRightState = (7 / 5, 0, 5 / 2) := by rfl
@[simp, grind =] theorem dmrRightState_fst : dmrRightState.1 = 7 / 5 := by rfl
@[simp, grind =] theorem dmrRightState_momentum : dmrRightState.2.1 = 0 := by rfl
@[simp, grind =] theorem dmrRightState_energy : dmrRightState.2.2 = 5 / 2 := by rfl

private lemma norm_sq_dmrLeftState_momentum : ‖dmrLeftState.2.1‖ ^ 2 = 66 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dmrLeftState_momentum]; norm_num
/-- Physical admissibility of `dmrLeftState`. -/
theorem dmrLeftState_mem_eulerAdmissibleSet :
    dmrLeftState ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, norm_sq_dmrLeftState_momentum,
    dmrLeftState_fst, dmrLeftState_energy]; norm_num
/-- Physical admissibility of `dmrRightState`. -/
theorem dmrRightState_mem_eulerAdmissibleSet :
    dmrRightState ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, dmrRightState_fst, dmrRightState_momentum,
    dmrRightState_energy]; norm_num
/-- Exact post-shock pressure recovery: $p(\mathbf{U}_L) = 233/2$. -/
theorem eulerPressureOfCons_dmrLeftState :
    CompressibleEuler.eulerPressureOfCons (7 / 5) dmrLeftState = 233 / 2 := by
  rw [CompressibleEuler.eulerPressureOfCons_def, norm_sq_dmrLeftState_momentum,
    dmrLeftState_fst, dmrLeftState_energy]; norm_num
/-- Exact pre-shock pressure recovery: $p(\mathbf{U}_R) = 1$. -/
theorem eulerPressureOfCons_dmrRightState :
    CompressibleEuler.eulerPressureOfCons (7 / 5) dmrRightState = 1 := by
  rw [CompressibleEuler.eulerPressureOfCons_def, dmrRightState_fst, dmrRightState_momentum,
    dmrRightState_energy]; norm_num
/-- Exact post-shock horizontal velocity recovery: $u_L = 33/4$. -/
theorem velocityOfCons_dmrLeftState_zero :
    CompressibleEuler.velocityOfCons dmrLeftState 0 = 33 / 4 := by
  rw [CompressibleEuler.velocityOfCons_apply, dmrLeftState_fst, dmrLeftState_momentum]; norm_num
/-- Pre-shock acoustic sound speed equals $1$: $c_R = \sqrt{\gamma p_R / \rho_R} = 1$. -/
theorem dmrRight_soundSpeed_eq_one :
    Real.sqrt ((7 / 5 : ℝ) * CompressibleEuler.eulerPressureOfCons (7 / 5) dmrRightState /
      dmrRightState.1) = 1 := by
  rw [eulerPressureOfCons_dmrRightState, dmrRightState_fst]; norm_num
/-- **Exact Mach-10 Rankine–Hugoniot jump condition**:
$\mathbf{F}_x(\mathbf{U}_L) - \mathbf{F}_x(\mathbf{U}_R) = 10 (\mathbf{U}_L - \mathbf{U}_R)$. -/
theorem dmr_rankine_hugoniot :
    CompressibleEuler.eulerFlux (7 / 5) 0 dmrLeftState -
        CompressibleEuler.eulerFlux (7 / 5) 0 dmrRightState =
      (10 : ℝ) • (dmrLeftState - dmrRightState) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, CompressibleEuler.eulerFlux_fst,
      dmrLeftState_fst, dmrRightState_fst, dmrLeftState_momentum, dmrRightState_momentum]; norm_num
  · ext i
    simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, CompressibleEuler.eulerFlux_momentum,
      eulerPressureOfCons_dmrLeftState, eulerPressureOfCons_dmrRightState,
      dmrLeftState_fst, dmrRightState_fst, dmrLeftState_momentum, dmrRightState_momentum,
      EuclideanSpace.single, PiLp.single_apply]
    fin_cases i <;> norm_num
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, CompressibleEuler.eulerFlux_energy,
      eulerPressureOfCons_dmrLeftState, eulerPressureOfCons_dmrRightState,
      dmrLeftState_fst, dmrRightState_fst, dmrLeftState_momentum, dmrRightState_momentum,
      dmrLeftState_energy, dmrRightState_energy]; norm_num
/-- Exact bridge to `CompressibleEuler.normalShockDensityRatio`. -/
theorem dmr_density_ratio_eq :
    dmrLeftState.1 / dmrRightState.1 = CompressibleEuler.normalShockDensityRatio (7 / 5) 10 := by
  rw [CompressibleEuler.normalShockDensityRatio_def, dmrLeftState_fst, dmrRightState_fst]; norm_num
/-- Exact bridge to `CompressibleEuler.normalShockPressureRatio`. -/
theorem dmr_pressure_ratio_eq :
    CompressibleEuler.eulerPressureOfCons (7 / 5) dmrLeftState /
        CompressibleEuler.eulerPressureOfCons (7 / 5) dmrRightState =
      CompressibleEuler.normalShockPressureRatio (7 / 5) 10 := by
  rw [CompressibleEuler.normalShockPressureRatio_def, eulerPressureOfCons_dmrLeftState,
    eulerPressureOfCons_dmrRightState]; norm_num
/-- Strict thermodynamic entropy production across the Mach-10 double Mach reflection shock. -/
theorem dmr_entropy_jump_pos : 0 < CompressibleEuler.normalShockEntropyLogJump (7 / 5) 10 :=
  CompressibleEuler.normalShockEntropyLogJump_pos (by norm_num) (by norm_num)
/-- Mathematical specific entropy strictly decreases from the pre-shock to the post-shock state. -/
theorem dmr_specificEntropy_lt :
    CompressibleEuler.idealGasSpecificEntropy (7 / 5) dmrLeftState.1
        (CompressibleEuler.eulerPressureOfCons (7 / 5) dmrLeftState) <
      CompressibleEuler.idealGasSpecificEntropy (7 / 5) dmrRightState.1
        (CompressibleEuler.eulerPressureOfCons (7 / 5) dmrRightState) := by
  have hρ : dmrLeftState.1 =
      dmrRightState.1 * CompressibleEuler.normalShockDensityRatio (7 / 5) 10 := by
    rw [← dmr_density_ratio_eq]; field_simp [show dmrRightState.1 ≠ 0 by norm_num]
  have hp : CompressibleEuler.eulerPressureOfCons (7 / 5) dmrLeftState =
      CompressibleEuler.eulerPressureOfCons (7 / 5) dmrRightState *
        CompressibleEuler.normalShockPressureRatio (7 / 5) 10 := by
    rw [← dmr_pressure_ratio_eq, eulerPressureOfCons_dmrRightState]; norm_num
  rw [hρ, hp]
  exact CompressibleEuler.idealGasSpecificEntropy_normalShock_lt (by norm_num)
    (by rw [dmrRightState_fst]; norm_num) (by rw [eulerPressureOfCons_dmrRightState]; norm_num)
    (by norm_num)

/-! #### Characteristic MC Limiter (`main.tex` line 1190) -/

/-- Three-argument `minmod` function built from `NumericalAnalysis.FiniteVolume.minmod`. -/
def minmod3 (a b c : ℝ) : ℝ :=
  NumericalAnalysis.FiniteVolume.minmod a (NumericalAnalysis.FiniteVolume.minmod b c)
theorem minmod3_def (a b c : ℝ) : minmod3 a b c =
    NumericalAnalysis.FiniteVolume.minmod a (NumericalAnalysis.FiniteVolume.minmod b c) := by rfl
@[simp, grind =] theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by
  rw [minmod3_def, NumericalAnalysis.FiniteVolume.minmod_self,
    NumericalAnalysis.FiniteVolume.minmod_self]
@[simp, grind =] theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 := by
  rw [minmod3_def, NumericalAnalysis.FiniteVolume.minmod_zero_left,
    NumericalAnalysis.FiniteVolume.minmod_zero_right]
/-- Oddness of `minmod3`. -/
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c := by
  rw [minmod3_def, minmod3_def, NumericalAnalysis.FiniteVolume.minmod_neg,
    NumericalAnalysis.FiniteVolume.minmod_neg]
/-- Positive homogeneity of `minmod3` for $s \ge 0$. -/
theorem minmod3_mul_of_nonneg {s : ℝ} (hs : 0 ≤ s) (a b c : ℝ) :
    minmod3 (s * a) (s * b) (s * c) = s * minmod3 a b c := by
  rw [minmod3_def, minmod3_def, NumericalAnalysis.FiniteVolume.minmod_mul_of_nonneg hs,
    NumericalAnalysis.FiniteVolume.minmod_mul_of_nonneg hs]
/-- Exactness identity `minmod3 (2 * x) x (2 * x) = x` underlying affine exactness of MC. -/
theorem minmod3_two_mul_self (x : ℝ) : minmod3 (2 * x) x (2 * x) = x := by
  have h1 : NumericalAnalysis.FiniteVolume.minmod x (2 * x) = x := by
    rw [NumericalAnalysis.FiniteVolume.minmod_def]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [ite_eq_right (fun h ↦ by linarith [h.1]), ite_eq_left ⟨hx, by linarith⟩,
        max_eq_left (by linarith)]
    · simp
    · rw [ite_eq_left ⟨hx, by linarith⟩, min_eq_left (by linarith)]
  rw [minmod3_def, h1, NumericalAnalysis.FiniteVolume.minmod_comm, h1]
/-- Characteristic monotonized-central (MC) slope limiter (`main.tex` line 1190). -/
def mcCharLimiter {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (dx : ℝ) (cL cC cR ux : Fin m → ℝ) : Fin m → ℝ :=
  R.mulVec fun k ↦ minmod3 (2 * (Rinv.mulVec (cR - cC)) k / dx) (Rinv.mulVec ux k)
      (2 * (Rinv.mulVec (cC - cL)) k / dx)
theorem mcCharLimiter_def {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (dx : ℝ) (cL cC cR ux : Fin m → ℝ) :
    mcCharLimiter R Rinv dx cL cC cR ux = R.mulVec fun k ↦
      minmod3 (2 * (Rinv.mulVec (cR - cC)) k / dx) (Rinv.mulVec ux k)
        (2 * (Rinv.mulVec (cC - cL)) k / dx) := by rfl
@[simp, grind =] theorem mcCharLimiter_apply {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (dx : ℝ) (cL cC cR ux : Fin m → ℝ) (i : Fin m) :
    mcCharLimiter R Rinv dx cL cC cR ux i = (R.mulVec fun k ↦
      minmod3 (2 * (Rinv.mulVec (cR - cC)) k / dx) (Rinv.mulVec ux k)
        (2 * (Rinv.mulVec (cC - cL)) k / dx)) i := by rfl
/-- Constant/zero-slope vanishing of `mcCharLimiter`. -/
theorem mcCharLimiter_const {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ) (dx : ℝ) (c : Fin m → ℝ) :
    mcCharLimiter R Rinv dx c c c 0 = 0 := by
  rw [mcCharLimiter_def, sub_self, Matrix.mulVec_zero]
  have h0 : (fun k : Fin m ↦ minmod3 (2 * (0 : Fin m → ℝ) k / dx)
      ((0 : Fin m → ℝ) k) (2 * (0 : Fin m → ℝ) k / dx)) = 0 := by ext k; simp
  rw [h0, Matrix.mulVec_zero]
/-- **Affine exactness of `mcCharLimiter`**: for $R R^{-1} = I$ and $\Delta x \ne 0$, any linear
state with slope `s` is preserved exactly. -/
theorem mcCharLimiter_affine {m : ℕ} {R Rinv : Matrix (Fin m) (Fin m) ℝ}
    (hRRinv : R * Rinv = 1) {dx : ℝ} (hdx : dx ≠ 0) (c s : Fin m → ℝ) :
    mcCharLimiter R Rinv dx (c - dx • s) c (c + dx • s) s = s := by
  rw [mcCharLimiter_def, add_sub_cancel_left, sub_sub_cancel, Matrix.mulVec_smul]
  have hfun : (fun k : Fin m ↦
      minmod3 (2 * (dx • Rinv.mulVec s) k / dx) (Rinv.mulVec s k)
        (2 * (dx • Rinv.mulVec s) k / dx)) = Rinv.mulVec s := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul,
      show 2 * (dx * Rinv.mulVec s k) / dx = 2 * Rinv.mulVec s k by field_simp [hdx]]
    exact minmod3_two_mul_self (Rinv.mulVec s k)
  rw [hfun, Matrix.mulVec_mulVec, hRRinv, Matrix.one_mulVec]

/-! #### Characteristic Barth–Jespersen Limiter (`main.tex` line 1195) -/

/-- Single-neighbor Barth–Jespersen slope ratio for increment `delta` around `ubar`. -/
def barthJespersenRatio (umin ubar umax delta : ℝ) : ℝ :=
  if 0 < delta then min 1 ((umax - ubar) / delta)
  else if delta < 0 then min 1 ((umin - ubar) / delta)
  else 1
theorem barthJespersenRatio_def (umin ubar umax delta : ℝ) :
    barthJespersenRatio umin ubar umax delta =
      if 0 < delta then min 1 ((umax - ubar) / delta)
      else if delta < 0 then min 1 ((umin - ubar) / delta) else 1 := by rfl
private lemma barthJespersenRatio_mem_Icc {umin ubar umax : ℝ}
    (hmin : umin ≤ ubar) (hmax : ubar ≤ umax) (delta : ℝ) :
    barthJespersenRatio umin ubar umax delta ∈ Icc (0 : ℝ) 1 := by
  rw [barthJespersenRatio_def]; split_ifs with hp hn
  · exact ⟨le_min zero_le_one (div_nonneg (sub_nonneg.mpr hmax) hp.le), min_le_left _ _⟩
  · exact ⟨le_min zero_le_one (div_nonneg_of_nonpos (sub_nonpos.mpr hmin) hn.le), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩
/-- Barth–Jespersen scalar limiting factor $\phi = \inf_r \mathrm{ratio}(r)$ over `deltas`. -/
def barthJespersenFactor {ν : Type*} (umin ubar umax : ℝ) (deltas : ν → ℝ) : ℝ :=
  have := Classical.propDecidable (Nonempty ν)
  if Nonempty ν then ⨅ r : ν, barthJespersenRatio umin ubar umax (deltas r) else 1
theorem barthJespersenFactor_def {ν : Type*} (umin ubar umax : ℝ) (deltas : ν → ℝ) :
    barthJespersenFactor umin ubar umax deltas =
      have := Classical.propDecidable (Nonempty ν)
      if Nonempty ν then ⨅ r : ν, barthJespersenRatio umin ubar umax (deltas r) else 1 := by rfl
private lemma barthJespersenFactor_eq_iInf {ν : Type*} [Nonempty ν]
    (umin ubar umax : ℝ) (deltas : ν → ℝ) :
    barthJespersenFactor umin ubar umax deltas =
      ⨅ r : ν, barthJespersenRatio umin ubar umax (deltas r) := by
  simp only [barthJespersenFactor_def, ‹Nonempty ν›, ↓reduceIte]
private lemma barthJespersenFactor_le_ratio {ν : Type*} {umin ubar umax : ℝ}
    (hmin : umin ≤ ubar) (hmax : ubar ≤ umax) (deltas : ν → ℝ) (r : ν) :
    barthJespersenFactor umin ubar umax deltas ≤
      barthJespersenRatio umin ubar umax (deltas r) := by
  have : Nonempty ν := ⟨r⟩; rw [barthJespersenFactor_eq_iInf]
  exact ciInf_le ⟨0, forall_mem_range.mpr fun j ↦
    (barthJespersenRatio_mem_Icc hmin hmax (deltas j)).1⟩ r
/-- The Barth–Jespersen factor lies in $[0, 1]$ whenever $u_{\min} \le \bar{u} \le u_{\max}$. -/
theorem barthJespersenFactor_mem_Icc {ν : Type*} {umin ubar umax : ℝ}
    (hmin : umin ≤ ubar) (hmax : ubar ≤ umax) (deltas : ν → ℝ) :
    barthJespersenFactor umin ubar umax deltas ∈ Icc (0 : ℝ) 1 := by
  by_cases hν : Nonempty ν
  · obtain ⟨r₀⟩ := hν; have : Nonempty ν := ⟨r₀⟩
    refine ⟨?_, (barthJespersenFactor_le_ratio hmin hmax deltas r₀).trans
      (barthJespersenRatio_mem_Icc hmin hmax (deltas r₀)).2⟩
    rw [barthJespersenFactor_eq_iInf]
    exact le_ciInf fun r ↦ (barthJespersenRatio_mem_Icc hmin hmax (deltas r)).1
  · simp only [barthJespersenFactor_def, hν, ↓reduceIte]; exact ⟨zero_le_one, le_rfl⟩
/-- **Exact neighbor-centroid range preservation**: $u_{\min} \le \bar{u} + \phi\,\delta_r \le
u_{\max}$ for every neighbor `r`. -/
theorem barthJespersenFactor_range {ν : Type*} {umin ubar umax : ℝ}
    (hmin : umin ≤ ubar) (hmax : ubar ≤ umax) (deltas : ν → ℝ) (r : ν) :
    umin ≤ ubar + barthJespersenFactor umin ubar umax deltas * deltas r ∧
      ubar + barthJespersenFactor umin ubar umax deltas * deltas r ≤ umax := by
  set φ := barthJespersenFactor umin ubar umax deltas
  have hφ0 : 0 ≤ φ := (barthJespersenFactor_mem_Icc hmin hmax deltas).1
  have hle := barthJespersenFactor_le_ratio hmin hmax deltas r
  rw [barthJespersenRatio_def] at hle; split_ifs at hle with hp hn
  · exact ⟨by linarith [mul_nonneg hφ0 hp.le],
      by linarith [(le_div_iff₀ hp).mp (hle.trans (min_le_right _ _))]⟩
  · have hdiv : φ ≤ (umin - ubar) / deltas r := hle.trans (min_le_right _ _)
    have hpos : 0 < -deltas r := neg_pos.mpr hn
    have hdiv' : φ ≤ (ubar - umin) / (-deltas r) := by
      have heq : (umin - ubar) / deltas r = (ubar - umin) / (-deltas r) := by
        field_simp [hn.ne, hpos.ne']; ring
      rwa [← heq]
    exact ⟨by linarith [(le_div_iff₀ hpos).mp hdiv'],
      by linarith [mul_nonpos_of_nonneg_of_nonpos hφ0 hn.le]⟩
  · have h0 : deltas r = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
    rw [h0, mul_zero, add_zero]; exact ⟨hmin, hmax⟩
/-- **Non-activation**: when every unlimited neighbor value lies in $[u_{\min}, u_{\max}]$,
`barthJespersenFactor` equals $1$. -/
theorem barthJespersenFactor_eq_one_of_mem_Icc {ν : Type*} {umin ubar umax : ℝ}
    {deltas : ν → ℝ} (h : ∀ r, umin ≤ ubar + deltas r ∧ ubar + deltas r ≤ umax) :
    barthJespersenFactor umin ubar umax deltas = 1 := by
  by_cases hν : Nonempty ν
  · have : Nonempty ν := hν; rw [barthJespersenFactor_eq_iInf]
    have hconst : (fun r : ν ↦ barthJespersenRatio umin ubar umax (deltas r)) = fun _ ↦ 1 := by
      ext r; rw [barthJespersenRatio_def]; split_ifs with hp hn
      · exact min_eq_left ((one_le_div hp).mpr (by linarith [(h r).2]))
      · have hpos : 0 < -deltas r := neg_pos.mpr hn
        have heq : (umin - ubar) / deltas r = (ubar - umin) / (-deltas r) := by
          field_simp [hn.ne, hpos.ne']; ring
        rw [heq]; exact min_eq_left ((one_le_div hpos).mpr (by linarith [(h r).1]))
      · rfl
    rw [hconst, ciInf_const]
  · simp only [barthJespersenFactor_def, hν, ↓reduceIte]
/-- Characteristic Barth–Jespersen gradient limiter (`main.tex` line 1195). -/
def barthJespersenCharLimiter {d m : ℕ} {ν : Type*} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (wMin wBar wMax : Fin m → ℝ) (disp : ν → Fin d → ℝ)
    (gradU : Fin d → Fin m → ℝ) (j : Fin d) : Fin m → ℝ :=
  R.mulVec fun k ↦ barthJespersenFactor (wMin k) (wBar k) (wMax k)
      (fun r ↦ ∑ l : Fin d, disp r l * (Rinv.mulVec (gradU l)) k) * (Rinv.mulVec (gradU j)) k
theorem barthJespersenCharLimiter_def {d m : ℕ} {ν : Type*} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (wMin wBar wMax : Fin m → ℝ) (disp : ν → Fin d → ℝ) (gradU : Fin d → Fin m → ℝ) :
    barthJespersenCharLimiter R Rinv wMin wBar wMax disp gradU = fun j ↦
      R.mulVec fun k ↦ barthJespersenFactor (wMin k) (wBar k) (wMax k)
          (fun r ↦ ∑ l : Fin d, disp r l * (Rinv.mulVec (gradU l)) k) *
          (Rinv.mulVec (gradU j)) k := by rfl
@[simp, grind =] theorem barthJespersenCharLimiter_apply {d m : ℕ} {ν : Type*}
    (R Rinv : Matrix (Fin m) (Fin m) ℝ) (wMin wBar wMax : Fin m → ℝ) (disp : ν → Fin d → ℝ)
    (gradU : Fin d → Fin m → ℝ) (j : Fin d) :
    barthJespersenCharLimiter R Rinv wMin wBar wMax disp gradU j =
      R.mulVec fun k ↦ barthJespersenFactor (wMin k) (wBar k) (wMax k)
          (fun r ↦ ∑ l : Fin d, disp r l * (Rinv.mulVec (gradU l)) k) *
          (Rinv.mulVec (gradU j)) k := by rfl
/-- Zero gradient is preserved by `barthJespersenCharLimiter`. -/
theorem barthJespersenCharLimiter_zero {d m : ℕ} {ν : Type*}
    (R Rinv : Matrix (Fin m) (Fin m) ℝ) (wMin wBar wMax : Fin m → ℝ)
    (disp : ν → Fin d → ℝ) (j : Fin d) :
    barthJespersenCharLimiter R Rinv wMin wBar wMax disp 0 j = 0 := by
  rw [barthJespersenCharLimiter_apply]
  have h0 : (fun k : Fin m ↦ barthJespersenFactor (wMin k) (wBar k) (wMax k)
      (fun r ↦ ∑ l : Fin d, disp r l * (Rinv.mulVec ((0 : Fin d → Fin m → ℝ) l)) k) *
      (Rinv.mulVec ((0 : Fin d → Fin m → ℝ) j)) k) = 0 := by ext k; simp
  rw [h0, Matrix.mulVec_zero]
/-- **Characteristic neighbor-centroid range preservation** of `barthJespersenCharLimiter`. -/
theorem barthJespersenCharLimiter_range {d m : ℕ} {ν : Type*}
    {R Rinv : Matrix (Fin m) (Fin m) ℝ} (hRinvR : Rinv * R = 1)
    {wMin wBar wMax : Fin m → ℝ} (hmin : ∀ k, wMin k ≤ wBar k) (hmax : ∀ k, wBar k ≤ wMax k)
    (disp : ν → Fin d → ℝ) (gradU : Fin d → Fin m → ℝ) (k : Fin m) (r : ν) :
    let val := wBar k + ∑ j : Fin d, disp r j *
      (Rinv.mulVec (barthJespersenCharLimiter R Rinv wMin wBar wMax disp gradU j)) k
    wMin k ≤ val ∧ val ≤ wMax k := by
  intro val
  have hval : val = wBar k + barthJespersenFactor (wMin k) (wBar k) (wMax k)
        (fun s ↦ ∑ l : Fin d, disp s l * (Rinv.mulVec (gradU l)) k) *
        (∑ l : Fin d, disp r l * (Rinv.mulVec (gradU l)) k) := by
    dsimp only [val]
    simp only [barthJespersenCharLimiter_apply, Matrix.mulVec_mulVec, hRinvR, Matrix.one_mulVec]
    rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hval]; exact barthJespersenFactor_range (hmin k) (hmax k) _ r
/-- **Non-activation of `barthJespersenCharLimiter`** when already in bounds. -/
theorem barthJespersenCharLimiter_eq_self {d m : ℕ} {ν : Type*}
    {R Rinv : Matrix (Fin m) (Fin m) ℝ} (hRRinv : R * Rinv = 1)
    {wMin wBar wMax : Fin m → ℝ} (disp : ν → Fin d → ℝ) (gradU : Fin d → Fin m → ℝ)
    (h : ∀ k r, wMin k ≤ wBar k + ∑ l : Fin d, disp r l * (Rinv.mulVec (gradU l)) k ∧
        wBar k + ∑ l : Fin d, disp r l * (Rinv.mulVec (gradU l)) k ≤ wMax k)
    (j : Fin d) :
    barthJespersenCharLimiter R Rinv wMin wBar wMax disp gradU j = gradU j := by
  rw [barthJespersenCharLimiter_apply]
  have hfun : (fun k : Fin m ↦ barthJespersenFactor (wMin k) (wBar k) (wMax k)
        (fun r ↦ ∑ l : Fin d, disp r l * (Rinv.mulVec (gradU l)) k) *
        (Rinv.mulVec (gradU j)) k) = Rinv.mulVec (gradU j) := by
    ext k; rw [barthJespersenFactor_eq_one_of_mem_Icc (h k), one_mul]
  rw [hfun, Matrix.mulVec_mulVec, hRRinv, Matrix.one_mulVec]

/-! #### Zhang–Shu Euler Positivity-Preserving Limiter (`main.tex` line 1199) -/

/-- Concavity of `CompressibleEuler.eulerPressureOfCons γ` on `{U | 0 < U.1}` for $\gamma > 1$. -/
theorem concaveOn_eulerPressureOfCons_posDensity {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    ConcaveOn ℝ {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1}
      (CompressibleEuler.eulerPressureOfCons γ) := by
  have hconv : Convex ℝ {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1} := by
    intro U₁ hU₁ U₂ hU₂ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · simpa [show b = 1 by linarith] using hU₂
    · rcases hb.eq_or_lt with rfl | hb'
      · simpa [show a = 1 by linarith] using hU₁
      · exact add_pos (mul_pos ha' hU₁) (mul_pos hb' hU₂)
  refine ⟨hconv, fun U₁ hU₁ U₂ hU₂ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · simp [show b = 1 by linarith]
  · rcases hb.eq_or_lt with rfl | hb'
    · simp [show a = 1 by linarith]
    · set C₁ := ‖U₁.2.1‖ ^ 2 / (2 * U₁.1) - U₁.2.2 + 1
      set C₂ := ‖U₂.2.1‖ ^ 2 / (2 * U₂.1) - U₂.2.2 + 1
      have hV₁ : ((U₁.1, U₁.2.1, U₁.2.2 + C₁) : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) ∈
          CompressibleEuler.eulerAdmissibleSet d := by
        rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]; exact ⟨hU₁, by dsimp only [C₁]; linarith⟩
      have hV₂ : ((U₂.1, U₂.2.1, U₂.2.2 + C₂) : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) ∈
          CompressibleEuler.eulerAdmissibleSet d := by
        rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]; exact ⟨hU₂, by dsimp only [C₂]; linarith⟩
      have hineq := CompressibleEuler.internalEnergy_convex_ineq ha' hb' hV₁ hV₂
      have hint : a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
          b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) ≤
        (a • U₁ + b • U₂).2.2 - ‖(a • U₁ + b • U₂).2.1‖ ^ 2 / (2 * (a • U₁ + b • U₂).1) := by
        change a * (U₁.2.2 + C₁ - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
            b * (U₂.2.2 + C₂ - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) ≤
          (a * (U₁.2.2 + C₁) + b * (U₂.2.2 + C₂)) -
            ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1)) at hineq
        change _ ≤ (a * U₁.2.2 + b * U₂.2.2) -
            ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1))
        linarith
      simp only [smul_eq_mul, CompressibleEuler.eulerPressureOfCons_def]
      linarith [mul_le_mul_of_nonneg_left hint (sub_pos.mpr hγ).le]

/-- Concavity of `CompressibleEuler.eulerPressureOfCons γ` on `eulerAdmissibleSet d`. -/
theorem concaveOn_eulerPressureOfCons {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    ConcaveOn ℝ (CompressibleEuler.eulerAdmissibleSet d)
      (CompressibleEuler.eulerPressureOfCons γ) :=
  (concaveOn_eulerPressureOfCons_posDensity hγ).subset
    (fun _ hU ↦ hU.1) (CompressibleEuler.convex_eulerAdmissibleSet d)

/-- Global concavity of the conservative Euler density projection `Prod.fst` on `Set.univ`. -/
theorem concaveOn_eulerDensity (d : ℕ) :
    ConcaveOn ℝ (univ : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) Prod.fst :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩

/-- **Stage-1 Zhang–Shu Euler density positivity limiter**. -/
theorem eulerDensityPositivityLimiter_spec {d : ℕ} {Q X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K : Set X} {Ubar : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} {ερ : ℝ}
    {pts : Q → X} {U : X → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hU_int : IntegrableOn U K μ)
    (hUbar_eq : ⨍ y in K, U y ∂μ = Ubar) (hερ : ερ ≤ Ubar.1) :
    let θ := NumericalAnalysis.DiscontinuousGalerkin.pointwisePositivityParam
      Prod.fst Ubar ερ pts U
    θ ∈ Icc (0 : ℝ) 1 ∧
      (∀ q, ερ ≤ (NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath Ubar U θ (pts q)).1) ∧
      (⨍ x in K, NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath Ubar U θ x ∂μ = Ubar) ∧
      ((∀ q, ερ ≤ (U (pts q)).1) → θ = 1) := by
  have h := NumericalAnalysis.DiscontinuousGalerkin.pointwisePositivityLimiter_spec
    (B := (univ : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))) (g := Prod.fst) (pts := pts)
    hK0 hKtop hU_int hUbar_eq convex_univ (concaveOn_eulerDensity d) (mem_univ Ubar)
    (fun q ↦ mem_univ (U (pts q))) hερ
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Stage-2 Zhang–Shu Euler pressure positivity limiter**. -/
theorem eulerPressurePositivityLimiter_spec {d : ℕ} {Q X : Type*} [MeasurableSpace X]
    {γ : ℝ} (hγ : 1 < γ) {μ : Measure X} {K : Set X}
    {Ubar : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} {εp : ℝ}
    {pts : Q → X} {U : X → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hU_int : IntegrableOn U K μ)
    (hUbar_eq : ⨍ y in K, U y ∂μ = Ubar) (hUbar_ρ : 0 < Ubar.1) (hU_ρ : ∀ q, 0 < (U (pts q)).1)
    (hεp : εp ≤ CompressibleEuler.eulerPressureOfCons γ Ubar) :
    let θ := NumericalAnalysis.DiscontinuousGalerkin.pointwisePositivityParam
      (CompressibleEuler.eulerPressureOfCons γ) Ubar εp pts U
    θ ∈ Icc (0 : ℝ) 1 ∧
      (∀ q, 0 < (NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath Ubar U θ (pts q)).1) ∧
      (∀ q, εp ≤ CompressibleEuler.eulerPressureOfCons γ
        (NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath Ubar U θ (pts q))) ∧
      (⨍ x in K, NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath Ubar U θ x ∂μ = Ubar) ∧
      ((∀ q, εp ≤ CompressibleEuler.eulerPressureOfCons γ (U (pts q))) → θ = 1) :=
  NumericalAnalysis.DiscontinuousGalerkin.pointwisePositivityLimiter_spec
    (B := {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1})
    (g := CompressibleEuler.eulerPressureOfCons γ) (pts := pts)
    hK0 hKtop hU_int hUbar_eq (concaveOn_eulerPressureOfCons_posDensity hγ).left
    (concaveOn_eulerPressureOfCons_posDensity hγ) hUbar_ρ hU_ρ hεp

/-- **Composed two-stage Zhang–Shu density-then-pressure positivity limiter**: preserves `Ubar`,
enforces $\rho \ge \varepsilon_\rho > 0$ and $p \ge \varepsilon_p > 0$ (hence admissibility in
`CompressibleEuler.eulerAdmissibleSet d`) at every `pts q`, and leaves `U` untouched when already
within bounds. -/
theorem eulerTwoStagePositivityLimiter_spec {d : ℕ} {Q X : Type*} [MeasurableSpace X]
    {γ : ℝ} (hγ : 1 < γ) {μ : Measure X} {K : Set X}
    {Ubar : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} {ερ εp : ℝ}
    {pts : Q → X} {U : X → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hU_int : IntegrableOn U K μ)
    (hUbar_eq : ⨍ y in K, U y ∂μ = Ubar) (hερ0 : 0 < ερ) (hερ : ερ ≤ Ubar.1)
    (hεp0 : 0 < εp) (hεp : εp ≤ CompressibleEuler.eulerPressureOfCons γ Ubar) :
    let θ₁ := NumericalAnalysis.DiscontinuousGalerkin.pointwisePositivityParam
      Prod.fst Ubar ερ pts U
    let U₁ := NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath Ubar U θ₁
    let θ₂ := NumericalAnalysis.DiscontinuousGalerkin.pointwisePositivityParam
      (CompressibleEuler.eulerPressureOfCons γ) Ubar εp pts U₁
    let U₂ := NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath Ubar U₁ θ₂
    θ₁ ∈ Icc (0 : ℝ) 1 ∧ θ₂ ∈ Icc (0 : ℝ) 1 ∧ (∀ q, ερ ≤ (U₂ (pts q)).1) ∧
      (∀ q, εp ≤ CompressibleEuler.eulerPressureOfCons γ (U₂ (pts q))) ∧
      (∀ q, U₂ (pts q) ∈ CompressibleEuler.eulerAdmissibleSet d) ∧
      (⨍ x in K, U₂ x ∂μ = Ubar) ∧
      ((∀ q, ερ ≤ (U (pts q)).1 ∧ εp ≤ CompressibleEuler.eulerPressureOfCons γ (U (pts q))) →
        U₂ = U) := by
  intro θ₁ U₁ θ₂ U₂
  obtain ⟨hθ₁, hρ₁, havg₁, hnoact₁⟩ :=
    eulerDensityPositivityLimiter_spec (pts := pts) hK0 hKtop hU_int hUbar_eq hερ
  have hU₁_int : IntegrableOn U₁ K μ := by
    rw [show U₁ = fun x ↦ Ubar + θ₁ • (U x - Ubar) from
      NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath_def Ubar U θ₁]
    exact (integrableOn_const hKtop).add ((hU_int.sub (integrableOn_const hKtop)).smul θ₁)
  obtain ⟨hθ₂, _, hp₂, havg₂, hnoact₂⟩ :=
    eulerPressurePositivityLimiter_spec (pts := pts) hγ hK0 hKtop hU₁_int havg₁
      (hερ0.trans_le hερ) (fun q ↦ hερ0.trans_le (hρ₁ q)) hεp
  have hρ₂ : ∀ q, ερ ≤ (U₂ (pts q)).1 := fun q ↦ by
    dsimp only [U₂]; rw [NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath_eq_convex_comb]
    change ερ ≤ (1 - θ₂) * Ubar.1 + θ₂ * (U₁ (pts q)).1
    nlinarith [hθ₂.1, hθ₂.2, hερ, hρ₁ q]
  have hadm : ∀ q, U₂ (pts q) ∈ CompressibleEuler.eulerAdmissibleSet d := fun q ↦ by
    rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
    refine ⟨hερ0.trans_le (hρ₂ q), ?_⟩
    have hpq : 0 < CompressibleEuler.eulerPressureOfCons γ (U₂ (pts q)) := hεp0.trans_le (hp₂ q)
    rw [CompressibleEuler.eulerPressureOfCons_def] at hpq
    exact pos_of_mul_pos_right hpq (sub_pos.mpr hγ).le
  refine ⟨hθ₁, hθ₂, hρ₂, hp₂, hadm, havg₂, fun hall ↦ ?_⟩
  have h1 : θ₁ = 1 := hnoact₁ fun q ↦ (hall q).1
  have hU1_eq : U₁ = U := by
    dsimp only [U₁]; rw [h1, NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath_one]
  have h2 : θ₂ = 1 := hnoact₂ fun q ↦ by rw [hU1_eq]; exact (hall q).2
  dsimp only [U₂]; rw [h2, NumericalAnalysis.DiscontinuousGalerkin.entropyScalingPath_one, hU1_eq]

end DoubleMachReflection

end

end Papers.arxiv_2102_01857
