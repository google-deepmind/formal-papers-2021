module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chang, Liu Liu, Tieyong Zeng, "Finite
   Difference Nets: A Deep Recurrent Framework for Solving Evolution PDEs", arXiv:2104.09625,
   https://arxiv.org/abs/2104.09625. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.PDE.CharacteristicTransport
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2104_09625.Defs
public import Papers.arxiv_2104_09625.DifferentialAndIntegral

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finite Difference Nets: Benchmark PDE Problems and Analytical Solutions

Formalization of the benchmark PDE problems, exact solutions, admissibility properties, and
conservation/consistency analyses from Section 3 of Cheng Chang, Liu Liu, and Tieyong Zeng,
*Finite Difference Nets: A Deep Recurrent Framework for Solving Evolution PDEs*
(`arXiv:2104.09625`, `CC0 1.0`):

1. **One-way wave equation** (Section 3.1, Eqs. (9)–(10)):
   - Flux `oneWayWaveFlux` ($F(u) = -u$), initial condition `oneWayWaveIC` ($u_0(x) = 0$),
     inflow boundary condition `oneWayWaveBC` ($u_B(1, t) = \sin(\pi t)^2$ for $t \le 1$, $0$ for
     $t > 1$), and exact solution `oneWayWaveExact`.
   - Exact bridge to `TauCeti.PDE.linearTransportSol 0 1 (-1)`, global $C^1$ regularity on
     $\mathbb{R}^2$, classical PDE satisfaction on `[0, 1] × [0, 1]`
     (`isConservationIBVP_oneWayWaveExact`), exact integral conservation
     `oneWayWaveExact_integralConservation`, and leftward propagation
     `oneWayWaveExact_traveling_left`.
2. **1D Compressible Euler equations and Sod shock tube** (Sections 3.2–3.3, Eqs. (11)–(15)):
   - Primitive-to-conservative conversion `eulerStateFromPrim`, internal energy / temperature
     pressure law `eulerPressure` ($p = \rho T$, $E = \frac{1}{2}\rho u^2 + \rho T$), and
     1D conservative flux `eulerFlux1D` bridged directly to
     `CompressibleEuler.eulerPressureOfCons 2` and `CompressibleEuler.eulerFlux 2`.
   - Exact Sod shock tube initial data `sodDensity₀`, `sodVelocity₀`, `sodPressure₀`, `sodCons₀`
     with admissibility `sodCons₀_mem_eulerAdmissibleSet`.
   - Smooth non-vacuum classical 1D Euler solution witness `eulerSmoothWave` satisfying
     `IsConservationSystemSolution`, exact Eq. (16) integral conservation
     (`eulerSmoothWave_integralConservation`), and the second-order $O(\Delta x^2 + \Delta t^2)$
     trapezoidal cell-residual bound `norm_integralCellResidual_eulerSmoothWave_le`.

See `Papers.arxiv_2104_09625.Architectures` for the Section 3 neural network architectures and
instantiations (`oneWayWaveNet`, `eulerSingleNet`, `EulerMultiNet`, `idMatrixNet`, `idReluNet`).

## Main declarations

- `Papers.arxiv_2104_09625.oneWayWaveFlux`, `Papers.arxiv_2104_09625.oneWayWaveIC`,
  `Papers.arxiv_2104_09625.oneWayWaveBC`, `Papers.arxiv_2104_09625.oneWayWaveExact`,
  `Papers.arxiv_2104_09625.isConservationIBVP_oneWayWaveExact`,
  `Papers.arxiv_2104_09625.oneWayWaveExact_integralConservation`,
  `Papers.arxiv_2104_09625.oneWayWaveExact_traveling_left`
- `Papers.arxiv_2104_09625.eulerPressure`, `Papers.arxiv_2104_09625.eulerStateFromPrim`,
  `Papers.arxiv_2104_09625.eulerFlux1D`, `Papers.arxiv_2104_09625.eulerVecToCons`,
  `Papers.arxiv_2104_09625.consToEulerVec`,
  `Papers.arxiv_2104_09625.consToEulerVec_eulerVecToCons`,
  `Papers.arxiv_2104_09625.eulerFlux1D_eq_tauCeti`,
  `Papers.arxiv_2104_09625.eulerPressureOfCons_eulerStateFromPrim`,
  `Papers.arxiv_2104_09625.sodDensity₀`, `Papers.arxiv_2104_09625.sodVelocity₀`,
  `Papers.arxiv_2104_09625.sodPressure₀`, `Papers.arxiv_2104_09625.sodCons₀`,
  `Papers.arxiv_2104_09625.sodCons₀_mem_eulerAdmissibleSet`,
  `Papers.arxiv_2104_09625.eulerSmoothRho`, `Papers.arxiv_2104_09625.eulerSmoothWave`,
  `Papers.arxiv_2104_09625.eulerSmoothWave_mem_eulerAdmissibleSet`,
  `Papers.arxiv_2104_09625.isConservationSystemSolution_eulerSmoothWave`,
  `Papers.arxiv_2104_09625.eulerSmoothWave_integralConservation`,
  `Papers.arxiv_2104_09625.norm_integralCellResidual_eulerSmoothWave_le`

## Source correspondence

From `FD_Net_Final.tex` (`arXiv:2104.09625`, Sections 3.1–3.2):
- Eqs. (9)–(10) & Section 3.1: `oneWayWaveFlux`, `oneWayWaveIC`, `oneWayWaveBC`,
  `oneWayWaveExact`, `isConservationIBVP_oneWayWaveExact`, `oneWayWaveExact_integralConservation`,
  `oneWayWaveExact_traveling_left`.
- Eqs. (11)–(14): `eulerPressure`, `eulerStateFromPrim`, `eulerFlux1D`,
  `eulerFlux1D_eq_tauCeti`, `eulerPressureOfCons_eulerStateFromPrim`.
- Eq. (15): `sodDensity₀`, `sodDensity₀_def`, `sodDensity₀_of_lt`, `sodDensity₀_of_le`,
  `sodVelocity₀`, `sodVelocity₀_def`, `sodVelocity₀_apply`, `sodPressure₀`, `sodPressure₀_def`,
  `sodPressure₀_of_lt`, `sodPressure₀_of_le`, `sodCons₀`, `sodCons₀_mem_eulerAdmissibleSet`.

## Formalization Notes

None in Section 3 (see `README.md#formalization-notes` for Sections 2.1 and 2.3).
-/

public section

namespace Papers.arxiv_2104_09625

open MeasureTheory Set
open scoped BigOperators Topology

/-! ### 1. One-Way Wave Equation (Section 3.1, Eqs. (9)–(10)) -/

section OneWayWave

/-- Scalar flux $F(u) = -u$ for the one-way wave equation $\partial_t u - \partial_x u = 0$
(Eq. (9)), lifted to `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
noncomputable def oneWayWaveFlux (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  -v

lemma oneWayWaveFlux_def (v : EuclideanSpace ℝ (Fin 1)) : oneWayWaveFlux v = -v := rfl

@[simp, grind =]
lemma oneWayWaveFlux_apply (v : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    oneWayWaveFlux v i = -v i := rfl

/-- Initial condition $u_0(x) = 0$ for the one-way wave equation. -/
@[expose] noncomputable def oneWayWaveIC (_x : ℝ) : EuclideanSpace ℝ (Fin 1) := 0

lemma oneWayWaveIC_def (x : ℝ) : oneWayWaveIC x = 0 := rfl

@[simp, grind =]
lemma oneWayWaveIC_eq_zero (x : ℝ) : oneWayWaveIC x = 0 := rfl

lemma oneWayWaveIC_apply (x : ℝ) (i : Fin 1) : oneWayWaveIC x i = 0 := rfl

/-- Scalar Dirichlet inflow datum $g(t) = \sin(\pi t)^2$ for $t \le 1$ and $0$ for $t > 1$
(Eq. (10)). -/
@[expose] noncomputable def oneWayWaveBCReal (t : ℝ) : ℝ :=
  if t ≤ 1 then Real.sin (Real.pi * t) ^ 2 else 0

lemma oneWayWaveBCReal_def (t : ℝ) :
    oneWayWaveBCReal t = if t ≤ 1 then Real.sin (Real.pi * t) ^ 2 else 0 := rfl

@[simp, grind =]
lemma oneWayWaveBCReal_of_le_one {t : ℝ} (ht : t ≤ 1) :
    oneWayWaveBCReal t = Real.sin (Real.pi * t) ^ 2 := by
  simp [oneWayWaveBCReal_def, ht]

@[simp, grind =]
lemma oneWayWaveBCReal_of_one_lt {t : ℝ} (ht : 1 < t) :
    oneWayWaveBCReal t = 0 := by
  simp [oneWayWaveBCReal_def, not_le.mpr ht]

/-- Vector Dirichlet boundary datum $u_B(x, t)$ on `EuclideanSpace ℝ (Fin 1)` (Eq. (10)). -/
@[expose] noncomputable def oneWayWaveBC (_x t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ oneWayWaveBCReal t)

lemma oneWayWaveBC_def (x t : ℝ) :
    oneWayWaveBC x t = WithLp.toLp 2 (fun _ : Fin 1 ↦ oneWayWaveBCReal t) := rfl

@[simp, grind =]
lemma oneWayWaveBC_apply (x t : ℝ) (i : Fin 1) :
    oneWayWaveBC x t i = oneWayWaveBCReal t := rfl

/-- Exact solution of the one-way wave IBVP (Eqs. (9)–(10)) using
`TauCeti.PDE.linearTransportSol 0 1 (-1)`: for $x \le 1 - t$ it is $0$, and for $1 - t < x$ it
equals `oneWayWaveBCReal (t + x - 1)`. -/
@[expose] noncomputable def oneWayWaveExact (x t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦
    TauCeti.PDE.linearTransportSol 0 1 (-1) (fun _ ↦ 0) oneWayWaveBCReal (t, x))

lemma oneWayWaveExact_def (x t : ℝ) :
    oneWayWaveExact x t = WithLp.toLp 2 (fun _ : Fin 1 ↦
      TauCeti.PDE.linearTransportSol 0 1 (-1) (fun _ ↦ 0) oneWayWaveBCReal (t, x)) := rfl

@[simp, grind =]
lemma oneWayWaveExact_apply (x t : ℝ) :
    oneWayWaveExact x t 0 =
      TauCeti.PDE.linearTransportSol 0 1 (-1) (fun _ ↦ 0) oneWayWaveBCReal (t, x) := rfl

/-- Explicit piecewise formula for `oneWayWaveExact x t 0`: `0` for `x ≤ 1 - t`, and
`oneWayWaveBCReal (t + x - 1)` for `1 - t < x`. -/
theorem oneWayWaveExact_coord_eq (x t : ℝ) :
    oneWayWaveExact x t 0 = if x ≤ 1 - t then 0 else oneWayWaveBCReal (t + x - 1) := by
  rw [oneWayWaveExact_apply]
  by_cases hx : x ≤ 1 - t
  · have hle : x ≤ 1 + (-1 : ℝ) * t := by linarith
    rw [TauCeti.PDE.linearTransportSol_init_neg (by norm_num : (-1 : ℝ) < 0) hle]
    simp [hx]
  · have hlt : 1 + (-1 : ℝ) * t < x := by linarith
    rw [TauCeti.PDE.linearTransportSol_inflow_neg (by norm_num : (-1 : ℝ) < 0) hlt]
    simp only [hx, ↓reduceIte]
    congr 1
    ring

/-- Leftward wave propagation: shifting space by `-c` and time by `+c` preserves `oneWayWaveExact`
for all points where `x ≤ 1` and `t ≥ 0` (explicitly: `(x - c, t + c)` matches `(x, t)` whenever
`0 ≤ t + x - 1` or `x ≤ 1 - t`). -/
theorem oneWayWaveExact_traveling_left {x t c : ℝ} :
    oneWayWaveExact (x - c) (t + c) = oneWayWaveExact x t := by
  ext i
  rw [Fin.eq_zero i, oneWayWaveExact_coord_eq, oneWayWaveExact_coord_eq]
  have heq : (x - c ≤ 1 - (t + c)) ↔ (x ≤ 1 - t) := by
    constructor <;> intro h <;> linarith
  by_cases hx : x ≤ 1 - t
  · simp [hx, heq.mpr hx]
  · simp only [hx, heq, ↓reduceIte]
    congr 1
    ring

/-- Helper: `oneWayWaveBCReal` agrees with `fun t ↦ Real.sin (π * t) ^ 2` for `t < 1`. -/
private lemma hasDerivAt_oneWayWaveBCReal_of_lt_one {s : ℝ} (hs1 : s < 1) :
    HasDerivAt oneWayWaveBCReal
      (2 * Real.sin (Real.pi * s) * (Real.pi * Real.cos (Real.pi * s))) s := by
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r) ^ 2)
      (2 * Real.sin (Real.pi * s) * (Real.pi * Real.cos (Real.pi * s))) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r))
        (Real.cos (Real.pi * s) * Real.pi) s :=
      (Real.hasDerivAt_sin (Real.pi * s)).comp s h1
    exact (h2.pow 2).congr_deriv (by ring)
  have hev : (fun r : ℝ ↦ Real.sin (Real.pi * r) ^ 2) =ᶠ[𝓝 s] oneWayWaveBCReal := by
    filter_upwards [isOpen_Iio.mem_nhds hs1] with r hr
    simp [oneWayWaveBCReal, le_of_lt hr]
  exact hsin.congr_of_eventuallyEq hev.symm

/-- Global $C^1$ differentiability of the piecewise inflow profile
`φ s = if s ≤ 0 then 0 else oneWayWaveBCReal s` across all `τ : ℝ` (including `τ = 0` and
`τ = 1`, since `sin(π τ)^2` vanishes to second order at both endpoints). -/
private lemma hasDerivAt_waveProfile (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if s ≤ 0 then 0 else oneWayWaveBCReal s)
      (if τ ≤ 0 then 0 else
        if τ ≤ 1 then 2 * Real.sin (Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ))
        else 0) τ := by
  let φ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else oneWayWaveBCReal s
  let φ' : ℝ → ℝ := fun s ↦
    if s ≤ 0 then 0 else
      if s ≤ 1 then 2 * Real.sin (Real.pi * s) * (Real.pi * Real.cos (Real.pi * s)) else 0
  rcases lt_trichotomy τ 0 with hlt0 | rfl | hgt0
  · have hev : φ =ᶠ[𝓝 τ] fun _ ↦ 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt0] with r hr
      simp [φ, hr.le]
    simpa [φ', hlt0.le] using (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [le_rfl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 : φ 0 = 0 := by simp [φ]
    have hbd : ∀ᶠ y in 𝓝[≠] (0 : ℝ), ‖slope φ 0 y‖ ≤ |y| * Real.pi ^ 2 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with y hy1
      rw [slope_def_field, h0, sub_zero, sub_zero, Real.norm_eq_abs, abs_div]
      by_cases hy0 : y ≤ 0
      · simp only [φ, hy0, ↓reduceIte, abs_zero, zero_div]
        positivity
      · have hy_pos : 0 < y := lt_of_not_ge hy0
        have hsin_le : |Real.sin (Real.pi * y)| ≤ Real.pi * y := by
          have h1 : |Real.sin (Real.pi * y)| ≤ |Real.pi * y| := Real.abs_sin_le_abs
          rwa [abs_of_nonneg (mul_nonneg Real.pi_pos.le hy_pos.le)] at h1
        have hφy : φ y = Real.sin (Real.pi * y) ^ 2 := by
          simp [φ, oneWayWaveBCReal, hy0, hy1.le]
        rw [hφy, abs_pow, abs_of_pos hy_pos, div_eq_mul_inv, mul_comm]
        calc
          y⁻¹ * |Real.sin (Real.pi * y)| ^ 2
              ≤ y⁻¹ * (Real.pi * y) ^ 2 := by gcongr
          _ = y * Real.pi ^ 2 := by field_simp [hy_pos.ne']
    have hzero : Filter.Tendsto (fun y : ℝ ↦ |y| * Real.pi ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h : Continuous fun y : ℝ ↦ |y| * Real.pi ^ 2 :=
        continuous_abs.mul continuous_const
      have ht0 := h.continuousAt.tendsto (x := (0 : ℝ))
      simp only [abs_zero, zero_mul] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbd hzero
  · rcases lt_trichotomy τ 1 with hlt1 | rfl | hgt1
    · simp only [not_le.mpr hgt0, hlt1.le, ↓reduceIte]
      have hd := hasDerivAt_oneWayWaveBCReal_of_lt_one hlt1
      have hev : φ =ᶠ[𝓝 τ] oneWayWaveBCReal := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt0] with r hr
        simp [φ, not_le.mpr hr]
      exact hd.congr_of_eventuallyEq hev
    · simp only [not_le.mpr (by norm_num : (0 : ℝ) < 1), le_rfl, ↓reduceIte]
      have hderiv_val : 2 * Real.sin (Real.pi * 1) * (Real.pi * Real.cos (Real.pi * 1)) = 0 := by
        simp [Real.sin_pi]
      rw [hderiv_val, hasDerivAt_iff_tendsto_slope]
      have h1 : φ 1 = 0 := by simp [φ, oneWayWaveBCReal, Real.sin_pi]
      have hbd : ∀ᶠ y in 𝓝[≠] (1 : ℝ), ‖slope φ 1 y‖ ≤ |y - 1| * Real.pi ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))]
          with y hy0
        rw [slope_def_field, h1, sub_zero, Real.norm_eq_abs, abs_div]
        by_cases hy1 : y ≤ 1
        · have hsin_eq : Real.sin (Real.pi * y) = Real.sin (Real.pi * (1 - y)) := by
            rw [mul_sub, mul_one, Real.sin_pi_sub]
          have hsin_le : |Real.sin (Real.pi * y)| ≤ Real.pi * |y - 1| := by
            rw [hsin_eq]
            calc
              |Real.sin (Real.pi * (1 - y))| ≤ |Real.pi * (1 - y)| := Real.abs_sin_le_abs
              _ = Real.pi * |1 - y| := by
                rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
              _ = Real.pi * |y - 1| := by rw [abs_sub_comm]
          have hφy : φ y = Real.sin (Real.pi * y) ^ 2 := by
            simp [φ, oneWayWaveBCReal, not_le.mpr hy0, hy1]
          rw [hφy, abs_pow, div_eq_inv_mul]
          by_cases hy_eq : y = 1
          · subst hy_eq; simp
          · have hne : |y - 1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hy_eq)
            calc
              |y - 1|⁻¹ * |Real.sin (Real.pi * y)| ^ 2
                  ≤ |y - 1|⁻¹ * (Real.pi * |y - 1|) ^ 2 := by gcongr
              _ = |y - 1| * Real.pi ^ 2 := by field_simp [hne]
        · simp only [φ, oneWayWaveBCReal, not_le.mpr hy0, hy1, ↓reduceIte, abs_zero, zero_div]
          positivity
      have hzero : Filter.Tendsto (fun y : ℝ ↦ |y - 1| * Real.pi ^ 2) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
        have h : Continuous fun y : ℝ ↦ |y - 1| * Real.pi ^ 2 :=
          (continuous_abs.comp (continuous_id.sub continuous_const)).mul continuous_const
        have ht1 := h.continuousAt.tendsto (x := (1 : ℝ))
        simp only [sub_self, abs_zero, zero_mul] at ht1
        exact ht1.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' hbd hzero
    · have hev : φ =ᶠ[𝓝 τ] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt1] with r hr
        have hr0 : ¬ (r ≤ 0) := by linarith [mem_Ioi.mp hr]
        have hr1 : ¬ (r ≤ 1) := not_le.mpr hr
        simp [φ, oneWayWaveBCReal, hr0, hr1]
      have h0 : ¬ (τ ≤ 0) := by linarith
      have h1 : ¬ (τ ≤ 1) := not_le.mpr hgt1
      simpa [φ', h0, h1] using (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev

/-- Helper: the derivative `φ'` of the piecewise inflow profile is continuous everywhere on `ℝ`. -/
private lemma continuous_waveProfileDeriv :
    Continuous fun s : ℝ ↦
      if s ≤ 0 then 0 else
        if s ≤ 1 then 2 * Real.sin (Real.pi * s) * (Real.pi * Real.cos (Real.pi * s)) else 0 := by
  let g : ℝ → ℝ := fun s ↦ 2 * Real.sin (Real.pi * s) * (Real.pi * Real.cos (Real.pi * s))
  let inner : ℝ → ℝ := fun s ↦ if s ≤ 1 then g s else 0
  have hg_cont : Continuous g := by fun_prop
  have hinner_cont : Continuous inner := by
    refine Continuous.if_le hg_cont continuous_const continuous_id continuous_const fun s hs ↦ ?_
    have hs1 : s = 1 := hs
    subst hs1
    simp [g, Real.sin_pi]
  refine Continuous.if_le continuous_const hinner_cont continuous_id continuous_const fun s hs ↦ ?_
  have hs0 : s = 0 := hs
  subst hs0
  simp

/-- Classical PDE, initial condition, and inflow boundary condition for `oneWayWaveExact` on
`[0, 1] × [0, 1]` (Eqs. (9)–(10)). -/
theorem isConservationIBVP_oneWayWaveExact :
    IsConservationIBVP oneWayWaveFlux (Icc 0 1) {1} (Icc 0 1)
      oneWayWaveIC oneWayWaveBC oneWayWaveExact := by
  refine ⟨?_, ?_, ?_⟩
  · have hflux : oneWayWaveFlux =
        fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -v 0) := by
      ext v i
      rw [Fin.eq_zero i]
      rfl
    rw [hflux, isConservationSystemSolution_fin_one_iff_tauCeti (fun r ↦ -r)]
    rw [TauCeti.PDE.isClassicalConservationSolution_iff]
    intro t _ x _
    let ψ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else oneWayWaveBCReal s
    let ψ' : ℝ → ℝ := fun s ↦
      if s ≤ 0 then 0 else
        if s ≤ 1 then 2 * Real.sin (Real.pi * s) * (Real.pi * Real.cos (Real.pi * s)) else 0
    have hψ : HasDerivAt ψ (ψ' (t + x - 1)) (t + x - 1) := hasDerivAt_waveProfile (t + x - 1)
    have hcoord_eq : ∀ y s : ℝ, oneWayWaveExact y s 0 = ψ (s + y - 1) := by
      intro y s
      rw [oneWayWaveExact_coord_eq]
      by_cases hy : y ≤ 1 - s
      · have hle : s + y - 1 ≤ 0 := by linarith
        simp [ψ, hy, hle]
      · have hgt : ¬ (s + y - 1 ≤ 0) := by linarith
        simp [ψ, hy, hgt]
    have ht_in : HasDerivAt (fun s : ℝ ↦ s + x - 1) 1 t :=
      ((hasDerivAt_id t).add_const x).sub_const 1
    have hx_in : HasDerivAt (fun y : ℝ ↦ t + y - 1) 1 x :=
      ((hasDerivAt_id x).const_add t).sub_const 1
    have hdt : HasDerivAt (fun s ↦ oneWayWaveExact x s 0) (ψ' (t + x - 1)) t := by
      have hc := HasDerivAt.comp t hψ ht_in
      refine (hc.congr_deriv (mul_one _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      exact hcoord_eq x s
    have hdx : HasDerivAt (fun y ↦ -oneWayWaveExact y t 0) (-ψ' (t + x - 1)) x := by
      have hc0 := HasDerivAt.comp x hψ hx_in
      have hc := hc0.neg.congr_deriv (by rw [mul_one])
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_def]
      congr 1
      exact hcoord_eq y t
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [hdt.deriv, hdx.deriv]
    ring
  · intro x hx
    ext i
    rw [Fin.eq_zero i, oneWayWaveExact_apply,
      TauCeti.PDE.linearTransportSol_time_zero hx]
    rfl
  · intro x hx t ht
    have hx1 : x = 1 := Set.mem_singleton_iff.mp hx
    subst hx1
    ext i
    rw [Fin.eq_zero i]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [oneWayWaveExact_apply,
        TauCeti.PDE.linearTransportSol_time_zero ⟨zero_le_one, le_rfl⟩]
      simp [oneWayWaveBC, oneWayWaveBCReal]
    · rw [oneWayWaveExact_apply,
        TauCeti.PDE.linearTransportSol_right_of_neg (by norm_num) ht_pos]
      rfl

/-- Exact integral conservation for `oneWayWaveExact` over any `[x₁, x₂] ⊆ [0, 1]` and
`0 ≤ t₁ < t₂ ≤ 1`. -/
theorem oneWayWaveExact_integralConservation {x₁ x₂ t₁ t₂ : ℝ}
    (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (ht₂ : t₂ ≤ 1) :
    integralConservationResidual oneWayWaveFlux oneWayWaveExact x₁ x₂ t₁ t₂ = 0 := by
  have hsub : Icc t₁ t₂ ⊆ Icc 0 1 := fun s hs ↦ ⟨ht₁.trans hs.1, hs.2.trans ht₂⟩
  have hsol : IsConservationSystemSolution oneWayWaveFlux (Icc 0 1) (Icc t₁ t₂) oneWayWaveExact :=
    isConservationIBVP_oneWayWaveExact.pde.mono Subset.rfl hsub
  let ψ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else oneWayWaveBCReal s
  let ψ' : ℝ → ℝ := fun s ↦
    if s ≤ 0 then 0 else
      if s ≤ 1 then 2 * Real.sin (Real.pi * s) * (Real.pi * Real.cos (Real.pi * s)) else 0
  let toE : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have htoE_cont : Continuous toE :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hcoord_eq : ∀ y s : ℝ, oneWayWaveExact y s 0 = ψ (s + y - 1) := by
    intro y s
    rw [oneWayWaveExact_coord_eq]
    by_cases hy : y ≤ 1 - s
    · simp [ψ, hy, show s + y - 1 ≤ 0 by linarith]
    · simp [ψ, hy, show ¬ (s + y - 1 ≤ 0) by linarith]
  have hψ_cont : Continuous ψ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_waveProfile s).continuousAt
  have hψ'_cont : Continuous ψ' := continuous_waveProfileDeriv
  have hu_eq : (fun p : ℝ × ℝ ↦ oneWayWaveExact p.2 p.1) =
      fun p : ℝ × ℝ ↦ toE (ψ (p.1 + p.2 - 1)) := by
    ext p i
    rw [Fin.eq_zero i, hcoord_eq]
  have harg_cont : Continuous fun p : ℝ × ℝ ↦ p.1 + p.2 - 1 :=
    (continuous_fst.add continuous_snd).sub continuous_const
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ oneWayWaveExact p.2 p.1)
      (Icc t₁ t₂ ×ˢ Icc 0 1) := by
    rw [hu_eq]
    exact (htoE_cont.comp (hψ_cont.comp harg_cont)).continuousOn
  have hFu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ oneWayWaveFlux (oneWayWaveExact p.2 p.1))
      (Icc t₁ t₂ ×ˢ Icc 0 1) :=
    continuous_neg.comp_continuousOn hu_cont
  have hut_eq : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ oneWayWaveExact p.2 τ) p.1) =
      fun p : ℝ × ℝ ↦ toE (ψ' (p.1 + p.2 - 1)) := by
    ext p i
    let toECLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.toSpanSingleton ℝ (toE 1)
    have htoECLM : ∀ r : ℝ, toE r = toECLM r := fun r ↦ by
      ext j
      simp [toECLM, toE]
    have htoE_fderiv : ∀ r : ℝ, HasFDerivAt toE toECLM r := fun r ↦
      toECLM.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall htoECLM)
    have ht_in : HasDerivAt (fun s : ℝ ↦ s + p.2 - 1) 1 p.1 :=
      ((hasDerivAt_id p.1).add_const p.2).sub_const 1
    have hscalar : HasDerivAt (fun s : ℝ ↦ ψ (s + p.2 - 1)) (ψ' (p.1 + p.2 - 1)) p.1 := by
      have hc := HasDerivAt.comp p.1 (hasDerivAt_waveProfile (p.1 + p.2 - 1)) ht_in
      exact hc.congr_deriv (mul_one _)
    have hvec : HasDerivAt (fun τ ↦ oneWayWaveExact p.2 τ)
        (toE (ψ' (p.1 + p.2 - 1))) p.1 := by
      have hfun : (fun τ ↦ oneWayWaveExact p.2 τ) = fun τ ↦ toE (ψ (τ + p.2 - 1)) := by
        ext τ j
        rw [Fin.eq_zero j, hcoord_eq]
      rw [hfun]
      have hc := (htoE_fderiv (ψ (p.1 + p.2 - 1))).comp_hasDerivAt p.1 hscalar
      have heq_deriv : toECLM (ψ' (p.1 + p.2 - 1)) = toE (ψ' (p.1 + p.2 - 1)) :=
        (htoECLM _).symm
      rw [← heq_deriv]
      exact hc
    rw [hvec.deriv]
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ oneWayWaveExact p.2 τ) p.1)
      (Icc t₁ t₂ ×ˢ Icc 0 1) := by
    rw [hut_eq]
    exact (htoE_cont.comp (hψ'_cont.comp harg_cont)).continuousOn
  exact integralConservationLaw_of_isConservationSystemSolution ht hx₁ hx₂ hu_cont hFu_cont
    hut_cont hsol

end OneWayWave

/-! ### 2. 1D Compressible Euler Equations & Sod Shock Tube (Sections 3.2–3.3, Eqs. (11)–(15)) -/

section CompressibleEuler

/-- Equation of state $p = \rho T$ (Eq. (13)). -/
@[expose] def eulerPressure (ρ T : ℝ) : ℝ := ρ * T

lemma eulerPressure_def (ρ T : ℝ) : eulerPressure ρ T = ρ * T := rfl

@[simp, grind =]
lemma eulerPressure_apply (ρ T : ℝ) : eulerPressure ρ T = ρ * T := rfl

/-- Map primitive Euler variables `(ρ, u, T)` to conservative variables
$(\rho, \rho u, \frac{1}{2}\rho u^2 + \rho T)$ (Eqs. (12)–(14)) in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def eulerStateFromPrim (ρ u T : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ρ, ρ * u, (1 / 2 : ℝ) * ρ * u ^ 2 + ρ * T]

lemma eulerStateFromPrim_def (ρ u T : ℝ) :
    eulerStateFromPrim ρ u T =
      WithLp.toLp 2 ![ρ, ρ * u, (1 / 2 : ℝ) * ρ * u ^ 2 + ρ * T] := rfl

@[simp, grind =]
lemma eulerStateFromPrim_zero (ρ u T : ℝ) : eulerStateFromPrim ρ u T 0 = ρ := rfl

@[simp, grind =]
lemma eulerStateFromPrim_one (ρ u T : ℝ) : eulerStateFromPrim ρ u T 1 = ρ * u := rfl

@[simp, grind =]
lemma eulerStateFromPrim_two (ρ u T : ℝ) :
    eulerStateFromPrim ρ u T 2 = (1 / 2 : ℝ) * ρ * u ^ 2 + ρ * T := rfl

/-- 1D Euler conservative flux $F(\rho, m, E) = (m, m^2/\rho + p, (E + p) m / \rho)$ with
polytropic `γ = 2` pressure $p = E - \frac{1}{2} m^2 / \rho$ (Eqs. (12)–(14)). -/
@[expose] noncomputable def eulerFlux1D (U : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := U 0
  let m := U 1
  let E := U 2
  let p := E - (1 / 2 : ℝ) * m ^ 2 / ρ
  WithLp.toLp 2 ![m, m ^ 2 / ρ + p, (E + p) * m / ρ]

lemma eulerFlux1D_def (U : EuclideanSpace ℝ (Fin 3)) :
    eulerFlux1D U =
      let ρ := U 0
      let m := U 1
      let E := U 2
      let p := E - (1 / 2 : ℝ) * m ^ 2 / ρ
      WithLp.toLp 2 ![m, m ^ 2 / ρ + p, (E + p) * m / ρ] := rfl

@[simp, grind =]
lemma eulerFlux1D_zero (U : EuclideanSpace ℝ (Fin 3)) : eulerFlux1D U 0 = U 1 := rfl

@[simp, grind =]
lemma eulerFlux1D_one (U : EuclideanSpace ℝ (Fin 3)) :
    eulerFlux1D U 1 = U 1 ^ 2 / U 0 + (U 2 - (1 / 2 : ℝ) * U 1 ^ 2 / U 0) := rfl

@[simp, grind =]
lemma eulerFlux1D_two (U : EuclideanSpace ℝ (Fin 3)) :
    eulerFlux1D U 2 = (U 2 + (U 2 - (1 / 2 : ℝ) * U 1 ^ 2 / U 0)) * U 1 / U 0 := rfl

/-- Bridge between `Fin 3` vectors and `CompressibleEuler`'s conservative-state triple
`ℝ × EuclideanSpace ℝ (Fin 1) × ℝ`. -/
@[expose] def eulerVecToCons (U : EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (U 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ U 1), U 2)

lemma eulerVecToCons_def (U : EuclideanSpace ℝ (Fin 3)) :
    eulerVecToCons U = (U 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ U 1), U 2) := rfl

@[simp, grind =]
lemma eulerVecToCons_fst (U : EuclideanSpace ℝ (Fin 3)) : (eulerVecToCons U).1 = U 0 := rfl

@[simp, grind =]
lemma eulerVecToCons_momentum (U : EuclideanSpace ℝ (Fin 3)) (i : Fin 1) :
    (eulerVecToCons U).2.1 i = U 1 := rfl

@[simp, grind =]
lemma eulerVecToCons_energy (U : EuclideanSpace ℝ (Fin 3)) : (eulerVecToCons U).2.2 = U 2 := rfl

/-- Inverse bridge from `CompressibleEuler`'s conservative-state triple to
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def consToEulerVec (W : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![W.1, W.2.1 0, W.2.2]

lemma consToEulerVec_def (W : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEulerVec W = WithLp.toLp 2 ![W.1, W.2.1 0, W.2.2] := rfl

@[simp, grind =]
lemma consToEulerVec_zero (W : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEulerVec W 0 = W.1 := rfl

@[simp, grind =]
lemma consToEulerVec_one (W : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEulerVec W 1 = W.2.1 0 := rfl

@[simp, grind =]
lemma consToEulerVec_two (W : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEulerVec W 2 = W.2.2 := rfl

@[simp, grind =]
lemma eulerVecToCons_consToEulerVec (W : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    eulerVecToCons (consToEulerVec W) = W := by
  rcases W with ⟨ρ, m, E⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext i
  rw [Fin.eq_zero i]
  rfl

@[simp, grind =]
lemma consToEulerVec_eulerVecToCons (U : EuclideanSpace ℝ (Fin 3)) :
    consToEulerVec (eulerVecToCons U) = U := by
  ext i
  fin_cases i <;> rfl

/-- Exact agreement between `eulerFlux1D` and `CompressibleEuler.eulerFlux 2 0` via
`eulerVecToCons`. -/
theorem eulerFlux1D_eq_tauCeti (U : EuclideanSpace ℝ (Fin 3)) :
    eulerVecToCons (eulerFlux1D U) =
      CompressibleEuler.eulerFlux (d := 1) 2 0 (eulerVecToCons U) := by
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ U 1)‖ ^ 2 = (U 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  have hp : CompressibleEuler.eulerPressureOfCons (d := 1) 2 (eulerVecToCons U) =
      U 2 - (1 / 2 : ℝ) * (U 1) ^ 2 / U 0 := by
    rw [CompressibleEuler.eulerPressureOfCons_def, eulerVecToCons]
    dsimp only
    rw [hnorm]
    ring
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i
    rw [Fin.eq_zero i]
    rw [eulerVecToCons, eulerFlux1D, CompressibleEuler.eulerFlux_momentum]
    dsimp only
    rw [hp, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, PiLp.toLp_apply, PiLp.toLp_apply]
    simp only [↓reduceIte]
    change (U 1 ^ 2 / U 0 + (U 2 - 1 / 2 * U 1 ^ 2 / U 0)) =
      U 1 / U 0 * U 1 + (U 2 - 1 / 2 * U 1 ^ 2 / U 0) * 1
    ring
  · rw [eulerVecToCons, eulerFlux1D, CompressibleEuler.eulerFlux_energy]
    dsimp only
    rw [hp, PiLp.toLp_apply, PiLp.toLp_apply]
    change (U 2 + (U 2 - 1 / 2 * U 1 ^ 2 / U 0)) * U 1 / U 0 =
      (U 2 + (U 2 - 1 / 2 * U 1 ^ 2 / U 0)) * (U 1 / U 0)
    ring

/-- On `eulerStateFromPrim ρ u T` (with `ρ ≠ 0`), `CompressibleEuler.eulerPressureOfCons 2`
recovers `eulerPressure ρ T = ρ * T`. -/
theorem eulerPressureOfCons_eulerStateFromPrim {ρ u T : ℝ} (hρ : ρ ≠ 0) :
    CompressibleEuler.eulerPressureOfCons 2 (eulerVecToCons (eulerStateFromPrim ρ u T)) =
      eulerPressure ρ T := by
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ ρ * u)‖ ^ 2 = (ρ * u) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  rw [CompressibleEuler.eulerPressureOfCons_def, eulerVecToCons, eulerStateFromPrim]
  dsimp only
  change (2 - 1) * (((1 / 2 : ℝ) * ρ * u ^ 2 + ρ * T) -
      ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ ρ * u)‖ ^ 2 / (2 * ρ)) =
    eulerPressure ρ T
  rw [hnorm]
  simp only [eulerPressure]
  field_simp [hρ]
  ring

/-- Sod shock tube initial density `ρ₀(x)`: `8` on `[0, 0.5)`, `1` on `[0.5, 1]` (Eq. (15)). -/
@[expose] noncomputable def sodDensity₀ (x : ℝ) : ℝ := if x < 0.5 then 8 else 1

lemma sodDensity₀_def (x : ℝ) : sodDensity₀ x = if x < 0.5 then 8 else 1 := rfl

@[simp, grind =]
lemma sodDensity₀_of_lt {x : ℝ} (hx : x < 0.5) : sodDensity₀ x = 8 := by
  simp [sodDensity₀_def, hx]

@[simp, grind =]
lemma sodDensity₀_of_le {x : ℝ} (hx : 0.5 ≤ x) : sodDensity₀ x = 1 := by
  simp [sodDensity₀_def, not_lt.mpr hx]

/-- Sod shock tube initial velocity `u₀(x) = 0` (Eq. (15)). -/
@[expose] def sodVelocity₀ (_x : ℝ) : ℝ := 0

lemma sodVelocity₀_def (x : ℝ) : sodVelocity₀ x = 0 := rfl

@[simp, grind =]
lemma sodVelocity₀_apply (x : ℝ) : sodVelocity₀ x = 0 := rfl

/-- Sod shock tube initial pressure `p₀(x)`: `8` on `[0, 0.5)`, `1` on `[0.5, 1]` (Eq. (15)). -/
@[expose] noncomputable def sodPressure₀ (x : ℝ) : ℝ := if x < 0.5 then 8 else 1

lemma sodPressure₀_def (x : ℝ) : sodPressure₀ x = if x < 0.5 then 8 else 1 := rfl

@[simp, grind =]
lemma sodPressure₀_of_lt {x : ℝ} (hx : x < 0.5) : sodPressure₀ x = 8 := by
  simp [sodPressure₀_def, hx]

@[simp, grind =]
lemma sodPressure₀_of_le {x : ℝ} (hx : 0.5 ≤ x) : sodPressure₀ x = 1 := by
  simp [sodPressure₀_def, not_lt.mpr hx]

/-- Sod shock tube initial conservative state `(ρ₀(x), 0, p₀(x))` on `[0, 1]` (Eq. (15)). -/
@[expose] noncomputable def sodCons₀ (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  eulerStateFromPrim (sodDensity₀ x) (sodVelocity₀ x) (sodPressure₀ x / sodDensity₀ x)

lemma sodCons₀_def (x : ℝ) :
    sodCons₀ x =
      eulerStateFromPrim (sodDensity₀ x) (sodVelocity₀ x) (sodPressure₀ x / sodDensity₀ x) := rfl

@[simp, grind =]
lemma sodCons₀_zero (x : ℝ) : sodCons₀ x 0 = sodDensity₀ x := rfl

@[simp, grind =]
lemma sodCons₀_one (x : ℝ) : sodCons₀ x 1 = 0 := by
  change sodDensity₀ x * sodVelocity₀ x = 0
  simp

@[simp, grind =]
lemma sodCons₀_two (x : ℝ) : sodCons₀ x 2 = sodPressure₀ x := by
  change (1 / 2 : ℝ) * sodDensity₀ x * sodVelocity₀ x ^ 2 +
      sodDensity₀ x * (sodPressure₀ x / sodDensity₀ x) = sodPressure₀ x
  by_cases hx : x < 0.5
  · simp [hx]
  · simp [not_lt.mp hx]

/-- Every Sod initial state `sodCons₀ x` lies in `CompressibleEuler.eulerAdmissibleSet 1`. -/
theorem sodCons₀_mem_eulerAdmissibleSet (x : ℝ) :
    eulerVecToCons (sodCons₀ x) ∈ CompressibleEuler.eulerAdmissibleSet 1 := by
  have hnorm0 :
      ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 0 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
  by_cases hx : x < 0.5
  · simp only [sodCons₀, sodDensity₀, sodVelocity₀, sodPressure₀, hx, ↓reduceIte,
      eulerStateFromPrim, eulerVecToCons, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, mul_zero]
    rw [hnorm0]
    norm_num
  · simp only [sodCons₀, sodDensity₀, sodVelocity₀, sodPressure₀, hx, ↓reduceIte,
      eulerStateFromPrim, eulerVecToCons, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, mul_zero]
    rw [hnorm0]
    norm_num

/-- Positive density profile `2 + (1/2) sin(x - t)` for `eulerSmoothWave`. -/
@[expose] noncomputable def eulerSmoothRho (x t : ℝ) : ℝ :=
  2 + (1 / 2 : ℝ) * Real.sin (x - t)

lemma eulerSmoothRho_def (x t : ℝ) :
    eulerSmoothRho x t = 2 + (1 / 2 : ℝ) * Real.sin (x - t) := rfl

@[simp, grind =]
lemma eulerSmoothRho_apply (x t : ℝ) :
    eulerSmoothRho x t = 2 + (1 / 2 : ℝ) * Real.sin (x - t) := rfl

lemma eulerSmoothRho_pos (x t : ℝ) : 0 < eulerSmoothRho x t := by
  have hsin : -1 ≤ Real.sin (x - t) := Real.neg_one_le_sin _
  dsimp [eulerSmoothRho]
  linarith

/-- Smooth non-vacuum classical 1D Euler solution witness: the traveling density wave
`ρ(x, t) = 2 + (1 / 2) sin (x - t)`, `u = 1`, `p = 3` in conservative variables
`(ρ, ρ, (1/2) ρ + 3)`, which is non-constant in both `x` and `t`, strictly admissible everywhere,
and solves `∂ₜ U + ∂ₓ F(U) = 0` classically. -/
@[expose] noncomputable def eulerSmoothWave (x t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let ρ : ℝ := eulerSmoothRho x t
  eulerStateFromPrim ρ 1 (3 / ρ)

lemma eulerSmoothWave_def (x t : ℝ) :
    eulerSmoothWave x t =
      eulerStateFromPrim (eulerSmoothRho x t) 1 (3 / eulerSmoothRho x t) := rfl

@[simp, grind =]
lemma eulerSmoothWave_zero (x t : ℝ) : eulerSmoothWave x t 0 = eulerSmoothRho x t := rfl

@[simp, grind =]
lemma eulerSmoothWave_one (x t : ℝ) : eulerSmoothWave x t 1 = eulerSmoothRho x t := by
  change eulerSmoothRho x t * 1 = eulerSmoothRho x t
  ring

@[simp, grind =]
lemma eulerSmoothWave_two (x t : ℝ) :
    eulerSmoothWave x t 2 = (1 / 2 : ℝ) * eulerSmoothRho x t + 3 := by
  have hne : eulerSmoothRho x t ≠ 0 := (eulerSmoothRho_pos x t).ne'
  change (1 / 2 : ℝ) * eulerSmoothRho x t * 1 ^ 2 +
      eulerSmoothRho x t * (3 / eulerSmoothRho x t) = (1 / 2 : ℝ) * eulerSmoothRho x t + 3
  rw [one_pow, mul_one, mul_div_cancel₀ _ hne]

lemma eulerSmoothWave_vec_eq (x t : ℝ) :
    eulerSmoothWave x t =
      WithLp.toLp 2 ![eulerSmoothRho x t, eulerSmoothRho x t,
        (1 / 2 : ℝ) * eulerSmoothRho x t + 3] := by
  ext i
  fin_cases i
  · exact eulerSmoothWave_zero x t
  · exact eulerSmoothWave_one x t
  · exact eulerSmoothWave_two x t

/-- `eulerSmoothWave` is everywhere strictly admissible (`∈ eulerAdmissibleSet 1`). -/
theorem eulerSmoothWave_mem_eulerAdmissibleSet (x t : ℝ) :
    eulerVecToCons (eulerSmoothWave x t) ∈ CompressibleEuler.eulerAdmissibleSet 1 := by
  have hsin : -1 ≤ Real.sin (x - t) := Real.neg_one_le_sin _
  have hρ : 0 < 2 + (1 / 2 : ℝ) * Real.sin (x - t) := by linarith
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 + (1 / 2 : ℝ) * Real.sin (x - t))‖ ^ 2 =
      (2 + (1 / 2 : ℝ) * Real.sin (x - t)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, eulerVecToCons, eulerSmoothWave,
    eulerSmoothRho, eulerStateFromPrim]
  dsimp only
  simp only [Matrix.cons_val_zero, mul_one]
  refine ⟨hρ, ?_⟩
  change 0 < (1 / 2 : ℝ) * (2 + (1 / 2 : ℝ) * Real.sin (x - t)) * 1 ^ 2 +
      (2 + (1 / 2 : ℝ) * Real.sin (x - t)) * (3 / (2 + (1 / 2 : ℝ) * Real.sin (x - t))) -
      ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 + (1 / 2 : ℝ) * Real.sin (x - t))‖ ^ 2 /
        (2 * (2 + (1 / 2 : ℝ) * Real.sin (x - t)))
  rw [one_pow, mul_one, hnorm, mul_div_cancel₀ _ hρ.ne']
  have heq : (1 / 2 : ℝ) * (2 + (1 / 2 : ℝ) * Real.sin (x - t)) + 3 -
      (2 + (1 / 2 : ℝ) * Real.sin (x - t)) ^ 2 /
        (2 * (2 + (1 / 2 : ℝ) * Real.sin (x - t))) = 3 := by
    field_simp [hρ.ne']
    ring
  linarith

lemma eulerFlux1D_eulerSmoothWave_eq (x t : ℝ) :
    eulerFlux1D (eulerSmoothWave x t) =
      WithLp.toLp 2 ![eulerSmoothRho x t, eulerSmoothRho x t + 3,
        (1 / 2 : ℝ) * eulerSmoothRho x t + 6] := by
  rw [eulerSmoothWave_vec_eq]
  have hne : eulerSmoothRho x t ≠ 0 := (eulerSmoothRho_pos x t).ne'
  ext i
  fin_cases i
  · rfl
  · change (eulerSmoothRho x t ^ 2 / eulerSmoothRho x t +
        (((1 / 2 : ℝ) * eulerSmoothRho x t + 3) -
          (1 / 2 : ℝ) * eulerSmoothRho x t ^ 2 / eulerSmoothRho x t)) =
      eulerSmoothRho x t + 3
    field_simp [hne]
    ring
  · change ((((1 / 2 : ℝ) * eulerSmoothRho x t + 3) +
        (((1 / 2 : ℝ) * eulerSmoothRho x t + 3) -
          (1 / 2 : ℝ) * eulerSmoothRho x t ^ 2 / eulerSmoothRho x t)) *
        eulerSmoothRho x t / eulerSmoothRho x t) =
      (1 / 2 : ℝ) * eulerSmoothRho x t + 6
    field_simp [hne]
    ring

private lemma hasDerivAt_eulerSmoothRho_time (x t : ℝ) :
    HasDerivAt (fun τ ↦ eulerSmoothRho x τ) (-(1 / 2 : ℝ) * Real.cos (x - t)) t := by
  have hin : HasDerivAt (fun τ : ℝ ↦ x - τ) (-1) t :=
    (hasDerivAt_id t).const_sub x
  have hsin : HasDerivAt (fun τ ↦ Real.sin (x - τ)) (Real.cos (x - t) * (-1)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_sin (x - t)) hin
  have hsum := (hasDerivAt_const t (2 : ℝ)).add (hsin.const_mul (1 / 2 : ℝ))
  refine hsum.congr_deriv ?_
  ring

private lemma hasDerivAt_eulerSmoothRho_space (x t : ℝ) :
    HasDerivAt (fun y ↦ eulerSmoothRho y t) ((1 / 2 : ℝ) * Real.cos (x - t)) x := by
  have hin : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
  have hsin0 := HasDerivAt.comp x (Real.hasDerivAt_sin (x - t)) hin
  have hsum := (hasDerivAt_const x (2 : ℝ)).add (hsin0.const_mul (1 / 2 : ℝ))
  refine hsum.congr_deriv ?_
  ring

private lemma hasDerivAt_toLp_fin3 {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {s : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun r ↦ f r i) (f' i) s) :
    HasDerivAt (fun r ↦ WithLp.toLp 2 (f r)) (WithLp.toLp 2 f') s := by
  have heq : (fun r ↦ WithLp.toLp 2 (f r)) =
      fun r ↦ ∑ i : Fin 3, f r i • EuclideanSpace.single i (1 : ℝ) := by
    ext r j
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    (hf i).smul_const (EuclideanSpace.single i (1 : ℝ))
  refine hsum.congr_deriv ?_
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

/-- Non-degenerate intended-domain witness for `IsConservationSystemSolution` on 1D Euler:
`eulerSmoothWave` solves `∂ₜ U + ∂ₓ F(U) = 0` globally on `ℝ × ℝ`. -/
theorem isConservationSystemSolution_eulerSmoothWave :
    IsConservationSystemSolution eulerFlux1D univ univ eulerSmoothWave := by
  rw [isConservationSystemSolution_iff]
  intro x _ t _
  have hρ_t := hasDerivAt_eulerSmoothRho_time x t
  have hρ_x := hasDerivAt_eulerSmoothRho_space x t
  let c : ℝ := (1 / 2 : ℝ) * Real.cos (x - t)
  have hdt : HasDerivAt (fun τ ↦ eulerSmoothWave x τ)
      (WithLp.toLp 2 ![-c, -c, -(1 / 2 : ℝ) * c]) t := by
    have hfun : (fun τ ↦ eulerSmoothWave x τ) =
        fun τ ↦ WithLp.toLp 2 ![eulerSmoothRho x τ, eulerSmoothRho x τ,
          (1 / 2 : ℝ) * eulerSmoothRho x τ + 3] :=
      funext fun τ ↦ eulerSmoothWave_vec_eq x τ
    rw [hfun]
    refine hasDerivAt_toLp_fin3 fun i ↦ ?_
    fin_cases i
    · exact hρ_t.congr_deriv (by dsimp [c]; ring)
    · exact hρ_t.congr_deriv (by dsimp [c]; ring)
    · exact ((hρ_t.const_mul (1 / 2 : ℝ)).add (hasDerivAt_const t (3 : ℝ))).congr_deriv
        (by dsimp [c]; ring)
  have hdx : HasDerivAt (fun y ↦ eulerFlux1D (eulerSmoothWave y t))
      (WithLp.toLp 2 ![c, c, (1 / 2 : ℝ) * c]) x := by
    have hfun : (fun y ↦ eulerFlux1D (eulerSmoothWave y t)) =
        fun y ↦ WithLp.toLp 2 ![eulerSmoothRho y t, eulerSmoothRho y t + 3,
          (1 / 2 : ℝ) * eulerSmoothRho y t + 6] :=
      funext fun y ↦ eulerFlux1D_eulerSmoothWave_eq y t
    rw [hfun]
    refine hasDerivAt_toLp_fin3 fun i ↦ ?_
    fin_cases i
    · exact hρ_x
    · exact (hρ_x.add (hasDerivAt_const x (3 : ℝ))).congr_deriv (by dsimp [c]; ring)
    · exact ((hρ_x.const_mul (1 / 2 : ℝ)).add (hasDerivAt_const x (6 : ℝ))).congr_deriv
        (by dsimp [c]; ring)
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  ext i
  rw [PiLp.add_apply, PiLp.zero_apply]
  fin_cases i <;> dsimp <;> ring

/-- Exact Eq. (16) space-time control-volume integral conservation for `eulerSmoothWave` on any
rectangle `[x₁, x₂] × [t₁, t₂]` (`t₁ < t₂`). -/
theorem eulerSmoothWave_integralConservation {x₁ x₂ t₁ t₂ : ℝ} (hx : x₁ ≤ x₂) (ht : t₁ < t₂) :
    integralConservationResidual eulerFlux1D eulerSmoothWave x₁ x₂ t₁ t₂ = 0 := by
  have htoLp_cont : Continuous fun v : Fin 3 → ℝ ↦ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)
  have hρ_cont : Continuous fun p : ℝ × ℝ ↦ eulerSmoothRho p.2 p.1 := by
    dsimp only [eulerSmoothRho]
    fun_prop
  let c : ℝ → ℝ → ℝ := fun x t ↦ (1 / 2 : ℝ) * Real.cos (x - t)
  have hc_cont : Continuous fun p : ℝ × ℝ ↦ c p.2 p.1 := by
    dsimp only [c]
    fun_prop
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ eulerSmoothWave p.2 p.1)
      (Icc t₁ t₂ ×ˢ Icc x₁ x₂) := by
    have hfun : (fun p : ℝ × ℝ ↦ eulerSmoothWave p.2 p.1) =
        fun p ↦ WithLp.toLp 2 ![eulerSmoothRho p.2 p.1, eulerSmoothRho p.2 p.1,
          (1 / 2 : ℝ) * eulerSmoothRho p.2 p.1 + 3] :=
      funext fun p ↦ eulerSmoothWave_vec_eq p.2 p.1
    rw [hfun]
    refine (htoLp_cont.comp (continuous_pi fun i ↦ ?_)).continuousOn
    fin_cases i
    · exact hρ_cont
    · exact hρ_cont
    · exact (continuous_const.mul hρ_cont).add continuous_const
  have hFu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ eulerFlux1D (eulerSmoothWave p.2 p.1))
      (Icc t₁ t₂ ×ˢ Icc x₁ x₂) := by
    have hfun : (fun p : ℝ × ℝ ↦ eulerFlux1D (eulerSmoothWave p.2 p.1)) =
        fun p ↦ WithLp.toLp 2 ![eulerSmoothRho p.2 p.1, eulerSmoothRho p.2 p.1 + 3,
          (1 / 2 : ℝ) * eulerSmoothRho p.2 p.1 + 6] :=
      funext fun p ↦ eulerFlux1D_eulerSmoothWave_eq p.2 p.1
    rw [hfun]
    refine (htoLp_cont.comp (continuous_pi fun i ↦ ?_)).continuousOn
    fin_cases i
    · exact hρ_cont
    · exact hρ_cont.add continuous_const
    · exact (continuous_const.mul hρ_cont).add continuous_const
  have hut_eq : ∀ p : ℝ × ℝ,
      deriv (fun τ ↦ eulerSmoothWave p.2 τ) p.1 =
        WithLp.toLp 2 ![-c p.2 p.1, -c p.2 p.1, -(1 / 2 : ℝ) * c p.2 p.1] := by
    intro p
    have hρ_t := hasDerivAt_eulerSmoothRho_time p.2 p.1
    have hfun : (fun τ ↦ eulerSmoothWave p.2 τ) =
        fun τ ↦ WithLp.toLp 2 ![eulerSmoothRho p.2 τ, eulerSmoothRho p.2 τ,
          (1 / 2 : ℝ) * eulerSmoothRho p.2 τ + 3] :=
      funext fun τ ↦ eulerSmoothWave_vec_eq p.2 τ
    have hdt : HasDerivAt (fun τ ↦ eulerSmoothWave p.2 τ)
        (WithLp.toLp 2 ![-c p.2 p.1, -c p.2 p.1, -(1 / 2 : ℝ) * c p.2 p.1]) p.1 := by
      rw [hfun]
      refine hasDerivAt_toLp_fin3 fun i ↦ ?_
      fin_cases i
      · exact hρ_t.congr_deriv (by dsimp [c]; ring)
      · exact hρ_t.congr_deriv (by dsimp [c]; ring)
      · exact ((hρ_t.const_mul (1 / 2 : ℝ)).add (hasDerivAt_const p.1 (3 : ℝ))).congr_deriv
          (by dsimp [c]; ring)
    exact hdt.deriv
  have hut_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ eulerSmoothWave p.2 τ) p.1) (Icc t₁ t₂ ×ˢ Icc x₁ x₂) := by
    have hfun : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ eulerSmoothWave p.2 τ) p.1) =
        fun p ↦ WithLp.toLp 2 ![-c p.2 p.1, -c p.2 p.1, -(1 / 2 : ℝ) * c p.2 p.1] :=
      funext hut_eq
    rw [hfun]
    refine (htoLp_cont.comp (continuous_pi fun i ↦ ?_)).continuousOn
    fin_cases i
    · exact hc_cont.neg
    · exact hc_cont.neg
    · exact continuous_const.mul hc_cont
  exact integralConservationLaw_of_isConservationSystemSolution ht
    ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hu_cont hFu_cont hut_cont
    (isConservationSystemSolution_eulerSmoothWave.mono (subset_univ _) (subset_univ _))

/-- Second-order $O(\Delta x^2 + \Delta t^2)$ trapezoidal cell-residual bound specialized to
`eulerSmoothWave`: since `|∂_xx ∂_t ρ| ≤ 1/2` and `|∂_tt ∂_x ρ| ≤ 1/2`, the area-normalized
integral cell residual on `[x₁, x₂] × [t₁, t₂]` (`x₁ < x₂`, `t₁ < t₂`) is bounded by
`Real.sqrt 3 * ((1 / 24) * (x₂ - x₁)^2 + (1 / 24) * (t₂ - t₁)^2)`. -/
theorem norm_integralCellResidual_eulerSmoothWave_le {x₁ x₂ t₁ t₂ : ℝ}
    (hx : x₁ < x₂) (ht : t₁ < t₂) :
    ‖integralCellResidual eulerFlux1D (x₂ - x₁) (t₂ - t₁)
        (eulerSmoothWave x₁ t₁) (eulerSmoothWave x₂ t₁)
        (eulerSmoothWave x₁ t₂) (eulerSmoothWave x₂ t₂)‖ / ((x₂ - x₁) * (t₂ - t₁)) ≤
      Real.sqrt 3 * ((1 / 24 : ℝ) * (x₂ - x₁) ^ 2 + (1 / 24 : ℝ) * (t₂ - t₁) ^ 2) := by
  have hcons := eulerSmoothWave_integralConservation hx.le ht
  have hu₁_int : ∀ i : Fin 3, IntervalIntegrable (fun x ↦ eulerSmoothWave x t₁ i) volume x₁ x₂ :=
    fun i ↦ (Continuous.continuousOn (by
      have h : (fun x ↦ eulerSmoothWave x t₁ i) = fun x ↦
          (WithLp.toLp 2 ![eulerSmoothRho x t₁, eulerSmoothRho x t₁,
            (1 / 2 : ℝ) * eulerSmoothRho x t₁ + 3] : EuclideanSpace ℝ (Fin 3)) i :=
        funext fun x ↦ congrArg (· i) (eulerSmoothWave_vec_eq x t₁)
      rw [h]
      fin_cases i <;> dsimp [eulerSmoothRho] <;> fun_prop)).intervalIntegrable
  have hu₂_int : ∀ i : Fin 3, IntervalIntegrable (fun x ↦ eulerSmoothWave x t₂ i) volume x₁ x₂ :=
    fun i ↦ (Continuous.continuousOn (by
      have h : (fun x ↦ eulerSmoothWave x t₂ i) = fun x ↦
          (WithLp.toLp 2 ![eulerSmoothRho x t₂, eulerSmoothRho x t₂,
            (1 / 2 : ℝ) * eulerSmoothRho x t₂ + 3] : EuclideanSpace ℝ (Fin 3)) i :=
        funext fun x ↦ congrArg (· i) (eulerSmoothWave_vec_eq x t₂)
      rw [h]
      fin_cases i <;> dsimp [eulerSmoothRho] <;> fun_prop)).intervalIntegrable
  have hF₁_int : ∀ i : Fin 3,
      IntervalIntegrable (fun t ↦ eulerFlux1D (eulerSmoothWave x₁ t) i) volume t₁ t₂ :=
    fun i ↦ (Continuous.continuousOn (by
      have h : (fun t ↦ eulerFlux1D (eulerSmoothWave x₁ t) i) = fun t ↦
          (WithLp.toLp 2 ![eulerSmoothRho x₁ t, eulerSmoothRho x₁ t + 3,
            (1 / 2 : ℝ) * eulerSmoothRho x₁ t + 6] : EuclideanSpace ℝ (Fin 3)) i :=
        funext fun t ↦ congrArg (· i) (eulerFlux1D_eulerSmoothWave_eq x₁ t)
      rw [h]
      fin_cases i <;> dsimp [eulerSmoothRho] <;> fun_prop)).intervalIntegrable
  have hF₂_int : ∀ i : Fin 3,
      IntervalIntegrable (fun t ↦ eulerFlux1D (eulerSmoothWave x₂ t) i) volume t₁ t₂ :=
    fun i ↦ (Continuous.continuousOn (by
      have h : (fun t ↦ eulerFlux1D (eulerSmoothWave x₂ t) i) = fun t ↦
          (WithLp.toLp 2 ![eulerSmoothRho x₂ t, eulerSmoothRho x₂ t + 3,
            (1 / 2 : ℝ) * eulerSmoothRho x₂ t + 6] : EuclideanSpace ℝ (Fin 3)) i :=
        funext fun t ↦ congrArg (· i) (eulerFlux1D_eulerSmoothWave_eq x₂ t)
      rw [h]
      fin_cases i <;> dsimp [eulerSmoothRho] <;> fun_prop)).intervalIntegrable
  have hsin_x_deriv : ∀ t x : ℝ, HasDerivAt (fun y ↦ Real.sin (y - t)) (Real.cos (x - t)) x :=
    fun t x ↦ by
      have hc := HasDerivAt.comp x (Real.hasDerivAt_sin (x - t)) ((hasDerivAt_id x).sub_const t)
      exact hc.congr_deriv (mul_one _)
  have hcos_x_deriv : ∀ t x : ℝ, HasDerivAt (fun y ↦ Real.cos (y - t)) (-Real.sin (x - t)) x :=
    fun t x ↦ by
      have hc := HasDerivAt.comp x (Real.hasDerivAt_cos (x - t)) ((hasDerivAt_id x).sub_const t)
      exact hc.congr_deriv (mul_one _)
  have hsin_t_deriv : ∀ x t : ℝ, HasDerivAt (fun s ↦ Real.sin (x - s)) (-Real.cos (x - t)) t :=
    fun x t ↦ by
      have hc := HasDerivAt.comp t (Real.hasDerivAt_sin (x - t)) ((hasDerivAt_id t).const_sub x)
      exact hc.congr_deriv (by ring)
  have hcos_t_deriv : ∀ x t : ℝ, HasDerivAt (fun s ↦ Real.cos (x - s)) (Real.sin (x - t)) t :=
    fun x t ↦ by
      have hc := HasDerivAt.comp t (Real.hasDerivAt_cos (x - t)) ((hasDerivAt_id t).const_sub x)
      exact hc.congr_deriv (by ring)
  have hsin_diff_t : ∀ x : ℝ, |Real.sin (x - t₁) - Real.sin (x - t₂)| ≤ t₂ - t₁ := fun x ↦ by
    have hderiv : ∀ t ∈ Icc t₁ t₂,
        HasDerivAt (fun s ↦ Real.sin (x - s)) (-Real.cos (x - t)) t := fun t _ ↦ hsin_t_deriv x t
    have hbd : ∀ t ∈ Icc t₁ t₂, ‖-Real.cos (x - t)‖ ≤ 1 := fun t _ ↦ by
      simpa using Real.abs_cos_le_one (x - t)
    have hmv := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht_mem ↦ (hderiv t ht_mem).hasDerivWithinAt) hbd
      (right_mem_Icc.mpr ht.le) (left_mem_Icc.mpr ht.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_pos.mpr ht).le,
      one_mul] at hmv
    exact hmv
  have hsin_diff_x : ∀ t : ℝ, |Real.sin (x₂ - t) - Real.sin (x₁ - t)| ≤ x₂ - x₁ := fun t ↦ by
    have hderiv : ∀ x ∈ Icc x₁ x₂,
        HasDerivAt (fun y ↦ Real.sin (y - t)) (Real.cos (x - t)) x := fun x _ ↦ hsin_x_deriv t x
    have hbd : ∀ x ∈ Icc x₁ x₂, ‖Real.cos (x - t)‖ ≤ 1 := fun x _ ↦ by
      simpa using Real.abs_cos_le_one (x - t)
    have hmv := (convex_Icc x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx_mem ↦ (hderiv x hx_mem).hasDerivWithinAt) hbd
      (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_pos.mpr hx).le, one_mul] at hmv
    exact hmv
  have hbound_x : ∀ i : Fin 3, ∃ ux_diff uxx_diff : ℝ → ℝ,
      (∀ x ∈ Icc x₁ x₂,
        HasDerivAt (fun y ↦ eulerSmoothWave y t₂ i - eulerSmoothWave y t₁ i) (ux_diff x) x) ∧
      (∀ x ∈ Icc x₁ x₂, HasDerivAt ux_diff (uxx_diff x) x) ∧
      IntervalIntegrable uxx_diff volume x₁ x₂ ∧
      (∀ x ∈ Icc x₁ x₂, |uxx_diff x| ≤ (1 / 2 : ℝ) * (t₂ - t₁)) := by
    intro i
    let coeff : ℝ := if i = 2 then (1 / 4 : ℝ) else (1 / 2 : ℝ)
    have hcoeff_pos : 0 ≤ coeff := by dsimp [coeff]; split_ifs <;> norm_num
    have hcoeff_le : coeff ≤ 1 / 2 := by dsimp [coeff]; split_ifs <;> norm_num
    refine ⟨fun x ↦ coeff * (Real.cos (x - t₂) - Real.cos (x - t₁)),
      fun x ↦ coeff * (Real.sin (x - t₁) - Real.sin (x - t₂)), ?_, ?_, ?_, ?_⟩
    · intro x _
      have heq : (fun y ↦ eulerSmoothWave y t₂ i - eulerSmoothWave y t₁ i) =
          fun y ↦ coeff * (Real.sin (y - t₂) - Real.sin (y - t₁)) := by
        ext y
        rw [eulerSmoothWave_vec_eq y t₂, eulerSmoothWave_vec_eq y t₁]
        fin_cases i <;> simp [coeff, eulerSmoothRho] <;> ring
      rw [heq]
      exact ((hsin_x_deriv t₂ x).sub (hsin_x_deriv t₁ x)).const_mul coeff
    · intro x _
      have hd := ((hcos_x_deriv t₂ x).sub (hcos_x_deriv t₁ x)).const_mul coeff
      refine hd.congr_deriv ?_
      ring
    · exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    · intro x _
      rw [abs_mul, abs_of_nonneg hcoeff_pos]
      exact mul_le_mul hcoeff_le (hsin_diff_t x) (abs_nonneg _) (by norm_num)
  have hbound_t : ∀ i : Fin 3, ∃ ft_diff ftt_diff : ℝ → ℝ,
      (∀ t ∈ Icc t₁ t₂,
        HasDerivAt (fun s ↦ eulerFlux1D (eulerSmoothWave x₂ s) i -
          eulerFlux1D (eulerSmoothWave x₁ s) i) (ft_diff t) t) ∧
      (∀ t ∈ Icc t₁ t₂, HasDerivAt ft_diff (ftt_diff t) t) ∧
      IntervalIntegrable ftt_diff volume t₁ t₂ ∧
      (∀ t ∈ Icc t₁ t₂, |ftt_diff t| ≤ (1 / 2 : ℝ) * (x₂ - x₁)) := by
    intro i
    let coeff : ℝ := if i = 2 then (1 / 4 : ℝ) else (1 / 2 : ℝ)
    have hcoeff_pos : 0 ≤ coeff := by dsimp [coeff]; split_ifs <;> norm_num
    have hcoeff_le : coeff ≤ 1 / 2 := by dsimp [coeff]; split_ifs <;> norm_num
    refine ⟨fun t ↦ coeff * (Real.cos (x₁ - t) - Real.cos (x₂ - t)),
      fun t ↦ coeff * (Real.sin (x₁ - t) - Real.sin (x₂ - t)), ?_, ?_, ?_, ?_⟩
    · intro t _
      have heq : (fun s ↦ eulerFlux1D (eulerSmoothWave x₂ s) i -
            eulerFlux1D (eulerSmoothWave x₁ s) i) =
          fun s ↦ coeff * (Real.sin (x₂ - s) - Real.sin (x₁ - s)) := by
        ext s
        rw [eulerFlux1D_eulerSmoothWave_eq x₂ s, eulerFlux1D_eulerSmoothWave_eq x₁ s]
        fin_cases i
        · simp [coeff, eulerSmoothRho]
          ring
        · simp [coeff, eulerSmoothRho]
          ring
        · simp [coeff, eulerSmoothRho]
          ring
      rw [heq]
      have hd := ((hsin_t_deriv x₂ t).sub (hsin_t_deriv x₁ t)).const_mul coeff
      refine hd.congr_deriv ?_
      ring
    · intro t _
      have hd := ((hcos_t_deriv x₁ t).sub (hcos_t_deriv x₂ t)).const_mul coeff
      refine hd.congr_deriv ?_
      ring
    · exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    · intro t _
      rw [abs_mul, abs_of_nonneg hcoeff_pos, abs_sub_comm]
      exact mul_le_mul hcoeff_le (hsin_diff_x t) (abs_nonneg _) (by norm_num)
  have hbound := norm_integralCellResidual_div_area_le hx ht hcons
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hu₁_int hu₂_int hF₁_int hF₂_int hbound_x hbound_t
  calc
    ‖integralCellResidual eulerFlux1D (x₂ - x₁) (t₂ - t₁)
        (eulerSmoothWave x₁ t₁) (eulerSmoothWave x₂ t₁)
        (eulerSmoothWave x₁ t₂) (eulerSmoothWave x₂ t₂)‖ / ((x₂ - x₁) * (t₂ - t₁))
        ≤ Real.sqrt (3 : ℕ) *
            ((1 / 2 : ℝ) / 12 * (x₂ - x₁) ^ 2 + (1 / 2 : ℝ) / 12 * (t₂ - t₁) ^ 2) := hbound
    _ = Real.sqrt 3 * ((1 / 24 : ℝ) * (x₂ - x₁) ^ 2 + (1 / 24 : ℝ) * (t₂ - t₁) ^ 2) := by
          norm_num

end CompressibleEuler

end Papers.arxiv_2104_09625
