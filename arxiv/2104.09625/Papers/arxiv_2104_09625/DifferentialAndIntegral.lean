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

public import PaperLib.Analysis.PDE.CharacteristicTransport
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_09625.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite Difference Nets: Differential and Integral Forms, Rollout, and Consistency

Formalization of Sections 2.3 and 3.2 (Integral Form) of Cheng Chang, Liu Liu, and Tieyong Zeng,
*Finite Difference Nets: A Deep Recurrent Framework for Solving Evolution PDEs*
(`arXiv:2104.09625`, `CC0 1.0`):

1. **Finite-difference derivatives and first-order accuracy** (Eqs. (7)–(8)): `forwardTimeDiff` and
   `backwardSpaceDiff`, sharp $O(\Delta t)$ and $O(\Delta x)$ truncation error bounds
   `norm_forwardTimeDiff_sub_deriv_le` and `norm_backwardSpaceDiff_sub_deriv_le`, plus quadratic
   sharpness witness `forwardTimeDiff_sq_sharp`.
2. **Differential-form loss and Eq. (6) discrepancy**:
   - `diffLossLiteral`: the literal Eq. (6) expression (`- ∂_x F(N(u))` and boundary evaluated at
     `uCurr`), together with compiling counterexamples (`erratum_diffLossLiteral_pos_on_oneWayWave`
     and `erratum_diffLossLiteral_bdry_indep_of_next`) on the paper's one-way wave flux.
   - `diffResidual`, `diffLoss`, `diffLossDiscrete`: repaired differential-form loss (`+` sign and
     boundary evaluated at `uNext`), nonnegativity, zero-loss characterization, global optimality,
     bridge to `NeuralNetwork.physicsLoss` / `NeuralNetwork.pinnLoss`, and first-order
     $O(\Delta t + \Delta x)$ consistency `norm_diffResidual_le_of_isConservationSystemSolution`.
3. **Recurrent time-stepping rollout** (Algorithm 1): `fdNetRollout` and discrete Grönwall error
   propagation `norm_fdNetRollout_sub_le`.
4. **Integral conservation law and trapezoidal cell loss** (Eqs. (16)–(18) & Section 2.3.2):
   - `integralConservationResidual` and `integralConservationLaw_of_isConservationSystemSolution`
     bridging `IsConservationSystemSolution` to `TauCeti.PDE.trapezoidBoundaryFlux`.
   - `integralCellResidual`, bridge to `intervalIntegral.trapezoidalRule`, telescoping global mass
     conservation via `intervalIntegral.compositeTrapezoidal`, `integralTotalLoss`, and exact
     second-order $O(\Delta x^2 + \Delta t^2)$ consistency `norm_integralCellResidual_div_area_le`.

## Main declarations

- `Papers.arxiv_2104_09625.forwardTimeDiff`, `Papers.arxiv_2104_09625.backwardSpaceDiff`,
  `Papers.arxiv_2104_09625.norm_forwardTimeDiff_sub_deriv_le`,
  `Papers.arxiv_2104_09625.norm_backwardSpaceDiff_sub_deriv_le`
- `Papers.arxiv_2104_09625.diffLossLiteral`,
  `Papers.arxiv_2104_09625.erratum_diffLossLiteral_pos_on_oneWayWave`,
  `Papers.arxiv_2104_09625.diffResidual`, `Papers.arxiv_2104_09625.diffLoss`,
  `Papers.arxiv_2104_09625.diffLossDiscrete`,
  `Papers.arxiv_2104_09625.norm_diffResidual_le_of_isConservationSystemSolution`
- `Papers.arxiv_2104_09625.fdNetRollout`, `Papers.arxiv_2104_09625.norm_fdNetRollout_sub_le`
- `Papers.arxiv_2104_09625.integralConservationResidual`,
  `Papers.arxiv_2104_09625.integralConservationLaw_of_isConservationSystemSolution`
- `Papers.arxiv_2104_09625.integralCellResidual`,
  `Papers.arxiv_2104_09625.integralCellResidual_apply_eq_trapezoidalRule`,
  `Papers.arxiv_2104_09625.sum_integralCellResidual_eq_compositeTrapezoidal`,
  `Papers.arxiv_2104_09625.integralTotalLoss`,
  `Papers.arxiv_2104_09625.isMinOn_integralTotalLoss_of_exact`,
  `Papers.arxiv_2104_09625.integralTotalLoss_eq_zero_compositeTrapezoidal`,
  `Papers.arxiv_2104_09625.norm_integralCellResidual_div_area_le`

## Source correspondence

From `FD_Net_Final.tex` (`arXiv:2104.09625`, Sections 2.3 & 3.2):
- Eq. (6): `diffLossLiteral` (discrepancy documented in `README.md#formalization-notes`),
  `diffResidual`, `diffLoss`,
  `diffLossDiscrete`.
- Eqs. (7)–(8): `forwardTimeDiff`, `backwardSpaceDiff`, `norm_forwardTimeDiff_sub_deriv_le`,
  `norm_backwardSpaceDiff_sub_deriv_le`.
- Algorithm 1: `fdNetRollout`, `norm_fdNetRollout_sub_le`.
- Section 2.3.2 & Eq. (16): `integralConservationResidual`,
  `integralConservationLaw_of_isConservationSystemSolution`.
- Eqs. (17)–(18): `integralCellResidual`, `integralTotalLoss`,
  `sum_integralCellResidual_eq_compositeTrapezoidal`, `norm_integralCellResidual_div_area_le`.

## Formalization Notes

See `README.md#formalization-notes` Item 2 regarding Eq. (6) sign and boundary evaluation.
-/

public section

namespace Papers.arxiv_2104_09625

open MeasureTheory Set
open scoped BigOperators

/-! ### 1. Finite-Difference Approximations and First-Order Consistency -/

section FiniteDifferenceOperators

/-- Forward Euler time-derivative approximation `(uNext - uCurr) / dt` (Eq. (7)). -/
@[expose] noncomputable def forwardTimeDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (uCurr uNext : V) : V :=
  dt⁻¹ • (uNext - uCurr)

/-- Definitional unfolding of `forwardTimeDiff`. -/
lemma forwardTimeDiff_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (uCurr uNext : V) :
    forwardTimeDiff dt uCurr uNext = dt⁻¹ • (uNext - uCurr) := rfl

@[simp, grind =]
lemma forwardTimeDiff_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (uCurr uNext : V) :
    forwardTimeDiff dt uCurr uNext = dt⁻¹ • (uNext - uCurr) := rfl

/-- Scalar form `(uNext - uCurr) / dt` of `forwardTimeDiff` on `ℝ`. -/
lemma forwardTimeDiff_real (dt uCurr uNext : ℝ) :
    forwardTimeDiff dt uCurr uNext = (uNext - uCurr) / dt := by
  rw [forwardTimeDiff_def, smul_eq_mul, inv_mul_eq_div]

/-- Backward spatial flux difference `(F(u x) - F(u (x - dx))) / dx` (Eq. (8)). -/
@[expose] noncomputable def backwardSpaceDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (F : V → V) (u : ℝ → V) (x : ℝ) : V :=
  dx⁻¹ • (F (u x) - F (u (x - dx)))

/-- Definitional unfolding of `backwardSpaceDiff`. -/
lemma backwardSpaceDiff_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (F : V → V) (u : ℝ → V) (x : ℝ) :
    backwardSpaceDiff dx F u x = dx⁻¹ • (F (u x) - F (u (x - dx))) := rfl

@[simp, grind =]
lemma backwardSpaceDiff_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (F : V → V) (u : ℝ → V) (x : ℝ) :
    backwardSpaceDiff dx F u x = dx⁻¹ • (F (u x) - F (u (x - dx))) := rfl

/-- Scalar form `(F(u x) - F(u (x - dx))) / dx` of `backwardSpaceDiff` on `ℝ`. -/
lemma backwardSpaceDiff_real (dx : ℝ) (F : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    backwardSpaceDiff dx F u x = (F (u x) - F (u (x - dx))) / dx := by
  rw [backwardSpaceDiff_def, smul_eq_mul, inv_mul_eq_div]

/-- Helper: first-order forward difference bound for a Banach-space-valued $C^2$ curve on
`Icc a (a + h)` (`h > 0`). -/
private lemma norm_forwardDiff_sub_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' g'' : ℝ → E} {a h M : ℝ}
    (hh : 0 < h)
    (hg : ∀ s ∈ Icc a (a + h), HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc a (a + h), HasDerivAt g' (g'' s) s)
    (hM : ∀ s ∈ Icc a (a + h), ‖g'' s‖ ≤ M) :
    ‖h⁻¹ • (g (a + h) - g a) - g' a‖ ≤ M / 2 * h := by
  have hle : a ≤ a + h := by linarith
  have hg'_cont : ContinuousOn g' (Icc a (a + h)) :=
    fun s hs ↦ (hg' s hs).continuousAt.continuousWithinAt
  have hg'_int : IntervalIntegrable g' volume a (a + h) :=
    hg'_cont.intervalIntegrable_of_Icc hle
  have hftc : ∫ s in a..(a + h), g' s = g (a + h) - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hg s (uIcc_of_le hle ▸ hs)) hg'_int
  have hconst : ∫ _s in a..(a + h), g' a = h • g' a := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left]
  have hsub_int : IntervalIntegrable (fun s ↦ g' s - g' a) volume a (a + h) :=
    hg'_int.sub intervalIntegrable_const
  have hdiff_eq : (g (a + h) - g a) - h • g' a = ∫ s in a..(a + h), (g' s - g' a) := by
    rw [← hftc, ← hconst, ← intervalIntegral.integral_sub hg'_int intervalIntegrable_const]
  have hbound_pt : ∀ s ∈ Icc a (a + h), ‖g' s - g' a‖ ≤ M * (s - a) := by
    intro s hs
    have hmv := (convex_Icc a (a + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hg' r hr).hasDerivWithinAt) hM (left_mem_Icc.mpr hle) hs
    simpa [Real.norm_of_nonneg (sub_nonneg.mpr hs.1), mul_comm] using hmv
  have hnorm_int : IntervalIntegrable (fun s ↦ ‖g' s - g' a‖) volume a (a + h) :=
    hsub_int.norm
  have hlin_int : IntervalIntegrable (fun s : ℝ ↦ M * (s - a)) volume a (a + h) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a (a + h)
  have hint_lin : ∫ s in a..(a + h), M * (s - a) = M * h ^ 2 / 2 := by
    have hderiv : ∀ s ∈ uIcc a (a + h),
        HasDerivAt (fun r : ℝ ↦ M * (r - a) ^ 2 / 2) (M * (s - a)) s := by
      intro s _
      have h1 := ((hasDerivAt_id s).sub_const a).pow 2
      have h2 := (h1.const_mul M).div_const 2
      refine h2.congr_deriv ?_
      dsimp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int]
    ring
  have hmain_norm : ‖(g (a + h) - g a) - h • g' a‖ ≤ M * h ^ 2 / 2 := by
    rw [hdiff_eq]
    calc
      ‖∫ s in a..(a + h), (g' s - g' a)‖
          ≤ ∫ s in a..(a + h), ‖g' s - g' a‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ s in a..(a + h), M * (s - a) :=
            intervalIntegral.integral_mono_on hle hnorm_int hlin_int hbound_pt
      _ = M * h ^ 2 / 2 := hint_lin
  have hrewrite : h⁻¹ • (g (a + h) - g a) - g' a = h⁻¹ • ((g (a + h) - g a) - h • g' a) := by
    calc
      h⁻¹ • (g (a + h) - g a) - g' a
          = h⁻¹ • (g (a + h) - g a) - h⁻¹ • (h • g' a) := by
            rw [inv_smul_smul₀ hh.ne']
      _ = h⁻¹ • ((g (a + h) - g a) - h • g' a) := (smul_sub _ _ _).symm
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  calc
    h⁻¹ * ‖(g (a + h) - g a) - h • g' a‖
        ≤ h⁻¹ * (M * h ^ 2 / 2) := mul_le_mul_of_nonneg_left hmain_norm (inv_nonneg.mpr hh.le)
    _ = M / 2 * h := by field_simp [hh.ne']

/-- Helper: first-order backward difference bound for a Banach-space-valued $C^2$ curve on
`Icc (b - h) b` (`h > 0`). -/
private lemma norm_backwardDiff_sub_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' g'' : ℝ → E} {b h M : ℝ}
    (hh : 0 < h)
    (hg : ∀ s ∈ Icc (b - h) b, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc (b - h) b, HasDerivAt g' (g'' s) s)
    (hM : ∀ s ∈ Icc (b - h) b, ‖g'' s‖ ≤ M) :
    ‖h⁻¹ • (g b - g (b - h)) - g' b‖ ≤ M / 2 * h := by
  have hle : b - h ≤ b := by linarith
  have hg'_cont : ContinuousOn g' (Icc (b - h) b) :=
    fun s hs ↦ (hg' s hs).continuousAt.continuousWithinAt
  have hg'_int : IntervalIntegrable g' volume (b - h) b :=
    hg'_cont.intervalIntegrable_of_Icc hle
  have hftc : ∫ s in (b - h)..b, g' s = g b - g (b - h) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hg s (uIcc_of_le hle ▸ hs)) hg'_int
  have hconst : ∫ _s in (b - h)..b, g' b = h • g' b := by
    rw [intervalIntegral.integral_const, show b - (b - h) = h by ring]
  have hsub_int : IntervalIntegrable (fun s ↦ g' s - g' b) volume (b - h) b :=
    hg'_int.sub intervalIntegrable_const
  have hdiff_eq : (g b - g (b - h)) - h • g' b = ∫ s in (b - h)..b, (g' s - g' b) := by
    rw [← hftc, ← hconst, ← intervalIntegral.integral_sub hg'_int intervalIntegrable_const]
  have hbound_pt : ∀ s ∈ Icc (b - h) b, ‖g' s - g' b‖ ≤ M * (b - s) := by
    intro s hs
    have hmv := (convex_Icc (b - h) b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hg' r hr).hasDerivWithinAt) hM (right_mem_Icc.mpr hle) hs
    have hdist : ‖s - b‖ = b - s := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [hdist, mul_comm] at hmv
    exact hmv.trans_eq (mul_comm _ _)
  have hnorm_int : IntervalIntegrable (fun s ↦ ‖g' s - g' b‖) volume (b - h) b :=
    hsub_int.norm
  have hlin_int : IntervalIntegrable (fun s : ℝ ↦ M * (b - s)) volume (b - h) b :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable (b - h) b
  have hint_lin : ∫ s in (b - h)..b, M * (b - s) = M * h ^ 2 / 2 := by
    have hderiv : ∀ s ∈ uIcc (b - h) b,
        HasDerivAt (fun r : ℝ ↦ -(M * (b - r) ^ 2 / 2)) (M * (b - s)) s := by
      intro s _
      have h1 := ((hasDerivAt_const s b).sub (hasDerivAt_id s)).pow 2
      have h2 := ((h1.const_mul M).div_const 2).neg
      refine h2.congr_deriv ?_
      dsimp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int]
    ring
  have hmain_norm : ‖(g b - g (b - h)) - h • g' b‖ ≤ M * h ^ 2 / 2 := by
    rw [hdiff_eq]
    calc
      ‖∫ s in (b - h)..b, (g' s - g' b)‖
          ≤ ∫ s in (b - h)..b, ‖g' s - g' b‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ s in (b - h)..b, M * (b - s) :=
            intervalIntegral.integral_mono_on hle hnorm_int hlin_int hbound_pt
      _ = M * h ^ 2 / 2 := hint_lin
  have hrewrite : h⁻¹ • (g b - g (b - h)) - g' b = h⁻¹ • ((g b - g (b - h)) - h • g' b) := by
    calc
      h⁻¹ • (g b - g (b - h)) - g' b
          = h⁻¹ • (g b - g (b - h)) - h⁻¹ • (h • g' b) := by
            rw [inv_smul_smul₀ hh.ne']
      _ = h⁻¹ • ((g b - g (b - h)) - h • g' b) := (smul_sub _ _ _).symm
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  calc
    h⁻¹ * ‖(g b - g (b - h)) - h • g' b‖
        ≤ h⁻¹ * (M * h ^ 2 / 2) := mul_le_mul_of_nonneg_left hmain_norm (inv_nonneg.mpr hh.le)
    _ = M / 2 * h := by field_simp [hh.ne']

/-- First-order $O(\Delta t)$ truncation error bound for `forwardTimeDiff` (Eq. (7)):
if `0 < dt` and `τ ↦ u x τ` is $C^2$ on `[t, t + dt]` with `‖u_tt x τ‖ ≤ M`, then
`‖forwardTimeDiff dt (u x t) (u x (t + dt)) - u_t x t‖ ≤ M / 2 * dt`. -/
theorem norm_forwardTimeDiff_sub_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u ut utt : ℝ → ℝ → E} {x t dt M : ℝ}
    (hdt : 0 < dt)
    (hu : ∀ τ ∈ Icc t (t + dt), HasDerivAt (fun s ↦ u x s) (ut x τ) τ)
    (hut : ∀ τ ∈ Icc t (t + dt), HasDerivAt (fun s ↦ ut x s) (utt x τ) τ)
    (hM : ∀ τ ∈ Icc t (t + dt), ‖utt x τ‖ ≤ M) :
    ‖forwardTimeDiff dt (u x t) (u x (t + dt)) - ut x t‖ ≤ M / 2 * dt := by
  rw [forwardTimeDiff_def]
  exact norm_forwardDiff_sub_deriv_le hdt hu hut hM

/-- First-order $O(\Delta x)$ truncation error bound for `backwardSpaceDiff` (Eq. (8)):
if `0 < dx` and `y ↦ F (u y t)` is $C^2$ on `[x - dx, x]` with `‖(F(u))_xx y t‖ ≤ M`, then
`‖backwardSpaceDiff dx F (fun y ↦ u y t) x - (F(u))_x x t‖ ≤ M / 2 * dx`. -/
theorem norm_backwardSpaceDiff_sub_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {u : ℝ → ℝ → E}
    {fx fxx : ℝ → E} {x t dx M : ℝ} (hdx : 0 < dx)
    (hF : ∀ y ∈ Icc (x - dx) x, HasDerivAt (fun z ↦ F (u z t)) (fx y) y)
    (hFx : ∀ y ∈ Icc (x - dx) x, HasDerivAt fx (fxx y) y)
    (hM : ∀ y ∈ Icc (x - dx) x, ‖fxx y‖ ≤ M) :
    ‖backwardSpaceDiff dx F (fun y ↦ u y t) x - fx x‖ ≤ M / 2 * dx := by
  rw [backwardSpaceDiff_def]
  exact norm_backwardDiff_sub_deriv_le hdx hF hFx hM

/-- Exact sharpness witness for the constant `1 / 2` in `norm_forwardTimeDiff_sub_deriv_le`:
for `u(t) = t^2 / 2` (so `u'' = 1`), `forwardTimeDiff dt (u t) (u (t + dt)) - t = dt / 2`. -/
theorem forwardTimeDiff_sq_sharp (t dt : ℝ) (hdt : dt ≠ 0) :
    forwardTimeDiff dt (t ^ 2 / 2) ((t + dt) ^ 2 / 2) - t = dt / 2 := by
  rw [forwardTimeDiff_real]
  field_simp [hdt]
  ring

end FiniteDifferenceOperators

/-! ### 2. Differential-Form Loss, Eq. (6) Discrepancy, and Consistency -/

section DifferentialForm

/-- Literal Eq. (6) loss expression from the source preprint:
$\int_a^b \lVert \mathrm{forwardTimeDiff}\,\Delta t\,u_{\mathrm{curr}}\,u_{\mathrm{next}} -
\mathrm{backwardSpaceDiff}\,\Delta x\,F\,u_{\mathrm{next}} \rVert^2 \, dx +
\lVert u_{\mathrm{curr}}(a) - u_B(a) \rVert^2 +
\lVert u_{\mathrm{curr}}(b) - u_B(b) \rVert^2$. -/
@[expose] noncomputable def diffLossLiteral {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a b dt dx : ℝ)
    (uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∫ x in a..b,
      ‖forwardTimeDiff dt (uCurr x) (uNext x) - backwardSpaceDiff dx F uNext x‖ ^ 2) +
    (‖uCurr a - uB a‖ ^ 2 + ‖uCurr b - uB b‖ ^ 2)

/-- Discrepancy witness 1 for Eq. (6): on the source paper's own one-way wave flux
`F(v) = -v` on `[0, 1]` and the exact smooth solution `u(x, t) = x + t` (which satisfies both
`∂ₜ u + ∂ₓ F(u) = 1 - 1 = 0` and exact matching boundary values `uCurr = uB`), the literal
Eq. (6) loss evaluates to `4 > 0` for all `dt, dx ≠ 0`, instead of `0`. -/
theorem erratum_diffLossLiteral_pos_on_oneWayWave {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) :
    let toE : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun v ↦ -v
    let uCurr : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ toE x
    let uNext : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ toE (x + dt)
    diffLossLiteral F 0 1 dt dx uCurr uNext uCurr = 4 := by
  intro toE F uCurr uNext
  have hnorm_toE : ∀ r : ℝ, ‖toE r‖ = |r| := by
    intro r
    have hsq : ‖toE r‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [toE]
    have h1 := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq_eq_abs, norm_nonneg] using h1
  have hintegrand : ∀ x : ℝ,
      ‖forwardTimeDiff dt (uCurr x) (uNext x) - backwardSpaceDiff dx F uNext x‖ ^ 2 = 4 := by
    intro x
    have hvec : forwardTimeDiff dt (uCurr x) (uNext x) - backwardSpaceDiff dx F uNext x =
        toE 2 := by
      ext i
      rw [Fin.eq_zero i]
      rw [PiLp.sub_apply, forwardTimeDiff_apply, backwardSpaceDiff_apply,
        PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.sub_apply]
      simp only [F, uCurr, uNext, toE, PiLp.neg_apply, smul_eq_mul]
      field_simp [hdt, hdx]
      ring
    rw [hvec, hnorm_toE, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [diffLossLiteral]
  simp only [hintegrand, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

/-- Discrepancy witness 2 for Eq. (6): the boundary penalty in `diffLossLiteral` does not depend
on the network output `uNext`, so changing `uNext` leaves the boundary term unchanged. -/
theorem erratum_diffLossLiteral_bdry_indep_of_next {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a b dt dx : ℝ) (uCurr uNext₁ uNext₂ uB : ℝ → EuclideanSpace ℝ (Fin m)) :
    diffLossLiteral F a b dt dx uCurr uNext₁ uB -
        (∫ x in a..b,
          ‖forwardTimeDiff dt (uCurr x) (uNext₁ x) - backwardSpaceDiff dx F uNext₁ x‖ ^ 2) =
      diffLossLiteral F a b dt dx uCurr uNext₂ uB -
        (∫ x in a..b,
          ‖forwardTimeDiff dt (uCurr x) (uNext₂ x) -
            backwardSpaceDiff dx F uNext₂ x‖ ^ 2) := by
  simp only [diffLossLiteral, add_sub_cancel_left]

/-- Repaired pointwise differential-form PDE residual (with `+` matching Eq. (3)):
`forwardTimeDiff dt (uCurr x) (uNext x) + backwardSpaceDiff dx F uNext x`. -/
@[expose] noncomputable def diffResidual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) (dt dx : ℝ) (uCurr uNext : ℝ → V) (x : ℝ) : V :=
  forwardTimeDiff dt (uCurr x) (uNext x) + backwardSpaceDiff dx F uNext x

/-- Definitional unfolding of `diffResidual`. -/
lemma diffResidual_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) (dt dx : ℝ) (uCurr uNext : ℝ → V) (x : ℝ) :
    diffResidual F dt dx uCurr uNext x =
      forwardTimeDiff dt (uCurr x) (uNext x) + backwardSpaceDiff dx F uNext x := rfl

@[simp, grind =]
lemma diffResidual_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) (dt dx : ℝ) (uCurr uNext : ℝ → V) (x : ℝ) :
    diffResidual F dt dx uCurr uNext x =
      forwardTimeDiff dt (uCurr x) (uNext x) + backwardSpaceDiff dx F uNext x := rfl

/-- Repaired continuous differential-form loss on `[a, b]` (with `+` sign in the PDE residual and
the boundary condition enforced on the network output `uNext`). -/
@[expose] noncomputable def diffLoss {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a b dt dx : ℝ)
    (uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∫ x in a..b, ‖diffResidual F dt dx uCurr uNext x‖ ^ 2) +
    (‖uNext a - uB a‖ ^ 2 + ‖uNext b - uB b‖ ^ 2)

/-- Definitional unfolding of `diffLoss`. -/
lemma diffLoss_def {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a b dt dx : ℝ)
    (uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)) :
    diffLoss F a b dt dx uCurr uNext uB =
      (∫ x in a..b, ‖diffResidual F dt dx uCurr uNext x‖ ^ 2) +
        (‖uNext a - uB a‖ ^ 2 + ‖uNext b - uB b‖ ^ 2) := rfl

/-- Nonnegativity of `diffLoss` whenever `a ≤ b`. -/
theorem diffLoss_nonneg {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {a b : ℝ} (hab : a ≤ b) (dt dx : ℝ)
    (uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ diffLoss F a b dt dx uCurr uNext uB := by
  rw [diffLoss_def]
  refine add_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _) ?_
  positivity

/-- Vanishing characterization of `diffLoss` when `a < b` and the squared residual is continuous on
`[a, b]`: `diffLoss = 0` iff the discrete PDE residual vanishes throughout `[a, b]` and `uNext`
matches `uB` at both endpoints `a` and `b`. -/
theorem diffLoss_eq_zero_iff {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {a b : ℝ} (hab : a < b) (dt dx : ℝ)
    {uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)}
    (hcont : ContinuousOn (fun x ↦ ‖diffResidual F dt dx uCurr uNext x‖ ^ 2) (Icc a b)) :
    diffLoss F a b dt dx uCurr uNext uB = 0 ↔
      (∀ x ∈ Icc a b, diffResidual F dt dx uCurr uNext x = 0) ∧
        uNext a = uB a ∧ uNext b = uB b := by
  have hint_nn : 0 ≤ ∫ x in a..b, ‖diffResidual F dt dx uCurr uNext x‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hbd_nn : 0 ≤ ‖uNext a - uB a‖ ^ 2 + ‖uNext b - uB b‖ ^ 2 := by positivity
  rw [diffLoss_def, add_eq_zero_iff_of_nonneg hint_nn hbd_nn,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero]
  have hint_iff :
      (∫ x in a..b, ‖diffResidual F dt dx uCurr uNext x‖ ^ 2) = 0 ↔
        ∀ x ∈ Icc a b, diffResidual F dt dx uCurr uNext x = 0 := by
    constructor
    · intro hint0 x hx
      by_contra hne
      have hpos_val : 0 < ‖diffResidual F dt dx uCurr uNext x‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hpos_int : 0 < ∫ y in a..b, ‖diffResidual F dt dx uCurr uNext y‖ ^ 2 :=
        intervalIntegral.integral_pos hab hcont (fun _ _ ↦ sq_nonneg _) ⟨x, hx, hpos_val⟩
      exact hpos_int.ne' hint0
    · intro hz
      have hzero : EqOn (fun y ↦ ‖diffResidual F dt dx uCurr uNext y‖ ^ 2) (fun _ ↦ (0 : ℝ))
          (uIcc a b) := by
        intro y hy
        rw [uIcc_of_le hab.le] at hy
        dsimp only
        rw [hz y hy, norm_zero]
        norm_num
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  exact and_congr_left' hint_iff

/-- Discrete collocation form of the repaired differential-form loss using
`NeuralNetwork.pinnLoss` (weighted with equal unit weights, physics residual `diffResidual`,
and `dirichletBoundaryLoss` on boundary points `pts_b`). -/
@[expose] noncomputable def diffLossDiscrete {m : ℕ} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (dt dx : ℝ) (uCurr : ℝ → EuclideanSpace ℝ (Fin m))
    (uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_p : ι_p → ℝ) (pts_b : ι_b → ℝ)
    (uNext : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  NeuralNetwork.pinnLoss 1 1 (fun v x ↦ diffResidual F dt dx uCurr v x) 0 id uB pts_p pts_b uNext

/-- Definitional unfolding of `diffLossDiscrete`. -/
lemma diffLossDiscrete_def {m : ℕ} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (dt dx : ℝ) (uCurr uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_p : ι_p → ℝ) (pts_b : ι_b → ℝ)
    (uNext : ℝ → EuclideanSpace ℝ (Fin m)) :
    diffLossDiscrete F dt dx uCurr uB pts_p pts_b uNext =
      NeuralNetwork.pinnLoss 1 1 (fun v x ↦ diffResidual F dt dx uCurr v x) 0 id uB
        pts_p pts_b uNext := rfl

/-- `diffLossDiscrete` is always nonnegative. -/
theorem diffLossDiscrete_nonneg {m : ℕ} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (dt dx : ℝ) (uCurr uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_p : ι_p → ℝ) (pts_b : ι_b → ℝ)
    (uNext : ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ diffLossDiscrete F dt dx uCurr uB pts_p pts_b uNext :=
  NeuralNetwork.pinnLoss_nonneg zero_le_one zero_le_one _ _ _ _ _ _ _

/-- On nonempty collocation and boundary grids, `diffLossDiscrete` vanishes iff `diffResidual`
vanishes at every interior collocation point and `uNext` matches `uB` at every boundary point. -/
theorem diffLossDiscrete_eq_zero_iff {m : ℕ} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    [Nonempty ι_p] [Nonempty ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (dt dx : ℝ) (uCurr uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_p : ι_p → ℝ) (pts_b : ι_b → ℝ)
    (uNext : ℝ → EuclideanSpace ℝ (Fin m)) :
    diffLossDiscrete F dt dx uCurr uB pts_p pts_b uNext = 0 ↔
      (∀ i, diffResidual F dt dx uCurr uNext (pts_p i) = 0) ∧
        (∀ j, uNext (pts_b j) = uB (pts_b j)) := by
  rw [diffLossDiscrete_def, NeuralNetwork.pinnLoss_eq_zero_iff zero_lt_one zero_lt_one]
  rfl

/-- Any `uNext` with zero collocation residual and matching boundary values is a global minimizer
of `diffLossDiscrete`. -/
theorem isMinOn_diffLossDiscrete_of_exact {m : ℕ} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (dt dx : ℝ) (uCurr uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_p : ι_p → ℝ) (pts_b : ι_b → ℝ)
    {uNext : ℝ → EuclideanSpace ℝ (Fin m)}
    (hp : ∀ i, diffResidual F dt dx uCurr uNext (pts_p i) = 0)
    (hb : ∀ j, uNext (pts_b j) = uB (pts_b j)) :
    IsMinOn (diffLossDiscrete F dt dx uCurr uB pts_p pts_b) univ uNext :=
  NeuralNetwork.isMinOn_pinnLoss_of_exact zero_le_one zero_le_one _ _ _ _ _ _ hp hb

/-- First-order $O(\Delta t + \Delta x)$ consistency of the repaired differential-form residual
`diffResidual` for smooth solutions of `IsConservationSystemSolution F Ω I u`: if `0 < dt`,
`0 < dx`, `x ∈ Ω`, `t + dt ∈ I`, `τ ↦ u x τ` has second-derivative bound `M_tt` on `[t, t + dt]`,
and `y ↦ F (u y (t + dt))` has second-derivative bound `M_xx` on `[x - dx, x]`, then
`‖diffResidual F dt dx (fun y ↦ u y t) (fun y ↦ u y (t + dt)) x‖ ≤
  (3 / 2 * M_tt) * dt + (M_xx / 2) * dx`.
(The factor `3 / 2 * M_tt` combines `M_tt / 2` from the forward Euler step relative to `u_t x t`
with `M_tt` from shifting `u_t` from `t` to `t + dt`, where the spatial flux derivative is
evaluated.) -/
theorem norm_diffResidual_le_of_isConservationSystemSolution {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Ω I : Set ℝ} {u ut utt : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    {fx fxx : ℝ → EuclideanSpace ℝ (Fin m)}
    {x t dt dx M_tt M_xx : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx)
    (hx : x ∈ Ω) (ht_next : t + dt ∈ I)
    (hsol : IsConservationSystemSolution F Ω I u)
    (hu : ∀ τ ∈ Icc t (t + dt), HasDerivAt (fun s ↦ u x s) (ut x τ) τ)
    (hut : ∀ τ ∈ Icc t (t + dt), HasDerivAt (fun s ↦ ut x s) (utt x τ) τ)
    (hM_t : ∀ τ ∈ Icc t (t + dt), ‖utt x τ‖ ≤ M_tt)
    (hF : ∀ y ∈ Icc (x - dx) x, HasDerivAt (fun z ↦ F (u z (t + dt))) (fx y) y)
    (hFx : ∀ y ∈ Icc (x - dx) x, HasDerivAt fx (fxx y) y)
    (hM_x : ∀ y ∈ Icc (x - dx) x, ‖fxx y‖ ≤ M_xx) :
    ‖diffResidual F dt dx (fun y ↦ u y t) (fun y ↦ u y (t + dt)) x‖ ≤
      (3 / 2 * M_tt) * dt + (M_xx / 2) * dx := by
  have hle_t : t ≤ t + dt := by linarith
  have hpde := (hsol x hx (t + dt) ht_next).2.2
  have hut_next : deriv (fun τ ↦ u x τ) (t + dt) = ut x (t + dt) :=
    (hu (t + dt) (right_mem_Icc.mpr hle_t)).deriv
  have hfx_x : deriv (fun y ↦ F (u y (t + dt))) x = fx x :=
    (hF x (right_mem_Icc.mpr (by linarith))).deriv
  have hcancel : ut x (t + dt) + fx x = 0 := by
    rw [← hut_next, ← hfx_x]
    exact hpde
  have ht_shift : ‖ut x t - ut x (t + dt)‖ ≤ M_tt * dt := by
    have hmv := (convex_Icc t (t + dt)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hut r hr).hasDerivWithinAt) hM_t
      (right_mem_Icc.mpr hle_t) (left_mem_Icc.mpr hle_t)
    have hdist : ‖t - (t + dt)‖ = dt := by
      rw [show t - (t + dt) = -dt by ring, norm_neg, Real.norm_of_nonneg hdt.le]
    rw [hdist, mul_comm] at hmv
    exact hmv.trans_eq (mul_comm _ _)
  have hbd_t := norm_forwardTimeDiff_sub_deriv_le hdt hu hut hM_t
  have hbd_x := norm_backwardSpaceDiff_sub_deriv_le hdx hF hFx hM_x
  have hsplit : diffResidual F dt dx (fun y ↦ u y t) (fun y ↦ u y (t + dt)) x =
      (forwardTimeDiff dt (u x t) (u x (t + dt)) - ut x t) +
      (ut x t - ut x (t + dt)) +
      (backwardSpaceDiff dx F (fun y ↦ u y (t + dt)) x - fx x) := by
    have hzero : -ut x (t + dt) - fx x = 0 := by
      have : -ut x (t + dt) - fx x = -(ut x (t + dt) + fx x) := by abel
      rw [this, hcancel, neg_zero]
    rw [diffResidual_apply]
    calc
      forwardTimeDiff dt (u x t) (u x (t + dt)) +
          backwardSpaceDiff dx F (fun y ↦ u y (t + dt)) x
          = forwardTimeDiff dt (u x t) (u x (t + dt)) +
            backwardSpaceDiff dx F (fun y ↦ u y (t + dt)) x + (-ut x (t + dt) - fx x) := by
            rw [hzero, add_zero]
      _ = (forwardTimeDiff dt (u x t) (u x (t + dt)) - ut x t) +
            (ut x t - ut x (t + dt)) +
            (backwardSpaceDiff dx F (fun y ↦ u y (t + dt)) x - fx x) := by abel
  rw [hsplit]
  have htri1 :
      ‖(forwardTimeDiff dt (u x t) (u x (t + dt)) - ut x t) + (ut x t - ut x (t + dt)) +
          (backwardSpaceDiff dx F (fun y ↦ u y (t + dt)) x - fx x)‖ ≤
        ‖(forwardTimeDiff dt (u x t) (u x (t + dt)) - ut x t) + (ut x t - ut x (t + dt))‖ +
          ‖backwardSpaceDiff dx F (fun y ↦ u y (t + dt)) x - fx x‖ :=
    norm_add_le _ _
  have htri2 :
      ‖(forwardTimeDiff dt (u x t) (u x (t + dt)) - ut x t) + (ut x t - ut x (t + dt))‖ ≤
        ‖forwardTimeDiff dt (u x t) (u x (t + dt)) - ut x t‖ + ‖ut x t - ut x (t + dt)‖ :=
    norm_add_le _ _
  linarith

end DifferentialForm

/-! ### 3. Recurrent Time-Stepping Rollout (Algorithm 1) -/

section RecurrentRollout

/-- Recurrent time-stepping rollout of Algorithm 1: starting from initial tensor `u₀`, advances
at step `k` via the trained operator `step k`. -/
@[expose]
def fdNetRollout {State : Type*} (step : ℕ → State → State) (u₀ : State) : ℕ → State
  | 0 => u₀
  | k + 1 => step k (fdNetRollout step u₀ k)

@[simp, grind =]
lemma fdNetRollout_zero {State : Type*} (step : ℕ → State → State) (u₀ : State) :
    fdNetRollout step u₀ 0 = u₀ := rfl

@[simp, grind =]
lemma fdNetRollout_succ {State : Type*} (step : ℕ → State → State) (u₀ : State) (k : ℕ) :
    fdNetRollout step u₀ (k + 1) = step k (fdNetRollout step u₀ k) := rfl

/-- When the same network operator `N` is reused across all steps, `fdNetRollout` reduces to
`N^[k] u₀`. -/
theorem fdNetRollout_const_eq_iterate {State : Type*} (N : State → State) (u₀ : State) :
    ∀ k : ℕ, fdNetRollout (fun _ ↦ N) u₀ k = N^[k] u₀
  | 0 => rfl
  | k + 1 => by
    rw [fdNetRollout_succ, fdNetRollout_const_eq_iterate N u₀ k, Function.iterate_succ_apply']

/-- Discrete Grönwall error-accumulation bound for Algorithm 1: if each step operator `step k` is
`L`-Lipschitz (`0 ≤ L`) and has one-step local truncation error `≤ ε` against `uExact`, then
`‖fdNetRollout step u₀ k - uExact k‖ ≤ L ^ k * ‖u₀ - uExact 0‖ + ε * ∑ j ∈ Finset.range k, L ^ j`.
-/
theorem norm_fdNetRollout_sub_le {State : Type*} [NormedAddCommGroup State]
    (step : ℕ → State → State) (u₀ : State) (uExact : ℕ → State) {L ε : ℝ}
    (hL : 0 ≤ L)
    (hlip : ∀ k x y, ‖step k x - step k y‖ ≤ L * ‖x - y‖)
    (htrunc : ∀ k, ‖step k (uExact k) - uExact (k + 1)‖ ≤ ε) :
    ∀ k : ℕ,
      ‖fdNetRollout step u₀ k - uExact k‖ ≤
        L ^ k * ‖u₀ - uExact 0‖ + ε * ∑ j ∈ Finset.range k, L ^ j
  | 0 => by simp
  | k + 1 => by
    have ih := norm_fdNetRollout_sub_le step u₀ uExact hL hlip htrunc k
    rw [fdNetRollout_succ, Finset.sum_range_succ']
    have hstep :
        ‖step k (fdNetRollout step u₀ k) - uExact (k + 1)‖ ≤
          ‖step k (fdNetRollout step u₀ k) - step k (uExact k)‖ +
            ‖step k (uExact k) - uExact (k + 1)‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (step k (fdNetRollout step u₀ k) - step k (uExact k))
          (step k (uExact k) - uExact (k + 1))
    calc
      ‖step k (fdNetRollout step u₀ k) - uExact (k + 1)‖
          ≤ L * ‖fdNetRollout step u₀ k - uExact k‖ + ε :=
            hstep.trans (add_le_add (hlip k _ _) (htrunc k))
      _ ≤ L * (L ^ k * ‖u₀ - uExact 0‖ + ε * ∑ j ∈ Finset.range k, L ^ j) + ε := by
            gcongr
      _ = L ^ (k + 1) * ‖u₀ - uExact 0‖ +
            ε * (∑ j ∈ Finset.range k, L ^ (j + 1) + L ^ 0) := by
            rw [Finset.mul_sum, pow_succ', pow_zero]
            have hpow : ∑ i ∈ Finset.range k, L ^ i * L = ∑ j ∈ Finset.range k, L ^ (j + 1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [pow_succ]
            have hpow' : (∑ i ∈ Finset.range k, L * (ε * L ^ i)) =
                ε * ∑ j ∈ Finset.range k, L ^ (j + 1) := by
              calc
                ∑ i ∈ Finset.range k, L * (ε * L ^ i)
                    = ∑ i ∈ Finset.range k, ε * (L ^ i * L) := by
                      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
                _ = ε * ∑ i ∈ Finset.range k, L ^ i * L := (Finset.mul_sum _ _ _).symm
                _ = ε * ∑ j ∈ Finset.range k, L ^ (j + 1) := by rw [hpow]
            rw [mul_add, Finset.mul_sum]
            rw [hpow']
            ring

end RecurrentRollout

/-! ### 4. Exact Integral Form of Conservation Laws (Eq. (16)) -/

section IntegralConservation

/-- Exact space-time control-volume conservation residual (Eq. (16)):
$\int_{x_1}^{x_2} u(x, t_2)\,dx - \int_{x_1}^{x_2} u(x, t_1)\,dx -
\int_{t_1}^{t_2} F(u(x_1, t))\,dt + \int_{t_1}^{t_2} F(u(x_2, t))\,dt$. -/
@[expose] noncomputable def integralConservationResidual {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m))
    (x₁ x₂ t₁ t₂ : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦
    (∫ x in x₁..x₂, u x t₂ i) - (∫ x in x₁..x₂, u x t₁ i) -
      (∫ t in t₁..t₂, F (u x₁ t) i) + (∫ t in t₁..t₂, F (u x₂ t) i)

/-- Definitional unfolding of `integralConservationResidual`. -/
lemma integralConservationResidual_def {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m))
    (x₁ x₂ t₁ t₂ : ℝ) :
    integralConservationResidual F u x₁ x₂ t₁ t₂ =
      WithLp.toLp 2 fun i : Fin m ↦
        (∫ x in x₁..x₂, u x t₂ i) - (∫ x in x₁..x₂, u x t₁ i) -
          (∫ t in t₁..t₂, F (u x₁ t) i) + (∫ t in t₁..t₂, F (u x₂ t) i) := rfl

/-- Coordinate evaluation of `integralConservationResidual`. -/
@[simp, grind =]
lemma integralConservationResidual_apply {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m))
    (x₁ x₂ t₁ t₂ : ℝ) (i : Fin m) :
    integralConservationResidual F u x₁ x₂ t₁ t₂ i =
      (∫ x in x₁..x₂, u x t₂ i) - (∫ x in x₁..x₂, u x t₁ i) -
        (∫ t in t₁..t₂, F (u x₁ t) i) + (∫ t in t₁..t₂, F (u x₂ t) i) := rfl

/-- Exact integral form of the conservation law (Eq. (16)): every smooth classical solution
`u` of `IsConservationSystemSolution F (Icc A B) (Icc t₁ t₂) u` (`t₁ < t₂`, `x₁, x₂ ∈ [A, B]`)
satisfies `integralConservationResidual F u x₁ x₂ t₁ t₂ = 0`. -/
theorem integralConservationLaw_of_isConservationSystemSolution {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} {A B x₁ x₂ t₁ t₂ : ℝ}
    (ht : t₁ < t₂) (hx₁ : x₁ ∈ Icc A B) (hx₂ : x₂ ∈ Icc A B)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Icc t₁ t₂ ×ˢ Icc A B))
    (hFu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F (u p.2 p.1)) (Icc t₁ t₂ ×ˢ Icc A B))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.2 τ) p.1)
      (Icc t₁ t₂ ×ˢ Icc A B))
    (hsol : IsConservationSystemSolution F (Icc A B) (Icc t₁ t₂) u) :
    integralConservationResidual F u x₁ x₂ t₁ t₂ = 0 := by
  ext i
  rw [integralConservationResidual_apply, PiLp.zero_apply]
  let ui : ℝ × ℝ → ℝ := fun q ↦ u q.2 q.1 i
  let Fui : ℝ × ℝ → ℝ := fun q ↦ F (u q.2 q.1) i
  have hui_cont : ContinuousOn ui (Icc t₁ t₂ ×ˢ Icc A B) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hu_cont
  have hFui_cont : ContinuousOn Fui (Icc t₁ t₂ ×ˢ Icc A B) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hFu_cont
  have huit_deriv : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B,
      HasDerivAt (fun s ↦ ui (s, x)) (deriv (fun τ ↦ u x τ) t i) t := by
    intro t ht_mem x hx_mem
    have hdt := (hsol x hx_mem t ht_mem).1.hasDerivAt
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hdt
  have huit_eq : EqOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ui (s, p.2)) p.1)
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.2 τ) p.1 i) (Icc t₁ t₂ ×ˢ Icc A B) := by
    intro p hp
    exact (huit_deriv p.1 hp.1 p.2 hp.2).deriv
  have huit_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ui (s, p.2)) p.1)
      (Icc t₁ t₂ ×ˢ Icc A B) :=
    ((EuclideanSpace.proj i).continuous.comp_continuousOn hut_cont).congr huit_eq
  have hcoord := hsol.coord_pde i
  have hswap : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) (Icc A B ×ˢ Icc t₁ t₂)
      (Icc t₁ t₂ ×ˢ Icc A B) := fun _ hp ↦ ⟨hp.2, hp.1⟩
  let uCoord : ℝ → ℝ → ℝ := fun x t ↦ u x t i
  let utCoord : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun τ ↦ u x τ i) t
  let M : ℝ → ℝ := fun t ↦ ∫ x in x₁..x₂, uCoord x t
  have hF_cont : ContinuousOn (Function.uncurry uCoord) (Icc A B ×ˢ Icc t₁ t₂) :=
    hui_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap
  have hFt_cont : ContinuousOn (Function.uncurry utCoord) (Icc A B ×ˢ Icc t₁ t₂) := by
    have heq : EqOn (Function.uncurry utCoord)
        (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.1 τ) p.2 i) (Icc A B ×ˢ Icc t₁ t₂) := by
      intro p hp
      exact (huit_deriv p.2 hp.2 p.1 hp.1).deriv
    exact ((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hut_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap)).congr heq
  have hM_cont : ContinuousOn M (Icc t₁ t₂) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hF_cont continuousOn_const
      continuousOn_const (fun _ _ ↦ hx₁) (fun _ _ ↦ hx₂)
  let g : ℝ → ℝ := fun t ↦ F (u x₁ t) i - F (u x₂ t) i
  have hM_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt M (g t) (Icc t₁ t₂) t := by
    intro t ht_mem
    have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      hF_cont hFt_cont
      (fun x hx τ hτ ↦ by
        change HasDerivWithinAt (fun s ↦ ui (s, x)) (utCoord x τ) (Icc t₁ t₂) τ
        have heq_pt : (deriv (fun r ↦ u x r) τ).ofLp i = utCoord x τ := by
          exact (huit_eq (show (τ, x) ∈ Icc t₁ t₂ ×ˢ Icc A B from ⟨hτ, hx⟩)).symm
        exact ((huit_deriv τ hτ x hx).congr_deriv heq_pt).hasDerivWithinAt)
      ht_mem
      (Filter.Eventually.of_forall fun _ ↦ hx₁)
      (Filter.Eventually.of_forall fun _ ↦ hx₂)
      (hasDerivWithinAt_const t _ x₁)
      (hasDerivWithinAt_const t _ x₂)
    have hflux_int : (∫ x in x₁..x₂, utCoord x t) =
        -(F (u x₂ t) i - F (u x₁ t) i) := by
      have hderiv_flux : ∀ x ∈ uIcc x₁ x₂,
          HasDerivAt (fun y ↦ -(F (u y t) i)) (utCoord x t) x := by
        intro x hx_mem
        obtain ⟨_, hfx, hpde⟩ := hcoord x (uIcc_subset_Icc hx₁ hx₂ hx_mem) t ht_mem
        dsimp only [utCoord]
        exact hfx.hasDerivAt.neg.congr_deriv (by linarith)
      have hFt_int := intervalIntegral.intervalIntegrable_slice_left hFt_cont hx₁ hx₂ ht_mem
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_flux hFt_int
      linarith
    refine hleib.congr_deriv ?_
    simp only [mul_zero, sub_zero, zero_add]
    dsimp only [g]
    rw [hflux_int]
    ring
  have hg₁_int : IntervalIntegrable (fun t ↦ F (u x₁ t) i) volume t₁ t₂ :=
    (hFui_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht_mem ↦ ⟨ht_mem, hx₁⟩).intervalIntegrable_of_Icc ht.le
  have hg₂_int : IntervalIntegrable (fun t ↦ F (u x₂ t) i) volume t₁ t₂ :=
    (hFui_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht_mem ↦ ⟨ht_mem, hx₂⟩).intervalIntegrable_of_Icc ht.le
  have hM_ftc : ∫ t in t₁..t₂, g t = M t₂ - M t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le hM_cont
      (fun t ht_mem ↦ (hM_deriv t (Ioo_subset_Icc_self ht_mem)).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (Icc_mem_nhds ht_mem.1 ht_mem.2)))
      (hg₁_int.sub hg₂_int)
  rw [intervalIntegral.integral_sub hg₁_int hg₂_int] at hM_ftc
  dsimp only [M, uCoord] at hM_ftc
  linarith

/-- Scalar specialization (`m = 1`): `TauCeti.PDE.trapezoidBoundaryFlux` on a vertical rectangle
`[t₁, t₂] × [x₁, x₂]` equals the first coordinate of `integralConservationResidual`. -/
theorem trapezoidBoundaryFlux_rect_eq_integralConservationResidual
    (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₁ x₂ t₁ t₂ : ℝ) :
    TauCeti.PDE.trapezoidBoundaryFlux f (fun q ↦ u q.2 q.1) t₁ t₂ x₁ x₁ x₂ x₂ =
      integralConservationResidual
        (fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f (v 0)))
        (fun x t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u x t)) x₁ x₂ t₁ t₂ 0 := by
  rw [TauCeti.PDE.trapezoidBoundaryFlux_def, integralConservationResidual_apply]
  simp only [sub_self, zero_div, mul_zero, sub_zero]
  rw [show (∫ x in x₁..x₂, (WithLp.toLp 2 fun _ : Fin 1 ↦ u x t₂).ofLp 0) =
        ∫ x in x₁..x₂, u x t₂ from rfl,
      show (∫ x in x₁..x₂, (WithLp.toLp 2 fun _ : Fin 1 ↦ u x t₁).ofLp 0) =
        ∫ x in x₁..x₂, u x t₁ from rfl,
      show (∫ t in t₁..t₂, (WithLp.toLp 2 fun _ : Fin 1 ↦
          f ((WithLp.toLp 2 fun _ : Fin 1 ↦ u x₁ t).ofLp 0)).ofLp 0) =
        ∫ t in t₁..t₂, f (u x₁ t) from rfl,
      show (∫ t in t₁..t₂, (WithLp.toLp 2 fun _ : Fin 1 ↦
          f ((WithLp.toLp 2 fun _ : Fin 1 ↦ u x₂ t).ofLp 0)).ofLp 0) =
        ∫ t in t₁..t₂, f (u x₂ t) from rfl]
  ring_nf

end IntegralConservation

/-! ### 5. Trapezoidal Integral Cell Loss and Second-Order Consistency -/

section IntegralCellLoss

/-- Trapezoidal space-time cell residual `l_k` on a cell `[x_k, x_{k+1}] × [t_n, t_{n+1}]`
(Eq. (17)):
$\frac{\Delta x}{2}(u_{01} + u_{11}) - \frac{\Delta x}{2}(u_{00} + u_{10}) -
\frac{\Delta t}{2}(F(u_{00}) + F(u_{01})) + \frac{\Delta t}{2}(F(u_{10}) + F(u_{11}))$. -/
@[expose] noncomputable def integralCellResidual {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (dx dt : ℝ) (u₀₀ u₁₀ u₀₁ u₁₁ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  ((1 / 2 : ℝ) * dx) • (u₀₁ + u₁₁) - ((1 / 2 : ℝ) * dx) • (u₀₀ + u₁₀) -
    ((1 / 2 : ℝ) * dt) • (F u₀₀ + F u₀₁) + ((1 / 2 : ℝ) * dt) • (F u₁₀ + F u₁₁)

/-- Definitional unfolding of `integralCellResidual`. -/
lemma integralCellResidual_def {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (dx dt : ℝ) (u₀₀ u₁₀ u₀₁ u₁₁ : EuclideanSpace ℝ (Fin m)) :
    integralCellResidual F dx dt u₀₀ u₁₀ u₀₁ u₁₁ =
      ((1 / 2 : ℝ) * dx) • (u₀₁ + u₁₁) - ((1 / 2 : ℝ) * dx) • (u₀₀ + u₁₀) -
        ((1 / 2 : ℝ) * dt) • (F u₀₀ + F u₀₁) + ((1 / 2 : ℝ) * dt) • (F u₁₀ + F u₁₁) := rfl

/-- Coordinate evaluation of `integralCellResidual`. -/
@[simp, grind =]
lemma integralCellResidual_apply {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (dx dt : ℝ) (u₀₀ u₁₀ u₀₁ u₁₁ : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    integralCellResidual F dx dt u₀₀ u₁₀ u₀₁ u₁₁ i =
      (1 / 2 : ℝ) * dx * (u₀₁ i + u₁₁ i) - (1 / 2 : ℝ) * dx * (u₀₀ i + u₁₀ i) -
        (1 / 2 : ℝ) * dt * (F u₀₀ i + F u₀₁ i) + (1 / 2 : ℝ) * dt * (F u₁₀ i + F u₁₁ i) := by
  rw [integralCellResidual_def]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- Exact bridge between each coordinate of `integralCellResidual` and
`intervalIntegral.trapezoidalRule`. -/
theorem integralCellResidual_apply_eq_trapezoidalRule {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m))
    (x₀ x₁ t₀ t₁ : ℝ) (i : Fin m) :
    integralCellResidual F (x₁ - x₀) (t₁ - t₀) (u x₀ t₀) (u x₁ t₀) (u x₀ t₁) (u x₁ t₁) i =
      intervalIntegral.trapezoidalRule (fun x ↦ u x t₁ i) x₀ x₁ -
        intervalIntegral.trapezoidalRule (fun x ↦ u x t₀ i) x₀ x₁ -
        intervalIntegral.trapezoidalRule (fun t ↦ F (u x₀ t) i) t₀ t₁ +
        intervalIntegral.trapezoidalRule (fun t ↦ F (u x₁ t) i) t₀ t₁ := by
  rw [integralCellResidual_def, PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply]
  simp only [intervalIntegral.trapezoidalRule_def, smul_eq_mul]
  ring

/-- Global discrete mass conservation: summing `integralCellResidual` across a uniform `n`-panel
mesh on `[a, b]` telescopes the interior vertical fluxes and reproduces the composite trapezoidal
spatial mass change minus boundary fluxes. -/
theorem sum_integralCellResidual_eq_compositeTrapezoidal {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a b t₀ t₁ : ℝ) {n : ℕ} (hn : n ≠ 0)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ k ∈ Finset.range n,
      integralCellResidual F
        (intervalIntegral.trapezoidalStep a b n) (t₁ - t₀)
        (u (intervalIntegral.trapezoidalNode a b n k) t₀)
        (u (intervalIntegral.trapezoidalNode a b n (k + 1)) t₀)
        (u (intervalIntegral.trapezoidalNode a b n k) t₁)
        (u (intervalIntegral.trapezoidalNode a b n (k + 1)) t₁)) i =
      intervalIntegral.compositeTrapezoidal (fun x ↦ u x t₁ i) a b n -
        intervalIntegral.compositeTrapezoidal (fun x ↦ u x t₀ i) a b n -
        intervalIntegral.trapezoidalRule (fun t ↦ F (u a t) i) t₀ t₁ +
        intervalIntegral.trapezoidalRule (fun t ↦ F (u b t) i) t₀ t₁ := by
  let x : ℕ → ℝ := intervalIntegral.trapezoidalNode a b n
  have hsum_coord : ∀ (S : Finset ℕ) (g : ℕ → EuclideanSpace ℝ (Fin m)),
      (∑ k ∈ S, g k) i = ∑ k ∈ S, g k i := fun S g ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_coord]
  have hterm : ∀ k ∈ Finset.range n,
      integralCellResidual F (intervalIntegral.trapezoidalStep a b n) (t₁ - t₀)
          (u (x k) t₀) (u (x (k + 1)) t₀) (u (x k) t₁) (u (x (k + 1)) t₁) i =
        (intervalIntegral.trapezoidalRule (fun y ↦ u y t₁ i) (x k) (x (k + 1)) -
          intervalIntegral.trapezoidalRule (fun y ↦ u y t₀ i) (x k) (x (k + 1))) +
        (intervalIntegral.trapezoidalRule (fun t ↦ F (u (x (k + 1)) t) i) t₀ t₁ -
          intervalIntegral.trapezoidalRule (fun t ↦ F (u (x k) t) i) t₀ t₁) := by
    intro k _
    have hstep : intervalIntegral.trapezoidalStep a b n = x (k + 1) - x k :=
      (intervalIntegral.trapezoidalNode_succ_sub a b n k).symm
    rw [hstep, integralCellResidual_apply_eq_trapezoidalRule]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_range_sub
      (fun k ↦ intervalIntegral.trapezoidalRule (fun t ↦ F (u (x k) t) i) t₀ t₁) n]
  simp only [intervalIntegral.compositeTrapezoidal_def, x,
    intervalIntegral.trapezoidalNode_zero, intervalIntegral.trapezoidalNode_self a b hn]
  ring

/-- Total integral-form loss on a uniform `n`-cell grid `x_k = a + k * dx` (Eq. (18)):
`∑ k < n, ‖l_k‖^2 + ∑ j, ‖uNext (pts_b j) - uB (pts_b j)‖^2`, evaluating both cell residuals
and boundary penalties on the same predicted spatial profile `uNext`. -/
@[expose] noncomputable def integralTotalLoss {m : ℕ} {ι_b : Type*} [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a : ℝ) (n : ℕ) (dx dt : ℝ)
    (uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_b : ι_b → ℝ) : ℝ :=
  (∑ k ∈ Finset.range n,
      ‖integralCellResidual F dx dt
        (uCurr (a + (k : ℝ) * dx)) (uCurr (a + ((k + 1 : ℕ) : ℝ) * dx))
        (uNext (a + (k : ℝ) * dx)) (uNext (a + ((k + 1 : ℕ) : ℝ) * dx))‖ ^ 2) +
    ∑ j : ι_b, ‖uNext (pts_b j) - uB (pts_b j)‖ ^ 2

/-- Definitional unfolding of `integralTotalLoss`. -/
lemma integralTotalLoss_def {m : ℕ} {ι_b : Type*} [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a : ℝ) (n : ℕ) (dx dt : ℝ)
    (uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_b : ι_b → ℝ) :
    integralTotalLoss F a n dx dt uCurr uNext uB pts_b =
      (∑ k ∈ Finset.range n,
        ‖integralCellResidual F dx dt
          (uCurr (a + (k : ℝ) * dx)) (uCurr (a + ((k + 1 : ℕ) : ℝ) * dx))
          (uNext (a + (k : ℝ) * dx)) (uNext (a + ((k + 1 : ℕ) : ℝ) * dx))‖ ^ 2) +
      ∑ j : ι_b, ‖uNext (pts_b j) - uB (pts_b j)‖ ^ 2 := rfl

/-- `integralTotalLoss` is always nonnegative. -/
theorem integralTotalLoss_nonneg {m : ℕ} {ι_b : Type*} [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a : ℝ) (n : ℕ) (dx dt : ℝ)
    (uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_b : ι_b → ℝ) :
    0 ≤ integralTotalLoss F a n dx dt uCurr uNext uB pts_b := by
  rw [integralTotalLoss_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `integralTotalLoss` vanishes if and only if every cell residual vanishes and `uNext`
matches `uB` at all boundary points. -/
theorem integralTotalLoss_eq_zero_iff {m : ℕ} {ι_b : Type*} [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a : ℝ) (n : ℕ) (dx dt : ℝ)
    (uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_b : ι_b → ℝ) :
    integralTotalLoss F a n dx dt uCurr uNext uB pts_b = 0 ↔
      (∀ k < n,
        integralCellResidual F dx dt
          (uCurr (a + (k : ℝ) * dx)) (uCurr (a + ((k + 1 : ℕ) : ℝ) * dx))
          (uNext (a + (k : ℝ) * dx)) (uNext (a + ((k + 1 : ℕ) : ℝ) * dx)) = 0) ∧
        (∀ j, uNext (pts_b j) = uB (pts_b j)) := by
  have hcell_nn : 0 ≤ ∑ k ∈ Finset.range n,
      ‖integralCellResidual F dx dt
        (uCurr (a + (k : ℝ) * dx)) (uCurr (a + ((k + 1 : ℕ) : ℝ) * dx))
        (uNext (a + (k : ℝ) * dx)) (uNext (a + ((k + 1 : ℕ) : ℝ) * dx))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbc_nn : 0 ≤ ∑ j : ι_b, ‖uNext (pts_b j) - uB (pts_b j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [integralTotalLoss_def, add_eq_zero_iff_of_nonneg hcell_nn hbc_nn,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_range, Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- Any predicted field `uNext` with zero cell residuals on `k < n` and matching boundary values
on `pts_b` is a global minimizer (`IsMinOn ... univ`) of `integralTotalLoss`. -/
theorem isMinOn_integralTotalLoss_of_exact {m : ℕ} {ι_b : Type*} [Fintype ι_b]
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a : ℝ) (n : ℕ) (dx dt : ℝ)
    (uCurr uB : ℝ → EuclideanSpace ℝ (Fin m)) (pts_b : ι_b → ℝ)
    {uNext : ℝ → EuclideanSpace ℝ (Fin m)}
    (hcell : ∀ k < n,
      integralCellResidual F dx dt
        (uCurr (a + (k : ℝ) * dx)) (uCurr (a + ((k + 1 : ℕ) : ℝ) * dx))
        (uNext (a + (k : ℝ) * dx)) (uNext (a + ((k + 1 : ℕ) : ℝ) * dx)) = 0)
    (hbc : ∀ j, uNext (pts_b j) = uB (pts_b j)) :
    IsMinOn (fun v ↦ integralTotalLoss F a n dx dt uCurr v uB pts_b) univ uNext := by
  intro v _
  have hu : integralTotalLoss F a n dx dt uCurr uNext uB pts_b = 0 :=
    (integralTotalLoss_eq_zero_iff F a n dx dt uCurr uNext uB pts_b).mpr ⟨hcell, hbc⟩
  dsimp only [Set.mem_ofPred_eq]
  rw [hu]
  exact integralTotalLoss_nonneg F a n dx dt uCurr v uB pts_b

/-- Global discrete mass conservation for any zero-loss prediction of `integralTotalLoss` on a
uniform `n`-panel partition of `[a, b]` (`n ≠ 0`, `dx = trapezoidalStep a b n`): the composite
trapezoidal spatial mass change equals the trapezoidal boundary flux difference. -/
theorem integralTotalLoss_eq_zero_compositeTrapezoidal {m : ℕ} {ι_b : Type*} [Fintype ι_b]
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a b dt : ℝ} {n : ℕ} (hn : n ≠ 0)
    {uCurr uNext uB : ℝ → EuclideanSpace ℝ (Fin m)} {pts_b : ι_b → ℝ}
    (hloss : integralTotalLoss F a n (intervalIntegral.trapezoidalStep a b n) dt
      uCurr uNext uB pts_b = 0) (i : Fin m) :
    intervalIntegral.compositeTrapezoidal (fun x ↦ uNext x i) a b n -
        intervalIntegral.compositeTrapezoidal (fun x ↦ uCurr x i) a b n -
        ((1 / 2 : ℝ) * dt) * (F (uCurr a) i + F (uNext a) i) +
        ((1 / 2 : ℝ) * dt) * (F (uCurr b) i + F (uNext b) i) = 0 := by
  have hzero := (integralTotalLoss_eq_zero_iff F a n
    (intervalIntegral.trapezoidalStep a b n) dt uCurr uNext uB pts_b).mp hloss
  let uPair : ℝ → ℝ → EuclideanSpace ℝ (Fin m) := fun x t ↦ if t = 0 then uCurr x else uNext x
  have hsum_zero : (∑ k ∈ Finset.range n,
      integralCellResidual F (intervalIntegral.trapezoidalStep a b n) (1 - 0)
        (uPair (intervalIntegral.trapezoidalNode a b n k) 0)
        (uPair (intervalIntegral.trapezoidalNode a b n (k + 1)) 0)
        (uPair (intervalIntegral.trapezoidalNode a b n k) 1)
        (uPair (intervalIntegral.trapezoidalNode a b n (k + 1)) 1)) i =
      intervalIntegral.compositeTrapezoidal (fun x ↦ uNext x i) a b n -
        intervalIntegral.compositeTrapezoidal (fun x ↦ uCurr x i) a b n -
        intervalIntegral.trapezoidalRule (fun t ↦ F (uPair a t) i) 0 1 +
        intervalIntegral.trapezoidalRule (fun t ↦ F (uPair b t) i) 0 1 := by
    have h := sum_integralCellResidual_eq_compositeTrapezoidal F a b 0 1 hn uPair i
    simpa only [uPair, one_ne_zero, ↓reduceIte] using h
  have hcell_dt : ∀ k < n,
      integralCellResidual F (intervalIntegral.trapezoidalStep a b n) dt
        (uCurr (intervalIntegral.trapezoidalNode a b n k))
        (uCurr (intervalIntegral.trapezoidalNode a b n (k + 1)))
        (uNext (intervalIntegral.trapezoidalNode a b n k))
        (uNext (intervalIntegral.trapezoidalNode a b n (k + 1))) = 0 := fun k hk ↦ by
    simpa only [intervalIntegral.trapezoidalNode_def] using hzero.1 k hk
  have hsum_dt : (∑ k ∈ Finset.range n,
      integralCellResidual F (intervalIntegral.trapezoidalStep a b n) dt
        (uCurr (intervalIntegral.trapezoidalNode a b n k))
        (uCurr (intervalIntegral.trapezoidalNode a b n (k + 1)))
        (uNext (intervalIntegral.trapezoidalNode a b n k))
        (uNext (intervalIntegral.trapezoidalNode a b n (k + 1)))) i = 0 := by
    have hzero_sum : (∑ k ∈ Finset.range n,
        integralCellResidual F (intervalIntegral.trapezoidalStep a b n) dt
          (uCurr (intervalIntegral.trapezoidalNode a b n k))
          (uCurr (intervalIntegral.trapezoidalNode a b n (k + 1)))
          (uNext (intervalIntegral.trapezoidalNode a b n k))
          (uNext (intervalIntegral.trapezoidalNode a b n (k + 1)))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hcell_dt k (Finset.mem_range.mp hk)
    rw [hzero_sum, PiLp.zero_apply]
  have hsum_coord : ∀ (g : ℕ → EuclideanSpace ℝ (Fin m)),
      (∑ k ∈ Finset.range n, g k) i = ∑ k ∈ Finset.range n, g k i := by
    intro g
    classical
    induction Finset.range n using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_coord] at hsum_zero hsum_dt
  have hstep_sum : ∀ tStep : ℝ,
      (∑ k ∈ Finset.range n,
        integralCellResidual F (intervalIntegral.trapezoidalStep a b n) tStep
          (uCurr (intervalIntegral.trapezoidalNode a b n k))
          (uCurr (intervalIntegral.trapezoidalNode a b n (k + 1)))
          (uNext (intervalIntegral.trapezoidalNode a b n k))
          (uNext (intervalIntegral.trapezoidalNode a b n (k + 1))) i) =
      intervalIntegral.compositeTrapezoidal (fun x ↦ uNext x i) a b n -
        intervalIntegral.compositeTrapezoidal (fun x ↦ uCurr x i) a b n -
        ((1 / 2 : ℝ) * tStep) * (F (uCurr a) i + F (uNext a) i) +
        ((1 / 2 : ℝ) * tStep) * (F (uCurr b) i + F (uNext b) i) := by
    intro tStep
    have hterm : ∀ k ∈ Finset.range n,
        integralCellResidual F (intervalIntegral.trapezoidalStep a b n) tStep
          (uCurr (intervalIntegral.trapezoidalNode a b n k))
          (uCurr (intervalIntegral.trapezoidalNode a b n (k + 1)))
          (uNext (intervalIntegral.trapezoidalNode a b n k))
          (uNext (intervalIntegral.trapezoidalNode a b n (k + 1))) i =
        (intervalIntegral.trapezoidalRule (fun x ↦ uNext x i)
            (intervalIntegral.trapezoidalNode a b n k)
            (intervalIntegral.trapezoidalNode a b n (k + 1)) -
          intervalIntegral.trapezoidalRule (fun x ↦ uCurr x i)
            (intervalIntegral.trapezoidalNode a b n k)
            (intervalIntegral.trapezoidalNode a b n (k + 1))) +
        (((1 / 2 : ℝ) * tStep) *
            (F (uCurr (intervalIntegral.trapezoidalNode a b n (k + 1))) i +
              F (uNext (intervalIntegral.trapezoidalNode a b n (k + 1))) i) -
          ((1 / 2 : ℝ) * tStep) *
            (F (uCurr (intervalIntegral.trapezoidalNode a b n k)) i +
              F (uNext (intervalIntegral.trapezoidalNode a b n k)) i)) := by
      intro k _
      have hdx : intervalIntegral.trapezoidalStep a b n =
          intervalIntegral.trapezoidalNode a b n (k + 1) -
            intervalIntegral.trapezoidalNode a b n k :=
        (intervalIntegral.trapezoidalNode_succ_sub a b n k).symm
      rw [integralCellResidual_apply, hdx, intervalIntegral.trapezoidalRule_def,
        intervalIntegral.trapezoidalRule_def]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k ↦ ((1 / 2 : ℝ) * tStep) *
        (F (uCurr (intervalIntegral.trapezoidalNode a b n k)) i +
          F (uNext (intervalIntegral.trapezoidalNode a b n k)) i)) n,
      intervalIntegral.trapezoidalNode_zero, intervalIntegral.trapezoidalNode_self a b hn]
    rw [intervalIntegral.compositeTrapezoidal_def, intervalIntegral.compositeTrapezoidal_def]
    ring
  simpa only [hstep_sum dt] using hsum_dt

/-- Coordinatewise second-order $O(\Delta x^2 + \Delta t^2)$ consistency of the integral cell
residual `integralCellResidual` (Section 2.3.2): for an exact conservation-law solution on
`[x₁, x₂] × [t₁, t₂]` (`x₁ < x₂`, `t₁ < t₂`) whose spatial and temporal second derivatives satisfy
`|u_xx(x, t₂) i - u_xx(x, t₁) i| ≤ M_xxt * (t₂ - t₁)` and
`|(F∘u)_tt(x₂, t) i - (F∘u)_tt(x₁, t) i| ≤ M_xtt * (x₂ - x₁)`, the area-normalized residual
satisfies `|l_k i| / (Δx * Δt) ≤ (M_xxt / 12) * Δx^2 + (M_xtt / 12) * Δt^2`. -/
theorem abs_integralCellResidual_div_area_le {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    {x₁ x₂ t₁ t₂ M_xxt M_xtt : ℝ}
    (hx : x₁ < x₂) (ht : t₁ < t₂)
    (hcons : integralConservationResidual F u x₁ x₂ t₁ t₂ = 0)
    (i : Fin m)
    (hu₁_int : IntervalIntegrable (fun x ↦ u x t₁ i) volume x₁ x₂)
    (hu₂_int : IntervalIntegrable (fun x ↦ u x t₂ i) volume x₁ x₂)
    (hF₁_int : IntervalIntegrable (fun t ↦ F (u x₁ t) i) volume t₁ t₂)
    (hF₂_int : IntervalIntegrable (fun t ↦ F (u x₂ t) i) volume t₁ t₂)
    {ux_diff uxx_diff : ℝ → ℝ}
    (hux : ∀ x ∈ Icc x₁ x₂, HasDerivAt (fun y ↦ u y t₂ i - u y t₁ i) (ux_diff x) x)
    (huxx : ∀ x ∈ Icc x₁ x₂, HasDerivAt ux_diff (uxx_diff x) x)
    (huxx_int : IntervalIntegrable uxx_diff volume x₁ x₂)
    (hM_xxt : ∀ x ∈ Icc x₁ x₂, |uxx_diff x| ≤ M_xxt * (t₂ - t₁))
    {ft_diff ftt_diff : ℝ → ℝ}
    (hft : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s ↦ F (u x₂ s) i - F (u x₁ s) i) (ft_diff t) t)
    (hftt : ∀ t ∈ Icc t₁ t₂, HasDerivAt ft_diff (ftt_diff t) t)
    (hftt_int : IntervalIntegrable ftt_diff volume t₁ t₂)
    (hM_xtt : ∀ t ∈ Icc t₁ t₂, |ftt_diff t| ≤ M_xtt * (x₂ - x₁)) :
    |integralCellResidual F (x₂ - x₁) (t₂ - t₁) (u x₁ t₁) (u x₂ t₁) (u x₁ t₂) (u x₂ t₂) i| /
        ((x₂ - x₁) * (t₂ - t₁)) ≤
      (M_xxt / 12) * (x₂ - x₁) ^ 2 + (M_xtt / 12) * (t₂ - t₁) ^ 2 := by
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
  have harea : 0 < (x₂ - x₁) * (t₂ - t₁) := mul_pos hdx hdt
  have hcons_i :
      (∫ x in x₁..x₂, u x t₂ i - u x t₁ i) +
        (∫ t in t₁..t₂, F (u x₂ t) i - F (u x₁ t) i) = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hcons
    rw [integralConservationResidual_apply, PiLp.zero_apply] at h0
    rw [intervalIntegral.integral_sub hu₂_int hu₁_int,
      intervalIntegral.integral_sub hF₂_int hF₁_int]
    linarith
  have htrap_x := intervalIntegral.abs_integral_sub_trapezoidalRule_le hx.le hux huxx huxx_int
    hM_xxt
  have htrap_t := intervalIntegral.abs_integral_sub_trapezoidalRule_le ht.le hft hftt hftt_int
    hM_xtt
  have hres_eq :
      integralCellResidual F (x₂ - x₁) (t₂ - t₁) (u x₁ t₁) (u x₂ t₁) (u x₁ t₂) (u x₂ t₂) i =
        (intervalIntegral.trapezoidalRule (fun x ↦ u x t₂ i - u x t₁ i) x₁ x₂ -
          ∫ x in x₁..x₂, u x t₂ i - u x t₁ i) +
        (intervalIntegral.trapezoidalRule (fun t ↦ F (u x₂ t) i - F (u x₁ t) i) t₁ t₂ -
          ∫ t in t₁..t₂, F (u x₂ t) i - F (u x₁ t) i) := by
    rw [integralCellResidual_apply_eq_trapezoidalRule]
    simp only [intervalIntegral.trapezoidalRule_sub]
    linarith
  have habs_res :
      |integralCellResidual F (x₂ - x₁) (t₂ - t₁) (u x₁ t₁) (u x₂ t₁) (u x₁ t₂) (u x₂ t₂) i| ≤
        (M_xxt * (t₂ - t₁)) * (x₂ - x₁) ^ 3 / 12 +
        (M_xtt * (x₂ - x₁)) * (t₂ - t₁) ^ 3 / 12 := by
    rw [hres_eq]
    calc
      |(intervalIntegral.trapezoidalRule (fun x ↦ u x t₂ i - u x t₁ i) x₁ x₂ -
            ∫ x in x₁..x₂, u x t₂ i - u x t₁ i) +
          (intervalIntegral.trapezoidalRule (fun t ↦ F (u x₂ t) i - F (u x₁ t) i) t₁ t₂ -
            ∫ t in t₁..t₂, F (u x₂ t) i - F (u x₁ t) i)|
          ≤ |intervalIntegral.trapezoidalRule (fun x ↦ u x t₂ i - u x t₁ i) x₁ x₂ -
              ∫ x in x₁..x₂, u x t₂ i - u x t₁ i| +
            |intervalIntegral.trapezoidalRule (fun t ↦ F (u x₂ t) i - F (u x₁ t) i) t₁ t₂ -
              ∫ t in t₁..t₂, F (u x₂ t) i - F (u x₁ t) i| := abs_add_le _ _
      _ = |(∫ x in x₁..x₂, u x t₂ i - u x t₁ i) -
              intervalIntegral.trapezoidalRule (fun x ↦ u x t₂ i - u x t₁ i) x₁ x₂| +
            |(∫ t in t₁..t₂, F (u x₂ t) i - F (u x₁ t) i) -
              intervalIntegral.trapezoidalRule (fun t ↦ F (u x₂ t) i - F (u x₁ t) i) t₁ t₂| := by
            rw [abs_sub_comm (intervalIntegral.trapezoidalRule _ x₁ x₂),
              abs_sub_comm (intervalIntegral.trapezoidalRule _ t₁ t₂)]
      _ ≤ (M_xxt * (t₂ - t₁)) * (x₂ - x₁) ^ 3 / 12 +
            (M_xtt * (x₂ - x₁)) * (t₂ - t₁) ^ 3 / 12 := add_le_add htrap_x htrap_t
  calc
    |integralCellResidual F (x₂ - x₁) (t₂ - t₁) (u x₁ t₁) (u x₂ t₁) (u x₁ t₂) (u x₂ t₂) i| /
        ((x₂ - x₁) * (t₂ - t₁))
        ≤ ((M_xxt * (t₂ - t₁)) * (x₂ - x₁) ^ 3 / 12 +
            (M_xtt * (x₂ - x₁)) * (t₂ - t₁) ^ 3 / 12) / ((x₂ - x₁) * (t₂ - t₁)) :=
          div_le_div_of_nonneg_right habs_res harea.le
    _ = (M_xxt / 12) * (x₂ - x₁) ^ 2 + (M_xtt / 12) * (t₂ - t₁) ^ 2 := by
          field_simp [hdx.ne', hdt.ne']

/-- Euclidean-norm second-order $O(\Delta x^2 + \Delta t^2)$ consistency of the integral cell
residual `integralCellResidual`: when every coordinate `i : Fin m` satisfies
`|l_k i| / (Δx * Δt) ≤ (M_xxt / 12) * Δx^2 + (M_xtt / 12) * Δt^2`, the normalized Euclidean
norm satisfies
`‖l_k‖ / (Δx * Δt) ≤ Real.sqrt m * ((M_xxt / 12) * Δx^2 + (M_xtt / 12) * Δt^2)`. -/
theorem norm_integralCellResidual_div_area_le {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    {x₁ x₂ t₁ t₂ M_xxt M_xtt : ℝ}
    (hx : x₁ < x₂) (ht : t₁ < t₂)
    (hcons : integralConservationResidual F u x₁ x₂ t₁ t₂ = 0)
    (hM_xxt_nn : 0 ≤ M_xxt) (hM_xtt_nn : 0 ≤ M_xtt)
    (hu₁_int : ∀ i, IntervalIntegrable (fun x ↦ u x t₁ i) volume x₁ x₂)
    (hu₂_int : ∀ i, IntervalIntegrable (fun x ↦ u x t₂ i) volume x₁ x₂)
    (hF₁_int : ∀ i, IntervalIntegrable (fun t ↦ F (u x₁ t) i) volume t₁ t₂)
    (hF₂_int : ∀ i, IntervalIntegrable (fun t ↦ F (u x₂ t) i) volume t₁ t₂)
    (hbound_x : ∀ i : Fin m, ∃ ux_diff uxx_diff : ℝ → ℝ,
      (∀ x ∈ Icc x₁ x₂, HasDerivAt (fun y ↦ u y t₂ i - u y t₁ i) (ux_diff x) x) ∧
      (∀ x ∈ Icc x₁ x₂, HasDerivAt ux_diff (uxx_diff x) x) ∧
      IntervalIntegrable uxx_diff volume x₁ x₂ ∧
      (∀ x ∈ Icc x₁ x₂, |uxx_diff x| ≤ M_xxt * (t₂ - t₁)))
    (hbound_t : ∀ i : Fin m, ∃ ft_diff ftt_diff : ℝ → ℝ,
      (∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s ↦ F (u x₂ s) i - F (u x₁ s) i) (ft_diff t) t) ∧
      (∀ t ∈ Icc t₁ t₂, HasDerivAt ft_diff (ftt_diff t) t) ∧
      IntervalIntegrable ftt_diff volume t₁ t₂ ∧
      (∀ t ∈ Icc t₁ t₂, |ftt_diff t| ≤ M_xtt * (x₂ - x₁))) :
    ‖integralCellResidual F (x₂ - x₁) (t₂ - t₁) (u x₁ t₁) (u x₂ t₁) (u x₁ t₂) (u x₂ t₂)‖ /
        ((x₂ - x₁) * (t₂ - t₁)) ≤
      Real.sqrt m * ((M_xxt / 12) * (x₂ - x₁) ^ 2 + (M_xtt / 12) * (t₂ - t₁) ^ 2) := by
  have harea : 0 < (x₂ - x₁) * (t₂ - t₁) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr ht)
  set B : ℝ := (M_xxt / 12) * (x₂ - x₁) ^ 2 + (M_xtt / 12) * (t₂ - t₁) ^ 2
  set v : EuclideanSpace ℝ (Fin m) :=
    integralCellResidual F (x₂ - x₁) (t₂ - t₁) (u x₁ t₁) (u x₂ t₁) (u x₁ t₂) (u x₂ t₂)
  have hcoord : ∀ i : Fin m, |v i| ≤ B * ((x₂ - x₁) * (t₂ - t₁)) := by
    intro i
    obtain ⟨ux_diff, uxx_diff, hux, huxx, huxx_int, hM_xxt⟩ := hbound_x i
    obtain ⟨ft_diff, ftt_diff, hft, hftt, hftt_int, hM_xtt⟩ := hbound_t i
    have hi := abs_integralCellResidual_div_area_le hx ht hcons i
      (hu₁_int i) (hu₂_int i) (hF₁_int i) (hF₂_int i)
      hux huxx huxx_int hM_xxt hft hftt hftt_int hM_xtt
    exact (div_le_iff₀ harea).mp hi
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt m * (B * ((x₂ - x₁) * (t₂ - t₁)))) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin m, v i ^ 2
          = ∑ i : Fin m, |v i| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq_abs]
      _ ≤ ∑ _i : Fin m, (B * ((x₂ - x₁) * (t₂ - t₁))) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (m : ℝ) * (B * ((x₂ - x₁) * (t₂ - t₁))) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = Real.sqrt m ^ 2 * (B * ((x₂ - x₁) * (t₂ - t₁))) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      _ = (Real.sqrt m * (B * ((x₂ - x₁) * (t₂ - t₁)))) ^ 2 := (mul_pow _ _ _).symm
  have hnorm_le : ‖v‖ ≤ Real.sqrt m * (B * ((x₂ - x₁) * (t₂ - t₁))) := by
    have hrhs_nn : 0 ≤ Real.sqrt m * (B * ((x₂ - x₁) * (t₂ - t₁))) := by positivity
    exact (sq_le_sq₀ (norm_nonneg v) hrhs_nn).mp hsq
  calc
    ‖v‖ / ((x₂ - x₁) * (t₂ - t₁))
        ≤ (Real.sqrt m * (B * ((x₂ - x₁) * (t₂ - t₁)))) / ((x₂ - x₁) * (t₂ - t₁)) :=
          div_le_div_of_nonneg_right hnorm_le harea.le
    _ = Real.sqrt m * B := by field_simp [harea.ne']

end IntegralCellLoss

end Papers.arxiv_2104_09625
