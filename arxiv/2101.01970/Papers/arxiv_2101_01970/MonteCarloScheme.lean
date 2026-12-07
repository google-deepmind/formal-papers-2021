module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mean-Field Monte Carlo Discretization, Control Laws, and Discrete Cost

This module formalizes the Mean-Field Monte Carlo (MFMC) particle discretization, linearized
companion scheme, Riccati-based control laws, and discretized quadratic running cost on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Subsample weights, fluxes, and normalized local velocities**: subsample interaction weights
   `Papers.«arxiv-2101.01970».mfmcSubsampleWeight`, division-free subsample interaction fluxes
   `Papers.«arxiv-2101.01970».mfmcSubsampleFlux`, normalized local velocities
   `Papers.«arxiv-2101.01970».mfmcNormalizedVel`, and empirical sample means
   `Papers.«arxiv-2101.01970».mfmcSampleMean` with linearity, scalar homogeneity, and constant
   ensemble identities.
2. **Nonlinear and linearized MFMC time-stepping**: forward steps
   `Papers.«arxiv-2101.01970».mfmcNonlinearStep` and `Papers.«arxiv-2101.01970».mfmcLinearStep`,
   agreement with the normalized-velocity formulation whenever the subsample weight is nonzero,
   full-sample Forward-Euler equivalence, reduction of `mfmcNonlinearStep` to `mfmcLinearStep`
   for constant kernels, and exact sample-mean evolution of `mfmcLinearStep` independent of the
   reference interaction weight.
3. **Open-loop, closed-loop, and inexact open-loop Riccati control laws**:
   - Stabilizing Section 4 / Remark 4.1 controls (`+ν⁻¹` sign, matching `\eqref{eq:OCctrl_disc}`,
     `\eqref{eq:OCctrl_0_disc}`, `\eqref{discreteMF_FBA}`):
     `Papers.«arxiv-2101.01970».mfmcStabilizingOpenLoopCtrl`,
     `Papers.«arxiv-2101.01970».mfmcStabilizingClosedLoopCtrl`,
     `Papers.«arxiv-2101.01970».mfmcStabilizingInexactCtrl`, exact sample-mean contraction under
     `-Δt u`, and every-step / `n = 0` equivalences.
   - Printed Section 5 controls (`-ν⁻¹` sign, `\eqref{eq:OLctrl}`–`\eqref{eq:iOLctrl}`):
     `Papers.«arxiv-2101.01970».mfmcOpenLoopCtrl`, `Papers.«arxiv-2101.01970».mfmcClosedLoopCtrl`,
     `Papers.«arxiv-2101.01970».mfmcInexactCtrl`, and the Erratum 5 disproof
     `Papers.«arxiv-2101.01970».erratum5_printedMFMC_signFlip_amplification` showing that pairing
     `\eqref{eq:MFCM}` (`-Δt u`) with `\eqref{eq:OLctrl}`–`\eqref{eq:iOLctrl}` (`-ν⁻¹`) amplifies
     the sample mean by `1 + Δt ν⁻¹ (k_d + k_o)`.
4. **Discretized Monte Carlo running cost**: `Papers.«arxiv-2101.01970».mfmcDiscreteCost`, its
   nonnegativity, exact zero-cost characterization, and strict positivity on nontrivial ensembles.

## Main declarations

* `Papers.«arxiv-2101.01970».mfmcSubsampleWeight`,
  `Papers.«arxiv-2101.01970».mfmcSubsampleFlux`,
  `Papers.«arxiv-2101.01970».mfmcNormalizedVel`,
  `Papers.«arxiv-2101.01970».mfmcNormalizedVel_eq_inv_smul_flux`,
  `Papers.«arxiv-2101.01970».mfmcSubsampleWeight_smul_mfmcNormalizedVel`,
  `Papers.«arxiv-2101.01970».mfmcSampleMean`.
* `Papers.«arxiv-2101.01970».mfmcNonlinearStep`,
  `Papers.«arxiv-2101.01970».mfmcNonlinearStep_eq_of_weight_ne_zero`,
  `Papers.«arxiv-2101.01970».mfmcNonlinearStep_eq_subsample_euler`,
  `Papers.«arxiv-2101.01970».mfmcNonlinearStep_fullSample_eq`,
  `Papers.«arxiv-2101.01970».mfmcLinearStep`,
  `Papers.«arxiv-2101.01970».mfmcNonlinearStep_const_fullSample_eq_mfmcLinearStep`,
  `Papers.«arxiv-2101.01970».mfmcSampleMean_mfmcLinearStep`.
* `Papers.«arxiv-2101.01970».mfmcStabilizingOpenLoopCtrl`,
  `Papers.«arxiv-2101.01970».mfmcStabilizingClosedLoopCtrl`,
  `Papers.«arxiv-2101.01970».mfmcStabilizingInexactCtrl`,
  `Papers.«arxiv-2101.01970».mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl`,
  `Papers.«arxiv-2101.01970».norm_mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl_lt`,
  `Papers.«arxiv-2101.01970».mfmcOpenLoopCtrl`,
  `Papers.«arxiv-2101.01970».mfmcClosedLoopCtrl`,
  `Papers.«arxiv-2101.01970».mfmcInexactCtrl`,
  `Papers.«arxiv-2101.01970».erratum5_printedMFMC_signFlip_amplification`,
  `Papers.«arxiv-2101.01970».exists_mfmcInexactCtrl_ne_mfmcClosedLoopCtrl`.
* `Papers.«arxiv-2101.01970».mfmcDiscreteCost`,
  `Papers.«arxiv-2101.01970».mfmcDiscreteCost_nonneg`,
  `Papers.«arxiv-2101.01970».mfmcDiscreteCost_eq_zero_iff`,
  `Papers.«arxiv-2101.01970».exists_mfmcDiscreteCost_pos`.

## Source correspondence

* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Section 4 (`\eqref{eq:OCctrl_disc}`, `\eqref{eq:OCctrl_0_disc}`, Remark 4.1
    `\eqref{discreteMF_FBA}`, lines 610–685): `mfmcStabilizingOpenLoopCtrl`,
    `mfmcStabilizingInexactCtrl`, `mfmcStabilizingClosedLoopCtrl`,
    `mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl`,
    `norm_mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl_lt`.
  * Section 5 (`\label{sec:Numerics}`, `\eqref{eq:MFCM}`, `\eqref{eq:MFMC_FFA}`,
    `\eqref{eq:OLctrl}`, `\eqref{eq:CLctrl}`, `\eqref{eq:iOLctrl}`, `\eqref{eq:runcost_ex}`,
    lines 691–726): `mfmcSubsampleWeight`, `mfmcSubsampleFlux`, `mfmcNormalizedVel`,
    `mfmcSampleMean`, `mfmcNonlinearStep`, `mfmcLinearStep`, `mfmcOpenLoopCtrl`,
    `mfmcClosedLoopCtrl`, `mfmcInexactCtrl`, `erratum5_printedMFMC_signFlip_amplification`,
    `mfmcDiscreteCost`.

## Formalization notes

* `arXiv:2101.01970v2` (`AHKS21.tex`, lines 699–719):
  * Pairing the printed `-Δt u_i^n` sign in `\eqref{eq:MFCM}` (lines 699–700) with the printed
    `-ν⁻¹` sign in `\eqref{eq:OLctrl}`–`\eqref{eq:iOLctrl}` (lines 709, 714, 718) double-negates
    the control and strictly amplifies the sample mean by `1 + Δt ν⁻¹ (k_d + k_o)` instead of
    contracting it; see `erratum5_printedMFMC_signFlip_amplification` and the stabilizing Section 4
    repaired controls `mfmcStabilizingOpenLoopCtrl`, `mfmcStabilizingClosedLoopCtrl`, and
    `mfmcStabilizingInexactCtrl`.
  * In `\eqref{eq:OLctrl}`, `\eqref{eq:CLctrl}`, and `\eqref{eq:iOLctrl}` (lines 709, 714, 718),
    the sample-mean formulas print $\hat m_1^n = \frac{1}{N_s}\sum_{j=1}^{N_s} w_i^n$ (and
    similarly $v_i^n$, $v_i^0$) with free subscript $i$ rather than the summation index $j$;
    `Papers.«arxiv-2101.01970».mfmcSampleMean` sums `w j` over `j : Fin Ns`.
-/

public section

namespace Papers.arxiv_2101_01970

section MFMC

private lemma basisZero_ne_zero {d : ℕ} [NeZero d] :
    EuclideanSpace.single (0 : Fin d) (1 : ℝ) ≠ 0 := by
  intro h
  have hnorm : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 (0 : Fin d)
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Subsample interaction weight
$\hat P_i = \frac{1}{M} \sum_{k=1}^M P(v_i, v_{\mathrm{sub}(i, k)})$
for particle $i$ in the Mean-Field Monte Carlo scheme (vanishing when $M = 0$). -/
noncomputable def mfmcSubsampleWeight {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns) (i : Fin Ns) : ℝ :=
  (M : ℝ)⁻¹ * ∑ k : Fin M, P (v i) (v (sub i k))

theorem mfmcSubsampleWeight_def {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns) :
    mfmcSubsampleWeight P v sub = fun i ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, P (v i) (v (sub i k)) := by rfl

@[simp, grind =]
theorem mfmcSubsampleWeight_apply {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns) (i : Fin Ns) :
    mfmcSubsampleWeight P v sub i = (M : ℝ)⁻¹ * ∑ k : Fin M, P (v i) (v (sub i k)) := by rfl

/-- Division-free subsample interaction flux
$\frac{1}{M} \sum_{k=1}^M P(v_i, v_{\mathrm{sub}(i, k)}) \, v_{\mathrm{sub}(i, k)}$
representing $\hat P_i \hat V_i$ without division by $\hat P_i$ (vanishing when $M = 0$). -/
noncomputable def mfmcSubsampleFlux {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns)
    (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  (M : ℝ)⁻¹ • ∑ k : Fin M, P (v i) (v (sub i k)) • v (sub i k)

theorem mfmcSubsampleFlux_def {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns) :
    mfmcSubsampleFlux P v sub =
      fun i ↦ (M : ℝ)⁻¹ • ∑ k : Fin M, P (v i) (v (sub i k)) • v (sub i k) := by rfl

@[simp, grind =]
theorem mfmcSubsampleFlux_apply {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns) (i : Fin Ns) :
    mfmcSubsampleFlux P v sub i =
      (M : ℝ)⁻¹ • ∑ k : Fin M, P (v i) (v (sub i k)) • v (sub i k) := by rfl

/-- Subsample normalized local velocity
$\hat V_i = \frac{1}{M} \sum_{k=1}^M \frac{P(v_i, v_{\mathrm{sub}(i, k)})}{\hat P_i}
v_{\mathrm{sub}(i, k)}$ when `mfmcSubsampleWeight P v sub i ≠ 0` (and vanishing when
`mfmcSubsampleWeight P v sub i = 0` or `M = 0`). -/
noncomputable def mfmcNormalizedVel {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns)
    (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  (M : ℝ)⁻¹ • ∑ k : Fin M,
    (P (v i) (v (sub i k)) / mfmcSubsampleWeight P v sub i) • v (sub i k)

theorem mfmcNormalizedVel_def {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns) :
    mfmcNormalizedVel P v sub = fun i ↦ (M : ℝ)⁻¹ • ∑ k : Fin M,
      (P (v i) (v (sub i k)) / mfmcSubsampleWeight P v sub i) • v (sub i k) := by rfl

@[simp, grind =]
theorem mfmcNormalizedVel_apply {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns) (i : Fin Ns) :
    mfmcNormalizedVel P v sub i = (M : ℝ)⁻¹ • ∑ k : Fin M,
      (P (v i) (v (sub i k)) / mfmcSubsampleWeight P v sub i) • v (sub i k) := by rfl

/-- Factorization of `mfmcNormalizedVel` via `(mfmcSubsampleWeight P v sub i)⁻¹` and
`mfmcSubsampleFlux`. -/
theorem mfmcNormalizedVel_eq_inv_smul_flux {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns) (i : Fin Ns) :
    mfmcNormalizedVel P v sub i =
      (mfmcSubsampleWeight P v sub i)⁻¹ • mfmcSubsampleFlux P v sub i := by
  simp only [mfmcNormalizedVel_apply, mfmcSubsampleFlux_apply, div_eq_inv_mul, mul_smul,
    ← Finset.smul_sum, smul_comm (M : ℝ)⁻¹]

/-- Whenever the subsample weight `mfmcSubsampleWeight P v sub i` is nonzero, scaling
`mfmcNormalizedVel` by `mfmcSubsampleWeight` recovers `mfmcSubsampleFlux`. -/
theorem mfmcSubsampleWeight_smul_mfmcNormalizedVel {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns)
    {i : Fin Ns} (hP : mfmcSubsampleWeight P v sub i ≠ 0) :
    mfmcSubsampleWeight P v sub i • mfmcNormalizedVel P v sub i =
      mfmcSubsampleFlux P v sub i := by
  rw [mfmcNormalizedVel_eq_inv_smul_flux, smul_inv_smul₀ hP]

/-- Empirical Monte Carlo sample mean $\hat m_1(w) = \frac{1}{N_s} \sum_{j=1}^{N_s} w_j$ of an
$N_s$-particle ensemble on `EuclideanSpace ℝ (Fin d)` (vanishing when $N_s = 0$). -/
noncomputable def mfmcSampleMean {d Ns : ℕ}
    (w : Fin Ns → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Ns : ℝ)⁻¹ • ∑ j : Fin Ns, w j

theorem mfmcSampleMean_def {d Ns : ℕ} :
    mfmcSampleMean (d := d) (Ns := Ns) = fun w ↦ (Ns : ℝ)⁻¹ • ∑ j : Fin Ns, w j := by rfl

@[simp, grind =]
theorem mfmcSampleMean_apply {d Ns : ℕ} (w : Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcSampleMean w = (Ns : ℝ)⁻¹ • ∑ j : Fin Ns, w j := by rfl

/-- Linearity of `mfmcSampleMean` under ensemble addition. -/
theorem mfmcSampleMean_add {d Ns : ℕ} (w₁ w₂ : Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcSampleMean (w₁ + w₂) = mfmcSampleMean w₁ + mfmcSampleMean w₂ := by
  simp only [mfmcSampleMean_apply, Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- Linearity of `mfmcSampleMean` under ensemble subtraction. -/
theorem mfmcSampleMean_sub {d Ns : ℕ} (w₁ w₂ : Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcSampleMean (w₁ - w₂) = mfmcSampleMean w₁ - mfmcSampleMean w₂ := by
  simp only [mfmcSampleMean_apply, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- Scalar homogeneity of `mfmcSampleMean`. -/
theorem mfmcSampleMean_smul {d Ns : ℕ} (c : ℝ) (w : Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcSampleMean (c • w) = c • mfmcSampleMean w := by
  simp only [mfmcSampleMean_apply, Pi.smul_apply, ← Finset.smul_sum, smul_comm (Ns : ℝ)⁻¹ c]

/-- The sample mean of a constant ensemble on a nonempty sample (`[NeZero Ns]`) equals that
constant vector. -/
theorem mfmcSampleMean_const {d Ns : ℕ} [NeZero Ns] (c : EuclideanSpace ℝ (Fin d)) :
    mfmcSampleMean (fun _ : Fin Ns ↦ c) = c := by
  have hNs : (Ns : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Ns)
  simp [mfmcSampleMean_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hNs]

/-- Nonlinear Mean-Field Monte Carlo forward step
$v_i^{n+1} = (1 - \Delta t \, \hat P_i^n) v_i^n + \Delta t (\widehat{PV})_i^n - \Delta t \, u_i^n$
formulated unconditionally via the division-free flux `mfmcSubsampleFlux`. -/
noncomputable def mfmcNonlinearStep {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns)
    (u : Fin Ns → EuclideanSpace ℝ (Fin d)) (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  (1 - dt * mfmcSubsampleWeight P v sub i) • v i + dt • mfmcSubsampleFlux P v sub i - dt • u i

theorem mfmcNonlinearStep_def {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns)
    (u : Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcNonlinearStep P dt v sub u = fun i ↦
      (1 - dt * mfmcSubsampleWeight P v sub i) • v i +
        dt • mfmcSubsampleFlux P v sub i - dt • u i := by rfl

@[simp, grind =]
theorem mfmcNonlinearStep_apply {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns)
    (u : Fin Ns → EuclideanSpace ℝ (Fin d)) (i : Fin Ns) :
    mfmcNonlinearStep P dt v sub u i =
      (1 - dt * mfmcSubsampleWeight P v sub i) • v i +
        dt • mfmcSubsampleFlux P v sub i - dt • u i := by rfl

/-- When `mfmcSubsampleWeight P v sub i ≠ 0`, `mfmcNonlinearStep` coincides with the normalized
velocity form
$(1 - \Delta t \, \hat P_i) v_i + \Delta t \, \hat P_i \hat V_i - \Delta t \, u_i$. -/
theorem mfmcNonlinearStep_eq_of_weight_ne_zero {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns)
    (u : Fin Ns → EuclideanSpace ℝ (Fin d)) {i : Fin Ns}
    (hP : mfmcSubsampleWeight P v sub i ≠ 0) :
    mfmcNonlinearStep P dt v sub u i =
      (1 - dt * mfmcSubsampleWeight P v sub i) • v i +
        (dt * mfmcSubsampleWeight P v sub i) • mfmcNormalizedVel P v sub i - dt • u i := by
  rw [mfmcNonlinearStep_apply, mul_smul, mfmcSubsampleWeight_smul_mfmcNormalizedVel P v sub hP]

/-- Subsample Forward-Euler rewrite of `mfmcNonlinearStep` for arbitrary subsample size `M`. -/
theorem mfmcNonlinearStep_eq_subsample_euler {d Ns M : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : Fin Ns → EuclideanSpace ℝ (Fin d)) (sub : Fin Ns → Fin M → Fin Ns)
    (u : Fin Ns → EuclideanSpace ℝ (Fin d)) (i : Fin Ns) :
    mfmcNonlinearStep P dt v sub u i =
      v i + dt • ((M : ℝ)⁻¹ • ∑ k : Fin M, P (v i) (v (sub i k)) • (v (sub i k) - v i)) -
        dt • u i := by
  simp only [mfmcNonlinearStep_apply, mfmcSubsampleWeight_apply, mfmcSubsampleFlux_apply,
    smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [sub_smul, one_smul, mul_smul, mul_smul]
  abel

/-- Full-sample (`M = Ns`, `sub i = id`) Forward-Euler equivalence: when every particle interacts
with the full $N_s$-particle ensemble via the identity index map, `mfmcNonlinearStep` equals the
exact Forward-Euler step of the $N_s$-particle interaction system. -/
theorem mfmcNonlinearStep_fullSample_eq {d Ns : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v u : Fin Ns → EuclideanSpace ℝ (Fin d)) (i : Fin Ns) :
    mfmcNonlinearStep P dt v (fun _ ↦ id) u i =
      v i + dt • ((Ns : ℝ)⁻¹ • ∑ j : Fin Ns, P (v i) (v j) • (v j - v i)) - dt • u i :=
  mfmcNonlinearStep_eq_subsample_euler P dt v (fun _ ↦ id) u i

/-- Linearized Mean-Field Monte Carlo forward step
$w_i^{n+1} = (1 - \Delta t \, \bar p) w_i^n + \Delta t \, \bar p \hat m_1(w^n) -
\Delta t \, u_i^n$. -/
noncomputable def mfmcLinearStep {d Ns : ℕ} (pbar dt : ℝ)
    (w u : Fin Ns → EuclideanSpace ℝ (Fin d)) (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  (1 - dt * pbar) • w i + (dt * pbar) • mfmcSampleMean w - dt • u i

theorem mfmcLinearStep_def {d Ns : ℕ} (pbar dt : ℝ)
    (w u : Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcLinearStep pbar dt w u =
      fun i ↦ (1 - dt * pbar) • w i + (dt * pbar) • mfmcSampleMean w - dt • u i := by rfl

@[simp, grind =]
theorem mfmcLinearStep_apply {d Ns : ℕ} (pbar dt : ℝ)
    (w u : Fin Ns → EuclideanSpace ℝ (Fin d)) (i : Fin Ns) :
    mfmcLinearStep pbar dt w u i =
      (1 - dt * pbar) • w i + (dt * pbar) • mfmcSampleMean w - dt • u i := by rfl

/-- For a constant kernel `fun _ _ ↦ pbar` and full-sample identity subsampling (`[NeZero Ns]`),
`mfmcNonlinearStep` reduces identically to `mfmcLinearStep`. -/
theorem mfmcNonlinearStep_const_fullSample_eq_mfmcLinearStep {d Ns : ℕ} [NeZero Ns]
    (pbar dt : ℝ) (w u : Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcNonlinearStep (fun _ _ ↦ pbar) dt w (fun _ ↦ id) u = mfmcLinearStep pbar dt w u := by
  have hNs : (Ns : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Ns)
  ext i k
  simp only [mfmcNonlinearStep_apply, mfmcLinearStep_apply, mfmcSubsampleWeight_apply,
    mfmcSubsampleFlux_apply, mfmcSampleMean_apply, id_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hNs, ← Finset.smul_sum]
  rw [mul_smul, smul_comm pbar (Ns : ℝ)⁻¹]

/-- On a nonempty ensemble (`[NeZero Ns]`), the sample mean of `mfmcLinearStep` evolves by
$\hat m_1(w^{n+1}) = \hat m_1(w^n) - \Delta t \, \hat m_1(u^n)$, independent of $\bar p$. -/
theorem mfmcSampleMean_mfmcLinearStep {d Ns : ℕ} [NeZero Ns] (pbar dt : ℝ)
    (w u : Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcSampleMean (mfmcLinearStep pbar dt w u) = mfmcSampleMean w - dt • mfmcSampleMean u := by
  have hrew : mfmcLinearStep pbar dt w u =
      ((1 - dt * pbar) • w + fun _ ↦ (dt * pbar) • mfmcSampleMean w) - dt • u := by
    ext i k; simp [mfmcLinearStep_apply]
  rw [hrew, mfmcSampleMean_sub, mfmcSampleMean_add, mfmcSampleMean_smul, mfmcSampleMean_const,
    mfmcSampleMean_smul, sub_smul, one_smul, sub_add_cancel]

/-- Stabilizing Section 4 / Remark 4.1 open-loop Riccati control law (`+ν⁻¹`,
`\eqref{eq:OCctrl_disc}`): $u_i^n = \nu^{-1} (k_d^n w_i^n + k_o^n \hat m_1(w^n))$, which
contracts `mfmcSampleMean` under `-Δt u_i^n` in `\eqref{eq:MFCM}`. -/
noncomputable def mfmcStabilizingOpenLoopCtrl {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d))
    (n : Fin (NT + 1)) (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  ν⁻¹ • (kd n • w n i + ko n • mfmcSampleMean (w n))

theorem mfmcStabilizingOpenLoopCtrl_def {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcStabilizingOpenLoopCtrl ν kd ko w =
      fun n i ↦ ν⁻¹ • (kd n • w n i + ko n • mfmcSampleMean (w n)) := by rfl

@[simp, grind =]
theorem mfmcStabilizingOpenLoopCtrl_apply {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) (n : Fin (NT + 1)) (i : Fin Ns) :
    mfmcStabilizingOpenLoopCtrl ν kd ko w n i =
      ν⁻¹ • (kd n • w n i + ko n • mfmcSampleMean (w n)) := by rfl

/-- Stabilizing Section 4 / Remark 4.1 closed-loop Riccati control law (`+ν⁻¹`,
`\eqref{discreteMF_FBA}`): $u_i^n = \nu^{-1} (k_d^n v_i^n + k_o^n \hat m_1(v^n))$. -/
noncomputable def mfmcStabilizingClosedLoopCtrl {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d))
    (n : Fin (NT + 1)) (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  ν⁻¹ • (kd n • v n i + ko n • mfmcSampleMean (v n))

theorem mfmcStabilizingClosedLoopCtrl_def {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcStabilizingClosedLoopCtrl ν kd ko v =
      fun n i ↦ ν⁻¹ • (kd n • v n i + ko n • mfmcSampleMean (v n)) := by rfl

@[simp, grind =]
theorem mfmcStabilizingClosedLoopCtrl_apply {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) (n : Fin (NT + 1)) (i : Fin Ns) :
    mfmcStabilizingClosedLoopCtrl ν kd ko v n i =
      ν⁻¹ • (kd n • v n i + ko n • mfmcSampleMean (v n)) := by rfl

/-- Stabilizing Section 4 inexact open-loop control law (`+ν⁻¹` sign, `\eqref{eq:OCctrl_0_disc}`):
$u_i^n = \nu^{-1} (k_d^n v_i^0 + k_o^n \hat m_1(v^0))$. -/
noncomputable def mfmcStabilizingInexactCtrl {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d))
    (n : Fin (NT + 1)) (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  ν⁻¹ • (kd n • v 0 i + ko n • mfmcSampleMean (v 0))

theorem mfmcStabilizingInexactCtrl_def {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcStabilizingInexactCtrl ν kd ko v =
      fun n i ↦ ν⁻¹ • (kd n • v 0 i + ko n • mfmcSampleMean (v 0)) := by rfl

@[simp, grind =]
theorem mfmcStabilizingInexactCtrl_apply {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) (n : Fin (NT + 1)) (i : Fin Ns) :
    mfmcStabilizingInexactCtrl ν kd ko v n i =
      ν⁻¹ • (kd n • v 0 i + ko n • mfmcSampleMean (v 0)) := by rfl

/-- Sample mean of `mfmcStabilizingOpenLoopCtrl`:
$\hat m_1(u^n) = \nu^{-1}(k_d^n + k_o^n) \hat m_1(w^n)$. -/
theorem mfmcSampleMean_mfmcStabilizingOpenLoopCtrl {d NT Ns : ℕ} [NeZero Ns] (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ) (w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d))
    (n : Fin (NT + 1)) :
    mfmcSampleMean (mfmcStabilizingOpenLoopCtrl ν kd ko w n) =
      (ν⁻¹ * (kd n + ko n)) • mfmcSampleMean (w n) := by
  have hrew : mfmcStabilizingOpenLoopCtrl ν kd ko w n =
      ν⁻¹ • (kd n • w n + fun _ ↦ ko n • mfmcSampleMean (w n)) := by
    ext i k; simp [mfmcStabilizingOpenLoopCtrl_apply]
  rw [hrew, mfmcSampleMean_smul, mfmcSampleMean_add, mfmcSampleMean_smul, mfmcSampleMean_const,
    ← add_smul, smul_smul]

/-- Exact sample-mean evolution of `\eqref{eq:MFCM}` (`mfmcLinearStep`) under the stabilizing
Section 4 control `mfmcStabilizingOpenLoopCtrl`:
$\hat m_1(w^{n+1}) = (1 - \Delta t \, \nu^{-1}(k_d^n + k_o^n)) \hat m_1(w^n)$. -/
theorem mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl {d NT Ns : ℕ} [NeZero Ns]
    (pbar dt ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) (n : Fin (NT + 1)) :
    mfmcSampleMean (mfmcLinearStep pbar dt (w n) (mfmcStabilizingOpenLoopCtrl ν kd ko w n)) =
      (1 - dt * (ν⁻¹ * (kd n + ko n))) • mfmcSampleMean (w n) := by
  rw [mfmcSampleMean_mfmcLinearStep, mfmcSampleMean_mfmcStabilizingOpenLoopCtrl, smul_smul,
    sub_smul, one_smul]

/-- Contraction of `‖mfmcSampleMean (w n)‖` under `mfmcLinearStep` with the stabilizing Section 4
control `mfmcStabilizingOpenLoopCtrl` whenever `0 < dt * ν⁻¹ * (kd n + ko n) < 2` and
`mfmcSampleMean (w n) ≠ 0`. -/
theorem norm_mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl_lt {d NT Ns : ℕ} [NeZero Ns]
    {pbar dt ν : ℝ} {kd ko : Fin (NT + 1) → ℝ}
    {w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)} {n : Fin (NT + 1)}
    (hpos : 0 < dt * (ν⁻¹ * (kd n + ko n))) (hlt2 : dt * (ν⁻¹ * (kd n + ko n)) < 2)
    (hm : mfmcSampleMean (w n) ≠ 0) :
    ‖mfmcSampleMean (mfmcLinearStep pbar dt (w n) (mfmcStabilizingOpenLoopCtrl ν kd ko w n))‖ <
      ‖mfmcSampleMean (w n)‖ := by
  rw [mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl, norm_smul, Real.norm_eq_abs]
  have habs : |1 - dt * (ν⁻¹ * (kd n + ko n))| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hm) habs

/-- Printed Section 5 open-loop Riccati control law (`\eqref{eq:OLctrl}`):
$u_i^n = -\nu^{-1} (k_d^n w_i^n + k_o^n \hat m_1(w^n))$. Note the leading minus sign relative to
`\eqref{eq:OCctrl_disc}` (`mfmcStabilizingOpenLoopCtrl`). -/
noncomputable def mfmcOpenLoopCtrl {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d))
    (n : Fin (NT + 1)) (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  -ν⁻¹ • (kd n • w n i + ko n • mfmcSampleMean (w n))

theorem mfmcOpenLoopCtrl_def {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcOpenLoopCtrl ν kd ko w =
      fun n i ↦ -ν⁻¹ • (kd n • w n i + ko n • mfmcSampleMean (w n)) := by rfl

@[simp, grind =]
theorem mfmcOpenLoopCtrl_apply {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) (n : Fin (NT + 1)) (i : Fin Ns) :
    mfmcOpenLoopCtrl ν kd ko w n i = -ν⁻¹ • (kd n • w n i + ko n • mfmcSampleMean (w n)) := by rfl

/-- Printed Section 5 closed-loop Riccati feedback control law (`\eqref{eq:CLctrl}`):
$u_i^n = -\nu^{-1} (k_d^n v_i^n + k_o^n \hat m_1(v^n))$. -/
noncomputable def mfmcClosedLoopCtrl {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d))
    (n : Fin (NT + 1)) (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  -ν⁻¹ • (kd n • v n i + ko n • mfmcSampleMean (v n))

theorem mfmcClosedLoopCtrl_def {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcClosedLoopCtrl ν kd ko v =
      fun n i ↦ -ν⁻¹ • (kd n • v n i + ko n • mfmcSampleMean (v n)) := by rfl

@[simp, grind =]
theorem mfmcClosedLoopCtrl_apply {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) (n : Fin (NT + 1)) (i : Fin Ns) :
    mfmcClosedLoopCtrl ν kd ko v n i = -ν⁻¹ • (kd n • v n i + ko n • mfmcSampleMean (v n)) := by rfl

/-- Printed Section 5 inexact open-loop Riccati control law (`\eqref{eq:iOLctrl}`):
$u_i^n = -\nu^{-1} (k_d^n v_i^0 + k_o^n \hat m_1(v^0))$. -/
noncomputable def mfmcInexactCtrl {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d))
    (n : Fin (NT + 1)) (i : Fin Ns) : EuclideanSpace ℝ (Fin d) :=
  -ν⁻¹ • (kd n • v 0 i + ko n • mfmcSampleMean (v 0))

theorem mfmcInexactCtrl_def {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcInexactCtrl ν kd ko v =
      fun n i ↦ -ν⁻¹ • (kd n • v 0 i + ko n • mfmcSampleMean (v 0)) := by rfl

@[simp, grind =]
theorem mfmcInexactCtrl_apply {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) (n : Fin (NT + 1)) (i : Fin Ns) :
    mfmcInexactCtrl ν kd ko v n i = -ν⁻¹ • (kd n • v 0 i + ko n • mfmcSampleMean (v 0)) := by rfl

/-- Stepwise $w^n = v^n$ reduction of `mfmcOpenLoopCtrl` to `mfmcClosedLoopCtrl`. -/
theorem mfmcOpenLoopCtrl_eq_mfmcClosedLoopCtrl_of_eq {d NT Ns : ℕ} (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ)
    {v w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)}
    {n : Fin (NT + 1)} (hw : w n = v n) :
    mfmcOpenLoopCtrl ν kd ko w n = mfmcClosedLoopCtrl ν kd ko v n := by
  ext i k; simp [mfmcOpenLoopCtrl_apply, mfmcClosedLoopCtrl_apply, hw]

/-- Full-trajectory $w = v$ reduction of `mfmcOpenLoopCtrl` to `mfmcClosedLoopCtrl`. -/
theorem mfmcOpenLoopCtrl_eq_mfmcClosedLoopCtrl {d NT Ns : ℕ} (ν : ℝ)
    (kd ko : Fin (NT + 1) → ℝ)
    {v w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)} (hw : w = v) :
    mfmcOpenLoopCtrl ν kd ko w = mfmcClosedLoopCtrl ν kd ko v := by
  subst hw; rfl

/-- At the initial step `n = 0`, `mfmcInexactCtrl` coincides with `mfmcClosedLoopCtrl`. -/
theorem mfmcInexactCtrl_zero {d NT Ns : ℕ} (ν : ℝ) (kd ko : Fin (NT + 1) → ℝ)
    (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcInexactCtrl ν kd ko v 0 = mfmcClosedLoopCtrl ν kd ko v 0 := by rfl

/-- Erratum 5 (`\eqref{eq:MFCM}` paired with `\eqref{eq:OLctrl}`–`\eqref{eq:iOLctrl}`,
`AHKS21.tex:699–719`): inserting the printed `-ν⁻¹` control law `mfmcOpenLoopCtrl` into the `-Δt u`
step `mfmcLinearStep` (and into full-sample constant-kernel `mfmcNonlinearStep`) double-negates the
control so the sample mean multiplies by `1 + dt * ν⁻¹ * (kd n + ko n) > 1`, strictly amplifying
`‖mfmcSampleMean (w n)‖` instead of damping it whenever `0 < dt`, `0 < ν`, `0 < kd n + ko n`,
and `mfmcSampleMean (w n) ≠ 0`. -/
theorem erratum5_printedMFMC_signFlip_amplification {d NT Ns : ℕ} [NeZero Ns]
    {pbar dt ν : ℝ} (hdt : 0 < dt) (hν : 0 < ν) {kd ko : Fin (NT + 1) → ℝ}
    {w : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)} {n : Fin (NT + 1)}
    (hsum : 0 < kd n + ko n) (hm : mfmcSampleMean (w n) ≠ 0) :
    mfmcSampleMean (mfmcLinearStep pbar dt (w n) (mfmcOpenLoopCtrl ν kd ko w n)) =
        (1 + dt * (ν⁻¹ * (kd n + ko n))) • mfmcSampleMean (w n) ∧
      mfmcSampleMean (mfmcNonlinearStep (fun _ _ ↦ pbar) dt (w n) (fun _ ↦ id)
          (mfmcOpenLoopCtrl ν kd ko w n)) =
        (1 + dt * (ν⁻¹ * (kd n + ko n))) • mfmcSampleMean (w n) ∧
      ‖mfmcSampleMean (w n)‖ <
        ‖mfmcSampleMean (mfmcLinearStep pbar dt (w n) (mfmcOpenLoopCtrl ν kd ko w n))‖ := by
  have hneg : mfmcOpenLoopCtrl ν kd ko w n = -mfmcStabilizingOpenLoopCtrl ν kd ko w n := by
    ext i k; simp [mfmcOpenLoopCtrl_apply, mfmcStabilizingOpenLoopCtrl_apply]; ring
  have hu : mfmcSampleMean (mfmcOpenLoopCtrl ν kd ko w n) =
      -(ν⁻¹ * (kd n + ko n)) • mfmcSampleMean (w n) := by
    rw [hneg, show -mfmcStabilizingOpenLoopCtrl ν kd ko w n =
        (-1 : ℝ) • mfmcStabilizingOpenLoopCtrl ν kd ko w n by ext i k; simp; ring]
    rw [mfmcSampleMean_smul, mfmcSampleMean_mfmcStabilizingOpenLoopCtrl, smul_smul]
    simp only [neg_mul, one_mul, neg_smul]
  have hlin : mfmcSampleMean (mfmcLinearStep pbar dt (w n) (mfmcOpenLoopCtrl ν kd ko w n)) =
      (1 + dt * (ν⁻¹ * (kd n + ko n))) • mfmcSampleMean (w n) := by
    rw [mfmcSampleMean_mfmcLinearStep, hu, smul_smul, mul_neg, neg_smul, sub_neg_eq_add,
      add_smul, one_smul]
  have hnonlin : mfmcSampleMean (mfmcNonlinearStep (fun _ _ ↦ pbar) dt (w n) (fun _ ↦ id)
      (mfmcOpenLoopCtrl ν kd ko w n)) =
      (1 + dt * (ν⁻¹ * (kd n + ko n))) • mfmcSampleMean (w n) := by
    rw [mfmcNonlinearStep_const_fullSample_eq_mfmcLinearStep, hlin]
  refine ⟨hlin, hnonlin, ?_⟩
  rw [hlin, norm_smul, Real.norm_eq_abs]
  have hamp : (1 : ℝ) < 1 + dt * (ν⁻¹ * (kd n + ko n)) :=
    lt_add_of_pos_right 1 (mul_pos hdt (mul_pos (inv_pos.mpr hν) hsum))
  rw [abs_of_pos (zero_lt_one.trans hamp)]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hm) hamp

/-- On nontrivial state spaces (`[NeZero d]`, `[NeZero NT]`, `[NeZero Ns]`) with nonzero penalty
`ν ≠ 0`, `mfmcInexactCtrl` and `mfmcClosedLoopCtrl` are distinct operators: there exist gains
and trajectories on which they differ away from `n = 0`. -/
theorem exists_mfmcInexactCtrl_ne_mfmcClosedLoopCtrl {d NT Ns : ℕ}
    [NeZero d] [NeZero NT] [NeZero Ns] {ν : ℝ} (hν : ν ≠ 0) :
    ∃ (kd ko : Fin (NT + 1) → ℝ) (v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)),
      mfmcInexactCtrl ν kd ko v ≠ mfmcClosedLoopCtrl ν kd ko v := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let n₁ : Fin (NT + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos NT)⟩
  have hn₁ : n₁ ≠ 0 := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun n _ ↦ if n = 0 then 0 else e, ?_⟩
  intro hEq
  have hval := congrFun (congrFun hEq n₁) (0 : Fin Ns)
  simp only [mfmcInexactCtrl_apply, mfmcClosedLoopCtrl_apply, ↓reduceIte, hn₁, one_smul,
    zero_smul, add_zero, smul_zero] at hval
  exact smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hν)) basisZero_ne_zero hval.symm

/-- Discretized Monte Carlo running cost
$J_{\Delta t, N_s}(v, u) = \frac{\Delta t}{N_s} \sum_{n=0}^{N_T} \sum_{j=1}^{N_s}
(\|v_j^n\|^2 + \nu \|u_j^n\|^2)$ over $N_T + 1$ time levels and $N_s$ particles. -/
noncomputable def mfmcDiscreteCost {d NT Ns : ℕ} (dt ν : ℝ)
    (v u : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (dt / (Ns : ℝ)) * ∑ n : Fin (NT + 1), ∑ j : Fin Ns, (‖v n j‖ ^ 2 + ν * ‖u n j‖ ^ 2)

theorem mfmcDiscreteCost_def {d NT Ns : ℕ} (dt ν : ℝ) :
    mfmcDiscreteCost (d := d) (NT := NT) (Ns := Ns) dt ν = fun v u ↦
      (dt / (Ns : ℝ)) * ∑ n : Fin (NT + 1), ∑ j : Fin Ns, (‖v n j‖ ^ 2 + ν * ‖u n j‖ ^ 2) := by rfl

@[simp, grind =]
theorem mfmcDiscreteCost_apply {d NT Ns : ℕ} (dt ν : ℝ)
    (v u : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcDiscreteCost dt ν v u =
      (dt / (Ns : ℝ)) * ∑ n : Fin (NT + 1), ∑ j : Fin Ns, (‖v n j‖ ^ 2 + ν * ‖u n j‖ ^ 2) := by rfl

/-- Nonnegativity of `mfmcDiscreteCost` whenever `0 ≤ dt` and `0 ≤ ν`. -/
theorem mfmcDiscreteCost_nonneg {d NT Ns : ℕ} {dt ν : ℝ} (hdt : 0 ≤ dt) (hν : 0 ≤ ν)
    (v u : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    0 ≤ mfmcDiscreteCost dt ν v u := by
  rw [mfmcDiscreteCost_apply]
  refine mul_nonneg (div_nonneg hdt (Nat.cast_nonneg Ns)) ?_
  refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact add_nonneg (sq_nonneg _) (mul_nonneg hν (sq_nonneg _))

/-- Zero-cost characterization of `mfmcDiscreteCost`: for `0 < dt`, `0 < ν`, and `[NeZero Ns]`,
the discrete cost vanishes if and only if both state and control vanish at every time step and
every Monte Carlo particle. -/
theorem mfmcDiscreteCost_eq_zero_iff {d NT Ns : ℕ} [NeZero Ns] {dt ν : ℝ}
    (hdt : 0 < dt) (hν : 0 < ν)
    (v u : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d)) :
    mfmcDiscreteCost dt ν v u = 0 ↔ ∀ n j, v n j = 0 ∧ u n j = 0 := by
  have hNs_pos : (0 : ℝ) < Ns := Nat.cast_pos.mpr (NeZero.pos Ns)
  have hcoef_ne : dt / (Ns : ℝ) ≠ 0 := ne_of_gt (div_pos hdt hNs_pos)
  have hterm_nonneg : ∀ (n : Fin (NT + 1)) (j : Fin Ns), 0 ≤ ‖v n j‖ ^ 2 + ν * ‖u n j‖ ^ 2 :=
    fun _ _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hν) (sq_nonneg _))
  rw [mfmcDiscreteCost_apply, mul_eq_zero, or_iff_right hcoef_ne]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg n j]
  simp_rw [Finset.mem_univ, true_implies]
  refine forall_congr' fun n ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg n j]
  simp_rw [Finset.mem_univ, true_implies]
  refine forall_congr' fun j ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hν) (sq_nonneg _)),
    mul_eq_zero, or_iff_right (ne_of_gt hν), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero]

/-- Strict positivity witness for `mfmcDiscreteCost` on `[NeZero d]` and `[NeZero Ns]` when
`0 < dt` and `0 < ν`. -/
theorem exists_mfmcDiscreteCost_pos {d NT Ns : ℕ} [NeZero d] [NeZero Ns]
    {dt ν : ℝ} (hdt : 0 < dt) (hν : 0 < ν) :
    ∃ v u : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d),
      0 < mfmcDiscreteCost dt ν v u := by
  let v : Fin (NT + 1) → Fin Ns → EuclideanSpace ℝ (Fin d) :=
    fun _ _ ↦ EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  refine ⟨v, 0, ?_⟩
  have hnonneg := mfmcDiscreteCost_nonneg (le_of_lt hdt) (le_of_lt hν) v 0
  have hne : mfmcDiscreteCost dt ν v 0 ≠ 0 := by
    rw [Ne, mfmcDiscreteCost_eq_zero_iff hdt hν]
    intro hall
    exact basisZero_ne_zero (hall 0 0).1
  exact lt_of_le_of_ne hnonneg hne.symm

end MFMC

end Papers.arxiv_2101_01970
