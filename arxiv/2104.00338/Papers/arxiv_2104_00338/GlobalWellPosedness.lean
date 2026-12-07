

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Dirk Hennig, Nikos I. Karachalios (https://arxiv.org/abs/2104.00338v3); copyright
   (c) 2021 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2104.00338/README.md.
-/

public import PaperLib.Dynamics.Semigroup.EventualSemiflow
public import Papers.arxiv_2104_00338.LocalWellPosedness
public import Papers.arxiv_2104_00338.ScalarODE
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# Global Well-Posedness, Dissipative Semigroups, and Riccati Regimes for DGL Equations

This module develops global well-posedness, uniform energy and Riccati estimates, continuous
dynamical semigroups, and absorbing sets on $\ell^2(\mathbb{Z}, \mathbb{C})$ for the local
discrete Ginzburg–Landau equation (L-DGL) and the nonlocal discrete Ginzburg–Landau equation
(NL-DGL).

## Main declarations

* **Salerno uniqueness and finite-horizon continuation**:
  `DiscreteGL.eqOn_Icc_of_isLocalForwardODESol_salernoOp`,
  `DiscreteGL.eqOn_Ici_of_isGlobalForwardODESol_salernoOp`,
  `DiscreteGL.existsUnique_localForwardODESol_salernoOp_of_norm_bound`.
* **L-DGL global well-posedness, dissipative semigroup, and absorbing balls**:
  `DiscreteGL.ldgl_norm_sq_le_of_local`,
  `DiscreteGL.ldgl_norm_sq_le_of_local_of_one_lt`,
  `DiscreteGL.existsUnique_globalForwardODESol_ldglOp`,
  `DiscreteGL.ldglSemigroup`, `DiscreteGL.ldglSemigroup_def`,
  `DiscreteGL.ldglSemigroup_zero`, `DiscreteGL.ldglSemigroup_of_neg`,
  `DiscreteGL.isGlobalForwardODESol_ldglSemigroup`,
  `DiscreteGL.eqOn_ldglSemigroup_of_isGlobalForwardODESol`,
  `DiscreteGL.ldglSemigroup_add`, `DiscreteGL.continuousOn_time_ldglSemigroup`,
  `DiscreteGL.continuous_ldglSemigroup`, `DiscreteGL.isContinuousSemigroup_ldglSemigroup`,
  `DiscreteGL.norm_sq_ldglSemigroup_le`, `DiscreteGL.norm_sq_ldglSemigroup_le_max`,
  `DiscreteGL.limsup_norm_sq_ldglSemigroup_le`,
  `DiscreteGL.ldglAbsorbRadius`, `DiscreteGL.ldglAbsorbRadius_def`,
  `DiscreteGL.ldglAbsorbTime`, `DiscreteGL.ldglAbsorbTime_def`,
  `DiscreteGL.ldglAbsorbTime_nonneg`,
  `DiscreteGL.ldglSemigroup_mapsTo_closedBall_of_absorbing_time`,
  `DiscreteGL.isAbsorbingSet_closedBall_ldglSemigroup`,
  `DiscreteGL.isUltimatelyDissipative_ldglSemigroup`.
* **NL-DGL Riccati regimes, restricted semiflow, and absorbing balls**:
  `DiscreteGL.nldglDisc`, `DiscreteGL.nldglDisc_def`,
  `DiscreteGL.nldglR1`, `DiscreteGL.nldglR1_def`,
  `DiscreteGL.nldglR2`, `DiscreteGL.nldglR2_def`,
  `DiscreteGL.nldglDisc_pos_iff`, `DiscreteGL.nldglDisc_nonneg_iff`,
  `DiscreteGL.nldglDisc_neg_iff`, `DiscreteGL.nldglR2_le_nldglR1`,
  `DiscreteGL.nldglR2_lt_nldglR1`, `DiscreteGL.nldglR2_nonneg`,
  `DiscreteGL.nldglR2_pos`, `DiscreteGL.nldglR1_pos`,
  `DiscreteGL.nldglR1_le_half_ratio`, `DiscreteGL.abs_tsum_nonlocal_cubic_le`,
  `DiscreteGL.nldgl_norm_sq_le_max_R2_of_local`,
  `DiscreteGL.existsUnique_globalForwardODESol_nldglOp_of_le_R1`,
  `DiscreteGL.nldglSemigroup`, `DiscreteGL.nldglSemigroup_def`,
  `DiscreteGL.nldglSemigroup_zero`, `DiscreteGL.nldglSemigroup_of_neg`,
  `DiscreteGL.nldglSemigroup_eq_of_isGlobalForwardODESol`,
  `DiscreteGL.isGlobalForwardODESol_nldglSemigroup_of_exists`,
  `DiscreteGL.nldglSemigroup_add_of_exists`,
  `DiscreteGL.continuousOn_time_nldglSemigroup_of_exists`,
  `DiscreteGL.continuousOn_nldglSemigroup_of_forall_exists`,
  `DiscreteGL.isSemiflowOn_nldglSemigroup_of_forall_exists`,
  `DiscreteGL.isGlobalForwardODESol_nldglSemigroup`,
  `DiscreteGL.norm_sq_nldglSemigroup_le_max_R2`,
  `DiscreteGL.isForwardInvariant_closedBall_nldglSemigroup`,
  `DiscreteGL.isSemiflowOn_closedBall_nldglSemigroup`,
  `DiscreteGL.nldglSemigroup_mapsTo_closedBall_of_absorbing_time`,
  `DiscreteGL.isAbsorbingSet_restrictSemigroup_nldglSemigroup`,
  `DiscreteGL.limsup_norm_sq_nldglSemigroup_le_R2`.
* **Active and source-erratum witnesses**:
  `DiscreteGL.ldglSemigroup_single_decay_witness`,
  `DiscreteGL.nldglSemigroup_closedBall_active_witness`,
  `DiscreteGL.not_nldgl_norm_sq_nonincreasing_of_disc_neg`,
  `DiscreteGL.not_isForwardInvariant_nldgl_annulus`.

## Source correspondence

`GLEv27_NonlinearAnalysis.tex`:
- Section 2 (`\label{Lemma:unique}`): L-DGL global existence and energy bounds (`(322)–(342)`).
- Section 2 (`\label{nLDGL1}`): NL-DGL Riccati regime (`(434)–(471)`).
- Section 3 (`\eqref{eq:541}–\eqref{eq:543}`, `\label{Lemma:absorbingmu}`,
  `\label{Lemma:asymboundgamma}`): semigroups $S_u(t)$, $S_v(t)$ and absorbing balls.

## Formalization Notes

1. **Condition `\eqref{dALS0a}` in `\label{nLDGL1}` (Case 1) and `\label{Lemma:absorbingmu}`
   (Cases 1–2)**: The paper claims that $(\delta - 1)^3 < 8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2$ gives
   global existence and $\|v(t)\|^2 \le \|v^0\|^2$ (`(429)`) as well as non-escaping and absorbing
   balls. In fact, $v^0 = 0$ with $g \ne 0$ immediately increases in norm, and antisymmetric
   two-site data $v^0 = M(e_0 - e_1)$ blow up in finite time even when
   $(\delta - 1)^3 < 8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2$. The true dissipative trapping regime is
   $(\delta - 1)^3 > 8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2$ (`\eqref{dALS0b}`, `0 < nldglDisc`) with
   initial norm squared `≤ nldglR1`, rather than `R_{v,0}^2 = (δ - 1) / (2√(1+β²))` when $g \ne 0$.
2. **Non-invariance of the annulus `\eqref{dANLS0d}` (`\label{nLDGL1}` Case 2 and
   `\label{Lemma:absorbingmu}` Case 3)**: The annulus
   $\{v \in \ell^2 : R_2 < \|v\|^2 \le R_1\}$ is not forward invariant when $g \ne 0$, and
   trajectories starting in it need not satisfy $\|v(t)\|^2 \to R_2$; the sharp asymptotic bound is
   $\limsup_{t \to \infty} \|v(t)\|^2 \le R_2$, and closed balls $\overline{B}(0, R)$ with
   $R_2 \le R^2 \le R_1$ are forward invariant.
3. **Exponents and labels**: `(461)` prints $(\|v\|_{l^2})^2$ instead of $(\|v\|_{l^2})^4$, and
   `(705)` prints $\tilde{\delta}$ in place of $\delta_0$.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2104_00338

/-! ### 1. Salerno Uniqueness and Finite-Horizon Continuation -/

section SalernoContinuation

/-- Two local forward solutions of `DiscreteGL.salernoOp` on `[0, T]` starting from the same
initial datum `u₀` coincide on `[0, T]`. -/
theorem eqOn_Icc_of_isLocalForwardODESol_salernoOp (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {u y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u)
    (hy : ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T y) :
    Set.EqOn u y (Set.Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn
    ((locallyLipschitz_salernoOp α β γ μ δ g).locallyLipschitzOn (s := Set.univ)) hu hy

/-- Two global forward solutions of `DiscreteGL.salernoOp` on `[0, ∞)` starting from the same
initial datum `u₀` coincide on `[0, ∞)`. -/
theorem eqOn_Ici_of_isGlobalForwardODESol_salernoOp (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {u y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ u)
    (hy : ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ y) :
    Set.EqOn u y (Set.Ici 0) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn
    ((locallyLipschitz_salernoOp α β γ μ δ g).locallyLipschitzOn (s := Set.univ)) hu hy

/-- **Finite-horizon continuation from a priori norm bounds**: if `0 ≤ T` and every local forward
solution of `DiscreteGL.salernoOp α β γ μ δ g` starting at `u₀` on `[0, T']` (`T' ≤ T`) stays
bounded in norm by `M`, then a unique local forward solution exists on `[0, T]` and stays bounded
by `M`. -/
theorem existsUnique_localForwardODESol_salernoOp_of_norm_bound (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T M : ℝ} (hT : 0 ≤ T)
    (hbound : ∀ T' ∈ Set.Icc 0 T, ∀ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T' u →
        ∀ t ∈ Set.Icc 0 T', ‖u t‖ ≤ M) :
    ∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u ∧
      (∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ M) ∧
      ∀ y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T y →
          Set.EqOn y u (Set.Icc 0 T) := by
  rcases exists_maximalForwardODESol_salernoOp α β γ μ δ g u₀ with
    ⟨u, hu, _⟩ | ⟨Tstar, hTstar, u, _, hu, _, hblow⟩
  · have hloc := hu.restrict_Icc hT
    exact ⟨u, hloc, hbound T ⟨hT, le_rfl⟩ u hloc,
      fun y hy ↦ eqOn_Icc_of_isLocalForwardODESol_salernoOp α β γ μ δ g u₀ hy hloc⟩
  · by_cases hlt : T < Tstar
    · have hloc := hu.restrict_Icc hT hlt
      exact ⟨u, hloc, hbound T ⟨hT, le_rfl⟩ u hloc,
        fun y hy ↦ eqOn_Icc_of_isLocalForwardODESol_salernoOp α β γ μ δ g u₀ hy hloc⟩
    · have hTstar_le : Tstar ≤ T := not_lt.mp hlt
      rw [Filter.tendsto_atTop] at hblow
      obtain ⟨t, ht_norm, ht_Ico⟩ := ((hblow (M + 1)).and (Ico_mem_nhdsLT hTstar)).exists
      have hloc := hu.restrict_Icc ht_Ico.1 ht_Ico.2
      have hle := hbound t ⟨ht_Ico.1, ht_Ico.2.le.trans hTstar_le⟩ u hloc t ⟨ht_Ico.1, le_rfl⟩
      linarith

end SalernoContinuation

/-! ### 2. L-DGL Global Well-Posedness, Dissipative Semigroup, and Absorbing Balls -/

section LDGLGlobal

private lemma hasDerivAt_norm_sq_ldgl_Ioo (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {T : ℝ} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ u₀ T u)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2)
      (-2 * (δ - 1) * ‖u t‖ ^ 2 - 2 * ∑' n : ℤ, ‖u t (n + 1) - u t n‖ ^ 2 -
        2 * ∑' n : ℤ, ‖u t n‖ ^ 4 + 2 * ⟪g, u t⟫_ℝ) t := by
  have hd := hasDerivWithinAt_norm_sq_ldglOp α β δ g u₀ hu (Ioo_subset_Icc_self ht)
  exact (hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2))

private lemma ldgl_deriv_norm_sq_le_general (δ : ℝ) (g x : lp (fun _ : ℤ ↦ ℂ) 2) :
    -2 * (δ - 1) * ‖x‖ ^ 2 - 2 * ∑' n : ℤ, ‖x (n + 1) - x n‖ ^ 2 -
        2 * ∑' n : ℤ, ‖x n‖ ^ 4 + 2 * ⟪g, x⟫_ℝ ≤
      (2 * |1 - δ| + 1) * ‖x‖ ^ 2 + ‖g‖ ^ 2 := by
  have h1 : 0 ≤ ∑' n : ℤ, ‖x (n + 1) - x n‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑' n : ℤ, ‖x n‖ ^ 4 := tsum_nonneg fun _ ↦ by positivity
  have hcs : 2 * ⟪g, x⟫_ℝ ≤ ‖x‖ ^ 2 + ‖g‖ ^ 2 := by
    have hinner := real_inner_le_norm g x
    nlinarith [sq_nonneg (‖g‖ - ‖x‖)]
  have hdamp : -2 * (δ - 1) * ‖x‖ ^ 2 ≤ 2 * |1 - δ| * ‖x‖ ^ 2 := by
    have hab : -(δ - 1) ≤ |1 - δ| := by
      have : -(δ - 1) = 1 - δ := by ring
      rw [this]
      exact le_abs_self _
    have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    nlinarith
  linarith

private lemma two_mul_inner_le_dissipative {δ : ℝ} (hδ : 1 < δ) (g x : lp (fun _ : ℤ ↦ ℂ) 2) :
    2 * ⟪g, x⟫_ℝ ≤ (δ - 1) * ‖x‖ ^ 2 + ‖g‖ ^ 2 / (δ - 1) := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hinner := real_inner_le_norm g x
  have hsq := sq_nonneg (Real.sqrt (δ - 1) * ‖x‖ - ‖g‖ / Real.sqrt (δ - 1))
  have hne : Real.sqrt (δ - 1) ≠ 0 := (Real.sqrt_pos.mpr hδpos).ne'
  have hsq_eq : (Real.sqrt (δ - 1) * ‖x‖ - ‖g‖ / Real.sqrt (δ - 1)) ^ 2 =
      (δ - 1) * ‖x‖ ^ 2 - 2 * ‖g‖ * ‖x‖ + ‖g‖ ^ 2 / (δ - 1) := by
    field_simp [hne]; rw [Real.sq_sqrt hδpos.le]; ring
  linarith

private lemma ldgl_deriv_norm_sq_le_dissipative {δ : ℝ} (hδ : 1 < δ)
    (g x : lp (fun _ : ℤ ↦ ℂ) 2) :
    -2 * (δ - 1) * ‖x‖ ^ 2 - 2 * ∑' n : ℤ, ‖x (n + 1) - x n‖ ^ 2 -
        2 * ∑' n : ℤ, ‖x n‖ ^ 4 + 2 * ⟪g, x⟫_ℝ ≤
      -(δ - 1) * ‖x‖ ^ 2 + ‖g‖ ^ 2 / (δ - 1) := by
  have h1 : 0 ≤ ∑' n : ℤ, ‖x (n + 1) - x n‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑' n : ℤ, ‖x n‖ ^ 4 := tsum_nonneg fun _ ↦ by positivity
  linarith [two_mul_inner_le_dissipative hδ g x]

/-- **General a priori growth bound for local forward L-DGL solutions** (valid for every
$\delta \in \mathbb{R}$): with $K = 2|1 - \delta| + 1 > 0$,
$\|u(t)\|^2 \le \|u^0\|^2 e^{Kt} + \frac{\|g\|^2}{K}(e^{Kt} - 1)$ on $[0, T]$. -/
theorem ldgl_norm_sq_le_of_local (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {T : ℝ} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ u₀ T u) :
    let K : ℝ := 2 * |1 - δ| + 1
    ∀ t ∈ Set.Icc 0 T,
      ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (K * t) + (‖g‖ ^ 2 / K) * (Real.exp (K * t) - 1) := by
  intro K t ht
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hcont : ContinuousOn (fun s ↦ ‖u s‖ ^ 2) (Set.Icc 0 T) :=
    (hu.continuousOn.norm).pow 2
  have hderiv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun r ↦ ‖u r‖ ^ 2)
      (-2 * (δ - 1) * ‖u s‖ ^ 2 - 2 * ∑' n : ℤ, ‖u s (n + 1) - u s n‖ ^ 2 -
        2 * ∑' n : ℤ, ‖u s n‖ ^ 4 + 2 * ⟪g, u s⟫_ℝ) s :=
    fun s hs ↦ hasDerivAt_norm_sq_ldgl_Ioo α β δ g u₀ hu hs
  have hineq : ∀ s ∈ Set.Ioo 0 T,
      (-2 * (δ - 1) * ‖u s‖ ^ 2 - 2 * ∑' n : ℤ, ‖u s (n + 1) - u s n‖ ^ 2 -
        2 * ∑' n : ℤ, ‖u s n‖ ^ 4 + 2 * ⟪g, u s⟫_ℝ) + (-K) * ‖u s‖ ^ 2 ≤
        ‖g‖ ^ 2 := by
    intro s _
    linarith [ldgl_deriv_norm_sq_le_general δ g (u s)]
  have hgr := scalar_gronwall_le_of_deriv_add_mul_le hcont hderiv hineq (neg_ne_zero.mpr hKpos.ne')
    t ht
  rw [hu.apply_zero] at hgr
  have halg : ‖u₀‖ ^ 2 * Real.exp (-(-K) * t) + (‖g‖ ^ 2 / (-K)) * (1 - Real.exp (-(-K) * t)) =
      ‖u₀‖ ^ 2 * Real.exp (K * t) + (‖g‖ ^ 2 / K) * (Real.exp (K * t) - 1) := by
    have : -(-K) * t = K * t := by ring
    rw [this]
    field_simp [hKpos.ne']
    ring
  exact hgr.trans_eq halg

/-- **Dissipative energy estimate for local forward L-DGL solutions** (`1 < δ`):
$\|u(t)\|^2 \le \|u^0\|^2 e^{-(\delta - 1)t} +
\frac{\|g\|^2}{(\delta - 1)^2}(1 - e^{-(\delta - 1)t})$ for all $t \in [0, T]$. -/
theorem ldgl_norm_sq_le_of_local_of_one_lt (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (-(δ - 1) * t) +
        (‖g‖ ^ 2 / (δ - 1) ^ 2) * (1 - Real.exp (-(δ - 1) * t)) := by
  intro t ht
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hcont : ContinuousOn (fun s ↦ ‖u s‖ ^ 2) (Set.Icc 0 T) :=
    (hu.continuousOn.norm).pow 2
  have hderiv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun r ↦ ‖u r‖ ^ 2)
      (-2 * (δ - 1) * ‖u s‖ ^ 2 - 2 * ∑' n : ℤ, ‖u s (n + 1) - u s n‖ ^ 2 -
        2 * ∑' n : ℤ, ‖u s n‖ ^ 4 + 2 * ⟪g, u s⟫_ℝ) s :=
    fun s hs ↦ hasDerivAt_norm_sq_ldgl_Ioo α β δ g u₀ hu hs
  have hineq : ∀ s ∈ Set.Ioo 0 T,
      (-2 * (δ - 1) * ‖u s‖ ^ 2 - 2 * ∑' n : ℤ, ‖u s (n + 1) - u s n‖ ^ 2 -
        2 * ∑' n : ℤ, ‖u s n‖ ^ 4 + 2 * ⟪g, u s⟫_ℝ) + (δ - 1) * ‖u s‖ ^ 2 ≤
        ‖g‖ ^ 2 / (δ - 1) := by
    intro s _
    linarith [ldgl_deriv_norm_sq_le_dissipative hδ g (u s)]
  have hgr := scalar_gronwall_le_of_deriv_add_mul_le hcont hderiv hineq hδpos.ne' t ht
  rw [hu.apply_zero] at hgr
  have hdiv : (‖g‖ ^ 2 / (δ - 1)) / (δ - 1) = ‖g‖ ^ 2 / (δ - 1) ^ 2 := by
    field_simp [hδpos.ne']
  rw [hdiv] at hgr
  exact hgr

/-- **Global existence and uniqueness for L-DGL** for every $\alpha, \beta, \delta \in \mathbb{R}$
and all $g, u^0 \in \ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem existsUnique_globalForwardODESol_ldglOp (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (ldglOp α β δ g) Set.univ u₀ u ∧
      ∀ y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (ldglOp α β δ g) Set.univ u₀ y →
          Set.EqOn y u (Set.Ici 0) := by
  rcases exists_maximalForwardODESol_salernoOp α β 1 0 δ g u₀ with
    ⟨u, hu, huniq⟩ | ⟨Tstar, hTstar, u, _, hu, _, hblow⟩
  · refine ⟨u, by simpa only [ldglOp_def] using hu, fun y hy ↦ ?_⟩
    exact huniq y (by simpa only [ldglOp_def] using hy)
  · exfalso
    let K : ℝ := 2 * |1 - δ| + 1
    have hKpos : 0 < K := by dsimp [K]; positivity
    let M : ℝ := Real.sqrt (‖u₀‖ ^ 2 * Real.exp (K * Tstar) +
      (‖g‖ ^ 2 / K) * (Real.exp (K * Tstar) - 1))
    rw [Filter.tendsto_atTop] at hblow
    obtain ⟨t, ht_norm, ht_Ico⟩ := ((hblow (M + 1)).and (Ico_mem_nhdsLT hTstar)).exists
    have hloc : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ u₀ t u := by
      simpa only [ldglOp_def] using hu.restrict_Icc ht_Ico.1 ht_Ico.2
    have hle := ldgl_norm_sq_le_of_local α β δ g u₀ hloc t ⟨ht_Ico.1, le_rfl⟩
    have hexp_le : Real.exp (K * t) ≤ Real.exp (K * Tstar) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_Ico.2.le hKpos.le)
    have hsq_le : ‖u t‖ ^ 2 ≤ M ^ 2 := by
      have harg_nonneg : 0 ≤ ‖u₀‖ ^ 2 * Real.exp (K * Tstar) +
          (‖g‖ ^ 2 / K) * (Real.exp (K * Tstar) - 1) := by
        have h1 : 1 ≤ Real.exp (K * Tstar) :=
          Real.one_le_exp (mul_nonneg hKpos.le hTstar.le)
        positivity
      rw [Real.sq_sqrt harg_nonneg]
      have hg_nonneg : 0 ≤ ‖g‖ ^ 2 / K := by positivity
      calc ‖u t‖ ^ 2
          ≤ ‖u₀‖ ^ 2 * Real.exp (K * t) + (‖g‖ ^ 2 / K) * (Real.exp (K * t) - 1) := hle
        _ ≤ ‖u₀‖ ^ 2 * Real.exp (K * Tstar) + (‖g‖ ^ 2 / K) * (Real.exp (K * Tstar) - 1) := by
            gcongr
    have hnorm_le : ‖u t‖ ≤ M := by
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq_le
    linarith

/-- The continuous nonlinear semigroup $\{S_u(t)\}_{t \ge 0}$ generated by the L-DGL equation on
$\ell^2(\mathbb{Z}, \mathbb{C})$, normalized to `u₀` for `t < 0`. -/
def ldglSemigroup (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    (t : ℝ) (u₀ : lp (fun _ : ℤ ↦ ℂ) 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  if 0 ≤ t then (existsUnique_globalForwardODESol_ldglOp α β δ g u₀).choose t else u₀

/-- Definitional formula for `DiscreteGL.ldglSemigroup`. -/
theorem ldglSemigroup_def (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    (t : ℝ) (u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ldglSemigroup α β δ g t u₀ =
      if 0 ≤ t then (existsUnique_globalForwardODESol_ldglOp α β δ g u₀).choose t else u₀ :=
  rfl

/-- At `t = 0`, `DiscreteGL.ldglSemigroup` acts as the identity. -/
@[simp, grind =]
theorem ldglSemigroup_zero (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ldglSemigroup α β δ g 0 u₀ = u₀ := by
  rw [ldglSemigroup_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  exact (existsUnique_globalForwardODESol_ldglOp α β δ g u₀).choose_spec.1.apply_zero

/-- For `t < 0`, `DiscreteGL.ldglSemigroup` returns `u₀`. -/
theorem ldglSemigroup_of_neg (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {t : ℝ} (ht : t < 0) :
    ldglSemigroup α β δ g t u₀ = u₀ := by
  rw [ldglSemigroup_def, ite_eq_right_iff.mpr fun h ↦ absurd (ht.trans_le h) (lt_irrefl t)]

/-- For every `u₀ ∈ ℓ²(ℤ, ℂ)`, `t ↦ ldglSemigroup α β δ g t u₀` is a global forward ODE solution
of `DiscreteGL.ldglOp α β δ g` on `[0, ∞)` starting at `u₀`. -/
theorem isGlobalForwardODESol_ldglSemigroup (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ODE.IsGlobalForwardODESol (ldglOp α β δ g) Set.univ u₀
      (fun t ↦ ldglSemigroup α β δ g t u₀) := by
  have hsol := (existsUnique_globalForwardODESol_ldglOp α β δ g u₀).choose_spec.1
  refine hsol.congr fun t ht ↦ ?_
  rw [ldglSemigroup_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp ht) h]

/-- Any global forward ODE solution of `DiscreteGL.ldglOp α β δ g` starting at `u₀` coincides
with `t ↦ ldglSemigroup α β δ g t u₀` on `[0, ∞)`. -/
theorem eqOn_ldglSemigroup_of_isGlobalForwardODESol (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hy : ODE.IsGlobalForwardODESol (ldglOp α β δ g) Set.univ u₀ y) :
    Set.EqOn y (fun t ↦ ldglSemigroup α β δ g t u₀) (Set.Ici 0) := by
  have heq := (existsUnique_globalForwardODESol_ldglOp α β δ g u₀).choose_spec.2 y hy
  intro t ht
  dsimp only
  rw [ldglSemigroup_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp ht) h]
  exact heq ht

/-- Semigroup composition property `S_u(t + s) u₀ = S_u(t) (S_u(s) u₀)` for `0 ≤ t`, `0 ≤ s`. -/
theorem ldglSemigroup_add (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ldglSemigroup α β δ g (t + s) u₀ =
      ldglSemigroup α β δ g t (ldglSemigroup α β δ g s u₀) := by
  have hshift := (isGlobalForwardODESol_ldglSemigroup α β δ g u₀).shift hs
  exact eqOn_ldglSemigroup_of_isGlobalForwardODESol α β δ g (ldglSemigroup α β δ g s u₀) hshift ht

/-- Time continuity of `t ↦ ldglSemigroup α β δ g t u₀` on `[0, ∞)`. -/
theorem continuousOn_time_ldglSemigroup (α β δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ContinuousOn (fun t ↦ ldglSemigroup α β δ g t u₀) (Set.Ici 0) :=
  (isGlobalForwardODESol_ldglSemigroup α β δ g u₀).continuousOn

/-- For every `t ≥ 0`, the time-`t` map `ldglSemigroup α β δ g t` is continuous on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem continuous_ldglSemigroup (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (ldglSemigroup α β δ g t) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hu := (isGlobalForwardODESol_ldglSemigroup α β δ g u₀).restrict_Icc ht
  have hu' : ODE.IsLocalForwardODESol (salernoOp α β 1 0 δ g) Set.univ u₀ t
      (fun s ↦ ldglSemigroup α β δ g s u₀) := by
    simpa only [ldglOp_def] using hu
  obtain ⟨r, hr_pos, hdep⟩ := continuous_dependence_salernoOp α β 1 0 δ g u₀ hu' hε
  refine ⟨r, hr_pos, fun v₀ hv₀ ↦ ?_⟩
  rw [dist_eq_norm] at hv₀ ⊢
  obtain ⟨v, hv, hlt, _⟩ := hdep v₀ hv₀
  have hv_ldgl : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ v₀ t v := by
    simpa only [ldglOp_def] using hv
  have hv_eq := eqOn_Icc_of_isLocalForwardODESol_salernoOp α β 1 0 δ g v₀
    (by simpa only [ldglOp_def] using
      (isGlobalForwardODESol_ldglSemigroup α β δ g v₀).restrict_Icc ht)
    (by simpa only [ldglOp_def] using hv_ldgl)
    ⟨ht, le_rfl⟩
  rw [hv_eq]
  exact hlt t ⟨ht, le_rfl⟩

/-- `DiscreteGL.ldglSemigroup α β δ g` is a continuous dynamical semigroup on
$\ell^2(\mathbb{Z}, \mathbb{C})$ for all $\alpha, \beta, \delta \in \mathbb{R}$ and
$g \in \ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem isContinuousSemigroup_ldglSemigroup (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    Dynamics.Semigroup.IsContinuousSemigroup (ldglSemigroup α β δ g) :=
  ⟨ldglSemigroup_zero α β δ g, fun _ _ ht hs u₀ ↦ ldglSemigroup_add α β δ g u₀ ht hs,
    fun _ ht ↦ continuous_ldglSemigroup α β δ g ht⟩

/-- Sharp exponential energy bound for `DiscreteGL.ldglSemigroup` (`1 < δ`). -/
theorem norm_sq_ldglSemigroup_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖ldglSemigroup α β δ g t u₀‖ ^ 2 ≤
      ‖u₀‖ ^ 2 * Real.exp (-(δ - 1) * t) +
        (‖g‖ ^ 2 / (δ - 1) ^ 2) * (1 - Real.exp (-(δ - 1) * t)) :=
  ldgl_norm_sq_le_of_local_of_one_lt α β hδ g u₀
    ((isGlobalForwardODESol_ldglSemigroup α β δ g u₀).restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Uniform-in-time energy bound for `DiscreteGL.ldglSemigroup` (`1 < δ`):
$\|S_u(t) u^0\|^2 \le \max(\|u^0\|^2, \|g\|^2 / (\delta - 1)^2)$. -/
theorem norm_sq_ldglSemigroup_le_max (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖ldglSemigroup α β δ g t u₀‖ ^ 2 ≤ max (‖u₀‖ ^ 2) (‖g‖ ^ 2 / (δ - 1) ^ 2) := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hle := norm_sq_ldglSemigroup_le α β hδ g u₀ ht
  have hexp_pos : 0 < Real.exp (-(δ - 1) * t) := Real.exp_pos _
  have hexp_le : Real.exp (-(δ - 1) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set M := max (‖u₀‖ ^ 2) (‖g‖ ^ 2 / (δ - 1) ^ 2)
  have h1 : ‖u₀‖ ^ 2 * Real.exp (-(δ - 1) * t) ≤ M * Real.exp (-(δ - 1) * t) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_pos.le
  have h2 : (‖g‖ ^ 2 / (δ - 1) ^ 2) * (1 - Real.exp (-(δ - 1) * t)) ≤
      M * (1 - Real.exp (-(δ - 1) * t)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hexp_le)
  linarith

/-- Asymptotic `limsup` energy bound for `DiscreteGL.ldglSemigroup` (`1 < δ`):
$\limsup_{t \to \infty} \|S_u(t) u^0\|^2 \le \|g\|^2 / (\delta - 1)^2$. -/
theorem limsup_norm_sq_ldglSemigroup_le (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Filter.limsup (fun t : ℝ ↦ ‖ldglSemigroup α β δ g t u₀‖ ^ 2) Filter.atTop ≤
      ‖g‖ ^ 2 / (δ - 1) ^ 2 := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have htend : Filter.Tendsto (fun t : ℝ ↦
      ‖u₀‖ ^ 2 * Real.exp (-(δ - 1) * t) +
        (‖g‖ ^ 2 / (δ - 1) ^ 2) * (1 - Real.exp (-(δ - 1) * t)))
      Filter.atTop (𝓝 (‖g‖ ^ 2 / (δ - 1) ^ 2)) := by
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(δ - 1) * t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδpos))
    simpa using ((tendsto_const_nhds (x := ‖u₀‖ ^ 2)).mul hexp).add
      ((tendsto_const_nhds (x := ‖g‖ ^ 2 / (δ - 1) ^ 2)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp))
  have hle : Filter.limsup (fun t : ℝ ↦ ‖ldglSemigroup α β δ g t u₀‖ ^ 2) Filter.atTop ≤
      Filter.limsup (fun t : ℝ ↦
        ‖u₀‖ ^ 2 * Real.exp (-(δ - 1) * t) +
          (‖g‖ ^ 2 / (δ - 1) ^ 2) * (1 - Real.exp (-(δ - 1) * t))) Filter.atTop := by
    refine Filter.limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact norm_sq_ldglSemigroup_le α β hδ g u₀ ht
    · exact isCoboundedUnder_le_of_eventually_le (l := Filter.atTop) (x := (0 : ℝ))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    · exact htend.isBoundedUnder_le
  exact hle.trans_eq htend.limsup_eq

/-- Asymptotic L-DGL absorbing radius $\rho = \|g\|_{\ell^2} / (\delta - 1)$. -/
def ldglAbsorbRadius (δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) : ℝ :=
  ‖g‖ / (δ - 1)

/-- Definitional formula for `DiscreteGL.ldglAbsorbRadius`. -/
theorem ldglAbsorbRadius_def (δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    ldglAbsorbRadius δ g = ‖g‖ / (δ - 1) :=
  rfl

/-- Explicit L-DGL absorbing-ball entry time: `0` when $R \le \tilde{\rho}$, and
$t_0 = \frac{1}{\delta - 1} \log\!\left(\frac{R^2 - \rho^2}{\tilde{\rho}^2 - \rho^2}\right)$
when $R > \tilde{\rho}$. -/
def ldglAbsorbTime (δ R ρ ρtilde : ℝ) : ℝ :=
  if R ≤ ρtilde then 0
  else (δ - 1)⁻¹ * Real.log ((R ^ 2 - ρ ^ 2) / (ρtilde ^ 2 - ρ ^ 2))

/-- Definitional formula for `DiscreteGL.ldglAbsorbTime`. -/
theorem ldglAbsorbTime_def (δ R ρ ρtilde : ℝ) :
    ldglAbsorbTime δ R ρ ρtilde =
      if R ≤ ρtilde then 0
      else (δ - 1)⁻¹ * Real.log ((R ^ 2 - ρ ^ 2) / (ρtilde ^ 2 - ρ ^ 2)) :=
  rfl

/-- Nonnegativity of `DiscreteGL.ldglAbsorbTime` when `1 < δ` and `0 ≤ ρ < ρtilde`. -/
theorem ldglAbsorbTime_nonneg {δ R ρ ρtilde : ℝ} (hδ : 1 < δ) (hρ0 : 0 ≤ ρ) (hρ : ρ < ρtilde) :
    0 ≤ ldglAbsorbTime δ R ρ ρtilde := by
  rw [ldglAbsorbTime_def]
  split_ifs with hR
  · exact le_rfl
  · have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
    have hRgt : ρtilde < R := lt_of_not_ge hR
    have hden : 0 < ρtilde ^ 2 - ρ ^ 2 := sub_pos.mpr (by nlinarith)
    have hge1 : 1 ≤ (R ^ 2 - ρ ^ 2) / (ρtilde ^ 2 - ρ ^ 2) :=
      (one_le_div hden).mpr (by nlinarith)
    exact mul_nonneg (inv_nonneg.mpr hδpos.le) (Real.log_nonneg hge1)

/-- **Explicit entry-time absorption into $\overline{B}(0, \tilde{\rho})$ for L-DGL**: for `1 < δ`,
`ldglAbsorbRadius δ g < ρtilde`, and `t ≥ ldglAbsorbTime δ R (ldglAbsorbRadius δ g) ρtilde`,
`ldglSemigroup α β δ g t` maps `Metric.closedBall 0 R` into `Metric.closedBall 0 ρtilde`. -/
theorem ldglSemigroup_mapsTo_closedBall_of_absorbing_time (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {R ρtilde : ℝ}
    (hρ : ldglAbsorbRadius δ g < ρtilde)
    {t : ℝ} (ht : ldglAbsorbTime δ R (ldglAbsorbRadius δ g) ρtilde ≤ t) :
    Set.MapsTo (ldglSemigroup α β δ g t) (Metric.closedBall 0 R) (Metric.closedBall 0 ρtilde) := by
  set ρ := ldglAbsorbRadius δ g
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hρ0 : 0 ≤ ρ := by dsimp [ρ, ldglAbsorbRadius]; positivity
  have hρtilde_pos : 0 < ρtilde := hρ0.trans_lt hρ
  have ht0 : 0 ≤ t := (ldglAbsorbTime_nonneg hδ hρ0 hρ).trans ht
  have hρ_sq : ‖g‖ ^ 2 / (δ - 1) ^ 2 = ρ ^ 2 := by
    dsimp [ρ, ldglAbsorbRadius]; field_simp [hδpos.ne']
  intro u₀ hu₀
  rw [Metric.mem_closedBall, dist_zero_right] at hu₀ ⊢
  have hR : 0 ≤ R := (norm_nonneg u₀).trans hu₀
  have hnorm_sq : ‖ldglSemigroup α β δ g t u₀‖ ^ 2 ≤ ρtilde ^ 2 := by
    have hle := norm_sq_ldglSemigroup_le α β hδ g u₀ ht0
    rw [hρ_sq] at hle
    have hu₀_sq : ‖u₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u₀]
    have hexp_pos : 0 < Real.exp (-(δ - 1) * t) := Real.exp_pos _
    have hexp_le_one : Real.exp (-(δ - 1) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    by_cases hRρ : R ≤ ρtilde
    · have h1 : ‖u₀‖ ^ 2 * Real.exp (-(δ - 1) * t) ≤ ρtilde ^ 2 * Real.exp (-(δ - 1) * t) :=
        mul_le_mul_of_nonneg_right (hu₀_sq.trans (by nlinarith)) hexp_pos.le
      have h2 : ρ ^ 2 * (1 - Real.exp (-(δ - 1) * t)) ≤
          ρtilde ^ 2 * (1 - Real.exp (-(δ - 1) * t)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hexp_le_one)
      linarith
    · have hRgt : ρtilde < R := lt_of_not_ge hRρ
      have hnum_pos : 0 < R ^ 2 - ρ ^ 2 := sub_pos.mpr (by nlinarith)
      have hden_pos : 0 < ρtilde ^ 2 - ρ ^ 2 := sub_pos.mpr (by nlinarith)
      rw [ldglAbsorbTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h hRρ] at ht
      have hmul_le : Real.log ((R ^ 2 - ρ ^ 2) / (ρtilde ^ 2 - ρ ^ 2)) ≤ (δ - 1) * t := by
        have h' := mul_le_mul_of_nonneg_left ht hδpos.le
        simpa [← mul_assoc, mul_inv_cancel₀ hδpos.ne'] using h'
      have hexp_ge : (R ^ 2 - ρ ^ 2) / (ρtilde ^ 2 - ρ ^ 2) ≤ Real.exp ((δ - 1) * t) := by
        simpa [Real.exp_log (div_pos hnum_pos hden_pos)] using Real.exp_le_exp.mpr hmul_le
      have hexp_inv : Real.exp (-(δ - 1) * t) ≤ (ρtilde ^ 2 - ρ ^ 2) / (R ^ 2 - ρ ^ 2) := by
        have hpos_e : 0 < Real.exp ((δ - 1) * t) := Real.exp_pos _
        have hneg : -(δ - 1) * t = -((δ - 1) * t) := by ring
        rw [hneg, Real.exp_neg, ← one_div]
        simpa [one_div_div] using (one_div_le_one_div_of_le (div_pos hnum_pos hden_pos) hexp_ge)
      have hstep : (R ^ 2 - ρ ^ 2) * Real.exp (-(δ - 1) * t) ≤ ρtilde ^ 2 - ρ ^ 2 := by
        simpa [mul_div_cancel₀ _ hnum_pos.ne'] using
          mul_le_mul_of_nonneg_left hexp_inv hnum_pos.le
      have h2 : ‖u₀‖ ^ 2 * Real.exp (-(δ - 1) * t) + ρ ^ 2 * (1 - Real.exp (-(δ - 1) * t)) ≤
          (R ^ 2 - ρ ^ 2) * Real.exp (-(δ - 1) * t) + ρ ^ 2 := by
        have : ‖u₀‖ ^ 2 * Real.exp (-(δ - 1) * t) ≤ R ^ 2 * Real.exp (-(δ - 1) * t) :=
          mul_le_mul_of_nonneg_right hu₀_sq hexp_pos.le
        linarith
      linarith
  exact (sq_le_sq₀ (norm_nonneg _) hρtilde_pos.le).mp hnorm_sq

/-- For `1 < δ` and every `ρtilde > ldglAbsorbRadius δ g`, `Metric.closedBall 0 ρtilde` is an
absorbing set for `DiscreteGL.ldglSemigroup α β δ g`. -/
theorem isAbsorbingSet_closedBall_ldglSemigroup (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) {ρtilde : ℝ} (hρ : ldglAbsorbRadius δ g < ρtilde) :
    Dynamics.Semigroup.IsAbsorbingSet (ldglSemigroup α β δ g) (Metric.closedBall 0 ρtilde) := by
  rw [Dynamics.Semigroup.isAbsorbingSet_iff]
  intro B hB
  obtain ⟨R, hRB⟩ := hB.subset_closedBall 0
  have hρ0 : 0 ≤ ldglAbsorbRadius δ g := by
    rw [ldglAbsorbRadius_def]; exact div_nonneg (norm_nonneg g) (sub_pos.mpr hδ).le
  refine ⟨ldglAbsorbTime δ R (ldglAbsorbRadius δ g) ρtilde,
    ldglAbsorbTime_nonneg hδ hρ0 hρ, fun t ht ↦ ?_⟩
  rw [Set.image_subset_iff]
  intro x hx
  exact ldglSemigroup_mapsTo_closedBall_of_absorbing_time α β hδ g hρ ht (hRB hx)

/-- For `1 < δ`, the L-DGL semigroup `DiscreteGL.ldglSemigroup α β δ g` is ultimately dissipative on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem isUltimatelyDissipative_ldglSemigroup (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    Dynamics.Semigroup.IsUltimatelyDissipative (ldglSemigroup α β δ g) :=
  ⟨Metric.closedBall 0 (ldglAbsorbRadius δ g + 1), Metric.isBounded_closedBall,
    isAbsorbingSet_closedBall_ldglSemigroup α β hδ g (by linarith)⟩

end LDGLGlobal

/-! ### 3. NL-DGL Riccati Regimes, Restricted Semiflow, and Absorbing Balls -/

section NLDGLGlobal

/-- The NL-DGL Riccati discriminant
$D(\beta, \delta, g) = (\delta - 1)^2 - \frac{8\sqrt{1 + \beta^2}\|g\|_{\ell^2}^2}{\delta - 1}$. -/
def nldglDisc (β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) : ℝ :=
  riccatiDisc (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1))

/-- Definitional formula for `DiscreteGL.nldglDisc`. -/
theorem nldglDisc_def (β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglDisc β δ g = riccatiDisc (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1)) :=
  rfl

/-- Upper NL-DGL Riccati trapping threshold $R_1(\beta, \delta, g)$. -/
def nldglR1 (β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) : ℝ :=
  riccatiR1 (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1))

/-- Definitional formula for `DiscreteGL.nldglR1`. -/
theorem nldglR1_def (β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglR1 β δ g = riccatiR1 (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1)) :=
  rfl

/-- Lower NL-DGL Riccati asymptotic radius squared $R_2(\beta, \delta, g)$. -/
def nldglR2 (β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) : ℝ :=
  riccatiR2 (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1))

/-- Definitional formula for `DiscreteGL.nldglR2`. -/
theorem nldglR2_def (β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglR2 β δ g = riccatiR2 (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1)) :=
  rfl

/-- For `1 < δ`, equivalence between `0 < nldglDisc β δ g` and
$8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2 < (\delta - 1)^3$. -/
theorem nldglDisc_pos_iff (β : ℝ) {δ : ℝ} (hδ : 1 < δ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    0 < nldglDisc β δ g ↔ 8 * Real.sqrt (1 + β ^ 2) * ‖g‖ ^ 2 < (δ - 1) ^ 3 := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  rw [nldglDisc_def, riccatiDisc_def]
  have hid : (δ - 1) ^ 2 - 4 * (2 * Real.sqrt (1 + β ^ 2)) * (‖g‖ ^ 2 / (δ - 1)) =
      ((δ - 1) ^ 3 - 8 * Real.sqrt (1 + β ^ 2) * ‖g‖ ^ 2) / (δ - 1) := by
    field_simp [hδpos.ne']
    ring
  rw [hid, div_pos_iff_of_pos_right hδpos, sub_pos]

/-- For `1 < δ`, equivalence between `0 ≤ nldglDisc β δ g` and
$8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2 \le (\delta - 1)^3$. -/
theorem nldglDisc_nonneg_iff (β : ℝ) {δ : ℝ} (hδ : 1 < δ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    0 ≤ nldglDisc β δ g ↔ 8 * Real.sqrt (1 + β ^ 2) * ‖g‖ ^ 2 ≤ (δ - 1) ^ 3 := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  rw [nldglDisc_def, riccatiDisc_def]
  have hid : (δ - 1) ^ 2 - 4 * (2 * Real.sqrt (1 + β ^ 2)) * (‖g‖ ^ 2 / (δ - 1)) =
      ((δ - 1) ^ 3 - 8 * Real.sqrt (1 + β ^ 2) * ‖g‖ ^ 2) / (δ - 1) := by
    field_simp [hδpos.ne']
    ring
  rw [hid]
  constructor
  · intro h
    by_contra hlt
    have hneg : ((δ - 1) ^ 3 - 8 * Real.sqrt (1 + β ^ 2) * ‖g‖ ^ 2) / (δ - 1) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (not_le.mp hlt)) hδpos
    linarith
  · intro h
    exact div_nonneg (sub_nonneg.mpr h) hδpos.le

/-- For `1 < δ`, equivalence between `nldglDisc β δ g < 0` and
$(\delta - 1)^3 < 8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2$. -/
theorem nldglDisc_neg_iff (β : ℝ) {δ : ℝ} (hδ : 1 < δ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglDisc β δ g < 0 ↔ (δ - 1) ^ 3 < 8 * Real.sqrt (1 + β ^ 2) * ‖g‖ ^ 2 := by
  rw [← not_le, nldglDisc_nonneg_iff β hδ g, not_le]

private lemma two_mul_sqrt_one_add_sq_pos (β : ℝ) : 0 < 2 * Real.sqrt (1 + β ^ 2) := by
  have h1 : 0 < 1 + β ^ 2 := by positivity
  exact mul_pos two_pos (Real.sqrt_pos.mpr h1)

/-- Unconditional ordering `nldglR2 β δ g ≤ nldglR1 β δ g`. -/
theorem nldglR2_le_nldglR1 (β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglR2 β δ g ≤ nldglR1 β δ g :=
  riccatiR2_le_riccatiR1 (two_mul_sqrt_one_add_sq_pos β)

/-- Strict ordering `nldglR2 β δ g < nldglR1 β δ g` when `0 < nldglDisc β δ g`. -/
theorem nldglR2_lt_nldglR1 (β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) :
    nldglR2 β δ g < nldglR1 β δ g :=
  riccatiR2_lt_riccatiR1 (two_mul_sqrt_one_add_sq_pos β) hD

/-- Nonnegativity `0 ≤ nldglR2 β δ g` when `1 < δ`. -/
theorem nldglR2_nonneg (β : ℝ) {δ : ℝ} (hδ : 1 < δ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    0 ≤ nldglR2 β δ g :=
  riccatiR2_nonneg (sub_pos.mpr hδ).le (two_mul_sqrt_one_add_sq_pos β) (by positivity)

/-- Strict positivity `0 < nldglR2 β δ g` when `1 < δ` and `g ≠ 0`. -/
theorem nldglR2_pos (β : ℝ) {δ : ℝ} (hδ : 1 < δ) {g : lp (fun _ : ℤ ↦ ℂ) 2} (hg : g ≠ 0) :
    0 < nldglR2 β δ g := by
  have hC : 0 < ‖g‖ ^ 2 / (δ - 1) := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hg)) (sub_pos.mpr hδ)
  exact riccatiR2_pos (sub_pos.mpr hδ) (two_mul_sqrt_one_add_sq_pos β) hC

/-- Strict positivity `0 < nldglR1 β δ g` when `1 < δ`. -/
theorem nldglR1_pos (β : ℝ) {δ : ℝ} (hδ : 1 < δ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    0 < nldglR1 β δ g := by
  have hB := two_mul_sqrt_one_add_sq_pos β
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  rw [nldglR1_def, riccatiR1_def]
  exact div_pos (add_pos_of_pos_of_nonneg hδpos (Real.sqrt_nonneg _)) (mul_pos two_pos hB)

/-- Upper bound `nldglR1 β δ g ≤ (δ - 1) / (2 * √(1 + β²))` when `1 < δ`. -/
theorem nldglR1_le_half_ratio (β : ℝ) {δ : ℝ} (hδ : 1 < δ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglR1 β δ g ≤ (δ - 1) / (2 * Real.sqrt (1 + β ^ 2)) := by
  have hδpos : 0 < δ - 1 := sub_pos.mpr hδ
  have hB := two_mul_sqrt_one_add_sq_pos β
  have hC : 0 ≤ ‖g‖ ^ 2 / (δ - 1) := div_nonneg (sq_nonneg _) hδpos.le
  have hDle : nldglDisc β δ g ≤ (δ - 1) ^ 2 := by
    rw [nldglDisc_def, riccatiDisc_def]
    nlinarith [mul_nonneg hB.le hC]
  have hsqrt : Real.sqrt (nldglDisc β δ g) ≤ δ - 1 := by
    calc Real.sqrt (nldglDisc β δ g) ≤ Real.sqrt ((δ - 1) ^ 2) := Real.sqrt_le_sqrt hDle
      _ = δ - 1 := Real.sqrt_sq hδpos.le
  rw [nldglR1_def, riccatiR1_def, ← nldglDisc_def]
  have hnum : (δ - 1) + Real.sqrt (nldglDisc β δ g) ≤ 2 * (δ - 1) := by linarith
  calc ((δ - 1) + Real.sqrt (nldglDisc β δ g)) / (2 * (2 * Real.sqrt (1 + β ^ 2)))
      ≤ (2 * (δ - 1)) / (2 * (2 * Real.sqrt (1 + β ^ 2))) := by gcongr
    _ = (δ - 1) / (2 * Real.sqrt (1 + β ^ 2)) := by ring

private lemma abs_nonlocal_coord_le (β : ℝ) (v : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    |((((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re| ≤
      Real.sqrt (1 + β ^ 2) *
        (3 / 2 * ‖v n‖ ^ 4 + 1 / 4 * ‖v (n + 1)‖ ^ 4 + 1 / 4 * ‖v (n - 1)‖ ^ 4) := by
  have h1 :
      |((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re| ≤
        Real.sqrt (1 + β ^ 2) * (‖v n‖ ^ 3 * ‖v (n + 1)‖ + ‖v n‖ ^ 3 * ‖v (n - 1)‖) := by
    have hnorm_c : ‖(1 : ℂ) + (β : ℂ) * Complex.I‖ = Real.sqrt (1 + β ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [pow_two]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hnorm_c]
    have htri : ‖v (n + 1) + v (n - 1)‖ ≤ ‖v (n + 1)‖ + ‖v (n - 1)‖ := norm_add_le _ _
    have hpow : ‖v n‖ ^ 2 * ‖v (n + 1) + v (n - 1)‖ * ‖v n‖ ≤
        ‖v n‖ ^ 3 * ‖v (n + 1)‖ + ‖v n‖ ^ 3 * ‖v (n - 1)‖ := by
      have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ ‖v n‖ ^ 3 by positivity)
      exact (show ‖v n‖ ^ 2 * ‖v (n + 1) + v (n - 1)‖ * ‖v n‖ =
        ‖v n‖ ^ 3 * ‖v (n + 1) + v (n - 1)‖ by ring).trans_le
        (hmul.trans_eq (by ring))
    calc Real.sqrt (1 + β ^ 2) * (‖v n‖ ^ 2 * ‖v (n + 1) + v (n - 1)‖) * ‖v n‖
        = Real.sqrt (1 + β ^ 2) * (‖v n‖ ^ 2 * ‖v (n + 1) + v (n - 1)‖ * ‖v n‖) := by ring
      _ ≤ Real.sqrt (1 + β ^ 2) * (‖v n‖ ^ 3 * ‖v (n + 1)‖ + ‖v n‖ ^ 3 * ‖v (n - 1)‖) :=
        mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
  have hyoung : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 4 * (a ^ 3 * b) ≤ 3 * a ^ 4 + b ^ 4 := by
    intro a b ha hb
    have h3 : 0 ≤ 3 * a ^ 2 + 2 * a * b + b ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (a - b)) h3]
  have hy1 := hyoung ‖v n‖ ‖v (n + 1)‖ (norm_nonneg _) (norm_nonneg _)
  have hy2 := hyoung ‖v n‖ ‖v (n - 1)‖ (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖v n‖ ^ 3 * ‖v (n + 1)‖ + ‖v n‖ ^ 3 * ‖v (n - 1)‖ ≤
      3 / 2 * ‖v n‖ ^ 4 + 1 / 4 * ‖v (n + 1)‖ ^ 4 + 1 / 4 * ‖v (n - 1)‖ ^ 4 := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- Sharp $\ell^4$ bound on the nonlocal cubic inner-product sum:
$\left|\sum_{n \in \mathbb{Z}}
\mathrm{Re}\!\left((1 + i\beta)|v_n|^2(v_{n+1} + v_{n-1})\overline{v_n}\right)\right|
\le 2\sqrt{1+\beta^2}\sum_{n\in\mathbb{Z}} |v_n|^4$. -/
theorem abs_tsum_nonlocal_cubic_le (β : ℝ) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    |∑' n : ℤ, ((((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re| ≤
      2 * Real.sqrt (1 + β ^ 2) * ∑' n : ℤ, ‖v n‖ ^ 4 := by
  have hs4 := lpTwo_summable_norm_pow_four v
  have hs4_R : Summable fun n : ℤ ↦ ‖v (n + 1)‖ ^ 4 :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs4
  have hs4_L : Summable fun n : ℤ ↦ ‖v (n - 1)‖ ^ 4 := by
    simpa [sub_eq_add_neg, Function.comp_def] using (Equiv.addRight (-1 : ℤ)).summable_iff.mpr hs4
  have hs_dom : Summable fun n : ℤ ↦ Real.sqrt (1 + β ^ 2) *
      (3 / 2 * ‖v n‖ ^ 4 + 1 / 4 * ‖v (n + 1)‖ ^ 4 + 1 / 4 * ‖v (n - 1)‖ ^ 4) :=
    (((hs4.mul_left (3 / 2)).add (hs4_R.mul_left (1 / 4))).add
      (hs4_L.mul_left (1 / 4))).mul_left (Real.sqrt (1 + β ^ 2))
  have hs_abs : Summable fun n : ℤ ↦
      |((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_nonlocal_coord_le β v) hs_dom
  have hs_norm : Summable fun n : ℤ ↦
      ‖((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re‖ := by
    simpa only [Real.norm_eq_abs] using hs_abs
  have hts_R : ∑' n : ℤ, ‖v (n + 1)‖ ^ 4 = ∑' n : ℤ, ‖v n‖ ^ 4 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq fun n ↦ ‖v n‖ ^ 4
  have hts_L : ∑' n : ℤ, ‖v (n - 1)‖ ^ 4 = ∑' n : ℤ, ‖v n‖ ^ 4 := by
    simpa [sub_eq_add_neg] using (Equiv.addRight (-1 : ℤ)).tsum_eq fun n ↦ ‖v n‖ ^ 4
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs_norm).trans ?_
  simp only [Real.norm_eq_abs]
  refine (hs_abs.tsum_le_tsum (abs_nonlocal_coord_le β v) hs_dom).trans_eq ?_
  rw [tsum_mul_left, ((hs4.mul_left (3 / 2)).add (hs4_R.mul_left (1 / 4))).tsum_add
      (hs4_L.mul_left (1 / 4)),
    (hs4.mul_left (3 / 2)).tsum_add (hs4_R.mul_left (1 / 4)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, hts_R, hts_L]
  ring

private lemma hasDerivAt_norm_sq_nldgl_Ioo (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {T : ℝ} {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ‖v s‖ ^ 2)
      (-2 * (δ - 1) * ‖v t‖ ^ 2 - 2 * ∑' n : ℤ, ‖v t (n + 1) - v t n‖ ^ 2 -
        ∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖v t n‖ ^ 2 : ℂ) * (v t (n + 1) + v t (n - 1)))) * starRingEnd ℂ (v t n)).re +
        2 * ⟪g, v t⟫_ℝ) t :=
  (hasDerivWithinAt_norm_sq_nldglOp α β δ g v₀ hv (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma nldgl_deriv_norm_sq_add_diff_le (β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g x : lp (fun _ : ℤ ↦ ℂ) 2) :
    (-2 * (δ - 1) * ‖x‖ ^ 2 - 2 * ∑' n : ℤ, ‖x (n + 1) - x n‖ ^ 2 -
        ∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖x n‖ ^ 2 : ℂ) * (x (n + 1) + x (n - 1)))) * starRingEnd ℂ (x n)).re +
        2 * ⟪g, x⟫_ℝ) + 2 * ∑' n : ℤ, ‖x (n + 1) - x n‖ ^ 2 +
      (δ - 1) * ‖x‖ ^ 2 - 2 * Real.sqrt (1 + β ^ 2) * (‖x‖ ^ 2) ^ 2 - ‖g‖ ^ 2 / (δ - 1) ≤ 0 := by
  have hnl : -(∑' n : ℤ,
      ((((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((‖x n‖ ^ 2 : ℂ) * (x (n + 1) + x (n - 1)))) * starRingEnd ℂ (x n)).re) ≤
      2 * Real.sqrt (1 + β ^ 2) * (‖x‖ ^ 2) ^ 2 := by
    have h4 : ∑' n : ℤ, ‖x n‖ ^ 4 ≤ (‖x‖ ^ 2) ^ 2 := by
      simpa only [← pow_mul] using lpTwo_tsum_norm_pow_four_le x
    calc -(∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖x n‖ ^ 2 : ℂ) * (x (n + 1) + x (n - 1)))) * starRingEnd ℂ (x n)).re)
        ≤ |∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖x n‖ ^ 2 : ℂ) * (x (n + 1) + x (n - 1)))) * starRingEnd ℂ (x n)).re| :=
          neg_le_abs _
      _ ≤ 2 * Real.sqrt (1 + β ^ 2) * ∑' n : ℤ, ‖x n‖ ^ 4 := abs_tsum_nonlocal_cubic_le β x
      _ ≤ 2 * Real.sqrt (1 + β ^ 2) * (‖x‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith [two_mul_inner_le_dissipative hδ g x]

private lemma nldgl_deriv_norm_sq_le_dissipative (β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g x : lp (fun _ : ℤ ↦ ℂ) 2) :
    (-2 * (δ - 1) * ‖x‖ ^ 2 - 2 * ∑' n : ℤ, ‖x (n + 1) - x n‖ ^ 2 -
        ∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖x n‖ ^ 2 : ℂ) * (x (n + 1) + x (n - 1)))) * starRingEnd ℂ (x n)).re +
        2 * ⟪g, x⟫_ℝ) +
      (δ - 1) * ‖x‖ ^ 2 - 2 * Real.sqrt (1 + β ^ 2) * (‖x‖ ^ 2) ^ 2 - ‖g‖ ^ 2 / (δ - 1) ≤ 0 := by
  have h1 : 0 ≤ ∑' n : ℤ, ‖x (n + 1) - x n‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  linarith [nldgl_deriv_norm_sq_add_diff_le β hδ g x]

/-- **A priori trapping bound for local forward NL-DGL solutions**: under `1 < δ`,
`0 ≤ nldglDisc β δ g`, and `‖v₀‖ ^ 2 ≤ nldglR1 β δ g`, any local forward solution `v` on `[0, T]`
satisfies `‖v t‖ ^ 2 ≤ max (‖v₀‖ ^ 2) (nldglR2 β δ g)` for all `t ∈ [0, T]`. -/
theorem nldgl_norm_sq_le_max_R2_of_local (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    (hv₀ : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g) {T : ℝ} {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v) :
    ∀ t ∈ Set.Icc 0 T, ‖v t‖ ^ 2 ≤ max (‖v₀‖ ^ 2) (nldglR2 β δ g) := by
  have hv₀' : ‖v 0‖ ^ 2 ≤ nldglR1 β δ g := by rwa [hv.apply_zero]
  have hle := riccati_le_max_R2_of_le_R1 (two_mul_sqrt_one_add_sq_pos β) hD
    ((hv.continuousOn.norm).pow 2) (fun t ht ↦ hasDerivAt_norm_sq_nldgl_Ioo α β δ g v₀ hv ht)
    (fun t _ ↦ nldgl_deriv_norm_sq_le_dissipative β hδ g (v t)) hv₀'
  intro t ht
  have h1 := hle t ht
  simpa only [hv.apply_zero, Pi.pow_apply, nldglR2_def] using h1

/-- **Global existence and uniqueness for NL-DGL in the Riccati trapping regime**: whenever
`1 < δ`, `0 ≤ nldglDisc β δ g` ($8\sqrt{1+\beta^2}\|g\|^2 \le (\delta - 1)^3$), and
`‖v₀‖ ^ 2 ≤ nldglR1 β δ g`, a unique global forward solution `v` exists on `[0, ∞)` and satisfies
`‖v t‖ ^ 2 ≤ max (‖v₀‖ ^ 2) (nldglR2 β δ g)` and `‖v t‖ ^ 2 ≤ nldglR1 β δ g` for all `t ≥ 0`. -/
theorem existsUnique_globalForwardODESol_nldglOp_of_le_R1 (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    (hv₀ : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g) :
    ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v ∧
      (∀ t ∈ Set.Ici 0, ‖v t‖ ^ 2 ≤ max (‖v₀‖ ^ 2) (nldglR2 β δ g)) ∧
      (∀ t ∈ Set.Ici 0, ‖v t‖ ^ 2 ≤ nldglR1 β δ g) ∧
      ∀ y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ y →
          Set.EqOn y v (Set.Ici 0) := by
  let M : ℝ := Real.sqrt (nldglR1 β δ g)
  have hR1_nonneg : 0 ≤ nldglR1 β δ g := (nldglR1_pos β hδ g).le
  have hbound : ∀ T ≥ (0 : ℝ), ∀ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (salernoOp α β 0 1 δ g) Set.univ v₀ T v →
        ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ M := by
    intro T _ v hv t ht
    have hv' : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v := by
      simpa only [nldglOp_def] using hv
    have hsq := (nldgl_norm_sq_le_max_R2_of_local α β hδ g v₀ hD hv₀ hv' t ht).trans
      (max_le hv₀ (nldglR2_le_nldglR1 β δ g))
    rw [← Real.sq_sqrt hR1_nonneg] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  obtain ⟨v, hv, _, huniq⟩ := existsUnique_globalForwardODESol_salernoOp_of_norm_bound α β 0 1 δ g
    v₀ hbound
  have hv_nl : ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v := by
    simpa only [nldglOp_def] using hv
  have hmax : ∀ t ∈ Set.Ici 0, ‖v t‖ ^ 2 ≤ max (‖v₀‖ ^ 2) (nldglR2 β δ g) := fun t ht ↦
    nldgl_norm_sq_le_max_R2_of_local α β hδ g v₀ hD hv₀ (hv_nl.restrict_Icc ht) t ⟨ht, le_rfl⟩
  have hR1 : ∀ t ∈ Set.Ici 0, ‖v t‖ ^ 2 ≤ nldglR1 β δ g := fun t ht ↦
    (hmax t ht).trans (max_le hv₀ (nldglR2_le_nldglR1 β δ g))
  refine ⟨v, hv_nl, hmax, hR1, fun y hy ↦ huniq y (by simpa only [nldglOp_def] using hy)⟩

/-- Canonical solution operator $\{S_v(t)\}_{t \ge 0}$ for NL-DGL on
$\ell^2(\mathbb{Z}, \mathbb{C})$: returns the unique global forward solution at `t ≥ 0` whenever a
global forward solution exists from `v₀`, and `v₀` otherwise. -/
def nldglSemigroup (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    (t : ℝ) (v₀ : lp (fun _ : ℤ ↦ ℂ) 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  @dite (lp (fun _ : ℤ ↦ ℂ) 2) (0 ≤ t) (Classical.propDecidable _)
    (fun _ ↦ @dite (lp (fun _ : ℤ ↦ ℂ) 2)
      (∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v)
      (Classical.propDecidable _) (fun h ↦ h.choose t) (fun _ ↦ v₀))
    (fun _ ↦ v₀)

/-- Definitional formula for `DiscreteGL.nldglSemigroup`. -/
theorem nldglSemigroup_def (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    (t : ℝ) (v₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglSemigroup α β δ g t v₀ =
      @dite (lp (fun _ : ℤ ↦ ℂ) 2) (0 ≤ t) (Classical.propDecidable _)
        (fun _ ↦ @dite (lp (fun _ : ℤ ↦ ℂ) 2)
          (∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
            ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v)
          (Classical.propDecidable _) (fun h ↦ h.choose t) (fun _ ↦ v₀))
        (fun _ ↦ v₀) :=
  rfl

/-- At `t = 0`, `DiscreteGL.nldglSemigroup` acts as the identity on every `v₀`. -/
@[simp, grind =]
theorem nldglSemigroup_zero (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglSemigroup α β δ g 0 v₀ = v₀ := by
  rw [nldglSemigroup_def, dite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  split_ifs with h
  · exact h.choose_spec.apply_zero
  · rfl

/-- For `t < 0`, `DiscreteGL.nldglSemigroup` returns `v₀`. -/
theorem nldglSemigroup_of_neg (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) {t : ℝ} (ht : t < 0) :
    nldglSemigroup α β δ g t v₀ = v₀ := by
  rw [nldglSemigroup_def, dite_eq_right_iff.mpr fun h ↦ absurd (ht.trans_le h) (lt_irrefl t)]

/-- If `v` is any global forward solution of `DiscreteGL.nldglOp α β δ g` starting at `v₀`,
then `nldglSemigroup α β δ g t v₀ = v t` for all `t ≥ 0`. -/
theorem nldglSemigroup_eq_of_isGlobalForwardODESol (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v)
    {t : ℝ} (ht : 0 ≤ t) :
    nldglSemigroup α β δ g t v₀ = v t := by
  rw [nldglSemigroup_def]
  by_cases h1 : 0 ≤ t
  · have h2 : ∃ w : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ w := ⟨v, hv⟩
    simp only [h1, h2, ↓reduceDIte]
    exact eqOn_Ici_of_isGlobalForwardODESol_salernoOp α β 0 1 δ g v₀
      (by simpa only [nldglOp_def] using h2.choose_spec)
      (by simpa only [nldglOp_def] using hv) ht
  · exact False.elim (h1 ht)

/-- Whenever a global forward solution exists from `v₀`, `t ↦ nldglSemigroup α β δ g t v₀` is a
global forward solution of `DiscreteGL.nldglOp α β δ g` on `[0, ∞)`. -/
theorem isGlobalForwardODESol_nldglSemigroup_of_exists (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hex : ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v) :
    ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀
      (fun t ↦ nldglSemigroup α β δ g t v₀) := by
  rcases hex with ⟨v, hv⟩
  refine hv.congr fun t ht ↦ ?_
  exact nldglSemigroup_eq_of_isGlobalForwardODESol α β δ g v₀ hv ht

/-- Semigroup composition `S_v(t + s) v₀ = S_v(t) (S_v(s) v₀)` whenever `v₀` admits a global
forward solution (`0 ≤ t`, `0 ≤ s`). -/
theorem nldglSemigroup_add_of_exists (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hex : ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    nldglSemigroup α β δ g (t + s) v₀ =
      nldglSemigroup α β δ g t (nldglSemigroup α β δ g s v₀) := by
  have hsol := isGlobalForwardODESol_nldglSemigroup_of_exists α β δ g v₀ hex
  have hshift := hsol.shift hs
  exact (nldglSemigroup_eq_of_isGlobalForwardODESol α β δ g (nldglSemigroup α β δ g s v₀)
    hshift ht).symm

/-- Time continuity of `t ↦ nldglSemigroup α β δ g t v₀` on `[0, ∞)` whenever `v₀` admits a
global forward solution. -/
theorem continuousOn_time_nldglSemigroup_of_exists (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hex : ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v) :
    ContinuousOn (fun t ↦ nldglSemigroup α β δ g t v₀) (Set.Ici 0) :=
  (isGlobalForwardODESol_nldglSemigroup_of_exists α β δ g v₀ hex).continuousOn

/-- Spatial continuity on any subset `X ⊆ ℓ²(ℤ, ℂ)` of initial data admitting global forward
solutions. -/
theorem continuousOn_nldglSemigroup_of_forall_exists (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    {X : Set (lp (fun _ : ℤ ↦ ℂ) 2)}
    (hex : ∀ v₀ ∈ X, ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v)
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (nldglSemigroup α β δ g t) X := by
  intro u₀ hu₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hu :=
    (isGlobalForwardODESol_nldglSemigroup_of_exists α β δ g u₀ (hex u₀ hu₀)).restrict_Icc ht
  have hu' : ODE.IsLocalForwardODESol (salernoOp α β 0 1 δ g) Set.univ u₀ t
      (fun s ↦ nldglSemigroup α β δ g s u₀) := by
    simpa only [nldglOp_def] using hu
  obtain ⟨r, hr_pos, hdep⟩ := continuous_dependence_salernoOp α β 0 1 δ g u₀ hu' hε
  refine ⟨r, hr_pos, fun v₀ hv₀X hv₀ ↦ ?_⟩
  rw [dist_eq_norm] at hv₀ ⊢
  obtain ⟨v, hv, hlt, _⟩ := hdep v₀ hv₀
  have hv_nl : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ t v := by
    simpa only [nldglOp_def] using hv
  have hv_glob :=
    (isGlobalForwardODESol_nldglSemigroup_of_exists α β δ g v₀ (hex v₀ hv₀X)).restrict_Icc ht
  have hv_eq := eqOn_Icc_of_isLocalForwardODESol_salernoOp α β 0 1 δ g v₀
    (by simpa only [nldglOp_def] using hv_glob)
    (by simpa only [nldglOp_def] using hv_nl)
    ⟨ht, le_rfl⟩
  rw [hv_eq]
  exact hlt t ⟨ht, le_rfl⟩

/-- `DiscreteGL.nldglSemigroup` is a semiflow on any subset `X ⊆ ℓ²(ℤ, ℂ)` of initial data
admitting global forward solutions. -/
theorem isSemiflowOn_nldglSemigroup_of_forall_exists (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    {X : Set (lp (fun _ : ℤ ↦ ℂ) 2)}
    (hex : ∀ v₀ ∈ X, ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v) :
    Dynamics.Semigroup.IsSemiflowOn (nldglSemigroup α β δ g) X :=
  ⟨fun v₀ _ ↦ nldglSemigroup_zero α β δ g v₀,
   fun _ _ ht hs v₀ hv₀ ↦ nldglSemigroup_add_of_exists α β δ g v₀ (hex v₀ hv₀) ht hs,
   fun _ ht ↦ continuousOn_nldglSemigroup_of_forall_exists α β δ g hex ht⟩

/-- Under `1 < δ`, `0 ≤ nldglDisc β δ g`, and `‖v₀‖ ^ 2 ≤ nldglR1 β δ g`, `t ↦ S_v(t) v₀` is a
global forward NL-DGL solution starting at `v₀`. -/
theorem isGlobalForwardODESol_nldglSemigroup (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    (hv₀ : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g) :
    ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀
      (fun t ↦ nldglSemigroup α β δ g t v₀) :=
  let ⟨v, hv, _⟩ := existsUnique_globalForwardODESol_nldglOp_of_le_R1 α β hδ g v₀ hD hv₀
  isGlobalForwardODESol_nldglSemigroup_of_exists α β δ g v₀ ⟨v, hv⟩

/-- Uniform trapping estimate for `DiscreteGL.nldglSemigroup`: under `1 < δ`, `0 ≤ nldglDisc β δ g`,
and `‖v₀‖ ^ 2 ≤ nldglR1 β δ g`, `‖S_v(t) v₀‖ ^ 2 ≤ max (‖v₀‖ ^ 2) (nldglR2 β δ g)` for `t ≥ 0`. -/
theorem norm_sq_nldglSemigroup_le_max_R2 (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g)
    (hv₀ : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g) {t : ℝ} (ht : 0 ≤ t) :
    ‖nldglSemigroup α β δ g t v₀‖ ^ 2 ≤ max (‖v₀‖ ^ 2) (nldglR2 β δ g) :=
  nldgl_norm_sq_le_max_R2_of_local α β hδ g v₀ hD hv₀
    ((isGlobalForwardODESol_nldglSemigroup α β hδ g v₀ hD hv₀).restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Forward invariance of trapped closed balls for NL-DGL**:
for `1 < δ`, `0 ≤ nldglDisc β δ g`, `nldglR2 β δ g ≤ R ^ 2`, and `R ^ 2 ≤ nldglR1 β δ g`,
`Metric.closedBall 0 R` is forward invariant under `DiscreteGL.nldglSemigroup α β δ g`. -/
theorem isForwardInvariant_closedBall_nldglSemigroup (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R : ℝ}
    (hR2 : nldglR2 β δ g ≤ R ^ 2) (hR1 : R ^ 2 ≤ nldglR1 β δ g) :
    IsForwardInvariant (nldglSemigroup α β δ g) (Metric.closedBall 0 R) := by
  intro t ht v₀ hv₀
  rw [Metric.mem_closedBall, dist_zero_right] at hv₀ ⊢
  have hR0 : 0 ≤ R := (norm_nonneg v₀).trans hv₀
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v₀]
  have hle := norm_sq_nldglSemigroup_le_max_R2 α β hδ g v₀ hD (hv₀_sq.trans hR1) ht
  have hsq : ‖nldglSemigroup α β δ g t v₀‖ ^ 2 ≤ R ^ 2 := hle.trans (max_le hv₀_sq hR2)
  exact (sq_le_sq₀ (norm_nonneg _) hR0).mp hsq

/-- `DiscreteGL.nldglSemigroup α β δ g` is a continuous semiflow on `Metric.closedBall 0 R`
whenever `1 < δ`, `0 ≤ nldglDisc β δ g`, and `R ^ 2 ≤ nldglR1 β δ g`. -/
theorem isSemiflowOn_closedBall_nldglSemigroup (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 ≤ nldglDisc β δ g) {R : ℝ}
    (hR1 : R ^ 2 ≤ nldglR1 β δ g) :
    Dynamics.Semigroup.IsSemiflowOn (nldglSemigroup α β δ g) (Metric.closedBall 0 R) := by
  refine isSemiflowOn_nldglSemigroup_of_forall_exists α β δ g fun v₀ hv₀ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hv₀
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g := by
    have hR0 : 0 ≤ R := (norm_nonneg v₀).trans hv₀
    have : ‖v₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v₀]
    exact this.trans hR1
  obtain ⟨v, hv, _⟩ := existsUnique_globalForwardODESol_nldglOp_of_le_R1 α β hδ g v₀ hD hv₀_sq
  exact ⟨v, hv⟩

private lemma hasDerivAt_norm_sq_nldgl_Ioi (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v)
    {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ ‖v s‖ ^ 2)
      (-2 * (δ - 1) * ‖v t‖ ^ 2 - 2 * ∑' n : ℤ, ‖v t (n + 1) - v t n‖ ^ 2 -
        ∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖v t n‖ ^ 2 : ℂ) * (v t (n + 1) + v t (n - 1)))) * starRingEnd ℂ (v t n)).re +
        2 * ⟪g, v t⟫_ℝ) t := by
  have ht1 : 0 ≤ t + 1 := by linarith [Set.mem_Ioi.mp ht]
  exact hasDerivAt_norm_sq_nldgl_Ioo α β δ g v₀ (hv.restrict_Icc ht1) ⟨ht, by linarith⟩

/-- **Explicit finite-time Riccati absorption into $\overline{B}(0, \tilde{\rho})$ for NL-DGL**:
under `1 < δ`, `0 < nldglDisc β δ g`, `R ^ 2 < nldglR1 β δ g`, `0 ≤ ρtilde`, and
`nldglR2 β δ g < ρtilde ^ 2`, `nldglSemigroup α β δ g t` maps `Metric.closedBall 0 R` into
`Metric.closedBall 0 ρtilde` for every `t ≥ riccatiAbsorbTime (δ - 1)
(2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1)) (R ^ 2) (ρtilde ^ 2)`. -/
theorem nldglSemigroup_mapsTo_closedBall_of_absorbing_time (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R ρtilde : ℝ}
    (hR1 : R ^ 2 < nldglR1 β δ g) (hρ0 : 0 ≤ ρtilde) (hρ2 : nldglR2 β δ g < ρtilde ^ 2)
    {t : ℝ}
    (ht : riccatiAbsorbTime (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1))
      (R ^ 2) (ρtilde ^ 2) ≤ t) :
    Set.MapsTo (nldglSemigroup α β δ g t) (Metric.closedBall 0 R) (Metric.closedBall 0 ρtilde) := by
  intro v₀ hv₀
  rw [Metric.mem_closedBall, dist_zero_right] at hv₀ ⊢
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v₀]
  have hsol := isGlobalForwardODESol_nldglSemigroup α β hδ g v₀ hD.le (hv₀_sq.trans hR1.le)
  have hric := riccati_bernoulli_absorbing (two_mul_sqrt_one_add_sq_pos β) hD
    (hsol.continuousOn.norm.pow 2)
    (fun s hs ↦ hasDerivAt_norm_sq_nldgl_Ioi α β δ g v₀ hsol hs)
    (fun s _ ↦ nldgl_deriv_norm_sq_le_dissipative β hδ g (nldglSemigroup α β δ g s v₀))
    (by simpa [nldglSemigroup_zero] using hv₀_sq)
    hR1 hρ2 t ht
  exact (sq_le_sq₀ (norm_nonneg _) hρ0).mp hric

/-- Under `1 < δ`, `0 < nldglDisc β δ g`, `nldglR2 β δ g ≤ R ^ 2 < nldglR1 β δ g`,
`0 ≤ ρtilde`, `nldglR2 β δ g < ρtilde ^ 2`, the closed ball
`{x : X | (x : lp _ 2) ∈ Metric.closedBall 0 ρtilde}` is an absorbing set for the
restricted continuous semigroup on `X := Metric.closedBall 0 R`. -/
theorem isAbsorbingSet_restrictSemigroup_nldglSemigroup (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g) {R ρtilde : ℝ}
    (hR2 : nldglR2 β δ g ≤ R ^ 2) (hR1 : R ^ 2 < nldglR1 β δ g)
    (hρ0 : 0 ≤ ρtilde) (hρ2 : nldglR2 β δ g < ρtilde ^ 2) :
    Dynamics.Semigroup.IsAbsorbingSet
      (Dynamics.Semigroup.restrictSemigroup (nldglSemigroup α β δ g) (Metric.closedBall 0 R)
        (isForwardInvariant_closedBall_nldglSemigroup α β hδ g hD.le hR2 hR1.le))
      {x : Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R |
        (x : lp (fun _ : ℤ ↦ ℂ) 2) ∈ Metric.closedBall 0 ρtilde} := by
  rw [Dynamics.Semigroup.isAbsorbingSet_iff]
  intro D _
  let t₀ : ℝ := riccatiAbsorbTime (δ - 1) (2 * Real.sqrt (1 + β ^ 2)) (‖g‖ ^ 2 / (δ - 1))
    (R ^ 2) (ρtilde ^ 2)
  have ht₀ : 0 ≤ t₀ := riccatiAbsorbTime_nonneg (δ - 1) (2 * Real.sqrt (1 + β ^ 2))
    (‖g‖ ^ 2 / (δ - 1)) (R ^ 2) (ρtilde ^ 2)
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  rintro y ⟨x, _, rfl⟩
  have ht_nonneg : 0 ≤ t := ht₀.trans ht
  rw [Set.mem_ofPred_eq, Dynamics.Semigroup.coe_restrictSemigroup_of_nonneg _ _ _ ht_nonneg]
  exact nldglSemigroup_mapsTo_closedBall_of_absorbing_time α β hδ g hD hR1 hρ0 hρ2 ht x.2

/-- Asymptotic `limsup` bound for `DiscreteGL.nldglSemigroup` (`1 < δ`, `0 < nldglDisc β δ g`,
`‖v₀‖ ^ 2 ≤ nldglR1 β δ g`): $\limsup_{t \to \infty} \|S_v(t) v^0\|^2 \le R_2(\beta, \delta, g)$. -/
theorem limsup_norm_sq_nldglSemigroup_le_R2 (α β : ℝ) {δ : ℝ} (hδ : 1 < δ)
    (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc β δ g)
    (hv₀ : ‖v₀‖ ^ 2 ≤ nldglR1 β δ g) :
    Filter.limsup (fun t : ℝ ↦ ‖nldglSemigroup α β δ g t v₀‖ ^ 2) Filter.atTop ≤
      nldglR2 β δ g := by
  have hsol := isGlobalForwardODESol_nldglSemigroup α β hδ g v₀ hD.le hv₀
  rcases hv₀.lt_or_eq with hv₀_lt | hv₀_eq
  · exact riccati_limsup_le_R2_of_nonneg (two_mul_sqrt_one_add_sq_pos β) hD
      (hsol.continuousOn.norm.pow 2)
      (fun t ht ↦ hasDerivAt_norm_sq_nldgl_Ioi α β δ g v₀ hsol ht)
      (fun t _ ↦ nldgl_deriv_norm_sq_le_dissipative β hδ g (nldglSemigroup α β δ g t v₀))
      (by simpa [nldglSemigroup_zero, nldglR1_def] using hv₀_lt) (fun _ _ ↦ sq_nonneg _)
  · have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
      absurd (by simpa [h0] using hv₀_eq) (nldglR1_pos β hδ g).ne
    have hdiff_pos : 0 < ∑' n : ℤ, ‖v₀ (n + 1) - v₀ n‖ ^ 2 := lpTwo_tsum_diff_norm_sq_pos hv₀_ne
    let d₀ : ℝ := -2 * (δ - 1) * ‖v₀‖ ^ 2 - 2 * ∑' n : ℤ, ‖v₀ (n + 1) - v₀ n‖ ^ 2 -
      ∑' n : ℤ, ((((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((‖v₀ n‖ ^ 2 : ℂ) * (v₀ (n + 1) + v₀ (n - 1)))) * starRingEnd ℂ (v₀ n)).re +
      2 * ⟪g, v₀⟫_ℝ
    have hd₀_neg : d₀ < 0 := by
      have hpoly := riccati_poly_eq_zero_R1 (two_mul_sqrt_one_add_sq_pos β).ne'
        (by simpa [nldglDisc_def] using hD.le)
      have hR1 : (δ - 1) * ‖v₀‖ ^ 2 - 2 * Real.sqrt (1 + β ^ 2) * (‖v₀‖ ^ 2) ^ 2 -
          ‖g‖ ^ 2 / (δ - 1) = 0 := by simpa [nldglR1_def, hv₀_eq] using hpoly
      linarith [nldgl_deriv_norm_sq_add_diff_le β hδ g v₀]
    have hd_within : HasDerivWithinAt (fun s ↦ ‖nldglSemigroup α β δ g s v₀‖ ^ 2) d₀
        (Set.Icc 0 1) 0 := by
      simpa [nldglSemigroup_zero, d₀] using hasDerivWithinAt_norm_sq_nldglOp α β δ g v₀
        (hsol.restrict_Icc zero_le_one) ⟨le_rfl, zero_le_one⟩
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1 \ {0}] 0 := nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ⟨⟨ht.1.le, ht.2⟩, ht.1.ne'⟩)
    have hev_neg := ((hasDerivWithinAt_iff_tendsto_slope.mp hd_within).mono_left hmono).eventually
      (Iio_mem_nhds hd₀_neg)
    obtain ⟨t₁, ht₁_neg, ht₁⟩ := (hev_neg.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    have hv₁ : ‖nldglSemigroup α β δ g t₁ v₀‖ ^ 2 < nldglR1 β δ g := by
      rwa [slope_def_field, sub_zero, div_lt_iff₀ ht₁.1, zero_mul, sub_lt_zero,
        nldglSemigroup_zero, hv₀_eq] at ht₁_neg
    set v₁ := nldglSemigroup α β δ g t₁ v₀
    have hsol₁ := isGlobalForwardODESol_nldglSemigroup α β hδ g v₁ hD.le hv₁.le
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_le (l := Filter.atTop) (x := (0 : ℝ))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)) ?_
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (riccati_eventually_le_of_lt_R1
      (two_mul_sqrt_one_add_sq_pos β) hD (hsol₁.continuousOn.norm.pow 2)
      (fun s hs ↦ hasDerivAt_norm_sq_nldgl_Ioi α β δ g v₁ hsol₁ hs)
      (fun s _ ↦ nldgl_deriv_norm_sq_le_dissipative β hδ g (nldglSemigroup α β δ g s v₁))
      (by simpa [nldglSemigroup_zero, nldglR1_def] using hv₁) (by simpa [nldglR2_def] using hr))
    refine Filter.eventually_atTop.mpr ⟨max 0 S + t₁, fun t ht ↦ ?_⟩
    have hadd := nldglSemigroup_add_of_exists α β δ g v₀ ⟨_, hsol⟩ (t := t - t₁) (s := t₁)
      (by linarith [le_max_left (0 : ℝ) S]) ht₁.1.le
    rw [sub_add_cancel] at hadd
    rw [hadd]
    exact hS (t - t₁) (by linarith [le_max_right (0 : ℝ) S])

end NLDGLGlobal

/-! ### 4. Active and Source-Erratum Witnesses -/

section Witnesses

private lemma norm_lp_single_one (k : ℤ) :
    ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ)‖ = 1 := by
  simp [lp.norm_single]

private lemma lp_smul_apply (c : ℂ) (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (c • x) n = c * x n := rfl

/-- **Active L-DGL decay witness**: starting from the unit lattice impulse
$u^0 = e_0 \in \ell^2(\mathbb{Z}, \mathbb{C})$ with $g = 0$ and $\delta = 2$,
$\|S_u(t) e_0\|^2 \le e^{-t}$ for all $t \ge 0$ and $S_u(t) e_0 \to 0$ as $t \to \infty$. -/
theorem ldglSemigroup_single_decay_witness :
    let u₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
    ‖u₀‖ = 1 ∧
      (∀ t : ℝ, 0 ≤ t → ‖ldglSemigroup 0 0 2 0 t u₀‖ ^ 2 ≤ Real.exp (-t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ ldglSemigroup 0 0 2 0 t u₀) Filter.atTop (𝓝 0) := by
  let u₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  have hu₀ : ‖u₀‖ = 1 := norm_lp_single_one 0
  have hle : ∀ t : ℝ, 0 ≤ t → ‖ldglSemigroup 0 0 2 0 t u₀‖ ^ 2 ≤ Real.exp (-t) := fun t ht ↦ by
    have h := norm_sq_ldglSemigroup_le 0 0 one_lt_two 0 u₀ ht
    simpa [hu₀, show (1 - (2 : ℝ)) * t = -t by ring] using h
  refine ⟨hu₀, hle, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Filter.Tendsto (fun t : ℝ ↦ ‖ldglSemigroup 0 0 2 0 t u₀‖ ^ 2) Filter.atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t : ℝ ↦ Real.exp (-t))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact hle t ht
    · exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hsqrt := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Active NL-DGL joint-hypothesis witness**: for $\alpha = 0$, $\beta = 1$, $\delta = 2$,
and $g = \frac{1}{4} e_0$, the discriminant `nldglDisc 1 2 g` is strictly positive,
$0 < R_2 < R_1$, and the closed ball $\overline{B}(0, \sqrt{R_1})$ is nonempty, forward invariant,
and carries a continuous semiflow under `DiscreteGL.nldglSemigroup`. -/
theorem nldglSemigroup_closedBall_active_witness :
    let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 4 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
    let R : ℝ := Real.sqrt (nldglR1 1 2 g)
    0 < nldglDisc 1 2 g ∧
      0 < nldglR2 1 2 g ∧ nldglR2 1 2 g < nldglR1 1 2 g ∧
      (Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R).Nonempty ∧
      IsForwardInvariant (nldglSemigroup 0 1 2 g) (Metric.closedBall 0 R) ∧
      Dynamics.Semigroup.IsSemiflowOn (nldglSemigroup 0 1 2 g) (Metric.closedBall 0 R) := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 4 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  let R : ℝ := Real.sqrt (nldglR1 1 2 g)
  have hg_norm : ‖g‖ = 1 / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_lp_single_one, mul_one]
  have hg_ne : g ≠ 0 := by
    intro h
    rw [h, norm_zero] at hg_norm
    norm_num at hg_norm
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hD : 0 < nldglDisc 1 2 g := by
    rw [nldglDisc_pos_iff 1 one_lt_two g, hg_norm]
    norm_num
    nlinarith
  have hR1_pos : 0 < nldglR1 1 2 g := nldglR1_pos 1 one_lt_two g
  have hR_sq : R ^ 2 = nldglR1 1 2 g := Real.sq_sqrt hR1_pos.le
  have hR2_le : nldglR2 1 2 g ≤ R ^ 2 := hR_sq.symm ▸ nldglR2_le_nldglR1 1 2 g
  refine ⟨hD, nldglR2_pos 1 one_lt_two hg_ne, nldglR2_lt_nldglR1 1 2 g hD,
    ⟨0, Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩, ?_, ?_⟩
  · exact isForwardInvariant_closedBall_nldglSemigroup 0 1 one_lt_two g hD.le
      hR2_le hR_sq.le
  · exact isSemiflowOn_closedBall_nldglSemigroup 0 1 one_lt_two g hD.le hR_sq.le

/-- **Negative-discriminant norm-growth witness**: there exist `0 < α`, `0 < β`, `1 < δ`, `g ≠ 0`,
`v₀`, `0 < T`, and a local forward NL-DGL solution `v` on `[0, T]` with `nldglDisc β δ g < 0` and
`‖v₀‖ ^ 2 < ‖v T‖ ^ 2`, refuting unconditional nonincreasingness of `‖v t‖ ^ 2` when the
discriminant is negative. -/
theorem not_nldgl_norm_sq_nonincreasing_of_disc_neg :
    ∃ (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) (T : ℝ) (v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2),
      0 < α ∧ 0 < β ∧ 1 < δ ∧ g ≠ 0 ∧ nldglDisc β δ g < 0 ∧ 0 < T ∧
      ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v ∧
      ‖v₀‖ ^ 2 < ‖v T‖ ^ 2 := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  have hg_norm : ‖g‖ = 1 := norm_lp_single_one 0
  have hg_ne : g ≠ 0 := fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm
  have hsqrt2_gt : 1 < Real.sqrt (1 + (1 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hD : nldglDisc 1 2 g < 0 := by
    rw [nldglDisc_neg_iff 1 one_lt_two g, hg_norm]
    norm_num at hsqrt2_gt ⊢
    nlinarith
  obtain ⟨T, hT, v, hv⟩ := exists_localForwardODESol_salernoOp 1 1 0 1 2 g 0
  have hv_nl : ODE.IsLocalForwardODESol (nldglOp 1 1 2 g) Set.univ 0 T v := by
    simpa only [nldglOp_def] using hv
  have hnot_zero : ∃ t ∈ Set.Icc 0 T, v t ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have hd_zero : HasDerivWithinAt v 0 (Set.Icc 0 T) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 T) (0 : lp (fun _ : ℤ ↦ ℂ) 2)).congr
        h_all (h_all 0 ⟨le_rfl, hT.le⟩)
    have hd_op : HasDerivWithinAt v (nldglOp 1 1 2 g 0) (Set.Icc 0 T) 0 := by
      simpa only [hv_nl.apply_zero] using hv_nl.hasDerivWithinAt ⟨le_rfl, hT.le⟩
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) T) 0 :=
      uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩
    have heq : nldglOp 1 1 2 g 0 = 0 := by
      rw [← hd_op.derivWithin huniq, hd_zero.derivWithin huniq]
    have hop0 : nldglOp 1 1 2 g 0 = g := by
      ext n
      rw [nldglOp_apply_apply]
      simp
    rw [hop0] at heq
    exact hg_ne heq
  obtain ⟨t, ht, hvt⟩ := hnot_zero
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦
    hvt (by rw [← h0, hv_nl.apply_zero])
  have hnorm_pos : (0 : ℝ) < ‖v t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvt)
  exact ⟨1, 1, 2, g, 0, t, v, zero_lt_one, zero_lt_one, one_lt_two, hg_ne, hD, ht_pos,
    hv_nl.restrict_Icc ht_pos.le ht.2, by simpa using hnorm_pos⟩

private lemma inner_nldglOp_single_ten (g : lp (fun _ : ℤ ↦ ℂ) 2) (hg10 : g 10 = 0)
    {r : ℝ} (hr : 0 < r) :
    let v_base : lp (fun _ : ℤ ↦ ℂ) 2 := ((Real.sqrt r : ℝ) : ℂ) • lp.single 2 (10 : ℤ) (1 : ℂ)
    2 * ⟪nldglOp 1 1 2 g v_base, v_base⟫_ℝ = -6 * r := by
  intro v_base
  have hv_apply : ∀ n : ℤ, v_base n = if n = 10 then (Real.sqrt r : ℂ) else 0 := fun n ↦ by
    change (((Real.sqrt r : ℝ) : ℂ) • lp.single (E := fun _ : ℤ ↦ ℂ) 2 (10 : ℤ) (1 : ℂ)) n = _
    rw [lp_smul_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have hop10 : nldglOp 1 1 2 g v_base 10 = ((-3 : ℂ) - 2 * Complex.I) * (Real.sqrt r : ℂ) := by
    rw [nldglOp_apply_apply]
    have h10 : v_base 10 = (Real.sqrt r : ℂ) := by simp [hv_apply]
    have h11 : v_base (10 + 1) = 0 := by simp [hv_apply]
    have h9 : v_base (10 - 1) = 0 := by simp [hv_apply]
    rw [hg10, h10, h11, h9]
    push_cast
    ring
  have hinner : ⟪nldglOp 1 1 2 g v_base, v_base⟫_ℝ = -3 * r := by
    rw [lpTwo_inner_real_eq_tsum, tsum_eq_single (10 : ℤ)]
    · rw [hop10, hv_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
      simp
    · intro n hn
      rw [hv_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), map_zero, mul_zero,
        Complex.zero_re]
  rw [hinner]
  ring

private lemma annulus_exit_witness_aux (g : lp (fun _ : ℤ ↦ ℂ) 2) (hD : 0 < nldglDisc 1 2 g)
    (hR2_pos : 0 < nldglR2 1 2 g) (hg10 : g 10 = 0)
    (h_inv : IsForwardInvariant (nldglSemigroup 1 1 2 g)
      {v : lp (fun _ : ℤ ↦ ℂ) 2 | nldglR2 1 2 g < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ nldglR1 1 2 g}) :
    False := by
  have hR2_lt_R1 : nldglR2 1 2 g < nldglR1 1 2 g := nldglR2_lt_nldglR1 1 2 g hD
  let e10 : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (10 : ℤ) (1 : ℂ)
  have he10_norm : ‖e10‖ = 1 := norm_lp_single_one 10
  let v_base : lp (fun _ : ℤ ↦ ℂ) 2 := ((Real.sqrt (nldglR2 1 2 g) : ℝ) : ℂ) • e10
  let Φ : lp (fun _ : ℤ ↦ ℂ) 2 → ℝ := fun w ↦ 2 * ⟪nldglOp 1 1 2 g w, w⟫_ℝ
  have hΦ_cont : Continuous Φ := by
    have hop_cont : Continuous (nldglOp 1 1 2 g) := by
      simpa only [nldglOp_def] using continuous_salernoOp 1 1 0 1 2 g
    exact continuous_const.mul (hop_cont.inner continuous_id)
  have hv_base_val : Φ v_base = -6 * nldglR2 1 2 g :=
    inner_nldglOp_single_ten g hg10 hR2_pos
  have hΦ_nhds : ∀ᶠ w in 𝓝 v_base, Φ w < -3 * nldglR2 1 2 g := by
    refine hΦ_cont.continuousAt.eventually (gt_mem_nhds ?_)
    change Φ v_base < -3 * nldglR2 1 2 g
    rw [hv_base_val]
    linarith only [hR2_pos]
  obtain ⟨δ_r, hδ_r, hball_Φ⟩ := Metric.mem_nhds_iff.mp hΦ_nhds
  have hL := lipschitzOnWith_salernoOp_closedBall 1 1 0 1 2 g (Real.sqrt_nonneg (nldglR1 1 2 g))
  let L : ℝ≥0 := ⟨4 * Real.sqrt (1 + (1 : ℝ) ^ 2) + |1 - (2 : ℝ)| +
    Real.sqrt (1 + (1 : ℝ) ^ 2) * (3 * |0| + 3 * |1|) * Real.sqrt (nldglR1 1 2 g) ^ 2,
    by positivity⟩
  have hM_exists : ∃ M : ℝ, 0 < M ∧
      ∀ w ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) (Real.sqrt (nldglR1 1 2 g)),
        ‖nldglOp 1 1 2 g w‖ ≤ M := by
    refine ⟨(L : ℝ) * Real.sqrt (nldglR1 1 2 g) + ‖nldglOp 1 1 2 g 0‖ + 1, by positivity,
      fun w hw ↦ ?_⟩
    have hdist : ‖nldglOp 1 1 2 g w - nldglOp 1 1 2 g 0‖ ≤ (L : ℝ) * ‖w‖ := by
      simpa only [nldglOp_def, dist_eq_norm, sub_zero] using
        hL.dist_le_mul w hw 0 (Metric.mem_closedBall_self (Real.sqrt_nonneg _))
    have hw_le : ‖w‖ ≤ Real.sqrt (nldglR1 1 2 g) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hdist2 : ‖nldglOp 1 1 2 g w - nldglOp 1 1 2 g 0‖ ≤
        (L : ℝ) * Real.sqrt (nldglR1 1 2 g) :=
      hdist.trans (mul_le_mul_of_nonneg_left hw_le L.2)
    have htri := norm_add_le (nldglOp 1 1 2 g w - nldglOp 1 1 2 g 0) (nldglOp 1 1 2 g 0)
    rw [sub_add_cancel] at htri
    linarith only [htri, hdist2]
  obtain ⟨M, hM_pos, hM_bound⟩ := hM_exists
  obtain ⟨t₁, ht₁_pos, ht₁_le⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ M * t₁ < δ_r / 2 :=
    ⟨(δ_r / 4) / M, by positivity, by rw [mul_div_cancel₀ _ hM_pos.ne']; linarith only [hδ_r]⟩
  have hsqrt_nhds : ∀ᶠ x in 𝓝 (nldglR2 1 2 g),
      |Real.sqrt x - Real.sqrt (nldglR2 1 2 g)| < δ_r / 2 :=
    Metric.tendsto_nhds.mp Real.continuous_sqrt.continuousAt (δ_r / 2) (half_pos hδ_r)
  obtain ⟨rη, hrη, hrη_ball⟩ := Metric.mem_nhds_iff.mp hsqrt_nhds
  obtain ⟨η, hη_pos, hη_R1, hη_time, hη_rη⟩ : ∃ η : ℝ,
      0 < η ∧ nldglR2 1 2 g + η < nldglR1 1 2 g ∧ η < 3 * nldglR2 1 2 g * t₁ ∧ η < rη := by
    refine ⟨min (min ((nldglR1 1 2 g - nldglR2 1 2 g) / 2) (3 * nldglR2 1 2 g * t₁ / 2)) (rη / 2),
      lt_min (lt_min (half_pos (sub_pos.mpr hR2_lt_R1)) (by positivity)) (half_pos hrη), ?_, ?_, ?_⟩
    · have h1 := (min_le_left _ (rη / 2)).trans (min_le_left ((nldglR1 1 2 g - nldglR2 1 2 g) / 2)
        (3 * nldglR2 1 2 g * t₁ / 2))
      linarith only [h1, hR2_lt_R1]
    · have h1 := (min_le_left _ (rη / 2)).trans (min_le_right ((nldglR1 1 2 g - nldglR2 1 2 g) / 2)
        (3 * nldglR2 1 2 g * t₁ / 2))
      have h2 : 0 < 3 * nldglR2 1 2 g * t₁ := by positivity
      linarith only [h1, h2]
    · exact (min_le_right _ _).trans_lt (half_lt_self hrη)
  have hη_sqrt : |Real.sqrt (nldglR2 1 2 g + η) - Real.sqrt (nldglR2 1 2 g)| < δ_r / 2 := by
    apply hrη_ball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
    exact hη_rη
  let v₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ((Real.sqrt (nldglR2 1 2 g + η) : ℝ) : ℂ) • e10
  have hv₀_sq : ‖v₀‖ ^ 2 = nldglR2 1 2 g + η := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), he10_norm, mul_one,
      Real.sq_sqrt (by linarith only [hR2_pos, hη_pos])]
  have hv₀_mem : v₀ ∈ {v : lp (fun _ : ℤ ↦ ℂ) 2 |
      nldglR2 1 2 g < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ nldglR1 1 2 g} := by
    rw [Set.mem_ofPred_eq, hv₀_sq]
    exact ⟨by linarith only [hη_pos], hη_R1.le⟩
  have hsol := isGlobalForwardODESol_nldglSemigroup 1 1 one_lt_two g v₀ hD.le
    (by rw [hv₀_sq]; exact hη_R1.le)
  have hloc := hsol.restrict_Icc ht₁_pos.le
  let v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2 := fun t ↦ nldglSemigroup 1 1 2 g t v₀
  have hv_le_R1 : ∀ s ∈ Set.Icc 0 t₁, v s ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2)
      (Real.sqrt (nldglR1 1 2 g)) := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq := (norm_sq_nldglSemigroup_le_max_R2 1 1 one_lt_two g v₀ hD.le
      (by rw [hv₀_sq]; exact hη_R1.le) hs.1).trans
      (max_le (by rw [hv₀_sq]; exact hη_R1.le) (nldglR2_le_nldglR1 1 2 g))
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans_eq (Real.sq_sqrt (by linarith only [hR2_pos, hR2_lt_R1])).symm)
  have hv_ball : ∀ s ∈ Set.Icc 0 t₁, v s ∈ Metric.ball v_base δ_r := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hmvt := (convex_Icc (0 : ℝ) t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ hloc.hasDerivWithinAt hr)
      (fun r hr ↦ hM_bound (v r) (hv_le_R1 r hr)) hs ⟨le_rfl, ht₁_pos.le⟩
    have hs_sub : ‖v s - v₀‖ ≤ M * s := by
      simpa only [v, hsol.apply_zero, sub_zero, Real.norm_of_nonneg hs.1, norm_sub_rev] using hmvt
    have hs_dist : ‖v s - v₀‖ < δ_r / 2 :=
      (hs_sub.trans (mul_le_mul_of_nonneg_left hs.2 hM_pos.le)).trans_lt ht₁_le
    have hv₀_dist : ‖v₀ - v_base‖ < δ_r / 2 := by
      have hsub : v₀ - v_base =
          ((Real.sqrt (nldglR2 1 2 g + η) - Real.sqrt (nldglR2 1 2 g) : ℝ) : ℂ) • e10 := by
        simp [v₀, v_base, sub_smul]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, he10_norm, mul_one]
      exact hη_sqrt
    have htri := norm_add_le (v s - v₀) (v₀ - v_base)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hs_dist, hv₀_dist, add_halves δ_r]
  have hd_sq : ∀ s ∈ Set.Ioo 0 t₁, HasDerivAt (fun r ↦ ‖v r‖ ^ 2) (Φ (v s)) s := fun s hs ↦ by
    have hd_w := (hloc.hasDerivWithinAt (Ioo_subset_Icc_self hs)).inner (𝕜 := ℝ)
      (hloc.hasDerivWithinAt (Ioo_subset_Icc_self hs))
    rw [show (fun r ↦ ⟪v r, v r⟫_ℝ) = (fun r ↦ ‖v r‖ ^ 2) from
      funext fun r ↦ real_inner_self_eq_norm_sq (v r)] at hd_w
    refine (hd_w.congr_deriv ?_).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    dsimp [Φ]
    change ⟪v s, nldglOp 1 1 2 g (v s)⟫_ℝ + ⟪nldglOp 1 1 2 g (v s), v s⟫_ℝ =
      2 * ⟪nldglOp 1 1 2 g (v s), v s⟫_ℝ
    rw [real_inner_comm (v s) (nldglOp 1 1 2 g (v s))]
    ring
  have hgr := scalar_gronwall_le_of_deriv_le (hloc.continuousOn.norm.pow 2) hd_sq
    (fun s hs ↦ (hball_Φ (hv_ball s (Ioo_subset_Icc_self hs))).le) t₁ ⟨ht₁_pos.le, le_rfl⟩
  have hv_t₁_gt : nldglR2 1 2 g < ‖v t₁‖ ^ 2 := (h_inv ht₁_pos.le hv₀_mem).1
  have hv0 : v 0 = v₀ := hsol.apply_zero
  change ‖v t₁‖ ^ 2 ≤ ‖v 0‖ ^ 2 + -3 * nldglR2 1 2 g * t₁ at hgr
  rw [hv0, hv₀_sq] at hgr
  linarith only [hgr, hv_t₁_gt, hη_time]

/-- **Annulus non-invariance witness**: there exist `0 < α`, `0 < β`, `1 < δ`, and `g ≠ 0` with
`0 < nldglDisc β δ g` such that the open-lower annulus
`{v | nldglR2 β δ g < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ nldglR1 β δ g}` is not forward invariant under
`DiscreteGL.nldglSemigroup α β δ g`. -/
theorem not_isForwardInvariant_nldgl_annulus :
    ∃ (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2),
      0 < α ∧ 0 < β ∧ 1 < δ ∧ g ≠ 0 ∧ 0 < nldglDisc β δ g ∧
      ¬ IsForwardInvariant (nldglSemigroup α β δ g)
        {v : lp (fun _ : ℤ ↦ ℂ) 2 | nldglR2 β δ g < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ nldglR1 β δ g} := by
  let g : lp (fun _ : ℤ ↦ ℂ) 2 := ((1 / 10 : ℝ) : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  have hg_norm : ‖g‖ = 1 / 10 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_lp_single_one, mul_one]
  have hg_ne : g ≠ 0 := fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hD : 0 < nldglDisc 1 2 g := by
    rw [nldglDisc_pos_iff 1 one_lt_two g, hg_norm]
    norm_num
    nlinarith
  have hg10 : g 10 = 0 := by
    change (((1 / 10 : ℝ) : ℂ) • lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)) 10 = 0
    rw [lp_smul_apply, lp.single_apply, Pi.single_apply]
    simp
  exact ⟨1, 1, 2, g, zero_lt_one, zero_lt_one, one_lt_two, hg_ne, hD, fun h_inv ↦
    annulus_exit_witness_aux g hD (nldglR2_pos 1 one_lt_two hg_ne) hg10 h_inv⟩

end Witnesses

end Papers.arxiv_2104_00338

end
