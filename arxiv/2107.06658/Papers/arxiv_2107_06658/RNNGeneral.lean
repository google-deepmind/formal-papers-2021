module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.MultiscaleODE

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# General Continuous-Time ODE Model-Error Approximation (`arXiv:2107.06658`)

Formalizes Section 5.3.1 (General Case) and Section 8.2 (Appendix, `\label{sec:rnnproofGen}`) of
Matthew E. Levine and Andrew M. Stuart, *A Framework for Machine Learning of Model Error in
Dynamical Systems* (`arXiv:2107.06658v3`):

1. **Perturbed ODE Gronwall stability bound** (`norm_sub_globalSolution_le_of_uniform_approx`):
   given two globally Lipschitz autonomous ODEs `ẇ = v₁(w)` and `ẇ_δ = v₂(w_δ)` on a Banach space
   `E`, if the true trajectory `w` stays inside a subset `S ⊆ E` on `[0, T]` and
   `‖v₁(z) - v₂(z)‖ ≤ η` on `S`, then for all `t ∈ [0, T]`,
   `‖w(t) - w_δ(t)‖ ≤ (‖w(0) - w_δ(0)‖ + η * T) * exp (L₂ * t)`.
2. **Theorem 5.4 (`\label{t:rnnThmGeneral}`)**: universal approximation of the observed trajectory
   `x(t)` of the coupled multiscale system `\label{eq:fgmdag}` (`ε = 1`) by the general augmented
   ODE `\label{eq:ml_cont_mem}` with `d_r = d_y` (Assumption A5, `\label{A4}`).
   Note: as documented in `README.md#formalization-notes`, Assumption A6 (`\label{Aapprox}`)
   in the paper prints `‖f†(x, y) - f₁(x, y; θ)‖ ≤ δ` (a typographical slip for `m†(x, y)`,
   confirmed by Section 8.2 line 3145 which uses `‖m†(x, y) - f₁(x, y; θ_m)‖ ≤ δ_o`). We formalize
   both the disproof of the literal `f†` wording when `f₀ ≠ 0` and the sharp repaired theorem where
   `f₁, f₂` approximate `m†, g†` on `B(0, ρ_T)` (exactly as stated in Assumption A6) with
   arbitrary `(n, θ)`-dependent Lipschitz constants `Lf₁ n θ, Lf₂ n θ`. We shrink the approximate
   initial condition inside `B(0, ρ₀)` by `u₀ = (1 - α) • z₀` so the shrunk true orbit retains a
   uniform compact margin `γ > 0` inside `B(0, ρ_T)`, allowing the Gronwall bootstrap to pivot on
   the fixed true field `coupledRHS` purely inside `B(0, ρ_T)`.
3. **Remark 5.5 (`\label{rem:drdy}`)**: extension from `d_r = d_y` to any `d_r ≥ d_y` by freezing
   the excess `d_r - d_y` hidden coordinates at `0` with zero velocity.
4. **Intended-domain non-vacuity witness**: explicit nontrivial coupled linear–nonlinear system on
   `ℝ × ℝ` satisfying all hypotheses of Theorem 5.4.

## Main declarations

* `Papers.arxiv_2107_06658.norm_sub_globalSolution_le_of_uniform_approx`: integral Gronwall
  perturbation bound for globally Lipschitz ODEs.
* `Papers.arxiv_2107_06658.general_ode_universal_approx`: Theorem 5.4
  (`\label{t:rnnThmGeneral}`) under repaired Assumption 6 (`\label{Aapprox}`, approximating `m†`
  and `g†` on `B(0, ρ_T)` with arbitrary `(n, θ)`-dependent Lipschitz bounds).
* `Papers.arxiv_2107_06658.general_ode_embed_excess_dim`: Remark 5.5 (`\label{rem:drdy}`)
  for `d_r ≥ d_y`.
* `Papers.arxiv_2107_06658.counterexample_Aapprox_fDag_typo`: disproof showing that the literal
  `f†` in Assumption 6 (`\label{Aapprox}`) fails when `f₀ ≠ 0`.
* `Papers.arxiv_2107_06658.witness_general_ode_approx`: concrete non-degenerate witness on
  `ℝ × ℝ` verifying all hypotheses and applying `general_ode_universal_approx`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 5.3.1 (`\label{t:rnnThmGeneral}`) & Section 8.2 (Appendix, `\label{sec:rnnproofGen}`):
  `norm_sub_globalSolution_le_of_uniform_approx`, `general_ode_universal_approx` (and see
  `README.md#formalization-notes` for the `f†` vs `m†` symbol note in Assumption 6).
* Remark 5.5 (`\label{rem:drdy}`): `general_ode_embed_excess_dim`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2107_06658

/-! ### 1. Perturbed ODE Gronwall Stability Bound (Section 8.2, `\label{eq:stabilitysupGen}`) -/

section GronwallStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Perturbed ODE Gronwall stability bound** (Section 8.2, `\label{eq:ddaGen}`–
`\label{eq:stabilitysupGen}`): if `v₁` and `v₂` are globally Lipschitz on a Banach space `E` with
`v₂` being `L₂`-Lipschitz, the solution `w` of `ẇ = v₁(w)` from `w₀` remains in `S` on `[0, T]`,
and `‖v₁(z) - v₂(z)‖ ≤ η` for all `z ∈ S`, then the solution `w_δ` of `ẇ_δ = v₂(w_δ)` from `wδ₀`
satisfies
`‖w(t) - w_δ(t)‖ ≤ (‖w₀ - wδ₀‖ + η * T) * exp (L₂ * t)` for all `t ∈ [0, T]`. -/
theorem norm_sub_globalSolution_le_of_uniform_approx
    {v₁ v₂ : E → E} {L₁ L₂ : ℝ≥0} (hv₁ : LipschitzWith L₁ v₁) (hv₂ : LipschitzWith L₂ v₂)
    {S : Set E} {T η : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ z ∈ S, ‖v₁ z - v₂ z‖ ≤ η)
    {w₀ wδ₀ : E} (hstay : ∀ t ∈ Icc (0 : ℝ) T, ODE.globalSolution v₁ hv₁ w₀ t ∈ S) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖ODE.globalSolution v₁ hv₁ w₀ t - ODE.globalSolution v₂ hv₂ wδ₀ t‖ ≤
        (‖w₀ - wδ₀‖ + η * T) * Real.exp ((L₂ : ℝ) * t) := by
  let w := ODE.globalSolution v₁ hv₁ w₀
  let wδ := ODE.globalSolution v₂ hv₂ wδ₀
  let φ : ℝ → ℝ := fun t ↦ ‖w t - wδ t‖
  have hcont_w : Continuous w := ODE.continuous_globalSolution_apply v₁ hv₁ w₀
  have hcont_wδ : Continuous wδ := ODE.continuous_globalSolution_apply v₂ hv₂ wδ₀
  have hcont_φ : ContinuousOn φ (Icc 0 T) := (hcont_w.sub hcont_wδ).norm.continuousOn
  have hgron : ∀ t ∈ Icc (0 : ℝ) T,
      φ t ≤ (‖w₀ - wδ₀‖ + η * T) + (L₂ : ℝ) * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hw_int : w t = w₀ + ∫ s in (0 : ℝ)..t, v₁ (w s) :=
      ODE.globalSolution_eq_integral v₁ hv₁ w₀ t
    have hwδ_int : wδ t = wδ₀ + ∫ s in (0 : ℝ)..t, v₂ (wδ s) :=
      ODE.globalSolution_eq_integral v₂ hv₂ wδ₀ t
    have hi₁ : IntervalIntegrable (fun s ↦ v₁ (w s)) volume 0 t :=
      (hv₁.continuous.comp hcont_w).intervalIntegrable 0 t
    have hi₂ : IntervalIntegrable (fun s ↦ v₂ (wδ s)) volume 0 t :=
      (hv₂.continuous.comp hcont_wδ).intervalIntegrable 0 t
    have hi_e : IntervalIntegrable (fun s ↦ v₁ (w s) - v₂ (w s)) volume 0 t :=
      ((hv₁.continuous.comp hcont_w).sub (hv₂.continuous.comp hcont_w)).intervalIntegrable 0 t
    have hi_F : IntervalIntegrable (fun s ↦ v₂ (w s) - v₂ (wδ s)) volume 0 t :=
      ((hv₂.continuous.comp hcont_w).sub (hv₂.continuous.comp hcont_wδ)).intervalIntegrable 0 t
    have hsplit : w t - wδ t = (w₀ - wδ₀) +
        (∫ s in (0 : ℝ)..t, (v₁ (w s) - v₂ (w s))) +
        (∫ s in (0 : ℝ)..t, (v₂ (w s) - v₂ (wδ s))) := by
      rw [hw_int, hwδ_int]
      have hsub : (∫ s in (0 : ℝ)..t, v₁ (w s)) - (∫ s in (0 : ℝ)..t, v₂ (wδ s)) =
          (∫ s in (0 : ℝ)..t, (v₁ (w s) - v₂ (w s))) +
            (∫ s in (0 : ℝ)..t, (v₂ (w s) - v₂ (wδ s))) := by
        rw [← intervalIntegral.integral_sub hi₁ hi₂, ← intervalIntegral.integral_add hi_e hi_F]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        abel
      calc
        w₀ + (∫ s in (0 : ℝ)..t, v₁ (w s)) - (wδ₀ + ∫ s in (0 : ℝ)..t, v₂ (wδ s))
            = (w₀ - wδ₀) + ((∫ s in (0 : ℝ)..t, v₁ (w s)) - ∫ s in (0 : ℝ)..t, v₂ (wδ s)) := by
          abel
        _ = (w₀ - wδ₀) + ((∫ s in (0 : ℝ)..t, (v₁ (w s) - v₂ (w s))) +
              ∫ s in (0 : ℝ)..t, (v₂ (w s) - v₂ (wδ s))) := by rw [hsub]
        _ = _ := by abel
    have hnorm_e : ‖∫ s in (0 : ℝ)..t, (v₁ (w s) - v₂ (w s))‖ ≤ η * T := by
      have hle1 : ‖∫ s in (0 : ℝ)..t, (v₁ (w s) - v₂ (w s))‖ ≤ η * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          exact happrox (w s) (hstay s ⟨hs.1.le, hs.2.trans ht.2⟩)
      rw [sub_zero, abs_of_nonneg ht.1] at hle1
      exact hle1.trans (mul_le_mul_of_nonneg_left ht.2 hη)
    have hnorm_F : ‖∫ s in (0 : ℝ)..t, (v₂ (w s) - v₂ (wδ s))‖ ≤
        (L₂ : ℝ) * ∫ s in (0 : ℝ)..t, φ s := by
      have hcont_diff : Continuous (fun s ↦ ‖v₂ (w s) - v₂ (wδ s)‖) :=
        ((hv₂.continuous.comp hcont_w).sub (hv₂.continuous.comp hcont_wδ)).norm
      calc
        ‖∫ s in (0 : ℝ)..t, (v₂ (w s) - v₂ (wδ s))‖
            ≤ ∫ s in (0 : ℝ)..t, ‖v₂ (w s) - v₂ (wδ s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, (L₂ : ℝ) * φ s := by
          refine intervalIntegral.integral_mono_on ht.1 (hcont_diff.intervalIntegrable 0 t)
            (((hcont_w.sub hcont_wδ).norm.const_mul (L₂ : ℝ)).intervalIntegrable 0 t)
            fun s _ ↦ ?_
          simpa only [φ, dist_eq_norm] using hv₂.dist_le_mul (w s) (wδ s)
        _ = (L₂ : ℝ) * ∫ s in (0 : ℝ)..t, φ s := intervalIntegral.integral_const_mul _ _
    calc
      φ t = ‖(w₀ - wδ₀) + (∫ s in (0 : ℝ)..t, (v₁ (w s) - v₂ (w s))) +
            (∫ s in (0 : ℝ)..t, (v₂ (w s) - v₂ (wδ s)))‖ := by rw [← hsplit]
      _ ≤ ‖(w₀ - wδ₀) + (∫ s in (0 : ℝ)..t, (v₁ (w s) - v₂ (w s)))‖ +
            ‖∫ s in (0 : ℝ)..t, (v₂ (w s) - v₂ (wδ s))‖ := norm_add_le _ _
      _ ≤ (‖w₀ - wδ₀‖ + ‖∫ s in (0 : ℝ)..t, (v₁ (w s) - v₂ (w s))‖) +
            ‖∫ s in (0 : ℝ)..t, (v₂ (w s) - v₂ (wδ s))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖w₀ - wδ₀‖ + η * T) + (L₂ : ℝ) * ∫ s in (0 : ℝ)..t, φ s := by linarith
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hcont_φ L₂.coe_nonneg hgron
  intro t ht
  simpa only [φ, sub_zero] using hres t ht

private lemma continuous_globalSolution_uncurry
    (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) :
    Continuous (fun p : E × ℝ ↦ ODE.globalSolution v hv p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_t : ContinuousAt (ODE.globalSolution v hv z₀) t₀ :=
    (ODE.continuous_globalSolution_apply v hv z₀).continuousAt
  rw [Metric.continuousAt_iff] at hcont_t
  obtain ⟨δ₁, hδ₁, hball_t⟩ := hcont_t (ε / 2) (half_pos hε)
  let M : ℝ := Real.exp ((K : ℝ) * (|t₀| + 1))
  have hM : 0 < M := Real.exp_pos _
  refine ⟨min 1 (min δ₁ ((ε / 2) / M)), lt_min one_pos (lt_min hδ₁ (div_pos (half_pos hε) hM)),
    ?_⟩
  rintro ⟨z, t⟩ hzt
  rw [Prod.dist_eq] at hzt
  have hdt1 : dist t t₀ < 1 := (le_max_right _ _).trans_lt (hzt.trans_le (min_le_left _ _))
  have hdt2 : dist t t₀ < δ₁ :=
    (le_max_right _ _).trans_lt (hzt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdz2 : dist z z₀ < (ε / 2) / M :=
    (le_max_left _ _).trans_lt (hzt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have htri : dist (ODE.globalSolution v hv z t) (ODE.globalSolution v hv z₀ t₀) ≤
      dist (ODE.globalSolution v hv z t) (ODE.globalSolution v hv z₀ t) +
        dist (ODE.globalSolution v hv z₀ t) (ODE.globalSolution v hv z₀ t₀) :=
    dist_triangle _ _ _
  have h1 : dist (ODE.globalSolution v hv z t) (ODE.globalSolution v hv z₀ t) < ε / 2 := by
    have hgron := ODE.dist_globalSolution_le v hv z z₀ t
    have ht_le : |t| ≤ |t₀| + 1 := by
      have hsub : |t - t₀| < 1 := by simpa [Real.dist_eq] using hdt1
      calc
        |t| = |(t - t₀) + t₀| := by ring_nf
        _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
        _ ≤ 1 + |t₀| := by linarith
        _ = |t₀| + 1 := by ring
    have hexp_le : Real.exp ((K : ℝ) * |t|) ≤ M := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left ht_le K.coe_nonneg
    have hdz_M : dist z z₀ * M < (ε / 2) / M * M := mul_lt_mul_of_pos_right hdz2 hM
    rw [div_mul_cancel₀ _ hM.ne'] at hdz_M
    exact hgron.trans_lt ((mul_le_mul_of_nonneg_left hexp_le dist_nonneg).trans_lt hdz_M)
  have h2 : dist (ODE.globalSolution v hv z₀ t) (ODE.globalSolution v hv z₀ t₀) < ε / 2 :=
    hball_t hdt2
  linarith

private lemma exists_shrunk_ball_margin [FiniteDimensional ℝ E]
    (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v)
    {T ρ₀ ρT α : ℝ} (hT : 0 < T) (hρ₀ : 0 < ρ₀) (hα_lt : 0 < 1 - α) (hα_one : 1 - α < 1)
    (hball : HasBallBound v hv T ρ₀ ρT) :
    ∃ M_in : ℝ, M_in < ρT ∧
      ∀ u₀ ∈ Metric.closedBall (0 : E) ((1 - α) * ρ₀), ∀ t ∈ Icc (0 : ℝ) T,
        ‖ODE.globalSolution v hv u₀ t‖ ≤ M_in := by
  let K_z : Set E := Metric.closedBall 0 ((1 - α) * ρ₀)
  let K_in : Set (E × ℝ) := K_z ×ˢ Icc (0 : ℝ) T
  have hK_in_compact : IsCompact K_in := (isCompact_closedBall (0 : E) _).prod isCompact_Icc
  have hK_in_ne : K_in.Nonempty :=
    ⟨(0, 0), ⟨by simp [K_z, (mul_pos hα_lt hρ₀).le], ⟨le_rfl, hT.le⟩⟩⟩
  have hnorm_cont : Continuous (fun p : E × ℝ ↦ ‖ODE.globalSolution v hv p.1 p.2‖) :=
    (continuous_globalSolution_uncurry v hv).norm
  obtain ⟨⟨z_max, t_max⟩, hmax_mem, hmax_isMax⟩ :=
    hK_in_compact.exists_isMaxOn hK_in_ne hnorm_cont.continuousOn
  have hz_max_ball : z_max ∈ Metric.ball (0 : E) ρ₀ := by
    have hz_mem : z_max ∈ K_z := hmax_mem.1
    rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
    rw [Metric.mem_ball, dist_zero_right]
    exact hz_mem.trans_lt (mul_lt_of_lt_one_left hρ₀ hα_one)
  have hM_in_lt : ‖ODE.globalSolution v hv z_max t_max‖ < ρT := by
    have hb := hball z_max hz_max_ball t_max hmax_mem.2
    rw [Metric.mem_ball, dist_zero_right] at hb
    exact hb
  exact ⟨‖ODE.globalSolution v hv z_max t_max‖, hM_in_lt, fun u₀ hu₀ t ht ↦ by
    have hmem : (u₀, t) ∈ K_in := ⟨hu₀, ht⟩
    exact hmax_isMax hmem⟩

end GronwallStability

/-! ### 2. Theorem 5.4 (General Case, `\label{t:rnnThmGeneral}`) & Remark 5.5 -/

section GeneralCase

variable {dx dy : ℕ}

private lemma bootstrap_ball_bound
    {v₁ v₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) →
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)}
    {L₁ L₂ : ℝ≥0} (hv₁ : LipschitzWith L₁ v₁) (hv₂ : LipschitzWith L₂ v₂)
    {T ρT M_in r_boot δ₀ : ℝ} (hT : 0 < T) (hr_boot : 0 < r_boot) (hδ₀ : 0 < δ₀)
    (hmargin : M_in + r_boot < ρT)
    (hsmall : δ₀ * T * Real.exp ((L₂ : ℝ) * T) < r_boot)
    (hv_approx : ∀ z ∈ Metric.ball
      (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ρT,
      ‖v₁ z - v₂ z‖ ≤ δ₀)
    {u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)}
    (hwin_bound : ∀ r ∈ Icc (0 : ℝ) T, ‖ODE.globalSolution v₂ hv₂ u₀ r‖ ≤ M_in) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖ODE.globalSolution v₁ hv₁ u₀ t - ODE.globalSolution v₂ hv₂ u₀ t‖ ≤
        δ₀ * T * Real.exp ((L₂ : ℝ) * t) := by
  let w_in := ODE.globalSolution v₂ hv₂ u₀
  let wδ := ODE.globalSolution v₁ hv₁ u₀
  have hcont_diff : Continuous (fun s ↦ ‖wδ s - w_in s‖) :=
    ((ODE.continuous_globalSolution_apply v₁ hv₁ u₀).sub
      (ODE.continuous_globalSolution_apply v₂ hv₂ u₀)).norm
  have hgron_on : ∀ τ ∈ Icc (0 : ℝ) T,
      (∀ s ∈ Icc (0 : ℝ) τ, ‖wδ s - w_in s‖ ≤ r_boot) →
      ∀ s ∈ Icc (0 : ℝ) τ, ‖wδ s - w_in s‖ ≤ δ₀ * T * Real.exp ((L₂ : ℝ) * s) := by
    intro τ hτ hle_boot s hs
    have hstay_app : ∀ r ∈ Icc (0 : ℝ) τ,
        wδ r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ρT :=
      fun r hr ↦ by
        have hw_r : ‖w_in r‖ ≤ M_in := hwin_bound r ⟨hr.1, hr.2.trans hτ.2⟩
        rw [Metric.mem_ball, dist_zero_right]
        have htri : ‖wδ r‖ ≤ ‖w_in r‖ + ‖wδ r - w_in r‖ := by
          have : wδ r = w_in r + (wδ r - w_in r) := by abel
          calc ‖wδ r‖ = ‖w_in r + (wδ r - w_in r)‖ := by rw [← this]
            _ ≤ ‖w_in r‖ + ‖wδ r - w_in r‖ := norm_add_le _ _
        linarith [hle_boot r hr]
    have hbound := norm_sub_globalSolution_le_of_uniform_approx (w₀ := u₀) (wδ₀ := u₀)
      hv₁ hv₂ hδ₀.le hv_approx hstay_app s hs
    rw [sub_self, norm_zero, zero_add] at hbound
    have htau_le : δ₀ * τ ≤ δ₀ * T := mul_le_mul_of_nonneg_left hτ.2 hδ₀.le
    exact hbound.trans (mul_le_mul_of_nonneg_right htau_le (Real.exp_nonneg _))
  have hall_boot : ∀ s ∈ Icc (0 : ℝ) T, ‖wδ s - w_in s‖ ≤ r_boot := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) T | r_boot ≤ ‖wδ s - w_in s‖}
    have hS_ne : S.Nonempty := by obtain ⟨s₁, hs₁, hgt⟩ := hnot; exact ⟨s₁, hs₁, hgt.le⟩
    have hS_closed : IsClosed S :=
      hcont_diff.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hle_tstar : ∀ s ∈ Icc (0 : ℝ) tstar, ‖wδ s - w_in s‖ ≤ r_boot := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | hlt
      · rcases eq_or_lt_of_le htstar_mem.1.1 with h0 | hpos
        · have h0_eq : ‖wδ 0 - w_in 0‖ = 0 := by
            simp [wδ, w_in, ODE.globalSolution_zero]
          rw [← h0, h0_eq]
          exact hr_boot.le
        · have hleft : ∀ r ∈ Ico (0 : ℝ) tstar, ‖wδ r - w_in r‖ < r_boot := by
            intro r hr
            by_contra hge
            push Not at hge
            exact not_le_of_gt hr.2 (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans htstar_mem.1.2⟩, hge⟩)
          have hlim' : Tendsto (fun r ↦ ‖wδ r - w_in r‖) (𝓝[Ioo 0 tstar] tstar)
              (𝓝 ‖wδ tstar - w_in tstar‖) :=
            hcont_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have _ : (𝓝[Ioo (0 : ℝ) tstar] tstar).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ioo hpos.ne]; exact ⟨hpos.le, le_rfl⟩)
          exact le_of_tendsto hlim' (eventually_nhdsWithin_of_forall fun r hr ↦
            (hleft r ⟨hr.1.le, hr.2⟩).le)
      · by_contra hgt
        push Not at hgt
        exact not_le_of_gt hlt (csInf_le hS_bdd ⟨⟨hs.1, hs.2.trans htstar_mem.1.2⟩, hgt.le⟩)
    have hbound := hgron_on tstar htstar_mem.1 hle_tstar tstar ⟨htstar_mem.1.1, le_rfl⟩
    have hexp_le : δ₀ * T * Real.exp ((L₂ : ℝ) * tstar) ≤
        δ₀ * T * Real.exp ((L₂ : ℝ) * T) := by
      gcongr
      exact htstar_mem.1.2
    linarith [htstar_mem.2, hbound, hexp_le, hsmall]
  exact hgron_on T ⟨hT.le, le_rfl⟩ hall_boot

/-- **Theorem 5.4 (`\label{t:rnnThmGeneral}`, repaired for the `f†` vs `m†` typo)**:
let `f₀`, `m†`, `g†` be globally Lipschitz (Assumption A3, `\label{A1gen}`), suppose every
solution `(x, y)` of the coupled system `\label{eq:fgmdag}` (`ε = 1`) starting in `B(0, ρ₀)`
(`ρ₀ > 0`) remains in `B(0, ρ_T)` on `[0, T]` (Assumption A4, `\label{A3gen}`), and suppose the
parameterized families `f₁(·; n, θ)` and `f₂(·; n, θ)` (with `d_r = d_y`, Assumption A5,
`\label{A4}`) are globally Lipschitz for each `(n, θ)` (with arbitrary parameter-dependent
Lipschitz constants `Lf₁ n θ` and `Lf₂ n θ`) and uniformly approximate `m†` and `g†` respectively
on `B(0, ρ_T)` (repaired Assumption A6, `\label{Aapprox}`).
Then for every `δ > 0`, there exist `n₁, n₂ > 0` and parameters `θ₁ ∈ ℝ^{n₁}`, `θ₂ ∈ ℝ^{n₂}` such
that for every initial condition `(x₀, y₀) ∈ B(0, ρ₀)`, there exists an initial condition
`u₀ ∈ ℝ^{d_x} × ℝ^{d_y}` for `\label{eq:ml_cont_mem}` yielding `‖x(t) - x_δ(t)‖ ≤ δ` for all
`t ∈ [0, T]`. -/
theorem general_ode_universal_approx
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {Lf₀ Lm Lg : ℝ≥0} (hf₀ : LipschitzWith Lf₀ f₀) (hm : LipschitzWith Lm mDag)
    (hg : LipschitzWith Lg gDag)
    {T ρ₀ ρT : ℝ} (hT : 0 < T) (hρ₀ : 0 < ρ₀)
    (hball : HasBallBound (coupledRHS f₀ mDag gDag 1)
      (lipschitzWith_coupledRHS hf₀ hm hg 1) T ρ₀ ρT)
    {f₁ : (n : ℕ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {f₂ : (n : ℕ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {Lf₁ Lf₂ : (n : ℕ) → EuclideanSpace ℝ (Fin n) → ℝ≥0}
    (hf₁_lip : ∀ n θ, LipschitzWith (Lf₁ n θ) (f₁ n θ))
    (hf₂_lip : ∀ n θ, LipschitzWith (Lf₂ n θ) (f₂ n θ))
    (happrox₁ : IsUniformApproximatorOn mDag f₁ (Metric.ball 0 ρT))
    (happrox₂ : IsUniformApproximatorOn gDag f₂ (Metric.ball 0 ρT))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n₁ n₂ : ℕ) (θ₁ : EuclideanSpace ℝ (Fin n₁)) (θ₂ : EuclideanSpace ℝ (Fin n₂)),
      0 < n₁ ∧ 0 < n₂ ∧
      ∀ z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ρ₀,
        ∃ u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy),
          ∀ t ∈ Icc (0 : ℝ) T,
            ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t).1 -
              (generalAugmentedSol f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂)
                (lipschitzWith_generalAugmentedRHS hf₀ (hf₁_lip n₁ θ₁) (hf₂_lip n₂ θ₂)) u₀ t).1‖ ≤
              δ := by
  let hLip_true := lipschitzWith_coupledRHS hf₀ hm hg 1
  let L_true : ℝ≥0 := max (Lf₀ + Lm) (‖(1 : ℝ)⁻¹‖₊ * Lg)
  let α : ℝ := min (1 / 2) (δ / (4 * ρ₀ * Real.exp ((L_true : ℝ) * T)))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
  have h1mα_pos : 0 < 1 - α := by linarith
  have h1mα_lt_one : 1 - α < 1 := by linarith
  obtain ⟨M_in, hM_in_lt, hM_in_bound⟩ :=
    exists_shrunk_ball_margin (coupledRHS f₀ mDag gDag 1) hLip_true hT hρ₀ h1mα_pos
      h1mα_lt_one hball
  let γ : ℝ := ρT - M_in
  have hγ_pos : 0 < γ := sub_pos.mpr hM_in_lt
  let r_boot : ℝ := γ / 2
  have hr_boot : 0 < r_boot := by dsimp [r_boot]; positivity
  have hmargin : M_in + r_boot < ρT := by dsimp [r_boot, γ]; linarith
  let δ₀ : ℝ := min (δ / 2) r_boot / (2 * T * Real.exp ((L_true : ℝ) * T))
  have hδ₀ : 0 < δ₀ := by
    have : 0 < min (δ / 2) r_boot := lt_min (half_pos hδ) hr_boot
    dsimp [δ₀]; positivity
  have hsmall : δ₀ * T * Real.exp ((L_true : ℝ) * T) < min (δ / 2) r_boot := by
    have hpos : 0 < T * Real.exp ((L_true : ℝ) * T) := by positivity
    have hmin_pos : 0 < min (δ / 2) r_boot := lt_min (half_pos hδ) hr_boot
    have heq : δ₀ * T * Real.exp ((L_true : ℝ) * T) = min (δ / 2) r_boot / 2 := by
      dsimp [δ₀]; field_simp
    linarith
  obtain ⟨n₁, θ₁, hn₁, h₁⟩ := happrox₁ δ₀ hδ₀
  obtain ⟨n₂, θ₂, hn₂, h₂⟩ := happrox₂ δ₀ hδ₀
  refine ⟨n₁, n₂, θ₁, θ₂, hn₁, hn₂, fun z₀ hz₀ ↦ ?_⟩
  let u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) := (1 - α) • z₀
  refine ⟨u₀, fun t ht ↦ ?_⟩
  have hu₀_K : u₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
      ((1 - α) * ρ₀) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg h1mα_pos.le]
    rw [Metric.mem_ball, dist_zero_right] at hz₀
    exact mul_le_mul_of_nonneg_left hz₀.le h1mα_pos.le
  let hLip_app := lipschitzWith_generalAugmentedRHS hf₀ (hf₁_lip n₁ θ₁) (hf₂_lip n₂ θ₂)
  have hv_approx :
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ρT,
        ‖generalAugmentedRHS f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂) z - coupledRHS f₀ mDag gDag 1 z‖ ≤ δ₀ := by
    intro z hz
    rw [norm_sub_rev, coupledRHS_def, generalAugmentedRHS_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, inv_one, one_smul]
    have hfst : ‖f₀ z.1 + mDag z - (f₀ z.1 + f₁ n₁ θ₁ z)‖ ≤ δ₀ := by
      have : f₀ z.1 + mDag z - (f₀ z.1 + f₁ n₁ θ₁ z) = mDag z - f₁ n₁ θ₁ z := by abel
      rw [this]; exact h₁ z hz
    exact max_le hfst (h₂ z hz)
  have hboot := bootstrap_ball_bound hLip_app hLip_true hT hr_boot hδ₀ hmargin
    (hsmall.trans_le (min_le_right (δ / 2) r_boot)) hv_approx (hM_in_bound u₀ hu₀_K) t ht
  have hfin : ‖generalAugmentedSol f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂) hLip_app u₀ t -
      coupledSol f₀ mDag gDag hLip_true u₀ t‖ ≤ δ / 2 := by
    have hexp_le : δ₀ * T * Real.exp ((L_true : ℝ) * t) ≤
        δ₀ * T * Real.exp ((L_true : ℝ) * T) := by
      gcongr
      exact ht.2
    exact hboot.trans (hexp_le.trans (hsmall.le.trans (min_le_left (δ / 2) r_boot)))
  have hinit_err : ‖coupledSol f₀ mDag gDag hLip_true z₀ t -
      coupledSol f₀ mDag gDag hLip_true u₀ t‖ ≤ δ / 4 := by
    have hdist := ODE.dist_globalSolution_le (coupledRHS f₀ mDag gDag 1) hLip_true z₀ u₀ t
    rw [dist_eq_norm, dist_eq_norm, abs_of_nonneg ht.1] at hdist
    have hdiff_u : ‖z₀ - u₀‖ = α * ‖z₀‖ := by
      have : z₀ - u₀ = α • z₀ := by dsimp [u₀]; rw [sub_smul, one_smul]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hα_pos.le]
    rw [Metric.mem_ball, dist_zero_right] at hz₀
    have hα_le_bound : α ≤ δ / (4 * ρ₀ * Real.exp ((L_true : ℝ) * T)) := min_le_right _ _
    have hzu : ‖z₀ - u₀‖ * Real.exp ((L_true : ℝ) * t) ≤
        (α * ρ₀) * Real.exp ((L_true : ℝ) * T) := by
      rw [hdiff_u]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hz₀.le hα_pos.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L_true.coe_nonneg))
        (Real.exp_pos _).le (mul_nonneg hα_pos.le hρ₀.le)
    have hdiv : (α * ρ₀) * Real.exp ((L_true : ℝ) * T) ≤ δ / 4 := by
      have hexp_pos : 0 < Real.exp ((L_true : ℝ) * T) := Real.exp_pos _
      calc
        (α * ρ₀) * Real.exp ((L_true : ℝ) * T)
            ≤ (δ / (4 * ρ₀ * Real.exp ((L_true : ℝ) * T)) * ρ₀) *
                Real.exp ((L_true : ℝ) * T) := by gcongr
        _ = δ / 4 := by field_simp
    exact hdist.trans (hzu.trans hdiv)
  have hproj : ‖(coupledSol f₀ mDag gDag hLip_true z₀ t).1 -
      (generalAugmentedSol f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂) hLip_app u₀ t).1‖ ≤
      ‖coupledSol f₀ mDag gDag hLip_true z₀ t -
        generalAugmentedSol f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂) hLip_app u₀ t‖ := by
    simp [Prod.norm_def]
  have htri_full : ‖coupledSol f₀ mDag gDag hLip_true z₀ t -
      generalAugmentedSol f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂) hLip_app u₀ t‖ ≤
      ‖coupledSol f₀ mDag gDag hLip_true z₀ t - coupledSol f₀ mDag gDag hLip_true u₀ t‖ +
        ‖generalAugmentedSol f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂) hLip_app u₀ t -
          coupledSol f₀ mDag gDag hLip_true u₀ t‖ := by
    rw [norm_sub_rev (generalAugmentedSol f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂) hLip_app u₀ t)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-- **Remark 5.5 (`\label{rem:drdy}`)**: any augmented ODE approximation with hidden dimension
`d_y` embeds into any larger hidden dimension `d_r ≥ d_y` by freezing the excess `d_r - d_y`
hidden coordinates at `0` with zero velocity, preserving the observed trajectory `x_δ(t)`
identically on all of `ℝ`. -/
theorem general_ode_embed_excess_dim {dr : ℕ} (hdy : dy ≤ dr)
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {Lf₀ Lf₁ Lf₂ : ℝ≥0} (hf₀ : LipschitzWith Lf₀ f₀) (hf₁ : LipschitzWith Lf₁ f₁)
    (hf₂ : LipschitzWith Lf₂ f₂) :
    ∃ (f₁' : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx))
      (f₂' : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr))
      (h₁' : LipschitzWith Lf₁ f₁') (h₂' : LipschitzWith Lf₂ f₂'),
      ∀ z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy),
        ∃ u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr),
          ∀ t : ℝ,
            (generalAugmentedSol f₀ f₁' f₂'
              (lipschitzWith_generalAugmentedRHS hf₀ h₁' h₂') u₀ t).1 =
            (generalAugmentedSol f₀ f₁ f₂
              (lipschitzWith_generalAugmentedRHS hf₀ hf₁ hf₂) z₀ t).1 := by
  let proj : EuclideanSpace ℝ (Fin dr) →L[ℝ] EuclideanSpace ℝ (Fin dy) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ WithLp.toLp 2 fun i : Fin dy ↦ r.ofLp (Fin.castLE hdy i)
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
  let embed : EuclideanSpace ℝ (Fin dy) →L[ℝ] EuclideanSpace ℝ (Fin dr) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 fun j : Fin dr ↦
          if h : j.val < dy then y.ofLp ⟨j.val, h⟩ else 0
        map_add' := fun _ _ ↦ by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun _ _ ↦ by ext j; simp only [PiLp.smul_apply]; split_ifs <;> simp }
  have hproj_embed : ∀ y, proj (embed y) = y := fun y ↦ by
    ext i
    simp [proj, embed]
  have hproj_lip : LipschitzWith 1 proj :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have hsub : Finset.image (Fin.castLE hdy) Finset.univ ⊆ (Finset.univ : Finset (Fin dr)) :=
        Finset.subset_univ _
      calc
        ∑ i : Fin dy, ‖(proj a - proj b).ofLp i‖ ^ 2
            = ∑ i : Fin dy, ‖(a - b).ofLp (Fin.castLE hdy i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [proj]
        _ = ∑ j ∈ Finset.image (Fin.castLE hdy) Finset.univ, ‖(a - b).ofLp j‖ ^ 2 := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hdy h]
        _ ≤ ∑ j : Fin dr, ‖(a - b).ofLp j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hembed_lip : LipschitzWith 1 embed :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have hsplit : ∑ j : Fin dr, ‖(embed a - embed b).ofLp j‖ ^ 2 =
          ∑ j ∈ Finset.image (Fin.castLE hdy) Finset.univ, ‖(embed a - embed b).ofLp j‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hge : ¬ j.val < dy := fun hlt ↦ hj (Finset.mem_image.mpr
          ⟨⟨j.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
        simp [embed, hge]
      rw [hsplit, Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hdy h]
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [embed]
  let f₁' : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx) :=
    fun p ↦ f₁ (p.1, proj p.2)
  let f₂' : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr) :=
    fun p ↦ embed (f₂ (p.1, proj p.2))
  have hmap_lip : LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) ↦
      (p.1, proj p.2)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
      exact max_le_max le_rfl (by simpa using hproj_lip.dist_le_mul a.2 b.2)
  have h₁' : LipschitzWith Lf₁ f₁' := by
    have hcomp : LipschitzWith (Lf₁ * 1) (f₁ ∘ fun p : EuclideanSpace ℝ (Fin dx) ×
        EuclideanSpace ℝ (Fin dr) ↦ (p.1, proj p.2)) := hf₁.comp hmap_lip
    rw [mul_one] at hcomp
    exact hcomp
  have h₂' : LipschitzWith Lf₂ f₂' := by
    have hcomp : LipschitzWith (1 * (Lf₂ * 1)) (embed ∘ f₂ ∘ fun p : EuclideanSpace ℝ (Fin dx) ×
        EuclideanSpace ℝ (Fin dr) ↦ (p.1, proj p.2)) := hembed_lip.comp (hf₂.comp hmap_lip)
    rw [one_mul, mul_one] at hcomp
    exact hcomp
  refine ⟨f₁', f₂', h₁', h₂', fun z₀ ↦ ⟨(z₀.1, embed z₀.2), fun t ↦ ?_⟩⟩
  let γ := generalAugmentedSol f₀ f₁ f₂ (lipschitzWith_generalAugmentedRHS hf₀ hf₁ hf₂) z₀
  let η : ℝ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) :=
    fun s ↦ ((γ s).1, embed (γ s).2)
  have hη_deriv : ∀ s, HasDerivAt η (generalAugmentedRHS f₀ f₁' f₂' (η s)) s := fun s ↦ by
    have hγ := ODE.hasDerivAt_globalSolution (generalAugmentedRHS f₀ f₁ f₂)
      (lipschitzWith_generalAugmentedRHS hf₀ hf₁ hf₂) z₀ s
    have hγ1 : HasDerivAt (fun r ↦ (γ r).1) (f₀ (γ s).1 + f₁ (γ s)) s := hγ.fst
    have hγ2 : HasDerivAt (fun r ↦ (γ r).2) (f₂ (γ s)) s := hγ.snd
    have hη2 : HasDerivAt (fun r ↦ embed (γ r).2) (embed (f₂ (γ s))) s :=
      embed.hasFDerivAt.comp_hasDerivAt s hγ2
    have hEq : (f₀ (γ s).1 + f₁ (γ s), embed (f₂ (γ s))) =
        generalAugmentedRHS f₀ f₁' f₂' (η s) := by
      simp [generalAugmentedRHS_def, f₁', f₂', η, hproj_embed]
    rw [← hEq]
    exact hγ1.prodMk hη2
  have hη_eq := ODE.eq_globalSolution (generalAugmentedRHS f₀ f₁' f₂')
    (lipschitzWith_generalAugmentedRHS hf₀ h₁' h₂') hη_deriv
  have hη0 : η 0 = (z₀.1, embed z₀.2) := by simp [η, γ, generalAugmentedSol_zero]
  rw [hη0] at hη_eq
  exact congrArg (fun f ↦ (f t).1) hη_eq.symm

/-! ### 3. Disproof of the Literal `f†` Typo in Assumption A6 (`\label{Aapprox}`) -/

/-- **Counterexample to the literal `f†` vs `m†` typo in Assumption A6 (`\label{Aapprox}`)**
(`main.tex`, line 1747):
take `d_x = d_y = 1`, `f₀(x) = 1`, `m†(x, y) = 0`, `g†(x, y) = 0`, so `f†(x, y) = f₀(x) + m†(x, y)
= 1`. Choose the constant family `f₁(x, y; n, θ) = 1` and `f₂(x, y; n, θ) = 0`.
Then ALL hypotheses of literal Assumptions A3–A6 (`\label{A1gen}`–`\label{Aapprox}`) hold
(including `‖f†(x, y) - f₁(x, y; θ)‖ = 0 ≤ δ` and `‖g†(x, y) - f₂(x, y; θ)‖ = 0 ≤ δ`), and for
`T = 1`, `ρ₀ = 1`, `ρ_T = 3`, trajectories of the true system `ẋ = 1` starting in `B(0, 1)` stay in
`B(0, 3)` on `[0, 1]`. Yet the approximate system `\label{eq:ml_cont_mem}` satisfies
`ẋ_δ = f₀(x_δ) + f₁(x_δ, r_δ) = 2`, so for every initial condition `(x_δ(0), r_δ(0))` we have
`max(‖x(0) - x_δ(0)‖, ‖x(1) - x_δ(1)‖) ≥ 1/2`, refuting `sup_{t ∈ [0, 1]} ‖x(t) - x_δ(t)‖ ≤ 1/4`. -/
theorem counterexample_Aapprox_fDag_typo :
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e1
    let mDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ 0
    let gDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ 0
    let fDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ f₀ p.1 + mDag p
    let f₁ : (n : ℕ) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ e1
    let f₂ : (n : ℕ) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ 0
    have hf₀ : LipschitzWith 0 f₀ := LipschitzWith.const e1
    have hm : LipschitzWith 0 mDag := LipschitzWith.const 0
    have hg : LipschitzWith 0 gDag := LipschitzWith.const 0
    have hf₁ : ∀ n θ, LipschitzWith 0 (f₁ n θ) := fun _ _ ↦ LipschitzWith.const e1
    have hf₂ : ∀ n θ, LipschitzWith 0 (f₂ n θ) := fun _ _ ↦ LipschitzWith.const 0
    HasBallBound (coupledRHS f₀ mDag gDag 1) (lipschitzWith_coupledRHS hf₀ hm hg 1) 1 1 3 ∧
    IsUniformApproximatorOn fDag f₁ (Metric.ball 0 3) ∧
    IsUniformApproximatorOn gDag f₂ (Metric.ball 0 3) ∧
    ∀ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n))
      (u₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      ¬ ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) (0, 0) t).1 -
          (generalAugmentedSol f₀ (f₁ n θ) (f₂ n θ)
            (lipschitzWith_generalAugmentedRHS hf₀ (hf₁ n θ) (hf₂ n θ)) u₀ t).1‖ ≤ 1 / 4 := by
  intro e1 f₀ mDag gDag fDag f₁ f₂ hf₀ hm hg hf₁ hf₂
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1]
  have hsol_true (z₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
      coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ =
        fun t ↦ (z₀.1 + t • e1, z₀.2) := by
    symm
    have hderiv : ∀ t, HasDerivAt (fun s : ℝ ↦ (z₀.1 + s • e1, z₀.2))
        (coupledRHS f₀ mDag gDag 1 (z₀.1 + t • e1, z₀.2)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ z₀.1 + s • e1) e1 t := by
        simpa using ((hasDerivAt_id t).smul_const e1).const_add z₀.1
      have h2 : HasDerivAt (fun _ : ℝ ↦ z₀.2) 0 t := hasDerivAt_const t z₀.2
      have hp : HasDerivAt (fun s : ℝ ↦ (z₀.1 + s • e1, z₀.2)) (e1, 0) t := h1.prodMk h2
      simpa [coupledRHS_def, f₀, mDag, gDag] using hp
    have heq := ODE.eq_globalSolution (coupledRHS f₀ mDag gDag 1)
      (lipschitzWith_coupledRHS hf₀ hm hg 1) hderiv
    simpa [coupledSol_def] using heq
  have hsol_approx (n : ℕ) (θ : EuclideanSpace ℝ (Fin n))
      (u₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
      generalAugmentedSol f₀ (f₁ n θ) (f₂ n θ)
        (lipschitzWith_generalAugmentedRHS hf₀ (hf₁ n θ) (hf₂ n θ)) u₀ =
        fun t ↦ (u₀.1 + t • (e1 + e1), u₀.2) := by
    symm
    have hderiv : ∀ t, HasDerivAt (fun s : ℝ ↦ (u₀.1 + s • (e1 + e1), u₀.2))
        (generalAugmentedRHS f₀ (f₁ n θ) (f₂ n θ) (u₀.1 + t • (e1 + e1), u₀.2)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ u₀.1 + s • (e1 + e1)) (e1 + e1) t := by
        simpa using ((hasDerivAt_id t).smul_const (e1 + e1)).const_add u₀.1
      have h2 : HasDerivAt (fun _ : ℝ ↦ u₀.2) 0 t := hasDerivAt_const t u₀.2
      have hp : HasDerivAt (fun s : ℝ ↦ (u₀.1 + s • (e1 + e1), u₀.2)) (e1 + e1, 0) t :=
        h1.prodMk h2
      simpa [generalAugmentedRHS_def, f₀, f₁, f₂] using hp
    have heq := ODE.eq_globalSolution (generalAugmentedRHS f₀ (f₁ n θ) (f₂ n θ))
      (lipschitzWith_generalAugmentedRHS hf₀ (hf₁ n θ) (hf₂ n θ)) hderiv
    simpa [generalAugmentedSol_def] using heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z₀ hz₀ t ht
    rw [Metric.mem_ball, dist_zero_right] at hz₀ ⊢
    change ‖coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t‖ < 3
    rw [hsol_true z₀, Prod.norm_def]
    rw [Prod.norm_def] at hz₀
    have h1 : ‖z₀.1 + t • e1‖ < 3 := by
      calc
        ‖z₀.1 + t • e1‖ ≤ ‖z₀.1‖ + ‖t • e1‖ := norm_add_le _ _
        _ = ‖z₀.1‖ + |t| * ‖e1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖z₀.1‖ + t := by rw [he1_norm, abs_of_nonneg ht.1, mul_one]
        _ < 1 + 1 := by linarith [le_max_left ‖z₀.1‖ ‖z₀.2‖, ht.2]
        _ < 3 := by norm_num
    have h2 : ‖z₀.2‖ < 3 := by linarith [le_max_right ‖z₀.1‖ ‖z₀.2‖]
    exact max_lt h1 h2
  · intro δ hδ
    refine ⟨1, 0, Nat.one_pos, fun z _ ↦ ?_⟩
    simp [fDag, f₀, mDag, f₁, hδ.le]
  · intro δ hδ
    refine ⟨1, 0, Nat.one_pos, fun z _ ↦ ?_⟩
    simp [gDag, f₂, hδ.le]
  · intro n θ u₀ hle
    have h0 := hle 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hle 1 ⟨zero_le_one, le_rfl⟩
    rw [hsol_true (0, 0), hsol_approx n θ u₀] at h0 h1
    simp only [zero_smul, add_zero, zero_sub, norm_neg, one_smul, zero_add] at h0 h1
    have htri : ‖e1‖ ≤ ‖u₀.1‖ + ‖e1 - (u₀.1 + (e1 + e1))‖ := by
      have heq : e1 = -u₀.1 - (e1 - (u₀.1 + (e1 + e1))) := by abel
      calc
        ‖e1‖ = ‖-u₀.1 + -(e1 - (u₀.1 + (e1 + e1)))‖ := by rw [← sub_eq_add_neg, ← heq]
        _ ≤ ‖-u₀.1‖ + ‖-(e1 - (u₀.1 + (e1 + e1)))‖ := norm_add_le _ _
        _ = ‖u₀.1‖ + ‖e1 - (u₀.1 + (e1 + e1))‖ := by rw [norm_neg, norm_neg]
    rw [he1_norm] at htri
    linarith

/-- Lipschitz constant for the toy first-component RHS `fun p ↦ θ₀ • p.2`. -/
lemma oscF₁_lipschitzWith : ∀ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)),
    LipschitzWith (if h : 0 < n then ‖θ.ofLp ⟨0, h⟩‖₊ else 0)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        if h : 0 < n then θ.ofLp ⟨0, h⟩ • p.2 else 0) := by
  intro n θ
  split_ifs with h
  · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [coe_nnNorm, dist_smul₀, Real.norm_eq_abs, ← Real.norm_eq_abs]
    have h2 : dist a.2 b.2 ≤ dist a b := le_max_right _ _
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  · exact LipschitzWith.const 0

/-- Lipschitz constant for the toy second-component RHS `fun p ↦ θ₀ • p.1 + θ₁ • p.2`. -/
lemma oscF₂_lipschitzWith : ∀ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)),
    LipschitzWith (if h : 1 < n then
        ‖θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩‖₊ + ‖θ.ofLp ⟨1, h⟩‖₊ else 0)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        if h : 1 < n then θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩ • p.1 +
          θ.ofLp ⟨1, h⟩ • p.2 else 0) := by
  intro n θ
  split_ifs with h
  · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_add, coe_nnNorm, coe_nnNorm, dist_eq_norm]
    have heq : (θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩ • a.1 + θ.ofLp ⟨1, h⟩ • a.2) -
        (θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩ • b.1 + θ.ofLp ⟨1, h⟩ • b.2) =
        θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩ • (a.1 - b.1) + θ.ofLp ⟨1, h⟩ • (a.2 - b.2) := by
      rw [smul_sub, smul_sub]; abel
    rw [heq]
    have htri : ‖θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩ • (a.1 - b.1) +
        θ.ofLp ⟨1, h⟩ • (a.2 - b.2)‖ ≤
        ‖θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩‖ * dist a.1 b.1 +
        ‖θ.ofLp ⟨1, h⟩‖ * dist a.2 b.2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, dist_eq_norm, dist_eq_norm]
    have h1 : dist a.1 b.1 ≤ dist a b := le_max_left _ _
    have h2 : dist a.2 b.2 ≤ dist a b := le_max_right _ _
    have hmul1 : ‖θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩‖ * dist a.1 b.1 ≤
        ‖θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩‖ * dist a b :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have hmul2 : ‖θ.ofLp ⟨1, h⟩‖ * dist a.2 b.2 ≤
        ‖θ.ofLp ⟨1, h⟩‖ * dist a b :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    linarith
  · exact LipschitzWith.const 0

/-- **Intended-domain non-vacuity witness for Theorem 5.4 (`general_ode_universal_approx`)**:
the coupled `2D` (`d_x = 1, d_y = 1`) damped oscillator `ẋ = -x + y`, `ẏ = -x - y` (mechanistic
model `f₀(x) = -x`, model error `m†(x, y) = y`, hidden dynamics `g†(x, y) = -x - y`) together with
explicit parameterized Lipschitz families `f₁, f₂` jointly satisfies `HasBallBound` on
`B(0, 1) → B(0, 10)` over `[0, 1]` and `IsUniformApproximatorOn` on `B(0, 10)`, and instantiates
`general_ode_universal_approx` at tolerance `1/10`. -/
theorem witness_general_ode_approx :
    let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let mDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ p.2
    let gDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ -p.1 - p.2
    let f₁ : (n : ℕ) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun n θ p ↦ if h : 0 < n then θ.ofLp ⟨0, h⟩ • p.2 else 0
    let f₂ : (n : ℕ) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun n θ p ↦ if h : 1 < n then θ.ofLp ⟨0, Nat.zero_lt_of_lt h⟩ • p.1 +
        θ.ofLp ⟨1, h⟩ • p.2 else 0
    have hf₀ : LipschitzWith 1 f₀ := LipschitzWith.of_dist_le_mul fun a b ↦ by simp [f₀]
    have hm : LipschitzWith 1 mDag := LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp [mDag, Prod.dist_eq]
    have hg : LipschitzWith 2 gDag := LipschitzWith.of_dist_le_mul fun a b ↦ by
      have h1 : dist (-a.1 - a.2) (-b.1 - b.2) ≤ dist a.1 b.1 + dist a.2 b.2 := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
        have heq : -a.1 - a.2 - (-b.1 - b.2) = -(a.1 - b.1) + -(a.2 - b.2) := by abel
        rw [heq]
        exact (norm_add_le _ _).trans (by rw [norm_neg, norm_neg])
      rw [Prod.dist_eq, NNReal.coe_ofNat]
      linarith [le_max_left (dist a.1 b.1) (dist a.2 b.2),
        le_max_right (dist a.1 b.1) (dist a.2 b.2)]
    HasBallBound (coupledRHS f₀ mDag gDag 1) (lipschitzWith_coupledRHS hf₀ hm hg 1) 1 1 10 ∧
    IsUniformApproximatorOn mDag f₁ (Metric.ball 0 10) ∧
    IsUniformApproximatorOn gDag f₂ (Metric.ball 0 10) ∧
    (∃ (n₁ n₂ : ℕ) (θ₁ : EuclideanSpace ℝ (Fin n₁)) (θ₂ : EuclideanSpace ℝ (Fin n₂)),
      0 < n₁ ∧ 0 < n₂ ∧
      ∀ z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) 1,
        ∃ u₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          ∀ t ∈ Icc (0 : ℝ) 1,
            ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t).1 -
              (generalAugmentedSol f₀ (f₁ n₁ θ₁) (f₂ n₂ θ₂)
                (lipschitzWith_generalAugmentedRHS hf₀
                  (oscF₁_lipschitzWith n₁ θ₁) (oscF₂_lipschitzWith n₂ θ₂)) u₀ t).1‖ ≤ 1 / 10) := by
  intro f₀ mDag gDag f₁ f₂ hf₀ hm hg
  have hball : HasBallBound (coupledRHS f₀ mDag gDag 1)
      (lipschitzWith_coupledRHS hf₀ hm hg 1) 1 1 10 := by
    intro z₀ hz₀ t ht
    rw [Metric.mem_ball, dist_zero_right] at hz₀ ⊢
    have hzero : ODE.globalSolution (coupledRHS f₀ mDag gDag 1)
        (lipschitzWith_coupledRHS hf₀ hm hg 1) 0 = fun _ ↦ 0 := by
      symm
      refine ODE.eq_globalSolution _ _ fun s ↦ ?_
      have h0 : coupledRHS f₀ mDag gDag 1 0 = 0 := by
        simp [coupledRHS_def, f₀, mDag, gDag]
      rw [h0]
      exact hasDerivAt_const s 0
    have hdist := ODE.dist_globalSolution_le (coupledRHS f₀ mDag gDag 1)
      (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ 0 t
    rw [hzero, dist_zero_right, dist_zero_right] at hdist
    have hK : ((max ((1 : ℝ≥0) + 1) (‖(1 : ℝ)⁻¹‖₊ * 2) : ℝ≥0) : ℝ) = 2 := by norm_num
    rw [hK, abs_of_nonneg ht.1] at hdist
    have hexp : Real.exp (2 * t) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [ht.2])
    have hexp2 : Real.exp 2 < 10 := by
      have hq : Real.exp (1 / 4) < 4 / 3 := by
        have h := Real.add_one_lt_exp (by norm_num : (-(1 / 4) : ℝ) ≠ 0)
        rw [Real.exp_neg] at h
        have hpos : 0 < Real.exp (1 / 4) := Real.exp_pos _
        have hlt : (3 / 4 : ℝ) < (Real.exp (1 / 4))⁻¹ := by linarith
        have hmul : (3 / 4 : ℝ) * Real.exp (1 / 4) < 1 := by
          simpa [mul_inv_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_right hlt hpos
        linarith
      have hpos : 0 < Real.exp (1 / 4) := Real.exp_pos _
      have hpow : Real.exp (1 / 4) ^ 8 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [← hpow]
      have h8 : Real.exp (1 / 4) ^ 8 < (4 / 3 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ hq hpos.le (by norm_num)
      linarith [h8, show ((4 / 3 : ℝ) ^ 8) < 10 by norm_num]
    calc
      ‖ODE.globalSolution (coupledRHS f₀ mDag gDag 1) (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t‖
          ≤ ‖z₀‖ * Real.exp (2 * t) := hdist
      _ ≤ 1 * Real.exp 2 := by
        nlinarith [hz₀, hexp, Real.exp_pos (2 * t), norm_nonneg z₀]
      _ < 10 := by linarith
  have happrox₁ : IsUniformApproximatorOn mDag f₁ (Metric.ball 0 10) := by
    intro δ hδ
    refine ⟨1, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), Nat.one_pos, fun z _ ↦ ?_⟩
    simp [f₁, mDag, hδ.le]
  have happrox₂ : IsUniformApproximatorOn gDag f₂ (Metric.ball 0 10) := by
    intro δ hδ
    refine ⟨2, WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)), by omega, fun z _ ↦ ?_⟩
    have heq : gDag z - f₂ 2 (WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))) z = 0 := by
      simp [f₂, gDag, sub_eq_add_neg, add_comm]
    rw [heq, norm_zero]
    exact hδ.le
  refine ⟨hball, happrox₁, happrox₂, ?_⟩
  exact general_ode_universal_approx hf₀ hm hg zero_lt_one zero_lt_one hball
    oscF₁_lipschitzWith oscF₂_lipschitzWith happrox₁ happrox₂ (by norm_num)

end GeneralCase

end Papers.arxiv_2107_06658
