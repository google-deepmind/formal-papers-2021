module

public import Papers.arxiv_2112_12806.DelayEquation
public import Papers.arxiv_2112_12806.WassersteinPath

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.Gronwall

/-!
# Mean-Field Force Operator and Characteristic Flow

Delayed trajectory evaluation maps `mfGamma` and `mfPi`, the mean-field force operator `mfForce`,
stability and continuity estimates, the characteristic ODE flow `charMap` ($Z[\rho]$) on
`RepPathSpace`, and Lipschitz continuity of both $Z[\rho]$ and its 1-Wasserstein pushforward
`charPush` ($Z[\nu]\#\rho^0$).

## Main declarations

* `mfGamma`, `mfPi`, `mfForce`: delayed position
  evaluation $\Gamma_{t, x}[\gamma]$, delayed velocity evaluation $\Pi_{t, x}[\gamma]$, and the
  mean-field interaction force $F_t[\rho](x, v)$, with `norm_mfPi_le` and `norm_mfForce_le`.
* `norm_mfGamma_sub_le`, `norm_mfPi_sub_le`: sharp
  $(-\infty, t]$-restricted stability estimates via `RepPathSpace.restr`, together with global
  `[0, T]` forms (`norm_mfGamma_sub_le'`, `norm_mfPi_sub_le'`), Lipschitz/continuity/integrability
  of the integrand, `mfForce_restrPush`, `norm_mfForce_sub_space_le`, `continuousOn_mfForce`,
  `norm_mfForce_sub_coupling_le`, and `norm_mfForce_sub_dist_le`.
* `IsMeanFieldChar`, `isMeanFieldChar_iff_hasDerivWithinAt`:
  integral and differential formulations of the characteristic ODE system.
* `existsUnique_meanFieldChar`, `charMap`: unique solvability on
  `RepPathSpace s T d` and the canonical characteristic map $Z[\rho]$ with
  `isMeanFieldChar_charMap`, `eq_charMap_of_isMeanFieldChar`, `initRestr_charMap`, and
  `restr_charMap_eq`.
* `charLipConst`, `lipschitzWith_charMap`,
  `charPush`, `restrPush_charPush`,
  `dist_charPush_right_le`: uniform Lipschitz bound on $Z[\rho]$, its
  1-Wasserstein pushforward $Z[\rho]\#\mu_0$, and Lipschitz continuity in the initial law.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2.3: `\label{def:F}` (`mfForce`), `\label{def:Gamma}`
  (`mfGamma`), `\label{def:Pi}` (`mfPi`), `\label{eq:MF}` (`IsMeanFieldChar`).
* Section 5.1: `\label{eq:MF1}`–`\label{eq:MF2}` (`IsMeanFieldChar`),
  `\label{def:Z}` and `\label{lem:Z}` (`existsUnique_meanFieldChar`, `charMap`),
  `\label{lem:gamma-gamma}` (`norm_mfGamma_sub_le`, `norm_mfPi_sub_le`),
  `\label{lem:LipschZ}` (`charLipConst`, `lipschitzWith_charMap`),
  `\label{lem:LipschZZ}` (`charPush`, `dist_charPush_right_le`).

## Source notes

* `\label{lem:gamma-gamma}` (`main.tex` L1427–1441, `\eqref{GammaGamma}`–`\eqref{PiPi}`):
  the compiled inequalities bound $|\Gamma_{t, x}[\gamma] - \Gamma_{t, y}[\xi]|$ and
  $|\Pi_{t, x}[\gamma] - \Pi_{t, y}[\xi]|$ using $L^\infty(0, t)$ norms on $(0, t)$. Because the
  delayed evaluation time $t - \tau_{t, x}[\gamma]$ can be strictly negative (for instance when
  $t = 0$ and $x \ne \gamma(0)$), the sharp estimates require the $L^\infty(-\infty, t]$ norms
  captured here by `RepPathSpace.restr`, as well as $2\mathfrak{s}$-Lipschitz continuity of the
  velocity on $(-\infty, t]$.
* `\label{lem:LipschZ}` (`main.tex` L1502–1597): the proof omits the initial velocity difference
  $|\dot\eta_0(0) - \dot\xi_0(0)|$ when bounding $|v(t) - w(t)|$ from `\eqref{eq:MF2}`, and the
  literal `\eqref{def:norm}` omits the initial velocity norm on $(-\infty, 0)$. On
  `RepPathSpace s 0 d`, `dist η₀ ξ₀` includes both position and velocity $L^\infty(-\infty, 0]$
  norms, and `charLipConst` incorporates the initial velocity term into the Grönwall estimate.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_12806

section DelayedOperators

/-- Delayed position evaluation `\Gamma_{t, x}[\gamma] := \gamma(t - \tau_{t, x}[\gamma])`. -/
noncomputable def mfGamma {s T : ℝ} {d : ℕ} (c t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (γ : RepPathSpace s T d) : EuclideanSpace ℝ (Fin d) :=
  γ.pos (t - delayTime c γ.pos x t)

lemma mfGamma_def {s T : ℝ} {d : ℕ} (c t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (γ : RepPathSpace s T d) : mfGamma c t x γ = γ.pos (t - delayTime c γ.pos x t) := by
  rfl

/-- Delayed velocity evaluation `\Pi_{t, x}[\gamma] := \dot\gamma(t - \tau_{t, x}[\gamma])`. -/
noncomputable def mfPi {s T : ℝ} {d : ℕ} (c t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (γ : RepPathSpace s T d) : EuclideanSpace ℝ (Fin d) :=
  γ.vel (t - delayTime c γ.pos x t)

lemma mfPi_def {s T : ℝ} {d : ℕ} (c t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (γ : RepPathSpace s T d) : mfPi c t x γ = γ.vel (t - delayTime c γ.pos x t) := by
  rfl

/-- Mean-field force operator `F_t[\rho](x, v)` acting on `(x, v) ∈ ℝ^d × ℝ^d`. -/
noncomputable def mfForce {s T : ℝ} {d : ℕ} (ψ : ℝ → ℝ) (c t : ℝ) (ρ : WT s T d)
    (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ γ, ψ ‖mfGamma c t x γ - x‖ • (mfPi c t x γ - v) ∂ρ.toMeasure

lemma mfForce_def {s T : ℝ} {d : ℕ} (ψ : ℝ → ℝ) (c t : ℝ) (ρ : WT s T d)
    (x v : EuclideanSpace ℝ (Fin d)) :
    mfForce ψ c t ρ x v = ∫ γ, ψ ‖mfGamma c t x γ - x‖ • (mfPi c t x γ - v) ∂ρ.toMeasure := by
  rfl

/-- Universal velocity bound `‖\Pi_{t, x}[\gamma]‖ ≤ s` for any represented path `γ`. -/
lemma norm_mfPi_le {s T : ℝ} {d : ℕ} (c t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (γ : RepPathSpace s T d) : ‖mfPi c t x γ‖ ≤ s := by
  rw [mfPi_def]; exact γ.norm_vel_le _

end DelayedOperators

section StabilityAndRegularity

private lemma delayTime_restr_eq {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x : EuclideanSpace ℝ (Fin d)) (γ : RepPathSpace s T d) :
    delayTime c (γ.restr ht).pos x t = delayTime c γ.pos x t :=
  (delayTime_congr_on x hsc
    (fun _ hu _ hv ↦ γ.norm_pos_sub_le (hu.trans ht) (hv.trans ht))
    (fun _ hu _ hv ↦ (γ.restr ht).norm_pos_sub_le hu hv)
    (fun _ hu ↦ (RepPathSpace.restr_pos ht γ hu.2).symm) le_rfl).symm

private lemma mfGamma_restr {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x : EuclideanSpace ℝ (Fin d)) (γ : RepPathSpace s T d) :
    mfGamma c t x (γ.restr ht) = mfGamma c t x γ := by
  rw [mfGamma_def, mfGamma_def, delayTime_restr_eq ht hsc]
  exact RepPathSpace.restr_pos ht γ (sub_delayTime_le c γ.pos x t)

private lemma mfPi_restr {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x : EuclideanSpace ℝ (Fin d)) (γ : RepPathSpace s T d) :
    mfPi c t x (γ.restr ht) = mfPi c t x γ := by
  rw [mfPi_def, mfPi_def, delayTime_restr_eq ht hsc]
  exact RepPathSpace.restr_vel ht γ (sub_delayTime_le c γ.pos x t)

/-- Sharp `(-∞, t]` stability estimate for `mfGamma` via time restriction to `(-∞, t]`. -/
theorem norm_mfGamma_sub_le {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x y : EuclideanSpace ℝ (Fin d)) (γ ξ : RepPathSpace s T d) :
    ‖mfGamma c t x γ - mfGamma c t y ξ‖ ≤
      (c / (c - s)) * (dist (γ.restr ht).posMap (ξ.restr ht).posMap + (s / c) * ‖x - y‖) := by
  have hc0 : 0 < c := γ.nonneg_speed.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc
  have hdel := norm_delayed_sub_delayed_le x y hsc
    (fun _ hu _ hv ↦ γ.norm_pos_sub_le (hu.trans ht) (hv.trans ht))
    (fun _ hu _ hv ↦ ξ.norm_pos_sub_le (hu.trans ht) (hv.trans ht))
  have hsub : ‖γ.pos (t - delayTime c γ.pos x t) - ξ.pos (t - delayTime c γ.pos x t)‖ ≤
      dist (γ.restr ht).posMap (ξ.restr ht).posMap := by
    have hle := sub_delayTime_le c γ.pos x t
    rw [← RepPathSpace.restr_pos ht γ hle, ← RepPathSpace.restr_pos ht ξ hle]
    exact RepPathSpace.norm_pos_sub_le_dist (γ.restr ht) (ξ.restr ht) _
  rw [mfGamma_def, mfGamma_def]
  exact hdel.trans (mul_le_mul_of_nonneg_left (add_le_add hsub le_rfl) (div_nonneg hc0.le hcs.le))

/-- Sharp `(-∞, t]` stability estimate for `mfPi` via time restriction to `(-∞, t]`. -/
theorem norm_mfPi_sub_le {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x y : EuclideanSpace ℝ (Fin d)) (γ ξ : RepPathSpace s T d) :
    ‖mfPi c t x γ - mfPi c t y ξ‖ ≤
      dist (γ.restr ht).velMap (ξ.restr ht).velMap +
        (2 * s / (c - s)) * (dist (γ.restr ht).posMap (ξ.restr ht).posMap + ‖x - y‖) := by
  have hs0 : 0 ≤ s := γ.nonneg_speed
  have hcs : 0 < c - s := sub_pos.mpr hsc
  set τ₁ := delayTime c γ.pos x t; set τ₂ := delayTime c ξ.pos y t
  have hle₁ := sub_delayTime_le c γ.pos x t; have hle₂ := sub_delayTime_le c ξ.pos y t
  have hvel₁ : ‖γ.vel (t - τ₁) - ξ.vel (t - τ₁)‖ ≤
      dist (γ.restr ht).velMap (ξ.restr ht).velMap := by
    rw [← RepPathSpace.restr_vel ht γ hle₁, ← RepPathSpace.restr_vel ht ξ hle₁]
    exact RepPathSpace.norm_vel_sub_le_dist (γ.restr ht) (ξ.restr ht) _
  have hvel₂ : ‖ξ.vel (t - τ₁) - ξ.vel (t - τ₂)‖ ≤ 2 * s * |τ₁ - τ₂| := by
    refine (ξ.norm_vel_sub_le (hle₁.trans ht) (hle₂.trans ht)).trans_eq ?_
    rw [show (t - τ₁) - (t - τ₂) = -(τ₁ - τ₂) by ring, abs_neg]
  have hpos : ‖γ.pos (t - τ₁) - ξ.pos (t - τ₁)‖ ≤
      dist (γ.restr ht).posMap (ξ.restr ht).posMap := by
    rw [← RepPathSpace.restr_pos ht γ hle₁, ← RepPathSpace.restr_pos ht ξ hle₁]
    exact RepPathSpace.norm_pos_sub_le_dist (γ.restr ht) (ξ.restr ht) _
  have hτ := (abs_delayTime_sub_delayTime_le x y hsc
    (fun _ hu _ hv ↦ γ.norm_pos_sub_le (hu.trans ht) (hv.trans ht))
    (fun _ hu _ hv ↦ ξ.norm_pos_sub_le (hu.trans ht) (hv.trans ht))).trans
    (div_le_div_of_nonneg_right (add_le_add le_rfl hpos) hcs.le)
  rw [mfPi_def, mfPi_def]
  calc
    ‖γ.vel (t - τ₁) - ξ.vel (t - τ₂)‖
        = ‖(γ.vel (t - τ₁) - ξ.vel (t - τ₁)) + (ξ.vel (t - τ₁) - ξ.vel (t - τ₂))‖ := by
          congr 1; abel
    _ ≤ ‖γ.vel (t - τ₁) - ξ.vel (t - τ₁)‖ + ‖ξ.vel (t - τ₁) - ξ.vel (t - τ₂)‖ := norm_add_le _ _
    _ ≤ dist (γ.restr ht).velMap (ξ.restr ht).velMap + 2 * s * |τ₁ - τ₂| :=
        add_le_add hvel₁ hvel₂
    _ ≤ dist (γ.restr ht).velMap (ξ.restr ht).velMap + (2 * s / (c - s)) *
          (dist (γ.restr ht).posMap (ξ.restr ht).posMap + ‖x - y‖) :=
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ (mul_nonneg zero_le_two hs0))).trans_eq
          (by ring)

private lemma dist_posMap_restr_le {s T t : ℝ} {d : ℕ} (ht : t ≤ T) (γ ξ : RepPathSpace s T d) :
    dist (γ.restr ht).posMap (ξ.restr ht).posMap ≤ dist γ.posMap ξ.posMap := by
  rw [RepPathSpace.dist_posMap_le_iff dist_nonneg]
  intro u hu
  rw [RepPathSpace.restr_pos ht γ hu, RepPathSpace.restr_pos ht ξ hu]
  exact RepPathSpace.norm_pos_sub_le_dist γ ξ u

private lemma dist_velMap_restr_le {s T t : ℝ} {d : ℕ} (ht : t ≤ T) (γ ξ : RepPathSpace s T d) :
    dist (γ.restr ht).velMap (ξ.restr ht).velMap ≤ dist γ.velMap ξ.velMap := by
  rw [RepPathSpace.dist_velMap_le_iff dist_nonneg]
  intro u hu
  rw [RepPathSpace.restr_vel ht γ hu, RepPathSpace.restr_vel ht ξ hu]
  exact RepPathSpace.norm_vel_sub_le_dist γ ξ u

/-- Global `(-∞, T]` stability estimate for `mfGamma`. -/
lemma norm_mfGamma_sub_le' {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x y : EuclideanSpace ℝ (Fin d)) (γ ξ : RepPathSpace s T d) :
    ‖mfGamma c t x γ - mfGamma c t y ξ‖ ≤
      (c / (c - s)) * (dist γ.posMap ξ.posMap + (s / c) * ‖x - y‖) := by
  have hcs : 0 < c - s := sub_pos.mpr hsc
  exact (norm_mfGamma_sub_le ht hsc x y γ ξ).trans (mul_le_mul_of_nonneg_left
    (add_le_add (dist_posMap_restr_le ht γ ξ) le_rfl)
    (div_nonneg (γ.nonneg_speed.trans_lt hsc).le hcs.le))

/-- Global `(-∞, T]` stability estimate for `mfPi`. -/
lemma norm_mfPi_sub_le' {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x y : EuclideanSpace ℝ (Fin d)) (γ ξ : RepPathSpace s T d) :
    ‖mfPi c t x γ - mfPi c t y ξ‖ ≤
      dist γ.velMap ξ.velMap + (2 * s / (c - s)) * (dist γ.posMap ξ.posMap + ‖x - y‖) := by
  have h2s : 0 ≤ 2 * s / (c - s) :=
    div_nonneg (mul_nonneg zero_le_two γ.nonneg_speed) (sub_pos.mpr hsc).le
  exact (norm_mfPi_sub_le ht hsc x y γ ξ).trans (add_le_add (dist_velMap_restr_le ht γ ξ)
    (mul_le_mul_of_nonneg_left (add_le_add (dist_posMap_restr_le ht γ ξ) le_rfl) h2s))

/-- For fixed `t ≤ T` and `x`, `γ ↦ mfGamma c t x γ` is globally Lipschitz on `RepPathSpace s T d`.
-/
lemma lipschitzWith_mfGamma {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (c / (c - s)).toNNReal (mfGamma (s := s) (T := T) (d := d) c t x) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    have hnn : 0 ≤ c / (c - s) :=
      div_nonneg (γ.nonneg_speed.trans_lt hsc).le (sub_pos.mpr hsc).le
    rw [dist_eq_norm, Real.coe_toNNReal _ hnn, RepPathSpace.dist_eq]
    have h := norm_mfGamma_sub_le' ht hsc x x γ ξ
    simp only [sub_self, norm_zero, mul_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) hnn)

/-- For fixed `t ≤ T` and `x`, `γ ↦ mfPi c t x γ` is globally Lipschitz on `RepPathSpace s T d`. -/
lemma lipschitzWith_mfPi {s T c t : ℝ} {d : ℕ} (ht : t ≤ T) (hsc : s < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (max 1 (2 * s / (c - s))).toNNReal
      (mfPi (s := s) (T := T) (d := d) c t x) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [dist_eq_norm, Real.coe_toNNReal _ (zero_le_one.trans (le_max_left _ _)),
      RepPathSpace.dist_eq]
    have h := norm_mfPi_sub_le' ht hsc x x γ ξ
    simp only [sub_self, norm_zero, add_zero] at h
    refine h.trans ((add_le_add (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)).trans_eq (by ring))

/-- Continuity of the mean-field force integrand in the trajectory variable `γ`. -/
lemma continuous_mfIntegrand {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (ht : t ≤ T) (hsc : s < c)
    (x v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun γ : RepPathSpace s T d ↦
      ψ ‖mfGamma c t x γ - x‖ • (mfPi c t x γ - v)) :=
  (hψ.continuous_comp_norm.comp
    ((lipschitzWith_mfGamma ht hsc x).continuous.sub continuous_const)).smul
    ((lipschitzWith_mfPi ht hsc x).continuous.sub continuous_const)

private lemma norm_mfIntegrand_le {ψ : ℝ → ℝ} {Lψ s T : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (c t : ℝ) (x v : EuclideanSpace ℝ (Fin d))
    (γ : RepPathSpace s T d) :
    ‖ψ ‖mfGamma c t x γ - x‖ • (mfPi c t x γ - v)‖ ≤ s + ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
  calc
    ψ ‖mfGamma c t x γ - x‖ * ‖mfPi c t x γ - v‖
        ≤ 1 * ‖mfPi c t x γ - v‖ :=
          mul_le_mul_of_nonneg_right (hψ.le_one (norm_nonneg _)) (norm_nonneg _)
    _ = ‖mfPi c t x γ - v‖ := one_mul _
    _ ≤ ‖mfPi c t x γ‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ s + ‖v‖ := add_le_add (norm_mfPi_le c t x γ) le_rfl

/-- Bochner integrability of the mean-field force integrand against any `ρ : WT s T d`. -/
lemma integrable_mfIntegrand {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (ht : t ≤ T) (hsc : s < c) (ρ : WT s T d)
    (x v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun γ : RepPathSpace s T d ↦
      ψ ‖mfGamma c t x γ - x‖ • (mfPi c t x γ - v)) ρ.toMeasure :=
  Integrable.of_bound (continuous_mfIntegrand hψ ht hsc x v).aestronglyMeasurable (s + ‖v‖)
    (.of_forall fun γ ↦ norm_mfIntegrand_le hψ c t x v γ)

/-- Universal force growth bound `‖F_t[\rho](x, v)‖ ≤ s + ‖v‖`. -/
lemma norm_mfForce_le {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (ρ : WT s T d) (x v : EuclideanSpace ℝ (Fin d)) :
    ‖mfForce ψ c t ρ x v‖ ≤ s + ‖v‖ := by
  rw [mfForce_def]
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ := ρ.toMeasure)
    (.of_forall fun γ ↦ norm_mfIntegrand_le hψ c t x v γ)

/-- Locality of the mean-field force operator: `F_t[\rho](x, v)` depends on `ρ` only through its
time restriction to `(-∞, t]`. -/
theorem mfForce_restrPush {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (ht : t ≤ T) (hsc : s < c) (ρ : WT s T d)
    (x v : EuclideanSpace ℝ (Fin d)) :
    mfForce ψ c t (WT.restrPush ht ρ) x v = mfForce ψ c t ρ x v := by
  rw [mfForce_def, mfForce_def]
  have hmap : (WT.restrPush ht ρ).toMeasure = ρ.toMeasure.map (RepPathSpace.restr ht) :=
    WT.toMeasure_map (RepPathSpace.restr ht) (RepPathSpace.measurable_restr ht)
      (RepPathSpace.lipschitzWith_restr ht) ρ
  rw [hmap, integral_map (RepPathSpace.measurable_restr ht).aemeasurable
    (continuous_mfIntegrand hψ le_rfl hsc x v).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun γ ↦ ?_)
  dsimp only; rw [mfGamma_restr ht hsc, mfPi_restr ht hsc]

private lemma norm_mfIntegrand_sub_le {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (ht : t ≤ T) (hsc : s < c)
    (x y v w : EuclideanSpace ℝ (Fin d)) (γ ξ : RepPathSpace s T d) :
    ‖ψ ‖mfGamma c t x γ - x‖ • (mfPi c t x γ - v) -
        ψ ‖mfGamma c t y ξ - y‖ • (mfPi c t y ξ - w)‖ ≤
      (Lψ * (c / (c - s)) * (s + ‖v‖) + 2 * s / (c - s)) *
        (dist (γ.restr ht).posMap (ξ.restr ht).posMap + ‖x - y‖) +
      dist (γ.restr ht).velMap (ξ.restr ht).velMap + ‖v - w‖ := by
  have hs0 : 0 ≤ s := γ.nonneg_speed; have hc0 : 0 < c := hs0.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc; have hL : 0 ≤ Lψ := hψ.nonneg_lip
  let a₁ := ψ ‖mfGamma c t x γ - x‖; let a₂ := ψ ‖mfGamma c t y ξ - y‖
  let b₁ := mfPi c t x γ - v; let b₂ := mfPi c t y ξ - w
  have hdiv : c / (c - s) * (s / c) + 1 = c / (c - s) := by field_simp [hc0.ne', hcs.ne']; ring
  have hgam : ‖(mfGamma c t x γ - x) - (mfGamma c t y ξ - y)‖ ≤
      (c / (c - s)) * (dist (γ.restr ht).posMap (ξ.restr ht).posMap + ‖x - y‖) := by
    calc
      ‖(mfGamma c t x γ - x) - (mfGamma c t y ξ - y)‖
          = ‖(mfGamma c t x γ - mfGamma c t y ξ) - (x - y)‖ := by congr 1; abel
      _ ≤ ‖mfGamma c t x γ - mfGamma c t y ξ‖ + ‖x - y‖ := norm_sub_le _ _
      _ ≤ (c / (c - s)) * (dist (γ.restr ht).posMap (ξ.restr ht).posMap + (s / c) * ‖x - y‖) +
            ‖x - y‖ := add_le_add (norm_mfGamma_sub_le ht hsc x y γ ξ) le_rfl
      _ = _ := by linear_combination ‖x - y‖ * hdiv
  have hda : |a₁ - a₂| ≤
      Lψ * (c / (c - s)) * (dist (γ.restr ht).posMap (ξ.restr ht).posMap + ‖x - y‖) :=
    (hψ.abs_sub_norm_le _ _).trans
      ((mul_le_mul_of_nonneg_left hgam hψ.nonneg_lip).trans_eq (by ring))
  have hb₁ : ‖b₁‖ ≤ s + ‖v‖ := (norm_sub_le _ _).trans (add_le_add (norm_mfPi_le _ _ _ _) le_rfl)
  have hdb : ‖b₁ - b₂‖ ≤ dist (γ.restr ht).velMap (ξ.restr ht).velMap +
      (2 * s / (c - s)) * (dist (γ.restr ht).posMap (ξ.restr ht).posMap + ‖x - y‖) + ‖v - w‖ := by
    calc
      ‖(mfPi c t x γ - v) - (mfPi c t y ξ - w)‖
          = ‖(mfPi c t x γ - mfPi c t y ξ) - (v - w)‖ := by congr 1; abel
      _ ≤ ‖mfPi c t x γ - mfPi c t y ξ‖ + ‖v - w‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_mfPi_sub_le ht hsc x y γ ξ) le_rfl
  calc
    ‖a₁ • b₁ - a₂ • b₂‖ = ‖(a₁ - a₂) • b₁ + a₂ • (b₁ - b₂)‖ := by congr 1; module
    _ ≤ ‖(a₁ - a₂) • b₁‖ + ‖a₂ • (b₁ - b₂)‖ := norm_add_le _ _
    _ = |a₁ - a₂| * ‖b₁‖ + a₂ * ‖b₁ - b₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
    _ ≤ (Lψ * (c / (c - s)) * (dist (γ.restr ht).posMap (ξ.restr ht).posMap + ‖x - y‖)) *
          (s + ‖v‖) + 1 * (dist (γ.restr ht).velMap (ξ.restr ht).velMap +
          (2 * s / (c - s)) * (dist (γ.restr ht).posMap (ξ.restr ht).posMap + ‖x - y‖) +
          ‖v - w‖) :=
        add_le_add (mul_le_mul hda hb₁ (norm_nonneg _) (by positivity))
          (mul_le_mul (hψ.le_one (norm_nonneg _)) hdb (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Spatial and velocity Lipschitz bound for `mfForce ψ c t ρ`, uniform in `t ≤ T` and `ρ`. -/
theorem norm_mfForce_sub_space_le {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (ht : t ≤ T) (hsc : s < c) (ρ : WT s T d)
    (x y v w : EuclideanSpace ℝ (Fin d)) :
    ‖mfForce ψ c t ρ x v - mfForce ψ c t ρ y w‖ ≤
      (Lψ * (c / (c - s)) * (s + ‖v‖) + 2 * s / (c - s)) * ‖x - y‖ + ‖v - w‖ := by
  rw [mfForce_def, mfForce_def,
    ← integral_sub (integrable_mfIntegrand hψ ht hsc ρ x v)
      (integrable_mfIntegrand hψ ht hsc ρ y w)]
  have hle : ∀ γ : RepPathSpace s T d,
      ‖ψ ‖mfGamma c t x γ - x‖ • (mfPi c t x γ - v) -
          ψ ‖mfGamma c t y γ - y‖ • (mfPi c t y γ - w)‖ ≤
        (Lψ * (c / (c - s)) * (s + ‖v‖) + 2 * s / (c - s)) * ‖x - y‖ + ‖v - w‖ := fun γ ↦ by
    simpa only [dist_self, zero_add, add_zero] using norm_mfIntegrand_sub_le hψ ht hsc x y v w γ γ
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ := ρ.toMeasure) (.of_forall hle)

private lemma continuousOn_delayTime_pair {s T c : ℝ} {d : ℕ} (hsc : s < c)
    (γ : RepPathSpace s T d) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ delayTime c γ.pos p.2 p.1)
      (Iic T ×ˢ univ) := by
  have hs0 : 0 ≤ s := γ.nonneg_speed
  have hcs : 0 < c - s := sub_pos.mpr hsc
  refine LipschitzOnWith.continuousOn (K := ((1 + s) / (c - s)).toNNReal)
    (LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_)
  rw [Real.coe_toNNReal _ (div_nonneg (by linarith) hcs.le), Real.dist_eq, div_mul_eq_mul_div]
  refine (abs_delayTime_sub_delayTime_same_le p₁.2 p₂.2 hp₁.1 hp₂.1 hsc
    (fun _ hu _ hv ↦ γ.norm_pos_sub_le hu hv)).trans (div_le_div_of_nonneg_right ?_ hcs.le)
  have h1 : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := (Real.dist_eq p₁.1 p₂.1).symm ▸ le_max_left _ _
  have h2 : ‖p₁.2 - p₂.2‖ ≤ dist p₁ p₂ := (dist_eq_norm p₁.2 p₂.2).symm ▸ le_max_right _ _
  nlinarith

private lemma continuousOn_mfIntegrand_param {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (γ : RepPathSpace s T d) :
    ContinuousOn
      (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ψ ‖mfGamma c p.1 p.2.1 γ - p.2.1‖ • (mfPi c p.1 p.2.1 γ - p.2.2))
      (Iic T ×ˢ univ) := by
  let P := ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  let proj : P → ℝ × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1, p.2.1)
  have hproj : Continuous proj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hτ_cont : ContinuousOn (fun p : P ↦ delayTime c γ.pos p.2.1 p.1) (Iic T ×ˢ univ) :=
    (continuousOn_delayTime_pair hsc γ).comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      delayTime c γ.pos p.2 p.1) (f := proj) hproj.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have htime : ContinuousOn (fun p : P ↦ p.1 - delayTime c γ.pos p.2.1 p.1) (Iic T ×ˢ univ) :=
    continuous_fst.continuousOn.sub hτ_cont
  have hgam : ContinuousOn (fun p : P ↦ mfGamma c p.1 p.2.1 γ) (Iic T ×ˢ univ) := by
    simp only [mfGamma_def]; exact γ.continuous_pos.comp_continuousOn htime
  have hpi : ContinuousOn (fun p : P ↦ mfPi c p.1 p.2.1 γ) (Iic T ×ˢ univ) := by
    simp only [mfPi_def]; exact γ.continuous_vel.comp_continuousOn htime
  have hx : ContinuousOn (fun p : P ↦ p.2.1) (Iic T ×ˢ univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hv : ContinuousOn (fun p : P ↦ p.2.2) (Iic T ×ˢ univ) :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hpsi : ContinuousOn (fun p : P ↦ ψ ‖mfGamma c p.1 p.2.1 γ - p.2.1‖) (Iic T ×ˢ univ) :=
    hψ.continuous_comp_norm.comp_continuousOn (hgam.sub hx)
  exact hpsi.smul (hpi.sub hv)

/-- Joint continuity of `(t, (x, v)) ↦ F_t[\rho](x, v)` on `(-∞, T] × (ℝ^d × ℝ^d)`. -/
theorem continuousOn_mfForce {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (ρ : WT s T d) :
    ContinuousOn
      (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        mfForce ψ c p.1 ρ p.2.1 p.2.2)
      (Iic T ×ˢ univ) := by
  intro p₀ hp₀
  let S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    Iic T ×ˢ (univ ×ˢ closedBall p₀.2.2 1)
  have hS_cont : ContinuousOn
      (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        mfForce ψ c p.1 ρ p.2.1 p.2.2) S := by
    refine continuousOn_of_dominated (bound := fun _ ↦ s + (‖p₀.2.2‖ + 1))
      (fun p hp ↦ (continuous_mfIntegrand hψ hp.1 hsc p.2.1 p.2.2).aestronglyMeasurable)
      (fun p hp ↦ .of_forall fun γ ↦ (norm_mfIntegrand_le hψ c p.1 p.2.1 p.2.2 γ).trans ?_)
      (integrable_const _) (.of_forall fun γ ↦
        (continuousOn_mfIntegrand_param hψ hsc γ).mono fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    have hdist : ‖p.2.2‖ ≤ ‖p₀.2.2‖ + 1 := calc
      ‖p.2.2‖ = ‖p₀.2.2 + (p.2.2 - p₀.2.2)‖ := by congr 1; abel
      _ ≤ ‖p₀.2.2‖ + ‖p.2.2 - p₀.2.2‖ := norm_add_le _ _
      _ ≤ ‖p₀.2.2‖ + 1 := add_le_add le_rfl (mem_closedBall_iff_norm.mp hp.2.2)
    exact add_le_add le_rfl hdist
  have hS_mem : S ∈ 𝓝[Iic T ×ˢ univ] p₀ := by
    rw [mem_nhdsWithin]
    refine ⟨univ ×ˢ (univ ×ˢ ball p₀.2.2 1),
      isOpen_univ.prod (isOpen_univ.prod isOpen_ball),
      ⟨mem_univ _, mem_univ _, mem_ball_self zero_lt_one⟩,
      fun q ⟨hq1, hq2⟩ ↦ ⟨hq2.1, ⟨mem_univ _, ball_subset_closedBall hq1.2.2⟩⟩⟩
  exact (hS_cont p₀ ⟨hp₀.1, mem_univ _, mem_closedBall_self zero_le_one⟩).mono_of_mem_nhdsWithin
    hS_mem

private lemma integrable_dist_of_isCoupling {s t : ℝ} {d : ℕ} {ρ ν : WT s t d}
    {π : Measure (RepPathSpace s t d × RepPathSpace s t d)}
    (hπ : TauCeti.IsCoupling π ρ.toMeasure ν.toMeasure) :
    Integrable (fun z : RepPathSpace s t d × RepPathSpace s t d ↦ dist z.1 z.2) π := by
  obtain ⟨γ₀⟩ : Nonempty (RepPathSpace s t d) := Measure.nonempty_of_neZero ρ.toMeasure
  have hi1 : Integrable (fun γ : RepPathSpace s t d ↦ dist γ γ₀) ρ.toMeasure :=
    ρ.hasFiniteMoment.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := 1)
      fun a b ↦ by rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_dist_sub_le a b γ₀)
  have hi2 : Integrable (fun γ : RepPathSpace s t d ↦ dist γ₀ γ) ν.toMeasure :=
    ν.hasFiniteMoment.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := 1)
      fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm γ₀ a, dist_comm γ₀ b]
        exact abs_dist_sub_le a b γ₀)
  refine ((hπ.integrable_comp_fst hi1).add (hπ.integrable_comp_snd hi2)).mono'
    (measurable_dist_repPathSpace s t d).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact dist_triangle z.1 γ₀ z.2

/-- Coupling estimate for `F_t[\rho](x, v) - F_t[\nu](y, w)` at `t ≤ T` in terms of `‖x - y‖`,
`‖v - w‖`, and `∫ z, dist z.1 z.2 ∂π` for any coupling `π` of `WT.restrPush ht ρ` and
`WT.restrPush ht ν`. -/
theorem norm_mfForce_sub_coupling_le {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (ht : t ≤ T) (hsc : s < c) (ρ ν : WT s T d)
    {π : Measure (RepPathSpace s t d × RepPathSpace s t d)}
    (hπ : TauCeti.IsCoupling π (WT.restrPush ht ρ).toMeasure (WT.restrPush ht ν).toMeasure)
    (x y v w : EuclideanSpace ℝ (Fin d)) :
    ‖mfForce ψ c t ρ x v - mfForce ψ c t ν y w‖ ≤
      (Lψ * (c / (c - s)) * (s + ‖v‖) + 2 * s / (c - s)) * ‖x - y‖ + ‖v - w‖ +
        max (Lψ * (c / (c - s)) * (s + ‖v‖) + 2 * s / (c - s)) 1 *
          ∫ z, dist z.1 z.2 ∂π := by
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let ρt := WT.restrPush ht ρ
  let νt := WT.restrPush ht ν
  let Φ₁ : RepPathSpace s t d → EuclideanSpace ℝ (Fin d) :=
    fun γ ↦ ψ ‖mfGamma c t x γ - x‖ • (mfPi c t x γ - v)
  let Φ₂ : RepPathSpace s t d → EuclideanSpace ℝ (Fin d) :=
    fun ξ ↦ ψ ‖mfGamma c t y ξ - y‖ • (mfPi c t y ξ - w)
  have hfst : mfForce ψ c t ρ x v = ∫ z, Φ₁ z.1 ∂π := by
    rw [← mfForce_restrPush hψ ht hsc ρ x v, mfForce_def,
      ← hπ.integral_comp_fst (continuous_mfIntegrand hψ le_rfl hsc x v).aestronglyMeasurable]
  have hsnd : mfForce ψ c t ν y w = ∫ z, Φ₂ z.2 ∂π := by
    rw [← mfForce_restrPush hψ ht hsc ν y w, mfForce_def,
      ← hπ.integral_comp_snd (continuous_mfIntegrand hψ le_rfl hsc y w).aestronglyMeasurable]
  rw [hfst, hsnd, ← integral_sub
    (hπ.integrable_comp_fst (integrable_mfIntegrand hψ le_rfl hsc ρt x v))
    (hπ.integrable_comp_snd (integrable_mfIntegrand hψ le_rfl hsc νt y w))]
  let A : ℝ := Lψ * (c / (c - s)) * (s + ‖v‖) + 2 * s / (c - s)
  let C : ℝ := A * ‖x - y‖ + ‖v - w‖
  have hint_dist : Integrable (fun z : RepPathSpace s t d × RepPathSpace s t d ↦ dist z.1 z.2) π :=
    integrable_dist_of_isCoupling hπ
  have hbound : ∀ z : RepPathSpace s t d × RepPathSpace s t d,
      ‖Φ₁ z.1 - Φ₂ z.2‖ ≤ C + max A 1 * dist z.1 z.2 := fun z ↦ by
    have hpt := norm_mfIntegrand_sub_le hψ le_rfl hsc x y v w z.1 z.2
    simp only [RepPathSpace.restr_refl] at hpt
    refine hpt.trans ?_
    have hmax : A * dist z.1.posMap z.2.posMap + dist z.1.velMap z.2.velMap ≤
        max A 1 * dist z.1 z.2 := by
      rw [RepPathSpace.dist_eq]
      exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
        (le_mul_of_one_le_left dist_nonneg (le_max_right _ _))).trans_eq (by ring)
    linarith
  calc
    ‖∫ z, (Φ₁ z.1 - Φ₂ z.2) ∂π‖ ≤ ∫ z, (C + max A 1 * dist z.1 z.2) ∂π :=
      (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) ((integrable_const C).add (hint_dist.const_mul _))
        (.of_forall hbound))
    _ = C + max A 1 * ∫ z, dist z.1 z.2 ∂π := by
        rw [integral_add (integrable_const C) (hint_dist.const_mul _), integral_const,
          integral_const_mul]; simp

/-- 1-Wasserstein stability bound for `mfForce` using
`dist (WT.restrPush ht ρ) (WT.restrPush ht ν)`. -/
theorem norm_mfForce_sub_dist_le {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (ht : t ≤ T) (hsc : s < c) (ρ ν : WT s T d)
    (x y v w : EuclideanSpace ℝ (Fin d)) :
    ‖mfForce ψ c t ρ x v - mfForce ψ c t ν y w‖ ≤
      (Lψ * (c / (c - s)) * (s + ‖v‖) + 2 * s / (c - s)) * ‖x - y‖ + ‖v - w‖ +
        max (Lψ * (c / (c - s)) * (s + ‖v‖) + 2 * s / (c - s)) 1 *
          dist (WT.restrPush ht ρ) (WT.restrPush ht ν) := by
  obtain ⟨π, hπ⟩ := WT.exists_isOptimalCoupling (WT.restrPush ht ρ) (WT.restrPush ht ν)
  have h := norm_mfForce_sub_coupling_le hψ ht hsc ρ ν hπ.toIsCoupling x y v w
  rwa [← WT.dist_eq_integral_optimal hπ] at h

end StabilityAndRegularity

section CharacteristicFlow

/-- Predicate characterizing solutions `γ : RepPathSpace s T d` of the mean-field characteristic
system `\eqref{eq:MF1}`–`\eqref{eq:MF2}` with initial history `γ₀ : RepPathSpace s 0 d`. -/
def IsMeanFieldChar {s T : ℝ} {d : ℕ} (ψ : ℝ → ℝ) (c : ℝ) (hT : 0 ≤ T)
    (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) (γ : RepPathSpace s T d) : Prop :=
  γ.initRestr hT = γ₀ ∧
    ∀ t ∈ Icc 0 T,
      γ.vel t = γ₀.vel 0 + ∫ u in (0 : ℝ)..t, mfForce ψ c u ρ (γ.pos u) (γ.vel u)

lemma isMeanFieldChar_def {s T : ℝ} {d : ℕ} (ψ : ℝ → ℝ) (c : ℝ) (hT : 0 ≤ T)
    (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) (γ : RepPathSpace s T d) :
    IsMeanFieldChar ψ c hT ρ γ₀ γ =
      (γ.initRestr hT = γ₀ ∧
        ∀ t ∈ Icc 0 T,
          γ.vel t = γ₀.vel 0 + ∫ u in (0 : ℝ)..t, mfForce ψ c u ρ (γ.pos u) (γ.vel u)) := by
  rfl

@[grind =]
lemma isMeanFieldChar_iff {s T : ℝ} {d : ℕ} (ψ : ℝ → ℝ) (c : ℝ) (hT : 0 ≤ T)
    (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) (γ : RepPathSpace s T d) :
    IsMeanFieldChar ψ c hT ρ γ₀ γ ↔
      γ.initRestr hT = γ₀ ∧
        ∀ t ∈ Icc 0 T,
          γ.vel t = γ₀.vel 0 + ∫ u in (0 : ℝ)..t, mfForce ψ c u ρ (γ.pos u) (γ.vel u) :=
  Iff.rfl

lemma IsMeanFieldChar.initRestr_eq {s T : ℝ} {d : ℕ} {ψ : ℝ → ℝ} {c : ℝ} {hT : 0 ≤ T}
    {ρ : WT s T d} {γ₀ : RepPathSpace s 0 d} {γ : RepPathSpace s T d}
    (hγ : IsMeanFieldChar ψ c hT ρ γ₀ γ) : γ.initRestr hT = γ₀ :=
  hγ.1

lemma IsMeanFieldChar.vel_eq {s T : ℝ} {d : ℕ} {ψ : ℝ → ℝ} {c : ℝ} {hT : 0 ≤ T}
    {ρ : WT s T d} {γ₀ : RepPathSpace s 0 d} {γ : RepPathSpace s T d}
    (hγ : IsMeanFieldChar ψ c hT ρ γ₀ γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ.vel t = γ₀.vel 0 + ∫ u in (0 : ℝ)..t, mfForce ψ c u ρ (γ.pos u) (γ.vel u) :=
  hγ.2 t ht

lemma IsMeanFieldChar.pos_eq {s T : ℝ} {d : ℕ} {ψ : ℝ → ℝ} {c : ℝ} {hT : 0 ≤ T}
    {ρ : WT s T d} {γ₀ : RepPathSpace s 0 d} {γ : RepPathSpace s T d}
    (hγ : IsMeanFieldChar ψ c hT ρ γ₀ γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ.pos t = γ₀.pos 0 + ∫ u in (0 : ℝ)..t, γ.vel u := by
  have h0 : γ.pos 0 = γ₀.pos 0 := by
    rw [← RepPathSpace.initRestr_pos hT γ le_rfl, hγ.initRestr_eq]
  have hsub := γ.pos_sub_eq_integral hT ht.2
  rw [h0] at hsub; rw [← hsub]; abel

private lemma continuousOn_mfForce_along {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (ρ : WT s T d)
    (γ : RepPathSpace s T d) :
    ContinuousOn (fun t ↦ mfForce ψ c t ρ (γ.pos t) (γ.vel t)) (Icc 0 T) := by
  let F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun p ↦ mfForce ψ c p.1 ρ p.2.1 p.2.2
  let g : ℝ → ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ (t, (γ.pos t, γ.vel t))
  have hg : Continuous g := continuous_id.prodMk (γ.continuous_pos.prodMk γ.continuous_vel)
  exact (continuousOn_mfForce hψ hsc ρ).comp (g := F) (f := g) hg.continuousOn
    fun _ ht ↦ ⟨ht.2, mem_univ _⟩

/-- Differential equivalence of `IsMeanFieldChar` on `[0, T]`. -/
theorem isMeanFieldChar_iff_hasDerivWithinAt {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) (γ : RepPathSpace s T d) :
    IsMeanFieldChar ψ c hT ρ γ₀ γ ↔
      γ.initRestr hT = γ₀ ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt γ.vel (mfForce ψ c t ρ (γ.pos t) (γ.vel t)) (Icc 0 T) t := by
  have hg_cont := continuousOn_mfForce_along hψ hsc ρ γ
  constructor
  · intro hγ
    refine ⟨hγ.1, fun t ht ↦ ?_⟩
    have hint : IntervalIntegrable (fun u ↦ mfForce ψ c u ρ (γ.pos u) (γ.vel u)) volume 0 t :=
      (hg_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hfact : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hmeas : StronglyMeasurableAtFilter
        (fun u ↦ mfForce ψ c u ρ (γ.pos u) (γ.vel u)) (𝓝[Icc 0 T] t) :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T)
      hint hmeas (hg_cont t ht)).const_add (γ₀.vel 0)).congr (fun u hu ↦ hγ.2 u hu) (hγ.2 t ht)
  · rintro ⟨hinit, hder⟩
    refine ⟨hinit, fun t ht ↦ ?_⟩
    have hv0 : γ.vel 0 = γ₀.vel 0 := by rw [← RepPathSpace.initRestr_vel hT γ le_rfl, hinit]
    have hint : IntervalIntegrable (fun u ↦ mfForce ψ c u ρ (γ.pos u) (γ.vel u)) volume 0 t :=
      (hg_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (γ.continuousOn_vel.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht.2)))
      (fun u hu ↦ ((hder u ⟨hu.1.le, hu.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))).hasDerivWithinAt) hint
    rw [← hv0, hftc]; abel

/-- Explicit Lipschitz constant `L_Z^T ≥ 1` of the characteristic map `Z[ρ]`. -/
noncomputable def charLipConst (c s T Lψ : ℝ) : ℝ :=
  let A : ℝ := 2 * s / (c - s) * (c * Lψ + 1)
  1 + (1 + T) * (max 1 (A * T) * Real.exp (A * T ^ 2 + T))

lemma charLipConst_def (c s T Lψ : ℝ) :
    charLipConst c s T Lψ =
      let A : ℝ := 2 * s / (c - s) * (c * Lψ + 1)
      1 + (1 + T) * (max 1 (A * T) * Real.exp (A * T ^ 2 + T)) := by
  rfl

/-- Lower bound `1 ≤ charLipConst c s T Lψ` for `T ≥ 0`. -/
lemma one_le_charLipConst {c s T Lψ : ℝ} (hT : 0 ≤ T) : 1 ≤ charLipConst c s T Lψ := by
  rw [charLipConst_def]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith)
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le))

/-- Nonnegativity of `charLipConst c s T Lψ` for `T ≥ 0`. -/
lemma charLipConst_nonneg {c s T Lψ : ℝ} (hT : 0 ≤ T) : 0 ≤ charLipConst c s T Lψ :=
  zero_le_one.trans (one_le_charLipConst hT)

private lemma vel_sub_norm_le_of_isMeanFieldChar {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) {η₀ ξ₀ : RepPathSpace s 0 d} {η ξ : RepPathSpace s T d}
    (hη : IsMeanFieldChar ψ c hT ρ η₀ η) (hξ : IsMeanFieldChar ψ c hT ρ ξ₀ ξ) :
    ∀ t ∈ Icc 0 T, ‖η.vel t - ξ.vel t‖ ≤
      max 1 (2 * s / (c - s) * (c * Lψ + 1) * T) *
        Real.exp (2 * s / (c - s) * (c * Lψ + 1) * T ^ 2 + T) * dist η₀ ξ₀ := by
  have hs0 : 0 ≤ s := η.nonneg_speed
  have hc0 : 0 < c := hs0.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc
  have hL : 0 ≤ Lψ := hψ.nonneg_lip
  let A : ℝ := 2 * s / (c - s) * (c * Lψ + 1)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg (mul_nonneg zero_le_two hs0) hcs.le) (by nlinarith)
  let φ : ℝ → ℝ := fun t ↦ ‖η.vel t - ξ.vel t‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (η.continuous_vel.sub ξ.continuous_vel).norm.continuousOn
  have hpos_int : ∀ u ∈ Icc 0 T,
      ‖η.pos u - ξ.pos u‖ ≤ ‖η₀.pos 0 - ξ₀.pos 0‖ + ∫ r in (0 : ℝ)..u, φ r := fun u hu ↦ by
    rw [show η.pos u - ξ.pos u = (η₀.pos 0 - ξ₀.pos 0) + ∫ r in (0 : ℝ)..u, (η.vel r - ξ.vel r)
      by rw [hη.pos_eq hu, hξ.pos_eq hu, add_sub_add_comm,
        ← intervalIntegral.integral_sub (η.continuous_vel.intervalIntegrable 0 u)
          (ξ.continuous_vel.intervalIntegrable 0 u)]]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hu.1))
  let δ₀ : ℝ := ‖η₀.vel 0 - ξ₀.vel 0‖ + A * T * ‖η₀.pos 0 - ξ₀.pos 0‖
  have hgron_hyp : ∀ t ∈ Icc 0 T, φ t ≤ δ₀ + (A * T + 1) * ∫ r in (0 : ℝ)..t, φ r := by
    intro t ht
    have hF1 : IntervalIntegrable (fun u ↦ mfForce ψ c u ρ (η.pos u) (η.vel u)) volume 0 t :=
      ((continuousOn_mfForce_along hψ hsc ρ η).mono
        (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hF2 : IntervalIntegrable (fun u ↦ mfForce ψ c u ρ (ξ.pos u) (ξ.vel u)) volume 0 t :=
      ((continuousOn_mfForce_along hψ hsc ρ ξ).mono
        (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hφ_int : IntervalIntegrable φ volume 0 t :=
      (hφ_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hbound1 : φ t ≤ ‖η₀.vel 0 - ξ₀.vel 0‖ + ∫ u in (0 : ℝ)..t,
        ‖mfForce ψ c u ρ (η.pos u) (η.vel u) - mfForce ψ c u ρ (ξ.pos u) (ξ.vel u)‖ := by
      change ‖η.vel t - ξ.vel t‖ ≤ _
      rw [hη.vel_eq ht, hξ.vel_eq ht, add_sub_add_comm, ← intervalIntegral.integral_sub hF1 hF2]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
    have hbound2 : ∫ u in (0 : ℝ)..t,
          ‖mfForce ψ c u ρ (η.pos u) (η.vel u) - mfForce ψ c u ρ (ξ.pos u) (ξ.vel u)‖ ≤
        ∫ u in (0 : ℝ)..t, (A * (‖η₀.pos 0 - ξ₀.pos 0‖ + ∫ r in (0 : ℝ)..t, φ r) + φ u) := by
      refine intervalIntegral.integral_mono_on ht.1 (hF1.sub hF2).norm
        (intervalIntegrable_const.add hφ_int) fun u hu ↦ ?_
      have hsp := norm_mfForce_sub_space_le hψ (hu.2.trans ht.2) hsc ρ
        (η.pos u) (ξ.pos u) (η.vel u) (ξ.vel u)
      have hcoeff : Lψ * (c / (c - s)) * (s + ‖η.vel u‖) + 2 * s / (c - s) ≤ A := by
        have hmul : Lψ * (c / (c - s)) * (s + ‖η.vel u‖) ≤ Lψ * (c / (c - s)) * (s + s) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (η.norm_vel_le u))
            (mul_nonneg hL (div_nonneg hc0.le hcs.le))
        exact (add_le_add hmul le_rfl).trans_eq (by dsimp only [A]; field_simp [hcs.ne']; ring)
      have hpu := (hpos_int u ⟨hu.1, hu.2.trans ht.2⟩).trans (add_le_add le_rfl
        (intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
          (.of_forall fun _ ↦ norm_nonneg _) hφ_int))
      exact hsp.trans (add_le_add ((mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hpu hA)) le_rfl)
    have hconst_int : ∫ u in (0 : ℝ)..t,
          (A * (‖η₀.pos 0 - ξ₀.pos 0‖ + ∫ r in (0 : ℝ)..t, φ r) + φ u) =
        t * (A * (‖η₀.pos 0 - ξ₀.pos 0‖ + ∫ r in (0 : ℝ)..t, φ r)) + ∫ u in (0 : ℝ)..t, φ u := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hφ_int,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hAT : t * (A * (‖η₀.pos 0 - ξ₀.pos 0‖ + ∫ r in (0 : ℝ)..t, φ r)) ≤
        T * (A * (‖η₀.pos 0 - ξ₀.pos 0‖ + ∫ r in (0 : ℝ)..t, φ r)) :=
      mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hA (add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _)))
    calc
      φ t ≤ ‖η₀.vel 0 - ξ₀.vel 0‖ +
            (t * (A * (‖η₀.pos 0 - ξ₀.pos 0‖ + ∫ r in (0 : ℝ)..t, φ r)) +
              ∫ u in (0 : ℝ)..t, φ u) :=
          hbound1.trans (add_le_add le_rfl (hbound2.trans_eq hconst_int))
      _ ≤ ‖η₀.vel 0 - ξ₀.vel 0‖ +
            (T * (A * (‖η₀.pos 0 - ξ₀.pos 0‖ + ∫ r in (0 : ℝ)..t, φ r)) +
              ∫ u in (0 : ℝ)..t, φ u) := add_le_add le_rfl (add_le_add hAT le_rfl)
      _ = δ₀ + (A * T + 1) * ∫ r in (0 : ℝ)..t, φ r := by dsimp only [δ₀]; ring
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity) hgron_hyp
  have hδ₀_le : δ₀ ≤ max 1 (A * T) * dist η₀ ξ₀ := by
    rw [RepPathSpace.dist_eq]
    calc
      ‖η₀.vel 0 - ξ₀.vel 0‖ + A * T * ‖η₀.pos 0 - ξ₀.pos 0‖
          ≤ dist η₀.velMap ξ₀.velMap + A * T * dist η₀.posMap ξ₀.posMap :=
            add_le_add (RepPathSpace.norm_vel_sub_le_dist η₀ ξ₀ 0)
              (mul_le_mul_of_nonneg_left (RepPathSpace.norm_pos_sub_le_dist η₀ ξ₀ 0)
                (by positivity))
      _ ≤ max 1 (A * T) * dist η₀.velMap ξ₀.velMap + max 1 (A * T) * dist η₀.posMap ξ₀.posMap :=
          add_le_add (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
      _ = max 1 (A * T) * (dist η₀.posMap ξ₀.posMap + dist η₀.velMap ξ₀.velMap) := by ring
  intro t ht
  have hexp : Real.exp ((A * T + 1) * (t - 0)) ≤ Real.exp (A * T ^ 2 + T) := by
    refine Real.exp_le_exp.mpr ?_
    rw [sub_zero, show A * T ^ 2 + T = (A * T + 1) * T by ring]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  refine (hgron t ht).trans ((mul_le_mul hδ₀_le hexp (Real.exp_pos _).le
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) dist_nonneg)).trans_eq ?_)
  dsimp only [A]; ring

/-- Shared Grönwall stability estimate for any two characteristic solutions with the same `ρ`. -/
theorem dist_le_charLipConst_of_isMeanFieldChar {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) {η₀ ξ₀ : RepPathSpace s 0 d} {η ξ : RepPathSpace s T d}
    (hη : IsMeanFieldChar ψ c hT ρ η₀ η) (hξ : IsMeanFieldChar ψ c hT ρ ξ₀ ξ) :
    dist η ξ ≤ charLipConst c s T Lψ * dist η₀ ξ₀ := by
  let A := 2 * s / (c - s) * (c * Lψ + 1)
  let M := (max 1 (A * T) * Real.exp (A * T ^ 2 + T)) * dist η₀ ξ₀
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le) dist_nonneg
  have hvel_Icc := vel_sub_norm_le_of_isMeanFieldChar hψ hsc hT ρ hη hξ
  refine (RepPathSpace.dist_le_add_of_bounds
    (add_nonneg dist_nonneg (mul_nonneg hT hM_nn)) (add_nonneg dist_nonneg hM_nn)
    (M₁ := dist η₀.posMap ξ₀.posMap + T * M) (M₂ := dist η₀.velMap ξ₀.velMap + M) ?_ ?_).trans_eq
    (by dsimp only [M, A]; rw [charLipConst_def, RepPathSpace.dist_eq]; dsimp only; ring)
  · intro t ht
    rcases le_or_gt t 0 with ht0 | hgt
    · rw [← RepPathSpace.initRestr_pos hT η ht0, ← RepPathSpace.initRestr_pos hT ξ ht0,
        hη.initRestr_eq, hξ.initRestr_eq]
      exact (RepPathSpace.norm_pos_sub_le_dist η₀ ξ₀ t).trans
        (le_add_of_nonneg_right (mul_nonneg hT hM_nn))
    · have ht_mem : t ∈ Icc 0 T := ⟨hgt.le, ht⟩
      have hint : ‖∫ r in (0 : ℝ)..t, (η.vel r - ξ.vel r)‖ ≤ T * M := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
          (f := fun r ↦ η.vel r - ξ.vel r) fun r hr ↦ hvel_Icc r
            (Icc_subset_Icc_right ht (Ioc_subset_Icc_self (by rwa [uIoc_of_le hgt.le] at hr)))
        rw [sub_zero, abs_of_nonneg hgt.le] at hle
        exact hle.trans ((mul_le_mul_of_nonneg_left ht hM_nn).trans_eq (mul_comm M T))
      rw [show η.pos t - ξ.pos t = (η₀.pos 0 - ξ₀.pos 0) + ∫ r in (0 : ℝ)..t, (η.vel r - ξ.vel r)
        by rw [hη.pos_eq ht_mem, hξ.pos_eq ht_mem, add_sub_add_comm,
          ← intervalIntegral.integral_sub (η.continuous_vel.intervalIntegrable 0 t)
            (ξ.continuous_vel.intervalIntegrable 0 t)]]
      exact (norm_add_le _ _).trans (add_le_add (RepPathSpace.norm_pos_sub_le_dist η₀ ξ₀ 0) hint)
  · intro t ht
    rcases le_or_gt t 0 with ht0 | hgt
    · rw [← RepPathSpace.initRestr_vel hT η ht0, ← RepPathSpace.initRestr_vel hT ξ ht0,
        hη.initRestr_eq, hξ.initRestr_eq]
      exact (RepPathSpace.norm_vel_sub_le_dist η₀ ξ₀ t).trans (le_add_of_nonneg_right hM_nn)
    · exact (hvel_Icc t ⟨hgt.le, ht⟩).trans (le_add_of_nonneg_left dist_nonneg)

private lemma velocity_norm_le_of_retracted_ode {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hs0 : 0 ≤ s) (ρ : WT s T d)
    {x v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv0 : ‖v 0‖ ≤ s)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v
      (mfForce ψ c t ρ (x t) (TauCeti.radialRetraction (s + 1) (v t))) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s := by
  intro t ht
  by_contra hgt
  have hlt : s < ‖v t‖ := lt_of_not_ge hgt
  let S : Set ℝ := { u ∈ Icc 0 t | ‖v u‖ ≤ s }
  have hS_closed : IsClosed S :=
    ((hv_cont.mono (Icc_subset_Icc_right ht.2)).norm).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
  let a : ℝ := sSup S
  have ha_mem : a ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, hv0⟩ hS_bdd
  have hat : a < t := lt_of_le_of_ne ha_mem.1.2 fun heq ↦ by
    have hle := ha_mem.2; rw [heq] at hle; linarith
  let g : ℝ → ℝ := fun u ↦ ‖v u‖ ^ 2
  have hg_deriv : ∀ u ∈ Ioo a t, HasDerivAt g
      (2 * ⟪mfForce ψ c u ρ (x u) (TauCeti.radialRetraction (s + 1) (v u)), v u⟫) u := fun u hu ↦ by
    have hu_mem : u ∈ Ioo 0 T := ⟨ha_mem.1.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
    simpa only [g, real_inner_comm] using
      ((hderiv u (Ioo_subset_Icc_self hu_mem)).hasDerivAt (Icc_mem_nhds hu_mem.1 hu_mem.2)).norm_sq
  obtain ⟨u, hu_mem, hu_eq⟩ := exists_hasDerivAt_eq_slope g _ hat
    (((hv_cont.mono (Icc_subset_Icc ha_mem.1.1 ht.2)).norm).pow 2) hg_deriv
  have hu_gt : s < ‖v u‖ := by
    by_contra hle
    exact hu_mem.1.not_ge
      (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans hu_mem.1.le, hu_mem.2.le⟩, not_lt.mp hle⟩)
  have hinner_le : ⟪mfForce ψ c u ρ (x u) (TauCeti.radialRetraction (s + 1) (v u)), v u⟫ ≤ 0 := by
    let vCut := TauCeti.radialRetraction (s + 1) (v u)
    have hcomm : ⟪mfForce ψ c u ρ (x u) vCut, v u⟫ =
        ∫ γ, ψ ‖mfGamma c u (x u) γ - x u‖ * ⟪mfPi c u (x u) γ - vCut, v u⟫ ∂ρ.toMeasure := by
      rw [mfForce_def, real_inner_comm, ← innerSL_apply_apply ℝ (v u),
        ← (innerSL ℝ (v u)).integral_comp_comm
          (integrable_mfIntegrand hψ (hu_mem.2.le.trans ht.2) hsc ρ (x u) vCut)]
      refine integral_congr_ae (.of_forall fun γ ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (v u)]
    rw [hcomm]
    refine integral_nonpos fun γ ↦ mul_nonpos_of_nonneg_of_nonpos (hψ.nonneg (norm_nonneg _)) ?_
    rw [inner_sub_left]
    have h1 := (real_inner_le_norm (mfPi c u (x u) γ) (v u)).trans
      (mul_le_mul_of_nonneg_right (norm_mfPi_le c u (x u) γ) (norm_nonneg _))
    have hvu_pos : 0 < ‖v u‖ := hs0.trans_lt hu_gt
    have hmin_eq : min ‖v u‖ (s + 1) = min 1 ((s + 1) / ‖v u‖) * ‖v u‖ := by
      rw [min_mul_of_nonneg _ _ hvu_pos.le, one_mul, div_mul_cancel₀ _ hvu_pos.ne']
    have h2 : min ‖v u‖ (s + 1) * ‖v u‖ = ⟪vCut, v u⟫ := by
      rw [show vCut = TauCeti.radialRetraction (s + 1) (v u) from rfl,
        TauCeti.radialRetraction_def, real_inner_smul_left, real_inner_self_eq_norm_sq, hmin_eq]
      ring
    have h3 := (mul_le_mul_of_nonneg_right
      (le_min hu_gt.le (by linarith)) (norm_nonneg _)).trans_eq h2
    linarith
  have hta : 0 < t - a := sub_pos.mpr hat
  have hgt_le : g t ≤ g a := by
    have hprod := mul_nonpos_of_nonpos_of_nonneg (show (g t - g a) / (t - a) ≤ 0 by linarith) hta.le
    rw [div_mul_cancel₀ _ hta.ne'] at hprod; linarith
  have hsq_le : g a ≤ s ^ 2 := sq_le_sq' (by linarith [norm_nonneg (v a)]) ha_mem.2
  have hsq_lt : s ^ 2 < ‖v t‖ ^ 2 := by nlinarith
  exact hsq_lt.not_ge (hgt_le.trans hsq_le)

private lemma isPicardLindelof_retractedForce {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hs0 : 0 ≤ s) (hT : 0 ≤ T)
    (ρ : WT s T d) (p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    let vCut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      TauCeti.radialRetraction (s + 1)
    let rhs : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun t p ↦ (vCut p.2, mfForce ψ c t ρ p.1 (vCut p.2))
    let L : ℝ≥0 := (2 * s + 1).toNNReal
    let K : ℝ≥0 := (Lψ * (c / (c - s)) * (2 * s + 1) + 2 * s / (c - s) + 2).toNNReal
    IsPicardLindelof rhs (tmin := 0) (tmax := T) ⟨0, left_mem_Icc.mpr hT⟩ p₀
      (L * T.toNNReal + 1) 0 L K := by
  intro vCut rhs L K
  have hc0 : 0 < c := hs0.trans_lt hsc; have hcs : 0 < c - s := sub_pos.mpr hsc
  have hL_val : (L : ℝ) = 2 * s + 1 := Real.coe_toNNReal _ (by linarith)
  have hA_nn : 0 ≤ Lψ * (c / (c - s)) * (2 * s + 1) + 2 * s / (c - s) := by
    have := hψ.nonneg_lip; positivity
  have hK_val : (K : ℝ) = Lψ * (c / (c - s)) * (2 * s + 1) + 2 * s / (c - s) + 2 :=
    Real.coe_toNNReal _ (by linarith)
  refine ⟨fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun p _ q _ ↦ ?_,
    fun p _ ↦ ?_, fun t _ p _ ↦ ?_, ?_⟩
  · dsimp only [rhs]; rw [hK_val, dist_eq_norm, dist_eq_norm, Prod.norm_def]
    have hv_cut : ‖vCut p.2 - vCut q.2‖ ≤ 2 * ‖p.2 - q.2‖ := by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using
        (TauCeti.lipschitzWith_radialRetraction (E := EuclideanSpace ℝ (Fin d))
          (by linarith : (0 : ℝ) ≤ s + 1)).dist_le_mul p.2 q.2
    have hv_cut_bd : ‖vCut p.2‖ ≤ s + 1 :=
      mem_closedBall_zero_iff.mp (TauCeti.radialRetraction_mem_closedBall (by linarith) p.2)
    have h1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have hcoeff : Lψ * (c / (c - s)) * (s + ‖vCut p.2‖) + 2 * s / (c - s) ≤
        Lψ * (c / (c - s)) * (2 * s + 1) + 2 * s / (c - s) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg hψ.nonneg_lip (div_nonneg hc0.le hcs.le))) le_rfl
    have hF : ‖mfForce ψ c t ρ p.1 (vCut p.2) - mfForce ψ c t ρ q.1 (vCut q.2)‖ ≤
        (Lψ * (c / (c - s)) * (2 * s + 1) + 2 * s / (c - s) + 2) * ‖p - q‖ :=
      (norm_mfForce_sub_space_le hψ ht.2 hsc ρ p.1 q.1 (vCut p.2) (vCut q.2)).trans
        ((add_le_add ((mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h1 hA_nn))
          (hv_cut.trans (mul_le_mul_of_nonneg_left h2 zero_le_two))).trans_eq (by ring))
    exact max_le ((hv_cut.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hF
  · let F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) := fun q ↦ mfForce ψ c q.1 ρ q.2.1 q.2.2
    let g : ℝ → ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      fun t ↦ (t, (p.1, vCut p.2))
    exact continuousOn_const.prodMk ((continuousOn_mfForce hψ hsc ρ).comp (g := F) (f := g)
      (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht.2, mem_univ _⟩)
  · dsimp only [rhs]; rw [Prod.norm_mk, hL_val]
    have hv_cut_bd : ‖vCut p.2‖ ≤ s + 1 :=
      mem_closedBall_zero_iff.mp (TauCeti.radialRetraction_mem_closedBall (by linarith) p.2)
    exact max_le (by linarith) ((norm_mfForce_le hψ ρ p.1 (vCut p.2)).trans (by linarith))
  · simp only [sub_zero, max_eq_left hT, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one,
      NNReal.coe_zero, Real.coe_toNNReal T hT]; linarith

/-- Unique solvability of the mean-field characteristic system `\eqref{eq:MF1}`–`\eqref{eq:MF2}` in
`RepPathSpace s T d` for any initial history `γ₀ : RepPathSpace s 0 d`, law `ρ : WT s T d`, and
influence function `ψ` (`\label{def:Z}` and `\label{lem:Z}`). -/
theorem existsUnique_meanFieldChar {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) :
    ∃! γ : RepPathSpace s T d, IsMeanFieldChar ψ c hT ρ γ₀ γ := by
  have hs0 : 0 ≤ s := γ₀.nonneg_speed
  let E := EuclideanSpace ℝ (Fin d)
  let vCut := TauCeti.radialRetraction (E := E) (s + 1)
  have hpl := isPicardLindelof_retractedForce hψ hsc hs0 hT ρ (γ₀.pos 0, γ₀.vel 0)
  obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let x : ℝ → E := fun t ↦ (α t).1; let v : ℝ → E := fun t ↦ (α t).2
  have hx0 : x 0 = γ₀.pos 0 := congrArg Prod.fst hα0
  have hv0 : v 0 = γ₀.vel 0 := congrArg Prod.snd hα0
  have hx_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (vCut (v t)) (Icc 0 T) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hα_deriv t ht)
  have hv_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt v (mfForce ψ c t ρ (x t) (vCut (v t))) (Icc 0 T) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hα_deriv t ht)
  have hv_cont := HasDerivWithinAt.continuousOn hv_deriv
  have hv_bd := velocity_norm_le_of_retracted_ode hψ hsc hs0 ρ hv_cont
    (by rw [hv0]; exact γ₀.norm_vel_le 0) hv_deriv
  have hv_cut_eq : ∀ t ∈ Icc 0 T, vCut (v t) = v t := fun t ht ↦
    TauCeti.radialRetraction_of_norm_le ((hv_bd t ht).trans (by linarith))
  have hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    have hbd : ∀ t ∈ Icc 0 T, ‖mfForce ψ c t ρ (x t) (vCut (v t))‖ ≤ 2 * s := fun t ht ↦ by
      rw [hv_cut_eq t ht]; exact (norm_mfForce_le hψ ρ (x t) (v t)).trans (by linarith [hv_bd t ht])
    simpa only [Real.norm_eq_abs] using
      (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hv_deriv hbd ht₂ ht₁
  let γ : RepPathSpace s T d := RepPathSpace.extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip
  have hx_eq : ∀ t ∈ Icc 0 T, γ.pos t = x t := fun t ht ↦ by
    rw [RepPathSpace.extendFromZero_pos_mem hT γ₀ v hv0 hv_cont hv_bd hv_lip ht]
    have hx_deriv' : ∀ u ∈ Icc 0 T, HasDerivWithinAt x (v u) (Icc 0 T) u := fun u hu ↦ by
      simpa only [hv_cut_eq u hu] using hx_deriv u hu
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      ((HasDerivWithinAt.continuousOn hx_deriv').mono (Icc_subset_Icc_right ht.2))
      (fun u hu ↦ ((hx_deriv' u ⟨hu.1.le, hu.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))).hasDerivWithinAt)
      (hv_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [hftc, hx0]; abel
  have hv_eq : ∀ t ∈ Icc 0 T, γ.vel t = v t := fun t ht ↦
    RepPathSpace.extendFromZero_vel_mem hT γ₀ v hv0 hv_cont hv_bd hv_lip ht
  have hγ_char : IsMeanFieldChar ψ c hT ρ γ₀ γ := by
    rw [isMeanFieldChar_iff_hasDerivWithinAt hψ hsc hT ρ γ₀ γ]
    refine ⟨RepPathSpace.restr_extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip, fun t ht ↦ ?_⟩
    have hder_eq : HasDerivWithinAt v (mfForce ψ c t ρ (x t) (v t)) (Icc 0 T) t := by
      simpa only [hv_cut_eq t ht] using hv_deriv t ht
    rw [hx_eq t ht, hv_eq t ht]; exact hder_eq.congr (fun u hu ↦ hv_eq u hu) (hv_eq t ht)
  refine ⟨γ, hγ_char, fun γ' hγ' ↦ ?_⟩
  have hdist := dist_le_charLipConst_of_isMeanFieldChar hψ hsc hT ρ hγ' hγ_char
  rw [dist_self, mul_zero] at hdist
  exact eq_of_dist_eq_zero (le_antisymm hdist dist_nonneg)

/-- Canonical characteristic map `Z[ρ] : RepPathSpace s 0 d → RepPathSpace s T d`. -/
noncomputable def charMap {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) : RepPathSpace s T d :=
  (existsUnique_meanFieldChar hψ hsc hT ρ γ₀).exists.choose

/-- `charMap hψ hsc hT ρ γ₀` solves the mean-field characteristic system with datum `γ₀`. -/
lemma isMeanFieldChar_charMap {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) :
    IsMeanFieldChar ψ c hT ρ γ₀ (charMap hψ hsc hT ρ γ₀) :=
  (existsUnique_meanFieldChar hψ hsc hT ρ γ₀).exists.choose_spec

/-- Uniqueness characterization of `charMap` among solutions of `IsMeanFieldChar`. -/
lemma eq_charMap_of_isMeanFieldChar {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) {γ₀ : RepPathSpace s 0 d} {γ : RepPathSpace s T d}
    (hγ : IsMeanFieldChar ψ c hT ρ γ₀ γ) :
    γ = charMap hψ hsc hT ρ γ₀ :=
  (existsUnique_meanFieldChar hψ hsc hT ρ γ₀).unique hγ (isMeanFieldChar_charMap hψ hsc hT ρ γ₀)

@[simp]
lemma initRestr_charMap {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) :
    (charMap hψ hsc hT ρ γ₀).initRestr hT = γ₀ :=
  (isMeanFieldChar_charMap hψ hsc hT ρ γ₀).initRestr_eq

/-- Time-restriction compatibility of the characteristic flow: restricting `Z[ρ](γ₀)` to `[0, t]`
equals `Z[WT.restrPush ht ρ](γ₀)`. -/
theorem restr_charMap_eq {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ht0 : 0 ≤ t) (ht : t ≤ T) (ρ : WT s T d) (γ₀ : RepPathSpace s 0 d) :
    (charMap hψ hsc hT ρ γ₀).restr ht = charMap hψ hsc ht0 (WT.restrPush ht ρ) γ₀ := by
  refine eq_charMap_of_isMeanFieldChar hψ hsc ht0 (WT.restrPush ht ρ) ?_
  let γ := charMap hψ hsc hT ρ γ₀
  have hγ := isMeanFieldChar_charMap hψ hsc hT ρ γ₀
  refine ⟨?_, fun u hu ↦ ?_⟩
  · refine RepPathSpace.ext_of_Iic (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [RepPathSpace.initRestr_pos ht0 _ hr, RepPathSpace.restr_pos ht _ (hr.trans ht0),
        ← RepPathSpace.initRestr_pos hT γ hr, hγ.initRestr_eq]
    · rw [RepPathSpace.initRestr_vel ht0 _ hr, RepPathSpace.restr_vel ht _ (hr.trans ht0),
        ← RepPathSpace.initRestr_vel hT γ hr, hγ.initRestr_eq]
  · rw [RepPathSpace.restr_vel ht γ hu.2, hγ.vel_eq (Icc_subset_Icc_right ht hu)]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr_mem : r ∈ Icc 0 u := by rwa [uIcc_of_le hu.1] at hr
    have hrt : r ≤ t := hr_mem.2.trans hu.2
    rw [RepPathSpace.restr_pos ht γ hrt, RepPathSpace.restr_vel ht γ hrt,
      ← mfForce_restrPush hψ (hrt.trans ht) hsc ρ (γ.pos r) (γ.vel r),
      ← mfForce_restrPush hψ hrt hsc (WT.restrPush ht ρ) (γ.pos r) (γ.vel r),
      WT.restrPush_comp hrt ht]

end CharacteristicFlow

section LipschitzAndPushforward

/-- Uniform Lipschitz continuity of `Z[ρ] : RepPathSpace s 0 d → RepPathSpace s T d`. -/
theorem lipschitzWith_charMap {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ : WT s T d) :
    LipschitzWith (charLipConst c s T Lψ).toNNReal (charMap hψ hsc hT ρ) :=
  LipschitzWith.of_dist_le_mul fun η₀ ξ₀ ↦ by
    rw [Real.coe_toNNReal _ (charLipConst_nonneg hT)]
    exact dist_le_charLipConst_of_isMeanFieldChar hψ hsc hT ρ
      (isMeanFieldChar_charMap hψ hsc hT ρ η₀) (isMeanFieldChar_charMap hψ hsc hT ρ ξ₀)

/-- Continuity of the characteristic map `Z[ρ] : RepPathSpace s 0 d → RepPathSpace s T d`. -/
lemma continuous_charMap {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ : WT s T d) :
    Continuous (charMap hψ hsc hT ρ) :=
  (lipschitzWith_charMap hψ hsc hT ρ).continuous

/-- Borel measurability of the characteristic map
`Z[ρ] : RepPathSpace s 0 d → RepPathSpace s T d`. -/
lemma measurable_charMap {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ : WT s T d) :
    Measurable (charMap hψ hsc hT ρ) :=
  (continuous_charMap hψ hsc hT ρ).measurable

/-- Pushforward of an initial probability law `μ₀ : WT s 0 d` along the characteristic map
`Z[ρ]`. -/
noncomputable def charPush {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) (μ₀ : WT s 0 d) : WT s T d :=
  WT.map (charMap hψ hsc hT ρ) (measurable_charMap hψ hsc hT ρ)
    (lipschitzWith_charMap hψ hsc hT ρ) μ₀

lemma charPush_def {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) (μ₀ : WT s 0 d) :
    charPush hψ hsc hT ρ μ₀ =
      WT.map (charMap hψ hsc hT ρ) (measurable_charMap hψ hsc hT ρ)
        (lipschitzWith_charMap hψ hsc hT ρ) μ₀ := by
  rfl

/-- Pushing forward an initial law `μ₀` along `Z[ρ]` produces a law in the initial-datum fiber
`ICFiber hT μ₀`. -/
@[simp]
lemma restrPush_charPush {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ : WT s T d) (μ₀ : WT s 0 d) :
    WT.restrPush hT (charPush hψ hsc hT ρ μ₀) = μ₀ :=
  WT.restrPush_map_eq hT (measurable_charMap hψ hsc hT ρ)
    (lipschitzWith_charMap hψ hsc hT ρ) (initRestr_charMap hψ hsc hT ρ) μ₀

/-- Lipschitz continuity of `μ₀ ↦ Z[ν] # μ₀` in the 1-Wasserstein metric. -/
theorem dist_charPush_right_le {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ν : WT s T d) (ρ₀ μ₀ : WT s 0 d) :
    dist (charPush hψ hsc hT ν ρ₀) (charPush hψ hsc hT ν μ₀) ≤
      charLipConst c s T Lψ * dist ρ₀ μ₀ := by
  rw [charPush_def]
  have h := WT.dist_map_le (charMap hψ hsc hT ν) (measurable_charMap hψ hsc hT ν)
    (lipschitzWith_charMap hψ hsc hT ν) ρ₀ μ₀
  rwa [Real.coe_toNNReal _ (charLipConst_nonneg hT)] at h

end LipschitzAndPushforward

end Papers.arxiv_2112_12806
