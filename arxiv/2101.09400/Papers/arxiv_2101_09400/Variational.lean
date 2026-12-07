module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Arango, "Oscillation time and damping
   coefficients in a nonlinear pendulum", arXiv:2101.09400, https://arxiv.org/abs/2101.09400.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2101_09400.HalfPeriodAsymptotics

/-!
# Variational Equations with Respect to Damping

This module formalizes Section 3 (`eq:XV`, `eqn:var-par2`, and `α`-differentiability of `(x, v)`)
of Jaime Arango, *Oscillation time and damping coefficients in a nonlinear pendulum*
(`arXiv:2101.09400v2`):

1. The variational system `(X, V) = ∂_α (x, v)` (`eq:XV`):
   `X' = V`, `V' = -2 * α * V - X - 2 * v + G(x) * X` with `G(x) = -d/dx (x * f(x))` and initial
   conditions `X(0) = 0, V(0) = 0`, together with global forward existence
   (`exists_forward_variational_sol`), Duhamel representation (`variational_eq_duhamel`), and
   integral formulas (`variational_eq_integral`, `variational_conservative_eq_integral`,
   `eqn:var-par2`).
2. Quantitative Gronwall Taylor bounds (`pendulum_alpha_taylor_estimates`) and rigorous partial
   derivatives `∂_α x = X` and `∂_α v = V` (`hasDerivWithinAt_pendulumX_alpha`,
   `hasDerivWithinAt_pendulumV_alpha`, `hasDerivAt_pendulumX_alpha`,
   `hasDerivAt_pendulumV_alpha`).
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set Real MeasureTheory intervalIntegral
open scoped NNReal Topology

/-! ### 1. Variational Vector Field (`eq:XV`) and Global Forward Solution -/

/-- Nonlinear variational coefficient `G(x) = -d/dx (x * f(x)) = -(x * f'(x) + f(x))`
(`main.tex` line 232). -/
noncomputable def variationalCoeff (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x * deriv f x + f x)

theorem variationalCoeff_def (f : ℝ → ℝ) (x : ℝ) :
    variationalCoeff f x = -(x * deriv f x + f x) := rfl

/-- `x ↦ x * f(x)` has derivative `-variationalCoeff f x` whenever `f` is differentiable. -/
lemma hasDerivAt_mul_self_neg_variationalCoeff {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun u ↦ u * f u) (-variationalCoeff f x) x := by
  exact ((hasDerivAt_id x).fun_mul hf.hasDerivAt).congr_deriv
    (by dsimp [variationalCoeff, id]; ring)

/-- Right-hand side of the variational system `eq:XV`:
`X' = V`, `V' = -2 * α * V - X - 2 * v + G(x) * X`. -/
noncomputable def variationalRHS (f : ℝ → ℝ) (α x v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -2 * α * p.2 - p.1 - 2 * v + variationalCoeff f x * p.1)

theorem variationalRHS_def (f : ℝ → ℝ) (α x v : ℝ) (p : ℝ × ℝ) :
    variationalRHS f α x v p =
      (p.2, -2 * α * p.2 - p.1 - 2 * v + variationalCoeff f x * p.1) := rfl

/-- Predicate asserting that `(X, V)` solves the variational system `eq:XV` along `(x, v)` on
`s`. -/
def IsVariationalSolOn (f : ℝ → ℝ) (α : ℝ) (s : Set ℝ) (x v X V : ℝ → ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (X τ, V τ))
    (variationalRHS f α (x t) (v t) (X t, V t)) s t

/-- Time-dependent linear vector field `p ↦ (p.2, c₁(t) * p.1 + c₂(t) * p.2 + b(t))` on `ℝ × ℝ`. -/
private def linearTimeRHS (c₁ c₂ b : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, c₁ t * p.1 + c₂ t * p.2 + b t)

/-- Existence of a global forward solution on `[0, ∞)` to a continuous time-dependent linear ODE
on `ℝ × ℝ` via Picard–Lindelöf on uniform steps. -/
private theorem exists_forward_linearTimeRHS {c₁ c₂ b : ℝ → ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hb : Continuous b) (p₀ : ℝ × ℝ) :
    ∃ P : ℝ → ℝ × ℝ, P 0 = p₀ ∧
      ∀ t ≥ 0, HasDerivAt P (linearTimeRHS c₁ c₂ b t (P t)) t := by
  have hex_T : ∀ T : ℝ, 0 ≤ T → ∃ P : ℝ → ℝ × ℝ, P 0 = p₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt P (linearTimeRHS c₁ c₂ b t (P t)) (Icc 0 T) t := by
    intro T hT
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_abs.comp hc₁).continuousOn
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_abs.comp hc₂).continuousOn
    obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_abs.comp hb).continuousOn
    let K_val : ℝ := max M₁ 0 + max M₂ 0 + 1
    let B_val : ℝ := max Mb 0 + 1
    have hK_pos : 0 < K_val := by positivity
    have hB_pos : 0 < B_val := by positivity
    let projT (t : ℝ) : ℝ := max 0 (min T t)
    have hproj_mem : ∀ t : ℝ, projT t ∈ Icc 0 T := fun t ↦
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    have hproj_eq : ∀ t ∈ Icc 0 T, projT t = t := fun t ht ↦ by
      dsimp [projT]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have hproj_cont : Continuous projT := continuous_const.max (continuous_const.min continuous_id)
    let F_ext (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
      linearTimeRHS (fun s ↦ c₁ (projT s)) (fun s ↦ c₂ (projT s)) (fun s ↦ b (projT s)) t p
    have hF_lip : ∀ t : ℝ, LipschitzWith ⟨K_val, hK_pos.le⟩ (F_ext t) := by
      intro t
      refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      change max |p.2 - q.2|
        |(c₁ (projT t) * p.1 + c₂ (projT t) * p.2 + b (projT t)) -
         (c₁ (projT t) * q.1 + c₂ (projT t) * q.2 + b (projT t))| ≤
        K_val * max |p.1 - q.1| |p.2 - q.2|
      have hc1_le : |c₁ (projT t)| ≤ max M₁ 0 := by
        have h := hM₁ (projT t) (hproj_mem t)
        dsimp only [Function.comp_apply] at h; rw [Real.norm_eq_abs, abs_abs] at h
        exact h.trans (le_max_left _ _)
      have hc2_le : |c₂ (projT t)| ≤ max M₂ 0 := by
        have h := hM₂ (projT t) (hproj_mem t)
        dsimp only [Function.comp_apply] at h; rw [Real.norm_eq_abs, abs_abs] at h
        exact h.trans (le_max_left _ _)
      have h1_le : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
      have h2_le : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
      have hmax_nn : 0 ≤ max |p.1 - q.1| |p.2 - q.2| := (abs_nonneg _).trans h1_le
      refine max_le ?_ ?_
      · dsimp [K_val]; nlinarith [le_max_right M₁ 0, le_max_right M₂ 0]
      · have heq : (c₁ (projT t) * p.1 + c₂ (projT t) * p.2 + b (projT t)) -
            (c₁ (projT t) * q.1 + c₂ (projT t) * q.2 + b (projT t)) =
            c₁ (projT t) * (p.1 - q.1) + c₂ (projT t) * (p.2 - q.2) := by ring
        rw [heq]
        calc |c₁ (projT t) * (p.1 - q.1) + c₂ (projT t) * (p.2 - q.2)|
          _ ≤ |c₁ (projT t) * (p.1 - q.1)| + |c₂ (projT t) * (p.2 - q.2)| := abs_add_le _ _
          _ = |c₁ (projT t)| * |p.1 - q.1| + |c₂ (projT t)| * |p.2 - q.2| := by
              rw [abs_mul, abs_mul]
          _ ≤ max M₁ 0 * max |p.1 - q.1| |p.2 - q.2| +
              max M₂ 0 * max |p.1 - q.1| |p.2 - q.2| := by gcongr
          _ ≤ K_val * max |p.1 - q.1| |p.2 - q.2| := by dsimp [K_val]; nlinarith
    have hF_norm : ∀ t : ℝ, ∀ p : ℝ × ℝ, ‖F_ext t p‖ ≤ K_val * ‖p‖ + B_val := by
      intro t p
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      change max |p.2| |c₁ (projT t) * p.1 + c₂ (projT t) * p.2 + b (projT t)| ≤
        K_val * max |p.1| |p.2| + B_val
      have hc1_le : |c₁ (projT t)| ≤ max M₁ 0 := by
        have h := hM₁ (projT t) (hproj_mem t)
        dsimp only [Function.comp_apply] at h; rw [Real.norm_eq_abs, abs_abs] at h
        exact h.trans (le_max_left _ _)
      have hc2_le : |c₂ (projT t)| ≤ max M₂ 0 := by
        have h := hM₂ (projT t) (hproj_mem t)
        dsimp only [Function.comp_apply] at h; rw [Real.norm_eq_abs, abs_abs] at h
        exact h.trans (le_max_left _ _)
      have hb_le : |b (projT t)| ≤ max Mb 0 := by
        have h := hMb (projT t) (hproj_mem t)
        dsimp only [Function.comp_apply] at h; rw [Real.norm_eq_abs, abs_abs] at h
        exact h.trans (le_max_left _ _)
      have h1_le : |p.1| ≤ max |p.1| |p.2| := le_max_left _ _
      have h2_le : |p.2| ≤ max |p.1| |p.2| := le_max_right _ _
      have hmax_nn : 0 ≤ max |p.1| |p.2| := (abs_nonneg _).trans h1_le
      refine max_le ?_ ?_
      · dsimp [K_val, B_val]; nlinarith [le_max_right M₁ 0, le_max_right M₂ 0, le_max_right Mb 0]
      · have htri1 := abs_add_le (c₁ (projT t) * p.1 + c₂ (projT t) * p.2) (b (projT t))
        have htri2 := abs_add_le (c₁ (projT t) * p.1) (c₂ (projT t) * p.2)
        rw [abs_mul, abs_mul] at htri2
        have h1 : |c₁ (projT t)| * |p.1| ≤ max M₁ 0 * max |p.1| |p.2| := by gcongr
        have h2 : |c₂ (projT t)| * |p.2| ≤ max M₂ 0 * max |p.1| |p.2| := by gcongr
        dsimp [K_val, B_val]; nlinarith [le_max_right Mb 0]
    let K₀ : ℝ≥0 := ⟨K_val + 1, by positivity⟩
    have hK₀_val : (K₀ : ℝ) = K_val + 1 := rfl
    have hK₀_pos : 0 < (K₀ : ℝ) := by rw [hK₀_val]; positivity
    let δ : ℝ := 1 / (2 * (K₀ : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hstep : ∀ (t₁ : ℝ) (w₁ : ℝ × ℝ), ∃ w : ℝ → ℝ × ℝ, w t₁ = w₁ ∧
        ∀ t ∈ Icc (t₁ - δ) (t₁ + δ),
          HasDerivWithinAt w (F_ext t (w t)) (Icc (t₁ - δ) (t₁ + δ)) t := by
      intro t₁ w₁
      let M : ℝ≥0 := ⟨K_val * ‖w₁‖ + B_val + 1, by positivity⟩
      let a : ℝ≥0 := ⟨(K₀ : ℝ) * (M : ℝ) + 1, by positivity⟩
      let L : ℝ≥0 := ⟨(K₀ : ℝ) * (a : ℝ) + (M : ℝ), by positivity⟩
      have hPL : IsPicardLindelof F_ext (tmin := t₁ - δ) (tmax := t₁ + δ)
          ⟨t₁, by simp [hδ.le]⟩ w₁ a 0 L K₀ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro t _
          have hK_le_nn : (⟨K_val, hK_pos.le⟩ : ℝ≥0) ≤ K₀ := by
            change K_val ≤ (K₀ : ℝ); rw [hK₀_val]; linarith
          exact ((hF_lip t).weaken hK_le_nn).lipschitzOnWith
        · intro x _
          refine Continuous.continuousOn ?_
          dsimp [F_ext, linearTimeRHS]
          exact continuous_const.prodMk (((hc₁.comp hproj_cont).mul continuous_const).add
            ((hc₂.comp hproj_cont).mul continuous_const) |>.add (hb.comp hproj_cont))
        · intro t _ x hx
          rw [Metric.mem_closedBall, dist_eq_norm] at hx
          have h1 := hF_norm t x
          have h2 : ‖x‖ ≤ ‖w₁‖ + (a : ℝ) := by
            have := norm_le_norm_sub_add x w₁; linarith
          have hK_le : K_val ≤ (K₀ : ℝ) := by rw [hK₀_val]; linarith
          have hL_val : (L : ℝ) = (K₀ : ℝ) * (a : ℝ) + (M : ℝ) := rfl
          have hM_val : (M : ℝ) = K_val * ‖w₁‖ + B_val + 1 := rfl
          rw [hL_val, hM_val]
          nlinarith [NNReal.coe_nonneg a]
        · change (L : ℝ) * max ((t₁ + δ) - t₁) (t₁ - (t₁ - δ)) ≤ (a : ℝ) - (0 : ℝ≥0)
          have hmax : max ((t₁ + δ) - t₁) (t₁ - (t₁ - δ)) = δ := by
            rw [add_sub_cancel_left, sub_sub_cancel, max_self]
          rw [hmax, NNReal.coe_zero, sub_zero]
          have hL_val : (L : ℝ) = (K₀ : ℝ) * ((K₀ : ℝ) * (M : ℝ) + 1) + (M : ℝ) := rfl
          have ha_val : (a : ℝ) = (K₀ : ℝ) * (M : ℝ) + 1 := rfl
          rw [hL_val, ha_val]
          have h1 : ((K₀ : ℝ) * ((K₀ : ℝ) * (M : ℝ) + 1) + (M : ℝ)) * δ =
              ((K₀ : ℝ) * (M : ℝ) + 1) / 2 + (M : ℝ) / (2 * (K₀ : ℝ)) := by
            dsimp [δ]; field_simp
          rw [h1]
          have h2 : (M : ℝ) / (2 * (K₀ : ℝ)) ≤ ((K₀ : ℝ) * (M : ℝ) + 1) / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hM_nn : (0 : ℝ) ≤ M := NNReal.coe_nonneg M
            have hK₀_ge : (1 : ℝ) ≤ (K₀ : ℝ) := by rw [hK₀_val]; linarith
            have hK₀_sq : (1 : ℝ) ≤ (K₀ : ℝ) ^ 2 := by nlinarith
            nlinarith
          linarith
      exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hind : ∀ n : ℕ, ∃ z : ℝ → ℝ × ℝ, z 0 = p₀ ∧
        ∀ t ∈ Icc 0 ((n + 1 : ℕ) * δ),
          HasDerivWithinAt z (F_ext t (z t)) (Icc 0 ((n + 1 : ℕ) * δ)) t := by
      intro n
      induction n with
      | zero =>
        obtain ⟨w, hw0, hw⟩ := hstep 0 p₀
        refine ⟨w, hw0, fun t ht ↦ ?_⟩
        have hsub : Icc (0 : ℝ) ((0 + 1 : ℕ) * δ) ⊆ Icc (0 - δ) (0 + δ) :=
          fun s hs ↦ ⟨by linarith [hs.1], by simpa using hs.2⟩
        exact (hw t (hsub ht)).mono hsub
      | succ k ih =>
        obtain ⟨z₁, hz₁0, hz₁⟩ := ih
        let tk : ℝ := (k + 1 : ℕ) * δ
        obtain ⟨w, hw0, hw⟩ := hstep tk (z₁ tk)
        let z : ℝ → ℝ × ℝ := fun t ↦ if t ≤ tk then z₁ t else w t
        have htk_nn : 0 ≤ tk := by positivity
        have h_next : ((k + 1 + 1 : ℕ) * δ) = tk + δ := by dsimp [tk]; push_cast; ring
        have h_union : Icc (0 : ℝ) ((k + 1 + 1 : ℕ) * δ) = Icc 0 tk ∪ Icc tk (tk + δ) := by
          rw [h_next]; ext t; simp only [mem_Icc, mem_union]
          constructor
          · intro ht; rcases le_total t tk with h | h
            · exact Or.inl ⟨ht.1, h⟩
            · exact Or.inr ⟨h, ht.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, by linarith⟩
            · exact ⟨by linarith, h2⟩
        refine ⟨z, by simp [z, htk_nn, hz₁0], ?_⟩
        rw [h_union]
        intro t ht
        rcases lt_trichotomy t tk with hlt | rfl | hgt
        · have hev : z =ᶠ[𝓝[Icc 0 tk] t] z₁ :=
            Filter.Eventually.filter_mono nhdsWithin_le_nhds
              (Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨Iio tk, Iio_mem_nhds hlt, fun s hs ↦ ite_eq_left (le_of_lt hs)⟩)
          have hmem1 : t ∈ Icc 0 tk := by
            rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨h1, le_of_lt hlt⟩
            · exfalso; linarith
          have hd1 : HasDerivWithinAt z (F_ext t (z t)) (Icc 0 tk) t := by
            have hz_eq : z t = z₁ t := ite_eq_left (le_of_lt hlt)
            rw [hz_eq]; exact (hz₁ t hmem1).congr_of_eventuallyEq_of_mem hev hmem1
          have hnhds : Icc (0 : ℝ) tk ∈ 𝓝[Icc 0 tk ∪ Icc tk (tk + δ)] t := by
            rw [mem_nhdsWithin]; refine ⟨Iio tk, isOpen_Iio, hlt, fun s hs ↦ ?_⟩
            rcases hs.2 with hs1 | hs1
            · exact hs1
            · exfalso; linarith [show s < tk from hs.1, hs1.1]
          exact hd1.mono_of_mem_nhdsWithin hnhds
        · have hz_tk : z tk = z₁ tk := ite_eq_left le_rfl
          have hd_left : HasDerivWithinAt z (F_ext tk (z tk)) (Icc 0 tk) tk := by
            rw [hz_tk]
            refine (hz₁ tk ⟨htk_nn, le_rfl⟩).congr
              (fun s hs ↦ ite_eq_left hs.2) (ite_eq_left le_rfl)
          have hw_sub : Icc tk (tk + δ) ⊆ Icc (tk - δ) (tk + δ) :=
            fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
          have hd_right : HasDerivWithinAt z (F_ext tk (z tk)) (Icc tk (tk + δ)) tk := by
            rw [hz_tk, ← hw0]
            refine ((hw tk (hw_sub ⟨le_rfl, by linarith⟩)).mono hw_sub).congr (fun s hs ↦ ?_) ?_
            · by_cases hstk : s ≤ tk
              · have hseq : s = tk := le_antisymm hstk hs.1
                simp [z, hseq, hw0]
              · simp [z, hstk]
            · simp [z, hw0]
          exact hd_left.union hd_right
        · have hev : z =ᶠ[𝓝[Icc tk (tk + δ)] t] w :=
            Filter.Eventually.filter_mono nhdsWithin_le_nhds
              (Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨Ioi tk, Ioi_mem_nhds hgt, fun s hs ↦ ite_eq_right (not_le.mpr hs)⟩)
          have hmem2 : t ∈ Icc tk (tk + δ) := by
            rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩
            · exfalso; linarith
            · exact ⟨le_of_lt hgt, h2⟩
          have hd2 : HasDerivWithinAt z (F_ext t (z t)) (Icc tk (tk + δ)) t := by
            have hz_eq : z t = w t := ite_eq_right (not_le.mpr hgt)
            rw [hz_eq]
            have hw_sub : Icc tk (tk + δ) ⊆ Icc (tk - δ) (tk + δ) :=
              fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
            exact ((hw t (hw_sub hmem2)).mono hw_sub).congr_of_eventuallyEq_of_mem hev hmem2
          have hnhds : Icc tk (tk + δ) ∈ 𝓝[Icc 0 tk ∪ Icc tk (tk + δ)] t := by
            rw [mem_nhdsWithin]; refine ⟨Ioi tk, isOpen_Ioi, hgt, fun s hs ↦ ?_⟩
            rcases hs.2 with hs1 | hs1
            · exfalso; linarith [show tk < s from hs.1, hs1.2]
            · exact hs1
          exact hd2.mono_of_mem_nhdsWithin hnhds
    obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
    have hT_le : T ≤ (n + 1 : ℕ) * δ := by
      have h1 : T < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
      have h2 : (n : ℝ) * δ ≤ (n + 1 : ℕ) * δ := by push_cast; nlinarith
      linarith
    obtain ⟨z, hz0, hz⟩ := hind n
    have hsub : Icc (0 : ℝ) T ⊆ Icc 0 ((n + 1 : ℕ) * δ) := fun s hs ↦ ⟨hs.1, hs.2.trans hT_le⟩
    refine ⟨z, hz0, fun t ht ↦ ?_⟩
    have hd := (hz t (hsub ht)).mono hsub
    have hFeq : F_ext t (z t) = linearTimeRHS c₁ c₂ b t (z t) := by
      dsimp [F_ext, linearTimeRHS]; rw [hproj_eq t ht]
    rwa [hFeq] at hd
  have huniq : ∀ {T : ℝ} (hT : 0 ≤ T) {P₁ P₂ : ℝ → ℝ × ℝ},
      P₁ 0 = P₂ 0 →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt P₁ (linearTimeRHS c₁ c₂ b t (P₁ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt P₂ (linearTimeRHS c₁ c₂ b t (P₂ t)) (Icc 0 T) t) →
      EqOn P₁ P₂ (Icc 0 T) := by
    intro T hT P₁ P₂ h0 hd₁ hd₂
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_abs.comp hc₁).continuousOn
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_abs.comp hc₂).continuousOn
    let K_val : ℝ := max M₁ 0 + max M₂ 0 + 1
    have hK_nn : 0 ≤ K_val := by positivity
    let proj (s : ℝ) : ℝ := max 0 (min T s)
    have hproj_mem : ∀ s : ℝ, proj s ∈ Icc 0 T := fun s ↦
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    have hproj_eq : ∀ s ∈ Icc 0 T, proj s = s := fun s hs ↦ by
      dsimp [proj]; rw [min_eq_right hs.2, max_eq_right hs.1]
    let v_ext := linearTimeRHS (fun s ↦ c₁ (proj s)) (fun s ↦ c₂ (proj s)) (fun s ↦ b (proj s))
    have hlip : ∀ t : ℝ, LipschitzWith ⟨K_val, hK_nn⟩ (v_ext t) := by
      intro t
      refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
      rw [Prod.dist_eq, Prod.dist_eq]
      dsimp [v_ext, linearTimeRHS]
      change max |p.2 - q.2|
        |(c₁ (proj t) * p.1 + c₂ (proj t) * p.2 + b (proj t)) -
         (c₁ (proj t) * q.1 + c₂ (proj t) * q.2 + b (proj t))| ≤
        K_val * max |p.1 - q.1| |p.2 - q.2|
      have hc1_le : |c₁ (proj t)| ≤ max M₁ 0 := by
        have h := hM₁ (proj t) (hproj_mem t)
        dsimp only [Function.comp_apply] at h; rw [Real.norm_eq_abs, abs_abs] at h
        exact h.trans (le_max_left _ _)
      have hc2_le : |c₂ (proj t)| ≤ max M₂ 0 := by
        have h := hM₂ (proj t) (hproj_mem t)
        dsimp only [Function.comp_apply] at h; rw [Real.norm_eq_abs, abs_abs] at h
        exact h.trans (le_max_left _ _)
      have h1_le : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
      have h2_le : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
      have hmax_nn : 0 ≤ max |p.1 - q.1| |p.2 - q.2| := (abs_nonneg _).trans h1_le
      refine max_le ?_ ?_
      · dsimp [K_val]; nlinarith [le_max_right M₁ 0, le_max_right M₂ 0]
      · have heq : (c₁ (proj t) * p.1 + c₂ (proj t) * p.2 + b (proj t)) -
            (c₁ (proj t) * q.1 + c₂ (proj t) * q.2 + b (proj t)) =
            c₁ (proj t) * (p.1 - q.1) + c₂ (proj t) * (p.2 - q.2) := by ring
        rw [heq]
        calc |c₁ (proj t) * (p.1 - q.1) + c₂ (proj t) * (p.2 - q.2)|
          _ ≤ |c₁ (proj t)| * |p.1 - q.1| + |c₂ (proj t)| * |p.2 - q.2| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ max M₁ 0 * max |p.1 - q.1| |p.2 - q.2| +
              max M₂ 0 * max |p.1 - q.1| |p.2 - q.2| := by gcongr
          _ ≤ K_val * max |p.1 - q.1| |p.2 - q.2| := by dsimp [K_val]; nlinarith
    refine ODE_solution_unique hlip
      (fun t ht ↦ (hd₁ t ht).continuousWithinAt)
      (fun t ht ↦ ?_)
      (fun t ht ↦ (hd₂ t ht).continuousWithinAt)
      (fun t ht ↦ ?_)
      h0
    · have hd := HasDerivWithinAt.mono_of_mem_nhdsWithin (hd₁ t ⟨ht.1, ht.2.le⟩)
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
      dsimp [v_ext, linearTimeRHS] at hd ⊢
      rwa [hproj_eq t ⟨ht.1, ht.2.le⟩]
    · have hd := HasDerivWithinAt.mono_of_mem_nhdsWithin (hd₂ t ⟨ht.1, ht.2.le⟩)
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
      dsimp [v_ext, linearTimeRHS] at hd ⊢
      rwa [hproj_eq t ⟨ht.1, ht.2.le⟩]
  choose P_T hP_T0 hP_T using fun n : ℕ ↦ hex_T (n + 1 : ℕ) (by positivity)
  let P_glob (t : ℝ) : ℝ × ℝ :=
    if t < 0 then p₀ + t • linearTimeRHS c₁ c₂ b 0 p₀ else P_T ⌈t⌉₊ t
  have hP_agree : ∀ (n m : ℕ) (t : ℝ),
      t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) → t ∈ Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) →
      P_T n t = P_T m t := by
    intro n m t htn htm
    rcases le_total n m with hnm | hmn
    · have hsub : Icc (0 : ℝ) (n + 1 : ℕ) ⊆ Icc 0 (m + 1 : ℕ) :=
        fun s hs ↦ ⟨hs.1, hs.2.trans (by exact_mod_cast Nat.add_le_add_right hnm 1)⟩
      exact huniq (by positivity) ((hP_T0 n).trans (hP_T0 m).symm) (hP_T n)
        (fun s hs ↦ (hP_T m s (hsub hs)).mono hsub) htn
    · have hsub : Icc (0 : ℝ) (m + 1 : ℕ) ⊆ Icc 0 (n + 1 : ℕ) :=
        fun s hs ↦ ⟨hs.1, hs.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩
      exact (huniq (by positivity) ((hP_T0 m).trans (hP_T0 n).symm) (hP_T m)
        (fun s hs ↦ (hP_T n s (hsub hs)).mono hsub) htm).symm
  have hP_glob0 : P_glob 0 = p₀ := by dsimp [P_glob]; simp [hP_T0 0]
  refine ⟨P_glob, hP_glob0, ?_⟩
  intro t ht
  let n : ℕ := ⌈t⌉₊ + 1
  have ht_lt : t < (n + 1 : ℕ) := by
    have hceil : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    dsimp [n]; push_cast; linarith
  have hev_nonneg : P_glob =ᶠ[𝓝[Icc 0 (n + 1 : ℕ)] t] P_T n := by
    rw [eventuallyEq_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    dsimp [P_glob]
    rw [ite_eq_right (not_lt.mpr hs.1)]
    have hs_mem_c : s ∈ Icc (0 : ℝ) (⌈s⌉₊ + 1 : ℕ) := by
      refine ⟨hs.1, ?_⟩
      have : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
      push_cast; linarith
    exact hP_agree ⌈s⌉₊ n s hs_mem_c hs
  have h_eq_t : P_T n t = P_glob t := (hev_nonneg.self_of_nhdsWithin ⟨ht, ht_lt.le⟩).symm
  have hd_within : HasDerivWithinAt (P_T n) (linearTimeRHS c₁ c₂ b t (P_glob t))
      (Icc 0 (n + 1 : ℕ)) t := by
    rw [← h_eq_t]; exact hP_T n t ⟨ht, ht_lt.le⟩
  have hd_glob_within : HasDerivWithinAt P_glob (linearTimeRHS c₁ c₂ b t (P_glob t))
      (Icc 0 (n + 1 : ℕ)) t :=
    hd_within.congr_of_eventuallyEq_of_mem hev_nonneg ⟨ht, ht_lt.le⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hd_left : HasDerivWithinAt P_glob (linearTimeRHS c₁ c₂ b 0 (P_glob 0)) (Iic 0) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ p₀ + s • linearTimeRHS c₁ c₂ b 0 p₀)
          (linearTimeRHS c₁ c₂ b 0 p₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (linearTimeRHS c₁ c₂ b 0 p₀)).const_add p₀
      have hev_left : P_glob =ᶠ[𝓝[Iic 0] 0]
          (fun s : ℝ ↦ p₀ + s • linearTimeRHS c₁ c₂ b 0 p₀) := by
        rw [eventuallyEq_nhdsWithin_iff]
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        rcases lt_or_eq_of_le hs with hlt | rfl
        · dsimp [P_glob]; rw [ite_eq_left hlt]
        · simp [hP_glob0]
      rw [hP_glob0]
      exact hlin.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev_left (le_rfl : (0 : ℝ) ∈ Iic 0)
    have h_union : Iic (0 : ℝ) ∪ Icc 0 (n + 1 : ℕ) = Iic ((n + 1 : ℕ) : ℝ) := by
      ext s; simp only [mem_Iic, mem_Icc, mem_union]
      constructor
      · rintro (h | ⟨_, h⟩)
        · linarith [show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity]
        · exact h
      · intro h; rcases le_total s 0 with hs0 | hs0
        · exact Or.inl hs0
        · exact Or.inr ⟨hs0, h⟩
    have hd_all : HasDerivWithinAt P_glob (linearTimeRHS c₁ c₂ b 0 (P_glob 0))
        (Iic ((n + 1 : ℕ) : ℝ)) 0 := by
      rw [← h_union]; exact hd_left.union hd_glob_within
    exact hd_all.hasDerivAt (Iic_mem_nhds ht_lt)
  · exact hd_glob_within.hasDerivAt (Icc_mem_nhds ht_pos ht_lt)

/-- Forward global solution `(X(t, x₀, α), V(t, x₀, α))` of the variational system `eq:XV`
with initial condition `(X(0), V(0)) = (0, 0)`. -/
noncomputable def variationalPhaseFlow (f : ℝ → ℝ) (x₀ α : ℝ) : ℝ → ℝ × ℝ :=
  by
    classical
    exact if h : ∃ P : ℝ → ℝ × ℝ, P 0 = (0, 0) ∧
        ∀ t ≥ 0, HasDerivAt P
          (variationalRHS f α (pendulumX f x₀ α t) (pendulumV f x₀ α t) (P t)) t
      then Classical.choose h
      else fun _ ↦ (0, 0)

/-- First variational component `X(t, x₀, α) = ∂x/∂α(t, x₀, α)` (`eq:XV`). -/
noncomputable def variationalX (f : ℝ → ℝ) (x₀ α t : ℝ) : ℝ :=
  (variationalPhaseFlow f x₀ α t).1

/-- Second variational component `V(t, x₀, α) = ∂v/∂α(t, x₀, α)` (`eq:XV`). -/
noncomputable def variationalV (f : ℝ → ℝ) (x₀ α t : ℝ) : ℝ :=
  (variationalPhaseFlow f x₀ α t).2

/-- Existence of the forward variational solution `(variationalX, variationalV)` on `[0, ∞)`
whenever `(pendulumX, pendulumV)` is a forward pendulum solution. -/
theorem exists_forward_variational_sol {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (x₀ α : ℝ)
    (hsol_xv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
        (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t) :
    variationalX f x₀ α 0 = 0 ∧
      variationalV f x₀ α 0 = 0 ∧
      ∀ t ≥ 0,
        HasDerivAt (fun s ↦ (variationalX f x₀ α s, variationalV f x₀ α s))
          (variationalRHS f α (pendulumX f x₀ α t) (pendulumV f x₀ α t)
            (variationalX f x₀ α t, variationalV f x₀ α t)) t := by
  have hex : ∃ P : ℝ → ℝ × ℝ, P 0 = (0, 0) ∧
      ∀ t ≥ 0, HasDerivAt P
        (variationalRHS f α (pendulumX f x₀ α t) (pendulumV f x₀ α t) (P t)) t := by
    let x_ext (t : ℝ) : ℝ := pendulumX f x₀ α (max t 0)
    let v_ext (t : ℝ) : ℝ := pendulumV f x₀ α (max t 0)
    have hx_cont : Continuous x_ext := by
      have h0 : ContinuousOn (pendulumX f x₀ α) (Ici 0) :=
        fun t ht ↦ (hsol_xv t ht).continuousAt.fst.continuousWithinAt
      exact h0.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    have hv_cont : Continuous v_ext := by
      have h0 : ContinuousOn (pendulumV f x₀ α) (Ici 0) :=
        fun t ht ↦ (hsol_xv t ht).continuousAt.snd.continuousWithinAt
      exact h0.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    have hG_cont : Continuous (fun t ↦ variationalCoeff f (x_ext t)) := by
      have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_top
      dsimp [variationalCoeff]; fun_prop
    obtain ⟨P, hP0, hP⟩ := exists_forward_linearTimeRHS
      (c₁ := fun t ↦ -1 + variationalCoeff f (x_ext t))
      (c₂ := fun _ ↦ -2 * α)
      (b := fun t ↦ -2 * v_ext t)
      (by fun_prop) continuous_const (by fun_prop) (0, 0)
    refine ⟨P, hP0, fun t ht ↦ ?_⟩
    have hd := hP t ht
    dsimp [linearTimeRHS, variationalRHS, x_ext, v_ext] at hd ⊢
    rw [max_eq_left ht] at hd
    exact hd.congr_deriv (by ext <;> ring)
  have hspec := Classical.choose_spec hex
  have hflow_eq : variationalPhaseFlow f x₀ α = Classical.choose hex := by
    simp only [variationalPhaseFlow, hex, ↓reduceDIte]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [variationalX]; rw [hflow_eq]; exact congrArg Prod.fst hspec.1
  · dsimp [variationalV]; rw [hflow_eq]; exact congrArg Prod.snd hspec.1
  · intro t ht
    have heq_fn :
        (fun s ↦ (variationalX f x₀ α s, variationalV f x₀ α s)) = Classical.choose hex := by
      ext s <;> simp [variationalX, variationalV, hflow_eq]
    rw [heq_fn, ← hflow_eq]
    convert hspec.2 t ht using 1
    simp [variationalX, variationalV, hflow_eq]

/-- Duhamel variation-of-parameters representation for `(variationalX, variationalV)`
(`main.tex` lines 235–244 and `eqn:var-par2`). -/
theorem variational_eq_duhamel {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {x₀ α : ℝ}
    (hα_neg : -1 < α) (hα1 : α < 1)
    (hsol_xv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
        (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    variationalX f x₀ α t =
      duhamelForcedX α
        (fun s ↦ -2 * pendulumV f x₀ α s +
          variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s) t ∧
    variationalV f x₀ α t =
      duhamelForcedV α
        (fun s ↦ -2 * pendulumV f x₀ α s +
          variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s) t := by
  obtain ⟨hX0, hV0, hsol_XV⟩ := exists_forward_variational_sol hf x₀ α hsol_xv
  let g_ext (s : ℝ) : ℝ :=
    -2 * pendulumV f x₀ α (max s 0) +
      variationalCoeff f (pendulumX f x₀ α (max s 0)) * variationalX f x₀ α (max s 0)
  have hg_cont : Continuous g_ext := by
    have hx_contOn : ContinuousOn (pendulumX f x₀ α) (Ici 0) :=
      fun τ hτ ↦ (hsol_xv τ hτ).continuousAt.fst.continuousWithinAt
    have hv_contOn : ContinuousOn (pendulumV f x₀ α) (Ici 0) :=
      fun τ hτ ↦ (hsol_xv τ hτ).continuousAt.snd.continuousWithinAt
    have hX_contOn : ContinuousOn (variationalX f x₀ α) (Ici 0) :=
      fun τ hτ ↦ (hsol_XV τ hτ).continuousAt.fst.continuousWithinAt
    have hx_cont : Continuous (fun s ↦ pendulumX f x₀ α (max s 0)) :=
      hx_contOn.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    have hv_cont : Continuous (fun s ↦ pendulumV f x₀ α (max s 0)) :=
      hv_contOn.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    have hX_cont : Continuous (fun s ↦ variationalX f x₀ α (max s 0)) :=
      hX_contOn.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_top
    dsimp [g_ext, variationalCoeff]; fun_prop
  have hforced := eq_linear_plus_duhamel_of_forced (T := t) hα_neg hα1 hg_cont hX0 hV0
    (fun s hs ↦ by
      have hd2_raw : HasDerivAt (variationalV f x₀ α)
          ((variationalRHS f α (pendulumX f x₀ α s) (pendulumV f x₀ α s)
            (variationalX f x₀ α s, variationalV f x₀ α s)).2) s :=
        (hsol_XV s hs.1).snd
      have hd2 : HasDerivAt (variationalV f x₀ α)
          (-2 * α * variationalV f x₀ α s - variationalX f x₀ α s + g_ext s) s := by
        dsimp [variationalRHS, g_ext] at hd2_raw ⊢
        rw [max_eq_left hs.1]
        exact hd2_raw.congr_deriv (by ring)
      exact ⟨(hsol_XV s hs.1).fst, hd2⟩) t ⟨ht, le_rfl⟩
  simp only [linearPendulumX_def, linearPendulumV_def, mul_zero, zero_add] at hforced
  rcases hforced with ⟨hX_eq, hV_eq⟩
  have h1 : (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (underdampedFreq α * s) * g_ext s) =
      ∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (underdampedFreq α * s) *
        (-2 * pendulumV f x₀ α s +
          variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s) := by
    apply integral_congr; intro s hs; rw [uIcc_of_le ht] at hs
    dsimp [g_ext]; rw [max_eq_left hs.1]
  have h2 : (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (underdampedFreq α * s) * g_ext s) =
      ∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (underdampedFreq α * s) *
        (-2 * pendulumV f x₀ α s +
          variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s) := by
    apply integral_congr; intro s hs; rw [uIcc_of_le ht] at hs
    dsimp [g_ext]; rw [max_eq_left hs.1]
  simp only [duhamelForcedX_def, duhamelForcedV_def] at hX_eq hV_eq ⊢
  rw [h1, h2] at hX_eq hV_eq
  exact ⟨hX_eq, hV_eq⟩

/-- Explicit convolution integral form of the variational solution (`main.tex` lines 237–243). -/
theorem variational_eq_integral {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {x₀ α : ℝ}
    (hα_neg : -1 < α) (hα1 : α < 1)
    (hsol_xv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
        (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    variationalX f x₀ α t =
      (1 / underdampedFreq α) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-α * (t - s)) * Real.sin (underdampedFreq α * (t - s)) *
            (-2 * pendulumV f x₀ α s +
              variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s) ∧
    variationalV f x₀ α t =
      (1 / underdampedFreq α) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-α * (t - s)) *
            (underdampedFreq α * Real.cos (underdampedFreq α * (t - s)) -
              α * Real.sin (underdampedFreq α * (t - s))) *
            (-2 * pendulumV f x₀ α s +
              variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s) := by
  obtain ⟨_, _, hsol_XV⟩ := exists_forward_variational_sol hf x₀ α hsol_xv
  obtain ⟨hX_d, hV_d⟩ := variational_eq_duhamel hf hα_neg hα1 hsol_xv ht
  let g_ext (s : ℝ) : ℝ :=
    -2 * pendulumV f x₀ α (max s 0) +
      variationalCoeff f (pendulumX f x₀ α (max s 0)) * variationalX f x₀ α (max s 0)
  have hg_cont : Continuous g_ext := by
    have hx_contOn : ContinuousOn (pendulumX f x₀ α) (Ici 0) :=
      fun τ hτ ↦ (hsol_xv τ hτ).continuousAt.fst.continuousWithinAt
    have hv_contOn : ContinuousOn (pendulumV f x₀ α) (Ici 0) :=
      fun τ hτ ↦ (hsol_xv τ hτ).continuousAt.snd.continuousWithinAt
    have hX_contOn : ContinuousOn (variationalX f x₀ α) (Ici 0) :=
      fun τ hτ ↦ (hsol_XV τ hτ).continuousAt.fst.continuousWithinAt
    have hx_cont : Continuous (fun s ↦ pendulumX f x₀ α (max s 0)) :=
      hx_contOn.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    have hv_cont : Continuous (fun s ↦ pendulumV f x₀ α (max s 0)) :=
      hv_contOn.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    have hX_cont : Continuous (fun s ↦ variationalX f x₀ α (max s 0)) :=
      hX_contOn.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_top
    dsimp [g_ext, variationalCoeff]; fun_prop
  have h1 : (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (underdampedFreq α * s) *
      (-2 * pendulumV f x₀ α s +
        variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s)) =
      ∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (underdampedFreq α * s) * g_ext s := by
    apply integral_congr; intro s hs; rw [uIcc_of_le ht] at hs
    dsimp [g_ext]; rw [max_eq_left hs.1]
  have h2 : (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (underdampedFreq α * s) *
      (-2 * pendulumV f x₀ α s +
        variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s)) =
      ∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (underdampedFreq α * s) * g_ext s := by
    apply integral_congr; intro s hs; rw [uIcc_of_le ht] at hs
    dsimp [g_ext]; rw [max_eq_left hs.1]
  simp only [duhamelForcedX_def, duhamelForcedV_def] at hX_d hV_d
  rw [h1, h2] at hX_d hV_d
  change variationalX f x₀ α t = duhamelForcedX α g_ext t at hX_d
  change variationalV f x₀ α t = duhamelForcedV α g_ext t at hV_d
  rw [duhamelForcedX_eq_integral hα_neg hα1 hg_cont t] at hX_d
  rw [duhamelForcedV_eq_integral hα_neg hα1 hg_cont t] at hV_d
  have hint1 :
      (∫ s in (0 : ℝ)..t,
        Real.exp (-α * (t - s)) * Real.sin (underdampedFreq α * (t - s)) * g_ext s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * Real.sin (underdampedFreq α * (t - s)) *
        (-2 * pendulumV f x₀ α s +
          variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s) := by
    apply integral_congr; intro s hs; rw [uIcc_of_le ht] at hs
    dsimp [g_ext]; rw [max_eq_left hs.1]
  have hint2 :
      (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
        (underdampedFreq α * Real.cos (underdampedFreq α * (t - s)) -
          α * Real.sin (underdampedFreq α * (t - s))) * g_ext s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
        (underdampedFreq α * Real.cos (underdampedFreq α * (t - s)) -
          α * Real.sin (underdampedFreq α * (t - s))) *
        (-2 * pendulumV f x₀ α s +
          variationalCoeff f (pendulumX f x₀ α s) * variationalX f x₀ α s) := by
    apply integral_congr; intro s hs; rw [uIcc_of_le ht] at hs
    dsimp [g_ext]; rw [max_eq_left hs.1]
  rw [hint1] at hX_d; rw [hint2] at hV_d
  exact ⟨hX_d, hV_d⟩

/-- Conservative (`α = 0`) convolution integral representation `eqn:var-par2`:
`X(t) = ∫_0^t sin(t - s) * (-2 v(s) + G(x(s)) X(s)) ds`,
`V(t) = ∫_0^t cos(t - s) * (-2 v(s) + G(x(s)) X(s)) ds`. -/
theorem variational_conservative_eq_integral {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {x₀ : ℝ}
    (hsol_xv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ (pendulumX f x₀ 0 s, pendulumV f x₀ 0 s))
        (pendulumRHS f 0 (pendulumX f x₀ 0 t, pendulumV f x₀ 0 t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    variationalX f x₀ 0 t =
      ∫ s in (0 : ℝ)..t, Real.sin (t - s) *
        (-2 * pendulumV f x₀ 0 s +
          variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s) ∧
    variationalV f x₀ 0 t =
      ∫ s in (0 : ℝ)..t, Real.cos (t - s) *
        (-2 * pendulumV f x₀ 0 s +
          variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s) := by
  have h := variational_eq_integral hf (by norm_num) zero_lt_one hsol_xv ht
  have hw : underdampedFreq 0 = 1 := by simp [underdampedFreq_def]
  rw [hw] at h
  simpa using h

/-! ### 2. Differentiability and Continuity with Respect to Damping `α` -/

private theorem pendulum_alpha_taylor_estimates_aux {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {x₀ α T : ℝ} (hα0 : 0 ≤ α) (hT : 0 ≤ T)
    (hstab_x₀ : ∀ β : ℝ, 0 ≤ β →
      pendulumX f x₀ β 0 = x₀ ∧ pendulumV f x₀ β 0 = 0 ∧
      (∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ β s, pendulumV f x₀ β s))
        (pendulumRHS f β (pendulumX f x₀ β t, pendulumV f x₀ β t)) t) ∧
      (∀ t ≥ 0, |pendulumX f x₀ β t| < ε₀ ∧ |pendulumV f x₀ β t| < ε₀)) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ β : ℝ, 0 ≤ β → β ≤ α + 1 → ∀ t ∈ Icc 0 T,
      |pendulumX f x₀ β t - pendulumX f x₀ α t| ≤ C₁ * |β - α| ∧
      |pendulumV f x₀ β t - pendulumV f x₀ α t| ≤ C₁ * |β - α| ∧
      |pendulumX f x₀ β t - pendulumX f x₀ α t - (β - α) * variationalX f x₀ α t| ≤
        C₂ * (β - α) ^ 2 ∧
      |pendulumV f x₀ β t - pendulumV f x₀ α t - (β - α) * variationalV f x₀ α t| ≤
        C₂ * (β - α) ^ 2 := by
  obtain ⟨hx0_α, hv0_α, hsol_α, hbound_α⟩ := hstab_x₀ α hα0
  have h_xf_cinf : ContDiff ℝ ⊤ (fun u : ℝ ↦ u * f u) := contDiff_id.mul hf
  have h_xf_d1 : Differentiable ℝ (fun u : ℝ ↦ u * f u) := h_xf_cinf.differentiable (by simp)
  have h_d1_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv (fun u : ℝ ↦ u * f u)) :=
    (contDiff_infty_iff_deriv.mp (h_xf_cinf.of_le le_top)).2
  have h_xf_d2 : Differentiable ℝ (deriv (fun u : ℝ ↦ u * f u)) :=
    h_d1_cinf.differentiable (by simp)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_abs.comp (h_xf_cinf.continuous_deriv le_top)).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_abs.comp (h_d1_cinf.continuous_deriv (by simp))).continuousOn
  let L₁ : ℝ := max M₁ 0
  let L₂ : ℝ := max M₂ 0
  have hL₁_nn : 0 ≤ L₁ := le_max_right _ _
  have hL₂_nn : 0 ≤ L₂ := le_max_right _ _
  have h_xf_lip : LipschitzOnWith ⟨L₁, hL₁_nn⟩ (fun u : ℝ ↦ u * f u) (Icc (-ε₀) ε₀) := by
    refine (convex_Icc (-ε₀) ε₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ h_xf_d1.differentiableAt) (fun u hu ↦ ?_)
    have hb := hM₁ u hu
    dsimp only [Function.comp_apply] at hb
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans (le_max_left _ _)
  have h_dxf_lip : LipschitzOnWith ⟨L₂, hL₂_nn⟩ (deriv (fun u : ℝ ↦ u * f u)) (Icc (-ε₀) ε₀) := by
    refine (convex_Icc (-ε₀) ε₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ h_xf_d2.differentiableAt) (fun u hu ↦ ?_)
    have hb := hM₂ u hu
    dsimp only [Function.comp_apply] at hb
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans (le_max_left _ _)
  let K : ℝ := 1 + 2 * α + L₁ + 1
  have hK_pos : 0 < K := by positivity
  let C₁ : ℝ := (2 * ε₀) * (Real.exp (K * T) - 1) / K
  have hC₁_nn : 0 ≤ C₁ := by
    have hexp : 1 ≤ Real.exp (K * T) := Real.one_le_exp (by positivity)
    positivity
  let B₂ : ℝ := 2 * C₁ + L₂ * C₁ ^ 2
  let C₂ : ℝ := B₂ * (Real.exp (K * T) - 1) / K
  have hC₂_nn : 0 ≤ C₂ := by
    have hexp : 1 ≤ Real.exp (K * T) := Real.one_le_exp (by positivity)
    positivity
  refine ⟨C₁, hC₁_nn, C₂, hC₂_nn, fun β hβ0 _ t ht ↦ ?_⟩
  obtain ⟨hx0_β, hv0_β, hsol_β, hbound_β⟩ := hstab_x₀ β hβ0
  obtain ⟨hX0, hV0, hsol_XV⟩ := exists_forward_variational_sol hf x₀ α hsol_α
  -- Step 1: Gronwall bound `‖(x_β - x_α, v_β - v_α)‖ ≤ C₁ * |β - α|`
  let e (s : ℝ) : ℝ × ℝ :=
    (pendulumX f x₀ β s - pendulumX f x₀ α s, pendulumV f x₀ β s - pendulumV f x₀ α s)
  have he_bound : ∀ s ∈ Icc 0 T, ‖e s‖ ≤ C₁ * |β - α| := by
    let e' (s : ℝ) : ℝ × ℝ :=
      ((e s).2,
       -2 * α * (e s).2 - (e s).1 - 2 * (β - α) * pendulumV f x₀ β s -
         (pendulumX f x₀ β s * f (pendulumX f x₀ β s) -
           pendulumX f x₀ α s * f (pendulumX f x₀ α s)))
    have hderiv_e : ∀ s : ℝ, 0 ≤ s → HasDerivAt e (e' s) s := by
      intro s hs0
      have hxβ_d : HasDerivAt (fun τ ↦ pendulumX f x₀ β τ)
          (pendulumRHS f β (pendulumX f x₀ β s, pendulumV f x₀ β s)).1 s :=
        (hsol_β s hs0).fst
      have hxα_d : HasDerivAt (fun τ ↦ pendulumX f x₀ α τ)
          (pendulumRHS f α (pendulumX f x₀ α s, pendulumV f x₀ α s)).1 s :=
        (hsol_α s hs0).fst
      have hvβ_d : HasDerivAt (fun τ ↦ pendulumV f x₀ β τ)
          (pendulumRHS f β (pendulumX f x₀ β s, pendulumV f x₀ β s)).2 s :=
        (hsol_β s hs0).snd
      have hvα_d : HasDerivAt (fun τ ↦ pendulumV f x₀ α τ)
          (pendulumRHS f α (pendulumX f x₀ α s, pendulumV f x₀ α s)).2 s :=
        (hsol_α s hs0).snd
      have hd1 : HasDerivAt (fun τ ↦ pendulumX f x₀ β τ - pendulumX f x₀ α τ) ((e s).2) s :=
        (hxβ_d.sub hxα_d).congr_deriv (by simp only [e, pendulumRHS_def])
      have hd2 : HasDerivAt (fun τ ↦ pendulumV f x₀ β τ - pendulumV f x₀ α τ) (e' s).2 s :=
        (hvβ_d.sub hvα_d).congr_deriv (by simp only [e, e', pendulumRHS_def]; ring)
      exact hd1.prodMk hd2
    have hgron : ∀ s ∈ Icc 0 T,
        ‖e s‖ ≤ gronwallBound 0 K (2 * ε₀ * |β - α|) (s - 0) := by
      refine norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (f' := e') (K := K)
        (ε := 2 * ε₀ * |β - α|) (a := 0) (b := T)
        (fun s hs ↦ (((hsol_β s hs.1).sub (hsol_α s hs.1)).continuousAt).continuousWithinAt)
        (fun s hs ↦ (hderiv_e s hs.1).hasDerivWithinAt)
        (by simp [e, hx0_β, hx0_α, hv0_β, hv0_α])
        (fun s hs ↦ ?_)
      dsimp [e']
      simp only [Prod.norm_def, Real.norm_eq_abs]
      have hxβ_mem : pendulumX f x₀ β s ∈ Icc (-ε₀) ε₀ := abs_le.mp (hbound_β s hs.1).1.le
      have hxα_mem : pendulumX f x₀ α s ∈ Icc (-ε₀) ε₀ := abs_le.mp (hbound_α s hs.1).1.le
      have hlip_val : |pendulumX f x₀ β s * f (pendulumX f x₀ β s) -
          pendulumX f x₀ α s * f (pendulumX f x₀ α s)| ≤ L₁ * |(e s).1| := by
        have h := h_xf_lip.dist_le_mul (pendulumX f x₀ β s) hxβ_mem (pendulumX f x₀ α s) hxα_mem
        rw [Real.dist_eq, Real.dist_eq] at h
        change |pendulumX f x₀ β s * f (pendulumX f x₀ β s) -
          pendulumX f x₀ α s * f (pendulumX f x₀ α s)| ≤ L₁ * |(e s).1| at h
        exact h
      have hvβ_le : |pendulumV f x₀ β s| ≤ ε₀ := (hbound_β s hs.1).2.le
      have h1_le : |(e s).1| ≤ max |(e s).1| |(e s).2| := le_max_left _ _
      have h2_le : |(e s).2| ≤ max |(e s).1| |(e s).2| := le_max_right _ _
      have hmax_nn : 0 ≤ max |(e s).1| |(e s).2| := (abs_nonneg _).trans h1_le
      refine max_le ?_ ?_
      · dsimp [K]; nlinarith [abs_nonneg (β - α)]
      · have htri1 := abs_sub (-2 * α * (e s).2 - (e s).1 - 2 * (β - α) * pendulumV f x₀ β s)
          (pendulumX f x₀ β s * f (pendulumX f x₀ β s) -
            pendulumX f x₀ α s * f (pendulumX f x₀ α s))
        have htri2 := abs_sub (-2 * α * (e s).2 - (e s).1) (2 * (β - α) * pendulumV f x₀ β s)
        have htri3 := abs_sub (-2 * α * (e s).2) ((e s).1)
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hα0] at htri3
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
        have hv_term : 2 * |β - α| * |pendulumV f x₀ β s| ≤ 2 * |β - α| * ε₀ := by
          gcongr
        dsimp [K]; nlinarith [abs_nonneg (β - α)]
    intro s hs
    have h1 := hgron s hs
    dsimp [gronwallBound] at h1
    split_ifs at h1 with hK0
    · exact absurd hK0 hK_pos.ne'
    · rw [zero_mul, zero_add] at h1
      have hexp_mono : Real.exp (K * (s - 0)) - 1 ≤ Real.exp (K * T) - 1 := by
        have : K * (s - 0) ≤ K * T := by nlinarith [hs.1, hs.2]
        linarith [Real.exp_le_exp.mpr this]
      have hdiv_mono : (Real.exp (K * (s - 0)) - 1) / K ≤ (Real.exp (K * T) - 1) / K :=
        div_le_div_of_nonneg_right hexp_mono hK_pos.le
      have heps_nn : 0 ≤ 2 * ε₀ * |β - α| := by positivity
      dsimp [C₁]
      calc ‖e s‖ ≤ 2 * ε₀ * |β - α| / K * (Real.exp (K * (s - 0)) - 1) := h1
        _ = 2 * ε₀ * |β - α| * ((Real.exp (K * (s - 0)) - 1) / K) := by ring
        _ ≤ 2 * ε₀ * |β - α| * ((Real.exp (K * T) - 1) / K) := by gcongr
        _ = 2 * ε₀ * (Real.exp (K * T) - 1) / K * |β - α| := by ring
  -- Step 2: Gronwall bound on the Taylor remainder `r(s) = e(s) - (β - α) • (X_α(s), V_α(s))`
  let r (s : ℝ) : ℝ × ℝ :=
    (pendulumX f x₀ β s - pendulumX f x₀ α s - (β - α) * variationalX f x₀ α s,
     pendulumV f x₀ β s - pendulumV f x₀ α s - (β - α) * variationalV f x₀ α s)
  have hr_bound : ∀ s ∈ Icc 0 T, ‖r s‖ ≤ C₂ * (β - α) ^ 2 := by
    let r' (s : ℝ) : ℝ × ℝ :=
      ((r s).2,
       -2 * α * (r s).2 + (-1 + variationalCoeff f (pendulumX f x₀ α s)) * (r s).1 -
         2 * (β - α) * (pendulumV f x₀ β s - pendulumV f x₀ α s) -
         (pendulumX f x₀ β s * f (pendulumX f x₀ β s) -
           pendulumX f x₀ α s * f (pendulumX f x₀ α s) +
           variationalCoeff f (pendulumX f x₀ α s) *
             (pendulumX f x₀ β s - pendulumX f x₀ α s)))
    have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt r (r' s) s := by
      intro s hs0
      have hxβ_d : HasDerivAt (fun τ ↦ pendulumX f x₀ β τ)
          (pendulumRHS f β (pendulumX f x₀ β s, pendulumV f x₀ β s)).1 s :=
        (hsol_β s hs0).fst
      have hxα_d : HasDerivAt (fun τ ↦ pendulumX f x₀ α τ)
          (pendulumRHS f α (pendulumX f x₀ α s, pendulumV f x₀ α s)).1 s :=
        (hsol_α s hs0).fst
      have hvβ_d : HasDerivAt (fun τ ↦ pendulumV f x₀ β τ)
          (pendulumRHS f β (pendulumX f x₀ β s, pendulumV f x₀ β s)).2 s :=
        (hsol_β s hs0).snd
      have hvα_d : HasDerivAt (fun τ ↦ pendulumV f x₀ α τ)
          (pendulumRHS f α (pendulumX f x₀ α s, pendulumV f x₀ α s)).2 s :=
        (hsol_α s hs0).snd
      have hX_d : HasDerivAt (fun τ ↦ variationalX f x₀ α τ) (variationalV f x₀ α s) s :=
        (hsol_XV s hs0).fst
      have hV_d : HasDerivAt (fun τ ↦ variationalV f x₀ α τ)
          ((variationalRHS f α (pendulumX f x₀ α s) (pendulumV f x₀ α s)
            (variationalX f x₀ α s, variationalV f x₀ α s)).2) s :=
        (hsol_XV s hs0).snd
      have hd1 : HasDerivAt (fun τ ↦ (r τ).1) ((r s).2) s :=
        ((hxβ_d.sub hxα_d).sub (hX_d.const_mul (β - α))).congr_deriv
          (by simp only [r, pendulumRHS_def])
      have hd2 : HasDerivAt (fun τ ↦ (r τ).2) (r' s).2 s :=
        ((hvβ_d.sub hvα_d).sub (hV_d.const_mul (β - α))).congr_deriv
          (by simp only [r, r', pendulumRHS_def, variationalRHS]; ring)
      exact hd1.prodMk hd2
    have hgron : ∀ s ∈ Icc 0 T,
        ‖r s‖ ≤ gronwallBound 0 K (B₂ * (β - α) ^ 2) (s - 0) := by
      refine norm_le_gronwallBound_of_norm_deriv_right_le (f := r) (f' := r') (K := K)
        (ε := B₂ * (β - α) ^ 2) (a := 0) (b := T)
        (fun s hs ↦ (((hsol_β s hs.1).sub (hsol_α s hs.1)).sub
          ((hsol_XV s hs.1).const_smul (β - α))).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s hs.1).hasDerivWithinAt)
        (by simp [r, hx0_β, hx0_α, hv0_β, hv0_α, hX0, hV0])
        (fun s hs ↦ ?_)
      dsimp [r']
      simp only [Prod.norm_def, Real.norm_eq_abs]
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      have he_s := he_bound s hsT
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at he_s
      have hdx_le : |pendulumX f x₀ β s - pendulumX f x₀ α s| ≤ C₁ * |β - α| :=
        (le_max_left _ _).trans he_s
      have hdv_le : |pendulumV f x₀ β s - pendulumV f x₀ α s| ≤ C₁ * |β - α| :=
        (le_max_right _ _).trans he_s
      have hxα_mem : pendulumX f x₀ α s ∈ Icc (-ε₀) ε₀ := abs_le.mp (hbound_α s hs.1).1.le
      have hG_le : |variationalCoeff f (pendulumX f x₀ α s)| ≤ L₁ := by
        have hderiv_eq : deriv (fun u : ℝ ↦ u * f u) (pendulumX f x₀ α s) =
            -variationalCoeff f (pendulumX f x₀ α s) :=
          (hasDerivAt_mul_self_neg_variationalCoeff
            (hf.differentiable (by simp)).differentiableAt).deriv
        have hb := hM₁ (pendulumX f x₀ α s) hxα_mem
        dsimp only [Function.comp_apply] at hb
        rw [Real.norm_eq_abs, abs_abs, hderiv_eq, abs_neg] at hb
        exact hb.trans (le_max_left _ _)
      -- Quadratic Taylor remainder for `h(u) = u * f(u)` on `[-ε₀, ε₀]`
      have htaylor : |pendulumX f x₀ β s * f (pendulumX f x₀ β s) -
          pendulumX f x₀ α s * f (pendulumX f x₀ α s) +
          variationalCoeff f (pendulumX f x₀ α s) *
            (pendulumX f x₀ β s - pendulumX f x₀ α s)| ≤ L₂ * (C₁ * |β - α|) ^ 2 := by
        set u₀ := pendulumX f x₀ α s
        set u₁ := pendulumX f x₀ β s
        let φ (τ : ℝ) : ℝ := u₀ + τ * (u₁ - u₀)
        have hφ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, φ τ ∈ Icc (-ε₀) ε₀ := by
          intro τ hτ
          have hc := convex_Icc (-ε₀) ε₀ hxα_mem (abs_le.mp (hbound_β s hs.1).1.le)
            (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
          rw [smul_eq_mul, smul_eq_mul] at hc
          have hφ_eq : φ τ = (1 - τ) * u₀ + τ * u₁ := by dsimp [φ]; ring
          rwa [hφ_eq]
        have hftc : u₁ * f u₁ - u₀ * f u₀ =
            ∫ τ in (0 : ℝ)..1, deriv (fun u : ℝ ↦ u * f u) (φ τ) * (u₁ - u₀) := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun τ ↦ φ τ * f (φ τ))
            (fun τ _ ↦ by
              have hdφ : HasDerivAt φ (u₁ - u₀) τ := by
                simpa [φ] using ((hasDerivAt_id τ).mul_const (u₁ - u₀)).const_add u₀
              exact (h_xf_d1.differentiableAt.hasDerivAt).comp τ hdφ)
            (((h_xf_cinf.continuous_deriv le_top).comp (by fun_prop)).mul continuous_const
              |>.intervalIntegrable 0 1)
          simpa [φ] using h.symm
        have hconst_int : -variationalCoeff f u₀ * (u₁ - u₀) =
            ∫ _τ in (0 : ℝ)..1, deriv (fun u : ℝ ↦ u * f u) u₀ * (u₁ - u₀) := by
          have hderiv_eq : deriv (fun u : ℝ ↦ u * f u) u₀ = -variationalCoeff f u₀ :=
            (hasDerivAt_mul_self_neg_variationalCoeff
              (hf.differentiable (by simp)).differentiableAt).deriv
          rw [hderiv_eq, intervalIntegral.integral_const, smul_eq_mul]; ring
        have hdiff_int : u₁ * f u₁ - u₀ * f u₀ + variationalCoeff f u₀ * (u₁ - u₀) =
            ∫ τ in (0 : ℝ)..1,
              (deriv (fun u : ℝ ↦ u * f u) (φ τ) - deriv (fun u : ℝ ↦ u * f u) u₀) *
                (u₁ - u₀) := by
          have hsub : u₁ * f u₁ - u₀ * f u₀ + variationalCoeff f u₀ * (u₁ - u₀) =
              (u₁ * f u₁ - u₀ * f u₀) - (-variationalCoeff f u₀ * (u₁ - u₀)) := by ring
          rw [hsub, hftc, hconst_int, ← intervalIntegral.integral_sub]
          · apply integral_congr; intro τ _; ring
          · exact (((h_xf_cinf.continuous_deriv le_top).comp (by fun_prop)).mul continuous_const
              |>.intervalIntegrable 0 1)
          · exact continuous_const.intervalIntegrable 0 1
        rw [hdiff_int]
        have hbound_int : ‖∫ τ in (0 : ℝ)..1,
            (deriv (fun u : ℝ ↦ u * f u) (φ τ) - deriv (fun u : ℝ ↦ u * f u) u₀) *
              (u₁ - u₀)‖ ≤ (L₂ * |u₁ - u₀| ^ 2) * |(1 : ℝ) - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
          rw [uIoc_of_le zero_le_one] at hτ
          have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
          have hlip2 := h_dxf_lip.dist_le_mul (φ τ) (hφ_mem τ hτ_mem) u₀ hxα_mem
          rw [Real.dist_eq, Real.dist_eq] at hlip2
          have hφ_sub : |φ τ - u₀| ≤ |u₁ - u₀| := by
            have : φ τ - u₀ = τ * (u₁ - u₀) := by dsimp [φ]; ring
            rw [this, abs_mul, abs_of_nonneg hτ_mem.1]
            nlinarith [abs_nonneg (u₁ - u₀), hτ_mem.2]
          rw [Real.norm_eq_abs, abs_mul]
          calc |deriv (fun u ↦ u * f u) (φ τ) - deriv (fun u ↦ u * f u) u₀| * |u₁ - u₀|
            _ ≤ (L₂ * |u₁ - u₀|) * |u₁ - u₀| := by
                gcongr; exact hlip2.trans (mul_le_mul_of_nonneg_left hφ_sub hL₂_nn)
            _ = L₂ * |u₁ - u₀| ^ 2 := by ring
        rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hbound_int
        calc |∫ τ in (0 : ℝ)..1,
              (deriv (fun u ↦ u * f u) (φ τ) - deriv (fun u ↦ u * f u) u₀) * (u₁ - u₀)|
          _ ≤ L₂ * |u₁ - u₀| ^ 2 := hbound_int
          _ ≤ L₂ * (C₁ * |β - α|) ^ 2 := by gcongr
      have h1_le : |(r s).1| ≤ max |(r s).1| |(r s).2| := le_max_left _ _
      have h2_le : |(r s).2| ≤ max |(r s).1| |(r s).2| := le_max_right _ _
      have hmax_nn : 0 ≤ max |(r s).1| |(r s).2| := (abs_nonneg _).trans h1_le
      refine max_le ?_ ?_
      · dsimp [K, B₂]
        have hm1 : 0 ≤ (2 * α + L₁ + 1) * max |(r s).1| |(r s).2| := by positivity
        have hm2 : 0 ≤ (2 * C₁ + L₂ * C₁ ^ 2) * (β - α) ^ 2 := by positivity
        linarith
      · have htri1 := abs_sub (-2 * α * (r s).2 +
          (-1 + variationalCoeff f (pendulumX f x₀ α s)) * (r s).1 -
          2 * (β - α) * (pendulumV f x₀ β s - pendulumV f x₀ α s))
          (pendulumX f x₀ β s * f (pendulumX f x₀ β s) -
            pendulumX f x₀ α s * f (pendulumX f x₀ α s) +
            variationalCoeff f (pendulumX f x₀ α s) *
              (pendulumX f x₀ β s - pendulumX f x₀ α s))
        have htri2 := abs_sub (-2 * α * (r s).2 +
          (-1 + variationalCoeff f (pendulumX f x₀ α s)) * (r s).1)
          (2 * (β - α) * (pendulumV f x₀ β s - pendulumV f x₀ α s))
        have htri3 := abs_add_le (-2 * α * (r s).2)
          ((-1 + variationalCoeff f (pendulumX f x₀ α s)) * (r s).1)
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hα0] at htri3
        rw [abs_mul] at htri3
        have hc1_le : |-1 + variationalCoeff f (pendulumX f x₀ α s)| ≤ 1 + L₁ := by
          have := abs_add_le (-1 : ℝ) (variationalCoeff f (pendulumX f x₀ α s))
          rw [abs_neg, abs_one] at this; linarith
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
        have hsq : (C₁ * |β - α|) ^ 2 = C₁ ^ 2 * (β - α) ^ 2 := by
          rw [mul_pow, sq_abs]
        rw [hsq] at htaylor
        have hlin_v : 2 * |β - α| * |pendulumV f x₀ β s - pendulumV f x₀ α s| ≤
            2 * C₁ * (β - α) ^ 2 := by
          calc 2 * |β - α| * |pendulumV f x₀ β s - pendulumV f x₀ α s|
            _ ≤ 2 * |β - α| * (C₁ * |β - α|) := by gcongr
            _ = 2 * C₁ * |β - α| ^ 2 := by ring
            _ = 2 * C₁ * (β - α) ^ 2 := by rw [sq_abs]
        have hp1 : |-1 + variationalCoeff f (pendulumX f x₀ α s)| * |(r s).1| ≤
            (1 + L₁) * max |(r s).1| |(r s).2| :=
          mul_le_mul hc1_le h1_le (abs_nonneg _) (by positivity)
        have hp2 : α * |(r s).2| ≤ α * max |(r s).1| |(r s).2| :=
          mul_le_mul_of_nonneg_left h2_le hα0
        dsimp [K, B₂]
        linarith [hmax_nn]
    intro s hs
    have h1 := hgron s hs
    dsimp [gronwallBound] at h1
    split_ifs at h1 with hK0
    · exact absurd hK0 hK_pos.ne'
    · rw [zero_mul, zero_add] at h1
      have hexp_mono : Real.exp (K * (s - 0)) - 1 ≤ Real.exp (K * T) - 1 := by
        have : K * (s - 0) ≤ K * T := by nlinarith [hs.1, hs.2]
        linarith [Real.exp_le_exp.mpr this]
      have hdiv_mono : (Real.exp (K * (s - 0)) - 1) / K ≤ (Real.exp (K * T) - 1) / K :=
        div_le_div_of_nonneg_right hexp_mono hK_pos.le
      have heps_nn : 0 ≤ B₂ * (β - α) ^ 2 := by positivity
      dsimp [C₂]
      calc ‖r s‖ ≤ B₂ * (β - α) ^ 2 / K * (Real.exp (K * (s - 0)) - 1) := h1
        _ = B₂ * (β - α) ^ 2 * ((Real.exp (K * (s - 0)) - 1) / K) := by ring
        _ ≤ B₂ * (β - α) ^ 2 * ((Real.exp (K * T) - 1) / K) := by gcongr
        _ = B₂ * (Real.exp (K * T) - 1) / K * (β - α) ^ 2 := by ring
  have he_t := he_bound t ht
  have hr_t := hr_bound t ht
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at he_t hr_t
  exact ⟨(le_max_left _ _).trans he_t, (le_max_right _ _).trans he_t,
    (le_max_left _ _).trans hr_t, (le_max_right _ _).trans hr_t⟩

/-- Quantitative Gronwall Lipschitz and Taylor remainder bounds for `(pendulumX, pendulumV)` with
respect to the damping parameter `α ≥ 0` on `[0, T]`. -/
theorem pendulum_alpha_taylor_estimates {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hf_half : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ 1 / 2) :
    ∃ δ > 0, δ ≤ ε₀ ∧ ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ {α : ℝ}, 0 ≤ α → ∀ {T : ℝ}, 0 ≤ T →
      ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ β : ℝ, 0 ≤ β → β ≤ α + 1 → ∀ t ∈ Icc 0 T,
        |pendulumX f x₀ β t - pendulumX f x₀ α t| ≤ C₁ * |β - α| ∧
        |pendulumV f x₀ β t - pendulumV f x₀ α t| ≤ C₁ * |β - α| ∧
        |pendulumX f x₀ β t - pendulumX f x₀ α t - (β - α) * variationalX f x₀ α t| ≤
          C₂ * (β - α) ^ 2 ∧
        |pendulumV f x₀ β t - pendulumV f x₀ α t - (β - α) * variationalV f x₀ α t| ≤
          C₂ * (β - α) ^ 2 := by
  obtain ⟨δ, hδ, hδ_le, hstab⟩ := exists_forward_pendulum_sol_and_stable hf hε₀ hf_half
  exact ⟨δ, hδ, hδ_le, fun x₀ hx₀ α hα0 T hT ↦
    pendulum_alpha_taylor_estimates_aux hf hε₀ hα0 hT (hstab x₀ hx₀)⟩

private theorem hasDerivWithinAt_pendulumX_alpha_aux {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {x₀ α t : ℝ} (hα0 : 0 ≤ α) (ht : 0 ≤ t)
    (hstab_x₀ : ∀ β : ℝ, 0 ≤ β →
      pendulumX f x₀ β 0 = x₀ ∧ pendulumV f x₀ β 0 = 0 ∧
      (∀ s ≥ 0, HasDerivAt (fun τ ↦ (pendulumX f x₀ β τ, pendulumV f x₀ β τ))
        (pendulumRHS f β (pendulumX f x₀ β s, pendulumV f x₀ β s)) s) ∧
      (∀ s ≥ 0, |pendulumX f x₀ β s| < ε₀ ∧ |pendulumV f x₀ β s| < ε₀)) :
    HasDerivWithinAt (fun β ↦ pendulumX f x₀ β t) (variationalX f x₀ α t) (Ici 0) α := by
  obtain ⟨_, _, C₂, hC₂_nn, hest⟩ :=
    pendulum_alpha_taylor_estimates_aux hf hε₀ hα0 ht hstab_x₀
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim0 : Filter.Tendsto (fun β : ℝ ↦ C₂ * |β - α|)
      (nhdsWithin α (Ici 0 \ {α})) (nhds 0) := by
    have hcont : Continuous (fun β : ℝ ↦ C₂ * |β - α|) :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    simpa using (hcont.tendsto α).mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (α := ℝ) (E := ℝ) ?_ hlim0
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (by linarith : α < α + 1)] with β hβ_lt hβ_mem
  rcases hβ_mem with ⟨hβ0, hβ_ne⟩
  have hne : β - α ≠ 0 := sub_ne_zero.mpr hβ_ne
  rw [Real.norm_eq_abs, slope_def_field]
  have h1 := (hest β hβ0 hβ_lt.le t ⟨ht, le_rfl⟩).2.2.1
  have heq : (pendulumX f x₀ β t - pendulumX f x₀ α t) / (β - α) - variationalX f x₀ α t =
      (pendulumX f x₀ β t - pendulumX f x₀ α t - (β - α) * variationalX f x₀ α t) / (β - α) := by
    field_simp [hne]
  rw [heq, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
  calc |pendulumX f x₀ β t - pendulumX f x₀ α t - (β - α) * variationalX f x₀ α t|
    _ ≤ C₂ * (β - α) ^ 2 := h1
    _ = C₂ * |β - α| * |β - α| := by rw [← sq_abs]; ring

private theorem hasDerivWithinAt_pendulumV_alpha_aux {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {x₀ α t : ℝ} (hα0 : 0 ≤ α) (ht : 0 ≤ t)
    (hstab_x₀ : ∀ β : ℝ, 0 ≤ β →
      pendulumX f x₀ β 0 = x₀ ∧ pendulumV f x₀ β 0 = 0 ∧
      (∀ s ≥ 0, HasDerivAt (fun τ ↦ (pendulumX f x₀ β τ, pendulumV f x₀ β τ))
        (pendulumRHS f β (pendulumX f x₀ β s, pendulumV f x₀ β s)) s) ∧
      (∀ s ≥ 0, |pendulumX f x₀ β s| < ε₀ ∧ |pendulumV f x₀ β s| < ε₀)) :
    HasDerivWithinAt (fun β ↦ pendulumV f x₀ β t) (variationalV f x₀ α t) (Ici 0) α := by
  obtain ⟨_, _, C₂, hC₂_nn, hest⟩ :=
    pendulum_alpha_taylor_estimates_aux hf hε₀ hα0 ht hstab_x₀
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim0 : Filter.Tendsto (fun β : ℝ ↦ C₂ * |β - α|)
      (nhdsWithin α (Ici 0 \ {α})) (nhds 0) := by
    have hcont : Continuous (fun β : ℝ ↦ C₂ * |β - α|) :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    simpa using (hcont.tendsto α).mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (α := ℝ) (E := ℝ) ?_ hlim0
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (by linarith : α < α + 1)] with β hβ_lt hβ_mem
  rcases hβ_mem with ⟨hβ0, hβ_ne⟩
  have hne : β - α ≠ 0 := sub_ne_zero.mpr hβ_ne
  rw [Real.norm_eq_abs, slope_def_field]
  have h1 := (hest β hβ0 hβ_lt.le t ⟨ht, le_rfl⟩).2.2.2
  have heq : (pendulumV f x₀ β t - pendulumV f x₀ α t) / (β - α) - variationalV f x₀ α t =
      (pendulumV f x₀ β t - pendulumV f x₀ α t - (β - α) * variationalV f x₀ α t) / (β - α) := by
    field_simp [hne]
  rw [heq, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
  calc |pendulumV f x₀ β t - pendulumV f x₀ α t - (β - α) * variationalV f x₀ α t|
    _ ≤ C₂ * (β - α) ^ 2 := h1
    _ = C₂ * |β - α| * |β - α| := by rw [← sq_abs]; ring

/-- Partial derivative `∂_α x(t, x₀, α) = X(t, x₀, α)` on `Ici 0` (`eq:XV`). -/
theorem hasDerivWithinAt_pendulumX_alpha {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hf_half : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ 1 / 2) :
    ∃ δ > 0, δ ≤ ε₀ ∧ ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ {α : ℝ}, 0 ≤ α → ∀ {t : ℝ}, 0 ≤ t →
      HasDerivWithinAt (fun β ↦ pendulumX f x₀ β t) (variationalX f x₀ α t) (Ici 0) α := by
  obtain ⟨δ, hδ, hδ_le, hstab⟩ := exists_forward_pendulum_sol_and_stable hf hε₀ hf_half
  exact ⟨δ, hδ, hδ_le, fun x₀ hx₀ α hα0 t ht ↦
    hasDerivWithinAt_pendulumX_alpha_aux hf hε₀ hα0 ht (hstab x₀ hx₀)⟩

/-- Partial derivative `∂_α v(t, x₀, α) = V(t, x₀, α)` on `Ici 0` (`eq:XV`). -/
theorem hasDerivWithinAt_pendulumV_alpha {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hf_half : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ 1 / 2) :
    ∃ δ > 0, δ ≤ ε₀ ∧ ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ {α : ℝ}, 0 ≤ α → ∀ {t : ℝ}, 0 ≤ t →
      HasDerivWithinAt (fun β ↦ pendulumV f x₀ β t) (variationalV f x₀ α t) (Ici 0) α := by
  obtain ⟨δ, hδ, hδ_le, hstab⟩ := exists_forward_pendulum_sol_and_stable hf hε₀ hf_half
  exact ⟨δ, hδ, hδ_le, fun x₀ hx₀ α hα0 t ht ↦
    hasDerivWithinAt_pendulumV_alpha_aux hf hε₀ hα0 ht (hstab x₀ hx₀)⟩

/-- Interior partial derivative `∂_α x(t, x₀, α) = X(t, x₀, α)` for `α > 0`. -/
theorem hasDerivAt_pendulumX_alpha {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hf_half : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ 1 / 2) :
    ∃ δ > 0, δ ≤ ε₀ ∧ ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ {α : ℝ}, 0 < α → ∀ {t : ℝ}, 0 ≤ t →
      HasDerivAt (fun β ↦ pendulumX f x₀ β t) (variationalX f x₀ α t) α := by
  obtain ⟨δ, hδ, hδ_le, hder⟩ := hasDerivWithinAt_pendulumX_alpha hf hε₀ hf_half
  exact ⟨δ, hδ, hδ_le, fun x₀ hx₀ α hα_pos t ht ↦
    (hder x₀ hx₀ hα_pos.le ht).hasDerivAt (Ici_mem_nhds hα_pos)⟩

/-- Interior partial derivative `∂_α v(t, x₀, α) = V(t, x₀, α)` for `α > 0`. -/
theorem hasDerivAt_pendulumV_alpha {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hf_half : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ 1 / 2) :
    ∃ δ > 0, δ ≤ ε₀ ∧ ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ {α : ℝ}, 0 < α → ∀ {t : ℝ}, 0 ≤ t →
      HasDerivAt (fun β ↦ pendulumV f x₀ β t) (variationalV f x₀ α t) α := by
  obtain ⟨δ, hδ, hδ_le, hder⟩ := hasDerivWithinAt_pendulumV_alpha hf hε₀ hf_half
  exact ⟨δ, hδ, hδ_le, fun x₀ hx₀ α hα_pos t ht ↦
    (hder x₀ hx₀ hα_pos.le ht).hasDerivAt (Ici_mem_nhds hα_pos)⟩

end

end Papers.arxiv_2101_09400
