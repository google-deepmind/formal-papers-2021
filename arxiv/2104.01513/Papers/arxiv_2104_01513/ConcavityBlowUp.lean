module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01513.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Levine's Concavity Lemma, Step I Energy-Growth Bounds, and Step II Lifespan Optimization

This module formalizes the analytical blow-up machinery used in the proof of finite-time blow-up
for the constant mean curvature `H`-surface heat flow on a bounded domain `Ω ⊆ ℝ²`:

1. **Levine's concavity blow-up lemma** (`levine_concavity_inv_pow`,
   `levine_concavity_lifespan_le`, `levine_concavity_bound_of_Ico`, `levine_concavity_not_global`,
   `levine_concavity_blowUp`): if a positive function `ψ` on `[0, T)` with `ψ(0) > 0`, `ψ'(0) > 0`
   satisfies `ψ''(t) ψ(t) - (1 + θ) (ψ'(t))² ≥ 0` (`θ > 0`), then `ψ(t)^{-θ}` is concave and
   bounded above by `ψ(0)^{-θ} (1 - θ (ψ'(0)/ψ(0)) t)`, yielding `T ≤ ψ(0) / (θ ψ'(0))` and
   blow-up `ψ(t) → ∞` whenever `ψ` has no finite left-limit at `T`.
2. **Step I Gronwall and Bochner `L²` growth estimates** (`step1_gronwall_lower_bound`,
   `step1_l2NormSq_lower_bound`, `bochner_l2_growth_bound`,
   `not_exists_global_exponential_vs_sqrt`): the exponential lower bound on
   `‖u(t)‖₂² - (6/λ₁) E(u(t))`, the sub-exponential `‖u(t)‖₂ ≤ ‖u₀‖₂ + √(E₀ t)` upper bound
   via Minkowski and Cauchy-Schwarz inequalities, and their contradiction for large `t`.
3. **Step II Levine auxiliary functional and quadratic optimization** (`levineFunctional`,
   `levineFunctionalDeriv`, `hasDerivAt_levineFunctional`, `hasDerivAt_levineFunctionalDeriv`,
   `levine_eta_nonneg`, `sq_doubleIntegral_inner_le`, `levine_concavity_ineq`,
   `step2_optimize_sigma`, `step2_optimize_bound`): the auxiliary functional `F(t)`, its first
   and second derivatives, the Cauchy-Schwarz nonnegativity of `η(t)` giving
   `F(t) F''(t) - (3/2) (F'(t))² ≥ 0`, and the two-step optimization yielding
   `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))`.

## Main declarations

* `Papers.arxiv_2104_01513.levine_concavity_inv_pow`,
  `Papers.arxiv_2104_01513.levine_concavity_lifespan_le`,
  `Papers.arxiv_2104_01513.levine_concavity_blowUp`: Levine's concavity lemma.
* `Papers.arxiv_2104_01513.step1_gronwall_lower_bound`,
  `Papers.arxiv_2104_01513.bochner_l2_growth_bound`,
  `Papers.arxiv_2104_01513.not_exists_global_exponential_vs_sqrt`: Step I ODE/Bochner bounds.
* `Papers.arxiv_2104_01513.levineFunctional`,
  `Papers.arxiv_2104_01513.levine_concavity_ineq`,
  `Papers.arxiv_2104_01513.step2_optimize_bound`: Step II auxiliary functional and upper bound.

## Source correspondence

* Section 2, Lemma 2: `levine_concavity_inv_pow`, `levine_concavity_lifespan_le`,
  `levine_concavity_bound_of_Ico`, `levine_concavity_not_global`, `levine_concavity_blowUp`,
  `levine_concavity_tendsto_atTop`.
* Section 2, Theorem 1 Step I ((2.7)–(2.10) and Minkowski /
  Hölder bound): `step1_gronwall_lower_bound`, `step1_l2NormSq_lower_bound`,
  `bochner_l2_growth_bound`, `not_exists_global_exponential_vs_sqrt`.
* Section 2, Theorem 1 Step II ((2.11)–(2.18)): `levineFunctional`,
  `levineFunctionalDeriv`, `hasDerivAt_levineFunctional`, `hasDerivAt_levineFunctionalDeriv`,
  `levine_eta_nonneg`, `sq_doubleIntegral_inner_le`, `levine_concavity_ineq`,
  `levine_functional_lifespan_le`, `step2_optimize_sigma`, `step2_optimize_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Levine's Concavity Blow-Up Lemma (Section 2, Lemma 2) -/

section LevineConcavity

private lemma levine_inv_pow_deriv_antitone {ψ ψ' ψ'' : ℝ → ℝ} {θ T : ℝ}
    (hθ : 0 < θ)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t) (hψ_cont : ContinuousOn ψ (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ico 0 T))
    (hψ'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ' (ψ'' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    AntitoneOn (fun t ↦ -θ * (ψ t) ^ (-θ - 1) * ψ' t) (Ico 0 T) := by
  let g' : ℝ → ℝ := fun t ↦ -θ * (ψ t) ^ (-θ - 1) * ψ' t
  let g'' : ℝ → ℝ := fun t ↦
    -θ * (ψ t) ^ (-θ - 2) * (ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2)
  have hg'_cont : ContinuousOn g' (Ico 0 T) := by
    refine (continuousOn_const.mul ?_).mul hψ'_cont
    exact ContinuousOn.rpow_const hψ_cont fun t ht ↦ Or.inl (hψ_pos t ht).ne'
  have hg'_deriv : ∀ t ∈ interior (Ico 0 T),
      HasDerivWithinAt g' (g'' t) (interior (Ico 0 T)) t := by
    intro t ht
    rw [interior_Ico] at ht
    have htco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
    have hpos : 0 < ψ t := hψ_pos t htco
    have hrpow : HasDerivAt (fun s ↦ (ψ s) ^ (-θ - 1))
        ((-θ - 1) * (ψ t) ^ (-θ - 1 - 1) * ψ' t) t := by
      have hd := (hψ_deriv t ht).rpow_const (p := -θ - 1) (Or.inl hpos.ne')
      simpa only [mul_assoc, mul_comm (ψ' t)] using hd
    have hmul := HasDerivAt.hasDerivWithinAt (s := interior (Ico 0 T))
      ((hrpow.const_mul (-θ)).mul (hψ'_deriv t ht))
    convert hmul using 1
    have hpow : (ψ t) ^ (-θ - 1) = (ψ t) ^ (-θ - 2) * ψ t := by
      calc (ψ t) ^ (-θ - 1) = (ψ t) ^ ((-θ - 2) + 1) := by ring_nf
        _ = (ψ t) ^ (-θ - 2) * (ψ t) ^ (1 : ℝ) := Real.rpow_add hpos _ _
        _ = (ψ t) ^ (-θ - 2) * ψ t := by rw [Real.rpow_one]
    have hsub : -θ - 1 - 1 = -θ - 2 := by ring
    dsimp only [g'']
    rw [hsub, hpow]
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hg'_cont hg'_deriv ?_
  intro t ht
  rw [interior_Ico] at ht
  have hpow_pos : 0 ≤ (ψ t) ^ (-θ - 2) :=
    (Real.rpow_pos_of_pos (hψ_pos t (Ioo_subset_Ico_self ht)) _).le
  have h1 : 0 ≤ θ * (ψ t) ^ (-θ - 2) * (ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :=
    mul_nonneg (mul_nonneg hθ.le hpow_pos) (hineq t ht)
  dsimp only [g'']
  linarith

/-- Core inverse-power concavity inequality for Levine's lemma (Section 2, Lemma 2): under
`ψ'' ψ - (1 + θ) (ψ')² ≥ 0` on `(0, T)` with `ψ > 0`, `ψ(0) > 0`, the function `ψ(t)^{-θ}`
satisfies `ψ(t)^{-θ} ≤ ψ(0)^{-θ} (1 - (θ ψ'(0) / ψ(0)) t)` for all `t ∈ [0, T)`. -/
theorem levine_concavity_inv_pow {ψ ψ' ψ'' : ℝ → ℝ} {θ T : ℝ}
    (hθ : 0 < θ) (hT : 0 < T) (hψ0 : 0 < ψ 0)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t) (hψ_cont : ContinuousOn ψ (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ico 0 T))
    (hψ'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ' (ψ'' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    ∀ t ∈ Ico 0 T, (ψ t) ^ (-θ) ≤ (ψ 0) ^ (-θ) * (1 - (θ * ψ' 0 / ψ 0) * t) := by
  let g : ℝ → ℝ := fun t ↦ (ψ t) ^ (-θ)
  let g' : ℝ → ℝ := fun t ↦ -θ * (ψ t) ^ (-θ - 1) * ψ' t
  have hg'_anti : AntitoneOn g' (Ico 0 T) :=
    levine_inv_pow_deriv_antitone hθ hψ_pos hψ_cont hψ_deriv hψ'_cont hψ'_deriv hineq
  let h : ℝ → ℝ := fun t ↦ g t - g' 0 * t
  have hh_cont : ContinuousOn h (Ico 0 T) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
    exact ContinuousOn.rpow_const hψ_cont fun t ht ↦ Or.inl (hψ_pos t ht).ne'
  have hh_deriv : ∀ t ∈ interior (Ico 0 T),
      HasDerivWithinAt h (g' t - g' 0) (interior (Ico 0 T)) t := by
    intro t ht
    rw [interior_Ico] at ht
    have hpos : 0 < ψ t := hψ_pos t (Ioo_subset_Ico_self ht)
    have hrpow : HasDerivAt g (g' t) t := by
      have hd := (hψ_deriv t ht).rpow_const (p := -θ) (Or.inl hpos.ne')
      simpa only [g, g', mul_assoc, mul_comm (ψ' t)] using hd
    have hsub_d : HasDerivAt h (g' t - g' 0) t := by
      have hd := hrpow.sub ((hasDerivAt_id t).const_mul (g' 0))
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [h, Pi.sub_apply, id_eq]
      · ring
    exact hsub_d.hasDerivWithinAt
  have hh_anti : AntitoneOn h (Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hh_cont hh_deriv ?_
    intro t ht
    rw [interior_Ico] at ht
    exact sub_nonpos.2 (hg'_anti ⟨le_rfl, hT⟩ (Ioo_subset_Ico_self ht) ht.1.le)
  intro t ht
  have hht : h t ≤ h 0 := hh_anti ⟨le_rfl, hT⟩ ht ht.1
  have h0eq : g' 0 = -(θ * ψ' 0 / ψ 0) * (ψ 0) ^ (-θ) := by
    have hpow : (ψ 0) ^ (-θ - 1) = (ψ 0) ^ (-θ) * (ψ 0)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hψ0, Real.rpow_neg_one]
    dsimp only [g']
    rw [hpow, div_eq_mul_inv]
    ring
  dsimp only [h, g] at hht
  simp only [mul_zero, sub_zero] at hht
  rw [h0eq] at hht
  linarith

/-- Finite-lifespan bound in Levine's concavity lemma (Section 2, Lemma 2): any positive
twice-differentiable solution on `[0, T)` satisfying `ψ'' ψ - (1 + θ) (ψ')² ≥ 0` with `θ > 0`,
`ψ(0) > 0`, and `ψ'(0) > 0` obeys `T ≤ ψ(0) / (θ ψ'(0))`. -/
theorem levine_concavity_lifespan_le {ψ ψ' ψ'' : ℝ → ℝ} {θ T : ℝ}
    (hθ : 0 < θ) (hT : 0 < T) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t) (hψ_cont : ContinuousOn ψ (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ico 0 T))
    (hψ'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ' (ψ'' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    T ≤ ψ 0 / (θ * ψ' 0) := by
  by_contra hlt
  push Not at hlt
  set tstar : ℝ := ψ 0 / (θ * ψ' 0)
  have htstar_pos : 0 < tstar := div_pos hψ0 (mul_pos hθ hψ'0)
  have htstar_mem : tstar ∈ Ico 0 T := ⟨htstar_pos.le, hlt⟩
  have hinv := levine_concavity_inv_pow hθ hT hψ0 hψ_pos hψ_cont hψ_deriv
    hψ'_cont hψ'_deriv hineq tstar htstar_mem
  have hzero : 1 - (θ * ψ' 0 / ψ 0) * tstar = 0 := by
    dsimp only [tstar]
    have hψ0_ne : ψ 0 ≠ 0 := hψ0.ne'
    have hden_ne : θ * ψ' 0 ≠ 0 := (mul_pos hθ hψ'0).ne'
    field_simp
    ring
  rw [hzero, mul_zero] at hinv
  exact absurd (Real.rpow_pos_of_pos (hψ_pos tstar htstar_mem) (-θ)) hinv.not_gt

/-- Pointwise blow-up lower bound in Levine's concavity lemma (Section 2, Lemma 2): on `[0, T)`,
`T ≤ ψ(0) / (θ ψ'(0))` and `ψ(t) ≥ ψ(0) / (1 - (θ ψ'(0) / ψ(0)) t)^{1/θ}`. -/
theorem levine_concavity_bound_of_Ico {ψ ψ' ψ'' : ℝ → ℝ} {θ T : ℝ}
    (hθ : 0 < θ) (hT : 0 < T) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t) (hψ_cont : ContinuousOn ψ (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ico 0 T))
    (hψ'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ' (ψ'' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    T ≤ ψ 0 / (θ * ψ' 0) ∧
      ∀ t ∈ Ico 0 T, ψ 0 / (1 - (θ * ψ' 0 / ψ 0) * t) ^ (1 / θ) ≤ ψ t := by
  have hlife : T ≤ ψ 0 / (θ * ψ' 0) :=
    levine_concavity_lifespan_le hθ hT hψ0 hψ'0 hψ_pos hψ_cont hψ_deriv
      hψ'_cont hψ'_deriv hineq
  refine ⟨hlife, fun t ht ↦ ?_⟩
  have hinv := levine_concavity_inv_pow hθ hT hψ0 hψ_pos hψ_cont hψ_deriv
    hψ'_cont hψ'_deriv hineq t ht
  have hpos_rhs : 0 < 1 - (θ * ψ' 0 / ψ 0) * t := by
    have hlt : t < ψ 0 / (θ * ψ' 0) := ht.2.trans_le hlife
    have hmul : (θ * ψ' 0 / ψ 0) * t < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hψ0]
      exact (lt_div_iff₀' (mul_pos hθ hψ'0)).1 hlt
    linarith
  have hpos_lhs : 0 < (ψ t) ^ (-θ) := Real.rpow_pos_of_pos (hψ_pos t ht) (-θ)
  have hinv_le : ((ψ 0) ^ (-θ) * (1 - (θ * ψ' 0 / ψ 0) * t))⁻¹ ≤ ((ψ t) ^ (-θ))⁻¹ :=
    (inv_le_inv₀ (mul_pos (Real.rpow_pos_of_pos hψ0 (-θ)) hpos_rhs) hpos_lhs).2 hinv
  have hpow_θ : (ψ 0) ^ θ / (1 - (θ * ψ' 0 / ψ 0) * t) ≤ (ψ t) ^ θ := by
    rwa [mul_inv, ← Real.rpow_neg hψ0.le, neg_neg, ← Real.rpow_neg (hψ_pos t ht).le,
      neg_neg, div_eq_mul_inv] at hinv_le
  have hpow_inv := Real.rpow_le_rpow (div_nonneg (Real.rpow_pos_of_pos hψ0 θ).le hpos_rhs.le)
    hpow_θ (one_div_pos.2 hθ).le
  have hL : ((ψ 0) ^ θ / (1 - (θ * ψ' 0 / ψ 0) * t)) ^ (1 / θ) =
      ψ 0 / (1 - (θ * ψ' 0 / ψ 0) * t) ^ (1 / θ) := by
    rw [Real.div_rpow (Real.rpow_pos_of_pos hψ0 θ).le hpos_rhs.le,
      ← Real.rpow_mul hψ0.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
  have hR : ((ψ t) ^ θ) ^ (1 / θ) = ψ t := by
    rw [← Real.rpow_mul (hψ_pos t ht).le, mul_one_div_cancel hθ.ne', Real.rpow_one]
  rwa [hL, hR] at hpow_inv

/-- Nonexistence of global positive solutions under Levine's concavity inequality
(Section 2, Lemma 2). -/
theorem levine_concavity_not_global {ψ ψ' ψ'' : ℝ → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Ici 0, 0 < ψ t) (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ_deriv : ∀ t ∈ Ioi 0, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ici 0))
    (hψ'_deriv : ∀ t ∈ Ioi 0, HasDerivAt ψ' (ψ'' t) t)
    (hineq : ∀ t ∈ Ioi 0, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) : False := by
  set T : ℝ := ψ 0 / (θ * ψ' 0) + 1
  have hT : 0 < T := by positivity
  have hlife := levine_concavity_lifespan_le hθ hT hψ0 hψ'0
    (fun t ht ↦ hψ_pos t ht.1) (hψ_cont.mono Ico_subset_Ici_self)
    (fun t ht ↦ hψ_deriv t ht.1) (hψ'_cont.mono Ico_subset_Ici_self)
    (fun t ht ↦ hψ'_deriv t ht.1) (fun t ht ↦ hineq t ht.1)
  linarith

/-- Strict monotonicity of `ψ` on `[0, T)` in Levine's concavity lemma (Section 2, Lemma 2). -/
theorem levine_concavity_strictMonoOn {ψ ψ' ψ'' : ℝ → ℝ} {θ T : ℝ}
    (hθ : 0 < θ) (hT : 0 < T) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t) (hψ_cont : ContinuousOn ψ (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ico 0 T))
    (hψ'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ' (ψ'' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2) :
    StrictMonoOn ψ (Ico 0 T) := by
  have hg'_anti := levine_inv_pow_deriv_antitone hθ hψ_pos hψ_cont hψ_deriv hψ'_cont
    hψ'_deriv hineq
  have hderiv_pos : ∀ t ∈ interior (Ico 0 T), 0 < deriv ψ t := by
    intro t ht
    rw [interior_Ico] at ht
    have htco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
    rw [(hψ_deriv t ht).deriv]
    have hg'_le : -θ * (ψ t) ^ (-θ - 1) * ψ' t ≤ -θ * (ψ 0) ^ (-θ - 1) * ψ' 0 :=
      hg'_anti ⟨le_rfl, hT⟩ htco ht.1.le
    have hg'0_neg : -θ * (ψ 0) ^ (-θ - 1) * ψ' 0 < 0 := by
      have hp0 : 0 < θ * (ψ 0) ^ (-θ - 1) * ψ' 0 :=
        mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hψ0 _)) hψ'0
      linarith
    have hg't_neg : -θ * (ψ t) ^ (-θ - 1) * ψ' t < 0 := hg'_le.trans_lt hg'0_neg
    have hpt : 0 < θ * (ψ t) ^ (-θ - 1) := mul_pos hθ (Real.rpow_pos_of_pos (hψ_pos t htco) _)
    nlinarith
  exact strictMonoOn_of_deriv_pos (convex_Ico 0 T) hψ_cont hderiv_pos

/-- Blow-up conclusion of Levine's concavity lemma (Section 2, Lemma 2): if `ψ` satisfies
`ψ'' ψ - (1 + θ) (ψ')² ≥ 0` on `[0, T)` with `ψ(0) > 0`, `ψ'(0) > 0`, and admits no finite
left-limit at `T`, then `T ≤ ψ(0) / (θ ψ'(0))` and `ψ(t) → ∞` as `t → T⁻`. -/
theorem levine_concavity_blowUp {ψ ψ' ψ'' : ℝ → ℝ} {θ T : ℝ}
    (hθ : 0 < θ) (hT : 0 < T) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t) (hψ_cont : ContinuousOn ψ (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ico 0 T))
    (hψ'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ' (ψ'' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2)
    (hmax : ¬ ∃ L : ℝ, Tendsto ψ (𝓝[<] T) (𝓝 L)) :
    T ≤ ψ 0 / (θ * ψ' 0) ∧ Tendsto ψ (𝓝[<] T) atTop := by
  have hlife := levine_concavity_lifespan_le hθ hT hψ0 hψ'0 hψ_pos hψ_cont hψ_deriv
    hψ'_cont hψ'_deriv hineq
  have hmono : MonotoneOn ψ (Ico 0 T) :=
    (levine_concavity_strictMonoOn hθ hT hψ0 hψ'0 hψ_pos hψ_cont hψ_deriv hψ'_cont
      hψ'_deriv hineq).monotoneOn
  have hunbdd : ¬ BddAbove (ψ '' Ico 0 T) := by
    intro hbdd
    refine hmax ⟨sSup (ψ '' Ico 0 T), Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    have hne : (ψ '' Ico 0 T).Nonempty := ⟨ψ 0, 0, ⟨le_rfl, hT⟩, rfl⟩
    obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    have ht_mem : t ∈ Ico 0 T := ⟨ht₀.1.trans ht.1.le, ht.2⟩
    have hle1 : ψ t₀ ≤ ψ t := hmono ht₀ ht_mem ht.1.le
    have hle2 : ψ t ≤ sSup (ψ '' Ico 0 T) := le_csSup hbdd ⟨t, ht_mem, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨hlife, Filter.tendsto_atTop.2 fun M ↦ ?_⟩
  rw [not_bddAbove_iff] at hunbdd
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hy⟩ := hunbdd M
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
  exact hy.le.trans (hmono ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1.le)

/-- If `ψ(t)^{-θ} → 0` as `t → T⁻` under Levine's concavity hypotheses on `[0, T)`, then
`T ≤ ψ(0) / (θ ψ'(0))` and `ψ(t) → ∞` as `t → T⁻`. -/
theorem levine_concavity_tendsto_atTop {ψ ψ' ψ'' : ℝ → ℝ} {θ T : ℝ}
    (hθ : 0 < θ) (hT : 0 < T) (hψ0 : 0 < ψ 0) (hψ'0 : 0 < ψ' 0)
    (hψ_pos : ∀ t ∈ Ico 0 T, 0 < ψ t) (hψ_cont : ContinuousOn ψ (Ico 0 T))
    (hψ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : ContinuousOn ψ' (Ico 0 T))
    (hψ'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ψ' (ψ'' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ ψ'' t * ψ t - (1 + θ) * (ψ' t) ^ 2)
    (hlim0 : Tendsto (fun t ↦ (ψ t) ^ (-θ)) (𝓝[<] T) (𝓝 0)) :
    T ≤ ψ 0 / (θ * ψ' 0) ∧ Tendsto ψ (𝓝[<] T) atTop := by
  refine levine_concavity_blowUp hθ hT hψ0 hψ'0 hψ_pos hψ_cont hψ_deriv hψ'_cont
    hψ'_deriv hineq ?_
  rintro ⟨L, hL⟩
  have hmono := (levine_concavity_strictMonoOn hθ hT hψ0 hψ'0 hψ_pos hψ_cont hψ_deriv
    hψ'_cont hψ'_deriv hineq).monotoneOn
  have hL_pos : 0 < L := by
    have h0L : ψ 0 ≤ L := by
      have : NeBot (𝓝[<] T) := nhdsLT_neBot T
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hL ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact hmono ⟨le_rfl, hT⟩ (Ioo_subset_Ico_self ht) ht.1.le
    exact hψ0.trans_le h0L
  have hlim_pow : Tendsto (fun t ↦ (ψ t) ^ (-θ)) (𝓝[<] T) (𝓝 (L ^ (-θ))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hL_pos.ne')).tendsto.comp hL
  have heq : L ^ (-θ) = 0 := tendsto_nhds_unique hlim_pow hlim0
  exact (Real.rpow_pos_of_pos hL_pos (-θ)).ne' heq

end LevineConcavity

/-! ### 2. Step I Gronwall and `L²` Bounds ((2.7)–(2.10)) -/

section StepOne

/-- Step I Gronwall lower bound ((2.9)): if `y' ≥ λ₁ y - 6 e` and
`e' = -d ≤ 0` on `(0, T)`, with `y, e` continuous on `[0, T)`, then
`y(t) - (6 / λ₁) e(t) ≥ (y(0) - (6 / λ₁) e(0)) exp(λ₁ t)` on `[0, T)`. -/
theorem step1_gronwall_lower_bound {y e d y' : ℝ → ℝ} {T lam1 : ℝ}
    (hT : 0 < T) (hlam1 : 0 < lam1)
    (hy_cont : ContinuousOn y (Ico 0 T)) (he_cont : ContinuousOn e (Ico 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (he_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt e (-d t) t)
    (hd_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ d t)
    (hineq : ∀ t ∈ Ioo 0 T, lam1 * y t - 6 * e t ≤ y' t) :
    ∀ t ∈ Ico 0 T, (y 0 - (6 / lam1) * e 0) * Real.exp (lam1 * t) ≤ y t - (6 / lam1) * e t := by
  let w : ℝ → ℝ := fun s ↦ Real.exp (-lam1 * s) * (y s - (6 / lam1) * e s)
  let w' : ℝ → ℝ := fun s ↦
    Real.exp (-lam1 * s) * (y' s + (6 / lam1) * d s - lam1 * (y s - (6 / lam1) * e s))
  have hw_cont : ContinuousOn w (Ico 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hy_cont.sub (continuousOn_const.mul he_cont))
  have hw_deriv : ∀ s ∈ interior (Ico 0 T),
      HasDerivWithinAt w (w' s) (interior (Ico 0 T)) s := by
    intro s hs
    rw [interior_Ico] at hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (-lam1 * r)) (-lam1 * Real.exp (-lam1 * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -lam1 * r) (-lam1) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam1)
      simpa [mul_comm] using hlin.exp
    have hdiff : HasDerivAt (fun r ↦ y r - (6 / lam1) * e r)
        (y' s - (6 / lam1) * (-d s)) s :=
      (hy_deriv s hs).sub ((he_deriv s hs).const_mul (6 / lam1))
    convert (hexp.mul hdiff).hasDerivWithinAt using 1
    dsimp only [w']
    ring
  have hw_mono : MonotoneOn w (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hw_cont hw_deriv ?_
    intro s hs
    rw [interior_Ico] at hs
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hd_term : 0 ≤ (6 / lam1) * d s :=
      mul_nonneg (div_nonneg (by norm_num) hlam1.le) (hd_nonneg s hs)
    have hlam_eq : lam1 * (y s - (6 / lam1) * e s) = lam1 * y s - 6 * e s := by
      field_simp [hlam1.ne']
    linarith [hineq s hs, hlam_eq, hd_term]
  intro t ht
  have hwt : w 0 ≤ w t := hw_mono ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [w] at hwt
  simp only [mul_zero, Real.exp_zero, one_mul] at hwt
  have hmul := mul_le_mul_of_nonneg_left hwt (Real.exp_pos (lam1 * t)).le
  calc (y 0 - (6 / lam1) * e 0) * Real.exp (lam1 * t)
      = Real.exp (lam1 * t) * (y 0 - (6 / lam1) * e 0) := mul_comm _ _
    _ ≤ Real.exp (lam1 * t) * (Real.exp (-lam1 * t) * (y t - (6 / lam1) * e t)) := hmul
    _ = y t - (6 / lam1) * e t := by
        rw [← mul_assoc, ← Real.exp_add, show lam1 * t + -lam1 * t = 0 by ring,
          Real.exp_zero, one_mul]

/-- Step I `L²` exponential lower bound ((2.10)): under the hypotheses of
`step1_gronwall_lower_bound` and `e(t) ≥ 0` on `[0, T)`,
`y(t) ≥ (y(0) - (6 / λ₁) e(0)) exp(λ₁ t)` for all `t ∈ [0, T)`. -/
theorem step1_l2NormSq_lower_bound {y e d y' : ℝ → ℝ} {T lam1 : ℝ}
    (hT : 0 < T) (hlam1 : 0 < lam1)
    (hy_cont : ContinuousOn y (Ico 0 T)) (he_cont : ContinuousOn e (Ico 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (he_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt e (-d t) t)
    (hd_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ d t)
    (hineq : ∀ t ∈ Ioo 0 T, lam1 * y t - 6 * e t ≤ y' t)
    (he_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ e t) :
    ∀ t ∈ Ico 0 T, (y 0 - (6 / lam1) * e 0) * Real.exp (lam1 * t) ≤ y t := by
  intro t ht
  have hg := step1_gronwall_lower_bound hT hlam1 hy_cont he_cont hy_deriv he_deriv
    hd_nonneg hineq t ht
  have he_term : 0 ≤ (6 / lam1) * e t :=
    mul_nonneg (div_nonneg (by norm_num) hlam1.le) (he_nonneg t ht)
  linarith

/-- Global (`[0, ∞)`) form of `step1_l2NormSq_lower_bound` ((2.10)). -/
theorem step1_l2NormSq_lower_bound_Ici {y e d y' : ℝ → ℝ} {lam1 : ℝ}
    (hlam1 : 0 < lam1)
    (hy_cont : ContinuousOn y (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hy_deriv : ∀ t ∈ Ioi 0, HasDerivAt y (y' t) t)
    (he_deriv : ∀ t ∈ Ioi 0, HasDerivAt e (-d t) t)
    (hd_nonneg : ∀ t ∈ Ioi 0, 0 ≤ d t)
    (hineq : ∀ t ∈ Ioi 0, lam1 * y t - 6 * e t ≤ y' t)
    (he_nonneg : ∀ t ∈ Ici 0, 0 ≤ e t) :
    ∀ t ∈ Ici 0, (y 0 - (6 / lam1) * e 0) * Real.exp (lam1 * t) ≤ y t := by
  intro t ht
  have hT : 0 < t + 1 := by linarith [show (0 : ℝ) ≤ t from ht]
  exact step1_l2NormSq_lower_bound hT hlam1 (hy_cont.mono Ico_subset_Ici_self)
    (he_cont.mono Ico_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1)
    (fun s hs ↦ he_deriv s hs.1) (fun s hs ↦ hd_nonneg s hs.1)
    (fun s hs ↦ hineq s hs.1) (fun s hs ↦ he_nonneg s hs.1) t ⟨ht, lt_add_one t⟩

private def sobolevValLpVec {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    PiLp 2 (fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2))

private lemma sobolevValLpVec_sub {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (u v : H10Vec3 Omega) :
    sobolevValLpVec (u - v) = sobolevValLpVec u - sobolevValLpVec v := by
  refine PiLp.ext fun i ↦ ?_
  dsimp only [sobolevValLpVec, PiLp.sub_apply]
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply]
  exact map_sub TauCeti.W1p.valueL _ _

private lemma norm_sobolevValLpVec_sq {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : H10Vec3 Omega) :
    ‖sobolevValLpVec u‖ ^ 2 = l2NormSq u := by
  rw [PiLp.norm_sq_eq_of_L2, l2NormSq_def]
  rfl

private lemma sqrt_l2NormSq_eq {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    √(l2NormSq u) = ‖sobolevValLpVec u‖ := by
  rw [← norm_sobolevValLpVec_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_sobolevValLpVec_le {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : H10Vec3 Omega) :
    ‖sobolevValLpVec u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [norm_sobolevValLpVec_sq, l2NormSq_def, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ‖TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2)‖ ≤
      ‖(u i : TauCeti.W1p volume Omega 2)‖ :=
    TauCeti.W1p.norm_value_le _
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma continuous_sobolevValLpVec {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    Continuous (sobolevValLpVec (Omega := Omega)) := by
  refine Metric.continuous_iff.2 fun u ε hε ↦ ⟨ε, hε, fun v hvu ↦ ?_⟩
  rw [dist_eq_norm] at hvu ⊢
  rw [← sobolevValLpVec_sub]
  exact (norm_sobolevValLpVec_le (v - u)).trans_lt hvu

private lemma sobolevValLpVec_smul {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (c : ℝ) (u : H10Vec3 Omega) :
    sobolevValLpVec (c • u) = c • sobolevValLpVec u := by
  refine PiLp.ext fun i ↦ ?_
  dsimp only [sobolevValLpVec, PiLp.smul_apply]
  have h1 := map_smul
    (TauCeti.W1p.valueL.comp (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL)
    c (u i)
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.valueL_apply] using h1

private lemma hasDerivAt_sobolevValLpVec
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {uSob : ℝ → H10Vec3 Omega} {utSob : H10Vec3 Omega} {s : ℝ}
    (hu : HasDerivAt uSob utSob s) :
    HasDerivAt (fun r ↦ sobolevValLpVec (uSob r)) (sobolevValLpVec utSob) s := by
  rw [hasDerivAt_iff_tendsto] at hu ⊢
  refine squeeze_zero (fun _ ↦ by positivity) (fun r ↦ ?_) hu
  rw [← sobolevValLpVec_smul, ← sobolevValLpVec_sub, ← sobolevValLpVec_sub]
  exact mul_le_mul_of_nonneg_left (norm_sobolevValLpVec_le _) (inv_nonneg.2 (norm_nonneg _))

/-- Bochner/Cauchy-Schwarz `L²` growth bound in Step I: for a differentiable Sobolev trajectory
`(uSob, utSob)` on `[0, T)`,
`‖u(t)‖₂ ≤ ‖u₀‖₂ + √(∫₀ᵗ ‖u_s(s)‖₂² ds) * √t` for every `t ∈ [0, T)`. -/
theorem bochner_l2_growth_bound
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {T : ℝ} (hT : 0 < T) {u₀ : H10Vec3 Omega} {uSob utSob : ℝ → H10Vec3 Omega}
    (hu₀ : uSob 0 = u₀)
    (huSob_cont : ContinuousOn uSob (Ico 0 T))
    (huSob_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt uSob (utSob t) t)
    (hut_int : ∀ t ∈ Ico 0 T, IntegrableOn (fun s ↦ l2NormSq (utSob s)) (Ioc 0 t)) :
    ∀ t ∈ Ico 0 T,
      √(l2NormSq (uSob t)) ≤ √(l2NormSq u₀) +
        √(∫ s in (0 : ℝ)..t, l2NormSq (utSob s)) * √t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hu₀]
  let f : ℝ → _ := fun s ↦ sobolevValLpVec (uSob s)
  let f' : ℝ → _ := fun s ↦ sobolevValLpVec (utSob s)
  have hf_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt f (f' s) s := fun s hs ↦
    hasDerivAt_sobolevValLpVec (huSob_deriv s hs)
  have hnorm_sq (s : ℝ) : ‖f' s‖ ^ 2 = l2NormSq (utSob s) := norm_sobolevValLpVec_sq (utSob s)
  have hstep : ∀ ε ∈ Ioo 0 t,
      √(l2NormSq (uSob t)) ≤ √(l2NormSq (uSob ε)) +
        √(∫ s in (0 : ℝ)..t, l2NormSq (utSob s)) * √(t - ε) := by
    intro ε hε
    have htri : √(l2NormSq (uSob t)) ≤
        √(l2NormSq (uSob ε)) + √(l2NormSq (uSob t - uSob ε)) := by
      rw [sqrt_l2NormSq_eq, sqrt_l2NormSq_eq, sqrt_l2NormSq_eq, sobolevValLpVec_sub]
      calc ‖sobolevValLpVec (uSob t)‖
          = ‖sobolevValLpVec (uSob ε) +
              (sobolevValLpVec (uSob t) - sobolevValLpVec (uSob ε))‖ := by abel_nf
        _ ≤ ‖sobolevValLpVec (uSob ε)‖ +
            ‖sobolevValLpVec (uSob t) - sobolevValLpVec (uSob ε)‖ := norm_add_le _ _
    refine htri.trans (add_le_add_right ?_ (√(l2NormSq (uSob ε))))
    have hf_cont : ContinuousOn f (Icc ε t) :=
      continuous_sobolevValLpVec.comp_continuousOn
        (huSob_cont.mono fun s hs ↦ ⟨hε.1.le.trans hs.1, hs.2.trans_lt ht.2⟩)
    have hf'_ae : deriv f =ᵐ[volume.restrict (Ioc ε t)] f' := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
      filter_upwards [hae_ne] with s hne hs
      have hs_oo : s ∈ Ioo 0 T := ⟨hε.1.trans hs.1, (lt_of_le_of_ne hs.2 hne).trans ht.2⟩
      exact (hf_deriv s hs_oo).deriv
    have hf'_meas : AEStronglyMeasurable f' (volume.restrict (Ioc ε t)) :=
      (aestronglyMeasurable_deriv f _).congr hf'_ae
    have hsq_on : IntegrableOn (fun s ↦ ‖f' s‖ ^ 2) (Ioc ε t) := by
      simpa only [hnorm_sq] using (hut_int t ht).mono_set (Ioc_subset_Ioc_left hε.1.le)
    have hf'_int : IntervalIntegrable f' volume ε t := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le).2 ?_
      have hdom : IntegrableOn (fun s ↦ 1 + ‖f' s‖ ^ 2) (Ioc ε t) :=
        (integrableOn_const measure_Ioc_lt_top.ne).add hsq_on
      refine hdom.mono' hf'_meas (Filter.Eventually.of_forall fun s ↦ ?_)
      nlinarith [sq_nonneg (‖f' s‖ - 1)]
    have hftc : f t - f ε = ∫ s in ε..t, f' s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hf_cont
        (fun s hs ↦ hf_deriv s ⟨hε.1.trans hs.1, hs.2.trans ht.2⟩) hf'_int).symm
    have hnorm_sub : √(l2NormSq (uSob t - uSob ε)) ≤ ∫ s in ε..t, ‖f' s‖ := by
      rw [sqrt_l2NormSq_eq, sobolevValLpVec_sub]
      change ‖f t - f ε‖ ≤ ∫ s in ε..t, ‖f' s‖
      rw [hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hε.2.le
    have hsq_ii : IntervalIntegrable (fun s ↦ ‖f' s‖ ^ 2) volume ε t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le).2 hsq_on
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hε.2.le hsq_ii
    have hmono_int : ∫ s in ε..t, ‖f' s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, l2NormSq (utSob s) := by
      simp_rw [hnorm_sq]
      rw [intervalIntegral.integral_of_le hε.2.le, intervalIntegral.integral_of_le ht_pos.le]
      exact setIntegral_mono_set (hut_int t ht)
        (Filter.Eventually.of_forall fun _ ↦ l2NormSq_nonneg _)
        (Filter.Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioc_left hε.1.le hs)
    refine hnorm_sub.trans (hcs.trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmono_int) (Real.sqrt_nonneg _)
  have hlim_u : Tendsto (fun ε ↦ √(l2NormSq (uSob ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (√(l2NormSq u₀))) := by
    have hu0_tend : Tendsto uSob (𝓝[>] (0 : ℝ)) (𝓝 (uSob 0)) :=
      (huSob_cont 0 ⟨le_rfl, hT⟩).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ico_self))
    have hnorm_tend :=
      (continuous_norm.comp continuous_sobolevValLpVec).continuousAt.tendsto.comp hu0_tend
    simpa only [Function.comp_def, sqrt_l2NormSq_eq, hu₀] using hnorm_tend
  have hlim_rhs : Tendsto
      (fun ε ↦ √(l2NormSq (uSob ε)) +
        √(∫ s in (0 : ℝ)..t, l2NormSq (utSob s)) * √(t - ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (√(l2NormSq u₀) +
        √(∫ s in (0 : ℝ)..t, l2NormSq (utSob s)) * √t)) := by
    have hsub_tend : Tendsto (fun ε : ℝ ↦ √(t - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (√t)) := by
      have h1 : ContinuousAt (fun ε : ℝ ↦ √(t - ε)) 0 :=
        Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim_u.add (tendsto_const_nhds.mul hsub_tend)
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 t := Ioo_mem_nhdsGT ht_pos
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (hev.mono fun ε hε ↦ hstep ε hε)

/-- Asymptotic contradiction between exponential growth and square-root growth in Step I:
for `λ₁ > 0`, `c > 0`, `y₀ ≥ 0`, `E₀ ≥ 0`, eventually `(√y₀ + √(E₀ t))² < c exp(λ₁ t)` as
`t → ∞` (and in particular there exists `t ≥ 0` where this strict inequality holds). -/
theorem not_exists_global_exponential_vs_sqrt {lam1 c y₀ E₀ : ℝ}
    (hlam1 : 0 < lam1) (hc : 0 < c) (hy₀ : 0 ≤ y₀) (hE₀ : 0 ≤ E₀) :
    ∃ t ≥ (0 : ℝ), (√y₀ + √(E₀ * t)) ^ 2 < c * Real.exp (lam1 * t) := by
  let t : ℝ := max 0 ((4 * y₀ + 4 * E₀ + 1) / (c * lam1 ^ 2 / 2) + 1)
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have hden : 0 < c * lam1 ^ 2 / 2 := by positivity
  have ht_ge : (4 * y₀ + 4 * E₀ + 1) / (c * lam1 ^ 2 / 2) < t := by
    dsimp only [t]
    linarith [le_max_right 0 ((4 * y₀ + 4 * E₀ + 1) / (c * lam1 ^ 2 / 2) + 1)]
  have hexp_ge : 1 + lam1 * t + (lam1 * t) ^ 2 / 2 ≤ Real.exp (lam1 * t) := by
    have h := Real.sum_le_exp_of_nonneg (mul_nonneg hlam1.le ht_nonneg) 3
    simpa [Finset.sum_range_succ, Nat.factorial, add_assoc] using h
  have hsqrt_le : (√y₀ + √(E₀ * t)) ^ 2 ≤ 2 * y₀ + 2 * (E₀ * t) := by
    have h1 : (√y₀ + √(E₀ * t)) ^ 2 ≤ 2 * (√y₀ ^ 2 + √(E₀ * t) ^ 2) := by
      nlinarith [sq_nonneg (√y₀ - √(E₀ * t))]
    rw [Real.sq_sqrt hy₀, Real.sq_sqrt (mul_nonneg hE₀ ht_nonneg)] at h1
    linarith
  have hquad : 2 * y₀ + 2 * (E₀ * t) < c * (1 + lam1 * t + (lam1 * t) ^ 2 / 2) := by
    have ht_ge1 : 1 ≤ t := by
      have : 0 ≤ (4 * y₀ + 4 * E₀ + 1) / (c * lam1 ^ 2 / 2) := by positivity
      dsimp only [t]
      linarith [le_max_right 0 ((4 * y₀ + 4 * E₀ + 1) / (c * lam1 ^ 2 / 2) + 1)]
    have hmul : 4 * y₀ + 4 * E₀ + 1 < c * lam1 ^ 2 / 2 * t := (div_lt_iff₀' hden).1 ht_ge
    have hmul2 : (4 * y₀ + 4 * E₀ + 1) * t ≤ c * lam1 ^ 2 / 2 * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hmul.le ht_nonneg]
    have hEt : 2 * E₀ * t ≤ 4 * E₀ * t := by nlinarith [mul_nonneg hE₀ ht_nonneg]
    have hy0t : 2 * y₀ ≤ 4 * y₀ * t := by nlinarith [mul_le_mul_of_nonneg_left ht_ge1 hy₀]
    nlinarith [mul_nonneg hc.le (mul_nonneg hlam1.le ht_nonneg)]
  refine ⟨t, ht_nonneg, hsqrt_le.trans_lt (hquad.trans_le ?_)⟩
  exact mul_le_mul_of_nonneg_left hexp_ge hc.le

end StepOne

/-! ### 3. Step II Auxiliary Functional, Concavity Inequality, and Optimization
((2.11)–(2.18)) -/

section StepTwo

/-- Levine's auxiliary functional ((2.11)):
`F(t) = ∫₀ᵗ y(s) ds + (T - t) y₀ + β (t + σ)²`. -/
def levineFunctional (y : ℝ → ℝ) (T y₀ β σ t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, y s) + (T - t) * y₀ + β * (t + σ) ^ 2

/-- Unfolding equality for `levineFunctional`. -/
theorem levineFunctional_def (y : ℝ → ℝ) (T y₀ β σ t : ℝ) :
    levineFunctional y T y₀ β σ t =
      (∫ s in (0 : ℝ)..t, y s) + (T - t) * y₀ + β * (t + σ) ^ 2 := by rfl

@[simp]
theorem levineFunctional_zero (y : ℝ → ℝ) (T y₀ β σ : ℝ) :
    levineFunctional y T y₀ β σ 0 = T * y₀ + β * σ ^ 2 := by
  simp [levineFunctional_def]

/-- Positivity of `levineFunctional` on `[0, T)` for nonnegative `y` and `y₀ ≥ 0`, `β > 0`,
`σ > 0`. -/
theorem levineFunctional_pos {y : ℝ → ℝ} {T y₀ β σ t : ℝ}
    (hy_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ y s) (hy₀ : 0 ≤ y₀) (hβ : 0 < β) (hσ : 0 < σ)
    (ht : t ∈ Ico 0 T) :
    0 < levineFunctional y T y₀ β σ t := by
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, y s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hy_nonneg s ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hrem_nn : 0 ≤ (T - t) * y₀ := mul_nonneg (sub_nonneg.2 ht.2.le) hy₀
  have hquad_pos : 0 < β * (t + σ) ^ 2 :=
    mul_pos hβ (sq_pos_of_pos (add_pos_of_nonneg_of_pos ht.1 hσ))
  rw [levineFunctional_def]
  linarith

/-- First derivative formula ((2.12)) for `levineFunctional`:
`F'(t) = y(t) - y₀ + 2 β (t + σ)`. -/
def levineFunctionalDeriv (y : ℝ → ℝ) (y₀ β σ t : ℝ) : ℝ :=
  y t - y₀ + 2 * β * (t + σ)

/-- Unfolding equality for `levineFunctionalDeriv`. -/
theorem levineFunctionalDeriv_def (y : ℝ → ℝ) (y₀ β σ t : ℝ) :
    levineFunctionalDeriv y y₀ β σ t = y t - y₀ + 2 * β * (t + σ) := by rfl

@[simp]
theorem levineFunctionalDeriv_zero {y : ℝ → ℝ} {y₀ β σ : ℝ} (hy0 : y 0 = y₀) :
    levineFunctionalDeriv y y₀ β σ 0 = 2 * β * σ := by
  simp [levineFunctionalDeriv_def, hy0]

/-- Continuity of `levineFunctionalDeriv` on `[0, T)` from continuity of `y`. -/
theorem continuousOn_levineFunctionalDeriv {y : ℝ → ℝ} {T y₀ β σ : ℝ}
    (hy_cont : ContinuousOn y (Ico 0 T)) :
    ContinuousOn (levineFunctionalDeriv y y₀ β σ) (Ico 0 T) :=
  (hy_cont.sub continuousOn_const).add
    (continuousOn_const.mul (continuousOn_id.add continuousOn_const))

/-- Continuity of `levineFunctional` on `[0, T)` from continuity of `y`. -/
theorem continuousOn_levineFunctional {y : ℝ → ℝ} {T y₀ β σ : ℝ}
    (hy_cont : ContinuousOn y (Ico 0 T)) :
    ContinuousOn (levineFunctional y T y₀ β σ) (Ico 0 T) := by
  have hint_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, y s) (Ico 0 T) := by
    intro t ht
    obtain ⟨b, htb, hbT⟩ := exists_between ht.2
    have hIcc : Icc 0 b ⊆ Ico 0 T := Icc_subset_Ico_right hbT
    have hint_Icc : IntegrableOn y (uIcc 0 b) volume := by
      rw [uIcc_of_le (ht.1.trans htb.le)]
      exact (hy_cont.mono hIcc).integrableOn_Icc
    have hcont_Icc : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, y r) (Icc 0 b) := by
      simpa only [uIcc_of_le (ht.1.trans htb.le)] using
        intervalIntegral.continuousOn_primitive_interval hint_Icc
    have hcw : ContinuousWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, y r) (Icc 0 b) t :=
      hcont_Icc t ⟨ht.1, htb.le⟩
    have hnhds : Icc 0 b ∈ 𝓝[Ico 0 T] t :=
      mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    exact hcw.mono_of_mem_nhdsWithin hnhds
  refine (hint_cont.add ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).add ?_
  exact continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow 2)

/-- First derivative ((2.12)) of `levineFunctional` on `(0, T)`. -/
theorem hasDerivAt_levineFunctional {y : ℝ → ℝ} {T y₀ β σ t : ℝ}
    (hy_cont : ContinuousOn y (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (levineFunctional y T y₀ β σ) (levineFunctionalDeriv y y₀ β σ t) t := by
  have hint_int : IntervalIntegrable y volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1.le (hy_cont.mono (Icc_subset_Ico_right ht.2))
  have hy_at : ContinuousAt y t :=
    (hy_cont t (Ioo_subset_Ico_self ht)).continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hmeas : StronglyMeasurableAtFilter y (𝓝 t) :=
    ⟨Ioo 0 T, Ioo_mem_nhds ht.1 ht.2,
      (hy_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable isOpen_Ioo.measurableSet⟩
  have h1 : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, y r) (y t) t :=
    intervalIntegral.integral_hasDerivAt_right hint_int hmeas hy_at
  have h2 : HasDerivAt (fun s ↦ (T - s) * y₀) (-y₀) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub T
    simpa using hsub.mul_const y₀
  have h3 : HasDerivAt (fun s ↦ β * (s + σ) ^ 2) (2 * β * (t + σ)) t := by
    have hadd : HasDerivAt (fun s : ℝ ↦ s + σ) 1 t := (hasDerivAt_id t).add_const σ
    have hsq := (hadd.pow 2).const_mul β
    convert hsq using 1
    ring
  have hsum := (h1.add h2).add h3
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [levineFunctional, Pi.add_apply]

/-- Second derivative ((2.13)) of `levineFunctional` on `(0, T)`. -/
theorem hasDerivAt_levineFunctionalDeriv {y : ℝ → ℝ} {y₀ β σ t y't : ℝ}
    (hy_deriv : HasDerivAt y y't t) :
    HasDerivAt (levineFunctionalDeriv y y₀ β σ) (y't + 2 * β) t := by
  have h1 : HasDerivAt (fun s ↦ y s - y₀) y't t := hy_deriv.sub_const y₀
  have h2 : HasDerivAt (fun s ↦ 2 * β * (s + σ)) (2 * β) t := by
    have hadd : HasDerivAt (fun s : ℝ ↦ s + σ) 1 t := (hasDerivAt_id t).add_const σ
    simpa using hadd.const_mul (2 * β)
  exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp only [levineFunctionalDeriv, Pi.add_apply])

/-- Nonnegativity of `η(t)` ((2.14)): if `A, B ≥ 0`, `C² ≤ A B`, and `β ≥ 0`, then
`(C + β r)² ≤ (A + β r²)(B + β)`. -/
theorem levine_eta_nonneg {A B C β r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCS : C ^ 2 ≤ A * B) (hβ : 0 ≤ β) :
    (C + β * r) ^ 2 ≤ (A + β * r ^ 2) * (B + β) := by
  have hquad : 0 ≤ A - 2 * C * r + B * r ^ 2 := by
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · have hC0 : C = 0 := by nlinarith [sq_nonneg C]
      subst hC0
      linarith
    · have hmul : 0 ≤ B * (A - 2 * C * r + B * r ^ 2) := by
        have hid : B * (A - 2 * C * r + B * r ^ 2) = (A * B - C ^ 2) + (B * r - C) ^ 2 := by ring
        rw [hid]
        exact add_nonneg (sub_nonneg.2 hCS) (sq_nonneg _)
      exact nonneg_of_mul_nonneg_right hmul hBpos
  have hexp : (A + β * r ^ 2) * (B + β) - (C + β * r) ^ 2 =
      (A * B - C ^ 2) + β * (A - 2 * C * r + B * r ^ 2) := by ring
  linarith [sub_nonneg.2 hCS, mul_nonneg hβ hquad]

/-- Space-time Cauchy-Schwarz inequality `(∫₀ᵗ ∫_Ω ⟪u, u_t⟫)² ≤ (∫₀ᵗ ‖u‖₂²)(∫₀ᵗ ‖u_t‖₂²)`. -/
theorem sq_doubleIntegral_inner_le
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))} {t : ℝ} (ht : 0 ≤ t)
    {u ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hu_meas : ∀ s ∈ Ioc 0 t,
      AEStronglyMeasurable (u s) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hut_meas : ∀ s ∈ Ioc 0 t,
      AEStronglyMeasurable (ut s) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu_sq : ∀ s ∈ Ioc 0 t,
      IntegrableOn (fun x ↦ ‖u s x‖ ^ 2) (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hut_sq : ∀ s ∈ Ioc 0 t,
      IntegrableOn (fun x ↦ ‖ut s x‖ ^ 2) (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hA_int : IntervalIntegrable
      (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖u s x‖ ^ 2) volume 0 t)
    (hB_int : IntervalIntegrable
      (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2) volume 0 t)
    (hC_int : IntervalIntegrable
      (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u s x, ut s x⟫_ℝ) volume 0 t) :
    (∫ s in (0 : ℝ)..t, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u s x, ut s x⟫_ℝ) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖u s x‖ ^ 2) *
        (∫ s in (0 : ℝ)..t, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let A : ℝ → ℝ := fun s ↦ ∫ x, ‖u s x‖ ^ 2 ∂μ
  let B : ℝ → ℝ := fun s ↦ ∫ x, ‖ut s x‖ ^ 2 ∂μ
  let C : ℝ → ℝ := fun s ↦ ∫ x, ⟪u s x, ut s x⟫_ℝ ∂μ
  have hpt : ∀ s ∈ Ioc 0 t, |C s| ≤ √(A s) * √(B s) := by
    intro s hs
    have hmem_u : MemLp (fun x ↦ ‖u s x‖) 2 μ :=
      (memLp_two_iff_integrable_sq (hu_meas s hs).norm).2 (hu_sq s hs)
    have hmem_ut : MemLp (fun x ↦ ‖ut s x‖) 2 μ :=
      (memLp_two_iff_integrable_sq (hut_meas s hs).norm).2 (hut_sq s hs)
    have hcs_x := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_u hmem_ut
    have hint_mul : Integrable (fun x ↦ ‖u s x‖ * ‖ut s x‖) μ :=
      (hmem_u.integrable_mul hmem_ut)
    have hint_in : Integrable (fun x ↦ ⟪u s x, ut s x⟫_ℝ) μ := by
      refine hint_mul.mono' ((hu_meas s hs).inner (hut_meas s hs)) ?_
      filter_upwards with x
      exact abs_real_inner_le_norm (u s x) (ut s x)
    have habs : |C s| ≤ ∫ x, ‖u s x‖ * ‖ut s x‖ ∂μ := by
      calc |C s| ≤ ∫ x, |⟪u s x, ut s x⟫_ℝ| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, ‖u s x‖ * ‖ut s x‖ ∂μ :=
          integral_mono hint_in.abs hint_mul fun x ↦ abs_real_inner_le_norm (u s x) (ut s x)
    have hsqrt_x : ∫ x, ‖u s x‖ * ‖ut s x‖ ∂μ ≤ √(A s) * √(B s) := by
      have hsq : (∫ x, ‖u s x‖ * ‖ut s x‖ ∂μ) ^ 2 ≤ A s * B s := hcs_x
      have hroot := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hroot
      exact hroot
    exact habs.trans hsqrt_x
  have hmem_A : MemLp (fun s ↦ √(A s)) 2 (volume.restrict (Ioc 0 t)) := by
    have hA_on : IntegrableOn A (Ioc 0 t) := hA_int.1
    rw [memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hA_on.aestronglyMeasurable)]
    refine hA_on.congr_fun ?_ measurableSet_Ioc
    intro s _
    exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hmem_B : MemLp (fun s ↦ √(B s)) 2 (volume.restrict (Ioc 0 t)) := by
    have hB_on : IntegrableOn B (Ioc 0 t) := hB_int.1
    rw [memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hB_on.aestronglyMeasurable)]
    refine hB_on.congr_fun ?_ measurableSet_Ioc
    intro s _
    exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hcs_t := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_A hmem_B
  have hA_eq : ∫ s in Ioc 0 t, √(A s) ^ 2 = ∫ s in (0 : ℝ)..t, A s := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_eq : ∫ s in Ioc 0 t, √(B s) ^ 2 = ∫ s in (0 : ℝ)..t, B s := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hA_eq, hB_eq] at hcs_t
  have hC_abs : |∫ s in (0 : ℝ)..t, C s| ≤ ∫ s in Ioc 0 t, √(A s) * √(B s) := by
    rw [intervalIntegral.integral_of_le ht]
    calc |∫ s in Ioc 0 t, C s| ≤ ∫ s in Ioc 0 t, |C s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioc 0 t, √(A s) * √(B s) :=
        setIntegral_mono_on hC_int.1.abs (hmem_A.integrable_mul hmem_B) measurableSet_Ioc hpt
  calc (∫ s in (0 : ℝ)..t, C s) ^ 2 = |∫ s in (0 : ℝ)..t, C s| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ s in Ioc 0 t, √(A s) * √(B s)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hC_abs 2
    _ ≤ (∫ s in (0 : ℝ)..t, A s) * (∫ s in (0 : ℝ)..t, B s) := hcs_t

/-- Step II differential inequality ((2.14)):
`F(t) F''(t) - (3 / 2) (F'(t))² ≥ 0` on `[0, T)` for `β ∈ (0, (λ₁ y₀ - 6 E₀) / 4]`. -/
theorem levine_concavity_ineq {y : ℝ → ℝ} {T y₀ E₀ lam1 β σ t y't e_t B C : ℝ}
    (ht : t ∈ Ico 0 T) (hy_nn : ∀ s ∈ Ico 0 T, 0 ≤ y s) (hy₀ : 0 ≤ y₀)
    (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hCS : C ^ 2 ≤ (∫ s in (0 : ℝ)..t, y s) * B)
    (hC_eq : 2 * C = y t - y₀)
    (hEI : e_t + B = E₀) (hy_mono : y₀ ≤ y t)
    (hy'_ineq : lam1 * y t - 6 * e_t ≤ y't)
    (hβ_ub : 4 * β ≤ lam1 * y₀ - 6 * E₀) (hlam1 : 0 ≤ lam1) :
    0 ≤ levineFunctional y T y₀ β σ t * (y't + 2 * β) -
      (3 / 2 : ℝ) * (levineFunctionalDeriv y y₀ β σ t) ^ 2 := by
  let A : ℝ := ∫ s in (0 : ℝ)..t, y s
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg ht.1 fun s hs ↦
    hy_nn s ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hF_nn : 0 ≤ levineFunctional y T y₀ β σ t := by
    have hrem : 0 ≤ (T - t) * y₀ := mul_nonneg (sub_nonneg.2 ht.2.le) hy₀
    have hsq : 0 ≤ β * (t + σ) ^ 2 := mul_nonneg hβ (sq_nonneg _)
    rw [levineFunctional_def]
    linarith
  have hF_ge : A + β * (t + σ) ^ 2 ≤ levineFunctional y T y₀ β σ t := by
    have hrem : 0 ≤ (T - t) * y₀ := mul_nonneg (sub_nonneg.2 ht.2.le) hy₀
    rw [levineFunctional_def]
    linarith
  have hF'_eq : levineFunctionalDeriv y y₀ β σ t = 2 * (C + β * (t + σ)) := by
    rw [levineFunctionalDeriv_def]
    linarith
  have hcs_bnd : (3 / 2 : ℝ) * (levineFunctionalDeriv y y₀ β σ t) ^ 2 ≤
      6 * levineFunctional y T y₀ β σ t * (B + β) := by
    rw [hF'_eq]
    have hη := levine_eta_nonneg hA hB hCS hβ (r := t + σ)
    have h1 : (C + β * (t + σ)) ^ 2 ≤ levineFunctional y T y₀ β σ t * (B + β) :=
      hη.trans (mul_le_mul_of_nonneg_right hF_ge (add_nonneg hB hβ))
    nlinarith
  have hcoeff : 0 ≤ (y't + 2 * β) - 6 * (B + β) := by
    have hlam_y : lam1 * y₀ ≤ lam1 * y t := mul_le_mul_of_nonneg_left hy_mono hlam1
    linarith
  have hmul : 0 ≤ levineFunctional y T y₀ β σ t * ((y't + 2 * β) - 6 * (B + β)) :=
    mul_nonneg hF_nn hcoeff
  linarith [hcs_bnd, hmul]

/-- Application of Lemma 2 (`θ = 1 / 2`) to `levineFunctional` on `[0, T)`
((2.15)–(2.16)): if `F F'' - (3/2)(F')² ≥ 0` on `(0, T)` with `y 0 = y₀`, `β > 0`,
`σ > 0`, then `T ≤ 2 * (T * y₀ + β * σ ^ 2) / (2 * β * σ)`. -/
theorem levine_functional_lifespan_le {y y' : ℝ → ℝ} {T y₀ β σ : ℝ}
    (hT : 0 < T) (hy0 : y 0 = y₀) (hy₀ : 0 ≤ y₀) (hβ : 0 < β) (hσ : 0 < σ)
    (hy_nn : ∀ t ∈ Ico 0 T, 0 ≤ y t) (hy_cont : ContinuousOn y (Ico 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hF_cont : ContinuousOn (levineFunctional y T y₀ β σ) (Ico 0 T))
    (hineq : ∀ t ∈ Ioo 0 T,
      0 ≤ levineFunctional y T y₀ β σ t * (y' t + 2 * β) -
        (3 / 2 : ℝ) * (levineFunctionalDeriv y y₀ β σ t) ^ 2) :
    T ≤ 2 * (T * y₀ + β * σ ^ 2) / (2 * β * σ) := by
  let F := levineFunctional y T y₀ β σ
  let F' := levineFunctionalDeriv y y₀ β σ
  let F'' : ℝ → ℝ := fun t ↦ y' t + 2 * β
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have hF0 : 0 < F 0 := by
    dsimp only [F]
    rw [levineFunctional_zero]
    positivity
  have hF'0 : 0 < F' 0 := by
    dsimp only [F']
    rw [levineFunctionalDeriv_zero hy0]
    positivity
  have hlife := levine_concavity_lifespan_le hθ hT hF0 hF'0
    (fun t ht ↦ levineFunctional_pos hy_nn hy₀ hβ hσ ht) hF_cont
    (fun t ht ↦ hasDerivAt_levineFunctional hy_cont ht)
    (continuousOn_levineFunctionalDeriv hy_cont)
    (fun t ht ↦ hasDerivAt_levineFunctionalDeriv (hy_deriv t ht))
    (fun t ht ↦ by
      have h := hineq t ht
      dsimp only [F, F', F'']
      linarith)
  dsimp only [F, F'] at hlife
  rw [levineFunctional_zero, levineFunctionalDeriv_zero hy0] at hlife
  have heq : (T * y₀ + β * σ ^ 2) / ((1 / 2 : ℝ) * (2 * β * σ)) =
      2 * (T * y₀ + β * σ ^ 2) / (2 * β * σ) := by
    field_simp
  rwa [heq] at hlife

/-- Minimality of `4 * y₀ / β` for `β * σ ^ 2 / (β * σ - y₀)` over `σ > y₀ / β`
((2.17)–(2.18)). -/
theorem step2_sigma_quad_min {y₀ β σ : ℝ} (hβ : 0 < β) (hσ : y₀ / β < σ) :
    4 * y₀ / β ≤ β * σ ^ 2 / (β * σ - y₀) := by
  have hden : 0 < β * σ - y₀ := sub_pos.2 ((div_lt_iff₀' hβ).1 hσ)
  rw [div_le_div_iff₀ hβ hden]
  have hid : β * σ ^ 2 * β - 4 * y₀ * (β * σ - y₀) = (β * σ - 2 * y₀) ^ 2 := by ring
  linarith [sq_nonneg (β * σ - 2 * y₀), hid]

/-- Step II optimization over `σ > y₀ / β` ((2.16)–(2.18)): if for every `σ > 0`,
`T ≤ 2 * (T * y₀ + β * σ ^ 2) / (2 * β * σ)`, then `T ≤ 4 * y₀ / β`. -/
theorem step2_optimize_sigma {T y₀ β : ℝ} (hy₀ : 0 < y₀) (hβ : 0 < β)
    (hT_le : ∀ σ > 0, T ≤ 2 * (T * y₀ + β * σ ^ 2) / (2 * β * σ)) :
    T ≤ 4 * y₀ / β := by
  let σ : ℝ := 2 * y₀ / β
  have hσ_pos : 0 < σ := by positivity
  have h1 := hT_le σ hσ_pos
  have hden : 0 < 2 * β * σ := by positivity
  have h2 : T * (2 * β * σ) ≤ 2 * (T * y₀ + β * σ ^ 2) := (le_div_iff₀ hden).1 h1
  have h3 : T * (β * σ - y₀) ≤ β * σ ^ 2 := by linarith
  have hsub : β * σ - y₀ = y₀ := by
    dsimp only [σ]
    field_simp
    ring
  rw [hsub] at h3
  have h4 : T ≤ β * σ ^ 2 / y₀ := (le_div_iff₀ hy₀).2 h3
  have h5 : β * σ ^ 2 / y₀ = 4 * y₀ / β := by
    dsimp only [σ]
    field_simp
    ring
  rwa [h5] at h4

/-- Step II final lifespan upper bound ((2.18) and Theorem 1): choosing
`β = (λ₁ y₀ - 6 E₀) / 4` yields `T ≤ 16 y₀ / (λ₁ y₀ - 6 E₀)`. -/
theorem step2_optimize_bound {T y₀ E₀ lam1 : ℝ}
    (hy₀ : 0 < y₀) (hgap : 0 < lam1 * y₀ - 6 * E₀)
    (hT_le : ∀ β ∈ Ioc 0 ((lam1 * y₀ - 6 * E₀) / 4),
      ∀ σ > 0, T ≤ 2 * (T * y₀ + β * σ ^ 2) / (2 * β * σ)) :
    T ≤ 16 * y₀ / (lam1 * y₀ - 6 * E₀) := by
  let β₀ : ℝ := (lam1 * y₀ - 6 * E₀) / 4
  have hβ₀_pos : 0 < β₀ := by positivity
  have hσ := step2_optimize_sigma hy₀ hβ₀_pos (hT_le β₀ ⟨hβ₀_pos, le_rfl⟩)
  have heq : 4 * y₀ / β₀ = 16 * y₀ / (lam1 * y₀ - 6 * E₀) := by
    dsimp only [β₀]
    field_simp
    ring
  rwa [heq] at hσ

end StepTwo

end Papers.arxiv_2104_01513
