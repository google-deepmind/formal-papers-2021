module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingqing Wu, Xiaobo Zhou, Robert Schober,
   "IRS-Assisted Wireless Powered NOMA: Do We Really Need Different Phase Shifts in DL and UL?",
   arXiv:2102.08739 (v4), https://arxiv.org/abs/2102.08739. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08739.StaticPhaseSufficiency
public import Papers.arxiv_2102_08739.JointOptimization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IRS-Assisted Wireless Powered NOMA: Alternating Optimization and Analytical Insights

Formalization of Section III-C (`Proposed Alternating Optimization Algorithm`, equations
`(11)`--`(13)`) and Section IV-B (`Impact of IRS on WPCNs`) of Qingqing Wu, Xiaobo Zhou, and
Robert Schober, *IRS-Assisted Wireless Powered NOMA: Do We Really Need Different Phase Shifts in
DL and UL?* (arXiv:2102.08739v4), in Lean with standard axioms.

## Main declarations

- Fixed-phase time-allocation subproblem: `channelQuarticSum`, `timeAllocObjective`,
  `staticP1Objective_le_timeAllocObjective`, `timeAllocDeriv`, `hasDerivAt_timeAllocObjective`,
  `concaveOn_timeAllocObjective`, `concaveOn_staticP1Objective_time`,
  `strictAntiOn_deriv_timeAllocObjective`, `continuousOn_timeAllocObjective`,
  `exists_maximizer_timeAllocObjective`, `timeAllocDeriv_eq_zero_of_isMaximizer_timeAllocObjective`,
  `existsUnique_maximizer_timeAllocObjective`.
- Fixed-time phase-shift subproblem `(11)` and SCA surrogate `(12)`--`(13)`:
  `bilinearForm_channelLiftMatrix_eq`, `quadForm_channelLiftMatrix_eq`,
  `quarticChannelGain_eq_matrixForm`, `quarticTermSurrogate`, `quarticTermSurrogate_eq_matrixForm`,
  `quarticTermSurrogate_le`, `quarticSurrogateObj`, `quarticSurrogateObj_le`, `aoPhaseCoeff`,
  `aoAugBeta`, `quarticSurrogateObj_eq_sum_re_aoPhaseCoeff`, `quarticSurrogateObj_eq_matrixForm`,
  `aoOptimalPhaseUpdate`, `isUnitPhase_aoOptimalPhaseUpdate`,
  `aoOptimalPhaseUpdate_maximizes_surrogate`, `quarticChannelGain_le_aoOptimalPhaseUpdate`,
  `not_last_eq_one_of_exp_arg_aoAugBeta`, `aoNormalizedPhaseUpdate`,
  `isUnitPhase_aoNormalizedPhaseUpdate`, `quarticChannelGain_le_aoNormalizedPhaseUpdate`.
- AO existence, monotonicity, and convergence: `IsAOStep`, `staticP1Objective_le_of_isAOStep`,
  `exists_aoStep`, `exists_aoSequence`, `aoSequence_feasible`, `aoSequence_objective_monotone`,
  `aoSequence_objective_tendsto`.
- Section IV-B analytical insights: `hapEnergyConsumption`, `hapEnergyConsumption_mono_in_tau0`,
  `staticP1Objective_mono_in_tau1_of_fixed_tau0`,
  `effectiveChannel_sq_lt_of_harvestedEnergy_le_of_tau0_lt`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2102_08739

/-! ### Subproblem 1: Time Allocation for Fixed IRS Phase Shifts -/

/-- Aggregate normalized quartic channel gain
`γ = ∑_{k=1}^K (P_A η_k |eff_k(v₀)|^4) / σ^2` for fixed phase-shift vector `v₀`. -/
@[expose] noncomputable def channelQuarticSum {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k : Fin K, (PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq

lemma channelQuarticSum_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    channelQuarticSum g hr hd η PA σSq v₀ =
      ∑ k : Fin K, (PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq := rfl

lemma channelQuarticSum_nonneg {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) {η : Fin K → ℝ}
    {PA σSq : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 ≤ σSq)
    (v₀ : EuclideanSpace ℂ (Fin N)) : 0 ≤ channelQuarticSum g hr hd η PA σSq v₀ :=
  Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (mul_nonneg hPA (hη k)) (by positivity)) hσ

/-- Single-variable uplink time-allocation objective `τ₁ * log₂(1 + γ (T_max - τ₁) / τ₁)`. -/
@[expose] noncomputable def timeAllocObjective (γ Tmax τ₁ : ℝ) : ℝ :=
  τ₁ * Real.logb 2 (1 + γ * (Tmax - τ₁) / τ₁)

lemma timeAllocObjective_def (γ Tmax τ₁ : ℝ) :
    timeAllocObjective γ Tmax τ₁ = τ₁ * Real.logb 2 (1 + γ * (Tmax - τ₁) / τ₁) := rfl

@[simp] theorem timeAllocObjective_zero (γ Tmax : ℝ) :
    timeAllocObjective γ Tmax 0 = 0 := by simp [timeAllocObjective_def]

/-- Saturating `τ₀ = T_max - τ₁` identifies `staticP1Objective` with `timeAllocObjective`. -/
theorem staticP1Objective_eq_timeAllocObjective {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₁ : ℝ} (hσ : σSq ≠ 0) (v₀ : EuclideanSpace ℂ (Fin N)) :
    staticP1Objective g hr hd η PA σSq (Tmax - τ₁) τ₁ v₀ =
      timeAllocObjective (channelQuarticSum g hr hd η PA σSq v₀) Tmax τ₁ := by
  by_cases hτ₁ : τ₁ = 0
  · subst hτ₁; simp
  · rw [staticP1Objective_def, timeAllocObjective_def, channelQuarticSum_def]
    congr 3; rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hσ, hτ₁]

/-- Upper bound on `staticP1Objective` by `timeAllocObjective` for any `τ₀ + τ₁ ≤ T_max`. -/
theorem staticP1Objective_le_timeAllocObjective {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hsumT : τ₀ + τ₁ ≤ Tmax)
    (v₀ : EuclideanSpace ℂ (Fin N)) :
    staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀ ≤
      timeAllocObjective (channelQuarticSum g hr hd η PA σSq v₀) Tmax τ₁ := by
  rw [← staticP1Objective_eq_timeAllocObjective g hr hd η hσ.ne' v₀]
  rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
  · simp
  · rw [staticP1Objective_def, staticP1Objective_def]
    have hτ₀_le : τ₀ ≤ Tmax - τ₁ := by linarith
    have hden_pos : 0 < τ₁ * σSq := mul_pos hτ₁_pos hσ
    have hsum_nonneg :
        0 ≤ ∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4 :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg hτ₀ hPA) (hη k)) (by positivity)
    have hpos₁ :
        0 < 1 + (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) /
          (τ₁ * σSq) := by linarith [div_nonneg hsum_nonneg hden_pos.le]
    have hle_arg :
        1 + (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / (τ₁ * σSq) ≤
          1 + (∑ k : Fin K, (Tmax - τ₁) * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) /
            (τ₁ * σSq) := by
      refine add_le_add_right (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_)
        hden_pos.le) 1
      have hfac : 0 ≤ PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4 :=
        mul_nonneg (mul_nonneg hPA (hη k)) (by positivity)
      calc
        τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4
            = τ₀ * (PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) := by ring
        _ ≤ (Tmax - τ₁) * (PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) :=
            mul_le_mul_of_nonneg_right hτ₀_le hfac
        _ = (Tmax - τ₁) * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4 := by ring
    exact mul_le_mul_of_nonneg_left
      ((Real.logb_le_logb one_lt_two hpos₁ (lt_of_lt_of_le hpos₁ hle_arg)).2 hle_arg) hτ₁_pos.le

/-- First derivative of `timeAllocObjective γ Tmax` at `τ₁ > 0`. -/
@[expose] noncomputable def timeAllocDeriv (γ Tmax τ₁ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ * (Tmax - τ₁) / τ₁) -
    (γ * Tmax) / ((τ₁ + γ * (Tmax - τ₁)) * Real.log 2)

lemma timeAllocDeriv_def (γ Tmax τ₁ : ℝ) :
    timeAllocDeriv γ Tmax τ₁ =
      Real.logb 2 (1 + γ * (Tmax - τ₁) / τ₁) -
        (γ * Tmax) / ((τ₁ + γ * (Tmax - τ₁)) * Real.log 2) := rfl

private lemma one_add_div_eq {γ Tmax t : ℝ} (ht : t ≠ 0) :
    1 + γ * (Tmax - t) / t = (t + γ * (Tmax - t)) / t := by field_simp [ht]

private lemma hasDerivAt_linearTime (γ Tmax x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t + γ * (Tmax - t)) (1 - γ) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ γ * (Tmax - t)) (γ * (0 - 1)) x :=
    ((hasDerivAt_const x Tmax).sub (hasDerivAt_id x)).const_mul γ
  convert h1.add h2 using 1; ring

private lemma hasDerivAt_divLinearTime {γ Tmax x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t + γ * (Tmax - t)) / t) (-(γ * Tmax) / x ^ 2) x := by
  refine ((hasDerivAt_linearTime γ Tmax x).div (hasDerivAt_id x) hx).congr_deriv ?_
  dsimp only [id_eq]; field_simp [hx]; ring

private lemma hasDerivAt_timeAllocObjective_aux {γ Tmax τ₁ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hL : τ₁ + γ * (Tmax - τ₁) ≠ 0) :
    HasDerivAt (timeAllocObjective γ Tmax) (timeAllocDeriv γ Tmax τ₁) τ₁ := by
  let u : ℝ → ℝ := fun t ↦ (t + γ * (Tmax - t)) / t
  have hu_ne : u τ₁ ≠ 0 := div_ne_zero hL hτ₁
  have hlog : HasDerivAt (fun t ↦ Real.log (u t))
      (-(γ * Tmax) / (τ₁ * (τ₁ + γ * (Tmax - τ₁)))) τ₁ := by
    refine ((Real.hasDerivAt_log hu_ne).comp τ₁ (hasDerivAt_divLinearTime hτ₁)).congr_deriv ?_
    dsimp [u]; field_simp [hτ₁, hL]
  have hmul : HasDerivAt (fun t ↦ t * Real.log (u t))
      (Real.log (u τ₁) - (γ * Tmax) / (τ₁ + γ * (Tmax - τ₁))) τ₁ := by
    refine ((hasDerivAt_id τ₁).mul hlog).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hτ₁, hL]; ring
  have heq : ∀ᶠ t in nhds τ₁,
      timeAllocObjective γ Tmax t = (t * Real.log (u t)) / Real.log 2 := by
    filter_upwards [eventually_ne_nhds hτ₁] with t ht
    rw [timeAllocObjective_def, Real.logb, one_add_div_eq ht]; dsimp [u]; ring
  refine (hmul.div_const (Real.log 2)).congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [timeAllocDeriv_def, Real.logb, one_add_div_eq hτ₁]; dsimp [u]; rw [sub_div, div_div]

private lemma hasDerivAt_timeAllocDeriv_aux {γ Tmax τ₁ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hL : τ₁ + γ * (Tmax - τ₁) ≠ 0) :
    HasDerivAt (timeAllocDeriv γ Tmax)
      (-(γ * Tmax) ^ 2 / (τ₁ * (τ₁ + γ * (Tmax - τ₁)) ^ 2 * Real.log 2)) τ₁ := by
  let u : ℝ → ℝ := fun t ↦ (t + γ * (Tmax - t)) / t
  have hu_ne : u τ₁ ≠ 0 := div_ne_zero hL hτ₁
  have hlog : HasDerivAt (fun t ↦ Real.log (u t) / Real.log 2)
      ((-(γ * Tmax) / (τ₁ * (τ₁ + γ * (Tmax - τ₁)))) / Real.log 2) τ₁ := by
    refine (((Real.hasDerivAt_log hu_ne).comp τ₁ (hasDerivAt_divLinearTime hτ₁)).div_const
      (Real.log 2)).congr_deriv ?_
    dsimp [u]; field_simp [hτ₁, hL]
  have hden_ne : (τ₁ + γ * (Tmax - τ₁)) * Real.log 2 ≠ 0 :=
    mul_ne_zero hL (Real.log_pos one_lt_two).ne'
  have hterm2 : HasDerivAt (fun t ↦ (γ * Tmax) / ((t + γ * (Tmax - t)) * Real.log 2))
      (-(γ * Tmax) * ((1 - γ) * Real.log 2) / ((τ₁ + γ * (Tmax - τ₁)) * Real.log 2) ^ 2) τ₁ := by
    convert (hasDerivAt_const τ₁ (γ * Tmax)).div
      ((hasDerivAt_linearTime γ Tmax τ₁).mul_const (Real.log 2)) hden_ne using 1; ring
  have heq : ∀ᶠ t in nhds τ₁,
      timeAllocDeriv γ Tmax t =
        Real.log (u t) / Real.log 2 - (γ * Tmax) / ((t + γ * (Tmax - t)) * Real.log 2) := by
    filter_upwards [eventually_ne_nhds hτ₁] with t ht
    rw [timeAllocDeriv_def, Real.logb, one_add_div_eq ht]
  refine (hlog.sub hterm2).congr_of_eventuallyEq heq |>.congr_deriv ?_
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hτ₁, hL, hlog2_ne]; ring

/-- `timeAllocObjective γ Tmax` has derivative `timeAllocDeriv γ Tmax τ₁` on `Set.Ioc 0 Tmax`. -/
theorem hasDerivAt_timeAllocObjective {γ Tmax τ₁ : ℝ} (hγ : 0 ≤ γ)
    (hmem : τ₁ ∈ Set.Ioc 0 Tmax) :
    HasDerivAt (timeAllocObjective γ Tmax) (timeAllocDeriv γ Tmax τ₁) τ₁ := by
  have hL : 0 < τ₁ + γ * (Tmax - τ₁) := by
    have : 0 ≤ γ * (Tmax - τ₁) := mul_nonneg hγ (sub_nonneg.mpr hmem.2); linarith [hmem.1]
  exact hasDerivAt_timeAllocObjective_aux hmem.1.ne' hL.ne'

/-- Concavity of the fixed-phase time-allocation objective on `(0, T_max]`. -/
theorem concaveOn_timeAllocObjective {γ Tmax : ℝ} (hγ : 0 ≤ γ) :
    ConcaveOn ℝ (Set.Ioc 0 Tmax) (timeAllocObjective γ Tmax) := by
  have hL_pos : ∀ x ∈ Set.Ioc 0 Tmax, 0 < x + γ * (Tmax - x) := fun x hx ↦ by
    have : 0 ≤ γ * (Tmax - x) := mul_nonneg hγ (sub_nonneg.mpr hx.2); linarith [hx.1]
  have hdiff1 : DifferentiableOn ℝ (timeAllocObjective γ Tmax) (Set.Ioc 0 Tmax) := fun x hx ↦
    (hasDerivAt_timeAllocObjective hγ hx).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (deriv (timeAllocObjective γ Tmax)) (timeAllocDeriv γ Tmax)
      (Set.Ioo 0 Tmax) := fun x hx ↦ (hasDerivAt_timeAllocObjective hγ ⟨hx.1, hx.2.le⟩).deriv
  have hdiff2 :
      DifferentiableOn ℝ (deriv (timeAllocObjective γ Tmax)) (interior (Set.Ioc 0 Tmax)) := by
    rw [interior_Ioc]
    exact DifferentiableOn.congr (f := timeAllocDeriv γ Tmax) (fun x hx ↦
      (hasDerivAt_timeAllocDeriv_aux hx.1.ne'
        (hL_pos x ⟨hx.1, hx.2.le⟩).ne').differentiableAt.differentiableWithinAt) hderiv_eq
  refine concaveOn_of_deriv2_nonpos (convex_Ioc 0 Tmax) hdiff1.continuousOn
    (hdiff1.mono interior_subset) hdiff2 fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hx' : x ∈ Set.Ioc 0 Tmax := ⟨hx.1, hx.2.le⟩
  have hd1 : HasDerivAt (deriv (timeAllocObjective γ Tmax))
      (-(γ * Tmax) ^ 2 / (x * (x + γ * (Tmax - x)) ^ 2 * Real.log 2)) x :=
    (hasDerivAt_timeAllocDeriv_aux hx'.1.ne' (hL_pos x hx').ne').congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hderiv_eq)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [hd1.deriv]
  have hden : 0 < x * (x + γ * (Tmax - x)) ^ 2 * Real.log 2 :=
    mul_pos (mul_pos hx'.1 (sq_pos_of_pos (hL_pos x hx'))) (Real.log_pos one_lt_two)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hden.le

/-- Strict antitonicity of `timeAllocDeriv γ Tmax` on `(0, T_max]` when `0 < γ` and `0 < T_max`. -/
theorem strictAntiOn_deriv_timeAllocObjective {γ Tmax : ℝ} (hγ : 0 < γ) (hT : 0 < Tmax) :
    StrictAntiOn (timeAllocDeriv γ Tmax) (Set.Ioc 0 Tmax) := by
  have hL_pos : ∀ x ∈ Set.Ioc 0 Tmax, 0 < x + γ * (Tmax - x) := fun x hx ↦ by
    have : 0 ≤ γ * (Tmax - x) := mul_nonneg hγ.le (sub_nonneg.mpr hx.2); linarith [hx.1]
  have hdiff : DifferentiableOn ℝ (timeAllocDeriv γ Tmax) (Set.Ioc 0 Tmax) := fun x hx ↦
    (hasDerivAt_timeAllocDeriv_aux hx.1.ne'
      (hL_pos x hx).ne').differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Tmax) hdiff.continuousOn fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hx' : x ∈ Set.Ioc 0 Tmax := ⟨hx.1, hx.2.le⟩
  rw [(hasDerivAt_timeAllocDeriv_aux hx'.1.ne' (hL_pos x hx').ne').deriv]
  have hden : 0 < x * (x + γ * (Tmax - x)) ^ 2 * Real.log 2 :=
    mul_pos (mul_pos hx'.1 (sq_pos_of_pos (hL_pos x hx'))) (Real.log_pos one_lt_two)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (mul_pos hγ hT))) hden

/-- Continuity of `timeAllocObjective γ Tmax` on `[0, T_max]`. -/
theorem continuousOn_timeAllocObjective {γ Tmax : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ Tmax) :
    ContinuousOn (timeAllocObjective γ Tmax) (Set.Icc 0 Tmax) := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ by simp [timeAllocObjective_def]
  · rcases hT.eq_or_lt with rfl | hT_pos
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
        have hx0 : x = 0 := le_antisymm hx.2 hx.1; subst hx0; simp
    · let L : ℝ → ℝ := fun x ↦ x + γ * (Tmax - x)
      have hL_pos : ∀ x ∈ Set.Icc 0 Tmax, 0 < L x := fun x hx ↦ by
        rcases hx.1.eq_or_lt with rfl | hx_pos
        · dsimp [L]; linarith [mul_pos hγ_pos hT_pos]
        · have : 0 ≤ γ * (Tmax - x) := mul_nonneg hγ_pos.le (sub_nonneg.mpr hx.2)
          dsimp [L]; linarith
      have heq : Set.EqOn (timeAllocObjective γ Tmax)
          (fun x ↦ (x * Real.log (L x) - x * Real.log x) / Real.log 2) (Set.Icc 0 Tmax) := by
        intro x hx; rcases hx.1.eq_or_lt with rfl | hx_pos
        · simp
        · rw [timeAllocObjective_def, Real.logb]
          have h1 : 1 + γ * (Tmax - x) / x = L x / x := by dsimp [L]; field_simp [hx_pos.ne']
          rw [h1, Real.log_div (hL_pos x hx).ne' hx_pos.ne']; ring
      have hcontL : ContinuousOn (fun x ↦ x * Real.log (L x)) (Set.Icc 0 Tmax) :=
        continuousOn_id.mul (Real.continuousOn_log.comp (by fun_prop) fun x hx ↦ (hL_pos x hx).ne')
      exact ((hcontL.sub Real.continuous_mul_log.continuousOn).div_const (Real.log 2)).congr heq

/-- Existence of a global maximizer of `timeAllocObjective γ Tmax` on `[0, T_max]`. -/
theorem exists_maximizer_timeAllocObjective {γ Tmax : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ Tmax) :
    ∃ τ₁ ∈ Set.Icc 0 Tmax, ∀ τ₁' ∈ Set.Icc 0 Tmax,
      timeAllocObjective γ Tmax τ₁' ≤ timeAllocObjective γ Tmax τ₁ := by
  obtain ⟨τ₁, hmem, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT)
    (continuousOn_timeAllocObjective hγ hT)
  exact ⟨τ₁, hmem, fun τ₁' hmem' ↦ hmax hmem'⟩

/-- Joint concavity of `staticP1Objective` in `(τ₀, τ₁)` on `{p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2}`
for fixed IRS phase shifts `v₀` (line 414). -/
theorem concaveOn_staticP1Objective_time {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (v₀ : EuclideanSpace ℂ (Fin N)) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2}
      (fun p ↦ staticP1Objective g hr hd η PA σSq p.1 p.2 v₀) := by
  let s : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2}
  have hs_conv : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hy.2]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.2) (mul_nonneg hb hy.2.le)
  refine ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ := channelQuarticSum g hr hd η PA σSq v₀
  have hγ : 0 ≤ γ := channelQuarticSum_nonneg g hr hd hη hPA hσ.le v₀
  have hobj : ∀ p : ℝ × ℝ, p.2 ≠ 0 →
      staticP1Objective g hr hd η PA σSq p.1 p.2 v₀ =
        p.2 * Real.logb 2 (1 + γ * p.1 / p.2) := by
    intro p hp2
    rw [staticP1Objective_def]
    congr 3
    dsimp [γ]
    rw [channelQuarticSum_def, Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hσ.ne', hp2]
  let z : ℝ × ℝ := a • x + b • y
  have hz : z ∈ s := hs_conv hx hy ha hb hab
  have hz2_pos : 0 < z.2 := hz.2
  let t₁ : ℝ := (a * x.2) / z.2
  let t₂ : ℝ := (b * y.2) / z.2
  have ht₁ : 0 ≤ t₁ := div_nonneg (mul_nonneg ha hx.2.le) hz2_pos.le
  have ht₂ : 0 ≤ t₂ := div_nonneg (mul_nonneg hb hy.2.le) hz2_pos.le
  have ht₁₂ : t₁ + t₂ = 1 := by
    have hz2_eq : z.2 = a * x.2 + b * y.2 := rfl
    dsimp [t₁, t₂]
    rw [← add_div, ← hz2_eq, div_self hz2_pos.ne']
  let u : ℝ := 1 + γ * x.1 / x.2
  let v : ℝ := 1 + γ * y.1 / y.2
  have hu : u ∈ Set.Ioi (0 : ℝ) := by
    change 0 < 1 + γ * x.1 / x.2
    linarith [div_nonneg (mul_nonneg hγ hx.1) hx.2.le]
  have hv : v ∈ Set.Ioi (0 : ℝ) := by
    change 0 < 1 + γ * y.1 / y.2
    linarith [div_nonneg (mul_nonneg hγ hy.1) hy.2.le]
  have hcomb : t₁ * u + t₂ * v = 1 + γ * z.1 / z.2 := by
    have hz1_eq : z.1 = a * x.1 + b * y.1 := rfl
    have hz2_eq : z.2 = a * x.2 + b * y.2 := rfl
    have haz : a * x.2 + b * y.2 ≠ 0 := hz2_eq ▸ hz2_pos.ne'
    dsimp [t₁, t₂, u, v]
    rw [hz1_eq, hz2_eq]
    field_simp [hx.2.ne', hy.2.ne', haz]
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hu hv ht₁ ht₂ ht₁₂
  simp only [smul_eq_mul] at hconc ⊢
  rw [hcomb] at hconc
  rw [hobj x hx.2.ne', hobj y hy.2.ne', hobj z hz2_pos.ne', Real.logb, Real.logb, Real.logb]
  have hscale : 0 < z.2 / Real.log 2 := div_pos hz2_pos (Real.log_pos one_lt_two)
  have hmul := mul_le_mul_of_nonneg_left hconc hscale.le
  have hlhs : (z.2 / Real.log 2) * (t₁ * Real.log u + t₂ * Real.log v) =
      a * (x.2 * (Real.log u / Real.log 2)) + b * (y.2 * (Real.log v / Real.log 2)) := by
    dsimp [t₁, t₂]
    field_simp [hz2_pos.ne', (Real.log_pos one_lt_two).ne']
  have hrhs : (z.2 / Real.log 2) * Real.log (1 + γ * z.1 / z.2) =
      z.2 * (Real.log (1 + γ * z.1 / z.2) / Real.log 2) := by ring
  linarith

/-- Any maximizer of `timeAllocObjective γ Tmax` on `[0, Tmax]` for `0 < γ` and `0 < Tmax` lies
in the interior `(0, Tmax)` and satisfies `timeAllocDeriv γ Tmax τ₁ = 0`. -/
theorem timeAllocDeriv_eq_zero_of_isMaximizer_timeAllocObjective {γ Tmax τ₁ : ℝ}
    (hγ : 0 < γ) (hT : 0 < Tmax) (hmem : τ₁ ∈ Set.Icc 0 Tmax)
    (hmax : ∀ τ₁' ∈ Set.Icc 0 Tmax,
      timeAllocObjective γ Tmax τ₁' ≤ timeAllocObjective γ Tmax τ₁) :
    τ₁ ∈ Set.Ioo 0 Tmax ∧ timeAllocDeriv γ Tmax τ₁ = 0 := by
  have hhalf_mem : Tmax / 2 ∈ Set.Icc 0 Tmax := ⟨by linarith, by linarith⟩
  have hhalf_pos : 0 < timeAllocObjective γ Tmax (Tmax / 2) := by
    rw [timeAllocObjective_def]
    have hdiv : γ * (Tmax - Tmax / 2) / (Tmax / 2) = γ := by
      field_simp [hT.ne']
      ring
    rw [hdiv]
    exact mul_pos (by linarith) (Real.logb_pos one_lt_two (by linarith))
  have hτ₁_pos_val : 0 < timeAllocObjective γ Tmax τ₁ :=
    lt_of_lt_of_le hhalf_pos (hmax (Tmax / 2) hhalf_mem)
  have hne0 : τ₁ ≠ 0 := by
    rintro rfl
    rw [timeAllocObjective_zero] at hτ₁_pos_val
    exact lt_irrefl _ hτ₁_pos_val
  have hneT : τ₁ ≠ Tmax := by
    rintro rfl
    rw [timeAllocObjective_def, sub_self, mul_zero, zero_div, add_zero, Real.logb_one,
      mul_zero] at hτ₁_pos_val
    exact lt_irrefl _ hτ₁_pos_val
  have hIoo : τ₁ ∈ Set.Ioo 0 Tmax :=
    ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hneT⟩
  refine ⟨hIoo, ?_⟩
  have hloc : IsLocalMax (timeAllocObjective γ Tmax) τ₁ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hIoo) fun x hx ↦ hmax x ⟨hx.1.le, hx.2.le⟩
  rw [← (hasDerivAt_timeAllocObjective hγ.le ⟨hIoo.1, hIoo.2.le⟩).deriv]
  exact hloc.deriv_eq_zero

/-- Uniqueness and existence of the global maximizer of `timeAllocObjective γ Tmax` on
`[0, Tmax]` when `0 < γ` and `0 < Tmax` (line 414). -/
theorem existsUnique_maximizer_timeAllocObjective {γ Tmax : ℝ} (hγ : 0 < γ) (hT : 0 < Tmax) :
    ∃! τ₁ : ℝ, τ₁ ∈ Set.Icc 0 Tmax ∧
      ∀ τ₁' ∈ Set.Icc 0 Tmax,
        timeAllocObjective γ Tmax τ₁' ≤ timeAllocObjective γ Tmax τ₁ := by
  obtain ⟨τ₁, hmem₁, hmax₁⟩ := exists_maximizer_timeAllocObjective hγ.le hT.le
  obtain ⟨hIoo₁, hderiv₁⟩ :=
    timeAllocDeriv_eq_zero_of_isMaximizer_timeAllocObjective hγ hT hmem₁ hmax₁
  refine ⟨τ₁, ⟨hmem₁, hmax₁⟩, ?_⟩
  rintro τ₂ ⟨hmem₂, hmax₂⟩
  obtain ⟨hIoo₂, hderiv₂⟩ :=
    timeAllocDeriv_eq_zero_of_isMaximizer_timeAllocObjective hγ hT hmem₂ hmax₂
  exact (strictAntiOn_deriv_timeAllocObjective hγ hT).injOn
    (Set.Ioo_subset_Ioc_self hIoo₂) (Set.Ioo_subset_Ioc_self hIoo₁) (hderiv₂.trans hderiv₁.symm)

/-! ### Subproblem 2: SCA Surrogate and Closed-Form Phase-Shift Update -/

/-- First-order Taylor lower-bound surrogate `(12)` for `|eff_k(v₀)|^4` around `vHat`. -/
@[expose] noncomputable def quarticTermSurrogate {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (vHat v₀ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  4 * ‖effectiveChannel g hr hd k vHat‖ ^ 2 *
    (star (effectiveChannel g hr hd k vHat) * effectiveChannel g hr hd k v₀).re -
    3 * (‖effectiveChannel g hr hd k vHat‖ ^ 2) ^ 2

lemma quarticTermSurrogate_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (vHat v₀ : EuclideanSpace ℂ (Fin N)) :
    quarticTermSurrogate g hr hd k vHat v₀ =
      4 * ‖effectiveChannel g hr hd k vHat‖ ^ 2 *
        (star (effectiveChannel g hr hd k vHat) * effectiveChannel g hr hd k v₀).re -
        3 * (‖effectiveChannel g hr hd k vHat‖ ^ 2) ^ 2 := rfl

@[simp]
theorem quarticTermSurrogate_self {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (vHat : EuclideanSpace ℂ (Fin N)) :
    quarticTermSurrogate g hr hd k vHat vHat = ‖effectiveChannel g hr hd k vHat‖ ^ 4 := by
  rw [quarticTermSurrogate_def]
  have hre : (star (effectiveChannel g hr hd k vHat) * effectiveChannel g hr hd k vHat).re =
      ‖effectiveChannel g hr hd k vHat‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hre]; ring

/-- Global minorization `(12)` of `‖effectiveChannel g hr hd k v₀‖ ^ 4`. -/
theorem quarticTermSurrogate_le {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (vHat v₀ : EuclideanSpace ℂ (Fin N)) :
    quarticTermSurrogate g hr hd k vHat v₀ ≤ ‖effectiveChannel g hr hd k v₀‖ ^ 4 := by
  rw [quarticTermSurrogate_def]
  set z₀ := effectiveChannel g hr hd k vHat
  set z := effectiveChannel g hr hd k v₀
  have hre_le : (star z₀ * z).re ≤ ‖z₀‖ * ‖z‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star])
  have hstep : 4 * ‖z₀‖ ^ 2 * (star z₀ * z).re - 3 * (‖z₀‖ ^ 2) ^ 2 ≤
      4 * ‖z₀‖ ^ 3 * ‖z‖ - 3 * ‖z₀‖ ^ 4 := by
    have hmul : 4 * ‖z₀‖ ^ 2 * (star z₀ * z).re ≤ 4 * ‖z₀‖ ^ 2 * (‖z₀‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left hre_le (by positivity)
    linarith [show 4 * ‖z₀‖ ^ 2 * (‖z₀‖ * ‖z‖) = 4 * ‖z₀‖ ^ 3 * ‖z‖ by ring,
      show (‖z₀‖ ^ 2) ^ 2 = ‖z₀‖ ^ 4 by ring]
  have hpoly : 4 * ‖z₀‖ ^ 3 * ‖z‖ - 3 * ‖z₀‖ ^ 4 ≤ ‖z‖ ^ 4 := by
    have hfac : ‖z‖ ^ 4 - (4 * ‖z₀‖ ^ 3 * ‖z‖ - 3 * ‖z₀‖ ^ 4) =
        (‖z‖ - ‖z₀‖) ^ 2 * (‖z‖ ^ 2 + 2 * ‖z‖ * ‖z₀‖ + 3 * ‖z₀‖ ^ 2) := by ring
    have hnonneg : 0 ≤ (‖z‖ - ‖z₀‖) ^ 2 * (‖z‖ ^ 2 + 2 * ‖z‖ * ‖z₀‖ + 3 * ‖z₀‖ ^ 2) :=
      mul_nonneg (sq_nonneg _)
        (by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖z₀‖, mul_nonneg (norm_nonneg z) (norm_nonneg z₀)])
    linarith
  exact hstep.trans hpoly

/-- Weighted SCA surrogate objective `(13)` for problem `(11)`. -/
@[expose] noncomputable def quarticSurrogateObj {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat v₀ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k : Fin K, α k * quarticTermSurrogate g hr hd k vHat v₀

lemma quarticSurrogateObj_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat v₀ : EuclideanSpace ℂ (Fin N)) :
    quarticSurrogateObj g hr hd α vHat v₀ =
      ∑ k : Fin K, α k * quarticTermSurrogate g hr hd k vHat v₀ := rfl

@[simp] theorem quarticSurrogateObj_self {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) :
    quarticSurrogateObj g hr hd α vHat vHat = quarticChannelGain g hr hd α vHat := by
  rw [quarticSurrogateObj_def, quarticChannelGain_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [quarticTermSurrogate_self]

theorem quarticSurrogateObj_le {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (vHat v₀ : EuclideanSpace ℂ (Fin N)) :
    quarticSurrogateObj g hr hd α vHat v₀ ≤ quarticChannelGain g hr hd α v₀ := by
  rw [quarticSurrogateObj_def, quarticChannelGain_def]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (quarticTermSurrogate_le g hr hd k vHat v₀) (hα k)

/-- Coordinate `n` of the linear coefficient vector `β` in the closed-form SCA update (line 432). -/
@[expose] noncomputable def aoPhaseCoeff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) (n : Fin N) : ℂ :=
  ∑ k : Fin K, ((α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 : ℝ) : ℂ) *
    (cascadeChannel g (hr k) n * effectiveChannel g hr hd k vHat)

lemma aoPhaseCoeff_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    aoPhaseCoeff g hr hd α vHat n =
      ∑ k : Fin K, ((α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 : ℝ) : ℂ) *
        (cascadeChannel g (hr k) n * effectiveChannel g hr hd k vHat) := rfl

/-- Linear expansion of `quarticSurrogateObj` in `v₀` via `aoPhaseCoeff`. -/
theorem quarticSurrogateObj_eq_sum_re_aoPhaseCoeff {K N : ℕ}
    (g : EuclideanSpace ℂ (Fin N)) (hr : Fin K → EuclideanSpace ℂ (Fin N))
    (hd : Fin K → ℂ) (α : Fin K → ℝ) (vHat v₀ : EuclideanSpace ℂ (Fin N)) :
    quarticSurrogateObj g hr hd α vHat v₀ =
      4 * (∑ n : Fin N, (star (aoPhaseCoeff g hr hd α vHat n) * v₀ n).re) +
        4 * (∑ k : Fin K, α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 *
          (star (effectiveChannel g hr hd k vHat) * star (hd k)).re) -
        3 * (∑ k : Fin K, α k * ‖effectiveChannel g hr hd k vHat‖ ^ 4) := by
  have hsum_n : ∑ n : Fin N, (star (aoPhaseCoeff g hr hd α vHat n) * v₀ n).re =
      ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 *
        (star (effectiveChannel g hr hd k vHat) * ⟪cascadeChannel g (hr k), v₀⟫_ℂ).re := by
    have h1 : ∑ n : Fin N, (star (aoPhaseCoeff g hr hd α vHat n) * v₀ n).re =
        ∑ n : Fin N, ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 *
          (star (effectiveChannel g hr hd k vHat) *
            (star (cascadeChannel g (hr k) n) * v₀ n)).re := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [aoPhaseCoeff_def, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
        Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : (starRingEnd ℂ) (effectiveChannel g hr hd k vHat) *
          (starRingEnd ℂ) ((cascadeChannel g (hr k)).ofLp n) *
          ↑(α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2) * v₀.ofLp n =
        ↑(α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2) *
          ((starRingEnd ℂ) (effectiveChannel g hr hd k vHat) *
            ((starRingEnd ℂ) ((cascadeChannel g (hr k)).ofLp n) * v₀.ofLp n)) := by ring
      rw [heq, Complex.re_ofReal_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [PiLp.inner_apply, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [RCLike.inner_apply, Complex.star_def]; ring
  rw [hsum_n, quarticSurrogateObj_def]
  simp only [quarticTermSurrogate_def, effectiveChannel_def, mul_add, Complex.add_re]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Closed-form unit-modulus phase update `v_n = exp(j arg(β_n))` (line 432). -/
@[expose] noncomputable def aoOptimalPhaseUpdate {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n : Fin N ↦ Complex.exp ((aoPhaseCoeff g hr hd α vHat n).arg * Complex.I))

lemma aoOptimalPhaseUpdate_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) :
    aoOptimalPhaseUpdate g hr hd α vHat =
      WithLp.toLp 2
        (fun n : Fin N ↦ Complex.exp ((aoPhaseCoeff g hr hd α vHat n).arg * Complex.I)) := rfl

@[simp, grind =]
lemma aoOptimalPhaseUpdate_apply {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    aoOptimalPhaseUpdate g hr hd α vHat n =
      Complex.exp ((aoPhaseCoeff g hr hd α vHat n).arg * Complex.I) := rfl

theorem isUnitPhase_aoOptimalPhaseUpdate {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) :
    IsUnitPhase (aoOptimalPhaseUpdate g hr hd α vHat) := fun n ↦ by
  rw [aoOptimalPhaseUpdate_apply]; exact Complex.norm_exp_ofReal_mul_I _

/-- `aoOptimalPhaseUpdate` maximizes `quarticSurrogateObj` over unit-modulus phase vectors. -/
theorem aoOptimalPhaseUpdate_maximizes_surrogate {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) {v₀ : EuclideanSpace ℂ (Fin N)}
    (hv₀ : IsUnitPhase v₀) :
    quarticSurrogateObj g hr hd α vHat v₀ ≤
      quarticSurrogateObj g hr hd α vHat (aoOptimalPhaseUpdate g hr hd α vHat) := by
  rw [quarticSurrogateObj_eq_sum_re_aoPhaseCoeff, quarticSurrogateObj_eq_sum_re_aoPhaseCoeff]
  have hsum_le : (∑ n : Fin N, (star (aoPhaseCoeff g hr hd α vHat n) * v₀ n).re) ≤
      ∑ n : Fin N,
        (star (aoPhaseCoeff g hr hd α vHat n) * aoOptimalPhaseUpdate g hr hd α vHat n).re := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    set β := aoPhaseCoeff g hr hd α vHat n
    set u := Complex.exp (β.arg * Complex.I)
    have hstar_mul : star β * u = (‖β‖ : ℂ) := by
      calc
        star β * u = star ((‖β‖ : ℂ) * u) * u := by rw [Complex.norm_mul_exp_arg_mul_I β]
        _ = (‖β‖ : ℂ) * (star u * u) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        _ = (‖β‖ : ℂ) * ((Complex.normSq u : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
        _ = (‖β‖ : ℂ) := by
          rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp
    have hopt_re : (star β * aoOptimalPhaseUpdate g hr hd α vHat n).re = ‖β‖ := by
      change (star β * u).re = ‖β‖; rw [hstar_mul, Complex.ofReal_re]
    rw [hopt_re]; exact (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star, hv₀ n, mul_one])
  linarith

/-- One closed-form SCA phase update never decreases `quarticChannelGain`. -/
theorem quarticChannelGain_le_aoOptimalPhaseUpdate {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) {vHat : EuclideanSpace ℂ (Fin N)} (hvHat : IsUnitPhase vHat) :
    quarticChannelGain g hr hd α vHat ≤
      quarticChannelGain g hr hd α (aoOptimalPhaseUpdate g hr hd α vHat) :=
  calc
    quarticChannelGain g hr hd α vHat
        = quarticSurrogateObj g hr hd α vHat vHat := (quarticSurrogateObj_self g hr hd α vHat).symm
    _ ≤ quarticSurrogateObj g hr hd α vHat (aoOptimalPhaseUpdate g hr hd α vHat) :=
        aoOptimalPhaseUpdate_maximizes_surrogate g hr hd α vHat hvHat
    _ ≤ quarticChannelGain g hr hd α (aoOptimalPhaseUpdate g hr hd α vHat) :=
        quarticSurrogateObj_le g hr hd hα vHat _

private lemma mulVec_channelLiftMatrix {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (v : EuclideanSpace ℂ (Fin (N + 1))) :
    channelLiftMatrix g (hr k) (hd k) *ᵥ v.ofLp =
      ⟪augChannelVec g (hr k) (hd k), v⟫_ℂ • (augChannelVec g (hr k) (hd k)).ofLp := by
  ext i
  rw [channelLiftMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply]
  ring

/-- Bilinear form identity for the rank-one lifted channel matrix `Q_k = q_k q_k^H`. -/
theorem bilinearForm_channelLiftMatrix_eq {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (vHat v₀ : EuclideanSpace ℂ (Fin N)) :
    star (augPhaseVec vHat).ofLp ⬝ᵥ
      (channelLiftMatrix g (hr k) (hd k) *ᵥ (augPhaseVec v₀).ofLp) =
      star (effectiveChannel g hr hd k vHat) * effectiveChannel g hr hd k v₀ := by
  rw [mulVec_channelLiftMatrix, inner_augChannelVec_augPhaseVec, dotProduct_smul, smul_eq_mul]
  have hleft :
      star (augPhaseVec vHat).ofLp ⬝ᵥ (augChannelVec g (hr k) (hd k)).ofLp =
        star (effectiveChannel g hr hd k vHat) := by
    rw [← inner_augChannelVec_augPhaseVec g hr hd k vHat,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hleft, mul_comm]

/-- Quadratic form identity `v̄₀^H Q_k v̄₀ = |eff_k(v₀)|^2` for the lifted channel matrix. -/
theorem quadForm_channelLiftMatrix_eq {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (v₀ : EuclideanSpace ℂ (Fin N)) :
    star (augPhaseVec v₀).ofLp ⬝ᵥ
      (channelLiftMatrix g (hr k) (hd k) *ᵥ (augPhaseVec v₀).ofLp) =
      (‖effectiveChannel g hr hd k v₀‖ ^ 2 : ℂ) := by
  rw [bilinearForm_channelLiftMatrix_eq, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Matrix-form identity `(11)` expressing `quarticChannelGain` via `channelLiftMatrix`. -/
theorem quarticChannelGain_eq_matrixForm {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (v₀ : EuclideanSpace ℂ (Fin N)) :
    quarticChannelGain g hr hd α v₀ =
      ∑ k : Fin K, α k *
        ((star (augPhaseVec v₀).ofLp ⬝ᵥ
          (channelLiftMatrix g (hr k) (hd k) *ᵥ (augPhaseVec v₀).ofLp)).re) ^ 2 := by
  rw [quarticChannelGain_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quadForm_channelLiftMatrix_eq, ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

/-- Matrix-form identity `(12)` expressing `quarticTermSurrogate` via `channelLiftMatrix`. -/
theorem quarticTermSurrogate_eq_matrixForm {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (vHat v₀ : EuclideanSpace ℂ (Fin N)) :
    quarticTermSurrogate g hr hd k vHat v₀ =
      let Ck := (star (augPhaseVec vHat).ofLp ⬝ᵥ
        (channelLiftMatrix g (hr k) (hd k) *ᵥ (augPhaseVec vHat).ofLp)).re
      4 * (Ck * (star (augPhaseVec vHat).ofLp ⬝ᵥ
        (channelLiftMatrix g (hr k) (hd k) *ᵥ (augPhaseVec v₀).ofLp)).re) -
        3 * Ck ^ 2 := by
  dsimp only
  rw [quarticTermSurrogate_def, quadForm_channelLiftMatrix_eq,
    bilinearForm_channelLiftMatrix_eq, ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

/-- Augmented `(N + 1)`-dimensional linear coefficient vector
`β = ∑_{k=1}^K α_k C_k Q_k v̂₀` in the SCA surrogate `(13)` (line 428). -/
noncomputable def aoAugBeta {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (fun i : Fin (N + 1) ↦
    ∑ k : Fin K, ((α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 : ℝ) : ℂ) *
      (channelLiftMatrix g (hr k) (hd k) *ᵥ (augPhaseVec vHat).ofLp) i)

lemma aoAugBeta_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) :
    aoAugBeta g hr hd α vHat =
      WithLp.toLp 2 (fun i : Fin (N + 1) ↦
        ∑ k : Fin K, ((α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 : ℝ) : ℂ) *
          (channelLiftMatrix g (hr k) (hd k) *ᵥ (augPhaseVec vHat).ofLp) i) := by
  delta aoAugBeta; rfl

@[simp, grind =]
theorem aoAugBeta_apply_castSucc {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    aoAugBeta g hr hd α vHat (Fin.castSucc n) = aoPhaseCoeff g hr hd α vHat n := by
  rw [aoAugBeta_def, aoPhaseCoeff_def]
  dsimp only
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulVec_channelLiftMatrix, inner_augChannelVec_augPhaseVec]
  simp only [Pi.smul_apply, smul_eq_mul, augChannelVec_apply_castSucc]
  rw [mul_comm (effectiveChannel g hr hd k vHat)]

@[simp, grind =]
theorem aoAugBeta_apply_last {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) :
    aoAugBeta g hr hd α vHat (Fin.last N) =
      ∑ k : Fin K, ((α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 : ℝ) : ℂ) *
        (hd k * effectiveChannel g hr hd k vHat) := by
  rw [aoAugBeta_def]
  dsimp only
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulVec_channelLiftMatrix, inner_augChannelVec_augPhaseVec]
  simp only [Pi.smul_apply, smul_eq_mul, augChannelVec_apply_last]
  rw [mul_comm (effectiveChannel g hr hd k vHat)]

private lemma star_aoAugBeta_dotProduct {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) (u : EuclideanSpace ℂ (Fin (N + 1))) :
    star (aoAugBeta g hr hd α vHat).ofLp ⬝ᵥ u.ofLp =
      ∑ k : Fin K, ((α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 : ℝ) : ℂ) *
        (star (effectiveChannel g hr hd k vHat) * ⟪augChannelVec g (hr k) (hd k), u⟫_ℂ) := by
  have h1 : star (aoAugBeta g hr hd α vHat).ofLp ⬝ᵥ u.ofLp =
      ∑ i : Fin (N + 1), ∑ k : Fin K,
        ((α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 : ℝ) : ℂ) *
          (star (effectiveChannel g hr hd k vHat) *
            (star ((augChannelVec g (hr k) (hd k)).ofLp i) * u.ofLp i)) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aoAugBeta_def]
    simp only [Pi.star_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec_channelLiftMatrix, inner_augChannelVec_augPhaseVec]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.star_apply]; ring

/-- Matrix-form identity `(13)` expressing `quarticSurrogateObj` in terms of `aoAugBeta`. -/
theorem quarticSurrogateObj_eq_matrixForm {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat v₀ : EuclideanSpace ℂ (Fin N)) :
    quarticSurrogateObj g hr hd α vHat v₀ =
      4 * (star (aoAugBeta g hr hd α vHat).ofLp ⬝ᵥ (augPhaseVec v₀).ofLp).re -
        3 * ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k vHat‖ ^ 4 := by
  rw [star_aoAugBeta_dotProduct, quarticSurrogateObj_def]
  simp only [inner_augChannelVec_augPhaseVec, Complex.re_sum, Complex.re_ofReal_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quarticTermSurrogate_def]
  ring

/-- Counterexample witnessing that literally setting `v̄₀ = exp(j arg(β))` (line 432) can fail
to satisfy `[v̄₀]_{N+1} = 1` (line 382), requiring normalization by the last coordinate. -/
theorem not_last_eq_one_of_exp_arg_aoAugBeta :
    ∃ (g : EuclideanSpace ℂ (Fin 1)) (hr : Fin 1 → EuclideanSpace ℂ (Fin 1))
      (hd : Fin 1 → ℂ) (α : Fin 1 → ℝ) (vHat : EuclideanSpace ℂ (Fin 1)),
      (∀ k, 0 < α k) ∧ IsUnitPhase vHat ∧
      Complex.exp ((aoAugBeta g hr hd α vHat (Fin.last 1)).arg * Complex.I) ≠ 1 := by
  let g : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let hr : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let hd : Fin 1 → ℂ := fun _ ↦ (1 : ℂ)
  let α : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  let vHat : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Complex.I)
  refine ⟨g, hr, hd, α, vHat, fun _ ↦ zero_lt_one, fun _ ↦ by simp [vHat], ?_⟩
  set z : ℂ := aoAugBeta g hr hd α vHat (Fin.last 1)
  have hz_eq : z = 2 * (1 + Complex.I) := by
    have heff : effectiveChannel g hr hd 0 vHat = 1 + Complex.I := by
      rw [effectiveChannel_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, g, hr, hd, vHat]
    have hnormSq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    simp only [z, aoAugBeta_apply_last, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, heff, hnormSq]
    simp [α, hd]
  intro hexp
  have hmul := Complex.norm_mul_exp_arg_mul_I z
  rw [hexp, mul_one] at hmul
  have him : z.im = 0 := by
    rw [← hmul, Complex.ofReal_im]
  rw [hz_eq] at him
  norm_num at him

/-- De-homogenized closed-form phase update `v_n = exp(j (arg(β_n) - arg(β_{N+1})))` obtained
by normalizing `exp(j arg(β))` by its last coordinate so that `[v̄₀]_{N+1} = 1` holds. -/
noncomputable def aoNormalizedPhaseUpdate {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n : Fin N ↦
    Complex.exp
      (((aoAugBeta g hr hd α vHat (Fin.castSucc n)).arg -
        (aoAugBeta g hr hd α vHat (Fin.last N)).arg) * Complex.I))

lemma aoNormalizedPhaseUpdate_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) :
    aoNormalizedPhaseUpdate g hr hd α vHat =
      WithLp.toLp 2 (fun n : Fin N ↦
        Complex.exp
          (((aoAugBeta g hr hd α vHat (Fin.castSucc n)).arg -
            (aoAugBeta g hr hd α vHat (Fin.last N)).arg) * Complex.I)) := by
  delta aoNormalizedPhaseUpdate; rfl

@[simp, grind =]
lemma aoNormalizedPhaseUpdate_apply {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    aoNormalizedPhaseUpdate g hr hd α vHat n =
      Complex.exp
        (((aoAugBeta g hr hd α vHat (Fin.castSucc n)).arg -
          (aoAugBeta g hr hd α vHat (Fin.last N)).arg) * Complex.I) := by
  rw [aoNormalizedPhaseUpdate_def]

/-- The de-homogenized SCA phase update `aoNormalizedPhaseUpdate` is unit-modulus. -/
theorem isUnitPhase_aoNormalizedPhaseUpdate {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (vHat : EuclideanSpace ℂ (Fin N)) :
    IsUnitPhase (aoNormalizedPhaseUpdate g hr hd α vHat) := fun n ↦ by
  rw [aoNormalizedPhaseUpdate_apply, ← Complex.ofReal_sub]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma scalar_quartic_surrogate_le (z₀ z : ℂ) :
    4 * ‖z₀‖ ^ 2 * (star z₀ * z).re - 3 * (‖z₀‖ ^ 2) ^ 2 ≤ ‖z‖ ^ 4 := by
  have hre_le : (star z₀ * z).re ≤ ‖z₀‖ * ‖z‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star])
  have hstep : 4 * ‖z₀‖ ^ 2 * (star z₀ * z).re - 3 * (‖z₀‖ ^ 2) ^ 2 ≤
      4 * ‖z₀‖ ^ 3 * ‖z‖ - 3 * ‖z₀‖ ^ 4 := by
    have hmul : 4 * ‖z₀‖ ^ 2 * (star z₀ * z).re ≤ 4 * ‖z₀‖ ^ 2 * (‖z₀‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left hre_le (by positivity)
    linarith [show 4 * ‖z₀‖ ^ 2 * (‖z₀‖ * ‖z‖) = 4 * ‖z₀‖ ^ 3 * ‖z‖ by ring,
      show (‖z₀‖ ^ 2) ^ 2 = ‖z₀‖ ^ 4 by ring]
  have hpoly : 4 * ‖z₀‖ ^ 3 * ‖z‖ - 3 * ‖z₀‖ ^ 4 ≤ ‖z‖ ^ 4 := by
    have hfac : ‖z‖ ^ 4 - (4 * ‖z₀‖ ^ 3 * ‖z‖ - 3 * ‖z₀‖ ^ 4) =
        (‖z‖ - ‖z₀‖) ^ 2 * (‖z‖ ^ 2 + 2 * ‖z‖ * ‖z₀‖ + 3 * ‖z₀‖ ^ 2) := by ring
    have hnonneg : 0 ≤ (‖z‖ - ‖z₀‖) ^ 2 * (‖z‖ ^ 2 + 2 * ‖z‖ * ‖z₀‖ + 3 * ‖z₀‖ ^ 2) :=
      mul_nonneg (sq_nonneg _)
        (by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖z₀‖, mul_nonneg (norm_nonneg z) (norm_nonneg z₀)])
    linarith
  exact hstep.trans hpoly

/-- One de-homogenized SCA phase update never decreases `quarticChannelGain`. -/
theorem quarticChannelGain_le_aoNormalizedPhaseUpdate {K N : ℕ}
    (g : EuclideanSpace ℂ (Fin N)) (hr : Fin K → EuclideanSpace ℂ (Fin N))
    (hd : Fin K → ℂ) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {vHat : EuclideanSpace ℂ (Fin N)} (hvHat : IsUnitPhase vHat) :
    quarticChannelGain g hr hd α vHat ≤
      quarticChannelGain g hr hd α (aoNormalizedPhaseUpdate g hr hd α vHat) := by
  let β := aoAugBeta g hr hd α vHat
  let vNorm := aoNormalizedPhaseUpdate g hr hd α vHat
  let c : ℂ := Complex.exp ((β (Fin.last N)).arg * Complex.I)
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let u : EuclideanSpace ℂ (Fin (N + 1)) :=
    WithLp.toLp 2 (fun i : Fin (N + 1) ↦ Complex.exp ((β i).arg * Complex.I))
  have hu_eq : u = c • augPhaseVec vNorm := by
    ext i
    refine Fin.lastCases ?_ (fun n ↦ ?_) i
    · simp only [u, c, PiLp.smul_apply, smul_eq_mul]
      change Complex.exp ((β (Fin.last N)).arg * Complex.I) =
        Complex.exp ((β (Fin.last N)).arg * Complex.I) * (augPhaseVec vNorm).ofLp (Fin.last N)
      rw [augPhaseVec_apply_last, mul_one]
    · simp only [u, c, PiLp.smul_apply, smul_eq_mul]
      change Complex.exp ((β (Fin.castSucc n)).arg * Complex.I) =
        Complex.exp ((β (Fin.last N)).arg * Complex.I) *
          (augPhaseVec vNorm).ofLp (Fin.castSucc n)
      rw [augPhaseVec_apply_castSucc]
      change Complex.exp ((β (Fin.castSucc n)).arg * Complex.I) =
        Complex.exp ((β (Fin.last N)).arg * Complex.I) * vNorm n
      rw [aoNormalizedPhaseUpdate_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hnorm_inner : ∀ k : Fin K,
      ‖⟪augChannelVec g (hr k) (hd k), u⟫_ℂ‖ = ‖effectiveChannel g hr hd k vNorm‖ := by
    intro k
    rw [hu_eq, inner_smul_right, inner_augChannelVec_augPhaseVec, norm_mul, hc_norm, one_mul]
  have hdot_le : (star β.ofLp ⬝ᵥ (augPhaseVec vHat).ofLp).re ≤ (star β.ofLp ⬝ᵥ u.ofLp).re := by
    rw [dotProduct, dotProduct, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hstar_mul : star (β i) * u i = (‖β i‖ : ℂ) := by
      calc
        star (β i) * u i = star ((‖β i‖ : ℂ) * u i) * u i := by
          change star (β i) * Complex.exp ((β i).arg * Complex.I) =
            star ((‖β i‖ : ℂ) * Complex.exp ((β i).arg * Complex.I)) *
              Complex.exp ((β i).arg * Complex.I)
          rw [Complex.norm_mul_exp_arg_mul_I (β i)]
        _ = (‖β i‖ : ℂ) * (star (u i) * u i) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        _ = (‖β i‖ : ℂ) * ((Complex.normSq (u i) : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
        _ = (‖β i‖ : ℂ) := by
          have hu_norm : ‖u i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
          rw [Complex.normSq_eq_norm_sq, hu_norm]; simp
    have hopt_re : (star (β.ofLp i) * u.ofLp i).re = ‖β i‖ := by
      rw [hstar_mul, Complex.ofReal_re]
    have hv_norm : ‖(augPhaseVec vHat).ofLp i‖ = 1 := by
      refine Fin.lastCases ?_ (fun n ↦ ?_) i
      · rw [augPhaseVec_apply_last, norm_one]
      · rw [augPhaseVec_apply_castSucc]
        exact hvHat n
    simp only [Pi.star_apply]
    rw [hopt_re]
    exact (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star, hv_norm, mul_one])
  have hsurr_le :
      4 * (star β.ofLp ⬝ᵥ u.ofLp).re -
        3 * ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k vHat‖ ^ 4 ≤
        quarticChannelGain g hr hd α vNorm := by
    rw [star_aoAugBeta_dotProduct, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, quarticChannelGain_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Complex.re_ofReal_mul]
    have hterm := scalar_quartic_surrogate_le (effectiveChannel g hr hd k vHat)
      ⟪augChannelVec g (hr k) (hd k), u⟫_ℂ
    rw [hnorm_inner k] at hterm
    have hmul := mul_le_mul_of_nonneg_left hterm (hα k)
    linarith [show α k * (4 * ‖effectiveChannel g hr hd k vHat‖ ^ 2 *
        (star (effectiveChannel g hr hd k vHat) * ⟪augChannelVec g (hr k) (hd k), u⟫_ℂ).re -
        3 * (‖effectiveChannel g hr hd k vHat‖ ^ 2) ^ 2) =
      4 * (α k * ‖effectiveChannel g hr hd k vHat‖ ^ 2 *
        (star (effectiveChannel g hr hd k vHat) * ⟪augChannelVec g (hr k) (hd k), u⟫_ℂ).re) -
      3 * (α k * ‖effectiveChannel g hr hd k vHat‖ ^ 4) by ring]
  calc
    quarticChannelGain g hr hd α vHat
        = quarticSurrogateObj g hr hd α vHat vHat := (quarticSurrogateObj_self g hr hd α vHat).symm
    _ = 4 * (star β.ofLp ⬝ᵥ (augPhaseVec vHat).ofLp).re -
          3 * ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k vHat‖ ^ 4 :=
        quarticSurrogateObj_eq_matrixForm g hr hd α vHat vHat
    _ ≤ 4 * (star β.ofLp ⬝ᵥ u.ofLp).re -
          3 * ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k vHat‖ ^ 4 := by linarith
    _ ≤ quarticChannelGain g hr hd α vNorm := hsurr_le

/-! ### Alternating Optimization Monotonicity and Convergence -/

/-- One iteration `(τ₀, τ₁, v) ↦ (τ₀', τ₁', v')` of the Section III-C AO algorithm. -/
@[expose] def IsAOStep {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) (τ₀ τ₁ : ℝ) (v : EuclideanSpace ℂ (Fin N))
    (τ₀' τ₁' : ℝ) (v' : EuclideanSpace ℂ (Fin N)) : Prop :=
  (0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ τ₀ + τ₁ ≤ Tmax) ∧
    (0 ≤ τ₀' ∧ 0 ≤ τ₁' ∧ τ₀' + τ₁' ≤ Tmax ∧
      ∀ t₀ t₁, 0 ≤ t₀ → 0 ≤ t₁ → t₀ + t₁ ≤ Tmax →
        staticP1Objective g hr hd η PA σSq t₀ t₁ v ≤
          staticP1Objective g hr hd η PA σSq τ₀' τ₁' v) ∧
    v' = aoOptimalPhaseUpdate g hr hd (weightCoeff η PA σSq τ₀' τ₁') v

lemma isAOStep_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ : ℝ) (v : EuclideanSpace ℂ (Fin N))
    (τ₀' τ₁' : ℝ) (v' : EuclideanSpace ℂ (Fin N)) :
    IsAOStep g hr hd η PA σSq Tmax τ₀ τ₁ v τ₀' τ₁' v' =
      ((0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ τ₀ + τ₁ ≤ Tmax) ∧ (0 ≤ τ₀' ∧ 0 ≤ τ₁' ∧ τ₀' + τ₁' ≤ Tmax ∧
        ∀ t₀ t₁, 0 ≤ t₀ → 0 ≤ t₁ → t₀ + t₁ ≤ Tmax →
          staticP1Objective g hr hd η PA σSq t₀ t₁ v ≤
            staticP1Objective g hr hd η PA σSq τ₀' τ₁' v) ∧
        v' = aoOptimalPhaseUpdate g hr hd (weightCoeff η PA σSq τ₀' τ₁') v) := rfl

@[simp, grind =]
lemma isAOStep_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ : ℝ) (v : EuclideanSpace ℂ (Fin N))
    (τ₀' τ₁' : ℝ) (v' : EuclideanSpace ℂ (Fin N)) :
    IsAOStep g hr hd η PA σSq Tmax τ₀ τ₁ v τ₀' τ₁' v' ↔
      (0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ τ₀ + τ₁ ≤ Tmax) ∧ (0 ≤ τ₀' ∧ 0 ≤ τ₁' ∧ τ₀' + τ₁' ≤ Tmax ∧
        ∀ t₀ t₁, 0 ≤ t₀ → 0 ≤ t₁ → t₀ + t₁ ≤ Tmax →
          staticP1Objective g hr hd η PA σSq t₀ t₁ v ≤
            staticP1Objective g hr hd η PA σSq τ₀' τ₁' v) ∧
        v' = aoOptimalPhaseUpdate g hr hd (weightCoeff η PA σSq τ₀' τ₁') v := Iff.rfl

/-- Each AO step preserves static-phase feasibility and never decreases `staticP1Objective`. -/
theorem staticP1Objective_le_of_isAOStep {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ τ₀' τ₁' : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    {v v' : EuclideanSpace ℂ (Fin N)} (hfeas : IsStaticP1Feasible Tmax τ₀ τ₁ v)
    (hstep : IsAOStep g hr hd η PA σSq Tmax τ₀ τ₁ v τ₀' τ₁' v') :
    IsStaticP1Feasible Tmax τ₀' τ₁' v' ∧
      staticP1Objective g hr hd η PA σSq τ₀ τ₁ v ≤
        staticP1Objective g hr hd η PA σSq τ₀' τ₁' v' := by
  rcases hfeas with ⟨hsumT, hτ₀, hτ₁, hv⟩
  rcases hstep with ⟨-, ⟨hτ₀', hτ₁', hsumT', htime_max⟩, rfl⟩
  refine ⟨⟨hsumT', hτ₀', hτ₁', isUnitPhase_aoOptimalPhaseUpdate g hr hd _ v⟩,
    (htime_max τ₀ τ₁ hτ₀ hτ₁ hsumT).trans ?_⟩
  rcases hτ₁'.eq_or_lt with rfl | hτ₁'_pos
  · simp
  · let α' := weightCoeff η PA σSq τ₀' τ₁'
    have hα' : ∀ k, 0 ≤ α' k := weightCoeff_nonneg hη hPA hσ hτ₀' hτ₁'_pos.le
    have hobj_eq : ∀ w : EuclideanSpace ℂ (Fin N),
        staticP1Objective g hr hd η PA σSq τ₀' τ₁' w =
          τ₁' * Real.logb 2 (1 + quarticChannelGain g hr hd α' w) := by
      intro w; rw [staticP1Objective_def, quarticChannelGain_def]; congr 3; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [α']; rw [weightCoeff_def]; ring
    rw [hobj_eq v, hobj_eq]
    have hpos₁ : 0 < 1 + quarticChannelGain g hr hd α' v := by
      linarith [quarticChannelGain_nonneg g hr hd hα' v]
    have hle_arg : 1 + quarticChannelGain g hr hd α' v ≤
        1 + quarticChannelGain g hr hd α' (aoOptimalPhaseUpdate g hr hd α' v) := by
      linarith [quarticChannelGain_le_aoOptimalPhaseUpdate g hr hd hα' hv]
    exact mul_le_mul_of_nonneg_left
      ((Real.logb_le_logb one_lt_two hpos₁ (lt_of_lt_of_le hpos₁ hle_arg)).2 hle_arg)
      hτ₁'_pos.le

/-- Any AO sequence initialized at a feasible point remains feasible at every iteration. -/
theorem aoSequence_feasible {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (seq : ℕ → ℝ × ℝ × EuclideanSpace ℂ (Fin N))
    (h0 : IsStaticP1Feasible Tmax (seq 0).1 (seq 0).2.1 (seq 0).2.2)
    (hstep : ∀ t : ℕ, IsAOStep g hr hd η PA σSq Tmax (seq t).1 (seq t).2.1 (seq t).2.2
      (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2) :
    ∀ t : ℕ, IsStaticP1Feasible Tmax (seq t).1 (seq t).2.1 (seq t).2.2
  | 0 => h0
  | t + 1 => (staticP1Objective_le_of_isAOStep g hr hd η hη hPA hσ
      (aoSequence_feasible g hr hd η hη hPA hσ seq h0 hstep t) (hstep t)).1

/-- The AO objective sequence is monotonically nondecreasing (line 434). -/
theorem aoSequence_objective_monotone {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (seq : ℕ → ℝ × ℝ × EuclideanSpace ℂ (Fin N))
    (h0 : IsStaticP1Feasible Tmax (seq 0).1 (seq 0).2.1 (seq 0).2.2)
    (hstep : ∀ t : ℕ, IsAOStep g hr hd η PA σSq Tmax (seq t).1 (seq t).2.1 (seq t).2.2
      (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2) :
    Monotone (fun t : ℕ ↦
      staticP1Objective g hr hd η PA σSq (seq t).1 (seq t).2.1 (seq t).2.2) :=
  monotone_nat_of_le_succ fun t ↦ (staticP1Objective_le_of_isAOStep g hr hd η hη hPA hσ
    (aoSequence_feasible g hr hd η hη hPA hσ seq h0 hstep t) (hstep t)).2

/-- Convergence of the AO algorithm to a finite limit (line 434). -/
theorem aoSequence_objective_tendsto {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (seq : ℕ → ℝ × ℝ × EuclideanSpace ℂ (Fin N))
    (h0 : IsStaticP1Feasible Tmax (seq 0).1 (seq 0).2.1 (seq 0).2.2)
    (hstep : ∀ t : ℕ, IsAOStep g hr hd η PA σSq Tmax (seq t).1 (seq t).2.1 (seq t).2.2
      (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2) :
    ∃ L : ℝ, Filter.Tendsto
      (fun t : ℕ ↦ staticP1Objective g hr hd η PA σSq (seq t).1 (seq t).2.1 (seq t).2.2)
      Filter.atTop (nhds L) := by
  let obj : ℕ → ℝ := fun t ↦
    staticP1Objective g hr hd η PA σSq (seq t).1 (seq t).2.1 (seq t).2.2
  have hT : 0 ≤ Tmax := by rcases h0 with ⟨hsumT, hτ₀, hτ₁, -⟩; linarith
  obtain ⟨M, hM⟩ := bddAbove_p1ValueSet g hr hd η hη hPA hσ hT
  have hbdd : BddAbove (Set.range obj) := by
    refine ⟨M, ?_⟩; rintro _ ⟨t, rfl⟩
    rcases aoSequence_feasible g hr hd η hη hPA hσ seq h0 hstep t with ⟨hsumT, hτ₀, hτ₁, hv⟩
    exact hM ⟨(seq t).1, (seq t).2.1, optimalPower g hr hd η PA (seq t).1 (seq t).2.1 (seq t).2.2,
      (seq t).2.2, (seq t).2.2, isP1Feasible_optimalPower g hr hd η hη hPA hsumT hτ₀ hτ₁ hv hv,
      staticP1Objective_eq_sumThroughput_optimalPower g hr hd η hσ (seq t).2.2⟩
  exact ⟨⨆ t, obj t, tendsto_atTop_ciSup
    (aoSequence_objective_monotone g hr hd η hη hPA hσ seq h0 hstep) hbdd⟩

/-- Existence of a valid Section III-C AO iterate `(τ₀', τ₁', v')` from any feasible point. -/
theorem exists_aoStep {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    {v : EuclideanSpace ℂ (Fin N)} (hfeas : IsStaticP1Feasible Tmax τ₀ τ₁ v) :
    ∃ (τ₀' τ₁' : ℝ) (v' : EuclideanSpace ℂ (Fin N)),
      IsAOStep g hr hd η PA σSq Tmax τ₀ τ₁ v τ₀' τ₁' v' := by
  rcases hfeas with ⟨hsumT, hτ₀, hτ₁, -⟩
  have hT : 0 ≤ Tmax := by linarith
  let γ : ℝ := channelQuarticSum g hr hd η PA σSq v
  have hγ : 0 ≤ γ := channelQuarticSum_nonneg g hr hd hη hPA hσ.le v
  obtain ⟨τ₁', hτ₁'_mem, hτ₁'_max⟩ := exists_maximizer_timeAllocObjective hγ hT
  refine ⟨Tmax - τ₁', τ₁',
    aoOptimalPhaseUpdate g hr hd (weightCoeff η PA σSq (Tmax - τ₁') τ₁') v, ?_⟩
  rw [isAOStep_iff]
  refine ⟨⟨hτ₀, hτ₁, hsumT⟩, ⟨sub_nonneg.mpr hτ₁'_mem.2, hτ₁'_mem.1, by linarith, ?_⟩, rfl⟩
  intro t₀ t₁ ht₀ ht₁ hsumt
  calc
    staticP1Objective g hr hd η PA σSq t₀ t₁ v
        ≤ timeAllocObjective γ Tmax t₁ :=
          staticP1Objective_le_timeAllocObjective g hr hd η hη hPA hσ ht₀ ht₁ hsumt v
    _ ≤ timeAllocObjective γ Tmax τ₁' := hτ₁'_max t₁ ⟨ht₁, by linarith⟩
    _ = staticP1Objective g hr hd η PA σSq (Tmax - τ₁') τ₁' v :=
          (staticP1Objective_eq_timeAllocObjective g hr hd η hσ.ne' v).symm

/-- Existence of an infinite Section III-C AO trajectory initialized at any feasible point. -/
theorem exists_aoSequence {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    {v : EuclideanSpace ℂ (Fin N)} (hfeas : IsStaticP1Feasible Tmax τ₀ τ₁ v) :
    ∃ seq : ℕ → ℝ × ℝ × EuclideanSpace ℂ (Fin N),
      seq 0 = (τ₀, τ₁, v) ∧
      ∀ t : ℕ, IsAOStep g hr hd η PA σSq Tmax (seq t).1 (seq t).2.1 (seq t).2.2
        (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2 := by
  let State := {s : ℝ × ℝ × EuclideanSpace ℂ (Fin N) // IsStaticP1Feasible Tmax s.1 s.2.1 s.2.2}
  let step : State → State := fun ⟨⟨a₀, a₁, w⟩, hw⟩ ↦
    let hEx := exists_aoStep g hr hd η hη hPA hσ hw
    let τ₀' := Classical.choose hEx
    let h1 := Classical.choose_spec hEx
    let τ₁' := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let v' := Classical.choose h2
    let hstep : IsAOStep g hr hd η PA σSq Tmax a₀ a₁ w τ₀' τ₁' v' := Classical.choose_spec h2
    ⟨(τ₀', τ₁', v'), (staticP1Objective_le_of_isAOStep g hr hd η hη hPA hσ hw hstep).1⟩
  let sSeq : ℕ → State := Nat.rec ⟨(τ₀, τ₁, v), hfeas⟩ (fun _ st ↦ step st)
  refine ⟨fun t ↦ (sSeq t).1, rfl, fun t ↦ ?_⟩
  rcases hst : sSeq t with ⟨⟨a₀, a₁, w⟩, hw⟩
  have hnext : sSeq (t + 1) = step ⟨(a₀, a₁, w), hw⟩ := by
    change step (sSeq t) = step ⟨(a₀, a₁, w), hw⟩
    rw [hst]
  dsimp only
  rw [hnext, hst]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_aoStep g hr hd η hη hPA hσ hw)))

/-! ### Section IV-B: Analytical Insights on HAP Energy Consumption and Channel Gain -/

/-- Total energy consumed at the HAP during downlink WPT: `E_HAP = P_A τ₀` (line 490). -/
@[expose] def hapEnergyConsumption (PA τ₀ : ℝ) : ℝ := PA * τ₀

lemma hapEnergyConsumption_def (PA τ₀ : ℝ) : hapEnergyConsumption PA τ₀ = PA * τ₀ := rfl

/-- Reducing `τ₀` reduces total HAP energy consumption `E_HAP = P_A τ₀` when `0 ≤ P_A`. -/
theorem hapEnergyConsumption_mono_in_tau0 {PA τ₀ τ₀' : ℝ} (hPA : 0 ≤ PA) (hτ : τ₀' ≤ τ₀) :
    hapEnergyConsumption PA τ₀' ≤ hapEnergyConsumption PA τ₀ := by
  rw [hapEnergyConsumption_def, hapEnergyConsumption_def]; exact mul_le_mul_of_nonneg_left hτ hPA

/-- For fixed `τ₀` and `v₀`, `staticP1Objective` is nondecreasing in `τ₁ > 0` (line 490). -/
theorem staticP1Objective_mono_in_tau1_of_fixed_tau0 {K N : ℕ}
    (g : EuclideanSpace ℂ (Fin N)) (hr : Fin K → EuclideanSpace ℂ (Fin N))
    (hd : Fin K → ℂ) (η : Fin K → ℝ) {PA σSq τ₀ τ₁ τ₁' : ℝ}
    (hτ₀ : 0 ≤ τ₀) (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (hτ₁ : 0 < τ₁) (hτ₁' : τ₁ ≤ τ₁') (v₀ : EuclideanSpace ℂ (Fin N)) :
    staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀ ≤
      staticP1Objective g hr hd η PA σSq τ₀ τ₁' v₀ := by
  have hτ₁'_pos : 0 < τ₁' := lt_of_lt_of_le hτ₁ hτ₁'
  rw [staticP1Objective_def, staticP1Objective_def, Real.logb, Real.logb,
    ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  set B : ℝ := (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq
  have hB_nonneg : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg hτ₀ hPA) (hη k)) (by positivity)) hσ.le
  have hrewrite : ∀ t : ℝ,
      1 + (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / (t * σSq) =
        1 + B / t := fun t ↦ by dsimp [B]; rw [div_div, mul_comm t σSq]
  rw [hrewrite τ₁, hrewrite τ₁']
  rcases hB_nonneg.eq_or_lt with hB0 | hB_pos
  · rw [← hB0]; simp
  · set u : ℝ := 1 + B / τ₁; set v : ℝ := 1 + B / τ₁'
    have hv_gt_one : 1 < v := by dsimp [v]; linarith [div_pos hB_pos hτ₁'_pos]
    have hv_le_u : v ≤ u := by dsimp [u, v]; linarith [div_le_div_of_nonneg_left hB_pos.le hτ₁ hτ₁']
    have hu_gt_one : 1 < u := lt_of_lt_of_le hv_gt_one hv_le_u
    let t : ℝ := (v - 1) / (u - 1)
    have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht_le_one : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hv_comb : (1 - t) * 1 + t * u = v := by
      dsimp [t]; field_simp [show u - 1 ≠ 0 by linarith]; ring
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr (zero_lt_one.trans hu_gt_one)) (sub_nonneg.mpr ht_le_one) ht_nonneg
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hv_comb] at hconc
    have hτ₁u : τ₁ * (u - 1) = B := by dsimp [u]; field_simp [hτ₁.ne']; ring
    have hτ₁'v : τ₁' * (v - 1) = B := by dsimp [v]; field_simp [hτ₁'_pos.ne']; ring
    have hu1_pos : 0 < u - 1 := by linarith
    have hv1_pos : 0 < v - 1 := by linarith
    calc
      τ₁ * Real.log u = (B / (u - 1)) * Real.log u := by rw [← hτ₁u]; field_simp [hu1_pos.ne']
      _ = B * (((v - 1) / (u - 1)) * Real.log u) / (v - 1) := by
        field_simp [hu1_pos.ne', hv1_pos.ne']
      _ ≤ B * Real.log v / (v - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hconc hB_pos.le) hv1_pos.le
      _ = τ₁' * Real.log v := by rw [← hτ₁'v]; field_simp [hv1_pos.ne']

/-- If harvested energy increases at a positive level while `τ₀' < τ₀`, then `|eff_k(v₀)|^2`
strictly increases (line 492). -/
theorem effectiveChannel_sq_lt_of_harvestedEnergy_le_of_tau0_lt {K N : ℕ}
    (g : EuclideanSpace ℂ (Fin N)) (hr : Fin K → EuclideanSpace ℂ (Fin N))
    (hd : Fin K → ℂ) (η : Fin K → ℝ) (k : Fin K) {PA τ₀ τ₀' : ℝ}
    (hη : 0 < η k) (hPA : 0 < PA) (hτ₀' : 0 < τ₀') (hτ₀ : τ₀' < τ₀)
    {v₀ v₀' : EuclideanSpace ℂ (Fin N)}
    (hE_pos : 0 < harvestedEnergy g hr hd η PA τ₀' v₀' k)
    (hE : harvestedEnergy g hr hd η PA τ₀ v₀ k ≤
      harvestedEnergy g hr hd η PA τ₀' v₀' k) :
    ‖effectiveChannel g hr hd k v₀‖ ^ 2 < ‖effectiveChannel g hr hd k v₀'‖ ^ 2 := by
  simp only [harvestedEnergy_eq_effective] at hE_pos hE
  have hgain'_pos : 0 < ‖effectiveChannel g hr hd k v₀'‖ ^ 2 := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (sq_nonneg _), mul_zero, zero_mul] at hE_pos; exact lt_irrefl _ hE_pos
  have hprod_le : ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀ ≤
      ‖effectiveChannel g hr hd k v₀'‖ ^ 2 * τ₀' :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_left (by linarith) hη) hPA
  have hstrict : ‖effectiveChannel g hr hd k v₀'‖ ^ 2 * τ₀' <
      ‖effectiveChannel g hr hd k v₀'‖ ^ 2 * τ₀ := mul_lt_mul_of_pos_left hτ₀ hgain'_pos
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hprod_le hstrict) (lt_trans hτ₀' hτ₀).le

/-- Unconditional non-degenerate witness for an infinite Section III-C AO trajectory with nonzero
direct channels (`hd ≠ 0`), strictly positive parameters, strictly positive initial objective, and
convergent objective limit `0 < L` for `K = 2, N = 2`. -/
theorem exists_aoSequence_nontrivial_witness :
    ∃ (g : EuclideanSpace ℂ (Fin 2)) (hr : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hd : Fin 2 → ℂ)
      (η : Fin 2 → ℝ) (PA σSq Tmax : ℝ)
      (seq : ℕ → ℝ × ℝ × EuclideanSpace ℂ (Fin 2)) (L : ℝ),
      hd ≠ 0 ∧ 0 < PA ∧ 0 < σSq ∧ 0 < Tmax ∧ (∀ k, 0 < η k ∧ η k ≤ 1) ∧
        IsStaticP1Feasible Tmax (seq 0).1 (seq 0).2.1 (seq 0).2.2 ∧
        (∀ t : ℕ, IsAOStep g hr hd η PA σSq Tmax (seq t).1 (seq t).2.1 (seq t).2.2
          (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2) ∧
        0 < staticP1Objective g hr hd η PA σSq (seq 0).1 (seq 0).2.1 (seq 0).2.2 ∧
        0 < L ∧
        Filter.Tendsto
          (fun t : ℕ ↦ staticP1Objective g hr hd η PA σSq (seq t).1 (seq t).2.1 (seq t).2.2)
          Filter.atTop (nhds L) := by
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let hr : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ u
  let hd : Fin 2 → ℂ := fun _ ↦ 1
  let η : Fin 2 → ℝ := fun _ ↦ 1
  have hhd : hd ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hfeas0 : IsStaticP1Feasible 2 1 1 u :=
    ⟨by norm_num, zero_le_one, zero_le_one, isUnitPhase_one⟩
  obtain ⟨seq, hseq0, hstep⟩ :=
    exists_aoSequence u hr hd η (PA := 1) (σSq := 1) (Tmax := 2)
      (fun _ ↦ zero_le_one) zero_le_one one_pos hfeas0
  have h0 : IsStaticP1Feasible 2 (seq 0).1 (seq 0).2.1 (seq 0).2.2 := by
    rw [hseq0]
    exact hfeas0
  obtain ⟨L, hLim⟩ :=
    aoSequence_objective_tendsto u hr hd η (fun _ ↦ zero_le_one) zero_le_one one_pos seq h0 hstep
  have heff : ∀ k : Fin 2, effectiveChannel u hr hd k u = 3 := by
    intro k
    rw [effectiveChannel_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [cascadeChannel_apply, RCLike.inner_apply, starRingEnd_apply, u, hr, hd]
    norm_num
  have hobj0_pos :
      0 < staticP1Objective u hr hd η 1 1 (seq 0).1 (seq 0).2.1 (seq 0).2.2 := by
    rw [hseq0, staticP1Objective_def, Fin.sum_univ_two, heff 0, heff 1]
    simp only [η]
    norm_num
    exact Real.logb_pos one_lt_two (by norm_num)
  have hmono :=
    aoSequence_objective_monotone u hr hd η (fun _ ↦ zero_le_one) zero_le_one one_pos seq h0 hstep
  have hle_L :
      staticP1Objective u hr hd η 1 1 (seq 0).1 (seq 0).2.1 (seq 0).2.2 ≤ L :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hLim
      (Filter.Eventually.of_forall fun t ↦ hmono (Nat.zero_le t))
  exact ⟨u, hr, hd, η, 1, 1, 2, seq, L, hhd, one_pos, one_pos, two_pos,
    fun _ ↦ ⟨one_pos, le_rfl⟩, h0, hstep, hobj0_pos, lt_of_lt_of_le hobj0_pos hle_L, hLim⟩

end Papers.arxiv_2102_08739
