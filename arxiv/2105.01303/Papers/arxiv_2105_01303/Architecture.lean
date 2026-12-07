module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Guo, Felix Dietrich, Tom Bertalan,
   Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li, "Personalized
   Algorithm Generation: A Case Study in Learning ODE Integrators", arXiv:2105.01303 (v3),
   https://arxiv.org/abs/2105.01303, DOI: https://doi.org/10.1137/21M1418629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01303.Defs

/-!
# RK-NN Consistency, Loss Functions, Taylor Regularizer, and Algorithm 1 (`arXiv:2105.01303v3`, §3)

Formalization under standard Lean axioms of unconditional RK-NN consistency (Proposition 3.1) and
its unscaled first-stage counterexample, the scaled square loss, the Taylor order regularizer and
surrogate invariance, and the early-stopping training trajectory (Algorithm 1) from Section 3 of
*Personalized Algorithm Generation: A Case Study in Learning ODE Integrators* by Yue Guo, Felix
Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, and Qianxiao Li
(`method.tex`, `arXiv:2105.01303v3`).

## Main declarations

- **Unconditional consistency, horizon convergence, and unscaled first-stage counterexample**
  (`namespace Papers.arxiv_2105_01303`):
  - `RKNNWeights.isLittleO_stageIncrements_sub`, `RKNNWeights.isLittleO_step_sub`,
    `RKNNWeights.isConsistentIntegrator_step`, `RKNNWeights.hasGlobalOrderOnHorizon_step`,
    `RKNNWeights.isConvergentOnHorizon_step`.
  - `RKNNWeights.unscaledStageIncrements`, `RKNNWeights.unscaledStep`,
    `RKNNWeights.unscaledStep_sub_flowOfLipschitz_const`,
    `RKNNWeights.tendsto_unscaledStep_sub_flowOfLipschitz_const`,
    `RKNNWeights.not_isConsistentIntegrator_unscaledStep`,
    `exists_consistent_step_and_not_unscaledStep`.
- **Scaled square loss, Taylor regularizer, and surrogate invariance**:
  - `scaledSqLoss`, `scaledSqLoss_nonneg`, `scaledSqLoss_self`,
    `isProperPointwiseLoss_scaledSqLoss`, `scaledSqLoss_eq_zero_iff`, `scaledSqLoss_ref_self`,
    `scaledSqLoss_lt_one_iff`, `isLeast_scaledSqLoss`, `eq_of_scaledSqLoss_le_self`,
    `exists_scaledSqLoss_lt_one_and_gt_one`.
  - `taylorOrderRegularizer`, `taylorOrderRegularizer_zero`, `taylorOrderRegularizer_nonneg`,
    `taylorOrderRegularizer_eq_zero_iff`, `taylorOrderRegularizer_eq_zero_iff_isBigO`,
    `taylorOrderRegularizer_eq_sum_odeJet_sub`, `taylorOrderRegularizer_surrogate_eq`,
    `taylorOrderRegularizer_flowOfLipschitz_surrogate_eq`,
    `iteratedDeriv_succ_pi_apply_of_hasDerivAt`, `isBigO_autonomousTaylorStep_sub_of_hasDerivAt_on`,
    `populationIntegratorObjective_taylorOrderRegularizer_eq_add`,
    `exists_taylorOrderRegularizer_eq_zero_and_pos`.
- **Empirical relative error, training objective, and Algorithm 1 early-stopping trajectory**:
  - `empiricalRelativeError`, `empiricalTrainingObjective`, `empiricalTrainingObjective_eq_add`,
    `empiricalRelativeError_nonneg`, `empiricalRelativeError_eq_zero_iff_of_nonneg`,
    `empiricalRelativeError_const`, `empiricalRelativeError_le_empiricalTrainingObjective`,
    `exists_lt_one_of_empiricalRelativeError_lt_one`, `empiricalRelativeError_lt_one_of_forall_lt`,
    `alg1Trajectory`, `alg1Trajectory_zero`, `alg1Trajectory_one`, `alg1Trajectory_succ_succ`,
    `alg1Trajectory_of_lt_of_le`, `alg1Trajectory_lt_of_stop`,
    `alg1Trajectory_eq_iterate_of_forall_not_lt`, `antitone_objective_comp_alg1Trajectory`,
    `alg1Trajectory_stop_and_objective_le`, `exists_improvement_of_alg1Trajectory_stop`.

## Source correspondence

- `method.tex`:
  - Proposition 3.1 (`method.tex:74–105`):
    `RKNNWeights.isLittleO_stageIncrements_sub`, `RKNNWeights.isLittleO_step_sub`,
    `RKNNWeights.isConsistentIntegrator_step`, `RKNNWeights.hasGlobalOrderOnHorizon_step`,
    `RKNNWeights.isConvergentOnHorizon_step`.
  - Section 3.2 (`Choice of Loss Function and Regularizer`, Eqs. (19)–(21), `method.tex:108–202`,
    `supplementary_materials.tex:127`): `scaledSqLoss`, `scaledSqLoss_lt_one_iff`,
    `isLeast_scaledSqLoss`, `taylorOrderRegularizer`, `taylorOrderRegularizer_eq_zero_iff`,
    `taylorOrderRegularizer_eq_zero_iff_isBigO`, `taylorOrderRegularizer_surrogate_eq`,
    `taylorOrderRegularizer_flowOfLipschitz_surrogate_eq`,
    `iteratedDeriv_succ_pi_apply_of_hasDerivAt`,
    `populationIntegratorObjective_taylorOrderRegularizer_eq_add`.
  - Section 3.3 & Algorithm 1 (`Learning algorithm`, `method.tex:296–340`):
    `empiricalRelativeError`, `empiricalTrainingObjective`, `alg1Trajectory`,
    `antitone_objective_comp_alg1Trajectory`, `alg1Trajectory_stop_and_objective_le`,
    `exists_improvement_of_alg1Trajectory_stop`.

## Formalization Notes

- **Missing step-size factor `h` in the first stage of `method.tex:12`**: under the literal
  unscaled formula (`RKNNWeights.unscaledStageIncrements`, `RKNNWeights.unscaledStep`), consistency
  fails for every `θ : RKNNWeights m` (`[NeZero m]`) on any nonzero constant vector field
  (`RKNNWeights.not_isConsistentIntegrator_unscaledStep`,
  `exists_consistent_step_and_not_unscaledStep`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology MeasureTheory
open scoped Asymptotics ContDiff NNReal

/-! ### Unconditional Consistency, Horizon Convergence, and Unscaled First-Stage Counterexample -/

section ConsistencyAndErratum

namespace RKNNWeights
variable {m : ℕ}

section NormedConsistency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For continuous `f : E → E`, every stage increment satisfies `k_i = h • f(y₀) + o(h)` as
`h → 0`. -/
theorem isLittleO_stageIncrements_sub (θ : RKNNWeights m) {f : E → E} (hf : Continuous f)
    (y₀ : E) (i : Fin m) : (fun h : ℝ ↦ θ.stageIncrements f h y₀ i - h • f y₀) =o[𝓝 0] id := by
  simpa only [RKNNWeights.stageIncrements_apply] using
    θ.toButcherTableau.isLittleO_smul_explicitStages_sub hf y₀ i

/-- Unconditional normed-space consistency: for `[NeZero m]`, continuous `f`, `y 0 = y₀`, and
`HasDerivAt y (f y₀) 0`, `θ.step f h y₀ - y h = o(h)` as `h → 0`. -/
theorem isLittleO_step_sub [NeZero m] (θ : RKNNWeights m) {f : E → E} (hf : Continuous f)
    {y : ℝ → E} {y₀ : E} (hy0 : y 0 = y₀) (hy' : HasDerivAt y (f y₀) 0) :
    (fun h : ℝ ↦ θ.step f h y₀ - y h) =o[𝓝 0] id := by
  simpa only [RKNNWeights.step_apply] using
    θ.toButcherTableau.isLittleO_explicitStep_sub_of_isOrderOne θ.toButcherTableau_isOrderOne hf
      hy0 hy'

section BanachFlow
variable [CompleteSpace E]

/-- For `[NeZero m]`, every `θ : RKNNWeights m` yields a consistent integrator for
`TauCeti.flowOfLipschitz v hv`. -/
theorem isConsistentIntegrator_step [NeZero m] (θ : RKNNWeights m) {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) :
    IsConsistentIntegrator (θ.step v) (TauCeti.flowOfLipschitz v hv) := by
  have hstep_eq : θ.step v = θ.toButcherTableau.explicitStep v :=
    funext fun h ↦ θ.step_def v h
  rw [hstep_eq]
  exact isConsistentIntegrator_explicitStep θ.toButcherTableau_isOrderOne hv

/-- Every `θ : RKNNWeights m` (`[NeZero m]`) achieves global convergence order `1` on `[0, T]`
along `TauCeti.flowOfLipschitz v hv`. -/
theorem hasGlobalOrderOnHorizon_step [NeZero m] (θ : RKNNWeights m) {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (T : ℝ) (y₀ : E) :
    HasGlobalOrderOnHorizon (θ.step v) (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) T 1 y₀ := by
  obtain ⟨C_glob, hC_nn, hbound⟩ :=
    θ.toButcherTableau.exists_explicitStep_iterate_sub_flowOfLipschitz_le
      θ.toButcherTableau_isOrderOne hv 1 T y₀
  have hstep_eq : θ.step v = θ.toButcherTableau.explicitStep v :=
    funext fun h ↦ θ.step_def v h
  rw [hasGlobalOrderOnHorizon_iff, hstep_eq]
  refine ⟨C_glob, hC_nn, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh n hnT
  have hstep := hbound hh y₀ hnT
  rw [sub_self, norm_zero, mul_zero, zero_add] at hstep
  rwa [globalTruncationError_apply, Real.rpow_one]

/-- Every `θ : RKNNWeights m` (`[NeZero m]`) is physical-horizon convergent on `[0, T]` along
`TauCeti.flowOfLipschitz v hv`. -/
theorem isConvergentOnHorizon_step [NeZero m] (θ : RKNNWeights m) {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (T : ℝ) (y₀ : E) :
    IsConvergentOnHorizon (θ.step v) (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) T y₀ :=
  (θ.hasGlobalOrderOnHorizon_step hv T y₀).isConvergentOnHorizon zero_lt_one

end BanachFlow
end NormedConsistency

/-! #### Unscaled First Stage `k_0 = f(y_n)` Fails Consistency -/

section UnscaledErratum

section Module
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Recursive stage increments with unscaled initial stage `k_0 = f(y_n)` (omitting `h •`) and
`k_i = h • f(N_i(y_n, k; θ_i))` for `0 < i.1`. -/
def unscaledStageIncrements (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) : Fin m → E
  | i =>
    if i.1 = 0 then f y_n
    else h • f (y_n + ∑ j : {j : Fin m // j < i},
      θ.stageCoeff i j • θ.unscaledStageIncrements f h y_n j.1)
termination_by i => i.1
decreasing_by exact j.2
lemma unscaledStageIncrements_def (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) :
    θ.unscaledStageIncrements f h y_n = fun i ↦
      if i.1 = 0 then f y_n
      else h • f (θ.submodelLayer i y_n (θ.unscaledStageIncrements f h y_n)) := by
  ext i; rw [unscaledStageIncrements, ← submodelLayer_apply]
lemma unscaledStageIncrements_apply (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E)
    (i : Fin m) :
    θ.unscaledStageIncrements f h y_n i =
      if i.1 = 0 then f y_n
      else h • f (θ.submodelLayer i y_n (θ.unscaledStageIncrements f h y_n)) :=
  congrFun (θ.unscaledStageIncrements_def f h y_n) i
@[simp, grind =] lemma unscaledStageIncrements_zero [NeZero m] (θ : RKNNWeights m) (f : E → E)
    (h : ℝ) (y_n : E) : θ.unscaledStageIncrements f h y_n 0 = f y_n := by
  rw [unscaledStageIncrements_apply]; simp
/-- For `0 < i.1`, `unscaledStageIncrements` applies `h • f` to `submodelLayer`. -/
theorem unscaledStageIncrements_of_pos (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E)
    {i : Fin m} (hi : 0 < i.1) :
    θ.unscaledStageIncrements f h y_n i =
      h • f (θ.submodelLayer i y_n (θ.unscaledStageIncrements f h y_n)) := by
  rw [unscaledStageIncrements_apply, ite_eq_right hi.ne']

/-- One-step map `θ.combinedLayer y_n (θ.unscaledStageIncrements f h y_n)` induced by omitting `h`
on the first stage. -/
noncomputable def unscaledStep (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) : E :=
  θ.combinedLayer y_n (θ.unscaledStageIncrements f h y_n)
lemma unscaledStep_def (θ : RKNNWeights m) (f : E → E) (h : ℝ) :
    θ.unscaledStep f h = fun y_n ↦ θ.combinedLayer y_n (θ.unscaledStageIncrements f h y_n) := by rfl
@[simp, grind =] lemma unscaledStep_apply (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) :
    θ.unscaledStep f h y_n = θ.combinedLayer y_n (θ.unscaledStageIncrements f h y_n) := by rfl

end Module

section Counterexample
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a constant vector field `fun _ ↦ v₀`, the one-step defect of `θ.unscaledStep` equals
`((1 - h) * θ.readoutWeights 0) • v₀` for every `h : ℝ`. -/
theorem unscaledStep_sub_flowOfLipschitz_const [NeZero m] (θ : RKNNWeights m) (v₀ y₀ : E)
    (h : ℝ) :
    θ.unscaledStep (fun _ ↦ v₀) h y₀ -
        TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀) h y₀ =
      ((1 - h) * θ.readoutWeights 0) • v₀ := by
  rw [unscaledStep_apply, combinedLayer_apply, flowOfLipschitz_const, add_sub_add_left_eq_sub,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
    unscaledStageIncrements_zero]
  have hcongr : ∑ i ∈ Finset.univ.erase (0 : Fin m),
      θ.readoutWeights i • θ.unscaledStageIncrements (fun _ ↦ v₀) h y₀ i =
      ∑ i ∈ Finset.univ.erase (0 : Fin m), (θ.readoutWeights i * h) • v₀ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ne : i ≠ 0 := Finset.ne_of_mem_erase hi
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hi_ne (Fin.ext h0)
    rw [θ.unscaledStageIncrements_of_pos _ h y₀ hi_pos, smul_smul]
  have hsum := θ.sum_readoutWeights
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))] at hsum
  have herase : ∑ i ∈ Finset.univ.erase (0 : Fin m), θ.readoutWeights i =
      1 - θ.readoutWeights 0 := by linarith
  rw [hcongr, ← Finset.sum_smul, ← Finset.sum_mul, herase, ← add_smul, ← sub_smul]
  congr 1; ring

/-- As `h → 0`, the truncation defect of `θ.unscaledStep` on `fun _ ↦ v₀` converges to
`θ.readoutWeights 0 • v₀`. -/
theorem tendsto_unscaledStep_sub_flowOfLipschitz_const [NeZero m] (θ : RKNNWeights m)
    (v₀ y₀ : E) :
    Tendsto (fun h : ℝ ↦ θ.unscaledStep (fun _ ↦ v₀) h y₀ -
        TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀) h y₀)
      (𝓝 0) (𝓝 (θ.readoutWeights 0 • v₀)) := by
  simp_rw [θ.unscaledStep_sub_flowOfLipschitz_const v₀ y₀]
  have hcont : Continuous (fun h : ℝ ↦ ((1 - h) * θ.readoutWeights 0) • v₀) := by fun_prop
  simpa using hcont.tendsto 0

/-- For `[NeZero m]`, every `θ : RKNNWeights m`, and every `v₀ ≠ 0`, `θ.unscaledStep (fun _ ↦ v₀)`
fails `IsConsistentIntegrator` for
`TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀)`. -/
theorem not_isConsistentIntegrator_unscaledStep [NeZero m] (θ : RKNNWeights m) {v₀ : E}
    (hv₀ : v₀ ≠ 0) :
    ¬ IsConsistentIntegrator (θ.unscaledStep (fun _ ↦ v₀))
        (TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀)) := by
  intro hcons
  have htend0 : Tendsto
      (fun h : ℝ ↦ localTruncationError (θ.unscaledStep (fun _ ↦ v₀))
        (TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀)) h 0) (𝓝[>] 0) (𝓝 0) :=
    (hcons.isLittleO_nhdsGT 0).trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have htend_pos : Tendsto
      (fun h : ℝ ↦ localTruncationError (θ.unscaledStep (fun _ ↦ v₀))
        (TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀)) h 0)
      (𝓝[>] 0) (𝓝 ‖θ.readoutWeights 0 • v₀‖) :=
    ((θ.tendsto_unscaledStep_sub_flowOfLipschitz_const v₀ 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).norm.congr
      fun h ↦ (localTruncationError_apply _ _ h 0).symm
  exact smul_ne_zero (θ.readoutWeights_ne_zero 0) hv₀
    (norm_eq_zero.mp (tendsto_nhds_unique htend_pos htend0))

end Counterexample
end UnscaledErratum
end RKNNWeights

/-- Separation witness on `[Nontrivial E]`: for `[NeZero m]` and every `θ : RKNNWeights m`, there
exists a `0`-Lipschitz field `v` on which `θ.step v` is consistent and horizon-convergent while
`θ.unscaledStep v` is inconsistent. -/
theorem exists_consistent_step_and_not_unscaledStep {m : ℕ} [NeZero m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (θ : RKNNWeights m) (T : ℝ) (y₀ : E) :
    ∃ (v : E → E) (hv : LipschitzWith 0 v),
      IsConsistentIntegrator (θ.step v) (TauCeti.flowOfLipschitz v hv) ∧
        IsConvergentOnHorizon (θ.step v) (fun t ↦ TauCeti.flowOfLipschitz v hv t y₀) T y₀ ∧
        ¬ IsConsistentIntegrator (θ.unscaledStep v) (TauCeti.flowOfLipschitz v hv) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v₀, LipschitzWith.const v₀,
    θ.isConsistentIntegrator_step (LipschitzWith.const v₀),
    θ.isConvergentOnHorizon_step (LipschitzWith.const v₀) T y₀,
    θ.not_isConsistentIntegrator_unscaledStep hv₀⟩

end ConsistencyAndErratum

/-! ### Section 3.2: Scaled Square Loss, Taylor Order Regularizer, and Surrogate Invariance -/

section ScaledSqLoss
variable {E : Type*} [NormedAddCommGroup E]

/-- Reference-scaled squared norm loss `‖y - yHat‖ ^ 2 / ‖y - yRef‖ ^ 2`. -/
noncomputable def scaledSqLoss (y yHat yRef : E) : ℝ := ‖y - yHat‖ ^ 2 / ‖y - yRef‖ ^ 2
lemma scaledSqLoss_def :
    scaledSqLoss (E := E) = fun y yHat yRef ↦ ‖y - yHat‖ ^ 2 / ‖y - yRef‖ ^ 2 := by rfl
@[simp, grind =] lemma scaledSqLoss_apply (y yHat yRef : E) :
    scaledSqLoss y yHat yRef = ‖y - yHat‖ ^ 2 / ‖y - yRef‖ ^ 2 := by rfl
/-- `scaledSqLoss` is non-negative everywhere. -/
theorem scaledSqLoss_nonneg (y yHat yRef : E) : 0 ≤ scaledSqLoss y yHat yRef :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)
/-- `scaledSqLoss` vanishes when `yHat = y`. -/
theorem scaledSqLoss_self (y yRef : E) : scaledSqLoss y y yRef = 0 := by simp [scaledSqLoss_apply]
/-- For any reference map `refOf : E → E` with non-vanishing discrepancy `∀ y : E, refOf y ≠ y`,
`(y, yHat) ↦ scaledSqLoss y yHat (refOf y)` satisfies `IsProperPointwiseLoss`. -/
theorem isProperPointwiseLoss_scaledSqLoss (refOf : E → E) (_hRef : ∀ y : E, refOf y ≠ y) :
    IsProperPointwiseLoss (fun y yHat : E ↦ scaledSqLoss y yHat (refOf y)) :=
  isProperPointwiseLoss_iff.mpr
    ⟨fun y yHat ↦ scaledSqLoss_nonneg y yHat (refOf y), fun y ↦ scaledSqLoss_self y (refOf y)⟩

/-- When `yRef ≠ y`, `scaledSqLoss y yHat yRef = 0` holds if and only if `yHat = y`. -/
theorem scaledSqLoss_eq_zero_iff {y yHat yRef : E} (hRef : yRef ≠ y) :
    scaledSqLoss y yHat yRef = 0 ↔ yHat = y := by
  have hden_ne : ‖y - yRef‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hRef.symm))
  rw [scaledSqLoss_apply, div_eq_zero_iff, or_iff_left hden_ne, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm]

/-- When `yRef ≠ y`, evaluating `scaledSqLoss` at `yHat = yRef` yields `1`. -/
theorem scaledSqLoss_ref_self {y yRef : E} (hRef : yRef ≠ y) : scaledSqLoss y yRef yRef = 1 :=
  div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hRef.symm)))

/-- When `yRef ≠ y`, `scaledSqLoss y yHat yRef < 1` holds iff `‖y - yHat‖ < ‖y - yRef‖`. -/
theorem scaledSqLoss_lt_one_iff {y yHat yRef : E} (hRef : yRef ≠ y) :
    scaledSqLoss y yHat yRef < 1 ↔ ‖y - yHat‖ < ‖y - yRef‖ := by
  have hden_pos : 0 < ‖y - yRef‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRef.symm))
  rw [scaledSqLoss_apply, div_lt_one hden_pos,
    sq_lt_sq₀ (norm_nonneg (y - yHat)) (norm_nonneg (y - yRef))]

/-- `yHat = y` globally minimizes `scaledSqLoss y · yRef` over `E`. -/
theorem isLeast_scaledSqLoss (y yRef : E) :
    IsLeast (Set.range fun yHat ↦ scaledSqLoss y yHat yRef) (scaledSqLoss y y yRef) := by
  refine ⟨Set.mem_range_self y, ?_⟩
  rintro _ ⟨yHat, rfl⟩; rw [scaledSqLoss_self]; exact scaledSqLoss_nonneg y yHat yRef

/-- When `yRef ≠ y`, `yHat = y` is the unique global minimizer of `scaledSqLoss y · yRef`. -/
theorem eq_of_scaledSqLoss_le_self {y yHat yRef : E} (hRef : yRef ≠ y)
    (hle : scaledSqLoss y yHat yRef ≤ scaledSqLoss y y yRef) : yHat = y := by
  rw [scaledSqLoss_self] at hle
  exact (scaledSqLoss_eq_zero_iff hRef).mp (le_antisymm hle (scaledSqLoss_nonneg y yHat yRef))

/-- Separation witness on `[Nontrivial E]` exhibiting predictions with `scaledSqLoss < 1` and
`scaledSqLoss > 1` for `yRef ≠ y`. -/
theorem exists_scaledSqLoss_lt_one_and_gt_one [NormedSpace ℝ E] [Nontrivial E] :
    ∃ y yRef yHat₁ yHat₂ : E, yRef ≠ y ∧
      scaledSqLoss y yHat₁ yRef < 1 ∧ 1 < scaledSqLoss y yHat₂ yRef := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hden_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  refine ⟨0, v, 0, (2 : ℝ) • v, hv, by rw [scaledSqLoss_self]; exact zero_lt_one, ?_⟩
  have hnum : ‖(0 : E) - (2 : ℝ) • v‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  rw [scaledSqLoss_apply, hnum, zero_sub, norm_neg, lt_div_iff₀ hden_pos]; linarith

end ScaledSqLoss

section TaylorOrderRegularizer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Order-`α` Taylor jet regularizer `∑_{i = 1}^α ‖(d^i / dh^i)|_{h = 0} (y h - Φ h y₀)‖ ^ 2`. -/
noncomputable def taylorOrderRegularizer (α : ℕ) (y : ℝ → E) (Φ : ℝ → E → E) (y₀ : E) : ℝ :=
  ∑ i ∈ Finset.Icc 1 α, ‖iteratedDeriv i (fun h : ℝ ↦ y h - Φ h y₀) 0‖ ^ 2
lemma taylorOrderRegularizer_def (α : ℕ) (y : ℝ → E) (Φ : ℝ → E → E) (y₀ : E) :
    taylorOrderRegularizer α y Φ y₀ =
      ∑ i ∈ Finset.Icc 1 α, ‖iteratedDeriv i (fun h : ℝ ↦ y h - Φ h y₀) 0‖ ^ 2 := by rfl
@[simp, grind =] lemma taylorOrderRegularizer_apply (α : ℕ) (y : ℝ → E) (Φ : ℝ → E → E)
    (y₀ : E) :
    taylorOrderRegularizer α y Φ y₀ =
      ∑ i ∈ Finset.Icc 1 α, ‖iteratedDeriv i (fun h : ℝ ↦ y h - Φ h y₀) 0‖ ^ 2 := by rfl
/-- At order `α = 0`, `taylorOrderRegularizer` vanishes identically. -/
theorem taylorOrderRegularizer_zero (y : ℝ → E) (Φ : ℝ → E → E) (y₀ : E) :
    taylorOrderRegularizer 0 y Φ y₀ = 0 := by simp [taylorOrderRegularizer_apply]
/-- `taylorOrderRegularizer` is non-negative for all `α`, `y`, `Φ`, and `y₀`. -/
theorem taylorOrderRegularizer_nonneg (α : ℕ) (y : ℝ → E) (Φ : ℝ → E → E) (y₀ : E) :
    0 ≤ taylorOrderRegularizer α y Φ y₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `taylorOrderRegularizer α y Φ y₀ = 0` iff `iteratedDeriv i (fun h ↦ y h - Φ h y₀) 0 = 0` for
every `i ∈ Finset.Icc 1 α`. -/
theorem taylorOrderRegularizer_eq_zero_iff {α : ℕ} {y : ℝ → E} {Φ : ℝ → E → E} {y₀ : E} :
    taylorOrderRegularizer α y Φ y₀ = 0 ↔
      ∀ i ∈ Finset.Icc 1 α, iteratedDeriv i (fun h : ℝ ↦ y h - Φ h y₀) 0 = 0 := by
  rw [taylorOrderRegularizer_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, norm_eq_zero]

/-- When `y 0 = y₀`, `Φ 0 y₀ = y₀`, and `h ↦ y h - Φ h y₀` is `C^{α + 1}` at `0`,
`taylorOrderRegularizer α y Φ y₀ = 0` holds iff `(fun h ↦ Φ h y₀ - y h) =O[𝓝 0] (· ^ (α + 1))`. -/
theorem taylorOrderRegularizer_eq_zero_iff_isBigO {α : ℕ} {y : ℝ → E} {Φ : ℝ → E → E} {y₀ : E}
    (hy0 : y 0 = y₀) (hΦ0 : Φ 0 y₀ = y₀)
    (hcd : ContDiffAt ℝ (α + 1) (fun h : ℝ ↦ y h - Φ h y₀) 0) :
    taylorOrderRegularizer α y Φ y₀ = 0 ↔
      (fun h : ℝ ↦ Φ h y₀ - y h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (α + 1)) := by
  have hg0 : (fun h : ℝ ↦ y h - Φ h y₀) 0 = 0 := by dsimp only; rw [hy0, hΦ0, sub_self]
  rw [taylorOrderRegularizer_eq_zero_iff,
    NumericalAnalysis.forall_iteratedDeriv_zero_iff_isBigO_pow hg0 hcd]
  exact ⟨fun h ↦ h.neg_left.congr' (Eventually.of_forall fun t ↦ neg_sub (y t) (Φ t y₀))
      EventuallyEq.rfl,
    fun h ↦ h.neg_left.congr' (Eventually.of_forall fun t ↦ neg_sub (Φ t y₀) (y t))
      EventuallyEq.rfl⟩

/-- Lie-jet representation of `taylorOrderRegularizer` along a local `C^n` autonomous ODE
solution on an open set `s` containing `0` (`α ≤ n`), depending on `y` solely through
`ODE.autonomousJet f i y₀`. -/
theorem taylorOrderRegularizer_eq_sum_odeJet_sub {f : E → E} {y : ℝ → E} {Φ : ℝ → E → E}
    {s : Set ℝ} {n α : ℕ} {y₀ : E} (hf : ContDiff ℝ n f) (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (f (y t)) t) (hy0 : y 0 = y₀)
    (hΦ : ContDiffAt ℝ α (fun h : ℝ ↦ Φ h y₀) 0) (hαn : α ≤ n) :
    taylorOrderRegularizer α y Φ y₀ =
      ∑ i ∈ Finset.Icc 1 α,
        ‖ODE.autonomousJet f i y₀ - iteratedDeriv i (fun h : ℝ ↦ Φ h y₀) 0‖ ^ 2 := by
  rw [taylorOrderRegularizer_apply]
  have hy_cd_full : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) y s :=
    ODE.contDiffOn_of_hasDerivAt_autonomous hs hy hf
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨_, hiα⟩ := Finset.mem_Icc.mp hi
  have hy_cd : ContDiffAt ℝ i y 0 :=
    (hy_cd_full.of_le (by exact_mod_cast (show i ≤ n + 1 by omega))).contDiffAt
      (hs.mem_nhds hs0)
  have hΦ_cd : ContDiffAt ℝ i (fun h : ℝ ↦ Φ h y₀) 0 := hΦ.of_le (by exact_mod_cast hiα)
  have hsub : iteratedDeriv i (fun h : ℝ ↦ y h - Φ h y₀) 0 =
      iteratedDeriv i y 0 - iteratedDeriv i (fun h : ℝ ↦ Φ h y₀) 0 := iteratedDeriv_sub hy_cd hΦ_cd
  have hin : ((i - 1 : ℕ) : ℕ∞ω) ≤ (n : ℕ∞ω) := by
    exact_mod_cast (Nat.sub_le i 1).trans (hiα.trans hαn)
  rw [hsub, ODE.iteratedDeriv_eq_autonomousJet_on hs hy hf hin hs0, hy0]

/-- Truncated Taylor surrogate invariance: for `f` of class `C^n`, `y' = f ∘ y` on an open
neighborhood `s` of `0` with `y 0 = y₀`, `h ↦ Φ h y₀` of class `C^α` at `0`, and `α ≤ n`, replacing
`y` by `fun h ↦ ODE.autonomousTaylorStep f n y₀ h` leaves `taylorOrderRegularizer` unchanged. -/
theorem taylorOrderRegularizer_surrogate_eq {f : E → E} {y : ℝ → E} {Φ : ℝ → E → E}
    {s : Set ℝ} {n α : ℕ} {y₀ : E} (hf : ContDiff ℝ n f) (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (f (y t)) t) (hy0 : y 0 = y₀)
    (hΦ : ContDiffAt ℝ α (fun h : ℝ ↦ Φ h y₀) 0) (hαn : α ≤ n) :
    taylorOrderRegularizer α y Φ y₀ =
      taylorOrderRegularizer α (fun h ↦ ODE.autonomousTaylorStep f n y₀ h) Φ y₀ := by
  rw [taylorOrderRegularizer_eq_sum_odeJet_sub hf hs hs0 hy hy0 hΦ hαn,
    taylorOrderRegularizer_apply]
  have htaylor_cd : ∀ i : ℕ, ContDiff ℝ i (ODE.autonomousTaylorStep f n y₀) := fun _ ↦
    ODE.contDiff_autonomousTaylorStep f n y₀
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨_, hiα⟩ := Finset.mem_Icc.mp hi
  have hsub : iteratedDeriv i
      (fun h : ℝ ↦ ODE.autonomousTaylorStep f n y₀ h - Φ h y₀) 0 =
      iteratedDeriv i (ODE.autonomousTaylorStep f n y₀) 0 -
        iteratedDeriv i (fun h : ℝ ↦ Φ h y₀) 0 :=
    iteratedDeriv_sub (htaylor_cd i).contDiffAt (hΦ.of_le (by exact_mod_cast hiα))
  rw [hsub, ODE.iteratedDeriv_autonomousTaylorStep_zero_of_le f (by omega) y₀]

/-- Specialization of `taylorOrderRegularizer_surrogate_eq` to `TauCeti.flowOfLipschitz`. -/
theorem taylorOrderRegularizer_flowOfLipschitz_surrogate_eq [CompleteSpace E] {f : E → E}
    {K : ℝ≥0} (hf_lip : LipschitzWith K f) {Φ : ℝ → E → E} {n α : ℕ} {y₀ : E}
    (hf_cd : ContDiff ℝ n f) (hΦ : ContDiffAt ℝ α (fun h : ℝ ↦ Φ h y₀) 0) (hαn : α ≤ n) :
    taylorOrderRegularizer α (fun h ↦ TauCeti.flowOfLipschitz f hf_lip h y₀) Φ y₀ =
      taylorOrderRegularizer α (fun h ↦ ODE.autonomousTaylorStep f n y₀ h) Φ y₀ :=
  taylorOrderRegularizer_surrogate_eq hf_cd isOpen_univ (Set.mem_univ 0)
    (fun t _ ↦ TauCeti.hasDerivAt_flowOfLipschitz hf_lip y₀ t) (Flow.map_zero_apply _ _) hΦ hαn

/-- Local order-`p` Taylor accuracy along any local autonomous ODE solution `y'(t) = f(y(t))` on an
open neighborhood `s` of `0` (`y 0 = y₀`) for any `C^p` vector field `f : E → E`. -/
theorem isBigO_autonomousTaylorStep_sub_of_hasDerivAt_on {f : E → E} {y : ℝ → E}
    {s : Set ℝ} {p : ℕ} {y₀ : E} (hf : ContDiff ℝ p f) (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (f (y t)) t) (hy0 : y 0 = y₀) :
    (fun h : ℝ ↦ ODE.autonomousTaylorStep f p y₀ h - y h) =O[𝓝 0] fun h : ℝ ↦ h ^ (p + 1) := by
  let g : ℝ → E := fun h ↦ ODE.autonomousTaylorStep f p y₀ h - y h
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [ODE.autonomousTaylorStep_zero_dt, hy0, sub_self]
  have hy_cd : ContDiffAt ℝ (p + 1) y 0 :=
    (ODE.contDiffOn_of_hasDerivAt_autonomous hs hy hf).contDiffAt (hs.mem_nhds hs0)
  have hg_cd : ContDiffAt ℝ (p + 1) g 0 :=
    ((ODE.contDiff_autonomousTaylorStep f p y₀).contDiffAt).sub hy_cd
  refine (NumericalAnalysis.forall_iteratedDeriv_zero_iff_isBigO_pow hg0 hg_cd).mp ?_
  intro i hi
  obtain ⟨_, hip⟩ := Finset.mem_Icc.mp hi
  have hin : ((i - 1 : ℕ) : ℕ∞ω) ≤ (p : ℕ∞ω) := by
    exact_mod_cast (Nat.sub_le i 1).trans hip
  have hsub : iteratedDeriv i g 0 =
      iteratedDeriv i (ODE.autonomousTaylorStep f p y₀) 0 - iteratedDeriv i y 0 :=
    iteratedDeriv_sub (ODE.contDiff_autonomousTaylorStep f p y₀).contDiffAt
      (hy_cd.of_le (by exact_mod_cast (by omega : i ≤ p + 1)))
  rw [hsub, ODE.iteratedDeriv_autonomousTaylorStep_zero_of_le f hip y₀,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hy hf hin hs0, hy0, sub_self]

/-- Coordinate chain-rule expansion of `(d^{m+1} y_i / dh^{m+1})` along a local solution
`y : ℝ → Fin d → ℝ` on an open set `s` (`m ≤ n`, `f` of class `C^n`, `t ∈ s`). -/
theorem iteratedDeriv_succ_pi_apply_of_hasDerivAt {d n m : ℕ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {y : ℝ → Fin d → ℝ} {s : Set ℝ}
    (hf : ContDiff ℝ n f) (hs : IsOpen s) (hy : ∀ t ∈ s, HasDerivAt y (f (y t)) t)
    (hm : m ≤ n) {t : ℝ} (ht : t ∈ s) (i : Fin d) :
    iteratedDeriv (m + 1) y t i =
      ∑ j : Fin d,
        MultiIndex.coordDeriv ℝ j (fun z : Fin d → ℝ ↦ ODE.autonomousJet f m z i) (y t) *
          f (y t) j := by
  have hmn : (m : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hm
  have hm1 : ((m + 1 - 1 : ℕ) : ℕ∞ω) ≤ (n : ℕ∞ω) := by simpa using hmn
  rw [ODE.iteratedDeriv_eq_autonomousJet_on hs hy hf hm1 ht]
  exact ODE.autonomousJet_succ_pi_apply
    (ODE.differentiable_autonomousJet (hf.of_le hmn) (y t)) i

/-- Additive step-distribution decoupling of `taylorOrderRegularizer` inside
`populationIntegratorObjective` when `ν` is a probability measure on `ℝ`. -/
theorem populationIntegratorObjective_taylorOrderRegularizer_eq_add {P Θ : Type*}
    [MeasurableSpace P] (μ : Measure P) [SFinite μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {loss : E → E → ℝ} {exactSol : P → ℝ → E} {step : Θ → P → ℝ → E → E} {init : P → E}
    {α : ℕ} {θ : Θ}
    (hIntLoss : Integrable
      (fun q : P × ℝ ↦ loss (exactSol q.1 q.2) (step θ q.1 q.2 (init q.1))) (μ.prod ν))
    (hIntReg : Integrable
      (fun p : P ↦ taylorOrderRegularizer α (exactSol p) (step θ p) (init p)) μ) :
    populationIntegratorObjective μ ν loss exactSol (fun θ p h ↦ step θ p h (init p))
        (fun θ p _ ↦ taylorOrderRegularizer α (exactSol p) (step θ p) (init p)) θ =
      (∫ q : P × ℝ, loss (exactSol q.1 q.2) (step θ q.1 q.2 (init q.1)) ∂(μ.prod ν)) +
        ∫ p : P, taylorOrderRegularizer α (exactSol p) (step θ p) (init p) ∂μ :=
  populationIntegratorObjective_const_reg_eq_add μ ν hIntLoss hIntReg

/-- Separation witness for `taylorOrderRegularizer` on `[Nontrivial E]`: along `y(h) = exp(h) • y₀`
(`y₀ ≠ 0`), order-2 Taylor step annihilates `taylorOrderRegularizer 2`, whereas forward Euler
annihilates `taylorOrderRegularizer 1` yet has `0 < taylorOrderRegularizer 2` (with genuine
initial-value and `ContDiffAt` regularity on both integrators). -/
theorem exists_taylorOrderRegularizer_eq_zero_and_pos [Nontrivial E] :
    ∃ (y₀ : E) (Φ₂ Φ₁ : ℝ → E → E),
      Φ₂ 0 y₀ = y₀ ∧ Φ₁ 0 y₀ = y₀ ∧
        ContDiffAt ℝ 3 (fun h : ℝ ↦ Φ₂ h y₀) 0 ∧ ContDiffAt ℝ 2 (fun h : ℝ ↦ Φ₁ h y₀) 0 ∧
        taylorOrderRegularizer 2 (fun h ↦ Real.exp h • y₀) Φ₂ y₀ = 0 ∧
        taylorOrderRegularizer 1 (fun h ↦ Real.exp h • y₀) Φ₁ y₀ = 0 ∧
        0 < taylorOrderRegularizer 2 (fun h ↦ Real.exp h • y₀) Φ₁ y₀ := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  have hy_deriv : ∀ t : ℝ, HasDerivAt (fun h : ℝ ↦ Real.exp h • y₀)
      ((id : E → E) (Real.exp t • y₀)) t := fun t ↦ (Real.hasDerivAt_exp t).smul_const y₀
  have hy0_eq : (fun h : ℝ ↦ Real.exp h • y₀) 0 = y₀ := by simp
  refine ⟨y₀, fun h z ↦ ODE.autonomousTaylorStep (id : E → E) 2 z h,
    fun h z ↦ z + h • z, ODE.autonomousTaylorStep_zero_dt _ 2 y₀, by simp,
    (ODE.contDiff_autonomousTaylorStep (id : E → E) 2 y₀).contDiffAt,
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt, ?_, ?_, ?_⟩
  · have hΦ₂_cd : ContDiffAt ℝ 2 (ODE.autonomousTaylorStep (id : E → E) 2 y₀) 0 :=
      (ODE.contDiff_autonomousTaylorStep (id : E → E) 2 y₀).contDiffAt
    rw [taylorOrderRegularizer_surrogate_eq contDiff_id isOpen_univ (Set.mem_univ 0)
      (fun t _ ↦ hy_deriv t) hy0_eq hΦ₂_cd le_rfl]
    simp [taylorOrderRegularizer_apply]
  · have hΦ₁_cd : ContDiffAt ℝ 1 (fun h : ℝ ↦ y₀ + h • y₀) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    rw [taylorOrderRegularizer_eq_sum_odeJet_sub (n := 1) contDiff_id isOpen_univ
      (Set.mem_univ 0) (fun t _ ↦ hy_deriv t) hy0_eq hΦ₁_cd le_rfl]
    have h1 : Finset.Icc 1 1 = {1} := rfl
    have hd : HasDerivAt (fun h : ℝ ↦ y₀ + h • y₀) y₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y₀).const_add y₀
    rw [h1, Finset.sum_singleton, ODE.autonomousJet_id, iteratedDeriv_one, hd.deriv,
      sub_self, norm_zero, sq]; ring
  · have hΦ₁_cd2 : ContDiffAt ℝ 2 (fun h : ℝ ↦ y₀ + h • y₀) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    rw [taylorOrderRegularizer_eq_sum_odeJet_sub (n := 2) contDiff_id isOpen_univ
      (Set.mem_univ 0) (fun t _ ↦ hy_deriv t) hy0_eq hΦ₁_cd2 le_rfl]
    have hd2 : iteratedDeriv 2 (fun h : ℝ ↦ y₀ + h • y₀) 0 = 0 := by
      have hlin : (fun h : ℝ ↦ y₀ + h • y₀) =
          ODE.autonomousTaylorStep (id : E → E) 1 y₀ := by
        ext h; rw [ODE.autonomousTaylorStep_one, id_eq]
      rw [hlin]
      exact ODE.iteratedDeriv_autonomousTaylorStep_zero_of_gt (id : E → E) (by omega) y₀
    let termFn : ℕ → ℝ := fun i ↦
      ‖ODE.autonomousJet (id : E → E) i y₀ - iteratedDeriv i (fun h : ℝ ↦ y₀ + h • y₀) 0‖ ^ 2
    have hterm2_pos : 0 < termFn 2 := by
      dsimp only [termFn]; rw [ODE.autonomousJet_id, hd2, sub_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr hy₀)
    exact lt_of_lt_of_le hterm2_pos
      (Finset.single_le_sum (f := termFn) (fun _ _ ↦ sq_nonneg _) (by simp))

end TaylorOrderRegularizer

/-! ### Section 3.3: Empirical Relative Error, Training Objective, and Early-Stopping Loop -/

section LearningAlgorithm

section EmpiricalObjectives
variable {ι : Type*}

/-- Empirical relative error `γ = |D|⁻¹ * ∑_{j ∈ D} lossVal j` over `D : Finset ι`. -/
noncomputable def empiricalRelativeError (D : Finset ι) (lossVal : ι → ℝ) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ j ∈ D, lossVal j
lemma empiricalRelativeError_def (D : Finset ι) (lossVal : ι → ℝ) :
    empiricalRelativeError D lossVal = (D.card : ℝ)⁻¹ * ∑ j ∈ D, lossVal j := by rfl
@[simp, grind =] lemma empiricalRelativeError_apply (D : Finset ι) (lossVal : ι → ℝ) :
    empiricalRelativeError D lossVal = (D.card : ℝ)⁻¹ * ∑ j ∈ D, lossVal j := by rfl

/-- Empirical regularized training objective `ℓ = |D|⁻¹ * ∑_{j ∈ D} (lossVal j + regVal j)`. -/
noncomputable def empiricalTrainingObjective (D : Finset ι) (lossVal regVal : ι → ℝ) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ j ∈ D, (lossVal j + regVal j)
lemma empiricalTrainingObjective_def (D : Finset ι) (lossVal regVal : ι → ℝ) :
    empiricalTrainingObjective D lossVal regVal =
      (D.card : ℝ)⁻¹ * ∑ j ∈ D, (lossVal j + regVal j) := by rfl
@[simp, grind =] lemma empiricalTrainingObjective_apply (D : Finset ι) (lossVal regVal : ι → ℝ) :
    empiricalTrainingObjective D lossVal regVal =
      (D.card : ℝ)⁻¹ * ∑ j ∈ D, (lossVal j + regVal j) := by rfl

/-- Additive decomposition `ℓ = γ + |D|⁻¹ * ∑_{j ∈ D} regVal j`. -/
theorem empiricalTrainingObjective_eq_add (D : Finset ι) (lossVal regVal : ι → ℝ) :
    empiricalTrainingObjective D lossVal regVal =
      empiricalRelativeError D lossVal + (D.card : ℝ)⁻¹ * ∑ j ∈ D, regVal j := by
  rw [empiricalTrainingObjective_apply, empiricalRelativeError_apply, Finset.sum_add_distrib,
    mul_add]

/-- Non-negativity of `empiricalRelativeError` under non-negative sample losses on `D`. -/
theorem empiricalRelativeError_nonneg {D : Finset ι} {lossVal : ι → ℝ}
    (hloss : ∀ j ∈ D, 0 ≤ lossVal j) : 0 ≤ empiricalRelativeError D lossVal :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D.card)) (Finset.sum_nonneg hloss)

/-- On `D.Nonempty`, a non-negative sample loss has zero `empiricalRelativeError` iff it vanishes
at every `j ∈ D`. -/
theorem empiricalRelativeError_eq_zero_iff_of_nonneg {D : Finset ι} (hD : D.Nonempty)
    {lossVal : ι → ℝ} (hloss : ∀ j ∈ D, 0 ≤ lossVal j) :
    empiricalRelativeError D lossVal = 0 ↔ ∀ j ∈ D, lossVal j = 0 := by
  have hinv_ne : (D.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hD.card_pos.ne')
  rw [empiricalRelativeError_apply, mul_eq_zero, or_iff_right hinv_ne,
    Finset.sum_eq_zero_iff_of_nonneg hloss]

/-- On `D.Nonempty`, the empirical relative error of a constant value `c` equals `c`. -/
theorem empiricalRelativeError_const {D : Finset ι} (hD : D.Nonempty) (c : ℝ) :
    empiricalRelativeError D (fun _ ↦ c) = c := by
  have hcard_ne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
  rw [empiricalRelativeError_apply, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]

/-- Under non-negative sample regularizers on `D`, `empiricalRelativeError` is bounded above by
`empiricalTrainingObjective`. -/
theorem empiricalRelativeError_le_empiricalTrainingObjective {D : Finset ι}
    {lossVal regVal : ι → ℝ} (hreg : ∀ j ∈ D, 0 ≤ regVal j) :
    empiricalRelativeError D lossVal ≤ empiricalTrainingObjective D lossVal regVal := by
  rw [empiricalTrainingObjective_eq_add]
  exact le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D.card)) (Finset.sum_nonneg hreg))

/-- Guarded improvement guarantee: on `D.Nonempty` with `∀ j ∈ D, yRef j ≠ y j`,
`empiricalRelativeError D (fun j ↦ scaledSqLoss (y j) (yHat j) (yRef j)) < 1` implies strict norm
improvement `‖y j - yHat j‖ < ‖y j - yRef j‖` on at least one sample `j ∈ D`. -/
theorem exists_lt_one_of_empiricalRelativeError_lt_one {E : Type*} [NormedAddCommGroup E]
    {D : Finset ι} (hD : D.Nonempty) {y yHat yRef : ι → E} (hRef : ∀ j ∈ D, yRef j ≠ y j)
    (hγ : empiricalRelativeError D (fun j ↦ scaledSqLoss (y j) (yHat j) (yRef j)) < 1) :
    ∃ j ∈ D, ‖y j - yHat j‖ < ‖y j - yRef j‖ := by
  by_contra! hno
  have hge_one : ∀ j ∈ D, 1 ≤ scaledSqLoss (y j) (yHat j) (yRef j) := fun j hj ↦ by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (hno j hj) ((scaledSqLoss_lt_one_iff (hRef j hj)).mp hlt)
  have hsum_ge : (D.card : ℝ) ≤ ∑ j ∈ D, scaledSqLoss (y j) (yHat j) (yRef j) := by
    simpa using Finset.sum_le_sum hge_one
  have hcard_pos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  have hγ_ge : 1 ≤ empiricalRelativeError D (fun j ↦ scaledSqLoss (y j) (yHat j) (yRef j)) := by
    rw [empiricalRelativeError_apply, ← inv_mul_cancel₀ hcard_pos.ne']
    exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
  linarith

/-- Converse uniform-improvement bound: on `D.Nonempty`, if `yRef j ≠ y j` and
`‖y j - yHat j‖ < ‖y j - yRef j‖` for every `j ∈ D`, then `empiricalRelativeError < 1`. -/
theorem empiricalRelativeError_lt_one_of_forall_lt {E : Type*} [NormedAddCommGroup E]
    {D : Finset ι} (hD : D.Nonempty) {y yHat yRef : ι → E} (hRef : ∀ j ∈ D, yRef j ≠ y j)
    (himp : ∀ j ∈ D, ‖y j - yHat j‖ < ‖y j - yRef j‖) :
    empiricalRelativeError D (fun j ↦ scaledSqLoss (y j) (yHat j) (yRef j)) < 1 := by
  have hsum_lt : ∑ j ∈ D, scaledSqLoss (y j) (yHat j) (yRef j) < (D.card : ℝ) := by
    simpa using Finset.sum_lt_sum_of_nonempty hD fun j hj ↦
      (scaledSqLoss_lt_one_iff (hRef j hj)).mpr (himp j hj)
  have hcard_pos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  rw [empiricalRelativeError_apply, ← inv_mul_cancel₀ hcard_pos.ne']
  exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)

end EmpiricalObjectives

section EarlyStoppingTrajectory
variable {Θ : Type*}

/-- Parameter iterate sequence `alg1Trajectory opt γ ε θ₀ : ℕ → Θ` of Algorithm 1: starting from
`θ₀`, each iteration applies `opt` and then checks the early-stopping threshold `γ θ < ε`
(matching `method.tex:312–336`, where iteration `k = 0` runs `opt` before checking `γ < ε`). -/
noncomputable def alg1Trajectory (opt : Θ → Θ) (γ : Θ → ℝ) (ε : ℝ) (θ₀ : Θ) : ℕ → Θ
  | 0 => θ₀
  | 1 => opt θ₀
  | k + 2 =>
    let θ := alg1Trajectory opt γ ε θ₀ (k + 1)
    if γ θ < ε then θ else opt θ
@[simp, grind =] lemma alg1Trajectory_zero (opt : Θ → Θ) (γ : Θ → ℝ) (ε : ℝ) (θ₀ : Θ) :
    alg1Trajectory opt γ ε θ₀ 0 = θ₀ := by rfl
@[simp, grind =] lemma alg1Trajectory_one (opt : Θ → Θ) (γ : Θ → ℝ) (ε : ℝ) (θ₀ : Θ) :
    alg1Trajectory opt γ ε θ₀ 1 = opt θ₀ := by rfl
@[simp, grind =] lemma alg1Trajectory_succ_succ (opt : Θ → Θ) (γ : Θ → ℝ) (ε : ℝ) (θ₀ : Θ)
    (k : ℕ) :
    alg1Trajectory opt γ ε θ₀ (k + 2) =
      if γ (alg1Trajectory opt γ ε θ₀ (k + 1)) < ε then alg1Trajectory opt γ ε θ₀ (k + 1)
      else opt (alg1Trajectory opt γ ε θ₀ (k + 1)) := by rfl

/-- Early-stopping stationarity: once `γ (alg1Trajectory opt γ ε θ₀ k) < ε` holds after at least
one optimizer step (`1 ≤ k`), every iterate `n ≥ k` equals `alg1Trajectory opt γ ε θ₀ k`. -/
theorem alg1Trajectory_of_lt_of_le {opt : Θ → Θ} {γ : Θ → ℝ} {ε : ℝ} {θ₀ : Θ} {k n : ℕ}
    (hk : 1 ≤ k) (hstop : γ (alg1Trajectory opt γ ε θ₀ k) < ε) (hkn : k ≤ n) :
    alg1Trajectory opt γ ε θ₀ n = alg1Trajectory opt γ ε θ₀ k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [alg1Trajectory_succ_succ, ih hkm, ite_eq_left hstop]

/-- If `γ (alg1Trajectory opt γ ε θ₀ k) < ε` triggers at step `k` (`1 ≤ k ≤ N`), then
`γ (alg1Trajectory opt γ ε θ₀ N) < ε`. -/
theorem alg1Trajectory_lt_of_stop {opt : Θ → Θ} {γ : Θ → ℝ} {ε : ℝ} {θ₀ : Θ} {k N : ℕ}
    (hk : 1 ≤ k) (hstop : γ (alg1Trajectory opt γ ε θ₀ k) < ε) (hkN : k ≤ N) :
    γ (alg1Trajectory opt γ ε θ₀ N) < ε := by
  rw [alg1Trajectory_of_lt_of_le hk hstop hkN]; exact hstop

/-- Prior to early stopping (`∀ j, 1 ≤ j → j < k → ¬ (γ (alg1Trajectory opt γ ε θ₀ j) < ε)`),
`alg1Trajectory` coincides with `opt^[k] θ₀`. -/
theorem alg1Trajectory_eq_iterate_of_forall_not_lt {opt : Θ → Θ} {γ : Θ → ℝ} {ε : ℝ} {θ₀ : Θ}
    {k : ℕ} (hrun : ∀ j, 1 ≤ j → j < k → ¬ (γ (alg1Trajectory opt γ ε θ₀ j) < ε)) :
    alg1Trajectory opt γ ε θ₀ k = opt^[k] θ₀ := by
  rcases k with _ | m
  · rfl
  · induction m with
    | zero => rfl
    | succ r ih =>
      rw [alg1Trajectory_succ_succ,
        ite_eq_right (hrun (r + 1) (by omega) (Nat.lt_succ_self (r + 1))),
        ih (fun j hj1 hj2 ↦ hrun j hj1 (Nat.lt_succ_of_lt hj2)),
        ← Function.iterate_succ_apply' opt (r + 1) θ₀]

/-- Objective monotonicity: if `∀ θ, ℓ (opt θ) ≤ ℓ θ`, then
`k ↦ ℓ (alg1Trajectory opt γ ε θ₀ k)` is antitone on `ℕ`. -/
theorem antitone_objective_comp_alg1Trajectory {opt : Θ → Θ} {γ ℓ : Θ → ℝ} {ε : ℝ} (θ₀ : Θ)
    (hopt : ∀ θ : Θ, ℓ (opt θ) ≤ ℓ θ) :
    Antitone (fun k : ℕ ↦ ℓ (alg1Trajectory opt γ ε θ₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rcases k with _ | m
    · rw [alg1Trajectory_one, alg1Trajectory_zero]; exact hopt θ₀
    · rw [alg1Trajectory_succ_succ]
      split_ifs with hlt
      · exact le_rfl
      · exact hopt _

/-- Combined early-stopping and objective-descent guarantee at budget `N ≥ k ≥ 1`. -/
theorem alg1Trajectory_stop_and_objective_le {opt : Θ → Θ} {γ ℓ : Θ → ℝ} {ε : ℝ} {θ₀ : Θ}
    {k N : ℕ} (hk : 1 ≤ k) (hopt : ∀ θ : Θ, ℓ (opt θ) ≤ ℓ θ)
    (hstop : γ (alg1Trajectory opt γ ε θ₀ k) < ε) (hkN : k ≤ N) :
    γ (alg1Trajectory opt γ ε θ₀ N) < ε ∧ ℓ (alg1Trajectory opt γ ε θ₀ N) ≤ ℓ θ₀ :=
  ⟨alg1Trajectory_lt_of_stop hk hstop hkN,
    antitone_objective_comp_alg1Trajectory θ₀ hopt (Nat.zero_le N)⟩

/-- End-to-end empirical training guarantee: when `alg1Trajectory` halts at `1 ≤ k ≤ N` with
tolerance `ε ≤ 1` on `D.Nonempty` (`yRef j ≠ y j`), the returned parameter reduces
`empiricalTrainingObjective` and strictly improves over `yRef` on at least one sample `j ∈ D`. -/
theorem exists_improvement_of_alg1Trajectory_stop {ι E : Type*} [NormedAddCommGroup E]
    {D : Finset ι} (hD : D.Nonempty) {y yRef : ι → E} (hRef : ∀ j ∈ D, yRef j ≠ y j)
    {yHat : Θ → ι → E} {regVal : Θ → ι → ℝ} {opt : Θ → Θ} {ε : ℝ} (hε : ε ≤ 1)
    {θ₀ : Θ} {k N : ℕ} (hk : 1 ≤ k)
    (hopt : ∀ θ : Θ,
        empiricalTrainingObjective D (fun j ↦ scaledSqLoss (y j) (yHat (opt θ) j) (yRef j))
          (regVal (opt θ)) ≤
        empiricalTrainingObjective D (fun j ↦ scaledSqLoss (y j) (yHat θ j) (yRef j)) (regVal θ))
    (hstop : empiricalRelativeError D (fun j ↦ scaledSqLoss (y j)
        (yHat (alg1Trajectory opt
          (fun θ ↦ empiricalRelativeError D (fun j ↦ scaledSqLoss (y j) (yHat θ j) (yRef j)))
          ε θ₀ k) j) (yRef j)) < ε) (hkN : k ≤ N) :
    let γFn : Θ → ℝ := fun θ ↦
      empiricalRelativeError D (fun j ↦ scaledSqLoss (y j) (yHat θ j) (yRef j))
    let θRet : Θ := alg1Trajectory opt γFn ε θ₀ N
    empiricalTrainingObjective D (fun j ↦ scaledSqLoss (y j) (yHat θRet j) (yRef j))
        (regVal θRet) ≤
      empiricalTrainingObjective D (fun j ↦ scaledSqLoss (y j) (yHat θ₀ j) (yRef j))
        (regVal θ₀) ∧ ∃ j ∈ D, ‖y j - yHat θRet j‖ < ‖y j - yRef j‖ := by
  intro γFn θRet
  let ℓFn : Θ → ℝ := fun θ ↦
    empiricalTrainingObjective D (fun j ↦ scaledSqLoss (y j) (yHat θ j) (yRef j)) (regVal θ)
  obtain ⟨hγ_lt, hℓ_le⟩ :=
    alg1Trajectory_stop_and_objective_le (γ := γFn) (ℓ := ℓFn) hk hopt hstop hkN
  exact ⟨hℓ_le, exists_lt_one_of_empiricalRelativeError_lt_one hD hRef (hγ_lt.trans_le hε)⟩

end EarlyStoppingTrajectory
end LearningAlgorithm

end Papers.arxiv_2105_01303
