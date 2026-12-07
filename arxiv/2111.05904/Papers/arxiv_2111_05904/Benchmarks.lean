module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac E. Weintraub, Alexander Von Moll,
   Christian Carrizales, Nicholas Hanlon, Zachariah Fuchs, "An Optimal Engagement Zone Avoidance
   Scenario in 2-D", arXiv:2111.05904, https://arxiv.org/abs/2111.05904. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_05904.ScenarioAB
public import Papers.arxiv_2111_05904.ScenarioCD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.Field

/-!
# Cross-Scenario Synthesis, Penalty Asymptotics, and Planar Avoidance Benchmark

This module synthesizes the four optimal control formulations (Scenarios A, B, C, and D) of
Weintraub et al., *An Optimal Engagement Zone Avoidance Scenario in 2-D* (`arXiv:2111.05904v2`),
establishing the cross-scenario value bounds, zero-weight reduction to Scenario A, large-weight
penalty decay toward Scenario B, repaired arrival-time interval bounds, collapse of Scenario D at
minimum arrival time to the Scenario A straight-line trajectory, and complete joint verification on
the concrete planar engagement-zone avoidance benchmark, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_05904.scenarioCCostSet`, `Papers.arxiv_2111_05904.optimalCostC`:
  achievable cost set and infimum value `J_C^*` for the mixed arrival-time and soft penalty
  problem (Scenario C), with lower-boundedness (`bddBelow_scenarioCCostSet`), monotonicity in the
  penalty weight (`optimalCostC_mono_kEZ`), and the sandwich bound
  `minArrivalTimeA_le_optimalCostC_le_minArrivalTimeB`.
- `Papers.arxiv_2111_05904.optimalCostC_zero_weight`,
  `Papers.arxiv_2111_05904.scenarioC_zero_weight_minimizer_eq_straightLine`: equivalence of
  Scenario C at `k_{EZ} = 0` with Scenario A (`optimalCostC = t_{f,A}` and trajectory rigidity to
  `straightLineTrajectory`).
- `Papers.arxiv_2111_05904.costD_le_div_kEZ_of_costC_le_minArrivalTimeB`,
  `Papers.arxiv_2111_05904.costD_le_div_kEZ_of_scenarioC_optimal`,
  `Papers.arxiv_2111_05904.tendsto_penaltyBound_atTop_zero`,
  `Papers.arxiv_2111_05904.tendsto_costD_atTop_zero`: quantitative `O(1 / k_{EZ})` decay of the
  integrated engagement-zone penalty `J_D` along `t_{f,B}`-competitive and Scenario C optimal
  trajectories as `k_{EZ} → ∞`.
- `Papers.arxiv_2111_05904.tfC_mem_Icc_minArrivalTimeAB`,
  `Papers.arxiv_2111_05904.tfC_mem_Ico_minArrivalTimeAB_of_pos_costD`,
  `Papers.arxiv_2111_05904.tfC_lt_minArrivalTimeB_iff_pos_costD`,
  `Papers.arxiv_2111_05904.remark_tfC_halfOpen_counterexample`: sharp closed-interval bound
  `t_{f,C} ∈ [t_{f,A}, t_{f,B}]` for Scenario C optimal arrival times, strict upper bound
  `t_{f,C} < t_{f,B}` if and only if positive engagement-zone penalty is incurred, and concrete
  counterexample to the half-open interval when `t_{f,A} = t_{f,B}`.
- `Papers.arxiv_2111_05904.scenarioD_at_minArrivalTimeA_eq_straightLine`,
  `Papers.arxiv_2111_05904.costD_eq_at_minArrivalTimeA`: collapse of Scenario D at specified
  arrival time `t_{\mathrm{go}} = t_{f,A}` to the unique Scenario A straight-line trajectory and
  cost.
- `Papers.arxiv_2111_05904.benchmarkX0`, `Papers.arxiv_2111_05904.benchmarkXf`,
  `Papers.arxiv_2111_05904.benchmarkVT`, `Papers.arxiv_2111_05904.benchmarkRmax`,
  `Papers.arxiv_2111_05904.benchmarkTgoD`, `Papers.arxiv_2111_05904.benchmarkWaypoint`,
  `Papers.arxiv_2111_05904.benchmarkDetourTime`,
  `Papers.arxiv_2111_05904.benchmarkDetourTrajectory`,
  `Papers.arxiv_2111_05904.benchmarkDetourHeading`: concrete planar benchmark `(1, 3)ᵀ →
  (-1/2, -3)ᵀ` at `v_T = 1`, `R_{\mathrm{max}} = 2`, `t_{\mathrm{go}} = 25/4`, with verified
  exterior endpoints, exact `t_{f,A} = √153 / 2`, straight-line engagement-zone violation,
  constructive two-segment avoidance witness, strict separation `t_{f,A} < 25/4 < t_{f,B}`, and
  necessity of engagement-zone entry on `[0, 25/4]`.

## Source correspondence

Cross-scenario comparisons in Section III (lines 270–285), Section IV.C–IV.D (lines 564–587), and
the numerical benchmark configuration in Section V (`sec:results`, lines 607–625) of
`arXiv:2111.05904`:
- Zero-gain reduction `k_{EZ} = 0` to Scenario A and large-gain `k_{EZ} → ∞` penalty convergence
  toward Scenario B (line 270): `scenarioCCostSet`, `optimalCostC`, `bddBelow_scenarioCCostSet`,
  `optimalCostC_zero_weight`, `scenarioC_zero_weight_minimizer_eq_straightLine`,
  `minArrivalTimeA_le_optimalCostC_le_minArrivalTimeB`, `optimalCostC_mono_kEZ`,
  `costD_le_div_kEZ_of_costC_le_minArrivalTimeB`, `costD_le_div_kEZ_of_scenarioC_optimal`,
  `tendsto_penaltyBound_atTop_zero`, `tendsto_costD_atTop_zero`.
- Unnumbered Remark `t_{f,C} \in [t_{f,A}, t_{f,B})` on Scenario C arrival time (lines 564–570)
  and Scenario D arrival-time interval `t_{\mathrm{go}} \in [t_{f,A}, t_{f,B})` (lines 274–285,
  574): `tfC_mem_Icc_minArrivalTimeAB`, `tfC_mem_Ico_minArrivalTimeAB_of_pos_costD`,
  `tfC_lt_minArrivalTimeB_iff_pos_costD`, `remark_tfC_halfOpen_counterexample`.
- Reduction of Scenario D at `t_{\mathrm{go}} = t_{f,A}` to the Scenario A straight-line
  trajectory (line 586): `scenarioD_at_minArrivalTimeA_eq_straightLine`,
  `costD_eq_at_minArrivalTimeA`.
- Section V planar benchmark `\mathbf{x}_0 = (1, 3)^\top`, `\mathbf{x}_f = (-0.5, -3)^\top`,
  `v_T = 1`, `R_{\mathrm{max}} = 2`, `R_{\mathrm{min}} = 0`, and `t_{f,D} = 6.25 \in
  [t_{f,A}, t_{f,B}]` (`sec:results`, lines 607–625): `benchmarkX0`, `benchmarkXf`,
  `benchmarkVT`, `benchmarkRmax`, `benchmarkTgoD`, `benchmarkRmax_lt_targetRange_benchmarkX0`,
  `benchmarkRmax_lt_targetRange_benchmarkXf`, `ezPathConstraint_benchmarkX0_neg`,
  `ezPathConstraint_benchmarkXf_neg`, `minArrivalTimeA_benchmark_eq`,
  `minArrivalTimeA_benchmark_lt_tgoD`, `benchmark_straightLine_enters_ez`,
  `benchmarkWaypoint`, `benchmarkDetourTime`, `benchmarkDetourTrajectory`,
  `benchmarkDetourHeading`, `isAdmissibleTrajectory_benchmarkDetour`,
  `isEzAvoidingTrajectory_benchmarkDetour`, `scenarioBTimeSet_benchmark_nonempty`,
  `benchmarkTgoD_lt_minArrivalTimeB`, `benchmarkTgoD_mem_Ioo_minArrivalTimeAB`,
  `benchmarkTgoD_mem_Icc_minArrivalTimeAB`, `benchmark_not_ezAvoiding_at_tgoD`,
  `benchmark_exists_pos_ezPathConstraint_at_tgoD`,
  `benchmark_scenarioD_penaltyAdmissible_nonempty`.

## Formalization notes

In the unnumbered Remark of Section IV.C (lines 564–570) and in equation (15) on line 275 (repeated
on line 574) of `arXiv:2111.05904` (`v1`), the Scenario C optimal arrival time `t_{f,C}` and
Scenario D specified arrival time `t_{\mathrm{go}}` are written in the half-open interval
`[t_{f,A}, t_{f,B})` (whereas Section V line 609 writes the closed interval `[t_{f,A}, t_{f,B}]`,
and lines 273–274 interchange Scenarios A and B in the surrounding prose). Whenever the Scenario A
straight-line trajectory already avoids the engagement zone, `t_{f,A} = t_{f,B}` and the half-open
interval `Set.Ico (minArrivalTimeA vT x₀ xf) (minArrivalTimeB vT Rmax x₀ xf)` is empty, so no
minimizer can satisfy `t_{f,C} ∈ [t_{f,A}, t_{f,B})`. We prove this on the concrete exterior
instance `v_T = 1`, `R_{\mathrm{max}} = 2`, `k_{EZ} = 1`, `x_0 = (3, 0)ᵀ`, `x_f = (3, 4)ᵀ` in
`remark_tfC_halfOpen_counterexample`, and establish the repaired closed-interval bound
`Set.Icc (minArrivalTimeA vT x₀ xf) (minArrivalTimeB vT Rmax x₀ xf)` in
`tfC_mem_Icc_minArrivalTimeAB` together with strict `<` if and only if positive engagement-zone
penalty is incurred (`tfC_mem_Ico_minArrivalTimeAB_of_pos_costD`,
`tfC_lt_minArrivalTimeB_iff_pos_costD`).
-/

public section

namespace Papers.arxiv_2111_05904

open Filter MeasureTheory Set Topology

/-! ### Private trajectory-interpolation and concatenation helpers -/

private lemma straightLineTrajectory_eq_line {vT : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} (hne : x₀ ≠ xf) (t : ℝ) :
    straightLineTrajectory vT x₀ xf t =
      x₀ + (t / minArrivalTimeA vT x₀ xf) • (xf - x₀) := by
  set T := minArrivalTimeA vT x₀ xf
  have hT : 0 < T := (minArrivalTimeA_pos_iff hv).mpr hne
  have hdist : dist x₀ xf = vT * T := by
    dsimp only [T]
    rw [minArrivalTimeA_def]
    field_simp [hv.ne']
  calc straightLineTrajectory vT x₀ xf t
      = x₀ + (t / (vT * T)) • ((vT * T) • targetVelocity vT (straightLineHeading x₀ xf)) := by
        rw [straightLineTrajectory_def, smul_smul,
          div_mul_cancel₀ t (mul_ne_zero hv.ne' hT.ne')]
    _ = x₀ + (t / (vT * T)) • (vT • (xf - x₀)) := by
        rw [← hdist, dist_smul_targetVelocity_straightLineHeading]
    _ = x₀ + (t / T) • (xf - x₀) := by
        rw [smul_smul]
        congr 2
        field_simp [hv.ne', hT.ne']

private lemma isPenaltyAdmissibleTrajectory_straightLine {vT Rmax : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    (havoid : ∀ t ∈ Set.Icc 0 (minArrivalTimeA vT x₀ xf),
      straightLineTrajectory vT x₀ xf t ≠ 0) :
    IsPenaltyAdmissibleTrajectory vT Rmax (minArrivalTimeA vT x₀ xf) x₀ xf
      (straightLineTrajectory vT x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) := by
  have hadm := isAdmissibleTrajectory_straightLineTrajectory hv x₀ xf
  rw [isPenaltyAdmissibleTrajectory_iff]
  exact ⟨hadm, havoid,
    intervalIntegrable_ezPenalty_of_continuousOn_off_finset hadm.nonneg_tf hadm.continuousOn
      havoid ⟨∅, continuousOn_const⟩⟩

private noncomputable def twoSegmentTrajectory (vT : ℝ)
    (x₀ w xf : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ minArrivalTimeA vT x₀ w then
    straightLineTrajectory vT x₀ w t
  else
    straightLineTrajectory vT w xf (t - minArrivalTimeA vT x₀ w)

private noncomputable def twoSegmentHeading (x₀ w xf : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  if t ≤ minArrivalTimeA 1 x₀ w then
    straightLineHeading x₀ w
  else
    straightLineHeading w xf

private lemma continuous_twoSegmentTrajectory {vT : ℝ} (hv : 0 < vT)
    (x₀ w xf : EuclideanSpace ℝ (Fin 2)) :
    Continuous (twoSegmentTrajectory vT x₀ w xf) := by
  have hc1 : Continuous (straightLineTrajectory vT x₀ w) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_straightLineTrajectory vT x₀ w t).continuousAt
  have hc2 : Continuous (fun t ↦ straightLineTrajectory vT w xf (t - minArrivalTimeA vT x₀ w)) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_straightLineTrajectory vT w xf t).continuousAt).comp
      (continuous_id.sub continuous_const)
  refine Continuous.if_le hc1 hc2 continuous_id continuous_const fun t ht ↦ ?_
  have ht' : t = minArrivalTimeA vT x₀ w := ht
  rw [ht', sub_self, straightLineTrajectory_minArrivalTimeA hv, straightLineTrajectory_zero]

private lemma isAdmissibleTrajectory_twoSegment_unit
    (x₀ w xf : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleTrajectory 1 (minArrivalTimeA 1 x₀ w + minArrivalTimeA 1 w xf) x₀ xf
      (twoSegmentTrajectory 1 x₀ w xf) (twoSegmentHeading x₀ w xf) := by
  set T₁ := minArrivalTimeA 1 x₀ w
  set T₂ := minArrivalTimeA 1 w xf
  have hT₁ : 0 ≤ T₁ := minArrivalTimeA_nonneg zero_le_one x₀ w
  have hT₂ : 0 ≤ T₂ := minArrivalTimeA_nonneg zero_le_one w xf
  rw [isAdmissibleTrajectory_iff]
  refine ⟨add_nonneg hT₁ hT₂, ?_, ?_,
    (continuous_twoSegmentTrajectory one_pos x₀ w xf).continuousOn, ?_, ?_, ?_⟩
  · change (if (0 : ℝ) ≤ T₁ then straightLineTrajectory 1 x₀ w 0 else _) = x₀
    rw [ite_eq_left hT₁, straightLineTrajectory_zero]
  · rw [mem_terminalSet_iff]
    change (if T₁ + T₂ ≤ T₁ then straightLineTrajectory 1 x₀ w (T₁ + T₂)
      else straightLineTrajectory 1 w xf (T₁ + T₂ - T₁)) = xf
    split_ifs with hle
    · have hT₂_zero : T₂ = 0 := le_antisymm (by linarith) hT₂
      have hw_eq : w = xf := by
        by_contra hne
        linarith [(minArrivalTimeA_pos_iff one_pos).mpr hne]
      rw [hT₂_zero, add_zero, straightLineTrajectory_minArrivalTimeA one_pos, hw_eq]
    · rw [add_sub_cancel_left, straightLineTrajectory_minArrivalTimeA one_pos]
  · intro t _
    change (if t ≤ T₁ then straightLineHeading x₀ w else straightLineHeading w xf) ∈
      admissibleHeadingSet
    split_ifs <;> exact straightLineHeading_mem_admissibleHeadingSet _ _
  · have hint1 : IntervalIntegrable
        (fun t ↦ targetVelocity 1 (twoSegmentHeading x₀ w xf t)) volume 0 T₁ := by
      refine (intervalIntegrable_const
        (c := targetVelocity 1 (straightLineHeading x₀ w))).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hT₁] at ht
      change targetVelocity 1 _ = targetVelocity 1 (if t ≤ T₁ then _ else _)
      rw [ite_eq_left ht.2]
    have hint2 : IntervalIntegrable
        (fun t ↦ targetVelocity 1 (twoSegmentHeading x₀ w xf t)) volume T₁ (T₁ + T₂) := by
      refine (intervalIntegrable_const
        (c := targetVelocity 1 (straightLineHeading w xf))).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (le_add_of_nonneg_right hT₂)] at ht
      change targetVelocity 1 _ = targetVelocity 1 (if t ≤ T₁ then _ else _)
      rw [ite_eq_right (not_le.mpr ht.1)]
    exact hint1.trans hint2
  · refine ⟨{T₁}, fun t ht ↦ ?_⟩
    have hne_T₁ : t ≠ T₁ := by simpa using ht.2
    rcases lt_or_gt_of_ne hne_T₁ with hlt | hgt
    · have hev : twoSegmentTrajectory 1 x₀ w xf =ᶠ[𝓝 t] straightLineTrajectory 1 x₀ w := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ite_eq_left (le_of_lt hs)
      have hψ : twoSegmentHeading x₀ w xf t = straightLineHeading x₀ w :=
        ite_eq_left hlt.le
      rw [hψ]
      exact (hasDerivAt_straightLineTrajectory 1 x₀ w t).congr_of_eventuallyEq hev
    · have hev : twoSegmentTrajectory 1 x₀ w xf =ᶠ[𝓝 t]
          fun s ↦ straightLineTrajectory 1 w xf (s - T₁) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact ite_eq_right (not_le.mpr hs)
      have hψ : twoSegmentHeading x₀ w xf t = straightLineHeading w xf :=
        ite_eq_right (not_le.mpr hgt)
      rw [hψ]
      have hsub : HasDerivAt (fun s ↦ s - T₁) 1 t := by
        simpa using (hasDerivAt_id t).sub_const T₁
      have hshift : HasDerivAt (fun s ↦ straightLineTrajectory 1 w xf (s - T₁))
          (targetVelocity 1 (straightLineHeading w xf)) t := by
        rw [funext fun s ↦ straightLineTrajectory_def 1 w xf (s - T₁)]
        simpa using (hsub.smul_const (targetVelocity 1 (straightLineHeading w xf))).const_add w
      exact hshift.congr_of_eventuallyEq hev

private lemma continuousOn_twoSegmentHeading_off_breakpoint
    (x₀ w xf : EuclideanSpace ℝ (Fin 2)) (tf : ℝ) :
    ContinuousOn (twoSegmentHeading x₀ w xf)
      (Set.Icc 0 tf \ ({minArrivalTimeA 1 x₀ w} : Finset ℝ)) := by
  set T₁ := minArrivalTimeA 1 x₀ w
  intro t ht
  have hne : t ≠ T₁ := by simpa [T₁] using ht.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousAt (fun _ : ℝ ↦ straightLineHeading x₀ w) t := continuousAt_const
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    change (if s ≤ T₁ then straightLineHeading x₀ w else straightLineHeading w xf) = _
    exact ite_eq_left (le_of_lt hs)
  · refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousAt (fun _ : ℝ ↦ straightLineHeading w xf) t := continuousAt_const
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    change (if s ≤ T₁ then straightLineHeading x₀ w else straightLineHeading w xf) = _
    exact ite_eq_right (not_le.mpr hs)

/-! ### Cross-scenario synthesis, Scenario C value set, and penalty asymptotics -/

/-- Set of achievable objective values `J_C` in Scenario C over all penalty-admissible trajectories
from `x₀` to `xf` at speed `vT`, engagement-zone radius `Rmax`, and penalty weight `kEZ`. -/
def scenarioCCostSet (vT Rmax kEZ : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  {J | ∃ tf x ψT,
    IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT ∧ costC Rmax kEZ tf x ψT = J}

/-- Definitional unfolding of `scenarioCCostSet`. -/
lemma scenarioCCostSet_def (vT Rmax kEZ : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    scenarioCCostSet vT Rmax kEZ x₀ xf =
      {J | ∃ tf x ψT,
        IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT ∧ costC Rmax kEZ tf x ψT = J} := by
  rfl

/-- Membership characterization for `scenarioCCostSet`. -/
@[simp, grind =]
lemma mem_scenarioCCostSet_iff {vT Rmax kEZ J : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)} :
    J ∈ scenarioCCostSet vT Rmax kEZ x₀ xf ↔
      ∃ tf x ψT,
        IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT ∧ costC Rmax kEZ tf x ψT = J := by
  rw [scenarioCCostSet_def, Set.mem_ofPred_eq]

/-- Every achievable Scenario C cost at `0 < vT` and `0 ≤ kEZ` is bounded below by the Scenario A
minimum arrival time `minArrivalTimeA vT x₀ xf`. -/
lemma minArrivalTimeA_le_of_mem_scenarioCCostSet {vT Rmax kEZ J : ℝ} (hv : 0 < vT) (hk : 0 ≤ kEZ)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} (hJ : J ∈ scenarioCCostSet vT Rmax kEZ x₀ xf) :
    minArrivalTimeA vT x₀ xf ≤ J := by
  obtain ⟨tf, x, ψT, hadm, rfl⟩ := mem_scenarioCCostSet_iff.mp hJ
  have hkin := (isPenaltyAdmissibleTrajectory_iff.mp hadm).1
  exact (minArrivalTimeA_le_of_admissible hv hkin).trans (tf_le_costC_of_penaltyAdmissible hk hadm)

/-- For `0 < vT` and `0 ≤ kEZ`, `scenarioCCostSet vT Rmax kEZ x₀ xf` is bounded below. -/
lemma bddBelow_scenarioCCostSet {vT : ℝ} (hv : 0 < vT) (Rmax : ℝ) {kEZ : ℝ} (hk : 0 ≤ kEZ)
    (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    BddBelow (scenarioCCostSet vT Rmax kEZ x₀ xf) :=
  ⟨minArrivalTimeA vT x₀ xf, fun _ hJ ↦ minArrivalTimeA_le_of_mem_scenarioCCostSet hv hk hJ⟩

/-- Infimum objective value `J_C^* = sInf (scenarioCCostSet vT Rmax kEZ x₀ xf)` for Scenario C. -/
noncomputable def optimalCostC (vT Rmax kEZ : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (scenarioCCostSet vT Rmax kEZ x₀ xf)

/-- Definitional unfolding of `optimalCostC`. -/
lemma optimalCostC_def (vT Rmax kEZ : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    optimalCostC vT Rmax kEZ x₀ xf = sInf (scenarioCCostSet vT Rmax kEZ x₀ xf) := by rfl

/-- For `0 < vT` and `0 ≤ kEZ`, `optimalCostC` bounds below the Scenario C cost of every
penalty-admissible trajectory. -/
lemma optimalCostC_le_costC {vT Rmax kEZ tf : ℝ} (hv : 0 < vT) (hk : 0 ≤ kEZ)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT) :
    optimalCostC vT Rmax kEZ x₀ xf ≤ costC Rmax kEZ tf x ψT := by
  rw [optimalCostC_def]
  exact csInf_le (bddBelow_scenarioCCostSet hv Rmax hk x₀ xf)
    (mem_scenarioCCostSet_iff.mpr ⟨tf, x, ψT, hadm, rfl⟩)

/-- **Zero-weight equivalence of Scenario C and Scenario A.** When `kEZ = 0`, `0 < vT`, and the
Scenario A straight-line trajectory avoids the singular origin `0`, the Scenario C optimal value
equals `minArrivalTimeA vT x₀ xf`. -/
theorem optimalCostC_zero_weight {vT Rmax : ℝ} (hv : 0 < vT)
    (x₀ xf : EuclideanSpace ℝ (Fin 2))
    (havoid_origin : ∀ t ∈ Set.Icc 0 (minArrivalTimeA vT x₀ xf),
      straightLineTrajectory vT x₀ xf t ≠ 0) :
    optimalCostC vT Rmax 0 x₀ xf = minArrivalTimeA vT x₀ xf := by
  have hadm_sl := isPenaltyAdmissibleTrajectory_straightLine (Rmax := Rmax) hv havoid_origin
  have hle : optimalCostC vT Rmax 0 x₀ xf ≤ minArrivalTimeA vT x₀ xf := by
    simpa only [costC_zero_weight] using optimalCostC_le_costC hv le_rfl hadm_sl
  have hne : (scenarioCCostSet vT Rmax 0 x₀ xf).Nonempty :=
    ⟨_, mem_scenarioCCostSet_iff.mpr ⟨_, _, _, hadm_sl, rfl⟩⟩
  have hge : minArrivalTimeA vT x₀ xf ≤ optimalCostC vT Rmax 0 x₀ xf := by
    rw [optimalCostC_def]
    exact le_csInf hne fun _ hJ ↦ minArrivalTimeA_le_of_mem_scenarioCCostSet hv le_rfl hJ
  exact le_antisymm hle hge

/-- **Minimizer rigidity at `kEZ = 0`.** Any penalty-admissible minimizer of Scenario C at zero
penalty weight `kEZ = 0` (when `0 < vT` and `straightLineTrajectory` avoids `0`) achieves arrival
time `tf = minArrivalTimeA vT x₀ xf` and coincides identically with `straightLineTrajectory` on
`[0, minArrivalTimeA vT x₀ xf]`. -/
theorem scenarioC_zero_weight_minimizer_eq_straightLine {vT Rmax tf : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (havoid_origin : ∀ t ∈ Set.Icc 0 (minArrivalTimeA vT x₀ xf),
      straightLineTrajectory vT x₀ xf t ≠ 0)
    (hadm : IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT)
    (hopt : ∀ tf' x' ψT', IsPenaltyAdmissibleTrajectory vT Rmax tf' x₀ xf x' ψT' →
      costC Rmax 0 tf x ψT ≤ costC Rmax 0 tf' x' ψT') :
    tf = minArrivalTimeA vT x₀ xf ∧
      ∀ t ∈ Set.Icc 0 (minArrivalTimeA vT x₀ xf), x t = straightLineTrajectory vT x₀ xf t := by
  have hadm_sl := isPenaltyAdmissibleTrajectory_straightLine (Rmax := Rmax) hv havoid_origin
  have hkin := (isPenaltyAdmissibleTrajectory_iff.mp hadm).1
  have hle : tf ≤ minArrivalTimeA vT x₀ xf := by
    simpa only [costC_zero_weight] using hopt _ _ _ hadm_sl
  have htf_eq : tf = minArrivalTimeA vT x₀ xf :=
    le_antisymm hle (minArrivalTimeA_le_of_admissible hv hkin)
  subst htf_eq
  exact ⟨rfl, eq_straightLineTrajectory_of_admissible_minArrivalTimeA hv hkin⟩

/-- **Cross-scenario value sandwich (`t_{f,A} ≤ J_C^* ≤ t_{f,B}`).** Whenever `0 < vT`, `0 ≤ kEZ`,
and at least one engagement-zone-avoiding trajectory exists (`scenarioBTimeSet.Nonempty`),
`scenarioCCostSet` is nonempty and `optimalCostC` lies between `minArrivalTimeA` and
`minArrivalTimeB`. -/
theorem minArrivalTimeA_le_optimalCostC_le_minArrivalTimeB {vT Rmax kEZ : ℝ}
    (hv : 0 < vT) (hk : 0 ≤ kEZ) {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    (hneB : (scenarioBTimeSet vT Rmax x₀ xf).Nonempty) :
    (scenarioCCostSet vT Rmax kEZ x₀ xf).Nonempty ∧
      minArrivalTimeA vT x₀ xf ≤ optimalCostC vT Rmax kEZ x₀ xf ∧
      optimalCostC vT Rmax kEZ x₀ xf ≤ minArrivalTimeB vT Rmax x₀ xf := by
  have ⟨tf₀, htf₀⟩ := hneB
  obtain ⟨x₀B, ψ₀B, hadm₀, hez₀⟩ := mem_scenarioBTimeSet_iff.mp htf₀
  have hpen₀ := hadm₀.isPenaltyAdmissibleTrajectory_of_ezAvoiding hez₀
  have hneC : (scenarioCCostSet vT Rmax kEZ x₀ xf).Nonempty :=
    ⟨_, mem_scenarioCCostSet_iff.mpr ⟨tf₀, x₀B, ψ₀B, hpen₀, rfl⟩⟩
  refine ⟨hneC, ?_, ?_⟩
  · rw [optimalCostC_def]
    exact le_csInf hneC fun _ hJ ↦ minArrivalTimeA_le_of_mem_scenarioCCostSet hv hk hJ
  · rw [minArrivalTimeB_def]
    refine le_csInf hneB fun tfB htfB ↦ ?_
    obtain ⟨xB, ψB, hadmB, hezB⟩ := mem_scenarioBTimeSet_iff.mp htfB
    have hpenB := hadmB.isPenaltyAdmissibleTrajectory_of_ezAvoiding hezB
    calc optimalCostC vT Rmax kEZ x₀ xf
        ≤ costC Rmax kEZ tfB xB ψB := optimalCostC_le_costC hv hk hpenB
      _ = tfB := by rw [costC_eq_costB_of_ezAvoiding hadmB.nonneg_tf hezB, costB_eq]

/-- **Monotonicity of `optimalCostC` in the penalty weight `kEZ`.** For `0 ≤ k₁ ≤ k₂`, increasing
the engagement-zone penalty weight cannot decrease `optimalCostC`. -/
theorem optimalCostC_mono_kEZ {vT Rmax k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    optimalCostC vT Rmax k₁ x₀ xf ≤ optimalCostC vT Rmax k₂ x₀ xf := by
  rw [optimalCostC_def, optimalCostC_def]
  by_cases hex : ∃ tf x ψT, IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT
  · obtain ⟨tf₀, x₀', ψ₀', hadm₀⟩ := hex
    have hbdd₁ : BddBelow (scenarioCCostSet vT Rmax k₁ x₀ xf) := by
      refine ⟨0, fun J hJ ↦ ?_⟩
      obtain ⟨tf, x, ψT, hadm, rfl⟩ := mem_scenarioCCostSet_iff.mp hJ
      exact (isPenaltyAdmissibleTrajectory_iff.mp hadm).1.nonneg_tf.trans
        (tf_le_costC_of_penaltyAdmissible hk₁ hadm)
    have hne₂ : (scenarioCCostSet vT Rmax k₂ x₀ xf).Nonempty :=
      ⟨_, mem_scenarioCCostSet_iff.mpr ⟨tf₀, x₀', ψ₀', hadm₀, rfl⟩⟩
    refine le_csInf hne₂ fun J₂ hJ₂ ↦ ?_
    obtain ⟨tf, x, ψT, hadm, rfl⟩ := mem_scenarioCCostSet_iff.mp hJ₂
    have hle_cost : costC Rmax k₁ tf x ψT ≤ costC Rmax k₂ tf x ψT := by
      rw [costC_eq_add_mul_costD, costC_eq_add_mul_costD]
      linarith [mul_le_mul_of_nonneg_right hk₁₂ (costD_nonneg_of_penaltyAdmissible hadm)]
    exact (csInf_le hbdd₁ (mem_scenarioCCostSet_iff.mpr ⟨tf, x, ψT, hadm, rfl⟩)).trans hle_cost
  · have hemp₁ : scenarioCCostSet vT Rmax k₁ x₀ xf = ∅ := by
      ext J
      simp only [mem_scenarioCCostSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨tf, x, ψT, hadm, -⟩
      exact hex ⟨tf, x, ψT, hadm⟩
    have hemp₂ : scenarioCCostSet vT Rmax k₂ x₀ xf = ∅ := by
      ext J
      simp only [mem_scenarioCCostSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨tf, x, ψT, hadm, -⟩
      exact hex ⟨tf, x, ψT, hadm⟩
    rw [hemp₁, hemp₂]

/-- Every Scenario C optimal trajectory achieves a cost bounded above by `minArrivalTimeB` whenever
`scenarioBTimeSet` is nonempty. -/
lemma costC_le_minArrivalTimeB_of_optimal {vT Rmax kEZ tfC : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {xC : ℝ → EuclideanSpace ℝ (Fin 2)} {ψC : ℝ → ℝ}
    (hne : (scenarioBTimeSet vT Rmax x₀ xf).Nonempty)
    (hopt : ∀ tf x ψT, IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT →
      costC Rmax kEZ tfC xC ψC ≤ costC Rmax kEZ tf x ψT) :
    costC Rmax kEZ tfC xC ψC ≤ minArrivalTimeB vT Rmax x₀ xf := by
  rw [minArrivalTimeB_def]
  refine le_csInf hne fun tfB htfB ↦ ?_
  obtain ⟨xB, ψB, hadmB, hezB⟩ := mem_scenarioBTimeSet_iff.mp htfB
  have hpenB := hadmB.isPenaltyAdmissibleTrajectory_of_ezAvoiding hezB
  calc costC Rmax kEZ tfC xC ψC
      ≤ costC Rmax kEZ tfB xB ψB := hopt tfB xB ψB hpenB
    _ = tfB := by rw [costC_eq_costB_of_ezAvoiding hadmB.nonneg_tf hezB, costB_eq]

/-- **Quantitative `O(1 / kEZ)` engagement-zone penalty bound.** Along any penalty-admissible
trajectory `(x, ψT)` with `0 < vT`, `0 < kEZ`, and `costC Rmax kEZ tf x ψT ≤ minArrivalTimeB`,
the integrated engagement-zone penalty `costD` satisfies
`0 ≤ costD Rmax tf x ψT ≤ (minArrivalTimeB vT Rmax x₀ xf - minArrivalTimeA vT x₀ xf) / kEZ`. -/
theorem costD_le_div_kEZ_of_costC_le_minArrivalTimeB {vT Rmax kEZ tf : ℝ}
    (hv : 0 < vT) (hk : 0 < kEZ) {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT)
    (hcomp : costC Rmax kEZ tf x ψT ≤ minArrivalTimeB vT Rmax x₀ xf) :
    0 ≤ costD Rmax tf x ψT ∧
      costD Rmax tf x ψT ≤ (minArrivalTimeB vT Rmax x₀ xf - minArrivalTimeA vT x₀ xf) / kEZ := by
  refine ⟨costD_nonneg_of_penaltyAdmissible hadm, ?_⟩
  have htfA : minArrivalTimeA vT x₀ xf ≤ tf :=
    minArrivalTimeA_le_of_admissible hv (isPenaltyAdmissibleTrajectory_iff.mp hadm).1
  rw [costC_eq_add_mul_costD] at hcomp
  rw [le_div_iff₀ hk, mul_comm]
  linarith

/-- Specialization of `costD_le_div_kEZ_of_costC_le_minArrivalTimeB` to any Scenario C optimal
trajectory when `scenarioBTimeSet` is nonempty. -/
theorem costD_le_div_kEZ_of_scenarioC_optimal {vT Rmax kEZ tfC : ℝ}
    (hv : 0 < vT) (hk : 0 < kEZ) {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {xC : ℝ → EuclideanSpace ℝ (Fin 2)} {ψC : ℝ → ℝ}
    (hne : (scenarioBTimeSet vT Rmax x₀ xf).Nonempty)
    (hadmC : IsPenaltyAdmissibleTrajectory vT Rmax tfC x₀ xf xC ψC)
    (hopt : ∀ tf x ψT, IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT →
      costC Rmax kEZ tfC xC ψC ≤ costC Rmax kEZ tf x ψT) :
    costD Rmax tfC xC ψC ≤
      (minArrivalTimeB vT Rmax x₀ xf - minArrivalTimeA vT x₀ xf) / kEZ :=
  (costD_le_div_kEZ_of_costC_le_minArrivalTimeB hv hk hadmC
    (costC_le_minArrivalTimeB_of_optimal hne hopt)).2

/-- The upper bound `(minArrivalTimeB vT Rmax x₀ xf - minArrivalTimeA vT x₀ xf) / kEZ` on the
integrated engagement-zone penalty converges to `0` as `kEZ → ∞`. -/
theorem tendsto_penaltyBound_atTop_zero (vT Rmax : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun kEZ : ℝ ↦ (minArrivalTimeB vT Rmax x₀ xf - minArrivalTimeA vT x₀ xf) / kEZ)
      atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- **Large-penalty asymptotic vanishing of `costD` (`kEZ → ∞`).** Along any family of
penalty-admissible, `minArrivalTimeB`-competitive trajectories indexed by `kEZ → ∞` at speed
`0 < vT`, the integrated engagement-zone violation penalty `costD` converges to `0`. -/
theorem tendsto_costD_atTop_zero {vT Rmax : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {tf : ℝ → ℝ}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ → ℝ}
    (hadm : ∀ᶠ kEZ in atTop,
      IsPenaltyAdmissibleTrajectory vT Rmax (tf kEZ) x₀ xf (x kEZ) (ψT kEZ) ∧
        costC Rmax kEZ (tf kEZ) (x kEZ) (ψT kEZ) ≤ minArrivalTimeB vT Rmax x₀ xf) :
    Tendsto (fun kEZ ↦ costD Rmax (tf kEZ) (x kEZ) (ψT kEZ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_penaltyBound_atTop_zero vT Rmax x₀ xf) ?_ ?_
  · filter_upwards [hadm] with kEZ hk
    exact costD_nonneg_of_penaltyAdmissible hk.1
  · filter_upwards [eventually_gt_atTop 0, hadm] with kEZ hkpos hk
    exact (costD_le_div_kEZ_of_costC_le_minArrivalTimeB hv hkpos hk.1 hk.2).2

/-! ### Repaired Scenario C arrival-time bounds, erratum, and Scenario D at `t_{f,A}` -/

/-- **Repaired Scenario C arrival-time interval (`t_{f,C} ∈ [t_{f,A}, t_{f,B}]`).** Whenever
`0 < vT`, `0 ≤ kEZ`, `scenarioBTimeSet` is nonempty, and `(xC, ψC)` is a Scenario C optimal
trajectory on `[0, tfC]`, the optimal arrival time `tfC` lies in the closed interval
`Set.Icc (minArrivalTimeA vT x₀ xf) (minArrivalTimeB vT Rmax x₀ xf)`. -/
theorem tfC_mem_Icc_minArrivalTimeAB {vT Rmax kEZ tfC : ℝ} (hv : 0 < vT) (hk : 0 ≤ kEZ)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {xC : ℝ → EuclideanSpace ℝ (Fin 2)} {ψC : ℝ → ℝ}
    (hne : (scenarioBTimeSet vT Rmax x₀ xf).Nonempty)
    (hadmC : IsPenaltyAdmissibleTrajectory vT Rmax tfC x₀ xf xC ψC)
    (hopt : ∀ tf x ψT, IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT →
      costC Rmax kEZ tfC xC ψC ≤ costC Rmax kEZ tf x ψT) :
    tfC ∈ Set.Icc (minArrivalTimeA vT x₀ xf) (minArrivalTimeB vT Rmax x₀ xf) := by
  have hkin := (isPenaltyAdmissibleTrajectory_iff.mp hadmC).1
  refine ⟨minArrivalTimeA_le_of_admissible hv hkin, ?_⟩
  exact (tf_le_costC_of_penaltyAdmissible hk hadmC).trans
    (costC_le_minArrivalTimeB_of_optimal hne hopt)

/-- **Strict upper arrival-time bound under positive penalty (`t_{f,C} ∈ [t_{f,A}, t_{f,B})`).**
If `0 < vT`, `0 < kEZ`, `scenarioBTimeSet` is nonempty, and a Scenario C optimal trajectory
`(xC, ψC)` incurs strictly positive integrated engagement-zone penalty
(`0 < costD Rmax tfC xC ψC`), then `tfC` lies in the half-open interval
`Set.Ico (minArrivalTimeA vT x₀ xf) (minArrivalTimeB vT Rmax x₀ xf)`. -/
theorem tfC_mem_Ico_minArrivalTimeAB_of_pos_costD {vT Rmax kEZ tfC : ℝ}
    (hv : 0 < vT) (hk : 0 < kEZ) {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {xC : ℝ → EuclideanSpace ℝ (Fin 2)} {ψC : ℝ → ℝ}
    (hne : (scenarioBTimeSet vT Rmax x₀ xf).Nonempty)
    (hadmC : IsPenaltyAdmissibleTrajectory vT Rmax tfC x₀ xf xC ψC)
    (hopt : ∀ tf x ψT, IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT →
      costC Rmax kEZ tfC xC ψC ≤ costC Rmax kEZ tf x ψT)
    (hpen : 0 < costD Rmax tfC xC ψC) :
    tfC ∈ Set.Ico (minArrivalTimeA vT x₀ xf) (minArrivalTimeB vT Rmax x₀ xf) := by
  have hIcc := tfC_mem_Icc_minArrivalTimeAB hv hk.le hne hadmC hopt
  refine ⟨hIcc.1, ?_⟩
  have hle := costC_le_minArrivalTimeB_of_optimal hne hopt
  rw [costC_eq_add_mul_costD] at hle
  linarith [mul_pos hk hpen]

/-- **Equivalence between strict arrival-time speedup (`t_{f,C} < t_{f,B}`) and positive penalty.**
For distinct endpoints `x₀ ≠ xf`, `0 < vT`, `0 < kEZ`, nonempty `scenarioBTimeSet`, and any
Scenario C optimal trajectory `(xC, ψC)` with continuous heading on `[0, tfC]`, the strict upper
inequality `tfC < minArrivalTimeB vT Rmax x₀ xf` holds if and only if strictly positive
engagement-zone penalty `0 < costD Rmax tfC xC ψC` is incurred. -/
theorem tfC_lt_minArrivalTimeB_iff_pos_costD {vT Rmax kEZ tfC : ℝ}
    (hv : 0 < vT) (hk : 0 < kEZ) {x₀ xf : EuclideanSpace ℝ (Fin 2)} (hne_pts : x₀ ≠ xf)
    {xC : ℝ → EuclideanSpace ℝ (Fin 2)} {ψC : ℝ → ℝ}
    (hne : (scenarioBTimeSet vT Rmax x₀ xf).Nonempty)
    (hadmC : IsPenaltyAdmissibleTrajectory vT Rmax tfC x₀ xf xC ψC)
    (hψ_cont : ContinuousOn ψC (Set.Icc 0 tfC))
    (hopt : ∀ tf x ψT, IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT →
      costC Rmax kEZ tfC xC ψC ≤ costC Rmax kEZ tf x ψT) :
    tfC < minArrivalTimeB vT Rmax x₀ xf ↔ 0 < costD Rmax tfC xC ψC := by
  refine ⟨fun hlt ↦ ?_, fun hpen ↦
    (tfC_mem_Ico_minArrivalTimeAB_of_pos_costD hv hk hne hadmC hopt hpen).2⟩
  obtain ⟨hkin, hne_zero, -⟩ := isPenaltyAdmissibleTrajectory_iff.mp hadmC
  have htfC_pos : 0 < tfC :=
    ((minArrivalTimeA_pos_iff hv).mpr hne_pts).trans_le (minArrivalTimeA_le_of_admissible hv hkin)
  have hnot_ez : ¬ IsEzAvoidingTrajectory Rmax tfC xC ψC := fun hez ↦
    hlt.not_ge (minArrivalTimeB_le_of_ezAvoiding hkin hez)
  rw [isEzAvoidingTrajectory_iff, not_and_or] at hnot_ez
  rcases hnot_ez with hbad | hviol
  · exact False.elim (hbad hne_zero)
  · push Not at hviol
    obtain ⟨t₀, ht₀, hc₀⟩ := hviol
    have hpen₀ : 0 < ezPenalty Rmax (xC t₀) (ψC t₀) :=
      (ezPenalty_pos_iff (hne_zero t₀ ht₀) Rmax (ψC t₀)).mpr hc₀
    have hcont_pen : ContinuousOn (fun t ↦ ezPenalty Rmax (xC t) (ψC t)) (Set.Icc 0 tfC) :=
      (continuousOn_ezPenalty Rmax).comp (hkin.continuousOn.prodMk hψ_cont) hne_zero
    rw [costD_def]
    exact intervalIntegral.integral_pos htfC_pos hcont_pen
      (fun t ht ↦ ezPenalty_nonneg (hne_zero t (Set.Ioc_subset_Icc_self ht)) Rmax (ψC t))
      ⟨t₀, ht₀, hpen₀⟩

/-- **Counterexample to the half-open arrival-time interval `[t_{f,A}, t_{f,B})`.** At `vT = 1`,
`Rmax = 2`, `kEZ = 1`, `x₀ = (3, 0)ᵀ`, and `xf = (3, 4)ᵀ` (with distinct exterior endpoints
`2 < targetRange x₀`, `2 < targetRange xf`), the straight-line trajectory stays at range `≥ 3 > 2`,
so `scenarioBTimeSet` is nonempty, `minArrivalTimeA = minArrivalTimeB = 4`, the straight-line
trajectory is a global Scenario C minimizer with arrival time `tfC = 4`, every global Scenario C
minimizer has `tfC = 4`, and the half-open interval `Set.Ico minArrivalTimeA minArrivalTimeB` is
empty (`4 ∉ Set.Ico minArrivalTimeA minArrivalTimeB`). -/
theorem remark_tfC_halfOpen_counterexample :
    let x₀ := vec2 3 0
    let xf := vec2 3 4
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ x₀ ≠ xf ∧
      2 < targetRange x₀ ∧ 2 < targetRange xf ∧
      (scenarioBTimeSet 1 2 x₀ xf).Nonempty ∧
      minArrivalTimeA 1 x₀ xf = 4 ∧ minArrivalTimeB 1 2 x₀ xf = 4 ∧
      IsPenaltyAdmissibleTrajectory 1 2 4 x₀ xf
        (straightLineTrajectory 1 x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) ∧
      (∀ tf x ψT, IsPenaltyAdmissibleTrajectory 1 2 tf x₀ xf x ψT →
        costC 2 1 4 (straightLineTrajectory 1 x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) ≤
          costC 2 1 tf x ψT) ∧
      Set.Ico (minArrivalTimeA 1 x₀ xf) (minArrivalTimeB 1 2 x₀ xf) = ∅ ∧
      (4 : ℝ) ∉ Set.Ico (minArrivalTimeA 1 x₀ xf) (minArrivalTimeB 1 2 x₀ xf) := by
  dsimp only
  set x₀ := vec2 3 0
  set xf := vec2 3 4
  have hne : x₀ ≠ xf := fun h ↦ by
    have h1 := congrArg (· 1) h
    simp only [x₀, xf, vec2_one] at h1
    norm_num at h1
  have hr₀ : 2 < targetRange x₀ := by
    rw [targetRange_def, vec2_zero, vec2_one,
      show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hrf : 2 < targetRange xf := by
    rw [targetRange_def, vec2_zero, vec2_one,
      show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have htfA : minArrivalTimeA 1 x₀ xf = 4 := by
    rw [minArrivalTimeA_eq_sqrt, vec2_zero, vec2_one, vec2_zero, vec2_one,
      show (3 - (3 : ℝ)) ^ 2 + (4 - 0) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hout : ∀ t ∈ Set.Icc 0 (minArrivalTimeA 1 x₀ xf),
      2 < targetRange (straightLineTrajectory 1 x₀ xf t) := by
    intro t _
    rw [straightLineTrajectory_eq_line one_pos hne, htfA]
    set s := t / 4
    have hvec : x₀ + s • (xf - x₀) = vec2 3 (4 * s) := by
      simp only [x₀, xf, vec2_sub, vec2_smul, vec2_add]
      congr 1 <;> ring
    rw [hvec, targetRange_def, vec2_zero, vec2_one]
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_nonneg s])
  have hez : IsEzAvoidingTrajectory 2 (minArrivalTimeA 1 x₀ xf)
      (straightLineTrajectory 1 x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) :=
    isEzAvoidingTrajectory_straightLine_of_gt_Rmax (by norm_num) hout
  obtain ⟨hneB, htfB_eq, -⟩ :=
    minArrivalTimeB_eq_minArrivalTimeA_of_straightLine_ezAvoiding one_pos hez
  have htfB : minArrivalTimeB 1 2 x₀ xf = 4 := htfB_eq.trans htfA
  have hadm_sl := (isAdmissibleTrajectory_straightLineTrajectory one_pos x₀ xf)
  have hpen_sl : IsPenaltyAdmissibleTrajectory 1 2 4 x₀ xf
      (straightLineTrajectory 1 x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) := by
    rw [← htfA]
    exact hadm_sl.isPenaltyAdmissibleTrajectory_of_ezAvoiding hez
  have hez4 : IsEzAvoidingTrajectory 2 4
      (straightLineTrajectory 1 x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) := htfA ▸ hez
  have hopt : ∀ tf x ψT, IsPenaltyAdmissibleTrajectory 1 2 tf x₀ xf x ψT →
      costC 2 1 4 (straightLineTrajectory 1 x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) ≤
        costC 2 1 tf x ψT := by
    intro tf x ψT hpen
    rw [costC_eq_costB_of_ezAvoiding (by norm_num) hez4, costB_eq, ← htfA]
    exact (minArrivalTimeA_le_of_admissible one_pos
      (isPenaltyAdmissibleTrajectory_iff.mp hpen).1).trans
      (tf_le_costC_of_penaltyAdmissible zero_le_one hpen)
  have hemp : Set.Ico (minArrivalTimeA 1 x₀ xf) (minArrivalTimeB 1 2 x₀ xf) = ∅ := by
    rw [htfA, htfB, Set.Ico_self]
  exact ⟨by norm_num, by norm_num, hne, hr₀, hrf, hneB, htfA, htfB, hpen_sl, hopt, hemp,
    by rw [hemp]; exact Set.notMem_empty 4⟩

/-- **Collapse of Scenario D at `tgo = minArrivalTimeA` (state uniqueness).** At speed `0 < vT`,
any penalty-admissible trajectory for Scenario D with prescribed arrival time
`minArrivalTimeA vT x₀ xf` coincides identically with `straightLineTrajectory vT x₀ xf` on
`[0, minArrivalTimeA vT x₀ xf]`. -/
theorem scenarioD_at_minArrivalTimeA_eq_straightLine {vT Rmax : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsPenaltyAdmissibleTrajectory vT Rmax (minArrivalTimeA vT x₀ xf) x₀ xf x ψT) :
    ∀ t ∈ Set.Icc 0 (minArrivalTimeA vT x₀ xf), x t = straightLineTrajectory vT x₀ xf t :=
  eq_straightLineTrajectory_of_admissible_minArrivalTimeA hv
    (isPenaltyAdmissibleTrajectory_iff.mp hadm).1

/-- **Collapse of Scenario D at `tgo = minArrivalTimeA` (cost uniqueness).** Every
penalty-admissible trajectory on `[0, minArrivalTimeA vT x₀ xf]` at speed `0 < vT` incurs the exact
same Scenario D penalty cost as the Scenario A straight-line trajectory. -/
theorem costD_eq_at_minArrivalTimeA {vT Rmax : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsPenaltyAdmissibleTrajectory vT Rmax (minArrivalTimeA vT x₀ xf) x₀ xf x ψT) :
    costD Rmax (minArrivalTimeA vT x₀ xf) x ψT =
      costD Rmax (minArrivalTimeA vT x₀ xf)
        (straightLineTrajectory vT x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) := by
  set T := minArrivalTimeA vT x₀ xf
  have hT_nonneg : 0 ≤ T := minArrivalTimeA_nonneg hv.le x₀ xf
  rcases hT_nonneg.eq_or_lt with hT_zero | hT_pos
  · rw [costD_def, costD_def, ← hT_zero, intervalIntegral.integral_same,
      intervalIntegral.integral_same]
  · have hkin := (isPenaltyAdmissibleTrajectory_iff.mp hadm).1
    have hstate := eq_straightLineTrajectory_of_admissible_minArrivalTimeA hv hkin
    obtain ⟨F, hhead⟩ := heading_eq_straightLineHeading_of_admissible_minArrivalTimeA hv hkin
    rw [costD_def, costD_def]
    refine intervalIntegral.integral_congr_ae ?_
    let G : Finset ℝ := insert T F
    have hae : ∀ᵐ t ∂volume, t ∉ (G : Set ℝ) :=
      compl_mem_ae_iff.mpr (G.finite_toSet.measure_zero volume)
    filter_upwards [hae] with t htG htIoc
    rw [Set.uIoc_of_le hT_pos.le] at htIoc
    have ht_ne_T : t ≠ T := fun h ↦ htG (Finset.mem_insert.mpr (.inl h))
    have ht_not_F : t ∉ (F : Set ℝ) := fun h ↦ htG (Finset.mem_insert.mpr (.inr h))
    have ht_oo : t ∈ Set.Ioo 0 T \ (F : Set ℝ) := ⟨⟨htIoc.1, htIoc.2.lt_of_ne ht_ne_T⟩, ht_not_F⟩
    rw [hstate t (Set.Ioc_subset_Icc_self htIoc), hhead t ht_oo]

/-! ### Concrete planar avoidance benchmark: definitions and basic properties -/

/-- Initial target state `(1, 3)ᵀ` of the planar engagement-zone avoidance benchmark. -/
def benchmarkX0 : EuclideanSpace ℝ (Fin 2) :=
  vec2 1 3

/-- Definitional unfolding of `benchmarkX0`. -/
lemma benchmarkX0_def : benchmarkX0 = vec2 1 3 := by rfl

/-- First (`x`) coordinate of `benchmarkX0`. -/
@[simp, grind =]
lemma benchmarkX0_zero : benchmarkX0 0 = 1 := by
  rw [benchmarkX0_def, vec2_zero]

/-- Second (`y`) coordinate of `benchmarkX0`. -/
@[simp, grind =]
lemma benchmarkX0_one : benchmarkX0 1 = 3 := by
  rw [benchmarkX0_def, vec2_one]

/-- Desired terminal target state `(-1/2, -3)ᵀ` of the planar engagement-zone avoidance
benchmark. -/
noncomputable def benchmarkXf : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-1 / 2) (-3)

/-- Definitional unfolding of `benchmarkXf`. -/
lemma benchmarkXf_def : benchmarkXf = vec2 (-1 / 2) (-3) := by rfl

/-- First (`x`) coordinate of `benchmarkXf`. -/
@[simp, grind =]
lemma benchmarkXf_zero : benchmarkXf 0 = -1 / 2 := by
  rw [benchmarkXf_def, vec2_zero]

/-- Second (`y`) coordinate of `benchmarkXf`. -/
@[simp, grind =]
lemma benchmarkXf_one : benchmarkXf 1 = -3 := by
  rw [benchmarkXf_def, vec2_one]

/-- Target speed `v_T = 1` of the planar avoidance benchmark. -/
def benchmarkVT : ℝ := 1

/-- Definitional unfolding of `benchmarkVT`. -/
@[grind =]
lemma benchmarkVT_def : benchmarkVT = 1 := by rfl

/-- Strict positivity `0 < benchmarkVT` of the benchmark target speed. -/
lemma benchmarkVT_pos : 0 < benchmarkVT := by
  rw [benchmarkVT_def]
  norm_num

/-- Maximum engagement-zone range `R_max = 2` of the planar avoidance benchmark. -/
def benchmarkRmax : ℝ := 2

/-- Definitional unfolding of `benchmarkRmax`. -/
@[grind =]
lemma benchmarkRmax_def : benchmarkRmax = 2 := by rfl

/-- Strict positivity `0 < benchmarkRmax` of the benchmark engagement-zone maximum range. -/
lemma benchmarkRmax_pos : 0 < benchmarkRmax := by
  rw [benchmarkRmax_def]
  norm_num

/-- Prescribed Scenario D arrival time `t_go = 25 / 4 = 6.25` of the planar avoidance benchmark. -/
noncomputable def benchmarkTgoD : ℝ := 25 / 4

/-- Definitional unfolding of `benchmarkTgoD`. -/
@[grind =]
lemma benchmarkTgoD_def : benchmarkTgoD = 25 / 4 := by rfl

/-- Strict positivity `0 < benchmarkTgoD` of the benchmark Scenario D arrival time. -/
lemma benchmarkTgoD_pos : 0 < benchmarkTgoD := by
  rw [benchmarkTgoD_def]
  norm_num

/-- Non-vanishing `benchmarkX0 ≠ 0` of the benchmark initial state. -/
lemma benchmarkX0_ne_zero : benchmarkX0 ≠ 0 := by
  rw [ne_zero_iff_coord, benchmarkX0_zero]
  exact .inl one_ne_zero

/-- Non-vanishing `benchmarkXf ≠ 0` of the benchmark terminal state. -/
lemma benchmarkXf_ne_zero : benchmarkXf ≠ 0 := by
  rw [ne_zero_iff_coord, benchmarkXf_zero]
  exact .inl (by norm_num)

/-- Distinctness `benchmarkX0 ≠ benchmarkXf` of the benchmark initial and terminal states. -/
lemma benchmarkX0_ne_benchmarkXf : benchmarkX0 ≠ benchmarkXf := by
  intro h
  have h1 := congrArg (· 1) h
  rw [benchmarkX0_one, benchmarkXf_one] at h1
  norm_num at h1

/-! ### Benchmark exterior endpoints, Scenario A straight-line time, and EZ violation -/

/-- Exact initial range `targetRange benchmarkX0 = √10`. -/
lemma targetRange_benchmarkX0 : targetRange benchmarkX0 = Real.sqrt 10 := by
  rw [targetRange_def, benchmarkX0_zero, benchmarkX0_one]
  norm_num

/-- Exact terminal range `targetRange benchmarkXf = √(37 / 4)`. -/
lemma targetRange_benchmarkXf : targetRange benchmarkXf = Real.sqrt (37 / 4) := by
  rw [targetRange_def, benchmarkXf_zero, benchmarkXf_one]
  norm_num

/-- The benchmark initial position `benchmarkX0 = (1, 3)ᵀ` lies strictly outside the outer
engagement-zone radius `benchmarkRmax = 2` (`2 < √10`). -/
theorem benchmarkRmax_lt_targetRange_benchmarkX0 : benchmarkRmax < targetRange benchmarkX0 := by
  rw [benchmarkRmax_def, targetRange_benchmarkX0,
    show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The benchmark terminal position `benchmarkXf = (-1/2, -3)ᵀ` lies strictly outside the outer
engagement-zone radius `benchmarkRmax = 2` (`2 < √(37 / 4)`). -/
theorem benchmarkRmax_lt_targetRange_benchmarkXf : benchmarkRmax < targetRange benchmarkXf := by
  rw [benchmarkRmax_def, targetRange_benchmarkXf,
    show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- At `benchmarkX0`, the engagement-zone path constraint is strictly negative for every heading
angle `ψT`. -/
theorem ezPathConstraint_benchmarkX0_neg (ψT : ℝ) :
    ezPathConstraint benchmarkRmax benchmarkX0 ψT < 0 :=
  ezPathConstraint_neg_of_gt_Rmax benchmarkRmax_pos.le benchmarkRmax_lt_targetRange_benchmarkX0 ψT

/-- At `benchmarkXf`, the engagement-zone path constraint is strictly negative for every heading
angle `ψT`. -/
theorem ezPathConstraint_benchmarkXf_neg (ψT : ℝ) :
    ezPathConstraint benchmarkRmax benchmarkXf ψT < 0 :=
  ezPathConstraint_neg_of_gt_Rmax benchmarkRmax_pos.le benchmarkRmax_lt_targetRange_benchmarkXf ψT

/-- Exact Scenario A unconstrained minimum arrival time `√153 / 2` on the planar benchmark. -/
theorem minArrivalTimeA_benchmark_eq :
    minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf = Real.sqrt 153 / 2 := by
  rw [minArrivalTimeA_eq_sqrt, benchmarkVT_def, benchmarkX0_zero, benchmarkX0_one,
    benchmarkXf_zero, benchmarkXf_one, div_one]
  have hval : (-1 / 2 - (1 : ℝ)) ^ 2 + (-3 - 3) ^ 2 = 153 / 4 := by norm_num
  rw [hval, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Strict inequality `minArrivalTimeA < benchmarkTgoD` (`√153 / 2 < 25 / 4`, since `612 < 625`) on
the planar benchmark. -/
theorem minArrivalTimeA_benchmark_lt_tgoD :
    minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf < benchmarkTgoD := by
  rw [minArrivalTimeA_benchmark_eq, benchmarkTgoD_def]
  have hlt : Real.sqrt 153 < 25 / 2 := by
    rw [show (25 / 2 : ℝ) = Real.sqrt ((25 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Every point along the infinite line `straightLineTrajectory benchmarkVT benchmarkX0 benchmarkXf`
satisfies `4 x - y = 1` and hence avoids the engagement-zone origin `(0, 0)`. -/
lemma benchmark_straightLine_ne_zero (t : ℝ) :
    straightLineTrajectory benchmarkVT benchmarkX0 benchmarkXf t ≠ 0 := by
  rw [straightLineTrajectory_eq_line benchmarkVT_pos benchmarkX0_ne_benchmarkXf]
  set s := t / minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf
  intro hzero
  have h0 := congrArg (· 0) hzero
  have h1 := congrArg (· 1) hzero
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    benchmarkX0_zero, benchmarkX0_one, benchmarkXf_zero, benchmarkXf_one] at h0 h1
  linarith

/-- At the midpoint time `minArrivalTimeA / 2`, the Scenario A straight-line trajectory passes
through `(1/4, 0)ᵀ` inside the open half-range disk `{d < benchmarkRmax / 2}` (and likewise has
`targetRange < benchmarkRmax / 2` at `t = 3`), violating the engagement-zone path constraint
(`0 < ezPathConstraint`) and failing `IsEzAvoidingTrajectory`. -/
theorem benchmark_straightLine_enters_ez :
    let T := minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf
    let xSL := straightLineTrajectory benchmarkVT benchmarkX0 benchmarkXf
    let ψSL := straightLineHeading benchmarkX0 benchmarkXf
    xSL (T / 2) = vec2 (1 / 4) 0 ∧
      targetRange (xSL (T / 2)) = 1 / 4 ∧
      targetRange (xSL (T / 2)) < benchmarkRmax / 2 ∧
      targetRange (xSL 3) < benchmarkRmax / 2 ∧
      0 < ezPathConstraint benchmarkRmax (xSL (T / 2)) ψSL ∧
      ¬ IsEzAvoidingTrajectory benchmarkRmax T xSL (fun _ ↦ ψSL) := by
  dsimp only
  set T := minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf
  set xSL := straightLineTrajectory benchmarkVT benchmarkX0 benchmarkXf
  set ψSL := straightLineHeading benchmarkX0 benchmarkXf
  have hT_pos : 0 < T := by
    dsimp only [T]
    rw [minArrivalTimeA_benchmark_eq]
    positivity
  have hmid : xSL (T / 2) = vec2 (1 / 4) 0 := by
    change straightLineTrajectory benchmarkVT benchmarkX0 benchmarkXf (T / 2) = vec2 (1 / 4) 0
    rw [straightLineTrajectory_eq_line benchmarkVT_pos benchmarkX0_ne_benchmarkXf,
      div_div_cancel_left₀ hT_pos.ne', benchmarkX0_def, benchmarkXf_def, vec2_sub, vec2_smul,
      vec2_add]
    congr 1 <;> norm_num
  have hrange_mid : targetRange (xSL (T / 2)) = 1 / 4 := by
    rw [hmid, targetRange_def, vec2_zero, vec2_one,
      show (1 / 4 : ℝ) ^ 2 + 0 ^ 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt_mid : targetRange (xSL (T / 2)) < benchmarkRmax / 2 := by
    rw [hrange_mid, benchmarkRmax_def]
    norm_num
  have hlt_three : targetRange (xSL 3) < benchmarkRmax / 2 := by
    change targetRange (straightLineTrajectory benchmarkVT benchmarkX0 benchmarkXf 3) < _
    rw [straightLineTrajectory_eq_line benchmarkVT_pos benchmarkX0_ne_benchmarkXf,
      benchmarkRmax_def, targetRange_def]
    have hs : (3 : ℝ) / minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf =
        6 / Real.sqrt 153 := by
      rw [minArrivalTimeA_benchmark_eq]
      ring
    rw [hs]
    set u := benchmarkX0 + (6 / Real.sqrt 153) • (benchmarkXf - benchmarkX0)
    have hu0 : u 0 = 1 - 9 / Real.sqrt 153 := by
      simp only [u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        benchmarkX0_zero, benchmarkXf_zero]
      ring
    have hu1 : u 1 = 3 - 36 / Real.sqrt 153 := by
      simp only [u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        benchmarkX0_one, benchmarkXf_one]
      ring
    rw [hu0, hu1, show (2 : ℝ) / 2 = Real.sqrt 1 by simp]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h153_pos : (0 : ℝ) < Real.sqrt 153 := by positivity
    have hsq153 : Real.sqrt 153 ^ 2 = 153 := Real.sq_sqrt (by norm_num)
    have hexp : (1 - 9 / Real.sqrt 153) ^ 2 + (3 - 36 / Real.sqrt 153) ^ 2 =
        19 - 234 / Real.sqrt 153 := by
      field_simp [h153_pos.ne']
      nlinarith [hsq153]
    have h13 : Real.sqrt 153 < 13 := by
      rw [show (13 : ℝ) = Real.sqrt (13 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiv : 18 < 234 / Real.sqrt 153 := by
      rw [lt_div_iff₀ h153_pos]
      linarith
    linarith
  have hc_pos : 0 < ezPathConstraint benchmarkRmax (xSL (T / 2)) ψSL := by
    have hne_mid : xSL (T / 2) ≠ 0 := benchmark_straightLine_ne_zero (T / 2)
    have hcos_neg : Real.cos ψSL < 0 := by
      rw [cos_straightLineHeading benchmarkX0_ne_benchmarkXf, benchmarkX0_zero, benchmarkXf_zero]
      exact div_neg_of_neg_of_pos (by norm_num) (dist_pos.mpr benchmarkX0_ne_benchmarkXf)
    rw [ezPathConstraint_eq_cartesian hne_mid, hmid, vec2_zero, vec2_one, benchmarkRmax_def]
    have hrad : Real.sqrt ((1 / 4 : ℝ) ^ 2 + 0 ^ 2) = 1 / 4 := by
      rw [show (1 / 4 : ℝ) ^ 2 + 0 ^ 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrad]
    nlinarith
  have hnot_ez : ¬ IsEzAvoidingTrajectory benchmarkRmax T xSL (fun _ ↦ ψSL) := by
    intro hez
    have hadm := isAdmissibleTrajectory_straightLineTrajectory benchmarkVT_pos
      benchmarkX0 benchmarkXf
    have hx0_ge : benchmarkRmax / 2 ≤ targetRange benchmarkX0 := by
      linarith [benchmarkRmax_lt_targetRange_benchmarkX0, benchmarkRmax_pos]
    have hge := half_Rmax_le_targetRange_of_ezAvoiding benchmarkVT_pos benchmarkRmax_pos hadm hez
      hx0_ge (T / 2) ⟨by linarith, by linarith⟩
    linarith
  exact ⟨hmid, hrange_mid, hlt_mid, hlt_three, hc_pos, hnot_ez⟩

/-! ### Constructive Scenario B avoidance detour and strict Scenario D arrival-time bounds -/

/-- Exterior waypoint `(-3, 1)ᵀ` for a constructive two-segment engagement-zone-avoiding detour
between `benchmarkX0 = (1, 3)ᵀ` and `benchmarkXf = (-1/2, -3)ᵀ`. -/
def benchmarkWaypoint : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-3) 1

/-- Definitional unfolding of `benchmarkWaypoint`. -/
lemma benchmarkWaypoint_def : benchmarkWaypoint = vec2 (-3) 1 := by rfl

/-- First (`x`) coordinate of `benchmarkWaypoint`. -/
@[simp, grind =]
lemma benchmarkWaypoint_zero : benchmarkWaypoint 0 = -3 := by
  rw [benchmarkWaypoint_def, vec2_zero]

/-- Second (`y`) coordinate of `benchmarkWaypoint`. -/
@[simp, grind =]
lemma benchmarkWaypoint_one : benchmarkWaypoint 1 = 1 := by
  rw [benchmarkWaypoint_def, vec2_one]

/-- Total arrival time of the two-segment detour from `benchmarkX0` through `benchmarkWaypoint` to
`benchmarkXf` at speed `benchmarkVT = 1`. -/
noncomputable def benchmarkDetourTime : ℝ :=
  minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint +
    minArrivalTimeA benchmarkVT benchmarkWaypoint benchmarkXf

/-- Definitional unfolding of `benchmarkDetourTime`. -/
lemma benchmarkDetourTime_def :
    benchmarkDetourTime =
      minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint +
        minArrivalTimeA benchmarkVT benchmarkWaypoint benchmarkXf := by rfl

/-- Constructive two-segment state trajectory from `benchmarkX0` through `benchmarkWaypoint` to
`benchmarkXf` at speed `benchmarkVT = 1`. -/
noncomputable def benchmarkDetourTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint then
    straightLineTrajectory benchmarkVT benchmarkX0 benchmarkWaypoint t
  else
    straightLineTrajectory benchmarkVT benchmarkWaypoint benchmarkXf
      (t - minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint)

/-- Definitional unfolding of `benchmarkDetourTrajectory`. -/
@[grind =]
lemma benchmarkDetourTrajectory_def (t : ℝ) :
    benchmarkDetourTrajectory t =
      if t ≤ minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint then
        straightLineTrajectory benchmarkVT benchmarkX0 benchmarkWaypoint t
      else
        straightLineTrajectory benchmarkVT benchmarkWaypoint benchmarkXf
          (t - minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint) := by rfl

/-- Piecewise-constant heading control accompanying `benchmarkDetourTrajectory`. -/
noncomputable def benchmarkDetourHeading (t : ℝ) : ℝ :=
  if t ≤ minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint then
    straightLineHeading benchmarkX0 benchmarkWaypoint
  else
    straightLineHeading benchmarkWaypoint benchmarkXf

/-- Definitional unfolding of `benchmarkDetourHeading`. -/
@[grind =]
lemma benchmarkDetourHeading_def (t : ℝ) :
    benchmarkDetourHeading t =
      if t ≤ minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint then
        straightLineHeading benchmarkX0 benchmarkWaypoint
      else
        straightLineHeading benchmarkWaypoint benchmarkXf := by rfl

/-- `(benchmarkDetourTrajectory, benchmarkDetourHeading)` is an admissible target trajectory on
`[0, benchmarkDetourTime]` from `benchmarkX0` to `benchmarkXf`. -/
theorem isAdmissibleTrajectory_benchmarkDetour :
    IsAdmissibleTrajectory benchmarkVT benchmarkDetourTime benchmarkX0 benchmarkXf
      benchmarkDetourTrajectory benchmarkDetourHeading := by
  have htraj : benchmarkDetourTrajectory =
      twoSegmentTrajectory 1 benchmarkX0 benchmarkWaypoint benchmarkXf := by
    ext t i
    rw [benchmarkDetourTrajectory_def, twoSegmentTrajectory, benchmarkVT_def]
  have hhead : benchmarkDetourHeading =
      twoSegmentHeading benchmarkX0 benchmarkWaypoint benchmarkXf := by
    ext t
    rw [benchmarkDetourHeading_def, twoSegmentHeading, benchmarkVT_def]
  rw [benchmarkDetourTime_def, benchmarkVT_def, htraj, hhead]
  exact isAdmissibleTrajectory_twoSegment_unit benchmarkX0 benchmarkWaypoint benchmarkXf

/-- Every point of `benchmarkDetourTrajectory` stays strictly outside `benchmarkRmax = 2` (range at
least `√5` on segment 1 and `√(361 / 89)` on segment 2), so the detour strictly avoids the
engagement zone. -/
theorem isEzAvoidingTrajectory_benchmarkDetour :
    IsEzAvoidingTrajectory benchmarkRmax benchmarkDetourTime
      benchmarkDetourTrajectory benchmarkDetourHeading := by
  have hne1 : benchmarkX0 ≠ benchmarkWaypoint := by
    intro h
    have h0 := congrArg (· 0) h
    rw [benchmarkX0_zero, benchmarkWaypoint_zero] at h0
    norm_num at h0
  have hne2 : benchmarkWaypoint ≠ benchmarkXf := by
    intro h
    have h1 := congrArg (· 1) h
    rw [benchmarkWaypoint_one, benchmarkXf_one] at h1
    norm_num at h1
  have hout : ∀ t : ℝ, benchmarkRmax < targetRange (benchmarkDetourTrajectory t) := by
    intro t
    have h2_sqrt : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [benchmarkDetourTrajectory_def, benchmarkRmax_def, h2_sqrt]
    split_ifs with hle
    · rw [straightLineTrajectory_eq_line benchmarkVT_pos hne1, targetRange_def]
      set s := t / minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint
      set u := benchmarkX0 + s • (benchmarkWaypoint - benchmarkX0)
      have hu0 : u 0 = 1 - 4 * s := by
        simp only [u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          benchmarkX0_zero, benchmarkWaypoint_zero]
        ring
      have hu1 : u 1 = 3 - 2 * s := by
        simp only [u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          benchmarkX0_one, benchmarkWaypoint_one]
        ring
      rw [hu0, hu1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_nonneg (s - 1 / 2)])
    · rw [straightLineTrajectory_eq_line benchmarkVT_pos hne2, targetRange_def]
      set s := (t - minArrivalTimeA benchmarkVT benchmarkX0 benchmarkWaypoint) /
        minArrivalTimeA benchmarkVT benchmarkWaypoint benchmarkXf
      set u := benchmarkWaypoint + s • (benchmarkXf - benchmarkWaypoint)
      have hu0 : u 0 = -3 + 5 / 2 * s := by
        simp only [u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          benchmarkWaypoint_zero, benchmarkXf_zero]
        ring
      have hu1 : u 1 = 1 - 4 * s := by
        simp only [u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          benchmarkWaypoint_one, benchmarkXf_one]
        ring
      rw [hu0, hu1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_nonneg (s - 46 / 89)])
  rw [isEzAvoidingTrajectory_iff]
  exact ⟨fun t _ ↦ targetRange_pos_iff.mp (benchmarkRmax_pos.trans (hout t)),
    fun t _ ↦ (ezPathConstraint_neg_of_gt_Rmax benchmarkRmax_pos.le (hout t) _).le⟩

/-- Constructive nonemptiness of `scenarioBTimeSet` on the planar avoidance benchmark. -/
theorem scenarioBTimeSet_benchmark_nonempty :
    (scenarioBTimeSet benchmarkVT benchmarkRmax benchmarkX0 benchmarkXf).Nonempty :=
  ⟨benchmarkDetourTime, mem_scenarioBTimeSet_iff.mpr
    ⟨benchmarkDetourTrajectory, benchmarkDetourHeading,
      isAdmissibleTrajectory_benchmarkDetour, isEzAvoidingTrajectory_benchmarkDetour⟩⟩

/-- Uniform horizontal-axis-crossing lower bound `3 + 3 * √5 / 2 ≤ minArrivalTimeB` on the planar
avoidance benchmark: every engagement-zone-avoiding trajectory must cross `y = 0` outside the open
unit disk `{d < 1}` and therefore travels distance at least `3 + √(45 / 4)`. -/
lemma three_add_sqrt_le_minArrivalTimeB_benchmark :
    3 + 3 * Real.sqrt 5 / 2 ≤
      minArrivalTimeB benchmarkVT benchmarkRmax benchmarkX0 benchmarkXf := by
  rw [minArrivalTimeB_def]
  refine le_csInf scenarioBTimeSet_benchmark_nonempty fun tf htf ↦ ?_
  obtain ⟨x, ψT, hadm, hez⟩ := mem_scenarioBTimeSet_iff.mp htf
  have hx0_ge : benchmarkRmax / 2 ≤ targetRange benchmarkX0 := by
    linarith [benchmarkRmax_lt_targetRange_benchmarkX0, benchmarkRmax_pos]
  have hd_ge := half_Rmax_le_targetRange_of_ezAvoiding benchmarkVT_pos benchmarkRmax_pos hadm hez
    hx0_ge
  have hx1_cont : ContinuousOn (fun t ↦ x t 1) (Set.Icc 0 tf) :=
    (continuousOn_euclidean2_iff.mp hadm.continuousOn).2
  have hneg_cont : ContinuousOn (fun t ↦ -(x t 1)) (Set.Icc 0 tf) := hx1_cont.neg
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(x 0 1)) (-(x tf 1)) := by
    rw [hadm.init_eq, hadm.term_eq, benchmarkX0_one, benchmarkXf_one]
    norm_num
  obtain ⟨tm, htm, htm_eq⟩ := intermediate_value_Icc hadm.nonneg_tf hneg_cont h0_mem
  have hxm1 : x tm 1 = 0 := neg_eq_zero.mp htm_eq
  have hxm_range : 1 ≤ targetRange (x tm) := by
    have h := hd_ge tm htm
    rw [benchmarkRmax_def] at h
    linarith
  set u := x tm 0
  have hu_sq : 1 ≤ u ^ 2 := by
    have hsq : 1 ^ 2 ≤ targetRange (x tm) ^ 2 :=
      pow_le_pow_left₀ zero_le_one hxm_range 2
    rw [targetRange_sq, hxm1] at hsq
    dsimp only [u]
    linarith
  have hseg1 : dist benchmarkX0 (x tm) ≤ tm := by
    have hb := norm_sub_le_of_admissible benchmarkVT_pos.le hadm le_rfl htm.1 htm.2
    rw [hadm.init_eq, benchmarkVT_def, one_mul, sub_zero, ← dist_eq_norm, dist_comm] at hb
    exact hb
  have hseg2 : dist (x tm) benchmarkXf ≤ tf - tm := by
    have hb := norm_sub_le_of_admissible benchmarkVT_pos.le hadm htm.1 htm.2 le_rfl
    rw [hadm.term_eq, benchmarkVT_def, one_mul, ← dist_eq_norm, dist_comm] at hb
    exact hb
  have hsum_le : dist benchmarkX0 (x tm) + dist (x tm) benchmarkXf ≤ tf := by linarith
  have hd1_eq : dist benchmarkX0 (x tm) = Real.sqrt ((1 - u) ^ 2 + 9) := by
    rw [dist_eq_sqrt_coord, benchmarkX0_zero, benchmarkX0_one, hxm1]
    congr 1
    dsimp only [u]
    ring
  have hd2_eq : dist (x tm) benchmarkXf = Real.sqrt ((u + 1 / 2) ^ 2 + 9) := by
    rw [dist_eq_sqrt_coord, benchmarkXf_zero, benchmarkXf_one, hxm1]
    congr 1
    dsimp only [u]
    ring
  have h45 : 3 * Real.sqrt 5 / 2 = Real.sqrt (45 / 4) := by
    rw [show (45 / 4 : ℝ) = (3 / 2) ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [h45]
  have h3_sqrt : (3 : ℝ) = Real.sqrt 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h72_sqrt : (7 / 2 : ℝ) = Real.sqrt (49 / 4) := by
    rw [show (49 / 4 : ℝ) = (7 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hu : 0 ≤ u
  · have hu1 : 1 ≤ u := by nlinarith
    have hd1 : 3 ≤ dist benchmarkX0 (x tm) := by
      rw [hd1_eq, h3_sqrt]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - u)])
    have hd2 : Real.sqrt (45 / 4) ≤ dist (x tm) benchmarkXf := by
      rw [hd2_eq]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · push Not at hu
    have hum1 : u ≤ -1 := by nlinarith
    have hd1 : 7 / 2 ≤ dist benchmarkX0 (x tm) := by
      rw [hd1_eq, h72_sqrt]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hd2 : 3 ≤ dist (x tm) benchmarkXf := by
      rw [hd2_eq, h3_sqrt]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h45_le : Real.sqrt (45 / 4) ≤ 7 / 2 := by
      rw [h72_sqrt]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith

/-- Strict upper separation `benchmarkTgoD < minArrivalTimeB` (`25 / 4 < t_{f,B}`) on the planar
avoidance benchmark. -/
theorem benchmarkTgoD_lt_minArrivalTimeB :
    benchmarkTgoD < minArrivalTimeB benchmarkVT benchmarkRmax benchmarkX0 benchmarkXf := by
  refine lt_of_lt_of_le ?_ three_add_sqrt_le_minArrivalTimeB_benchmark
  rw [benchmarkTgoD_def]
  have h13 : (13 / 4 : ℝ) < 3 * Real.sqrt 5 / 2 := by
    rw [show (13 / 4 : ℝ) = Real.sqrt ((13 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      show 3 * Real.sqrt 5 / 2 = Real.sqrt ((3 / 2) ^ 2 * 5) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Strict inclusion `benchmarkTgoD ∈ (minArrivalTimeA, minArrivalTimeB)` on the planar avoidance
benchmark (`√153 / 2 < 25 / 4 < t_{f,B}`). -/
theorem benchmarkTgoD_mem_Ioo_minArrivalTimeAB :
    benchmarkTgoD ∈ Set.Ioo (minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf)
      (minArrivalTimeB benchmarkVT benchmarkRmax benchmarkX0 benchmarkXf) :=
  ⟨minArrivalTimeA_benchmark_lt_tgoD, benchmarkTgoD_lt_minArrivalTimeB⟩

/-- Closed-interval inclusion `benchmarkTgoD ∈ [minArrivalTimeA, minArrivalTimeB]` on the planar
avoidance benchmark. -/
theorem benchmarkTgoD_mem_Icc_minArrivalTimeAB :
    benchmarkTgoD ∈ Set.Icc (minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf)
      (minArrivalTimeB benchmarkVT benchmarkRmax benchmarkX0 benchmarkXf) :=
  Set.Ioo_subset_Icc_self benchmarkTgoD_mem_Ioo_minArrivalTimeAB

/-- Strict separation `minArrivalTimeA < minArrivalTimeB` between the unconstrained and
hard-constrained minimum arrival times on the planar avoidance benchmark. -/
theorem minArrivalTimeA_lt_minArrivalTimeB_benchmark :
    minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf <
      minArrivalTimeB benchmarkVT benchmarkRmax benchmarkX0 benchmarkXf :=
  minArrivalTimeA_benchmark_lt_tgoD.trans benchmarkTgoD_lt_minArrivalTimeB

/-- **Impossibility of engagement-zone avoidance at `tgo = benchmarkTgoD = 25 / 4`.** Because
`benchmarkTgoD < minArrivalTimeB`, no admissible trajectory from `benchmarkX0` to `benchmarkXf` on
`[0, benchmarkTgoD]` can avoid the engagement zone. -/
theorem benchmark_not_ezAvoiding_at_tgoD
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory benchmarkVT benchmarkTgoD benchmarkX0 benchmarkXf x ψT) :
    ¬ IsEzAvoidingTrajectory benchmarkRmax benchmarkTgoD x ψT := fun hez ↦
  benchmarkTgoD_lt_minArrivalTimeB.not_ge (minArrivalTimeB_le_of_ezAvoiding hadm hez)

/-- **Necessity of engagement-zone entry on `[0, benchmarkTgoD]`.** Every admissible trajectory on
`[0, 25 / 4]` from `benchmarkX0` to `benchmarkXf` avoiding the origin `0` must strictly enter the
engagement zone (`0 < ezPathConstraint` and `0 < ezPenalty`) at some time `t ∈ [0, 25 / 4]`, and
if `ψT` is continuous on `[0, 25 / 4]`, it incurs strictly positive integrated penalty
`0 < costD`. -/
theorem benchmark_exists_pos_ezPathConstraint_at_tgoD
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory benchmarkVT benchmarkTgoD benchmarkX0 benchmarkXf x ψT)
    (hne : ∀ t ∈ Set.Icc 0 benchmarkTgoD, x t ≠ 0) :
    (∃ t ∈ Set.Icc 0 benchmarkTgoD,
      0 < ezPathConstraint benchmarkRmax (x t) (ψT t) ∧
        0 < ezPenalty benchmarkRmax (x t) (ψT t)) ∧
      (ContinuousOn ψT (Set.Icc 0 benchmarkTgoD) →
        0 < costD benchmarkRmax benchmarkTgoD x ψT) := by
  have hnot := benchmark_not_ezAvoiding_at_tgoD hadm
  rw [isEzAvoidingTrajectory_iff, not_and_or] at hnot
  rcases hnot with hbad | hviol
  · exact False.elim (hbad hne)
  · push Not at hviol
    obtain ⟨t₀, ht₀, hc₀⟩ := hviol
    have hpen₀ : 0 < ezPenalty benchmarkRmax (x t₀) (ψT t₀) :=
      (ezPenalty_pos_iff (hne t₀ ht₀) benchmarkRmax (ψT t₀)).mpr hc₀
    refine ⟨⟨t₀, ht₀, hc₀, hpen₀⟩, fun hψ_cont ↦ ?_⟩
    rw [costD_def]
    have hcont_pen : ContinuousOn (fun t ↦ ezPenalty benchmarkRmax (x t) (ψT t))
        (Set.Icc 0 benchmarkTgoD) :=
      (continuousOn_ezPenalty benchmarkRmax).comp (hadm.continuousOn.prodMk hψ_cont) hne
    exact intervalIntegral.integral_pos benchmarkTgoD_pos hcont_pen
      (fun t ht ↦ ezPenalty_nonneg (hne t (Set.Ioc_subset_Icc_self ht)) benchmarkRmax (ψT t))
      ⟨t₀, ht₀, hpen₀⟩

/-- **Joint Scenario D feasibility at `tgo = benchmarkTgoD = 25 / 4`.** There exists a genuine
two-segment penalty-admissible trajectory from `benchmarkX0 = (1, 3)ᵀ` to
`benchmarkXf = (-1/2, -3)ᵀ` arriving at the exact prescribed horizon `benchmarkTgoD = 25 / 4`. -/
theorem benchmark_scenarioD_penaltyAdmissible_nonempty :
    ∃ x ψT, IsPenaltyAdmissibleTrajectory benchmarkVT benchmarkRmax benchmarkTgoD
      benchmarkX0 benchmarkXf x ψT := by
  let g : ℝ → ℝ := fun a ↦
    minArrivalTimeA 1 benchmarkX0 (vec2 a 0) + minArrivalTimeA 1 (vec2 a 0) benchmarkXf
  have hg_cont : Continuous g := by
    have hvec : Continuous fun a : ℝ ↦ vec2 a 0 := by
      have heq : (fun a : ℝ ↦ vec2 a 0) = fun a ↦ a • vec2 1 0 := by
        ext a i
        fin_cases i <;> simp [vec2_smul]
      rw [heq]
      exact continuous_id.smul continuous_const
    have hc1 : Continuous fun a : ℝ ↦ minArrivalTimeA 1 benchmarkX0 (vec2 a 0) := by
      simp only [minArrivalTimeA_def, div_one]
      exact continuous_const.dist hvec
    have hc2 : Continuous fun a : ℝ ↦ minArrivalTimeA 1 (vec2 a 0) benchmarkXf := by
      simp only [minArrivalTimeA_def, div_one]
      exact hvec.dist continuous_const
    exact hc1.add hc2
  have hg_lo : g (1 / 4) < benchmarkTgoD := by
    have heq : g (1 / 4) = minArrivalTimeA benchmarkVT benchmarkX0 benchmarkXf := by
      dsimp only [g]
      rw [minArrivalTimeA_eq_sqrt, minArrivalTimeA_eq_sqrt, minArrivalTimeA_benchmark_eq,
        benchmarkX0_zero, benchmarkX0_one, benchmarkXf_zero, benchmarkXf_one, vec2_zero, vec2_one,
        div_one, div_one]
      have h1 : (1 / 4 - (1 : ℝ)) ^ 2 + (0 - 3) ^ 2 = 153 / 16 := by norm_num
      have h2 : (-1 / 2 - (1 / 4 : ℝ)) ^ 2 + (-3 - 0) ^ 2 = 153 / 16 := by norm_num
      rw [h1, h2, Real.sqrt_div (by norm_num),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    rw [heq]
    exact minArrivalTimeA_benchmark_lt_tgoD
  have hg_hi : benchmarkTgoD < g 1 := by
    have h1 : minArrivalTimeA 1 benchmarkX0 (vec2 1 0) = 3 := by
      rw [minArrivalTimeA_eq_sqrt, benchmarkX0_zero, benchmarkX0_one, vec2_zero, vec2_one, div_one,
        show (1 - (1 : ℝ)) ^ 2 + (0 - 3) ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : (13 / 4 : ℝ) < minArrivalTimeA 1 (vec2 1 0) benchmarkXf := by
      rw [minArrivalTimeA_eq_sqrt, benchmarkXf_zero, benchmarkXf_one, vec2_zero, vec2_one, div_one,
        show (13 / 4 : ℝ) = Real.sqrt ((13 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    change benchmarkTgoD <
      minArrivalTimeA 1 benchmarkX0 (vec2 1 0) + minArrivalTimeA 1 (vec2 1 0) benchmarkXf
    rw [benchmarkTgoD_def, h1]
    linarith
  obtain ⟨a, ha, hga⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg_lo.le, hg_hi.le⟩
  let w := vec2 a 0
  have hadm : IsAdmissibleTrajectory benchmarkVT benchmarkTgoD benchmarkX0 benchmarkXf
      (twoSegmentTrajectory 1 benchmarkX0 w benchmarkXf)
      (twoSegmentHeading benchmarkX0 w benchmarkXf) := by
    rw [benchmarkVT_def, ← hga]
    exact isAdmissibleTrajectory_twoSegment_unit benchmarkX0 w benchmarkXf
  have hne1 : benchmarkX0 ≠ w := by
    intro h
    have h1 := congrArg (· 1) h
    simp only [w, benchmarkX0_one, vec2_one] at h1
    norm_num at h1
  have hne2 : w ≠ benchmarkXf := by
    intro h
    have h1 := congrArg (· 1) h
    simp only [w, benchmarkXf_one, vec2_one] at h1
    norm_num at h1
  have havoid0 : ∀ t ∈ Set.Icc 0 benchmarkTgoD,
      twoSegmentTrajectory 1 benchmarkX0 w benchmarkXf t ≠ 0 := by
    intro t ht
    rw [twoSegmentTrajectory]
    set T₁ := minArrivalTimeA 1 benchmarkX0 w
    have hT₁_pos : 0 < T₁ := (minArrivalTimeA_pos_iff one_pos).mpr hne1
    have hT₂_pos : 0 < minArrivalTimeA 1 w benchmarkXf :=
      (minArrivalTimeA_pos_iff one_pos).mpr hne2
    split_ifs with hle
    · rw [straightLineTrajectory_eq_line one_pos hne1]
      set s := t / T₁
      have hs0 : 0 ≤ s := div_nonneg ht.1 hT₁_pos.le
      have hs1 : s ≤ 1 := (div_le_one hT₁_pos).mpr hle
      rw [ne_zero_iff_coord]
      left
      simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        benchmarkX0_zero, vec2_zero]
      nlinarith [ha.1]
    · push Not at hle
      rw [straightLineTrajectory_eq_line one_pos hne2]
      set s := (t - T₁) / minArrivalTimeA 1 w benchmarkXf
      have hs_pos : 0 < s := div_pos (sub_pos.mpr hle) hT₂_pos
      rw [ne_zero_iff_coord]
      right
      simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        benchmarkXf_one, vec2_one]
      linarith
  refine ⟨twoSegmentTrajectory 1 benchmarkX0 w benchmarkXf,
    twoSegmentHeading benchmarkX0 w benchmarkXf, ?_⟩
  rw [isPenaltyAdmissibleTrajectory_iff]
  exact ⟨hadm, havoid0,
    intervalIntegrable_ezPenalty_of_continuousOn_off_finset benchmarkTgoD_pos.le hadm.continuousOn
      havoid0 ⟨{minArrivalTimeA 1 benchmarkX0 w},
        continuousOn_twoSegmentHeading_off_breakpoint benchmarkX0 w benchmarkXf benchmarkTgoD⟩⟩

end Papers.arxiv_2111_05904
