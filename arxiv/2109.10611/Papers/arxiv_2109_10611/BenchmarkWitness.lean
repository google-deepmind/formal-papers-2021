module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad T. Shahab, Daniel E. Miller, "Model
   Reference Adaptive Control with Linear-like Closed-loop Behavior", arXiv:2109.10611 (v2),
   https://arxiv.org/abs/2109.10611. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10611.CausalRollout
public import Papers.arxiv_2109_10611.Simulation
public import Papers.arxiv_2109_10611.SpectralBounds
import Papers.arxiv_2109_10611.EstimatorControl
import Papers.arxiv_2109_10611.Gluing
import Papers.arxiv_2109_10611.MainResult
import Papers.arxiv_2109_10611.Setup

/-!
# Section VI Benchmark Instantiation and Standing-Hypothesis Non-Vacuity

This module instantiates the main results of Shahab and Miller (`arXiv:2109.10611v2`)—namely
Theorem 1, Remark 3, and Remark 4—on the
concrete Section VI second-order benchmark plant ($n = 2$, $m = 1$, $d = 1$, $n' = 2$) with
causal unit square-wave reference command, nonzero initial state, bounded disturbance, and both
infinite and finite deadzone thresholds.

## Main declarations

- `Papers.arxiv_2109_10611.spectralRadiusBound_simPlantSet_simRefModel_le`: explicit bound
  $\underline{\lambda} \le \frac{3}{4} < 1$ for the Section VI plant set and reference model.
- `Papers.arxiv_2109_10611.benchmarkCausalRef`,
  `Papers.arxiv_2109_10611.benchmarkCausalYStar`: causal Section VI unit square-wave reference
  command ($r(s) = 0$ for $s < 0$, $\|r\|_\infty = 1$) and reference output ($y^*(s) = 0$ for
  $s < 1$).
- `Papers.arxiv_2109_10611.benchmarkNoisyRollout`,
  `Papers.arxiv_2109_10611.benchmarkNoiseFreeRollout`: forward closed-loop rollouts of the
  nominal Section VI plant from nonzero pre-initial output $y(0) = -1$ (`‖x₀‖ ≥ 1`).
- `Papers.arxiv_2109_10611.benchmarkNoisyRollout_theorem1`,
  `Papers.arxiv_2109_10611.benchmarkNoiseFreeRollout_theorem1`: explicit instantiation of
  Theorem 1, Remark 3, and asymptotic tracking on the Section VI rollouts at
  $\lambda = \frac{4}{5}$.
- `Papers.arxiv_2109_10611.benchmarkStandingNonvacuity`: joint non-vacuity witness demonstrating
  that all standing assumptions of Theorem 1 (compact minimum-phase admissible plant set, compact
  convex predictor box with nonzero $\beta_0$, stable reference denominator, nonzero initial state,
  bounded nonzero causal reference, bounded disturbance, infinite and finite deadzones, and
  time-varying plant parameter containment) hold simultaneously on a concrete non-degenerate
  system.

## Source correspondence

- Section IV & Section VI (Theorem 1, lines 1400–1465,
  1917–2030): `Papers.arxiv_2109_10611.benchmarkNoisyRollout_theorem1`,
  `Papers.arxiv_2109_10611.benchmarkNoiseFreeRollout_theorem1`,
  `Papers.arxiv_2109_10611.benchmarkStandingNonvacuity`.
-/

public section

open Filter Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

/-- For the Section VI benchmark plant set `simPlantSet` and reference model `simRefModel`, the
spectral threshold satisfies $\underline{\lambda} \le \frac{3}{4}$. -/
theorem spectralRadiusBound_simPlantSet_simRefModel_le :
    spectralRadiusBound simPlantSet simRefModel ≤ 3 / 4 := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨θ, μ, hθ, hroot, rfl⟩)
  · norm_num
  · rcases hroot with hB | hL
    · exact (norm_root_plantPolyB_le_two_thirds_of_mem_simPlantSet hθ hB).trans (by norm_num)
    · exact norm_root_refPolyL_simRefModel_le hL

/-- Decay rate $\lambda = \frac{4}{5}$ lies strictly inside $(\underline{\lambda}, 1)$ for the
Section VI benchmark plant set and reference model. -/
theorem four_fifths_mem_Ioo_spectralRadiusBound :
    (4 / 5 : ℝ) ∈ Set.Ioo (spectralRadiusBound simPlantSet simRefModel) 1 :=
  ⟨lt_of_le_of_lt spectralRadiusBound_simPlantSet_simRefModel_le (by norm_num), by norm_num⟩

/-- Pre-initial output sequence $y_{\mathrm{pre}}(s) = -1$ for the Section VI benchmark. -/
def benchmarkInitYPre : ℤ → ℝ :=
  fun _ ↦ -1

/-- Pre-initial control sequence $u_{\mathrm{pre}}(s) = 0$ for the Section VI benchmark. -/
def benchmarkInitUPre : ℤ → ℝ :=
  fun _ ↦ 0

/-- Causal unit square-wave reference command $r(t) = 0$ for $t < 0$ and
$r(t) = \mathrm{simSquareWaveRef}(t)$ for $t \ge 0$. -/
def benchmarkCausalRef (t : ℤ) : ℝ :=
  if t < 0 then 0 else simSquareWaveRef t

/-- Pre-initial vanishing of `benchmarkCausalRef` for $s < 0$. -/
theorem benchmarkCausalRef_of_lt {s : ℤ} (hs : s < 0) :
    benchmarkCausalRef s = 0 := by
  simp [benchmarkCausalRef, hs]

/-- At $t = 0$, `benchmarkCausalRef 0 = 1`. -/
theorem benchmarkCausalRef_zero : benchmarkCausalRef 0 = 1 := by
  rw [benchmarkCausalRef, simSquareWaveRef_def]
  norm_num

/-- Pointwise bound $|r(t)| \le 1$ for `benchmarkCausalRef`. -/
theorem abs_benchmarkCausalRef_le (t : ℤ) : |benchmarkCausalRef t| ≤ 1 := by
  dsimp [benchmarkCausalRef]
  split_ifs
  · norm_num
  · exact (abs_simSquareWaveRef t).le

/-- Membership of `benchmarkCausalRef` in $\boldsymbol{\ell}_\infty$. -/
theorem isBoundedSeq_benchmarkCausalRef : IsBoundedSeq benchmarkCausalRef :=
  isBoundedSeq_of_forall_le 1 abs_benchmarkCausalRef_le

/-- Exact supremum norm $\|r\|_\infty = 1$ for `benchmarkCausalRef`. -/
theorem linftyNorm_benchmarkCausalRef : linftyNorm benchmarkCausalRef = 1 := by
  refine le_antisymm (linftyNorm_le_of_forall_le zero_le_one abs_benchmarkCausalRef_le) ?_
  have h0 := abs_le_linftyNorm isBoundedSeq_benchmarkCausalRef 0
  simpa only [benchmarkCausalRef_zero, abs_one] using h0

/-- Causal reference output $y^*$ generated by `simRefModel` from `benchmarkCausalRef` with zero
pre-initial values for $s < 1$. -/
noncomputable def benchmarkCausalYStar : ℤ → ℝ :=
  closedLoopYStar simRefModel benchmarkCausalRef 0

/-- Pre-initial vanishing of `benchmarkCausalYStar` for $s < 0 + 1$. -/
theorem benchmarkCausalYStar_of_lt {s : ℤ} (hs : s < (0 : ℤ) + (1 : ℕ)) :
    benchmarkCausalYStar s = 0 :=
  closedLoopYStar_of_lt simRefModel benchmarkCausalRef hs

/-- Forward closed-loop rollout on the nominal Section VI plant with nonzero initial output
$y(0) = -1$, initial midpoint estimate $\hat{\theta}(0) \in \mathcal{S}$, deadzone threshold
$\delta = \infty$ (`⊤`), causal square-wave reference `benchmarkCausalRef`, and bounded disturbance
`simDisturbance`. -/
noncomputable def benchmarkNoisyRollout :
    (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → EuclideanSpace ℝ (Fin (2 + 1 + 1))) :=
  closedLoopRollout (by decide : 1 ≤ 1) simNominalPlant simRefModel simPredictorSet ⊤ 0
    simInitThetaHat benchmarkInitYPre benchmarkInitUPre benchmarkCausalRef simDisturbance

/-- Noise-free forward closed-loop rollout on the nominal Section VI plant with the same initial
conditions and causal square-wave reference `benchmarkCausalRef`. -/
noncomputable def benchmarkNoiseFreeRollout :
    (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → EuclideanSpace ℝ (Fin (2 + 1 + 1))) :=
  closedLoopRollout (by decide : 1 ≤ 1) simNominalPlant simRefModel simPredictorSet ⊤ 0
    simInitThetaHat benchmarkInitYPre benchmarkInitUPre benchmarkCausalRef (fun _ ↦ 0)

/-- The noisy benchmark rollout satisfies `SatisfiesClosedLoop` and has nontrivial initial state
$\|x_0\| \ge 1$. -/
theorem benchmarkNoisyRollout_satisfiesClosedLoop :
    SatisfiesClosedLoop (by decide : 1 ≤ 1) simNominalPlant simRefModel simPredictorSet ⊤ 0
        simInitThetaHat benchmarkNoisyRollout.1 benchmarkCausalYStar benchmarkNoisyRollout.2.1
        benchmarkCausalRef simDisturbance benchmarkNoisyRollout.2.2 ∧
      1 ≤ ‖initConditionVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 0‖ := by
  have hro := satisfiesClosedLoop_closedLoopRollout (by decide : 1 ≤ 1) simNominalPlant
    simRefModel simPredictorSet ⊤ 0 simInitThetaHat benchmarkInitYPre benchmarkInitUPre
    benchmarkCausalRef simDisturbance (fun s hs1 hs2 ↦ by exfalso; omega)
  refine ⟨hro.1, ?_⟩
  have hy0 : benchmarkNoisyRollout.1 0 = -1 := hro.2.1 0 le_rfl
  have hle := abs_y_le_norm_initConditionVec (n := 2) (m := 1) (d := 1)
    benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 0 (i := 0) (by decide)
  rw [Nat.cast_zero, sub_zero, hy0] at hle
  simpa using hle

/-- The noise-free benchmark rollout satisfies `SatisfiesClosedLoop` and has nontrivial initial
state $\|x_0\| \ge 1$. -/
theorem benchmarkNoiseFreeRollout_satisfiesClosedLoop :
    SatisfiesClosedLoop (by decide : 1 ≤ 1) simNominalPlant simRefModel simPredictorSet ⊤ 0
        simInitThetaHat benchmarkNoiseFreeRollout.1 benchmarkCausalYStar
        benchmarkNoiseFreeRollout.2.1 benchmarkCausalRef (fun _ ↦ 0)
        benchmarkNoiseFreeRollout.2.2 ∧
      1 ≤ ‖initConditionVec 2 1 1 benchmarkNoiseFreeRollout.1
        benchmarkNoiseFreeRollout.2.1 0‖ := by
  have hro := satisfiesClosedLoop_closedLoopRollout (by decide : 1 ≤ 1) simNominalPlant
    simRefModel simPredictorSet ⊤ 0 simInitThetaHat benchmarkInitYPre benchmarkInitUPre
    benchmarkCausalRef (fun _ ↦ 0) (fun s hs1 hs2 ↦ by exfalso; omega)
  refine ⟨hro.1, ?_⟩
  have hy0 : benchmarkNoiseFreeRollout.1 0 = -1 := hro.2.1 0 le_rfl
  have hle := abs_y_le_norm_initConditionVec (n := 2) (m := 1) (d := 1)
    benchmarkNoiseFreeRollout.1 benchmarkNoiseFreeRollout.2.1 0 (i := 0) (by decide)
  rw [Nat.cast_zero, sub_zero, hy0] at hle
  simpa using hle

/-- Instantiation of Theorem 1 and Remark 3 on `benchmarkNoisyRollout` with
decay rate $\lambda = \frac{4}{5}$, $\|r\|_\infty = 1$, and $\|w\|_\infty \le \frac{1}{10}$. -/
theorem benchmarkNoisyRollout_theorem1 :
    ∃ c : ℝ, 0 < c ∧
      (∀ t : ℤ, 0 ≤ t →
        ‖regressorVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 t‖ ≤
          c * (4 / 5 : ℝ) ^ t.toNat *
              ‖initConditionVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 0‖ +
            ∑ j ∈ Finset.Icc (0 : ℤ) t,
              c * (4 / 5 : ℝ) ^ (t - j).toNat *
                (|benchmarkCausalRef j| + |simDisturbance j|)) ∧
      (∀ t : ℤ, 0 ≤ t →
        ‖regressorVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 t‖ ≤
          (c / (1 - (4 / 5 : ℝ))) *
            ((4 / 5 : ℝ) ^ t.toNat *
                ‖initConditionVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 0‖ +
              linftyNorm simDisturbance + 1)) := by
  obtain ⟨c, hc, hthm⟩ := theorem1_mrac_linear_like_bound (n := 2) (m := 1) (d := 1) (n' := 2)
    (by decide) (by decide) (by decide) le_rfl isAdmissiblePlantSet_simPlantSet simRefModel
    hasRootsInOpenUnitDisk_simRefModel isAdmissiblePredictorSet_simPredictorSet
    four_fifths_mem_Ioo_spectralRadiusBound
  have hcl := benchmarkNoisyRollout_satisfiesClosedLoop.1
  have hbd1 := (hthm 0 (initConditionVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 0)
    simInitThetaHat simNominalPlant benchmarkCausalRef simDisturbance ⊤
    benchmarkNoisyRollout.1 benchmarkCausalYStar benchmarkNoisyRollout.2.1
    benchmarkNoisyRollout.2.2 simInitThetaHat_mem simNominalPlant_mem
    isBoundedSeq_benchmarkCausalRef isBoundedSeq_simDisturbance isValidDeadzone_top rfl hcl
    fun s hs ↦ benchmarkCausalRef_of_lt hs).1
  refine ⟨c, hc, ?_, ?_⟩
  · intro t ht
    simpa using hbd1 t ht
  · intro t ht
    have hrmk := linfty_bound_of_exp_conv hc.le (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1) isBoundedSeq_benchmarkCausalRef
      isBoundedSeq_simDisturbance ht (by simpa using hbd1 t ht) (norm_nonneg _)
    simpa only [sub_zero, linftyNorm_benchmarkCausalRef] using hrmk

/-- Instantiation of Theorem 1, Remark 4, and asymptotic
tracking on `benchmarkNoiseFreeRollout` with decay rate $\lambda = \frac{4}{5}$. -/
theorem benchmarkNoiseFreeRollout_theorem1 :
    ∃ c : ℝ, 0 < c ∧
      (∀ t : ℤ, 0 ≤ t →
        ‖regressorVec 2 1 1 benchmarkNoiseFreeRollout.1 benchmarkNoiseFreeRollout.2.1 t‖ ≤
          c * (4 / 5 : ℝ) ^ t.toNat *
              ‖initConditionVec 2 1 1 benchmarkNoiseFreeRollout.1
                benchmarkNoiseFreeRollout.2.1 0‖ +
            ∑ j ∈ Finset.Icc (0 : ℤ) t,
              c * (4 / 5 : ℝ) ^ (t - j).toNat * (|benchmarkCausalRef j| + |(0 : ℝ)|)) ∧
      Summable (fun k : ℕ ↦
        trackingError benchmarkNoiseFreeRollout.1 benchmarkCausalYStar (0 + (1 : ℕ) + k) ^ 2) ∧
      (∑' k : ℕ,
        trackingError benchmarkNoiseFreeRollout.1 benchmarkCausalYStar (0 + (1 : ℕ) + k) ^ 2 ≤
          c * (‖initConditionVec 2 1 1 benchmarkNoiseFreeRollout.1
            benchmarkNoiseFreeRollout.2.1 0‖ ^ 2 + 1 ^ 2)) ∧
      Tendsto (fun k : ℕ ↦
        trackingError benchmarkNoiseFreeRollout.1 benchmarkCausalYStar (0 + (1 : ℕ) + k))
        atTop (𝓝 0) := by
  obtain ⟨c, hc, hthm⟩ := theorem1_mrac_linear_like_bound (n := 2) (m := 1) (d := 1) (n' := 2)
    (by decide) (by decide) (by decide) le_rfl isAdmissiblePlantSet_simPlantSet simRefModel
    hasRootsInOpenUnitDisk_simRefModel isAdmissiblePredictorSet_simPredictorSet
    four_fifths_mem_Ioo_spectralRadiusBound
  have hcl := benchmarkNoiseFreeRollout_satisfiesClosedLoop.1
  have hpair := hthm 0
    (initConditionVec 2 1 1 benchmarkNoiseFreeRollout.1 benchmarkNoiseFreeRollout.2.1 0)
    simInitThetaHat simNominalPlant benchmarkCausalRef (fun _ ↦ 0) ⊤
    benchmarkNoiseFreeRollout.1 benchmarkCausalYStar benchmarkNoiseFreeRollout.2.1
    benchmarkNoiseFreeRollout.2.2 simInitThetaHat_mem simNominalPlant_mem
    isBoundedSeq_benchmarkCausalRef isBoundedSeq_zero isValidDeadzone_top rfl hcl
    fun s hs ↦ benchmarkCausalRef_of_lt hs
  have h2 := hpair.2 (fun _ ↦ rfl) fun s hs ↦ benchmarkCausalYStar_of_lt hs
  rw [linftyNorm_benchmarkCausalRef] at h2
  refine ⟨c, hc, ?_, h2.1, h2.2, ?_⟩
  · intro t ht
    simpa using hpair.1 t ht
  · exact theorem1_noise_free_asymptotic_tracking (n := 2) (m := 1) (d := 1) (n' := 2)
      (by decide) (by decide) (by decide) le_rfl isAdmissiblePlantSet_simPlantSet simRefModel
      hasRootsInOpenUnitDisk_simRefModel isAdmissiblePredictorSet_simPredictorSet
      simInitThetaHat_mem simNominalPlant_mem isBoundedSeq_benchmarkCausalRef (fun _ ↦ rfl)
      isValidDeadzone_top hcl (fun s hs ↦ benchmarkCausalRef_of_lt hs)
      fun s hs ↦ benchmarkCausalYStar_of_lt hs

/-- Joint non-vacuity witness for all standing hypotheses and main conclusions of Theorem 1:
the Section VI benchmark simultaneously inhabits `IsAdmissiblePlantSet`,
`HasRootsInOpenUnitDisk`, `IsAdmissiblePredictorSet`, time-varying containment
`simTimeVaryingParams t ∈ simPlantSet`, both `IsValidDeadzone ⊤` and finite
`IsValidDeadzone ((1 / 2 : ℝ) : WithTop ℝ)`, non-zero initial state `‖x₀‖ ≥ 1`, non-zero bounded
causal reference `‖r‖_∞ = 1`, bounded disturbance `‖w‖_∞ ≤ 1 / 10`, and uniform Theorem 1 /
Remark 3 bounds for both deadzone regimes. -/
theorem benchmarkStandingNonvacuity :
    IsAdmissiblePlantSet simPlantSet ∧
      HasRootsInOpenUnitDisk (refPolyL simRefModel) ∧
      IsAdmissiblePredictorSet (by decide : 1 ≤ 1)
        (predictorParamSet simPlantSet simRefModel) simPredictorSet ∧
      simNominalPlant ∈ simPlantSet ∧
      simInitThetaHat ∈ simPredictorSet ∧
      (∀ t : ℤ, simTimeVaryingParams t ∈ simPlantSet) ∧
      IsValidDeadzone ⊤ ∧
      IsValidDeadzone ((1 / 2 : ℝ) : WithTop ℝ) ∧
      (4 / 5 : ℝ) ∈ Set.Ioo (spectralRadiusBound simPlantSet simRefModel) 1 ∧
      IsBoundedSeq benchmarkCausalRef ∧
      linftyNorm benchmarkCausalRef = 1 ∧
      IsBoundedSeq simDisturbance ∧
      linftyNorm simDisturbance ≤ 1 / 10 ∧
      1 ≤ ‖initConditionVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 0‖ ∧
      ∃ c : ℝ, 0 < c ∧
        (∀ t : ℤ, 0 ≤ t →
          ‖regressorVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 t‖ ≤
            c * (4 / 5 : ℝ) ^ t.toNat *
                ‖initConditionVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 0‖ +
              ∑ j ∈ Finset.Icc (0 : ℤ) t,
                c * (4 / 5 : ℝ) ^ (t - j).toNat *
                  (|benchmarkCausalRef j| + |simDisturbance j|)) ∧
        (let roFin := closedLoopRollout (by decide : 1 ≤ 1) simNominalPlant simRefModel
          simPredictorSet ((1 / 2 : ℝ) : WithTop ℝ) 0 simInitThetaHat benchmarkInitYPre
          benchmarkInitUPre benchmarkCausalRef simDisturbance
        SatisfiesClosedLoop (by decide : 1 ≤ 1) simNominalPlant simRefModel simPredictorSet
            ((1 / 2 : ℝ) : WithTop ℝ) 0 simInitThetaHat roFin.1 benchmarkCausalYStar roFin.2.1
            benchmarkCausalRef simDisturbance roFin.2.2 ∧
          ∀ t : ℤ, 0 ≤ t →
            ‖regressorVec 2 1 1 roFin.1 roFin.2.1 t‖ ≤
              c * (4 / 5 : ℝ) ^ t.toNat * ‖initConditionVec 2 1 1 roFin.1 roFin.2.1 0‖ +
                ∑ j ∈ Finset.Icc (0 : ℤ) t,
                  c * (4 / 5 : ℝ) ^ (t - j).toNat *
                    (|benchmarkCausalRef j| + |simDisturbance j|)) := by
  obtain ⟨c, hc, hthm⟩ := theorem1_mrac_linear_like_bound (n := 2) (m := 1) (d := 1) (n' := 2)
    (by decide) (by decide) (by decide) le_rfl isAdmissiblePlantSet_simPlantSet simRefModel
    hasRootsInOpenUnitDisk_simRefModel isAdmissiblePredictorSet_simPredictorSet
    four_fifths_mem_Ioo_spectralRadiusBound
  have hclTop := benchmarkNoisyRollout_satisfiesClosedLoop
  have hroFin := satisfiesClosedLoop_closedLoopRollout (by decide : 1 ≤ 1) simNominalPlant
    simRefModel simPredictorSet ((1 / 2 : ℝ) : WithTop ℝ) 0 simInitThetaHat benchmarkInitYPre
    benchmarkInitUPre benchmarkCausalRef simDisturbance (fun s hs1 hs2 ↦ by exfalso; omega)
  have hδFin : IsValidDeadzone ((1 / 2 : ℝ) : WithTop ℝ) :=
    isValidDeadzone_coe.mpr (by norm_num)
  have hbdTop := (hthm 0
    (initConditionVec 2 1 1 benchmarkNoisyRollout.1 benchmarkNoisyRollout.2.1 0)
    simInitThetaHat simNominalPlant benchmarkCausalRef simDisturbance ⊤
    benchmarkNoisyRollout.1 benchmarkCausalYStar benchmarkNoisyRollout.2.1
    benchmarkNoisyRollout.2.2 simInitThetaHat_mem simNominalPlant_mem
    isBoundedSeq_benchmarkCausalRef isBoundedSeq_simDisturbance isValidDeadzone_top rfl hclTop.1
    fun s hs ↦ benchmarkCausalRef_of_lt hs).1
  refine ⟨isAdmissiblePlantSet_simPlantSet, hasRootsInOpenUnitDisk_simRefModel,
    isAdmissiblePredictorSet_simPredictorSet, simNominalPlant_mem, simInitThetaHat_mem,
    simTimeVaryingParams_mem, isValidDeadzone_top, hδFin, four_fifths_mem_Ioo_spectralRadiusBound,
    isBoundedSeq_benchmarkCausalRef, linftyNorm_benchmarkCausalRef, isBoundedSeq_simDisturbance,
    linftyNorm_simDisturbance_le, hclTop.2, c, hc, ?_, ?_⟩
  · intro t ht
    simpa using hbdTop t ht
  · dsimp only
    set roFin := closedLoopRollout (by decide : 1 ≤ 1) simNominalPlant simRefModel
      simPredictorSet ((1 / 2 : ℝ) : WithTop ℝ) 0 simInitThetaHat benchmarkInitYPre
      benchmarkInitUPre benchmarkCausalRef simDisturbance
    have hbdFin := (hthm 0 (initConditionVec 2 1 1 roFin.1 roFin.2.1 0) simInitThetaHat
      simNominalPlant benchmarkCausalRef simDisturbance ((1 / 2 : ℝ) : WithTop ℝ) roFin.1
      benchmarkCausalYStar roFin.2.1 roFin.2.2 simInitThetaHat_mem simNominalPlant_mem
      isBoundedSeq_benchmarkCausalRef isBoundedSeq_simDisturbance hδFin rfl hroFin.1
      fun s hs ↦ benchmarkCausalRef_of_lt hs).1
    refine ⟨hroFin.1, fun t ht ↦ ?_⟩
    simpa using hbdFin t ht

end Papers.arxiv_2109_10611
