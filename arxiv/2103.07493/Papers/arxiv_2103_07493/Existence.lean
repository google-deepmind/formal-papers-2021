module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2103_07493.ControlMeasures
public import Papers.arxiv_2103_07493.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prokhorov
import Papers.arxiv_2103_07493.WellPosedness
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Continuous-Time Finite-State Mean Field Games: Existence of Relaxed Equilibria

Narrow-convergence continuity of control-measure Kolmogorov flows and Bellman value functions,
upper hemicontinuity and nonempty closed convex values of the control-measure best-response
correspondence, and existence of relaxed mean field game equilibria via the Fan–Glicksberg
fixed-point theorem.

## Main declarations

* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.continuousOn_controlMeasureFlowMap`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.tendsto_controlMeasureFlowMap`: uniform
  trajectory stability
  of `m[·, α]` under narrow convergence of control measures.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.continuousOn_controlMeasureValueMap`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.tendsto_controlMeasureValueMap`: uniform
  trajectory stability
  of `φ[·, α]` under narrow convergence of control measures.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.mem_optimalControlGraph_of_tendsto`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.mem_controlMeasureBestResponse_of_tendsto`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.hasClosedGraphOn_controlMeasureBestResponse`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isClosed_controlMeasureBestResponse`,
  `Papers.arxiv_2103_07493.
  MeanFieldGame.IsRegular.upperHemicontinuousOn_controlMeasureBestResponse`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.controlMeasureBestResponse_nonempty`:
  closed-graph,
  upper hemicontinuity, and nonempty closed value properties of `controlMeasureBestResponse`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_isMFGSolutionWith`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_isMFGSolution`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.maxValueMultifunction_nonempty`: existence of
  relaxed mean
  field game solutions for every initial condition `(t₀, m₀) ∈ [0, T] × Σ^d`.

## Source correspondence

`averboukh_finite_mfg_b.tex`:
* `` (Section ``, lines 158–161; proof in Appendix
  ``, lines 590–592): `MeanFieldGame.IsRegular.exists_isMFGSolution`,
  `MeanFieldGame.IsRegular.exists_isMFGSolutionWith`,
  `MeanFieldGame.IsRegular.maxValueMultifunction_nonempty`.
* `` (lines 530–575):
  `MeanFieldGame.IsRegular.continuousOn_controlMeasureFlowMap`,
  `MeanFieldGame.IsRegular.tendsto_controlMeasureFlowMap`,
  `MeanFieldGame.IsRegular.continuousOn_controlMeasureValueMap`,
  `MeanFieldGame.IsRegular.tendsto_controlMeasureValueMap`.
* `` (lines 578–588):
  `MeanFieldGame.IsRegular.mem_optimalControlGraph_of_tendsto`,
  `MeanFieldGame.IsRegular.mem_controlMeasureBestResponse_of_tendsto`,
  `MeanFieldGame.IsRegular.hasClosedGraphOn_controlMeasureBestResponse`,
  `MeanFieldGame.IsRegular.upperHemicontinuousOn_controlMeasureBestResponse`.

## Formalization Notes

* In the proof of `` (lines 555, 558, 570), the partition nodes on
  `[t_0, T]` are written `\tau_l^L = T l / L` with `[0, \tau_l^L]` instead of
  `t_0 + (T - t_0) l / L` with `[t_0, \tau_l^L]`, and line 570 prints upper limit `T` instead of
  `t` before applying Grönwall's inequality.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Narrow-convergence stability of Kolmogorov and Bellman trajectories -/

section ContinuityOfTrajectories

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

private def gridPt (t₀ T : ℝ) (L l : ℕ) : ℝ :=
  t₀ + (T - t₀) * (l : ℝ) / (L : ℝ)

private def timeCutoff (a b t : ℝ) : ℝ :=
  min 1 (max 0 ((b - t) / (b - a)))

private lemma continuous_timeCutoff (a b : ℝ) : Continuous (timeCutoff a b) :=
  continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const _))

private lemma timeCutoff_mem_Icc (a b t : ℝ) : timeCutoff a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

private lemma timeCutoff_of_le_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    timeCutoff a b t = 1 := by
  have hdiv : 1 ≤ (b - t) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  simp only [timeCutoff, max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]

private lemma timeCutoff_of_ge_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    timeCutoff a b t = 0 := by
  have hdiv : (b - t) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le
  simp only [timeCutoff, max_eq_left hdiv, min_eq_right zero_le_one]

private lemma exists_gridPt_interval {t₀ T t : ℝ} (ht₀ : t₀ < T) {L : ℕ} (hL : 0 < L)
    (ht : t ∈ Icc t₀ T) :
    ∃ l : Fin L,
      t₀ ≤ gridPt t₀ T L l.1 ∧
      gridPt t₀ T L l.1 ≤ t ∧
      t ≤ gridPt t₀ T L (l.1 + 1) ∧
      gridPt t₀ T L (l.1 + 1) ≤ T ∧
      gridPt t₀ T L l.1 < gridPt t₀ T L (l.1 + 1) ∧
      gridPt t₀ T L (l.1 + 1) - gridPt t₀ T L l.1 = (T - t₀) / (L : ℝ) := by
  have hposT : 0 < T - t₀ := sub_pos.mpr ht₀
  have hposL : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  set u : ℝ := (L : ℝ) * (t - t₀) / (T - t₀)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hposL.le (sub_nonneg.mpr ht.1)) hposT.le
  have huL : u ≤ (L : ℝ) := (div_le_iff₀ hposT).mpr (by nlinarith [ht.2])
  let idx : ℕ := min (L - 1) ⌊u⌋₊
  have hidx_lt : idx < L := (min_le_left (L - 1) ⌊u⌋₊).trans_lt (Nat.sub_lt hL zero_lt_one)
  have hbnd : (idx : ℝ) ≤ u ∧ u ≤ (idx : ℝ) + 1 := by
    by_cases hfl : ⌊u⌋₊ ≤ L - 1
    · rw [show idx = ⌊u⌋₊ from min_eq_right hfl]
      exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
    · have hfl' : L ≤ ⌊u⌋₊ := by omega
      have hidx_eq : idx = L - 1 := min_eq_left (by omega)
      have hL1 : (L - 1 : ℕ) + 1 = L := Nat.sub_add_cancel hL
      have hcast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hL1
      have hL_le_u : (L : ℝ) ≤ u := by
        have h1 : (L : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hfl'
        exact h1.trans (Nat.floor_le hu0)
      rw [hidx_eq]
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨idx, hidx_lt⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gridPt]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hposT.le (Nat.cast_nonneg _)) hposL.le)
  · dsimp only [gridPt]
    have h1 := (le_div_iff₀ hposT).mp hbnd.1
    have h2 : (T - t₀) * (idx : ℝ) / (L : ℝ) ≤ t - t₀ := (div_le_iff₀ hposL).mpr (by linarith)
    linarith
  · dsimp only [gridPt]
    push_cast
    have h1 := (div_le_iff₀ hposT).mp hbnd.2
    have h2 : t - t₀ ≤ (T - t₀) * ((idx : ℝ) + 1) / (L : ℝ) :=
      (le_div_iff₀ hposL).mpr (by linarith)
    linarith
  · dsimp only [gridPt]
    have hle : idx + 1 ≤ L := hidx_lt
    have hcast : ((idx + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
    have hdiv : (T - t₀) * ((idx + 1 : ℕ) : ℝ) / (L : ℝ) ≤ T - t₀ :=
      (div_le_iff₀ hposL).mpr (by nlinarith)
    linarith
  · dsimp only [gridPt]
    push_cast
    have : 0 < (T - t₀) / (L : ℝ) := div_pos hposT hposL
    have heq : t₀ + (T - t₀) * ((idx : ℝ) + 1) / (L : ℝ) -
        (t₀ + (T - t₀) * (idx : ℝ) / (L : ℝ)) = (T - t₀) / (L : ℝ) := by ring
    linarith
  · dsimp only [gridPt]
    push_cast
    ring

omit [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] in
private lemma euclidean_norm_le_of_coord_le {v : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : Fin d, |v i| ≤ B) :
    ‖v‖ ≤ (d : ℝ) * B := by
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Nat.cast_nonneg d) hB) ?_
  rw [← sq, ← sq, EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin d, ‖v i‖ ^ 2
    _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = (d : ℝ) * B ^ 2 := by simp
    _ ≤ ((d : ℝ) * B) ^ 2 := by
        have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
          have h1 : d ≤ d ^ 2 := by simpa only [sq] using Nat.le_mul_self d
          exact_mod_cast h1
        nlinarith [sq_nonneg B]

private lemma abs_setIntegral_Iic_sub_cutoff_le {t₀ T a b t C₀ : ℝ}
    (hta : a ≤ t) (htb : t ≤ b) (hab : a < b) (ht₀a : t₀ ≤ a) (hbT : b ≤ T)
    {g : Icc t₀ T × U → ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∀ p, |g p| ≤ C₀)
    {β : FiniteMeasure (Icc t₀ T × U)} (hβ : β ∈ controlMeasureSet t₀ T U) :
    |(∫ p in {p : Icc t₀ T × U | p.1.1 ≤ t}, g p ∂(β : Measure (Icc t₀ T × U))) -
      ∫ p, timeCutoff a b p.1.1 * g p ∂(β : Measure (Icc t₀ T × U))| ≤
      (b - a) * C₀ := by
  let S_t : Set (Icc t₀ T × U) := {p | p.1.1 ≤ t}
  let S_ab : Set (Icc t₀ T × U) := {p | p.1.1 ∈ Icc a b}
  have hSt_meas : MeasurableSet S_t :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
  have hSab_meas : MeasurableSet S_ab :=
    (measurableSet_Icc.preimage (continuous_subtype_val.comp continuous_fst).measurable)
  have hg_int : Integrable g (β : Measure (Icc t₀ T × U)) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcut_cont : Continuous (fun p : Icc t₀ T × U ↦ timeCutoff a b p.1.1 * g p) :=
    ((continuous_timeCutoff a b).comp (continuous_subtype_val.comp continuous_fst)).mul hg_cont
  have hcut_int : Integrable (fun p : Icc t₀ T × U ↦ timeCutoff a b p.1.1 * g p)
      (β : Measure (Icc t₀ T × U)) :=
    hcut_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdom_int : Integrable (S_ab.indicator fun _ ↦ C₀) (β : Measure (Icc t₀ T × U)) :=
    (integrable_const C₀).indicator hSab_meas
  rw [← integral_indicator hSt_meas, ← integral_sub (hg_int.indicator hSt_meas) hcut_int]
  have hpt : ∀ p : Icc t₀ T × U,
      |S_t.indicator g p - timeCutoff a b p.1.1 * g p| ≤ S_ab.indicator (fun _ ↦ C₀) p := by
    intro p
    by_cases hlt : p.1.1 < a
    · have hpt_le : p.1.1 ≤ t := hlt.le.trans hta
      have hnot : p ∉ S_ab := fun h ↦ not_le.mpr hlt h.1
      rw [indicator_of_mem hpt_le, timeCutoff_of_le_left hab hlt.le, one_mul, sub_self, abs_zero,
        indicator_of_notMem hnot]
    · by_cases hgt : b < p.1.1
      · have hnot_t : p ∉ S_t := not_le.mpr (htb.trans_lt hgt)
        have hnot_ab : p ∉ S_ab := fun h ↦ not_le.mpr hgt h.2
        rw [indicator_of_notMem hnot_t, timeCutoff_of_ge_right hab hgt.le, zero_mul, sub_self,
          abs_zero, indicator_of_notMem hnot_ab]
      · have hp_ab : p ∈ S_ab := ⟨not_lt.mp hlt, not_lt.mp hgt⟩
        rw [indicator_of_mem hp_ab]
        have hc_mem := timeCutoff_mem_Icc a b p.1.1
        by_cases hpt_le : p ∈ S_t
        · rw [indicator_of_mem hpt_le, show g p - timeCutoff a b p.1.1 * g p =
              (1 - timeCutoff a b p.1.1) * g p by ring, abs_mul]
          have h1 : |1 - timeCutoff a b p.1.1| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr hc_mem.2)]
            linarith [hc_mem.1]
          simpa only [one_mul] using mul_le_mul h1 (hg_bdd p) (abs_nonneg _) zero_le_one
        · rw [indicator_of_notMem hpt_le, zero_sub, abs_neg, abs_mul, abs_of_nonneg hc_mem.1]
          simpa only [one_mul] using mul_le_mul hc_mem.2 (hg_bdd p) (abs_nonneg _) zero_le_one
  have h1 : ‖∫ p, (S_t.indicator g p - timeCutoff a b p.1.1 * g p)
        ∂(β : Measure (Icc t₀ T × U))‖ ≤
      ∫ p, S_ab.indicator (fun _ ↦ C₀) p ∂(β : Measure (Icc t₀ T × U)) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      ((hg_int.indicator hSt_meas).sub hcut_int).norm hdom_int fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hpt p
  rw [Real.norm_eq_abs] at h1
  have hSab_eq : S_ab = {x : Icc t₀ T | x.1 ∈ Icc a b} ×ˢ (Set.univ : Set U) := by
    ext p; simp [S_ab]
  have hx_meas : MeasurableSet {x : Icc t₀ T | x.1 ∈ Icc a b} :=
    measurableSet_Icc.preimage continuous_subtype_val.measurable
  have himg : Subtype.val '' {x : Icc t₀ T | x.1 ∈ Icc a b} = Icc a b := by
    ext τ
    constructor
    · rintro ⟨⟨τ', _⟩, hmem, rfl⟩
      exact hmem
    · rintro ⟨ha, hb⟩
      exact ⟨⟨τ, ht₀a.trans ha, hb.trans hbT⟩, ⟨ha, hb⟩, rfl⟩
  have hmeas_val : (β : Measure (Icc t₀ T × U)) S_ab = ENNReal.ofReal (b - a) := by
    rw [hSab_eq, (mem_controlMeasureSet_iff_forall_measurableSet.mp hβ) _ hx_meas, himg,
      Real.volume_Icc]
  have hint_dom : ∫ p, S_ab.indicator (fun _ ↦ C₀) p ∂(β : Measure (Icc t₀ T × U)) =
      (b - a) * C₀ := by
    rw [integral_indicator hSab_meas, setIntegral_const, smul_eq_mul, measureReal_def, hmeas_val,
      ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  rwa [hint_dom] at h1

/-- Uniform continuity on `Icc t₀ G.horizon` of `α ↦ G.controlMeasureFlowMap t₀ m₀ α` with respect
to narrow convergence on `𝒰^d`. -/
theorem MeanFieldGame.IsRegular.continuousOn_controlMeasureFlowMap [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    ContinuousOn (G.controlMeasureFlowMap t₀ m₀)
      {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
        ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U} := by
  let Kset := {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
    ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U}
  rcases ht₀.2.eq_or_lt with hT_eq | ht₀_lt
  · have hconst : EqOn (G.controlMeasureFlowMap t₀ m₀)
        (fun _ ↦ ContinuousMap.const (Icc t₀ G.horizon) m₀) Kset := by
      intro α hα
      ext ⟨t, ht1, ht2⟩
      have hteq : t = t₀ := le_antisymm (ht2.trans hT_eq.symm.le) ht1
      change (G.controlMeasureFlow t₀ m₀ α t) _ = m₀ _
      rw [hteq, hG.controlMeasureFlow_initial ht₀ hm₀ hα]
    exact continuousOn_const.congr hconst
  · intro αStar hαStar
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C₀, hC₀, hC₀_bd⟩ := hG.exists_rateMatrix_bound
    obtain ⟨Klip, hKlip_rate, _⟩ := hG.exists_lipschitz
    let mStar := G.controlMeasureFlow t₀ m₀ αStar
    have hmStar := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hαStar
    let C₂ : ℝ := C₀ + (Klip : ℝ)
    let C_gron : ℝ := (d : ℝ) * ((d : ℝ) * C₂)
    let E_exp : ℝ := Real.exp (C_gron * (G.horizon - t₀))
    have hE_pos : 0 < E_exp := Real.exp_pos _
    have hT_pos : 0 < G.horizon - t₀ := sub_pos.mpr ht₀_lt
    let C_num : ℝ := ((d : ℝ) + 1) * ((d : ℝ) + 1) * (2 * C₀ * (G.horizon - t₀) + 1) * E_exp
    have hC_num_pos : 0 < C_num := by positivity
    obtain ⟨L, hL_gt⟩ := exists_nat_gt (C_num / ε)
    have hL_pos : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero] at hL_gt
      linarith [div_pos hC_num_pos hε]
    let g (i j : Fin d) : Icc t₀ G.horizon × U → ℝ :=
      fun p ↦ mStar p.1.1 i * G.rateMatrix p.1.1 (mStar p.1.1) p.2 i j
    have hg_cont (i j : Fin d) : Continuous (g i j) :=
      hG.continuous_kolmogorovIntegrand ht₀ hmStar.1 hmStar.2.1 i j
    have hg_bdd (i j : Fin d) (p : Icc t₀ G.horizon × U) : |g i j p| ≤ C₀ := by
      dsimp only [g]
      rw [abs_mul]
      have hm_le : |mStar p.1.1 i| ≤ 1 := by
        have hp_simp := hmStar.2.1 p.1.1 p.1.2
        rw [abs_of_nonneg ((Convex.mem_probSimplex_iff.mp hp_simp).1 i)]
        exact Convex.coord_le_one_of_mem_probSimplex hp_simp i
      simpa only [one_mul] using mul_le_mul hm_le
        (hC₀_bd p.1.1 ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩ (mStar p.1.1) (hmStar.2.1 p.1.1 p.1.2)
          p.2 i j) (abs_nonneg _) zero_le_one
    let testFn (q : Fin d × Fin d × Fin L) : C(Icc t₀ G.horizon × U, ℝ) :=
      ⟨fun p ↦ timeCutoff (gridPt t₀ G.horizon L q.2.2.1)
          (gridPt t₀ G.horizon L (q.2.2.1 + 1)) p.1.1 * g q.1 q.2.1 p,
        ((continuous_timeCutoff _ _).comp (continuous_subtype_val.comp continuous_fst)).mul
          (hg_cont q.1 q.2.1)⟩
    have htest_cont (q : Fin d × Fin d × Fin L) :
        Continuous (fun α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) ↦
          ∫ p, testFn q p ∂(α q.1 : Measure (Icc t₀ G.horizon × U))) :=
      (FiniteMeasure.continuous_integral_continuousMap (testFn q)).comp (continuous_apply q.1)
    let δ₀ : ℝ := 1 / (L : ℝ)
    have hδ₀_pos : 0 < δ₀ := div_pos zero_lt_one (Nat.cast_pos.mpr hL_pos)
    let V : Set (Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :=
      ⋂ q : Fin d × Fin d × Fin L,
        {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
          |(∫ p, testFn q p ∂(α q.1 : Measure (Icc t₀ G.horizon × U))) -
            ∫ p, testFn q p ∂(αStar q.1 : Measure (Icc t₀ G.horizon × U))| < δ₀}
    have hV_nhds : V ∈ 𝓝 αStar := by
      dsimp only [V]
      refine Filter.iInter_mem.mpr fun q ↦ ?_
      have hopen : IsOpen {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
          |(∫ p, testFn q p ∂(α q.1 : Measure _)) -
            ∫ p, testFn q p ∂(αStar q.1 : Measure _)| < δ₀} :=
        isOpen_lt (((htest_cont q).sub continuous_const).abs) continuous_const
      exact hopen.mem_nhds (by simp [hδ₀_pos])
    filter_upwards [inter_mem_nhdsWithin Kset hV_nhds] with α ⟨hα_mem, hα_V⟩
    change dist (G.controlMeasureFlowMap t₀ m₀ α) (G.controlMeasureFlowMap t₀ m₀ αStar) < ε
    rw [ContinuousMap.dist_lt_iff hε]
    intro x
    let m := G.controlMeasureFlow t₀ m₀ α
    have hm := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα_mem
    let constDiff : ℝ := (d : ℝ) * (2 * ((G.horizon - t₀) / (L : ℝ)) * C₀ + δ₀)
    have hconstDiff_nn : 0 ≤ constDiff := by positivity
    let C_err : ℝ := (d : ℝ) * constDiff
    have hC_err_nn : 0 ≤ C_err := by positivity
    have hgr : ∀ t ∈ Icc t₀ G.horizon, ‖m t - mStar t‖ ≤
        C_err + ∫ τ in t₀..t, C_gron * ‖m τ - mStar τ‖ := by
      intro t ht
      have hcoord : ∀ j : Fin d, |m t j - mStar t j| ≤
          ((d : ℝ) * C₂) * (∫ τ in t₀..t, ‖m τ - mStar τ‖) + constDiff := by
        intro j
        rw [hm.2.2 t ht j, hmStar.2.2 t ht j, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        obtain ⟨l, ht₀a, hta, htb, hbT, hab, hgap_ab⟩ :=
          exists_gridPt_interval ht₀_lt hL_pos ht
        have hterm (i : Fin d) :
            |(∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
                m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
                ∂(α i : Measure (Icc t₀ G.horizon × U))) -
              (∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
                g i j p ∂(αStar i : Measure (Icc t₀ G.horizon × U)))| ≤
              C₂ * (∫ τ in t₀..t, ‖m τ - mStar τ‖) +
                (2 * ((G.horizon - t₀) / (L : ℝ)) * C₀ + δ₀) := by
          let f₁ : Icc t₀ G.horizon × U → ℝ :=
            fun p ↦ m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
          have hf₁_cont : Continuous f₁ :=
            hG.continuous_kolmogorovIntegrand ht₀ hm.1 hm.2.1 i j
          let S_t : Set (Icc t₀ G.horizon × U) := {p | p.1.1 ≤ t}
          let I₁ := ∫ p in S_t, f₁ p ∂(α i : Measure (Icc t₀ G.horizon × U))
          let I₂ := ∫ p in S_t, g i j p ∂(α i : Measure (Icc t₀ G.horizon × U))
          let I₃ := ∫ p, testFn (i, j, l) p ∂(α i : Measure (Icc t₀ G.horizon × U))
          let I₄ := ∫ p, testFn (i, j, l) p ∂(αStar i : Measure (Icc t₀ G.horizon × U))
          let I₅ := ∫ p in S_t, g i j p ∂(αStar i : Measure (Icc t₀ G.horizon × U))
          have h12 : |I₁ - I₂| ≤ C₂ * ∫ τ in t₀..t, ‖m τ - mStar τ‖ := by
            have hS_meas : MeasurableSet S_t :=
              (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
                |>.measurableSet
            have hf₁_int : IntegrableOn f₁ S_t (α i : Measure (Icc t₀ G.horizon × U)) :=
              (hf₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                |>.integrableOn
            have hg_int : IntegrableOn (g i j) S_t (α i : Measure (Icc t₀ G.horizon × U)) :=
              ((hg_cont i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                |>.integrableOn
            have hpt_diff : ∀ p : Icc t₀ G.horizon × U,
                |f₁ p - g i j p| ≤ C₂ * ‖m p.1.1 - mStar p.1.1‖ := fun p ↦ by
              dsimp only [f₁, g]
              have hsplit : m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j -
                  mStar p.1.1 i * G.rateMatrix p.1.1 (mStar p.1.1) p.2 i j =
                  (m p.1.1 i - mStar p.1.1 i) * G.rateMatrix p.1.1 (m p.1.1) p.2 i j +
                  mStar p.1.1 i * (G.rateMatrix p.1.1 (m p.1.1) p.2 i j -
                    G.rateMatrix p.1.1 (mStar p.1.1) p.2 i j) := by ring
              rw [hsplit]
              have hcoord_i : |m p.1.1 i - mStar p.1.1 i| ≤ ‖m p.1.1 - mStar p.1.1‖ := by
                simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
                  PiLp.norm_apply_le (m p.1.1 - mStar p.1.1) i
              have hrate_bd := hC₀_bd p.1.1 ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩ (m p.1.1)
                (hm.2.1 p.1.1 p.1.2) p.2 i j
              have hmStar_bd : |mStar p.1.1 i| ≤ 1 := by
                have hp_simp := hmStar.2.1 p.1.1 p.1.2
                rw [abs_of_nonneg ((Convex.mem_probSimplex_iff.mp hp_simp).1 i)]
                exact Convex.coord_le_one_of_mem_probSimplex hp_simp i
              have hlip := lipschitzOnWith_iff_dist_le_mul.mp
                (hKlip_rate p.1.1 ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩ p.2 i j)
                (m p.1.1) (hm.2.1 p.1.1 p.1.2) (mStar p.1.1) (hmStar.2.1 p.1.1 p.1.2)
              rw [Real.dist_eq, dist_eq_norm] at hlip
              calc |(m p.1.1 i - mStar p.1.1 i) * G.rateMatrix p.1.1 (m p.1.1) p.2 i j +
                    mStar p.1.1 i * (G.rateMatrix p.1.1 (m p.1.1) p.2 i j -
                      G.rateMatrix p.1.1 (mStar p.1.1) p.2 i j)|
                _ ≤ |(m p.1.1 i - mStar p.1.1 i) * G.rateMatrix p.1.1 (m p.1.1) p.2 i j| +
                    |mStar p.1.1 i * (G.rateMatrix p.1.1 (m p.1.1) p.2 i j -
                      G.rateMatrix p.1.1 (mStar p.1.1) p.2 i j)| := abs_add_le _ _
                _ = |m p.1.1 i - mStar p.1.1 i| * |G.rateMatrix p.1.1 (m p.1.1) p.2 i j| +
                    |mStar p.1.1 i| * |G.rateMatrix p.1.1 (m p.1.1) p.2 i j -
                      G.rateMatrix p.1.1 (mStar p.1.1) p.2 i j| := by rw [abs_mul, abs_mul]
                _ ≤ ‖m p.1.1 - mStar p.1.1‖ * C₀ + 1 * ((Klip : ℝ) * ‖m p.1.1 - mStar p.1.1‖) := by
                    gcongr
                _ = C₂ * ‖m p.1.1 - mStar p.1.1‖ := by dsimp only [C₂]; ring
            have hdom_cont : Continuous (fun p : Icc t₀ G.horizon × U ↦
                C₂ * ‖m p.1.1 - mStar p.1.1‖) :=
              continuous_const.mul
                (((G.controlMeasureFlowMap t₀ m₀ α).continuous.comp continuous_fst).sub
                  ((G.controlMeasureFlowMap t₀ m₀ αStar).continuous.comp continuous_fst) |>.norm)
            have hdom_int : Integrable (fun p : Icc t₀ G.horizon × U ↦
                C₂ * ‖m p.1.1 - mStar p.1.1‖) (α i : Measure (Icc t₀ G.horizon × U)) :=
              hdom_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            have h12_norm : |I₁ - I₂| ≤ ∫ p in S_t, C₂ * ‖m p.1.1 - mStar p.1.1‖
                ∂(α i : Measure (Icc t₀ G.horizon × U)) := by
              dsimp only [I₁, I₂]
              rw [← integral_sub hf₁_int hg_int, ← Real.norm_eq_abs]
              exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
                (hf₁_int.sub hg_int).norm hdom_int.integrableOn hS_meas fun p _ ↦ by
                  rw [Real.norm_eq_abs]; exact hpt_diff p)
            have heq_int : (∫ p in S_t, C₂ * ‖m p.1.1 - mStar p.1.1‖
                ∂(α i : Measure (Icc t₀ G.horizon × U))) =
                C₂ * ∫ τ in t₀..t, ‖m τ - mStar τ‖ := by
              let g_dom : ℝ → U → ℝ := fun τ _ ↦ C₂ * ‖m τ - mStar τ‖
              change ∫ p in S_t, g_dom p.1.1 p.2 ∂(α i : Measure (Icc t₀ G.horizon × U)) = _
              rw [setIntegral_Iic_eq_intervalIntegral_disintegrateControlMeasure
                ht hα_mem i hdom_int]
              have hin (τ : ℝ) :
                  (∫ _u : U, g_dom τ _u
                      ∂(disintegrateControlMeasure α τ i : Measure U)) =
                    C₂ * ‖m τ - mStar τ‖ := by
                change ∫ _u : U, C₂ * ‖m τ - mStar τ‖
                    ∂(disintegrateControlMeasure α τ i : Measure U) = _
                rw [integral_const, probReal_univ, one_smul]
              simp_rw [hin, intervalIntegral.integral_const_mul]
            exact h12_norm.trans_eq heq_int
          have h23 : |I₂ - I₃| ≤ ((G.horizon - t₀) / (L : ℝ)) * C₀ := by
            rw [← hgap_ab]
            exact abs_setIntegral_Iic_sub_cutoff_le hta htb hab ht₀a hbT (hg_cont i j)
              (hg_bdd i j) (hα_mem i)
          have h34 : |I₃ - I₄| < δ₀ := by
            have hmem := mem_iInter.mp hα_V (i, j, l)
            simpa only [mem_ofPred_eq, testFn] using hmem
          have h45 : |I₄ - I₅| ≤ ((G.horizon - t₀) / (L : ℝ)) * C₀ := by
            rw [← hgap_ab, abs_sub_comm]
            exact abs_setIntegral_Iic_sub_cutoff_le hta htb hab ht₀a hbT (hg_cont i j)
              (hg_bdd i j) (hαStar i)
          calc |I₁ - I₅|
            _ = |(I₁ - I₂) + ((I₂ - I₃) + ((I₃ - I₄) + (I₄ - I₅)))| := by ring_nf
            _ ≤ |I₁ - I₂| + (|I₂ - I₃| + (|I₃ - I₄| + |I₄ - I₅|)) :=
                (abs_add_le _ _).trans (add_le_add le_rfl
                  ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))))
            _ ≤ C₂ * (∫ τ in t₀..t, ‖m τ - mStar τ‖) +
                  (2 * ((G.horizon - t₀) / (L : ℝ)) * C₀ + δ₀) := by
                linarith
        calc |∑ i : Fin d, ((∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
                m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
                ∂(α i : Measure (Icc t₀ G.horizon × U))) -
              ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
                mStar p.1.1 i * G.rateMatrix p.1.1 (mStar p.1.1) p.2 i j
                ∂(αStar i : Measure (Icc t₀ G.horizon × U)))|
          _ ≤ ∑ i : Fin d, |(∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
                m p.1.1 i * G.rateMatrix p.1.1 (m p.1.1) p.2 i j
                ∂(α i : Measure (Icc t₀ G.horizon × U))) -
              ∫ p in {p : Icc t₀ G.horizon × U | p.1.1 ≤ t},
                g i j p ∂(αStar i : Measure (Icc t₀ G.horizon × U))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (C₂ * (∫ τ in t₀..t, ‖m τ - mStar τ‖) +
                (2 * ((G.horizon - t₀) / (L : ℝ)) * C₀ + δ₀)) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = ((d : ℝ) * C₂) * (∫ τ in t₀..t, ‖m τ - mStar τ‖) + constDiff := by
              simp [constDiff]; ring
      have hInt_nn : 0 ≤ ∫ τ in t₀..t, ‖m τ - mStar τ‖ :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
      have hC₂_nn : 0 ≤ C₂ := add_nonneg hC₀ Klip.coe_nonneg
      have hnorm_le := euclidean_norm_le_of_coord_le (v := m t - mStar t)
        (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hC₂_nn) hInt_nn) hconstDiff_nn)
        (fun j ↦ by simpa only [PiLp.sub_apply] using hcoord j)
      have heq_int : (d : ℝ) * (((d : ℝ) * C₂) * (∫ τ in t₀..t, ‖m τ - mStar τ‖) + constDiff) =
          C_err + ∫ τ in t₀..t, C_gron * ‖m τ - mStar τ‖ := by
        rw [intervalIntegral.integral_const_mul]
        dsimp only [C_err, C_gron]
        ring
      exact hnorm_le.trans_eq heq_int
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (hm.1.sub hmStar.1).norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ by positivity) hgr x.1 x.2
    have hexp_le : Real.exp (∫ _s in t₀..x.1, C_gron) ≤ E_exp := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right x.2.2 t₀) (by positivity)
    have hCerr_le : C_err ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) * (2 * C₀ * (G.horizon - t₀) + 1) /
        (L : ℝ) := by
      have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have hCerr_eq : C_err =
          ((d : ℝ) * (d : ℝ)) * (2 * C₀ * (G.horizon - t₀) + 1) / (L : ℝ) := by
        dsimp only [C_err, constDiff, δ₀]
        ring
      rw [hCerr_eq]
      have h1 : 0 ≤ 2 * C₀ * (G.horizon - t₀) + 1 := by positivity
      have h2 : (d : ℝ) * (d : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) := by gcongr
      gcongr
    have hbound : ‖m x.1 - mStar x.1‖ ≤ C_num / (L : ℝ) := by
      calc ‖m x.1 - mStar x.1‖
        _ ≤ C_err * Real.exp (∫ _s in t₀..x.1, C_gron) := hgron
        _ ≤ C_err * E_exp := by gcongr
        _ ≤ (((d : ℝ) + 1) * ((d : ℝ) + 1) * (2 * C₀ * (G.horizon - t₀) + 1) / (L : ℝ)) *
              E_exp := by gcongr
        _ = C_num / (L : ℝ) := by dsimp only [C_num]; ring
    have hCL_lt : C_num / (L : ℝ) < ε := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hL_pos)]
      have hL' : C_num < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt
      linarith
    simpa only [dist_eq_norm, MeanFieldGame.controlMeasureFlowMap_apply] using
      hbound.trans_lt hCL_lt

/-- Sequential continuity of `α ↦ G.controlMeasureFlowMap t₀ m₀ α` along convergent sequences in
`𝒰^d`. -/
theorem MeanFieldGame.IsRegular.tendsto_controlMeasureFlowMap [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {αseq : ℕ → Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hαseq : ∀ n i, αseq n i ∈ controlMeasureSet t₀ G.horizon U)
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    (hlim : Tendsto αseq atTop (𝓝 α)) :
    Tendsto (fun n ↦ G.controlMeasureFlowMap t₀ m₀ (αseq n)) atTop
      (𝓝 (G.controlMeasureFlowMap t₀ m₀ α)) :=
  (hG.continuousOn_controlMeasureFlowMap ht₀ hm₀ α hα).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall hαseq))

/-- Uniform continuity on `Icc t₀ G.horizon` of `α ↦ G.controlMeasureValueMap t₀ m₀ α` with
respect to narrow convergence on `𝒰^d`. -/
theorem MeanFieldGame.IsRegular.continuousOn_controlMeasureValueMap [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    ContinuousOn (G.controlMeasureValueMap t₀ m₀)
      {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
        ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U} := by
  let Kset := {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
    ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U}
  intro αStar hαStar
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L_phi, hL_phi⟩ := hG.exists_lipschitzWith_hamiltonian
  let mStar := G.controlMeasureFlow t₀ m₀ αStar
  let φStar := G.controlMeasureValue t₀ m₀ αStar
  have hmStar := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hαStar
  have hφStar := hG.solvesBellmanOn_controlMeasureValue ht₀ hm₀ hαStar
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ t ∈ Icc t₀ G.horizon, ‖φStar t‖ ≤ R := by
    have hbdd := (isCompact_Icc.image_of_continuousOn hφStar.1.1.norm).bddAbove
    obtain ⟨R, hR⟩ := hbdd
    exact ⟨max R 0, fun t ht ↦ (hR (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩
  obtain ⟨L_m, hL_m⟩ := hG.exists_lipschitzOnWith_hamiltonian_measure R
  have hmStarMap_cont := hG.continuousOn_controlMeasureFlowMap ht₀ hm₀ αStar hαStar
  have hterm_comp : ContinuousWithinAt
      (fun α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) ↦
        G.terminalVec (G.controlMeasureFlowMap t₀ m₀ α ⟨G.horizon, ht₀.2, le_rfl⟩))
      Kset αStar := by
    have heval : Continuous (fun f : C(Icc t₀ G.horizon, EuclideanSpace ℝ (Fin d)) ↦
        f ⟨G.horizon, ht₀.2, le_rfl⟩) := ContinuousEval.continuous_eval.comp
      (continuous_id.prodMk continuous_const)
    have hflow_T : ContinuousWithinAt
        (fun α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) ↦
          G.controlMeasureFlowMap t₀ m₀ α ⟨G.horizon, ht₀.2, le_rfl⟩) Kset αStar :=
      heval.continuousAt.comp_continuousWithinAt hmStarMap_cont
    have hmem_T : G.controlMeasureFlowMap t₀ m₀ αStar ⟨G.horizon, ht₀.2, le_rfl⟩ ∈
        Convex.probSimplex (Fin d) :=
      hmStar.2.1 G.horizon ⟨ht₀.2, le_rfl⟩
    have hmaps : MapsTo
        (fun α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) ↦
          G.controlMeasureFlowMap t₀ m₀ α ⟨G.horizon, ht₀.2, le_rfl⟩)
        Kset (Convex.probSimplex (Fin d)) := fun α hα ↦
      (hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα).2.1 G.horizon
        ⟨ht₀.2, le_rfl⟩
    have hterm_cont : ContinuousOn G.terminalVec (Convex.probSimplex (Fin d)) :=
      hG.continuousOn_terminalVec
    have hterm_at : ContinuousWithinAt G.terminalVec (Convex.probSimplex (Fin d))
        (G.controlMeasureFlowMap t₀ m₀ αStar ⟨G.horizon, ht₀.2, le_rfl⟩) :=
      hterm_cont _ hmem_T
    exact hterm_at.comp (f := fun α ↦ G.controlMeasureFlowMap t₀ m₀ α ⟨G.horizon, ht₀.2, le_rfl⟩)
      hflow_T hmaps
  have hE_pos : 0 < Real.exp ((L_phi : ℝ) * (G.horizon - t₀)) := Real.exp_pos _
  let denom : ℝ := (1 + (L_m : ℝ) * (G.horizon - t₀)) *
    Real.exp ((L_phi : ℝ) * (G.horizon - t₀))
  have hdenom_pos : 0 < denom := by
    have hT : 0 ≤ G.horizon - t₀ := sub_nonneg.mpr ht₀.2
    positivity
  let δ : ℝ := ε / (2 * denom)
  have hδ_pos : 0 < δ := by positivity
  have hm_nhds : {α | dist (G.controlMeasureFlowMap t₀ m₀ α)
      (G.controlMeasureFlowMap t₀ m₀ αStar) < δ} ∈ 𝓝[Kset] αStar :=
    (Metric.tendsto_nhds.mp hmStarMap_cont) δ hδ_pos
  have hterm_nhds : {α | dist (G.terminalVec (G.controlMeasureFlowMap t₀ m₀ α
      ⟨G.horizon, ht₀.2, le_rfl⟩))
      (G.terminalVec (G.controlMeasureFlowMap t₀ m₀ αStar ⟨G.horizon, ht₀.2, le_rfl⟩)) < δ} ∈
      𝓝[Kset] αStar :=
    (Metric.tendsto_nhds.mp hterm_comp) δ hδ_pos
  filter_upwards [hm_nhds, hterm_nhds, self_mem_nhdsWithin] with α hm_dist hterm_dist hα_mem
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  let m := G.controlMeasureFlow t₀ m₀ α
  let φ := G.controlMeasureValue t₀ m₀ α
  have hm := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα_mem
  have hφ := hG.solvesBellmanOn_controlMeasureValue ht₀ hm₀ hα_mem
  let C_val : ℝ := δ + (L_m : ℝ) * (G.horizon - t₀) * δ
  have hC_val_nn : 0 ≤ C_val := by
    have hT : 0 ≤ G.horizon - t₀ := sub_nonneg.mpr ht₀.2
    positivity
  have hgr : ∀ t ∈ Icc t₀ G.horizon, ‖φ t - φStar t‖ ≤
      C_val + ∫ τ in t..G.horizon, (L_phi : ℝ) * ‖φ τ - φStar τ‖ := by
    intro t ht
    have hφ_eq : φ t = φ G.horizon + ∫ τ in t..G.horizon, G.hamiltonian τ (m τ) (φ τ) :=
      hφ.1.2 t ht
    have hφStar_eq : φStar t =
        φStar G.horizon + ∫ τ in t..G.horizon, G.hamiltonian τ (mStar τ) (φStar τ) :=
      hφStar.1.2 t ht
    rw [hφ_eq, hφStar_eq]
    have hH_cont := hG.continuousOn_hamiltonian_comp ht₀.1 le_rfl hm.1 hm.2.1 hφ.1.1
    have hHStar_cont := hG.continuousOn_hamiltonian_comp ht₀.1 le_rfl hmStar.1 hmStar.2.1
      hφStar.1.1
    have hH_ii : IntervalIntegrable (fun τ ↦ G.hamiltonian τ (m τ) (φ τ)) volume t G.horizon :=
      (hH_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hHStar_ii : IntervalIntegrable (fun τ ↦ G.hamiltonian τ (mStar τ) (φStar τ)) volume t
        G.horizon :=
      (hHStar_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hterm_norm : ‖φ G.horizon - φStar G.horizon‖ ≤ δ := by
      change ‖G.controlMeasureValue t₀ m₀ α G.horizon -
          G.controlMeasureValue t₀ m₀ αStar G.horizon‖ ≤ δ
      rw [hφ.2, hφStar.2]
      simpa only [dist_eq_norm, MeanFieldGame.controlMeasureFlowMap_apply] using hterm_dist.le
    have hint_diff : ‖(∫ τ in t..G.horizon, G.hamiltonian τ (m τ) (φ τ)) -
        ∫ τ in t..G.horizon, G.hamiltonian τ (mStar τ) (φStar τ)‖ ≤
        (L_m : ℝ) * (G.horizon - t₀) * δ + ∫ τ in t..G.horizon, (L_phi : ℝ) * ‖φ τ - φStar τ‖ := by
      rw [← intervalIntegral.integral_sub hH_ii hHStar_ii]
      have hpt : ∀ τ ∈ Icc t G.horizon,
          ‖G.hamiltonian τ (m τ) (φ τ) - G.hamiltonian τ (mStar τ) (φStar τ)‖ ≤
            (L_m : ℝ) * δ + (L_phi : ℝ) * ‖φ τ - φStar τ‖ := by
        intro τ hτ
        have hτI : τ ∈ Icc t₀ G.horizon := Icc_subset_Icc_left ht.1 hτ
        have hτ0 : τ ∈ Icc 0 G.horizon := ⟨ht₀.1.trans hτI.1, hτI.2⟩
        have h1 := (hL_phi τ hτ0 (m τ) (hm.2.1 τ hτI)).dist_le_mul (φ τ) (φStar τ)
        have h2 := lipschitzOnWith_iff_dist_le_mul.mp
          (hL_m τ hτ0 (φStar τ) (hR τ hτI))
          (m τ) (hm.2.1 τ hτI) (mStar τ) (hmStar.2.1 τ hτI)
        have hm_pt : ‖m τ - mStar τ‖ ≤ δ := by
          have hcm := (ContinuousMap.dist_lt_iff hδ_pos).mp hm_dist ⟨τ, hτI⟩
          simpa only [dist_eq_norm, MeanFieldGame.controlMeasureFlowMap_apply] using hcm.le
        rw [dist_eq_norm, dist_eq_norm] at h1 h2
        calc ‖G.hamiltonian τ (m τ) (φ τ) - G.hamiltonian τ (mStar τ) (φStar τ)‖
          _ = ‖(G.hamiltonian τ (m τ) (φ τ) - G.hamiltonian τ (m τ) (φStar τ)) +
                (G.hamiltonian τ (m τ) (φStar τ) - G.hamiltonian τ (mStar τ) (φStar τ))‖ := by
              congr 1; abel
          _ ≤ ‖G.hamiltonian τ (m τ) (φ τ) - G.hamiltonian τ (m τ) (φStar τ)‖ +
                ‖G.hamiltonian τ (m τ) (φStar τ) - G.hamiltonian τ (mStar τ) (φStar τ)‖ :=
              norm_add_le _ _
          _ ≤ (L_phi : ℝ) * ‖φ τ - φStar τ‖ + (L_m : ℝ) * ‖m τ - mStar τ‖ := add_le_add h1 h2
          _ ≤ (L_phi : ℝ) * ‖φ τ - φStar τ‖ + (L_m : ℝ) * δ := by gcongr
          _ = (L_m : ℝ) * δ + (L_phi : ℝ) * ‖φ τ - φStar τ‖ := add_comm _ _
      have hdom_cont : ContinuousOn
          (fun τ ↦ (L_m : ℝ) * δ + (L_phi : ℝ) * ‖φ τ - φStar τ‖) (Icc t G.horizon) :=
        continuousOn_const.add (continuousOn_const.mul ((hφ.1.1.sub hφStar.1.1).mono
          (Icc_subset_Icc_left ht.1)).norm)
      have hdom_ii : IntervalIntegrable
          (fun τ ↦ (L_m : ℝ) * δ + (L_phi : ℝ) * ‖φ τ - φStar τ‖) volume t G.horizon :=
        hdom_cont.intervalIntegrable_of_Icc ht.2
      calc ‖∫ τ in t..G.horizon,
              (G.hamiltonian τ (m τ) (φ τ) - G.hamiltonian τ (mStar τ) (φStar τ))‖
        _ ≤ ∫ τ in t..G.horizon,
              ‖G.hamiltonian τ (m τ) (φ τ) - G.hamiltonian τ (mStar τ) (φStar τ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.2
        _ ≤ ∫ τ in t..G.horizon, ((L_m : ℝ) * δ + (L_phi : ℝ) * ‖φ τ - φStar τ‖) :=
            intervalIntegral.integral_mono_on ht.2 (hH_ii.sub hHStar_ii).norm hdom_ii hpt
        _ = (∫ _τ in t..G.horizon, (L_m : ℝ) * δ) +
              ∫ τ in t..G.horizon, (L_phi : ℝ) * ‖φ τ - φStar τ‖ :=
            intervalIntegral.integral_add intervalIntegrable_const
              ((continuousOn_const.mul ((hφ.1.1.sub hφStar.1.1).mono
                (Icc_subset_Icc_left ht.1)).norm).intervalIntegrable_of_Icc ht.2)
        _ ≤ (L_m : ℝ) * (G.horizon - t₀) * δ +
              ∫ τ in t..G.horizon, (L_phi : ℝ) * ‖φ τ - φStar τ‖ := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hsub_le : G.horizon - t ≤ G.horizon - t₀ := sub_le_sub_left ht.1 G.horizon
            have hmul_le :
                (G.horizon - t) * ((L_m : ℝ) * δ) ≤ (L_m : ℝ) * (G.horizon - t₀) * δ := by
              calc (G.horizon - t) * ((L_m : ℝ) * δ)
                _ ≤ (G.horizon - t₀) * ((L_m : ℝ) * δ) :=
                    mul_le_mul_of_nonneg_right hsub_le (mul_nonneg L_m.coe_nonneg hδ_pos.le)
                _ = (L_m : ℝ) * (G.horizon - t₀) * δ := by ring
            exact add_le_add hmul_le le_rfl
    calc ‖(φ G.horizon + ∫ τ in t..G.horizon, G.hamiltonian τ (m τ) (φ τ)) -
          (φStar G.horizon + ∫ τ in t..G.horizon, G.hamiltonian τ (mStar τ) (φStar τ))‖
      _ = ‖(φ G.horizon - φStar G.horizon) +
            ((∫ τ in t..G.horizon, G.hamiltonian τ (m τ) (φ τ)) -
              ∫ τ in t..G.horizon, G.hamiltonian τ (mStar τ) (φStar τ))‖ := by
          congr 1; abel
      _ ≤ ‖φ G.horizon - φStar G.horizon‖ +
            ‖(∫ τ in t..G.horizon, G.hamiltonian τ (m τ) (φ τ)) -
              ∫ τ in t..G.horizon, G.hamiltonian τ (mStar τ) (φStar τ)‖ := norm_add_le _ _
      _ ≤ δ + ((L_m : ℝ) * (G.horizon - t₀) * δ +
            ∫ τ in t..G.horizon, (L_phi : ℝ) * ‖φ τ - φStar τ‖) := add_le_add hterm_norm hint_diff
      _ = C_val + ∫ τ in t..G.horizon, (L_phi : ℝ) * ‖φ τ - φStar τ‖ := by
          dsimp only [C_val]; ring
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
    (hφ.1.1.sub hφStar.1.1).norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ L_phi.coe_nonneg) hgr x.1 x.2
  have hexp_le : Real.exp (∫ _s in x.1..G.horizon, (L_phi : ℝ)) ≤
      Real.exp ((L_phi : ℝ) * (G.horizon - t₀)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left x.2.1 G.horizon) L_phi.coe_nonneg
  have hbound : ‖φ x.1 - φStar x.1‖ ≤ denom * δ := by
    calc ‖φ x.1 - φStar x.1‖
      _ ≤ C_val * Real.exp (∫ _s in x.1..G.horizon, (L_phi : ℝ)) := hgron
      _ ≤ C_val * Real.exp ((L_phi : ℝ) * (G.horizon - t₀)) := by gcongr
      _ = denom * δ := by dsimp only [denom, C_val]; ring
  have hdenom_δ : denom * δ = ε / 2 := by
    dsimp only [δ]
    field_simp
  have hlt : denom * δ < ε := by linarith
  simpa only [dist_eq_norm, MeanFieldGame.controlMeasureValueMap_apply] using hbound.trans_lt hlt

/-- Sequential continuity of `α ↦ G.controlMeasureValueMap t₀ m₀ α` along convergent sequences in
`𝒰^d`. -/
theorem MeanFieldGame.IsRegular.tendsto_controlMeasureValueMap [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {αseq : ℕ → Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hαseq : ∀ n i, αseq n i ∈ controlMeasureSet t₀ G.horizon U)
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    (hlim : Tendsto αseq atTop (𝓝 α)) :
    Tendsto (fun n ↦ G.controlMeasureValueMap t₀ m₀ (αseq n)) atTop
      (𝓝 (G.controlMeasureValueMap t₀ m₀ α)) :=
  (hG.continuousOn_controlMeasureValueMap ht₀ hm₀ α hα).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall hαseq))

end ContinuityOfTrajectories

/-! ### 2. Upper hemicontinuity and closed graph of the best-response correspondence -/

section UpperHemicontinuity

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

omit [MeasurableSpace U] [BorelSpace U] in
private lemma tendsto_hamiltonianPre_and_coord {G : MeanFieldGame d U} (hG : G.IsRegular)
    {tseq : ℕ → Icc (0 : ℝ) G.horizon} {t : Icc (0 : ℝ) G.horizon}
    {mseq : ℕ → ↥(Convex.probSimplex (Fin d))} {m : ↥(Convex.probSimplex (Fin d))}
    {φseq : ℕ → EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d)}
    {useq : ℕ → U} {u : U}
    (ht : Tendsto tseq atTop (𝓝 t)) (hm : Tendsto mseq atTop (𝓝 m))
    (hφ : Tendsto φseq atTop (𝓝 φ)) (hu : Tendsto useq atTop (𝓝 u)) (i : Fin d) :
    Tendsto (fun n ↦ G.hamiltonianPre (tseq n).1 (mseq n).1 (φseq n) i (useq n)) atTop
      (𝓝 (G.hamiltonianPre t.1 m.1 φ i u)) ∧
    Tendsto (fun n ↦ G.hamiltonianCoord (tseq n).1 (mseq n).1 (φseq n) i) atTop
      (𝓝 (G.hamiltonianCoord t.1 m.1 φ i)) := by
  refine ⟨?_, ?_⟩
  · exact (hG.continuous_hamiltonianPre_joint i).continuousAt.tendsto.comp
      (ht.prodMk_nhds (hm.prodMk_nhds (hφ.prodMk_nhds hu)))
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hG.continuous_hamiltonian).continuousAt
      |>.tendsto.comp (ht.prodMk_nhds (hm.prodMk_nhds hφ))

/-- Sequential closedness of the optimal control graph `𝒦_i[α]`: if `α_n → α` in `𝒰^d` and
`p_n ∈ 𝒦_i[α_n]` with `p_n → p`, then `p ∈ 𝒦_i[α]`. -/
theorem MeanFieldGame.IsRegular.mem_optimalControlGraph_of_tendsto [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {αseq : ℕ → Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hαseq : ∀ n i, αseq n i ∈ controlMeasureSet t₀ G.horizon U)
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    (hα_lim : Tendsto αseq atTop (𝓝 α))
    {i : Fin d} {pseq : ℕ → Icc t₀ G.horizon × U} {p : Icc t₀ G.horizon × U}
    (hp_mem : ∀ n, pseq n ∈ G.optimalControlGraph t₀ m₀ (αseq n) i)
    (hp_lim : Tendsto pseq atTop (𝓝 p)) :
    p ∈ G.optimalControlGraph t₀ m₀ α i := by
  have hm_lim := hG.tendsto_controlMeasureFlowMap ht₀ hm₀ hαseq hα hα_lim
  have hφ_lim := hG.tendsto_controlMeasureValueMap ht₀ hm₀ hαseq hα hα_lim
  have hm_pt : Tendsto (fun n ↦ G.controlMeasureFlow t₀ m₀ (αseq n) (pseq n).1.1) atTop
      (𝓝 (G.controlMeasureFlow t₀ m₀ α p.1.1)) := by
    have heval := ContinuousEval.continuous_eval.tendsto
      (G.controlMeasureFlowMap t₀ m₀ α, p.1)
    exact heval.comp (hm_lim.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp hp_lim))
  have hφ_pt : Tendsto (fun n ↦ G.controlMeasureValue t₀ m₀ (αseq n) (pseq n).1.1) atTop
      (𝓝 (G.controlMeasureValue t₀ m₀ α p.1.1)) := by
    have heval := ContinuousEval.continuous_eval.tendsto
      (G.controlMeasureValueMap t₀ m₀ α, p.1)
    exact heval.comp (hφ_lim.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp hp_lim))
  have ht_pt : Tendsto (fun n ↦ (⟨(pseq n).1.1, ⟨ht₀.1.trans (pseq n).1.2.1, (pseq n).1.2.2⟩⟩ :
      Icc (0 : ℝ) G.horizon)) atTop
      (𝓝 (⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩ : Icc (0 : ℝ) G.horizon)) :=
    tendsto_subtype_rng.mpr
      ((continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hp_lim)
  have hm_simp_pt : Tendsto (fun n ↦ (⟨G.controlMeasureFlow t₀ m₀ (αseq n) (pseq n).1.1,
      (hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ (hαseq n)).2.1
        (pseq n).1.1 (pseq n).1.2⟩ : ↥(Convex.probSimplex (Fin d)))) atTop
      (𝓝 (⟨G.controlMeasureFlow t₀ m₀ α p.1.1,
        (hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα).2.1
          p.1.1 p.1.2⟩ : ↥(Convex.probSimplex (Fin d)))) :=
    tendsto_subtype_rng.mpr hm_pt
  have hu_pt : Tendsto (fun n ↦ (pseq n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hp_lim
  obtain ⟨hpre_lim, hH_lim⟩ :=
    tendsto_hamiltonianPre_and_coord hG ht_pt hm_simp_pt hφ_pt hu_pt i
  rw [G.mem_optimalControlGraph_iff]
  exact tendsto_nhds_unique hpre_lim (hH_lim.congr fun n ↦ (hp_mem n).symm)

private lemma support_subset_of_tendsto [Nonempty U] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon) {m₀ : EuclideanSpace ℝ (Fin d)}
    (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {αseq : ℕ → Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hαseq : ∀ n i, αseq n i ∈ controlMeasureSet t₀ G.horizon U)
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    (hα_lim : Tendsto αseq atTop (𝓝 α))
    {βseq : ℕ → Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    {β : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hβ_mem : ∀ n, βseq n ∈ G.controlMeasureBestResponse t₀ m₀ (αseq n))
    (hβ_lim : Tendsto βseq atTop (𝓝 β)) (i : Fin d) :
    (β i : Measure (Icc t₀ G.horizon × U)).support ⊆ G.optimalControlGraph t₀ m₀ α i := by
  let gap_n (n : ℕ) : C(Icc t₀ G.horizon × U, ℝ) :=
    ⟨fun p ↦ G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ (αseq n) p.1.1)
        (G.controlMeasureValue t₀ m₀ (αseq n) p.1.1) i -
      G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ (αseq n) p.1.1)
        (G.controlMeasureValue t₀ m₀ (αseq n) p.1.1) i p.2,
      hG.continuous_hamiltonianGap ht₀ hm₀ (hαseq n) i⟩
  let gap : C(Icc t₀ G.horizon × U, ℝ) :=
    ⟨fun p ↦ G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
        (G.controlMeasureValue t₀ m₀ α p.1.1) i -
      G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
        (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2,
      hG.continuous_hamiltonianGap ht₀ hm₀ hα i⟩
  have hm_lim := hG.tendsto_controlMeasureFlowMap ht₀ hm₀ hαseq hα hα_lim
  have hφ_lim := hG.tendsto_controlMeasureValueMap ht₀ hm₀ hαseq hα hα_lim
  have hgap_unif : Tendsto gap_n atTop (𝓝 gap) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hφ_bdd : ∃ R : ℝ, ∀ᶠ n in atTop, ∀ x : Icc t₀ G.horizon,
        ‖G.controlMeasureValue t₀ m₀ (αseq n) x.1‖ ≤ R := by
      have hstar_bdd : ∃ R₀ : ℝ, ∀ x : Icc t₀ G.horizon,
          ‖G.controlMeasureValue t₀ m₀ α x.1‖ ≤ R₀ := by
        obtain ⟨R₀, hR₀⟩ := (isCompact_univ.image_of_continuousOn
          ((G.controlMeasureValueMap t₀ m₀ α).continuous.norm.continuousOn)).bddAbove
        exact ⟨R₀, fun x ↦ hR₀ (mem_image_of_mem _ (mem_univ x))⟩
      obtain ⟨R₀, hR₀⟩ := hstar_bdd
      refine ⟨R₀ + 1, ?_⟩
      filter_upwards [(Metric.tendsto_nhds.mp hφ_lim) 1 one_pos] with n hn x
      have hdist := (ContinuousMap.dist_lt_iff one_pos).mp hn x
      rw [dist_eq_norm, MeanFieldGame.controlMeasureValueMap_apply,
        MeanFieldGame.controlMeasureValueMap_apply] at hdist
      calc ‖G.controlMeasureValue t₀ m₀ (αseq n) x.1‖
        _ = ‖(G.controlMeasureValue t₀ m₀ (αseq n) x.1 - G.controlMeasureValue t₀ m₀ α x.1) +
              G.controlMeasureValue t₀ m₀ α x.1‖ := by congr 1; abel
        _ ≤ ‖G.controlMeasureValue t₀ m₀ (αseq n) x.1 - G.controlMeasureValue t₀ m₀ α x.1‖ +
              ‖G.controlMeasureValue t₀ m₀ α x.1‖ := norm_add_le _ _
        _ ≤ 1 + R₀ := add_le_add hdist.le (hR₀ x)
        _ = R₀ + 1 := add_comm _ _
    obtain ⟨R_phi, hR_phi⟩ := hφ_bdd
    obtain ⟨R₀_star, hR₀_star⟩ := (isCompact_univ.image_of_continuousOn
      ((G.controlMeasureValueMap t₀ m₀ α).continuous.norm.continuousOn)).bddAbove
    let R : ℝ := max R_phi (max R₀_star 0)
    have hR_star : ∀ x : Icc t₀ G.horizon, ‖G.controlMeasureValue t₀ m₀ α x.1‖ ≤ R := fun x ↦
      (hR₀_star (mem_image_of_mem _ (mem_univ x))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    let D_cpt : Set (Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × U) :=
      Set.univ ×ˢ Set.univ ×ˢ Metric.closedBall 0 R ×ˢ Set.univ
    have hD_cpt : IsCompact D_cpt := by
      have : CompactSpace ↥(Convex.probSimplex (Fin d)) :=
        isCompact_iff_compactSpace.mp (Convex.isCompact_probSimplex (Fin d))
      exact isCompact_univ.prod
        (isCompact_univ.prod ((isCompact_closedBall 0 R).prod isCompact_univ))
    let F_gap : (Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × U) → ℝ := fun q ↦
      G.hamiltonianCoord q.1.1 q.2.1.1 q.2.2.1 i -
        G.hamiltonianPre q.1.1 q.2.1.1 q.2.2.1 i q.2.2.2
    have hF_cont : Continuous F_gap := by
      have htriple : Continuous (fun q : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
          EuclideanSpace ℝ (Fin d) × U ↦ (q.1, q.2.1, q.2.2.1)) :=
        continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hG.continuous_hamiltonian).comp
        htriple).sub (hG.continuous_hamiltonianPre_joint i)
    have hF_uc : UniformContinuousOn F_gap D_cpt :=
      hD_cpt.uniformContinuousOn_of_continuous hF_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hF_uc
    obtain ⟨η, hη_pos, hη⟩ := hF_uc ε hε
    have hm_ev := (Metric.tendsto_nhds.mp hm_lim) η hη_pos
    have hφ_ev := (Metric.tendsto_nhds.mp hφ_lim) η hη_pos
    filter_upwards [hm_ev, hφ_ev, hR_phi] with n hm_n hφ_n hR_n
    rw [ContinuousMap.dist_lt_iff hε]
    intro p
    let qn : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × U :=
      (⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩,
        ⟨G.controlMeasureFlow t₀ m₀ (αseq n) p.1.1,
          (hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ (hαseq n)).2.1
            p.1.1 p.1.2⟩,
        G.controlMeasureValue t₀ m₀ (αseq n) p.1.1, p.2)
    let q : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) × U :=
      (⟨p.1.1, ⟨ht₀.1.trans p.1.2.1, p.1.2.2⟩⟩,
        ⟨G.controlMeasureFlow t₀ m₀ α p.1.1,
          (hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα).2.1
            p.1.1 p.1.2⟩,
        G.controlMeasureValue t₀ m₀ α p.1.1, p.2)
    have hqn_mem : qn ∈ D_cpt := ⟨mem_univ _, mem_univ _,
      mem_closedBall_zero_iff.mpr ((hR_n p.1).trans (le_max_left _ _)), mem_univ _⟩
    have hq_mem : q ∈ D_cpt := ⟨mem_univ _, mem_univ _,
      mem_closedBall_zero_iff.mpr (hR_star p.1), mem_univ _⟩
    have hdist_q : dist qn q < η := by
      have hm_d : dist (qn.2.1 : ↥(Convex.probSimplex (Fin d))) q.2.1 < η := by
        change dist (G.controlMeasureFlow t₀ m₀ (αseq n) p.1.1)
          (G.controlMeasureFlow t₀ m₀ α p.1.1) < η
        exact (ContinuousMap.dist_lt_iff hη_pos).mp hm_n p.1
      have hφ_d : dist qn.2.2.1 q.2.2.1 < η :=
        (ContinuousMap.dist_lt_iff hη_pos).mp hφ_n p.1
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      simp only [qn, q, dist_self, max_lt_iff]
      exact ⟨hη_pos, hm_d, hφ_d, hη_pos⟩
    exact hη qn hqn_mem q hq_mem hdist_q
  have hint_seq_zero (n : ℕ) :
      ∫ p : Icc t₀ G.horizon × U, gap_n n p ∂(βseq n i : Measure (Icc t₀ G.horizon × U)) = 0 :=
    (hG.support_subset_optimalControlGraph_iff_integral_eq_zero ht₀ hm₀ (hαseq n)
      (βseq n i) i).mp ((hβ_mem n).2 i)
  have hint_lim : Tendsto (fun n ↦ ∫ p, gap_n n p ∂(βseq n i : Measure (Icc t₀ G.horizon × U)))
      atTop (𝓝 (∫ p, gap p ∂(β i : Measure (Icc t₀ G.horizon × U)))) := by
    have hβi_lim : Tendsto (fun n ↦ βseq n i) atTop (𝓝 (β i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hβ_lim
    have hβ_int : Tendsto (fun n ↦ ∫ p, gap p ∂(βseq n i : Measure (Icc t₀ G.horizon × U)))
        atTop (𝓝 (∫ p, gap p ∂(β i : Measure (Icc t₀ G.horizon × U)))) :=
      (FiniteMeasure.continuous_integral_continuousMap gap).continuousAt.tendsto.comp hβi_lim
    have hdiff_zero : Tendsto (fun n ↦
        (∫ p, gap_n n p ∂(βseq n i : Measure (Icc t₀ G.horizon × U))) -
          ∫ p, gap p ∂(βseq n i : Measure (Icc t₀ G.horizon × U))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let M_mass : ℝ := (G.horizon - t₀) + 1
      have hM_pos : 0 < M_mass := by
        have := sub_nonneg.mpr ht₀.2
        positivity
      let δ : ℝ := ε / M_mass
      have hδ_pos : 0 < δ := div_pos hε hM_pos
      filter_upwards [(Metric.tendsto_nhds.mp hgap_unif) δ hδ_pos] with n hn
      rw [Real.dist_eq, sub_zero]
      have hgn_int : Integrable (gap_n n) (βseq n i : Measure (Icc t₀ G.horizon × U)) :=
        (gap_n n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg_int : Integrable gap (βseq n i : Measure (Icc t₀ G.horizon × U)) :=
        gap.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmass_eq :
          (βseq n i : Measure (Icc t₀ G.horizon × U)).real Set.univ = G.horizon - t₀ := by
        rw [Measure.real_def, measure_univ_of_mem_controlMeasureSet ((hβ_mem n).1 i),
          ENNReal.toReal_ofReal (sub_nonneg.mpr ht₀.2)]
      have hbound : |(∫ p, gap_n n p ∂(βseq n i : Measure _)) -
            ∫ p, gap p ∂(βseq n i : Measure _)| ≤
          δ * (βseq n i : Measure (Icc t₀ G.horizon × U)).real Set.univ := by
        rw [← integral_sub hgn_int hg_int, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun p ↦ ?_)
        exact ((ContinuousMap.dist_lt_iff hδ_pos).mp hn p).le
      rw [hmass_eq] at hbound
      calc |(∫ p, gap_n n p ∂(βseq n i : Measure _)) - ∫ p, gap p ∂(βseq n i : Measure _)|
        _ ≤ δ * (G.horizon - t₀) := hbound
        _ < δ * M_mass := by gcongr; linarith
        _ = ε := by dsimp only [δ]; field_simp
    have hadd := hdiff_zero.add hβ_int
    rw [zero_add] at hadd
    exact hadd.congr fun n ↦ sub_add_cancel _ _
  have hint_zero : ∫ p : Icc t₀ G.horizon × U, gap p
      ∂(β i : Measure (Icc t₀ G.horizon × U)) = 0 :=
    tendsto_nhds_unique hint_lim (tendsto_const_nhds.congr fun n ↦ (hint_seq_zero n).symm)
  exact (hG.support_subset_optimalControlGraph_iff_integral_eq_zero ht₀ hm₀ hα (β i) i).mpr
    hint_zero

/-- Sequential closed-graph property of `G.controlMeasureBestResponse t₀ m₀` on `𝒰^d`. -/
theorem MeanFieldGame.IsRegular.mem_controlMeasureBestResponse_of_tendsto [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {αseq βseq : ℕ → Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    {α β : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hαseq : ∀ n i, αseq n i ∈ controlMeasureSet t₀ G.horizon U)
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U)
    (hβ : ∀ i, β i ∈ controlMeasureSet t₀ G.horizon U)
    (hβ_mem : ∀ n, βseq n ∈ G.controlMeasureBestResponse t₀ m₀ (αseq n))
    (hα_lim : Tendsto αseq atTop (𝓝 α))
    (hβ_lim : Tendsto βseq atTop (𝓝 β)) :
    β ∈ G.controlMeasureBestResponse t₀ m₀ α :=
  ⟨hβ, fun i ↦ support_subset_of_tendsto hG ht₀ hm₀ hαseq hα hα_lim hβ_mem hβ_lim i⟩

/-- Closed-graph property of `G.controlMeasureBestResponse t₀ m₀` on `𝒰^d`. -/
theorem MeanFieldGame.IsRegular.hasClosedGraphOn_controlMeasureBestResponse [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    HasClosedGraphOn
      {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
        ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U}
      (G.controlMeasureBestResponse t₀ m₀) := by
  let Kset := {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
    ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U}
  rw [hasClosedGraphOn_iff]
  change IsClosed (correspondenceSubspaceGraph Kset (G.controlMeasureBestResponse t₀ m₀))
  have : FirstCountableTopology (Kset × Kset) := inferInstance
  rw [← isSeqClosed_iff_isClosed]
  intro pseq p hp_mem hp_lim
  let αseq : ℕ → Fin d → FiniteMeasure (Icc t₀ G.horizon × U) := fun n ↦ (pseq n).1.1
  let βseq : ℕ → Fin d → FiniteMeasure (Icc t₀ G.horizon × U) := fun n ↦ (pseq n).2.1
  have hα_lim : Tendsto αseq atTop (𝓝 p.1.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hp_lim)
  have hβ_lim : Tendsto βseq atTop (𝓝 p.2.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hp_lim)
  exact hG.mem_controlMeasureBestResponse_of_tendsto ht₀ hm₀ (fun n ↦ (pseq n).1.2) p.1.2 p.2.2
    hp_mem hα_lim hβ_lim

/-- Closedness of each value `G.controlMeasureBestResponse t₀ m₀ α` in
`Fin d → FiniteMeasure (Icc t₀ G.horizon × U)`. -/
theorem MeanFieldGame.IsRegular.isClosed_controlMeasureBestResponse [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U) :
    IsClosed (G.controlMeasureBestResponse t₀ m₀ α) := by
  let Kset := {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
    ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U}
  have hsub : G.controlMeasureBestResponse t₀ m₀ α ⊆ Kset := fun _ h ↦ h.1
  have hcl := (hG.hasClosedGraphOn_controlMeasureBestResponse ht₀ hm₀).isClosed_apply
    (isClosed_pi_controlMeasureSet d t₀ G.horizon) (fun _ _ _ h ↦ h.1) hα
  simpa only [Set.inter_eq_left.mpr hsub] using hcl

/-- Upper hemicontinuity of `G.controlMeasureBestResponse t₀ m₀` on `𝒰^d`. -/
theorem MeanFieldGame.IsRegular.upperHemicontinuousOn_controlMeasureBestResponse [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    UpperHemicontinuousOn (G.controlMeasureBestResponse t₀ m₀)
      {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U) |
        ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U} :=
  (hG.hasClosedGraphOn_controlMeasureBestResponse ht₀ hm₀).upperHemicontinuousOn
    (isCompact_pi_controlMeasureSet d t₀ G.horizon) (fun _ _ _ hβ ↦ hβ.1)

/-- Nonemptiness of `G.controlMeasureBestResponse t₀ m₀ α` for every `α ∈ 𝒰^d`, proved by
measurable selection of a pointwise maximizer `u_i^*(t) ∈ Ξ_i(t, m[t, α], φ[t, α])`. -/
theorem MeanFieldGame.IsRegular.controlMeasureBestResponse_nonempty [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {α : Fin d → FiniteMeasure (Icc t₀ G.horizon × U)}
    (hα : ∀ i, α i ∈ controlMeasureSet t₀ G.horizon U) :
    (G.controlMeasureBestResponse t₀ m₀ α).Nonempty := by
  have hm := hG.solvesControlMeasureKolmogorovOn_controlMeasureFlow ht₀ hm₀ hα
  have hsel : ∀ i : Fin d, ∃ u : Icc t₀ G.horizon → U, Measurable u ∧
      ∀ x : Icc t₀ G.horizon, u x ∈ G.hamiltonianArgmax x.1 (G.controlMeasureFlow t₀ m₀ α x.1)
        (G.controlMeasureValue t₀ m₀ α x.1) i := by
    intro i
    let F : Icc t₀ G.horizon → U → ℝ := fun x u ↦
      G.hamiltonianCoord x.1 (G.controlMeasureFlow t₀ m₀ α x.1)
        (G.controlMeasureValue t₀ m₀ α x.1) i -
      G.hamiltonianPre x.1 (G.controlMeasureFlow t₀ m₀ α x.1)
        (G.controlMeasureValue t₀ m₀ α x.1) i u
    have hF_cont : Continuous (Function.uncurry F) := hG.continuous_hamiltonianGap ht₀ hm₀ hα i
    have hF_min : ∀ x : Icc t₀ G.horizon, ∃ u : U, IsMinOn (F x) univ u := by
      intro x
      obtain ⟨u, hu⟩ := hG.hamiltonianArgmax_nonempty ⟨ht₀.1.trans x.2.1, x.2.2⟩
        (hm.2.1 x.1 x.2) (G.controlMeasureValue t₀ m₀ α x.1) i
      refine ⟨u, isMinOn_univ_iff.mpr fun v ↦ ?_⟩
      have h0 : F x u = 0 := sub_eq_zero.mpr hu.symm
      have hv : 0 ≤ F x v := sub_nonneg.mpr
        (hG.hamiltonianPre_le_hamiltonianCoord ⟨ht₀.1.trans x.2.1, x.2.2⟩
          (hm.2.1 x.1 x.2) _ i v)
      linarith
    obtain ⟨u, hu_meas, hu_min⟩ := hF_cont.exists_measurable_isMinOn hF_min
    refine ⟨u, hu_meas, fun x ↦ ?_⟩
    obtain ⟨uStar, huStar⟩ := hG.hamiltonianArgmax_nonempty ⟨ht₀.1.trans x.2.1, x.2.2⟩
      (hm.2.1 x.1 x.2) (G.controlMeasureValue t₀ m₀ α x.1) i
    have hle : F x (u x) ≤ F x uStar := (isMinOn_univ_iff.mp (hu_min x)) uStar
    have h0 : F x uStar = 0 := sub_eq_zero.mpr huStar.symm
    have hnn : 0 ≤ F x (u x) := sub_nonneg.mpr
      (hG.hamiltonianPre_le_hamiltonianCoord ⟨ht₀.1.trans x.2.1, x.2.2⟩
        (hm.2.1 x.1 x.2) _ i (u x))
    exact (sub_eq_zero.mp (le_antisymm (hle.trans_eq h0) hnn)).symm
  choose u hu_meas hu_max using hsel
  let ν : ℝ → Fin d → ProbabilityMeasure U := fun t i ↦
    if ht : t ∈ Icc t₀ G.horizon then
      MeasureTheory.diracProba (u i ⟨t, ht⟩)
    else
      MeasureTheory.diracProba (Classical.arbitrary U)
  have hν : IsRelaxedStrategyOn t₀ G.horizon ν := by
    rw [isRelaxedStrategyOn_iff_measurable]
    intro i
    have heq : (fun x : Icc t₀ G.horizon ↦ ν x.1 i) =
        fun x : Icc t₀ G.horizon ↦ MeasureTheory.diracProba (u i x) := by
      ext x : 1
      exact dite_eq_left x.2
    rw [heq]
    have : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
    exact MeasureTheory.continuous_diracProba.measurable.comp (hu_meas i)
  refine ⟨hν.controlMeasure, hν.controlMeasure_mem, ?_⟩
  rw [← hG.isOptimalRelaxedControl_iff_forall_support_subset ht₀ hm₀ hα hν,
    G.isOptimalRelaxedControl_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht i
  have hν_eq : ν t i = MeasureTheory.diracProba (u i ⟨t, ht⟩) := dite_eq_left ht
  have hq (j : Fin d) :
      G.relaxedRateMatrix t (G.controlMeasureFlow t₀ m₀ α t) (ν t) i j =
        G.rateMatrix t (G.controlMeasureFlow t₀ m₀ α t) (u i ⟨t, ht⟩) i j := by
    change ∫ x, G.rateMatrix t _ x i j ∂(ν t i : Measure U) = _
    rw [hν_eq]
    exact integral_dirac _ (u i ⟨t, ht⟩)
  have hg : G.relaxedRunningPayoff t (G.controlMeasureFlow t₀ m₀ α t) (ν t) i =
      G.runningPayoff t i (G.controlMeasureFlow t₀ m₀ α t) (u i ⟨t, ht⟩) := by
    change ∫ x, G.runningPayoff t i _ x ∂(ν t i : Measure U) = _
    rw [hν_eq]
    exact integral_dirac _ (u i ⟨t, ht⟩)
  simp_rw [hq, hg]
  exact hu_max i ⟨t, ht⟩

end UpperHemicontinuity

/-! ### 3. Convexity, weak-* embedding, Fan–Glicksberg, and Theorem 1 -/

section ExistenceTheorem

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

private noncomputable def controlMeasureToWeakDual {t₀ r : ℝ}
    (α : FiniteMeasure (Icc t₀ r × U)) : WeakDual ℝ ((Icc t₀ r × U) →ᵇ ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : (Icc t₀ r × U) →ᵇ ℝ ↦ ∫ p, f p ∂(α : Measure (Icc t₀ r × U))
      map_add' := fun f g ↦ integral_add
        (BoundedContinuousFunction.integrable (α : Measure (Icc t₀ r × U)) f)
        (BoundedContinuousFunction.integrable (α : Measure (Icc t₀ r × U)) g)
      map_smul' := fun c f ↦ by simp [integral_const_mul] }
    (α.mass : ℝ) fun f ↦ by
      have hbound : ‖∫ p, f p ∂(α : Measure (Icc t₀ r × U))‖ ≤
          ‖f‖ * (α : Measure (Icc t₀ r × U)).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun p ↦ BoundedContinuousFunction.norm_coe_le_norm f p)
      have hmass : (α : Measure (Icc t₀ r × U)).real Set.univ = (α.mass : ℝ) := by
        rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
      rw [hmass, mul_comm] at hbound
      exact hbound

private lemma continuous_controlMeasureToWeakDual (t₀ r : ℝ) :
    Continuous (controlMeasureToWeakDual (U := U) (t₀ := t₀) (r := r)) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    FiniteMeasure.continuous_integral_boundedContinuousFunction f

private lemma injective_controlMeasureToWeakDual (t₀ r : ℝ) :
    Function.Injective (controlMeasureToWeakDual (U := U) (t₀ := t₀) (r := r)) := by
  intro α β h
  exact FiniteMeasure.ext_of_forall_integral_eq fun f ↦ DFunLike.congr_fun h f

private noncomputable def piControlMeasureToWeakDual (d : ℕ) (t₀ r : ℝ) :
    (Fin d → FiniteMeasure (Icc t₀ r × U)) →
      (Fin d → WeakDual ℝ ((Icc t₀ r × U) →ᵇ ℝ)) :=
  fun α i ↦ controlMeasureToWeakDual (α i)

private lemma continuous_piControlMeasureToWeakDual (d : ℕ) (t₀ r : ℝ) :
    Continuous (piControlMeasureToWeakDual (U := U) d t₀ r) :=
  continuous_pi fun i ↦
    (continuous_controlMeasureToWeakDual t₀ r).comp (continuous_apply i)

private lemma injective_piControlMeasureToWeakDual (d : ℕ) (t₀ r : ℝ) :
    Function.Injective (piControlMeasureToWeakDual (U := U) d t₀ r) := by
  intro α β h
  ext1 i
  exact injective_controlMeasureToWeakDual t₀ r (congrFun h i)

private lemma convex_piControlMeasure_of_convex_measure {t₀ r : ℝ}
    {S : Set (Fin d → FiniteMeasure (Icc t₀ r × U))}
    (hS : ∀ α ∈ S, ∀ β ∈ S, ∀ a b : ℝ≥0, a + b = 1 →
      ∃ γ ∈ S, ∀ i : Fin d, (γ i : Measure (Icc t₀ r × U)) =
        a • (α i : Measure (Icc t₀ r × U)) + b • (β i : Measure (Icc t₀ r × U))) :
    Convex ℝ (piControlMeasureToWeakDual (U := U) d t₀ r '' S) := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  obtain ⟨γ, hγS, hγ_eq⟩ := hS α hα β hβ a' b' hab'
  refine ⟨γ, hγS, ?_⟩
  ext1 i
  refine DFunLike.ext _ _ fun f ↦ ?_
  change (∫ p, f p ∂(γ i : Measure (Icc t₀ r × U))) =
    a * (∫ p, f p ∂(α i : Measure (Icc t₀ r × U))) +
      b * (∫ p, f p ∂(β i : Measure (Icc t₀ r × U)))
  rw [hγ_eq i]
  have hint₁ : Integrable f (a' • (α i : Measure (Icc t₀ r × U))) :=
    (BoundedContinuousFunction.integrable (α i : Measure _) f).smul_measure ENNReal.coe_ne_top
  have hint₂ : Integrable f (b' • (β i : Measure (Icc t₀ r × U))) :=
    (BoundedContinuousFunction.integrable (β i : Measure _) f).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma smul_add_smul_mem_controlMeasureSet {t₀ r : ℝ}
    {α₁ α₂ : FiniteMeasure (Icc t₀ r × U)}
    (hα₁ : α₁ ∈ controlMeasureSet t₀ r U) (hα₂ : α₂ ∈ controlMeasureSet t₀ r U)
    {a b : ℝ≥0} (hab : a + b = 1) :
    ∃ γ : FiniteMeasure (Icc t₀ r × U),
      γ ∈ controlMeasureSet t₀ r U ∧
      (γ : Measure (Icc t₀ r × U)) =
        a • (α₁ : Measure (Icc t₀ r × U)) + b • (α₂ : Measure (Icc t₀ r × U)) := by
  let μ : Measure (Icc t₀ r × U) :=
    a • (α₁ : Measure (Icc t₀ r × U)) + b • (α₂ : Measure (Icc t₀ r × U))
  have hfin : IsFiniteMeasure μ := by infer_instance
  let γ : FiniteMeasure (Icc t₀ r × U) := ⟨μ, hfin⟩
  refine ⟨γ, ?_, rfl⟩
  rw [mem_controlMeasureSet_iff]
  change μ.fst = Measure.comap Subtype.val volume
  ext s hs
  rw [Measure.fst_apply hs, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ← Measure.fst_apply hs, ← Measure.fst_apply hs,
    mem_controlMeasureSet_iff.mp hα₁, mem_controlMeasureSet_iff.mp hα₂]
  have hab_enn : (a : ENNReal) + (b : ENNReal) = 1 := by exact_mod_cast hab
  change (a : ENNReal) * (Measure.comap Subtype.val volume) s +
      (b : ENNReal) * (Measure.comap Subtype.val volume) s =
    (Measure.comap Subtype.val volume) s
  rw [← add_mul, hab_enn, one_mul]

/-- Existence of a witnessed relaxed mean field game solution `(φ, m, ν)` for any regular game `G`
and any initial condition `(t₀, m₀) ∈ [0, G.horizon] × Convex.probSimplex (Fin d)`. -/
theorem MeanFieldGame.IsRegular.exists_isMFGSolutionWith [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    ∃ (φ m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U),
      G.IsMFGSolutionWith t₀ m₀ φ m ν := by
  let Kset : Set (Fin d → FiniteMeasure (Icc t₀ G.horizon × U)) :=
    {α | ∀ i : Fin d, α i ∈ controlMeasureSet t₀ G.horizon U}
  have hne_coord := controlMeasureSet_nonempty t₀ G.horizon U
  have hne : Kset.Nonempty := ⟨fun _ ↦ hne_coord.some, fun _ ↦ hne_coord.some_mem⟩
  have hK_cpt : IsCompact Kset := isCompact_pi_controlMeasureSet d t₀ G.horizon
  have hι_cont : ContinuousOn (piControlMeasureToWeakDual (U := U) d t₀ G.horizon) Kset :=
    (continuous_piControlMeasureToWeakDual d t₀ G.horizon).continuousOn
  have hι_inj : Set.InjOn (piControlMeasureToWeakDual (U := U) d t₀ G.horizon) Kset :=
    (injective_piControlMeasureToWeakDual d t₀ G.horizon).injOn
  have hK_conv : Convex ℝ (piControlMeasureToWeakDual (U := U) d t₀ G.horizon '' Kset) := by
    refine convex_piControlMeasure_of_convex_measure fun α hα β hβ a b hab ↦ ?_
    choose γ hγ_mem hγ_eq using fun i : Fin d ↦
      smul_add_smul_mem_controlMeasureSet (hα i) (hβ i) hab
    exact ⟨γ, hγ_mem, hγ_eq⟩
  have hΦ_closed : HasClosedGraphOn Kset (G.controlMeasureBestResponse t₀ m₀) :=
    hG.hasClosedGraphOn_controlMeasureBestResponse ht₀ hm₀
  have hΦ_ne : ∀ α ∈ Kset, (G.controlMeasureBestResponse t₀ m₀ α).Nonempty :=
    fun _ hα ↦ hG.controlMeasureBestResponse_nonempty ht₀ hm₀ hα
  have hΦ_sub : ∀ α ∈ Kset, G.controlMeasureBestResponse t₀ m₀ α ⊆ Kset :=
    fun _ _ _ hβ ↦ hβ.1
  have hΦ_conv : ∀ α ∈ Kset, Convex ℝ
      (piControlMeasureToWeakDual (U := U) d t₀ G.horizon ''
        G.controlMeasureBestResponse t₀ m₀ α) := by
    intro α hα
    refine convex_piControlMeasure_of_convex_measure fun β₁ hβ₁ β₂ hβ₂ a b hab ↦ ?_
    choose γ hγ_mem hγ_eq using fun i : Fin d ↦
      smul_add_smul_mem_controlMeasureSet (hβ₁.1 i) (hβ₂.1 i) hab
    refine ⟨γ, ⟨hγ_mem, fun i ↦ ?_⟩, hγ_eq⟩
    rw [hG.support_subset_optimalControlGraph_iff_integral_eq_zero ht₀ hm₀ hα (γ i) i, hγ_eq i]
    have h1 := (hG.support_subset_optimalControlGraph_iff_integral_eq_zero ht₀ hm₀
      hα (β₁ i) i).mp (hβ₁.2 i)
    have h2 := (hG.support_subset_optimalControlGraph_iff_integral_eq_zero ht₀ hm₀
      hα (β₂ i) i).mp (hβ₂.2 i)
    have hgap_cont := hG.continuous_hamiltonianGap ht₀ hm₀ hα i
    have hint : Integrable (fun p : Icc t₀ G.horizon × U ↦
        G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i -
        G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2)
        (a • (β₁ i : Measure (Icc t₀ G.horizon × U)) +
          b • (β₂ i : Measure (Icc t₀ G.horizon × U))) :=
      hgap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint₁ : Integrable (fun p : Icc t₀ G.horizon × U ↦
        G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i -
        G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2)
        (a • (β₁ i : Measure (Icc t₀ G.horizon × U))) :=
      hint.mono_measure (Measure.le_add_right le_rfl)
    have hint₂ : Integrable (fun p : Icc t₀ G.horizon × U ↦
        G.hamiltonianCoord p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i -
        G.hamiltonianPre p.1.1 (G.controlMeasureFlow t₀ m₀ α p.1.1)
          (G.controlMeasureValue t₀ m₀ α p.1.1) i p.2)
        (b • (β₂ i : Measure (Icc t₀ G.horizon × U))) :=
      hint.mono_measure (Measure.le_add_left le_rfl)
    rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, h1, h2, smul_zero, smul_zero, add_zero]
  have : LocallyConvexSpace ℝ (WeakDual ℝ ((Icc t₀ G.horizon × U) →ᵇ ℝ)) :=
    weakDual_locallyConvexSpace ((Icc t₀ G.horizon × U) →ᵇ ℝ)
  obtain ⟨αStar, hαStar_mem, hαStar_fix⟩ :=
    exists_isKakutaniFixedPtOn_of_continuousOn_injOn hne hK_cpt hι_cont hι_inj hK_conv
      hΦ_closed hΦ_ne hΦ_sub hΦ_conv
  exact ⟨G.controlMeasureValue t₀ m₀ αStar, G.controlMeasureFlow t₀ m₀ αStar,
    disintegrateControlMeasure αStar,
    (hG.isMFGSolutionWith_disintegrateControlMeasure_iff ht₀ hm₀ hαStar_mem).mpr hαStar_fix⟩

/-- Existence of a relaxed mean field game solution `(φ, m)` for any regular game `G` and any
initial condition `(t₀, m₀) ∈ [0, G.horizon] × Convex.probSimplex (Fin d)`. -/
theorem MeanFieldGame.IsRegular.exists_isMFGSolution [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d), G.IsMFGSolution t₀ m₀ φ m := by
  obtain ⟨φ, m, ν, hsol⟩ := hG.exists_isMFGSolutionWith ht₀ hm₀
  exact ⟨φ, m, ν, hsol⟩

/-- Nonemptiness of the maximal value multifunction `G.maxValueMultifunction t₀ m₀` for every
regular game `G` and every initial condition `(t₀, m₀) ∈ [0, G.horizon] ×
Convex.probSimplex (Fin d)`. -/
theorem MeanFieldGame.IsRegular.maxValueMultifunction_nonempty [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    (G.maxValueMultifunction t₀ m₀).Nonempty := by
  obtain ⟨φ, m, hsol⟩ := hG.exists_isMFGSolution ht₀ hm₀
  exact ⟨φ t₀, φ, m, hsol, rfl, hsol.choose_spec.2.2.1⟩

end ExistenceTheorem

end Papers.arxiv_2103_07493
