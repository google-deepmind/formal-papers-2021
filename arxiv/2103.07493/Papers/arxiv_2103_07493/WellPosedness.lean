module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_07493.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Probability.MarkovProcess.RateEvolution
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Continuous-Time Finite-State Mean Field Games: ODE Well-Posedness and Equivalences

Well-posedness, positivity preservation, superposition decomposition, differential
characterizations, and pointwise optimality equivalences for the linear and nonlinear forward
Kolmogorov equations and the backward Bellman equation of a regular continuous-time finite-state
mean field game.

## Main declarations

* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_solvesLinearKolmogorovOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesLinearKolmogorovOn_eqOn`,
  `Papers.arxiv_2103_07493.
  MeanFieldGame.IsRegular.exists_pos_lower_bound_of_solvesLinearKolmogorovOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesLinearKolmogorovOn_eq_sum_basis`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_solvesKolmogorovOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesKolmogorovOn_eqOn`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_solvesBellmanOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesBellmanOn_eqOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.continuousOn_hamiltonian_comp`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesBellmanOn_iff_hasDerivWithinAt`,
  `Papers.arxiv_2103_07493.
  MeanFieldGame.IsRegular.bellman_absolutelyContinuousOnInterval_and_ae_hasDerivAt`.
*
  `Papers.arxiv_2103_07493.
  MeanFieldGame.IsRegular.isOptimalRelaxedControl_iff_ae_argmax_probabilityMeasure`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isOptimalRelaxedControl_iff_ae_deriv_eq`.

## Source correspondence

`averboukh_finite_mfg_b.tex`:
* Section `` (lines 127–156): well-posedness of forward Kolmogorov
  equations (``, ``), backward Bellman equation
  (``), and equivalence between `` and its differential form.
* Section `` (lines 217–222, ``):
  `MeanFieldGame.IsRegular.solvesLinearKolmogorovOn_eq_sum_basis`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2103_07493

section WellPosednessAndEquivalences

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

private lemma integrable_of_continuous_prob {f : U → ℝ} (hf : Continuous f)
    (μ : ProbabilityMeasure U) : Integrable f (μ : Measure U) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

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

private lemma abs_relaxedRateMatrix_le {G : MeanFieldGame d U} (hG : G.IsRegular)
    {C : ℝ} (hC : ∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U,
      ∀ i j : Fin d, |G.rateMatrix t m u i j| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (ν : Fin d → ProbabilityMeasure U) (i j : Fin d) :
    |G.relaxedRateMatrix t m ν i j| ≤ C := by
  rw [MeanFieldGame.relaxedRateMatrix_apply]
  have hmap : Continuous fun u : U ↦
      ((⟨t, ht⟩ : Icc (0 : ℝ) G.horizon), (⟨m, hm⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hi := integrable_of_continuous_prob ((hG.continuous_rateMatrix i j).comp hmap) (ν i)
  have h1 : ‖∫ u, G.rateMatrix t m u i j ∂(ν i : Measure U)‖ ≤
      ∫ u, ‖G.rateMatrix t m u i j‖ ∂(ν i : Measure U) := norm_integral_le_integral_norm _
  rw [Real.norm_eq_abs] at h1
  have h2 : ∫ u, ‖G.rateMatrix t m u i j‖ ∂(ν i : Measure U) ≤ ∫ _u, C ∂(ν i : Measure U) :=
    integral_mono hi.norm (integrable_const C) fun u ↦ by
      simpa only [Real.norm_eq_abs] using hC t ht m hm u i j
  simpa only [integral_const, probReal_univ, one_smul] using h1.trans h2

private lemma exists_simplexProjFin [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ Convex.probSimplex (Fin d), ‖x - p‖ = ⨅ w : ↥(Convex.probSimplex (Fin d)), ‖x - w.1‖ :=
  exists_norm_eq_iInf_of_complete_convex
    ⟨Convex.simplexBarycenter (Fin d), Convex.simplexBarycenter_mem_probSimplex⟩
    (Convex.isCompact_probSimplex (Fin d)).isComplete (Convex.convex_probSimplex (Fin d)) x

private noncomputable def simplexProjFin [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (exists_simplexProjFin x).choose

private lemma simplexProjFin_mem [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    simplexProjFin x ∈ Convex.probSimplex (Fin d) := (exists_simplexProjFin x).choose_spec.1

private lemma simplexProjFin_inner_le [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Convex.probSimplex (Fin d)) :
    inner ℝ (x - simplexProjFin x) (w - simplexProjFin x) ≤ 0 :=
  ((norm_eq_iInf_iff_real_inner_le_zero (Convex.convex_probSimplex (Fin d))
    (simplexProjFin_mem x)).mp (exists_simplexProjFin x).choose_spec.2) w hw

private lemma simplexProjFin_eq_self [NeZero d] {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.probSimplex (Fin d)) : simplexProjFin x = x := by
  have h := simplexProjFin_inner_le x hx
  rw [real_inner_self_eq_norm_sq] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - simplexProjFin x)]))).symm

private lemma lipschitzWith_simplexProjFin [NeZero d] :
    LipschitzWith 1 (simplexProjFin (d := d)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := simplexProjFin_inner_le x (simplexProjFin_mem y)
    have h2 := simplexProjFin_inner_le y (simplexProjFin_mem x)
    have hsq : ‖simplexProjFin x - simplexProjFin y‖ ^ 2 ≤
        ‖x - y‖ * ‖simplexProjFin x - simplexProjFin y‖ := by
      have h1' : -inner ℝ (x - simplexProjFin x) (simplexProjFin x - simplexProjFin y) ≤ 0 := by
        rw [show simplexProjFin y - simplexProjFin x = -(simplexProjFin x - simplexProjFin y) by
            abel, inner_neg_right] at h1
        exact h1
      have hinner : inner ℝ (simplexProjFin x - simplexProjFin y)
          (simplexProjFin x - simplexProjFin y) ≤
          inner ℝ (x - y) (simplexProjFin x - simplexProjFin y) := by
        have hsub : 0 ≤ inner ℝ ((x - y) - (simplexProjFin x - simplexProjFin y))
            (simplexProjFin x - simplexProjFin y) := by
          rw [show (x - y) - (simplexProjFin x - simplexProjFin y) =
            (x - simplexProjFin x) - (y - simplexProjFin y) by abel, inner_sub_left]
          linarith
        rw [inner_sub_left] at hsub
        linarith
      rw [real_inner_self_eq_norm_sq] at hinner
      exact hinner.trans (real_inner_le_norm _ _)
    by_cases h0 : ‖simplexProjFin x - simplexProjFin y‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma continuous_integral_pair :
    Continuous fun p : C(U, ℝ) × ProbabilityMeasure U ↦
      ∫ u, p.1 u ∂(p.2 : Measure U) := by
  rw [continuous_iff_continuousAt]
  intro ⟨f₀, μ₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hball : Metric.ball f₀ (ε / 2) ∈ 𝓝 f₀ := Metric.ball_mem_nhds f₀ hε2
  have hμ : {μ : ProbabilityMeasure U | |∫ u, f₀ u ∂(μ : Measure U) -
      ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2} ∈ 𝓝 μ₀ := by
    have hct := (ProbabilityMeasure.continuous_integral_continuousMap f₀).continuousAt (x := μ₀)
    exact (Metric.tendsto_nhds.mp hct) (ε / 2) hε2
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hball hμ] with p hp
  rcases p with ⟨f, μ⟩
  have hf : dist f f₀ < ε / 2 := hp.1
  have hμ' : |∫ u, f₀ u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2 := hp.2
  have hdiff : |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ : Measure U)| < ε / 2 := by
    rcases isEmpty_or_nonempty U with hU | hU
    · have : (μ : Measure U) = 0 := Measure.eq_zero_of_isEmpty (μ : Measure U)
      simp [this, hε2]
    · have hf_le : ∀ u : U, |f u - f₀ u| ≤ dist f f₀ := fun u ↦ by
        simpa only [Real.dist_eq] using
          (ContinuousMap.dist_apply_le_dist (f := f) (g := f₀) u)
      have hi1 := integrable_of_continuous_prob f.continuous μ
      have hi2 := integrable_of_continuous_prob f₀.continuous μ
      rw [← integral_sub hi1 hi2]
      have hnorm : ‖∫ u, (f u - f₀ u) ∂(μ : Measure U)‖ ≤
          ∫ u, ‖f u - f₀ u‖ ∂(μ : Measure U) := norm_integral_le_integral_norm _
      have hmono : ∫ u, ‖f u - f₀ u‖ ∂(μ : Measure U) ≤
          ∫ _u, dist f f₀ ∂(μ : Measure U) :=
        integral_mono (hi1.sub hi2).norm (integrable_const _) fun u ↦ by
          simpa only [Real.norm_eq_abs] using hf_le u
      have hconst : ∫ _u, dist f f₀ ∂(μ : Measure U) = dist f f₀ := by
        simp only [integral_const, probReal_univ, one_smul]
      rw [Real.norm_eq_abs] at hnorm
      exact (hnorm.trans (hmono.trans_eq hconst)).trans_lt hf
  rw [Real.dist_eq]
  have htri : |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| ≤
      |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ : Measure U)| +
        |∫ u, f₀ u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| :=
    abs_sub_le _ _ _
  linarith [hdiff, hμ']

private lemma measurable_relaxedRateMatrix_of_continuousOn {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) :
    Measurable fun t : Icc s r ↦ G.relaxedRateMatrix t.1 (m t.1) (ν t.1) := by
  let _ : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have hν_meas : ∀ i : Fin d, Measurable fun t : Icc s r ↦ ν t.1 i :=
    isRelaxedStrategyOn_iff_measurable.mp hν
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  let F : C((Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d))) × U, ℝ) :=
    ⟨fun q ↦ G.rateMatrix q.1.1.1 q.1.2.1 q.2 i j,
      (hG.continuous_rateMatrix i j).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  let F' : C(Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)), C(U, ℝ)) := F.curry
  have hF'_cont : Continuous (fun t : Icc s r ↦
      F' (⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩, ⟨m t.1, hm_simp t.1 t.2⟩)) := by
    have hp : Continuous (fun t : Icc s r ↦
        ((⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩ : Icc (0 : ℝ) G.horizon),
          (⟨m t.1, hm_simp t.1 t.2⟩ : ↥(Convex.probSimplex (Fin d))))) :=
      (continuous_subtype_val.subtype_mk _).prodMk
        ((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _)
    exact F'.continuous.comp hp
  let pair : Icc s r → C(U, ℝ) × ProbabilityMeasure U :=
    fun t ↦ (F' (⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩, ⟨m t.1, hm_simp t.1 t.2⟩), ν t.1 i)
  have hpair_meas : Measurable pair := hF'_cont.measurable.prodMk (hν_meas i)
  exact continuous_integral_pair.measurable.comp hpair_meas

private lemma measurable_Icc_of_measurable_subtype {E : Type*}
    [MeasurableSpace E] [Zero E] {s r : ℝ} (hsr : s ≤ r) {g : Icc s r → E} (hg : Measurable g) :
    Measurable fun τ : ℝ ↦ if τ ∈ Icc s r then g (Set.projIcc s r hsr τ) else 0 := by
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact hg.comp continuous_projIcc.measurable

private lemma integrableOn_linearKolmogorov_rhs {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hμ_cont : ContinuousOn μ (Icc s r))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) :
    IntegrableOn (fun τ ↦ WithLp.toLp 2 (fun j : Fin d ↦
      ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j)) (Icc s r) := by
  obtain ⟨C, hC0, hC⟩ := hG.exists_rateMatrix_bound
  have hQ_meas := measurable_relaxedRateMatrix_of_continuousOn hG hs hr hm_cont hm_simp hν
  have hμ_meas : Measurable fun t : Icc s r ↦ μ t.1 :=
    (continuousOn_iff_continuous_domRestrict.mp hμ_cont).measurable
  let g : Icc s r → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 (fun j : Fin d ↦
    ∑ i : Fin d, μ t.1 i * G.relaxedRateMatrix t.1 (m t.1) (ν t.1) i j)
  have hg_meas : Measurable g :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((EuclideanSpace.proj i).continuous.measurable.comp hμ_meas).mul hQ_meas.eval_matrix)
  have h_ae : AEStronglyMeasurable (fun τ ↦ WithLp.toLp 2 (fun j : Fin d ↦
      ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j)) (volume.restrict (Icc s r)) := by
    refine (measurable_Icc_of_measurable_subtype hsr hg_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    simp only [ite_eq_left, hτ, Set.projIcc_of_mem hsr hτ, g]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ_cont
  refine (integrableOn_const (C := (d : ℝ) * ((d : ℝ) * (max M 0 * C)))
    (hs := measure_Icc_lt_top.ne)).mono' h_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hτT : τ ∈ Icc 0 G.horizon := ⟨hs.trans hτ.1, hτ.2.trans hr⟩
  refine euclidean_norm_le_of_coord_le (by positivity) fun j ↦ ?_
  simp only
  calc |∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j|
    _ ≤ ∑ i : Fin d, |μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, max M 0 * C := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        have hμi : |μ τ i| ≤ max M 0 := by
          have h0 : |μ τ i| ≤ ‖μ τ‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (μ τ) i
          exact h0.trans ((hM τ hτ).trans (le_max_left M 0))
        exact mul_le_mul hμi (abs_relaxedRateMatrix_le hG hC hτT (hm_simp τ hτ) (ν τ) i j)
          (abs_nonneg _) (by positivity)
    _ = (d : ℝ) * (max M 0 * C) := by simp

private lemma caratheodory_linearKolmogorov {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) :
    ∃ K : ℝ, 0 ≤ K ∧
      ODE.IsCaratheodoryLipschitzOn
        (fun τ (μ : EuclideanSpace ℝ (Fin d)) ↦
          WithLp.toLp 2 (fun j : Fin d ↦
            ∑ i : Fin d, μ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j))
        s r (fun _ ↦ K) := by
  obtain ⟨C, hC0, hC⟩ := hG.exists_rateMatrix_bound
  let K : ℝ := (d : ℝ) * ((d : ℝ) * C)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, hsr, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hK0, fun μ ↦ ?_, by simp, ?_⟩
  · exact (integrableOn_linearKolmogorov_rhs hG hs hsr hr hm_cont hm_simp
      continuousOn_const hν).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ μ₁ μ₂
    have hτT : τ ∈ Icc 0 G.horizon := ⟨hs.trans hτ.1, hτ.2.trans hr⟩
    rw [show WithLp.toLp 2 (fun j : Fin d ↦
          ∑ i : Fin d, μ₁ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) -
        WithLp.toLp 2 (fun j : Fin d ↦
          ∑ i : Fin d, μ₂ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) =
        WithLp.toLp 2 (fun j : Fin d ↦
          ∑ i : Fin d, (μ₁ - μ₂) i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) by
      ext j; simp only [PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]]
    change ‖WithLp.toLp 2 (fun j : Fin d ↦
        ∑ i : Fin d, (μ₁ - μ₂) i * G.relaxedRateMatrix τ (m τ) (ν τ) i j)‖ ≤
      (d : ℝ) * ((d : ℝ) * C) * ‖μ₁ - μ₂‖
    rw [mul_assoc]
    refine euclidean_norm_le_of_coord_le (by positivity) fun j ↦ ?_
    simp only
    calc |∑ i : Fin d, (μ₁ - μ₂) i * G.relaxedRateMatrix τ (m τ) (ν τ) i j|
      _ ≤ ∑ i : Fin d, |(μ₁ - μ₂) i * G.relaxedRateMatrix τ (m τ) (ν τ) i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, C * ‖μ₁ - μ₂‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, mul_comm]
          have hi : |(μ₁ - μ₂) i| ≤ ‖μ₁ - μ₂‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (μ₁ - μ₂) i
          exact mul_le_mul (abs_relaxedRateMatrix_le hG hC hτT (hm_simp τ hτ) (ν τ) i j) hi
            (abs_nonneg _) hC0
      _ = (d : ℝ) * C * ‖μ₁ - μ₂‖ := by simp [mul_assoc]

private lemma linearKolmogorov_eq_integral_vec {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m μ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ_cont : ContinuousOn μ (Icc s r))
    (hsol : ∀ t ∈ Icc s r, ∀ j : Fin d,
      μ t j = μ s j + ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) :
    ∀ t ∈ Icc s r, μ t = μ s + ∫ τ in s..t, WithLp.toLp 2 (fun j : Fin d ↦
      ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) := by
  have hint := integrableOn_linearKolmogorov_rhs hG hs hsr hr hm_cont hm_simp hμ_cont hν
  intro t ht
  ext j
  have h_ii : IntervalIntegrable (fun τ ↦ WithLp.toLp 2 (fun k : Fin d ↦
      ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i k)) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hint.mono_set (Icc_subset_Icc_right ht.2))
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm h_ii
  simp only [PiLp.add_apply]
  change μ t j = μ s j + (EuclideanSpace.proj (𝕜 := ℝ) j)
    (∫ τ in s..t, WithLp.toLp 2 (fun k : Fin d ↦
      ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i k))
  rw [← hcomm]
  exact hsol t ht j
/-- Uniqueness of solutions to the linear forward Kolmogorov equation on `[s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesLinearKolmogorovOn_eqOn
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {m μ₁ μ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (h₁ : G.SolvesLinearKolmogorovOn s r m ν μ₁)
    (h₂ : G.SolvesLinearKolmogorovOn s r m ν μ₂) (hinit : μ₁ s = μ₂ s) :
    EqOn μ₁ μ₂ (Icc s r) := by
  obtain ⟨K, _, hf⟩ := caratheodory_linearKolmogorov hG hs hsr hr hm_cont hm_simp hν
  have heq1 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := μ₁ s) h₁.1
    (linearKolmogorov_eq_integral_vec hG hs hsr hr hm_cont hm_simp hν h₁.1 h₁.2.2)
  have hsol2 := linearKolmogorov_eq_integral_vec hG hs hsr hr hm_cont hm_simp hν h₂.1 h₂.2.2
  have heq2 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := μ₁ s) h₂.1
    (fun t ht ↦ by simpa only [hinit] using hsol2 t ht)
  exact heq1.trans heq2.symm

private lemma locallyIntegrableGenerator_shifted {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    [Nonempty U] [NeZero d] :
    let g_ext : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦
      if τ ∈ Icc 0 (r - s) then G.relaxedRateMatrix (s + τ) (m (s + τ)) (ν (s + τ)) else 0
    Matrix.IsLocallyIntegrableGenerator g_ext := by
  intro g_ext
  obtain ⟨C, _, hC⟩ := hG.exists_rateMatrix_bound
  have hQ_meas := measurable_relaxedRateMatrix_of_continuousOn hG hs hr hm_cont hm_simp hν
  have hmap : Continuous fun τ : Icc 0 (r - s) ↦
      (⟨s + τ.1, ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩⟩ : Icc s r) :=
    (continuous_const.add continuous_subtype_val).subtype_mk _
  have hg_meas : Measurable g_ext := by
    have hsub : Measurable (fun τ : ℝ ↦
        if τ ∈ Icc 0 (r - s) then (hQ_meas.comp hmap.measurable |> fun _ ↦
          G.relaxedRateMatrix (s + (Set.projIcc 0 (r - s) (sub_nonneg.mpr hsr) τ).1)
            (m (s + (Set.projIcc 0 (r - s) (sub_nonneg.mpr hsr) τ).1))
            (ν (s + (Set.projIcc 0 (r - s) (sub_nonneg.mpr hsr) τ).1))) else 0) :=
      measurable_Icc_of_measurable_subtype (sub_nonneg.mpr hsr) (hQ_meas.comp hmap.measurable)
    have heq : (fun τ : ℝ ↦
        if τ ∈ Icc 0 (r - s) then
          G.relaxedRateMatrix (s + (Set.projIcc 0 (r - s) (sub_nonneg.mpr hsr) τ).1)
            (m (s + (Set.projIcc 0 (r - s) (sub_nonneg.mpr hsr) τ).1))
            (ν (s + (Set.projIcc 0 (r - s) (sub_nonneg.mpr hsr) τ).1))
        else 0) = g_ext := by
      ext τ i j
      dsimp only [g_ext]
      split_ifs with hτ
      · rw [Set.projIcc_of_mem (sub_nonneg.mpr hsr) hτ]
      · rfl
    rwa [heq] at hsub
  refine Matrix.isLocallyIntegrableGenerator_of_bounded (C := (d : ℝ) * ((d : ℝ) * C)) hg_meas
    (fun τ _ ↦ ?_) (fun τ _ ↦ ?_)
  · dsimp only [g_ext]
    split_ifs with hτ
    · have hτ' : s + τ ∈ Icc s r := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      exact hG.isMarkovGenerator_relaxedRateMatrix ⟨hs.trans hτ'.1, hτ'.2.trans hr⟩
        (hm_simp _ hτ') (ν (s + τ))
    · exact Matrix.isMarkovGenerator_zero
  · have hC0 : 0 ≤ C :=
      (abs_nonneg (G.rateMatrix s (m s) (Classical.arbitrary U) 0 0)).trans
        (hC s ⟨hs, hsr.trans hr⟩ (m s) (hm_simp s (left_mem_Icc.mpr hsr)) _ 0 0)
    dsimp only [g_ext]
    split_ifs with hτ
    · have hτ' : s + τ ∈ Icc s r := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hτT : s + τ ∈ Icc 0 G.horizon := ⟨hs.trans hτ'.1, hτ'.2.trans hr⟩
      rw [Matrix.totalOffDiagRate_def]
      refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
        (le_abs_self _).trans
          (abs_relaxedRateMatrix_le hG hC hτT (hm_simp _ hτ') (ν (s + τ)) k j)).trans ?_
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hsub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) * C by positivity]
    · simp only [Matrix.totalOffDiagRate_zero]
      positivity

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma nonempty_of_probabilityMeasure [NeZero d] (ν : ℝ → Fin d → ProbabilityMeasure U)
    (s : ℝ) : Nonempty U := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := ((ν s 0).prop).measure_univ
  have h0 : ((ν s 0 : ProbabilityMeasure U) : Measure U) Set.univ = 0 := by
    rw [Measure.eq_zero_of_isEmpty ((ν s 0 : ProbabilityMeasure U) : Measure U)]
    rfl
  exact zero_ne_one (h0.symm.trans h1)
/-- Existence of a solution `μ` to the linear forward Kolmogorov equation
`G.SolvesLinearKolmogorovOn s r m ν μ` with initial value `μ s = μ₀ ∈ Σ^d`. -/
theorem MeanFieldGame.IsRegular.exists_solvesLinearKolmogorovOn [NeZero d]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    {μ₀ : EuclideanSpace ℝ (Fin d)} (hμ₀ : μ₀ ∈ Convex.probSimplex (Fin d)) :
    ∃ μ : ℝ → EuclideanSpace ℝ (Fin d),
      G.SolvesLinearKolmogorovOn s r m ν μ ∧ μ s = μ₀ := by
  have hU : Nonempty U := nonempty_of_probabilityMeasure ν s
  let g_ext : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦
    if τ ∈ Icc 0 (r - s) then G.relaxedRateMatrix (s + τ) (m (s + τ)) (ν (s + τ)) else 0
  have ha_loc : Matrix.IsLocallyIntegrableGenerator g_ext :=
    locallyIntegrableGenerator_shifted hG hs hsr hr hm_cont hm_simp hν
  let μ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Matrix.markovFlow g_ext μ₀ (t - s)
  have hμ_cont : ContinuousOn μ (Icc s r) := by
    refine (Matrix.continuousOn_markovFlow ha_loc μ₀ (sub_nonneg.mpr hsr)).comp
      (continuous_id.sub continuous_const).continuousOn ?_
    intro t ht
    exact ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
  have hμ_s : μ s = μ₀ := by simp [μ]
  have hμ_simp : ∀ t ∈ Icc s r, μ t ∈ Convex.probSimplex (Fin d) := fun t ht ↦ by
    have hm_s := Matrix.markovFlow_mem_simplex ha_loc (Convex.mem_probSimplex_iff.mp hμ₀)
      (sub_nonneg.mpr ht.1)
    exact Convex.mem_probSimplex_iff.mpr hm_s
  refine ⟨μ, ⟨hμ_cont, hμ_simp, fun t ht j ↦ ?_⟩, hμ_s⟩
  have hflow_eq := Matrix.markovFlow_eq_add_integral ha_loc μ₀ (sub_nonneg.mpr ht.1)
  have h_proj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) hflow_eq
  have h_ii : IntervalIntegrable (fun u ↦ WithLp.toLp 2 (fun i : Fin d ↦
      (∑ k ∈ Finset.univ.erase i, Matrix.markovFlow g_ext μ₀ u k * g_ext u k i) -
        Matrix.markovFlow g_ext μ₀ u i * ∑ k ∈ Finset.univ.erase i, g_ext u i k))
      volume 0 (t - s) := by
    obtain ⟨C, _, hC⟩ := hG.exists_rateMatrix_bound
    have h_ae : AEStronglyMeasurable (fun u ↦ WithLp.toLp 2 (fun i : Fin d ↦
        (∑ k ∈ Finset.univ.erase i, Matrix.markovFlow g_ext μ₀ u k * g_ext u k i) -
          Matrix.markovFlow g_ext μ₀ u i * ∑ k ∈ Finset.univ.erase i, g_ext u i k))
        (volume.restrict (Icc 0 (t - s))) := by
      have hm_cont' : ContinuousOn (Matrix.markovFlow g_ext μ₀) (Icc 0 (t - s)) :=
        Matrix.continuousOn_markovFlow ha_loc μ₀ (sub_nonneg.mpr ht.1)
      have hm_meas : Measurable fun u : Icc 0 (t - s) ↦ Matrix.markovFlow g_ext μ₀ u.1 :=
        (continuousOn_iff_continuous_domRestrict.mp hm_cont').measurable
      let g : Icc 0 (t - s) → EuclideanSpace ℝ (Fin d) := fun u ↦ WithLp.toLp 2 (fun i : Fin d ↦
        (∑ k ∈ Finset.univ.erase i, Matrix.markovFlow g_ext μ₀ u.1 k * g_ext u.1 k i) -
          Matrix.markovFlow g_ext μ₀ u.1 i * ∑ k ∈ Finset.univ.erase i, g_ext u.1 i k)
      have hg_meas : Measurable g :=
        (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
          (Finset.measurable_sum _ fun k _ ↦
            ((EuclideanSpace.proj k).continuous.measurable.comp hm_meas).mul
              (ha_loc.measurable.eval_matrix.comp measurable_subtype_coe)).sub
          (((EuclideanSpace.proj i).continuous.measurable.comp hm_meas).mul
            (Finset.measurable_sum _ fun k _ ↦
              ha_loc.measurable.eval_matrix.comp measurable_subtype_coe)))
      refine (measurable_Icc_of_measurable_subtype (sub_nonneg.mpr ht.1)
        hg_meas).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      simp only [ite_eq_left, hu, Set.projIcc_of_mem (sub_nonneg.mpr ht.1) hu, g]
    have h_int_on : IntegrableOn (fun u ↦ WithLp.toLp 2 (fun i : Fin d ↦
        (∑ k ∈ Finset.univ.erase i, Matrix.markovFlow g_ext μ₀ u k * g_ext u k i) -
          Matrix.markovFlow g_ext μ₀ u i * ∑ k ∈ Finset.univ.erase i, g_ext u i k))
        (Icc 0 (t - s)) := by
      refine (integrableOn_const (C := (d : ℝ) * (2 * (d : ℝ) * C))
        (hs := measure_Icc_lt_top.ne)).mono' h_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hu_r : u ∈ Icc 0 (r - s) := ⟨hu.1, hu.2.trans (sub_le_sub_right ht.2 s)⟩
      have hsu : s + u ∈ Icc s r := ⟨by linarith [hu_r.1], by linarith [hu_r.2]⟩
      have hsuT : s + u ∈ Icc 0 G.horizon := ⟨hs.trans hsu.1, hsu.2.trans hr⟩
      have hflow_simp :=
        Matrix.markovFlow_mem_simplex ha_loc (Convex.mem_probSimplex_iff.mp hμ₀) hu.1
      have hflow_le (k : Fin d) : |Matrix.markovFlow g_ext μ₀ u k| ≤ 1 := by
        rw [abs_of_nonneg (hflow_simp.1 k)]
        exact Convex.coord_le_one_of_mem_probSimplex (Convex.mem_probSimplex_iff.mpr hflow_simp) k
      have hg_bd (a b : Fin d) : |g_ext u a b| ≤ C := by
        change |(if u ∈ Icc 0 (r - s) then
          G.relaxedRateMatrix (s + u) (m (s + u)) (ν (s + u)) else 0) a b| ≤ C
        rw [ite_eq_left hu_r]
        exact abs_relaxedRateMatrix_le hG hC hsuT (hm_simp _ hsu) (ν (s + u)) a b
      refine euclidean_norm_le_of_coord_le (by
        have hC0 := (abs_nonneg (g_ext u 0 0)).trans (hg_bd 0 0)
        positivity) fun i ↦ ?_
      simp only
      calc |(∑ k ∈ Finset.univ.erase i, Matrix.markovFlow g_ext μ₀ u k * g_ext u k i) -
            Matrix.markovFlow g_ext μ₀ u i * ∑ k ∈ Finset.univ.erase i, g_ext u i k|
        _ ≤ |∑ k ∈ Finset.univ.erase i, Matrix.markovFlow g_ext μ₀ u k * g_ext u k i| +
              |Matrix.markovFlow g_ext μ₀ u i * ∑ k ∈ Finset.univ.erase i, g_ext u i k| :=
            abs_sub _ _
        _ ≤ (∑ k ∈ Finset.univ.erase i, |Matrix.markovFlow g_ext μ₀ u k * g_ext u k i|) +
              |Matrix.markovFlow g_ext μ₀ u i| * ∑ k ∈ Finset.univ.erase i, |g_ext u i k| := by
            gcongr
            · exact Finset.abs_sum_le_sum_abs _ _
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (abs_nonneg _)
        _ ≤ (∑ _k ∈ Finset.univ.erase i, 1 * C) + 1 * ∑ _k ∈ Finset.univ.erase i, C := by
            gcongr with k _ k _
            · rw [abs_mul]; exact mul_le_mul (hflow_le k) (hg_bd k i) (abs_nonneg _) zero_le_one
            · exact hflow_le i
            · exact hg_bd i k
        _ ≤ 2 * (d : ℝ) * C := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
            have hsub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
            have hC0 := (abs_nonneg (g_ext u 0 0)).trans (hg_bd 0 0)
            nlinarith
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr ht.1)).mpr h_int_on
  rw [map_add, ← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm h_ii] at h_proj
  have hcong₁ : (∫ u in (0 : ℝ)..(t - s), (EuclideanSpace.proj (𝕜 := ℝ) j)
      (WithLp.toLp 2 (fun i : Fin d ↦
        (∑ k ∈ Finset.univ.erase i, Matrix.markovFlow g_ext μ₀ u k * g_ext u k i) -
          Matrix.markovFlow g_ext μ₀ u i * ∑ k ∈ Finset.univ.erase i, g_ext u i k))) =
      ∫ u in (0 : ℝ)..(t - s), ∑ i : Fin d, μ (s + u) i * g_ext u i j := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu0 : u ∈ Icc 0 (r - s) :=
      ⟨(uIcc_of_le (sub_nonneg.mpr ht.1) ▸ hu).1,
        (uIcc_of_le (sub_nonneg.mpr ht.1) ▸ hu).2.trans (sub_le_sub_right ht.2 s)⟩
    have hQ := ha_loc.isMarkovGenerator hu0.1
    change (∑ k ∈ Finset.univ.erase j, Matrix.markovFlow g_ext μ₀ u k * g_ext u k j) -
        Matrix.markovFlow g_ext μ₀ u j * ∑ k ∈ Finset.univ.erase j, g_ext u j k =
      ∑ i : Fin d, Matrix.markovFlow g_ext μ₀ ((s + u) - s) i * g_ext u i j
    rw [add_sub_cancel_left]
    have hdep : ∑ k ∈ Finset.univ.erase j, g_ext u j k = -g_ext u j j :=
      hQ.departureRate_eq_neg_diag j
    have hsplit : ∑ i : Fin d, Matrix.markovFlow g_ext μ₀ u i * g_ext u i j =
        Matrix.markovFlow g_ext μ₀ u j * g_ext u j j +
          ∑ i ∈ Finset.univ.erase j, Matrix.markovFlow g_ext μ₀ u i * g_ext u i j :=
      (Finset.add_sum_erase Finset.univ
        (fun i ↦ Matrix.markovFlow g_ext μ₀ u i * g_ext u i j) (Finset.mem_univ j)).symm
    rw [hdep, hsplit]
    ring
  have hcong₂ : (∫ u in (0 : ℝ)..(t - s), ∑ i : Fin d, μ (s + u) i * g_ext u i j) =
      ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j := by
    have hcongr_u : (∫ u in (0 : ℝ)..(t - s), ∑ i : Fin d, μ (s + u) i * g_ext u i j) =
        ∫ u in (0 : ℝ)..(t - s),
          ∑ i : Fin d, μ (s + u) i * G.relaxedRateMatrix (s + u) (m (s + u)) (ν (s + u)) i j := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu0 : u ∈ Icc 0 (r - s) :=
        ⟨(uIcc_of_le (sub_nonneg.mpr ht.1) ▸ hu).1,
          (uIcc_of_le (sub_nonneg.mpr ht.1) ▸ hu).2.trans (sub_le_sub_right ht.2 s)⟩
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ * (if u ∈ Icc 0 (r - s) then
        G.relaxedRateMatrix (s + u) (m (s + u)) (ν (s + u)) else 0) i j = _
      rw [ite_eq_left hu0]
    rw [hcongr_u, intervalIntegral.integral_comp_add_left
      (fun τ ↦ ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) s]
    simp only [add_zero, add_sub_cancel]
  change Matrix.markovFlow g_ext μ₀ (t - s) j = μ₀ j + _ at h_proj
  rw [hcong₁, hcong₂] at h_proj
  simpa only [μ, hμ_s] using h_proj
/-- Strict coordinate positivity preservation for the linear Kolmogorov equation: if every
initial coordinate satisfies `0 < μ s i`, then `μ t i` is uniformly bounded away from `0` on
`[s, r]`. -/
theorem MeanFieldGame.IsRegular.exists_pos_lower_bound_of_solvesLinearKolmogorovOn [NeZero d]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ) (hμs : μ s ∈ Convex.probSimplexInt (Fin d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc s r, ∀ i : Fin d, c ≤ μ t i := by
  have hU : Nonempty U := nonempty_of_probabilityMeasure ν s
  obtain ⟨C, _, hC⟩ := hG.exists_rateMatrix_bound
  let c₀ : ℝ := (Finset.univ : Finset (Fin d)).inf' Finset.univ_nonempty (fun i ↦ μ s i)
  have hc₀_pos : 0 < c₀ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact (Convex.mem_probSimplexInt_iff.mp hμs).2 i
  let M : ℝ := (d : ℝ) * C
  let c : ℝ := c₀ * Real.exp (-M * (r - s))
  have hc_pos : 0 < c := mul_pos hc₀_pos (Real.exp_pos _)
  refine ⟨c, hc_pos, fun t ht i ↦ ?_⟩
  let g_ext : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦
    if τ ∈ Icc 0 (r - s) then G.relaxedRateMatrix (s + τ) (m (s + τ)) (ν (s + τ)) else 0
  have ha_loc : Matrix.IsLocallyIntegrableGenerator g_ext :=
    locallyIntegrableGenerator_shifted hG hs hsr hr hm_cont hm_simp hν
  let η : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ μ (s + τ)
  have h_int_shift : IntegrableOn (fun τ ↦ WithLp.toLp 2 (fun j : Fin d ↦
      ∑ k : Fin d, η τ k * g_ext τ k j)) (Icc 0 (r - s)) := by
    have h_int := integrableOn_linearKolmogorov_rhs hG hs hsr hr hm_cont hm_simp hμ.1 hν
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage
      (s := Icc s r) measurableSet_Icc
    rw [show (fun τ : ℝ ↦ s + τ) ⁻¹' Icc s r = Icc 0 (r - s) by
      ext τ; simp only [mem_preimage, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩] at hmp
    refine IntegrableOn.congr_fun (hmp.integrable_comp_of_integrable h_int) ?_ measurableSet_Icc
    intro τ hτ
    change WithLp.toLp 2 (fun j : Fin d ↦ ∑ k : Fin d, μ (s + τ) k *
      G.relaxedRateMatrix (s + τ) (m (s + τ)) (ν (s + τ)) k j) =
      WithLp.toLp 2 (fun j : Fin d ↦ ∑ k : Fin d, η τ k * g_ext τ k j)
    congr 1; ext j; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change _ = η τ k * (if τ ∈ Icc 0 (r - s) then
      G.relaxedRateMatrix (s + τ) (m (s + τ)) (ν (s + τ)) else 0) k j
    rw [ite_eq_left hτ]
  have hη_eq : ∀ τ ∈ Icc 0 (r - s), η τ = η 0 + ∫ u in (0 : ℝ)..τ, WithLp.toLp 2 (fun l : Fin d ↦
      ∑ k : Fin d, η u k * g_ext u k l) := fun τ hτ ↦ by
    have hτ' : s + τ ∈ Icc s r := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    ext j
    have h_ii : IntervalIntegrable (fun u ↦ WithLp.toLp 2 (fun l : Fin d ↦
        ∑ k : Fin d, η u k * g_ext u k l)) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (h_int_shift.mono_set (Icc_subset_Icc_right hτ.2))
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm h_ii
    simp only [PiLp.add_apply]
    change μ (s + τ) j = μ (s + 0) j + (EuclideanSpace.proj (𝕜 := ℝ) j)
      (∫ u in (0 : ℝ)..τ, WithLp.toLp 2 (fun l : Fin d ↦ ∑ k : Fin d, η u k * g_ext u k l))
    rw [← hcomm, add_zero, hμ.2.2 (s + τ) hτ' j]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun u ↦ ∑ k : Fin d, μ u k * G.relaxedRateMatrix u (m u) (ν u) k j) s (a := 0) (b := τ)
    rw [add_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu0 : u ∈ Icc 0 (r - s) := Icc_subset_Icc_right hτ.2 (uIcc_of_le hτ.1 ▸ hu)
    change ∑ k : Fin d, μ (s + u) k * G.relaxedRateMatrix (s + u) (m (s + u)) (ν (s + u)) k j =
      ∑ k : Fin d, η u k * g_ext u k j
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change _ = η u k * (if u ∈ Icc 0 (r - s) then
      G.relaxedRateMatrix (s + u) (m (s + u)) (ν (s + u)) else 0) k j
    rw [ite_eq_left hu0]
  have hη_pair := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (sub_nonneg.mpr hsr) h_int_shift).mpr hη_eq
  have hflow_eq := Matrix.eqOn_markovFlow_of_ac ha_loc (sub_nonneg.mpr hsr) hη_pair.1
    (by change μ (s + 0) = μ s; simp) hη_pair.2
  have ht_sub : t - s ∈ Icc 0 (r - s) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
  have h_eq_t : μ t = Matrix.markovFlow g_ext (μ s) (t - s) := by
    have he := hflow_eq ht_sub
    simpa only [η, add_sub_cancel] using he
  have hge := Matrix.markovFlow_coord_ge_exp ha_loc
    (fun k ↦ (Convex.mem_probSimplex_iff.mp (hμ.2.1 s (left_mem_Icc.mpr hsr))).1 k)
    ht_sub.1 i
  rw [← h_eq_t] at hge
  have hc₀_le : c₀ ≤ μ s i := Finset.inf'_le (fun k ↦ μ s k) (Finset.mem_univ i)
  have hint_le : ∫ u in (0 : ℝ)..(t - s), ∑ j ∈ Finset.univ.erase i, g_ext u i j ≤ M * (r - s) := by
    have hint_ii : IntervalIntegrable (fun u ↦ ∑ j ∈ Finset.univ.erase i, g_ext u i j)
        volume 0 (t - s) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht_sub.1).mpr
        (ha_loc.integrableOn_departureRate le_rfl ht_sub.1 i)
    have hM0 : 0 ≤ M := by
      have hC0 := (abs_nonneg (G.rateMatrix s (m s) (Classical.arbitrary U) 0 0)).trans
        (hC s ⟨hs, hsr.trans hr⟩ (m s) (hm_simp s (left_mem_Icc.mpr hsr)) _ 0 0)
      positivity
    calc ∫ u in (0 : ℝ)..(t - s), ∑ j ∈ Finset.univ.erase i, g_ext u i j
      _ ≤ ∫ _u in (0 : ℝ)..(t - s), M := by
          refine intervalIntegral.integral_mono_on ht_sub.1 hint_ii intervalIntegrable_const
            fun u hu ↦ ?_
          have hu0 : u ∈ Icc 0 (r - s) := ⟨hu.1, hu.2.trans ht_sub.2⟩
          have hge_eq : ∑ j ∈ Finset.univ.erase i, g_ext u i j =
              ∑ j ∈ Finset.univ.erase i, G.relaxedRateMatrix (s + u) (m (s + u)) (ν (s + u)) i j :=
            Finset.sum_congr rfl fun j _ ↦ by
              change (if u ∈ Icc 0 (r - s) then
                G.relaxedRateMatrix (s + u) (m (s + u)) (ν (s + u)) else 0) i j = _
              rw [ite_eq_left hu0]
          rw [hge_eq]
          have hs_u : s + u ∈ Icc s r := ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
          have hsT : s + u ∈ Icc 0 G.horizon := ⟨hs.trans hs_u.1, hs_u.2.trans hr⟩
          calc ∑ j ∈ Finset.univ.erase i,
                G.relaxedRateMatrix (s + u) (m (s + u)) (ν (s + u)) i j
            _ ≤ ∑ _j ∈ Finset.univ.erase i, C := Finset.sum_le_sum fun j _ ↦
                (le_abs_self _).trans
                  (abs_relaxedRateMatrix_le hG hC hsT (hm_simp _ hs_u) (ν (s + u)) i j)
            _ ≤ M := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
                gcongr
                exact Nat.cast_le.mpr (Nat.sub_le d 1)
      _ = M * (t - s) := by simp [mul_comm]
      _ ≤ M * (r - s) := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) hM0
  have hexp_le : Real.exp (-M * (r - s)) ≤
      Real.exp (-∫ u in (0 : ℝ)..(t - s), ∑ j ∈ Finset.univ.erase i, g_ext u i j) := by
    rw [Real.exp_le_exp]
    linarith
  calc c
    _ = c₀ * Real.exp (-M * (r - s)) := rfl
    _ ≤ μ s i * Real.exp (-∫ u in (0 : ℝ)..(t - s), ∑ j ∈ Finset.univ.erase i, g_ext u i j) :=
        mul_le_mul hc₀_le hexp_le (Real.exp_pos _).le (hc₀_pos.le.trans hc₀_le)
    _ ≤ μ t i := hge
/-- **Superposition / convex-combination decomposition** for the linear forward Kolmogorov
equation: if `μ_k` solves `SolvesLinearKolmogorovOn G s r m ν (μ_k)` with `μ_k s = e_k` and
`μ` solves `SolvesLinearKolmogorovOn G s r m ν μ` with `μ s = μ₀ ∈ Σ^d`, then
`μ t = ∑ k, μ₀ k • μ_k t` on `[s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesLinearKolmogorovOn_eq_sum_basis
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    {μBasis : Fin d → ℝ → EuclideanSpace ℝ (Fin d)}
    (hBasis : ∀ k : Fin d, G.SolvesLinearKolmogorovOn s r m ν (μBasis k) ∧
      μBasis k s = EuclideanSpace.single k 1)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ) {μ₀ : EuclideanSpace ℝ (Fin d)}
    (hμ₀ : μ₀ ∈ Convex.probSimplex (Fin d)) (hinit : μ s = μ₀) :
    ∀ t ∈ Icc s r, μ t = ∑ k : Fin d, μ₀ k • μBasis k t := by
  let μ' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∑ k : Fin d, μ₀ k • μBasis k t
  have hμ'_apply (t : ℝ) (j : Fin d) : μ' t j = ∑ k : Fin d, μ₀ k * μBasis k t j := by
    have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
      (fun k ↦ μ₀ k • μBasis k t) Finset.univ
    change (∑ k : Fin d, μ₀ k • μBasis k t) j = _ at hproj
    change (∑ k : Fin d, μ₀ k • μBasis k t) j = _
    rw [hproj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_smul, smul_eq_mul]
    rfl
  have hμ'_cont : ContinuousOn μ' (Icc s r) :=
    continuousOn_finsetSum _ fun k _ ↦
      ContinuousOn.smul (continuousOn_const (c := μ₀ k)) (hBasis k).1.1
  have hμ'_simp : ∀ t ∈ Icc s r, μ' t ∈ Convex.probSimplex (Fin d) := fun t ht ↦ by
    refine Convex.mem_probSimplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩
    · rw [hμ'_apply t j]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg ((Convex.mem_probSimplex_iff.mp hμ₀).1 k)
          ((Convex.mem_probSimplex_iff.mp ((hBasis k).1.2.1 t ht)).1 j)
    · simp_rw [hμ'_apply t]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun k ↦ (Convex.mem_probSimplex_iff.mp ((hBasis k).1.2.1 t ht)).2,
        mul_one]
      exact (Convex.mem_probSimplex_iff.mp hμ₀).2
  have hμ'_s : μ' s = μ₀ := by
    ext j
    rw [hμ'_apply s j]
    have hsingle (k : Fin d) : μBasis k s j = if j = k then 1 else 0 := by
      rw [(hBasis k).2, PiLp.single_apply]
    simp_rw [hsingle]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]
    simp
  have h_ii (k : Fin d) {t : ℝ} (ht : t ∈ Icc s r) (j : Fin d) :
      IntervalIntegrable (fun τ ↦ ∑ i : Fin d,
        μBasis k τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) volume s t := by
    have hint := integrableOn_linearKolmogorov_rhs hG hs hsr hr hm_cont hm_simp (hBasis k).1.1 hν
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
        (hint.mono_set (Icc_subset_Icc_right ht.2))))
  have hμ'_sol : G.SolvesLinearKolmogorovOn s r m ν μ' := by
    refine ⟨hμ'_cont, hμ'_simp, fun t ht j ↦ ?_⟩
    calc μ' t j
      _ = ∑ k : Fin d, μ₀ k * μBasis k t j := hμ'_apply t j
      _ = ∑ k : Fin d, μ₀ k * (μBasis k s j + ∫ τ in s..t,
            ∑ i : Fin d, μBasis k τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [(hBasis k).1.2.2 t ht j]
      _ = (∑ k : Fin d, μ₀ k * μBasis k s j) +
            ∑ k : Fin d, μ₀ k * ∫ τ in s..t,
              ∑ i : Fin d, μBasis k τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = μ' s j + ∫ τ in s..t, ∑ k : Fin d, μ₀ k *
            ∑ i : Fin d, μBasis k τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j := by
          congr 1
          · exact (hμ'_apply s j).symm
          · simp_rw [← intervalIntegral.integral_const_mul]
            exact (intervalIntegral.integral_finsetSum fun k _ ↦
              (h_ii k ht j).const_mul (μ₀ k)).symm
      _ = μ' s j + ∫ τ in s..t, ∑ i : Fin d, μ' τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j := by
          congr 1
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          simp_rw [hμ'_apply τ, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  exact hG.solvesLinearKolmogorovOn_eqOn hs hsr hr hm_cont hm_simp hν hμ hμ'_sol
    (hinit.trans hμ'_s.symm)

private lemma caratheodory_nonlinearKolmogorov [NeZero d] {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) :
    ∃ K_lip : ℝ, 0 ≤ K_lip ∧
      ODE.IsCaratheodoryLipschitzOn
        (fun τ (m : EuclideanSpace ℝ (Fin d)) ↦
          WithLp.toLp 2 (fun j : Fin d ↦
            ∑ i : Fin d, (simplexProjFin m) i *
              G.relaxedRateMatrix τ (simplexProjFin m) (ν τ) i j))
        s r (fun _ ↦ K_lip) := by
  obtain ⟨C, hC0, hC⟩ := hG.exists_rateMatrix_bound
  obtain ⟨K, hKQ, _⟩ := hG.exists_lipschitz
  let K_lip : ℝ := (d : ℝ) * ((d : ℝ) * (C + (K : ℝ)))
  have hK_nn : 0 ≤ K_lip := by positivity
  let f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun τ m ↦
    WithLp.toLp 2 (fun j : Fin d ↦
      ∑ i : Fin d, (simplexProjFin m) i * G.relaxedRateMatrix τ (simplexProjFin m) (ν τ) i j)
  have hm_meas (m : EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable (fun τ ↦ f τ m) (volume.restrict (Icc s r)) :=
    (integrableOn_linearKolmogorov_rhs hG hs hsr hr continuousOn_const
      (fun _ _ ↦ simplexProjFin_mem m) continuousOn_const hν).aestronglyMeasurable
  have hf0_int : IntegrableOn (fun τ ↦ f τ 0) (Icc s r) :=
    integrableOn_linearKolmogorov_rhs hG hs hsr hr continuousOn_const
      (fun _ _ ↦ simplexProjFin_mem 0) continuousOn_const hν
  refine ⟨K_lip, hK_nn, hsr, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hK_nn, hm_meas, hf0_int, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ m₁ m₂
  have hτT : τ ∈ Icc 0 G.horizon := ⟨hs.trans hτ.1, hτ.2.trans hr⟩
  let p₁ : EuclideanSpace ℝ (Fin d) := simplexProjFin m₁
  let p₂ : EuclideanSpace ℝ (Fin d) := simplexProjFin m₂
  have hp₁ : p₁ ∈ Convex.probSimplex (Fin d) := simplexProjFin_mem m₁
  have hp₂ : p₂ ∈ Convex.probSimplex (Fin d) := simplexProjFin_mem m₂
  have hp_dist : ‖p₁ - p₂‖ ≤ ‖m₁ - m₂‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      lipschitzWith_simplexProjFin.dist_le_mul m₁ m₂
  have hp₂_le (i : Fin d) : |p₂ i| ≤ 1 := by
    rw [abs_of_nonneg ((Convex.mem_probSimplex_iff.mp hp₂).1 i)]
    exact Convex.coord_le_one_of_mem_probSimplex hp₂ i
  rw [show f τ m₁ - f τ m₂ = WithLp.toLp 2 (fun j : Fin d ↦
      ∑ i : Fin d, (p₁ i * G.relaxedRateMatrix τ p₁ (ν τ) i j -
        p₂ i * G.relaxedRateMatrix τ p₂ (ν τ) i j)) by
    ext j
    simp only [f, PiLp.sub_apply, Finset.sum_sub_distrib]
    rfl]
  change ‖WithLp.toLp 2 (fun j : Fin d ↦
      ∑ i : Fin d, (p₁ i * G.relaxedRateMatrix τ p₁ (ν τ) i j -
        p₂ i * G.relaxedRateMatrix τ p₂ (ν τ) i j))‖ ≤
    (d : ℝ) * ((d : ℝ) * (C + (K : ℝ))) * ‖m₁ - m₂‖
  rw [mul_assoc]
  refine euclidean_norm_le_of_coord_le (by positivity) fun j ↦ ?_
  simp only
  calc |∑ i : Fin d, (p₁ i * G.relaxedRateMatrix τ p₁ (ν τ) i j -
          p₂ i * G.relaxedRateMatrix τ p₂ (ν τ) i j)|
    _ ≤ ∑ i : Fin d, |p₁ i * G.relaxedRateMatrix τ p₁ (ν τ) i j -
          p₂ i * G.relaxedRateMatrix τ p₂ (ν τ) i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (C + (K : ℝ)) * ‖m₁ - m₂‖ := Finset.sum_le_sum fun i _ ↦ by
        have hsplit : p₁ i * G.relaxedRateMatrix τ p₁ (ν τ) i j -
              p₂ i * G.relaxedRateMatrix τ p₂ (ν τ) i j =
            (p₁ i - p₂ i) * G.relaxedRateMatrix τ p₁ (ν τ) i j +
              p₂ i * (G.relaxedRateMatrix τ p₁ (ν τ) i j -
                G.relaxedRateMatrix τ p₂ (ν τ) i j) := by ring
        rw [hsplit]
        have hQi : |G.relaxedRateMatrix τ p₁ (ν τ) i j| ≤ C :=
          abs_relaxedRateMatrix_le hG hC hτT hp₁ (ν τ) i j
        have hQdiff : |G.relaxedRateMatrix τ p₁ (ν τ) i j -
              G.relaxedRateMatrix τ p₂ (ν τ) i j| ≤ (K : ℝ) * ‖p₁ - p₂‖ := by
          simp only [MeanFieldGame.relaxedRateMatrix_apply]
          have hmap₁ : Continuous fun u : U ↦
              ((⟨τ, hτT⟩ : Icc (0 : ℝ) G.horizon),
                (⟨p₁, hp₁⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
            continuous_const.prodMk (continuous_const.prodMk continuous_id)
          have hmap₂ : Continuous fun u : U ↦
              ((⟨τ, hτT⟩ : Icc (0 : ℝ) G.horizon),
                (⟨p₂, hp₂⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
            continuous_const.prodMk (continuous_const.prodMk continuous_id)
          have hci1 : Integrable (fun u : U ↦ G.rateMatrix τ p₁ u i j) (ν τ i : Measure U) :=
            integrable_of_continuous_prob ((hG.continuous_rateMatrix i j).comp hmap₁) (ν τ i)
          have hci2 : Integrable (fun u : U ↦ G.rateMatrix τ p₂ u i j) (ν τ i : Measure U) :=
            integrable_of_continuous_prob ((hG.continuous_rateMatrix i j).comp hmap₂) (ν τ i)
          rw [← integral_sub hci1 hci2]
          have h1 :
              ‖∫ u, (G.rateMatrix τ p₁ u i j - G.rateMatrix τ p₂ u i j) ∂(ν τ i : Measure U)‖ ≤
              ∫ u, ‖G.rateMatrix τ p₁ u i j - G.rateMatrix τ p₂ u i j‖ ∂(ν τ i : Measure U) :=
            norm_integral_le_integral_norm _
          rw [Real.norm_eq_abs] at h1
          have h2 : ∫ u, ‖G.rateMatrix τ p₁ u i j - G.rateMatrix τ p₂ u i j‖ ∂(ν τ i : Measure U) ≤
              ∫ _u, (K : ℝ) * ‖p₁ - p₂‖ ∂(ν τ i : Measure U) :=
            integral_mono (hci1.sub hci2).norm (integrable_const _) fun u ↦ by
              simpa only [Real.norm_eq_abs, Real.dist_eq, dist_eq_norm] using
                (hKQ τ hτT u i j).dist_le_mul p₁ hp₁ p₂ hp₂
          simpa only [integral_const, probReal_univ, one_smul] using h1.trans h2
        have hpi : |p₁ i - p₂ i| ≤ ‖p₁ - p₂‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p₁ - p₂) i
        calc |(p₁ i - p₂ i) * G.relaxedRateMatrix τ p₁ (ν τ) i j +
              p₂ i * (G.relaxedRateMatrix τ p₁ (ν τ) i j -
                G.relaxedRateMatrix τ p₂ (ν τ) i j)|
          _ ≤ |(p₁ i - p₂ i) * G.relaxedRateMatrix τ p₁ (ν τ) i j| +
                |p₂ i * (G.relaxedRateMatrix τ p₁ (ν τ) i j -
                  G.relaxedRateMatrix τ p₂ (ν τ) i j)| := abs_add_le _ _
          _ ≤ ‖p₁ - p₂‖ * C + 1 * ((K : ℝ) * ‖p₁ - p₂‖) := by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul hpi hQi (abs_nonneg _) (norm_nonneg _))
                (mul_le_mul (hp₂_le i) hQdiff (abs_nonneg _) zero_le_one)
          _ = (C + (K : ℝ)) * ‖p₁ - p₂‖ := by ring
          _ ≤ (C + (K : ℝ)) * ‖m₁ - m₂‖ := mul_le_mul_of_nonneg_left hp_dist (by positivity)
    _ = (d : ℝ) * ((C + (K : ℝ)) * ‖m₁ - m₂‖) := by simp
    _ = (d : ℝ) * (C + (K : ℝ)) * ‖m₁ - m₂‖ := by ring
/-- Existence of a solution `m` to the nonlinear forward Kolmogorov equation
`G.SolvesKolmogorovOn s r ν m` with initial distribution `m s = m₀ ∈ Σ^d`. -/
theorem MeanFieldGame.IsRegular.exists_solvesKolmogorovOn [NeZero d]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    ∃ m : ℝ → EuclideanSpace ℝ (Fin d),
      G.SolvesKolmogorovOn s r ν m ∧ m s = m₀ := by
  obtain ⟨K_lip, _, hf⟩ := caratheodory_nonlinearKolmogorov hG hs hsr hr hν
  let m := hf.forwardSol m₀
  have hm_cont : ContinuousOn m (Icc s r) := hf.continuousOn_forwardSol m₀
  have hm_s : m s = m₀ := hf.forwardSol_initial m₀
  have hm_eq := hf.forwardSol_eq_add_intervalIntegral m₀
  let pm : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ simplexProjFin (m τ)
  have hpm_cont : ContinuousOn pm (Icc s r) :=
    lipschitzWith_simplexProjFin.continuous.comp_continuousOn hm_cont
  have hpm_simp : ∀ τ ∈ Icc s r, pm τ ∈ Convex.probSimplex (Fin d) := fun τ _ ↦ simplexProjFin_mem _
  have h_proj_int : IntegrableOn (fun τ ↦ WithLp.toLp 2 (fun j : Fin d ↦
      ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i j)) (Icc s r) :=
    integrableOn_linearKolmogorov_rhs hG hs hsr hr hpm_cont hpm_simp hpm_cont hν
  have h_sum_simp : ∀ t ∈ Icc s r, ∑ j : Fin d, m t j = 1 := fun t ht ↦ by
    have h_ii : IntervalIntegrable (fun τ ↦ WithLp.toLp 2 (fun j : Fin d ↦
        ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i j)) volume s t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (h_proj_int.mono_set (Icc_subset_Icc_right ht.2))
    have hcoord (j : Fin d) : m t j = m s j +
        ∫ τ in s..t, ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i j := by
      have h1 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) (hm_eq t ht)
      rw [map_add, ← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm h_ii] at h1
      change m t j = m₀ j + ∫ τ in s..t,
        ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i j at h1
      simpa only [hm_s] using h1
    have hi_j (j : Fin d) : IntervalIntegrable (fun τ ↦
        ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i j) volume s t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
          (h_proj_int.mono_set (Icc_subset_Icc_right ht.2)))
    calc ∑ j : Fin d, m t j
      _ = ∑ j : Fin d, (m s j +
            ∫ τ in s..t, ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i j) :=
          Finset.sum_congr rfl fun j _ ↦ hcoord j
      _ = (∑ j : Fin d, m s j) +
            ∫ τ in s..t, ∑ j : Fin d,
              ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i j := by
          rw [Finset.sum_add_distrib, intervalIntegral.integral_finsetSum fun j _ ↦ hi_j j]
      _ = 1 + ∫ _τ in s..t, (0 : ℝ) := by
          rw [hm_s, (Convex.mem_probSimplex_iff.mp hm₀).2]
          congr 1
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Finset.sum_comm]
          have hτr : τ ∈ Icc s r := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hτ)
          have hQ := hG.isMarkovGenerator_relaxedRateMatrix ⟨hs.trans hτr.1, hτr.2.trans hr⟩
            (hpm_simp τ hτr) (ν τ)
          simp_rw [← Finset.mul_sum, hQ.row_sum, mul_zero, Finset.sum_const_zero]
      _ = 1 := by simp
  have h_proj_diff : ∀ τ ∈ Icc s r, ∀ k : Fin d,
      |m τ k - pm τ k| ≤ 2 * ∑ l : Fin d, max 0 (-m τ l) := by
    intro τ hτ k
    let x := m τ
    have hsum : ∑ l : Fin d, x l = 1 := h_sum_simp τ hτ
    let negsum : ℝ := ∑ l : Fin d, max 0 (-x l)
    let pospart : Fin d → ℝ := fun l ↦ max 0 (x l)
    have hneg_nn : 0 ≤ negsum := Finset.sum_nonneg fun l _ ↦ le_max_left 0 (-x l)
    have hpos_sum : ∑ l : Fin d, pospart l = 1 + negsum := by
      have hid : ∀ l : Fin d, pospart l - max 0 (-x l) = x l := fun l ↦ by
        dsimp only [pospart]
        rcases le_total (x l) 0 with hl | hl
        · rw [max_eq_left hl, max_eq_right (neg_nonneg.mpr hl)]; ring
        · rw [max_eq_right hl, max_eq_left (neg_nonpos.mpr hl)]; ring
      calc ∑ l : Fin d, pospart l
        _ = ∑ l : Fin d, (x l + max 0 (-x l)) :=
            Finset.sum_congr rfl fun l _ ↦ by linarith [hid l]
        _ = 1 + negsum := by rw [Finset.sum_add_distrib, hsum]
    have hpos_pos : 0 < 1 + negsum := by linarith
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun l ↦ pospart l / (1 + negsum))
    have hy_mem : y ∈ Convex.probSimplex (Fin d) := by
      refine Convex.mem_probSimplex_iff.mpr ⟨fun l ↦ div_nonneg (le_max_left 0 (x l)) hpos_pos.le,
        ?_⟩
      simp only [y, ← Finset.sum_div, hpos_sum, div_self hpos_pos.ne']
    let p := pm τ
    have h_inner_y := simplexProjFin_inner_le x hy_mem
    have hp_le_xy : ‖x - p‖ ≤ ‖x - y‖ := by
      have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        have hid : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * inner ℝ (x - p) (p - y) + ‖p - y‖ ^ 2 := by
          have := norm_add_sq_real (x - p) (p - y)
          rwa [sub_add_sub_cancel] at this
        have h_nonneg : 0 ≤ inner ℝ (x - p) (p - y) := by
          rw [show p - y = -(y - p) by abel, inner_neg_right, neg_nonneg]
          exact h_inner_y
        have hpy_nn : 0 ≤ ‖p - y‖ ^ 2 := sq_nonneg _
        linarith [hid, h_nonneg, hpy_nn]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [← sq] using hsq)
    have hxy_l1 : ∀ l : Fin d, |x l - y l| ≤
        max 0 (-x l) + (negsum / (1 + negsum)) * pospart l := fun l ↦ by
      dsimp only [y, PiLp.toLp_apply, pospart]
      rcases le_total (x l) 0 with hxl | hxl
      · rw [max_eq_left hxl, zero_div, sub_zero, max_eq_right (neg_nonneg.mpr hxl),
          abs_of_nonpos hxl, mul_zero, add_zero]
      · rw [max_eq_right hxl, max_eq_left (neg_nonpos.mpr hxl), zero_add]
        have hdiff : x l - x l / (1 + negsum) = (negsum / (1 + negsum)) * x l := by
          field_simp [hpos_pos.ne']; ring
        rw [hdiff, abs_of_nonneg (mul_nonneg (div_nonneg hneg_nn hpos_pos.le) hxl)]
    have hxy_norm : ‖x - y‖ ≤ 2 * negsum := by
      have hsq : ‖x - y‖ ≤ ∑ l : Fin d, |x l - y l| := by
        refine nonneg_le_nonneg_of_sq_le_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
        rw [← sq, ← sq, EuclideanSpace.real_norm_sq_eq]
        have hterm (l : Fin d) : (x l - y l) ^ 2 = |x l - y l| ^ 2 := (sq_abs _).symm
        simp_rw [PiLp.sub_apply, hterm]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun l _ ↦ abs_nonneg _
      have hsum_bd : ∑ l : Fin d, |x l - y l| ≤ 2 * negsum := by
        calc ∑ l : Fin d, |x l - y l|
          _ ≤ ∑ l : Fin d, (max 0 (-x l) + (negsum / (1 + negsum)) * pospart l) :=
              Finset.sum_le_sum fun l _ ↦ hxy_l1 l
          _ = negsum + (negsum / (1 + negsum)) * (1 + negsum) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpos_sum]
          _ = 2 * negsum := by field_simp [hpos_pos.ne']; ring
      exact hsq.trans hsum_bd
    have hpk : |x k - p k| ≤ ‖x - p‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - p) k
    exact hpk.trans (hp_le_xy.trans hxy_norm)
  have hm_pair := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hsr h_proj_int).mpr fun t ht ↦ by
      change m t = m s + _
      rw [hm_s]
      exact hm_eq t ht
  have hm_nonneg : ∀ t ∈ Icc s r, ∀ k : Fin d, 0 ≤ m t k := by
    obtain ⟨C, hC0, hC⟩ := hG.exists_rateMatrix_bound
    let φ : ℝ → ℝ := fun z ↦ (max 0 (-z)) ^ 2
    have hφ_deriv (z : ℝ) : HasDerivAt φ (-2 * max 0 (-z)) z := by
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · have hev : φ =ᶠ[𝓝 z] fun y : ℝ ↦ (-y) ^ 2 := by
          filter_upwards [Iio_mem_nhds hz] with y hy
          simp only [φ, max_eq_right (neg_nonneg.mpr hy.le)]
        have hsqd : HasDerivAt (fun y : ℝ ↦ (-y) * (-y)) ((-1) * (-z) + (-z) * (-1)) z :=
          ((hasDerivAt_id' z).neg).mul ((hasDerivAt_id' z).neg)
        have hsqd' : HasDerivAt (fun y : ℝ ↦ (-y) ^ 2) ((-1) * (-z) + (-z) * (-1)) z := by
          simpa only [← sq] using hsqd
        refine (hsqd'.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [max_eq_right (neg_nonneg.mpr hz.le)]; ring
      · have h0 : (-2 : ℝ) * max 0 (-0) = 0 := by simp
        rw [h0, hasDerivAt_iff_isLittleO_nhds_zero]
        refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
        simp only [φ, zero_add, neg_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sub_zero, smul_zero, Real.norm_eq_abs]
        rcases le_total h 0 with h0 | h0
        · rw [max_eq_right (neg_nonneg.mpr h0), abs_pow, abs_neg, sq]
          exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
        · rw [max_eq_left (neg_nonpos.mpr h0), zero_pow (by norm_num), abs_zero]
          exact mul_nonneg hε.le (abs_nonneg h)
      · have hev : φ =ᶠ[𝓝 z] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hz] with y hy
          have hmax0 : max 0 (-y) = 0 := max_eq_left (neg_nonpos.mpr (le_of_lt hy))
          simp only [φ, hmax0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        refine ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
        rw [max_eq_left (neg_nonpos.mpr hz.le), mul_zero]
    let w : ℝ → ℝ := fun t ↦ ∑ k : Fin d, φ (m t k)
    have hφ_cont : Continuous φ := (continuous_const.sup continuous_id.neg).pow 2
    have hw_cont : ContinuousOn w (Icc s r) :=
      continuousOn_finsetSum _ fun k _ ↦ hφ_cont.comp_continuousOn
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hm_cont)
    have hφ_ac (k : Fin d) : AbsolutelyContinuousOnInterval (fun t ↦ φ (m t k)) s r := by
      have hm_k_ac : AbsolutelyContinuousOnInterval (fun t ↦ m t k) s r :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).lipschitzWith.comp_absolutelyContinuousOnInterval
          hm_pair.1
      obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hm_cont)
      let M₀ : ℝ := max B₀ 0
      have hM₀_nn : 0 ≤ M₀ := le_max_right B₀ 0
      have h_lip : LipschitzOnWith ⟨2 * M₀, by positivity⟩ φ (Icc (-M₀) M₀) := by
        refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
        rw [Real.dist_eq, Real.dist_eq]
        have hab_sq : |φ a - φ b| = |max 0 (-a) - max 0 (-b)| * (max 0 (-a) + max 0 (-b)) := by
          dsimp only [φ]
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (le_max_left 0 (-a))
            (le_max_left 0 (-b))), mul_comm]
        have hmax_lip : |max 0 (-a) - max 0 (-b)| ≤ |a - b| := by
          have habs : |(-a) - (-b)| = |a - b| := by
            rw [show (-a) - (-b) = -(a - b) by ring, abs_neg]
          rw [← habs]
          rcases le_total (-a) 0 with ha0 | ha0 <;> rcases le_total (-b) 0 with hb0 | hb0
          · simp [max_eq_left ha0, max_eq_left hb0]
          · rw [max_eq_left ha0, max_eq_right hb0, zero_sub, abs_neg, abs_of_nonneg hb0,
              abs_of_nonpos (by linarith)]
            linarith
          · rw [max_eq_right ha0, max_eq_left hb0, sub_zero, abs_of_nonneg ha0,
              abs_of_nonneg (by linarith)]
            linarith
          · rw [max_eq_right ha0, max_eq_right hb0]
        have hsum_bd : max 0 (-a) + max 0 (-b) ≤ 2 * M₀ := by
          have ha_bd : max 0 (-a) ≤ M₀ := max_le hM₀_nn (by linarith [ha.1])
          have hb_bd : max 0 (-b) ≤ M₀ := max_le hM₀_nn (by linarith [hb.1])
          linarith
        rw [hab_sq]
        calc |max 0 (-a) - max 0 (-b)| * (max 0 (-a) + max 0 (-b))
          _ ≤ |a - b| * (2 * M₀) := mul_le_mul hmax_lip hsum_bd (add_nonneg (le_max_left 0 (-a))
              (le_max_left 0 (-b))) (abs_nonneg _)
          _ = 2 * M₀ * |a - b| := mul_comm _ _
      refine h_lip.comp_absolutelyContinuousOnInterval (fun t ht ↦ ?_) hm_k_ac
      rw [uIcc_of_le hsr] at ht
      have hmt := hB₀ t ht
      simp only [Function.comp_apply, Real.norm_eq_abs] at hmt
      exact abs_le.mp (hmt.trans (le_max_left B₀ 0))
    have hw_ac : AbsolutelyContinuousOnInterval w s r := by
      have hfin : ∀ t : Finset (Fin d),
          AbsolutelyContinuousOnInterval (fun τ ↦ ∑ k ∈ t, φ (m τ k)) s r := fun t ↦
        Finset.cons_induction
          (by
            simpa using
              (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval)
          (fun k s' hk ih ↦ ((hφ_ac k).add ih).congr fun τ _ ↦ by
            change φ (m τ k) + ∑ x ∈ s', φ (m τ x) = _
            rw [Finset.sum_cons hk]) t
      exact hfin Finset.univ
    let L : ℝ := 4 * (d : ℝ) * C
    have hgr : ∀ r' ∈ Icc s r, w r' ≤ 0 + ∫ τ in s..r', L * w τ := fun r' hr' ↦ by
      have hw_s : w s = 0 := by
        simp only [w, φ]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hmk : 0 ≤ m s k := by rw [hm_s]; exact (Convex.mem_probSimplex_iff.mp hm₀).1 k
        simp [max_eq_left (neg_nonpos.mpr hmk)]
      have hw_ac_r' : AbsolutelyContinuousOnInterval w s r' :=
        hw_ac.mono (by rw [uIcc_of_le hr'.1, uIcc_of_le hsr]; exact Icc_subset_Icc_right hr'.2)
      have h_ftc : w r' = ∫ τ in s..r', deriv w τ := by
        have := hw_ac_r'.integral_deriv_eq_sub
        linarith
      have h_rhs_int : IntervalIntegrable (fun τ ↦ L * w τ) volume s r' :=
        (continuousOn_const.mul
          (hw_cont.mono (Icc_subset_Icc_right hr'.2))).intervalIntegrable_of_Icc hr'.1
      rw [zero_add, h_ftc]
      refine intervalIntegral.integral_mono_ae_restrict hr'.1 hw_ac_r'.intervalIntegrable_deriv
        h_rhs_int ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr'.2) hm_pair.2,
        ae_restrict_mem measurableSet_Icc] with τ hdτ hτ
      have hτr : τ ∈ Icc s r := ⟨hτ.1, hτ.2.trans hr'.2⟩
      have hd_w : HasDerivAt w
          (∑ k : Fin d, (-2 * max 0 (-m τ k)) *
            (∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k)) τ :=
        HasDerivAt.fun_sum fun k _ ↦ by
          have hk := (hφ_deriv (m τ k)).comp τ
            ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt τ hdτ)
          exact hk.congr_deriv rfl
      rw [hd_w.deriv]
      have hQτ := hG.isMarkovGenerator_relaxedRateMatrix ⟨hs.trans hτr.1, hτr.2.trans hr⟩
        (hpm_simp τ hτr) (ν τ)
      have hpm_nn : ∀ i : Fin d, 0 ≤ pm τ i := (Convex.mem_probSimplex_iff.mp (hpm_simp τ hτr)).1
      have hterm_le (k : Fin d) : (-2 * max 0 (-m τ k)) *
            (∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k) ≤
          4 * C * max 0 (-m τ k) * ∑ l : Fin d, max 0 (-m τ l) := by
        rcases le_total 0 (m τ k) with hk_nn | hk_neg
        · simp [max_eq_left (neg_nonpos.mpr hk_nn)]
        · have hneg_pos : 0 ≤ max 0 (-m τ k) := le_max_left 0 (-m τ k)
          have hpm_le : pm τ k ≤ 2 * ∑ l : Fin d, max 0 (-m τ l) := by
            have h1 := h_proj_diff τ hτr k
            have h2 := (abs_le.mp h1).1
            linarith
          have hsplit : ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k =
              pm τ k * G.relaxedRateMatrix τ (pm τ) (ν τ) k k +
                ∑ i ∈ Finset.univ.erase k, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k :=
            (Finset.add_sum_erase Finset.univ
              (fun i ↦ pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k)
              (Finset.mem_univ k)).symm
          have hoff_nn : 0 ≤ ∑ i ∈ Finset.univ.erase k,
              pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k :=
            Finset.sum_nonneg fun i hi ↦
              mul_nonneg (hpm_nn i) (hQτ.offDiag (Finset.ne_of_mem_erase hi))
          have hdiag_le : -(pm τ k * G.relaxedRateMatrix τ (pm τ) (ν τ) k k) ≤
              C * (2 * ∑ l : Fin d, max 0 (-m τ l)) := by
            have hneg_q : -G.relaxedRateMatrix τ (pm τ) (ν τ) k k ≤ C :=
              (neg_le_abs _).trans (abs_relaxedRateMatrix_le hG hC
                ⟨hs.trans hτr.1, hτr.2.trans hr⟩ (hpm_simp τ hτr) (ν τ) k k)
            calc -(pm τ k * G.relaxedRateMatrix τ (pm τ) (ν τ) k k)
              _ = pm τ k * (-G.relaxedRateMatrix τ (pm τ) (ν τ) k k) := by ring
              _ ≤ (2 * ∑ l : Fin d, max 0 (-m τ l)) * C :=
                  mul_le_mul hpm_le hneg_q (by linarith [hQτ.diag_nonpos k]) (by positivity)
              _ = C * (2 * ∑ l : Fin d, max 0 (-m τ l)) := by ring
          calc (-2 * max 0 (-m τ k)) *
                (∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k)
            _ = 2 * max 0 (-m τ k) * (-(pm τ k * G.relaxedRateMatrix τ (pm τ) (ν τ) k k) -
                  ∑ i ∈ Finset.univ.erase k, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k) := by
                rw [hsplit]; ring
            _ ≤ 2 * max 0 (-m τ k) * (C * (2 * ∑ l : Fin d, max 0 (-m τ l))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                linarith
            _ = 4 * C * max 0 (-m τ k) * ∑ l : Fin d, max 0 (-m τ l) := by ring
      have hcs : (∑ l : Fin d, max 0 (-m τ l)) ^ 2 ≤ (d : ℝ) * w τ := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
          (fun l : Fin d ↦ max 0 (-m τ l))
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, w, φ] using hsq
      calc ∑ k : Fin d, (-2 * max 0 (-m τ k)) *
            (∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k)
        _ ≤ ∑ k : Fin d, 4 * C * max 0 (-m τ k) * ∑ l : Fin d, max 0 (-m τ l) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = 4 * C * (∑ l : Fin d, max 0 (-m τ l)) ^ 2 := by
            let s0 : ℝ := ∑ l : Fin d, max 0 (-m τ l)
            calc ∑ k : Fin d, 4 * C * max 0 (-m τ k) * s0
              _ = ∑ k : Fin d, (4 * C * s0) * max 0 (-m τ k) :=
                  Finset.sum_congr rfl fun k _ ↦ by ring
              _ = (4 * C * s0) * s0 := (Finset.mul_sum Finset.univ (fun k ↦ max 0 (-m τ k)) _).symm
              _ = 4 * C * s0 ^ 2 := by ring
        _ ≤ 4 * C * ((d : ℝ) * w τ) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = L * w τ := by dsimp only [L]; ring
    have hw_le : ∀ t ∈ Icc s r, w t ≤ 0 := fun t ht ↦ by
      simpa only [zero_mul] using ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
        hw_cont (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (Eventually.of_forall fun _ ↦ by positivity) hgr t ht
    intro t ht k
    have hφ_le : φ (m t k) ≤ 0 :=
      (Finset.single_le_sum (f := fun l ↦ φ (m t l)) (fun l _ ↦ sq_nonneg _)
        (Finset.mem_univ k)).trans (hw_le t ht)
    have hmax_le : max 0 (-m t k) ≤ 0 := by
      by_contra hpos; push Not at hpos; linarith [sq_pos_of_pos hpos]
    linarith [le_max_right 0 (-m t k)]
  have hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d) := fun t ht ↦
    Convex.mem_probSimplex_iff.mpr ⟨hm_nonneg t ht, h_sum_simp t ht⟩
  refine ⟨m, ⟨hm_cont, hm_simp, fun t ht j ↦ ?_⟩, hm_s⟩
  have h_ii : IntervalIntegrable (fun τ ↦ WithLp.toLp 2 (fun k : Fin d ↦
      ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k)) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (h_proj_int.mono_set (Icc_subset_Icc_right ht.2))
  have h1 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) (hm_eq t ht)
  rw [map_add, ← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm h_ii] at h1
  have hcong : (∫ τ in s..t, (EuclideanSpace.proj (𝕜 := ℝ) j) (WithLp.toLp 2 (fun k : Fin d ↦
      ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i k))) =
      ∫ τ in s..t, ∑ i : Fin d, m τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτr : τ ∈ Icc s r := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hτ)
      have hpm_eq : pm τ = m τ := simplexProjFin_eq_self (hm_simp τ hτr)
      change ∑ i : Fin d, pm τ i * G.relaxedRateMatrix τ (pm τ) (ν τ) i j = _
      simp only [hpm_eq]
  change m t j = m₀ j + _ at h1
  rw [h1, hm_s, hcong]
/-- Uniqueness of solutions to the nonlinear forward Kolmogorov equation on `[s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesKolmogorovOn_eqOn [NeZero d]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    {m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d)} (h₁ : G.SolvesKolmogorovOn s r ν m₁)
    (h₂ : G.SolvesKolmogorovOn s r ν m₂) (hinit : m₁ s = m₂ s) :
    EqOn m₁ m₂ (Icc s r) := by
  obtain ⟨K_lip, _, hf⟩ := caratheodory_nonlinearKolmogorov hG hs hsr hr hν
  have hsol_vec (m : ℝ → EuclideanSpace ℝ (Fin d)) (hm : G.SolvesKolmogorovOn s r ν m)
      (hms : m s = m₁ s) :
      ∀ t ∈ Icc s r, m t = m₁ s + ∫ τ in s..t, WithLp.toLp 2 (fun j : Fin d ↦
        ∑ i : Fin d, (simplexProjFin (m τ)) i *
          G.relaxedRateMatrix τ (simplexProjFin (m τ)) (ν τ) i j) := by
    have heq := linearKolmogorov_eq_integral_vec hG hs hsr hr hm.1 hm.2.1 hν hm.1 hm.2.2
    intro t ht; rw [heq t ht, hms]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτr : τ ∈ Icc s r := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hτ)
    have hp : simplexProjFin (m τ) = m τ := simplexProjFin_eq_self (hm.2.1 τ hτr)
    simp only [hp]
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := m₁ s) h₁.1 (hsol_vec m₁ h₁ rfl)).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := m₁ s) h₂.1
      (hsol_vec m₂ h₂ hinit.symm)).symm

omit [MeasurableSpace U] [BorelSpace U] in
private lemma caratheodory_bellman {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d)) :
    ∃ L : ℝ≥0,
      ODE.IsCaratheodoryLipschitzOn
        (fun τ (φ : EuclideanSpace ℝ (Fin d)) ↦
          if τ ∈ Icc s r then -G.hamiltonian τ (m τ) φ else 0)
        s r (fun _ ↦ (L : ℝ)) := by
  obtain ⟨L, hL⟩ := hG.exists_lipschitzWith_hamiltonian
  let f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun τ φ ↦
    if τ ∈ Icc s r then -G.hamiltonian τ (m τ) φ else 0
  have hf_contOn (φ : EuclideanSpace ℝ (Fin d)) : ContinuousOn (fun τ ↦ f τ φ) (Icc s r) := by
    have hcongr : EqOn (fun τ ↦ f τ φ) (fun τ ↦ -G.hamiltonian τ (m τ) φ) (Icc s r) :=
      fun τ hτ ↦ ite_eq_left hτ
    refine ContinuousOn.congr ?_ hcongr
    rw [continuousOn_iff_continuous_domRestrict]
    let pair : Icc s r → Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) :=
      fun τ ↦ (⟨τ.1, ⟨hs.trans τ.2.1, τ.2.2.trans hr⟩⟩, ⟨m τ.1, hm_simp τ.1 τ.2⟩, φ)
    have hpair_cont : Continuous pair :=
      (continuous_subtype_val.subtype_mk _).prodMk
        (((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _).prodMk
          continuous_const)
    exact (hG.continuous_hamiltonian.comp hpair_cont).neg
  refine ⟨L, hsr, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ L.coe_nonneg,
    fun φ ↦ (hf_contOn φ).aestronglyMeasurable measurableSet_Icc,
    (hf_contOn 0).integrableOn_Icc, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ φ₁ φ₂
  simp only [ite_eq_left hτ, neg_sub_neg, norm_sub_rev]
  simpa only [dist_eq_norm] using
    (hL τ ⟨hs.trans hτ.1, hτ.2.trans hr⟩ (m τ) (hm_simp τ hτ)).dist_le_mul φ₁ φ₂

omit [MeasurableSpace U] [BorelSpace U] in
/-- Existence of a solution `φ` to the backward Bellman equation `G.SolvesBellmanOn s r m φ`
with prescribed terminal value `φ r = φ_r`. -/
theorem MeanFieldGame.IsRegular.exists_solvesBellmanOn {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (φ_r : EuclideanSpace ℝ (Fin d)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin d), G.SolvesBellmanOn s r m φ ∧ φ r = φ_r := by
  obtain ⟨L, hf⟩ := caratheodory_bellman hG hs hsr hr hm_cont hm_simp
  let φ := hf.backwardSol φ_r
  refine ⟨φ, ⟨hf.continuousOn_backwardSol φ_r, fun t ht ↦ ?_⟩, hf.backwardSol_terminal φ_r⟩
  have hcong : (∫ τ in t..r, if τ ∈ Icc s r then -G.hamiltonian τ (m τ) (φ τ) else 0) =
      -∫ τ in t..r, G.hamiltonian τ (m τ) (φ τ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [ite_eq_left (Icc_subset_Icc_left ht.1 (uIcc_of_le ht.2 ▸ hτ))]
  have hback : φ t = φ_r - ∫ τ in t..r,
      if τ ∈ Icc s r then -G.hamiltonian τ (m τ) (φ τ) else 0 :=
    hf.backwardSol_eq_sub_intervalIntegral φ_r t ht
  have hterm : φ r = φ_r := hf.backwardSol_terminal φ_r
  rw [hback, hcong, sub_neg_eq_add, hterm]

omit [MeasurableSpace U] [BorelSpace U] in
/-- Uniqueness of solutions to the backward Bellman equation on `[s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesBellmanOn_eqOn {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m φ₁ φ₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (h₁ : G.SolvesBellmanOn s r m φ₁) (h₂ : G.SolvesBellmanOn s r m φ₂)
    (hterm : φ₁ r = φ₂ r) :
    EqOn φ₁ φ₂ (Icc s r) := by
  obtain ⟨L, hf⟩ := caratheodory_bellman hG hs hsr hr hm_cont hm_simp
  have hback (φ : ℝ → EuclideanSpace ℝ (Fin d)) (hφ : G.SolvesBellmanOn s r m φ)
      (hφr : φ r = φ₁ r) :
      ∀ t ∈ Icc s r, φ t = φ₁ r - ∫ τ in t..r,
        if τ ∈ Icc s r then -G.hamiltonian τ (m τ) (φ τ) else 0 := fun t ht ↦ by
    have hcong : (∫ τ in t..r, if τ ∈ Icc s r then -G.hamiltonian τ (m τ) (φ τ) else 0) =
        -∫ τ in t..r, G.hamiltonian τ (m τ) (φ τ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      simp only [ite_eq_left (Icc_subset_Icc_left ht.1 (uIcc_of_le ht.2 ▸ hτ))]
    rw [hcong, sub_neg_eq_add, ← hφr, hφ.2 t ht]
  exact (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := φ₁ r) h₁.1
    (hback φ₁ h₁ rfl)).trans (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := φ₁ r) h₂.1
      (hback φ₂ h₂ hterm.symm)).symm

omit [MeasurableSpace U] [BorelSpace U] in
/-- Continuity of `τ ↦ G.hamiltonian τ (m τ) (φ τ)` on `[s, r]` whenever `m, φ` are continuous
and `m` stays in `Convex.probSimplex (Fin d)`. -/
theorem MeanFieldGame.IsRegular.continuousOn_hamiltonian_comp {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hφ_cont : ContinuousOn φ (Icc s r)) :
    ContinuousOn (fun τ ↦ G.hamiltonian τ (m τ) (φ τ)) (Icc s r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let pair : Icc s r → Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
      EuclideanSpace ℝ (Fin d) :=
    fun τ ↦ (⟨τ.1, ⟨hs.trans τ.2.1, τ.2.2.trans hr⟩⟩, ⟨m τ.1, hm_simp τ.1 τ.2⟩, φ τ.1)
  have hpair_cont : Continuous pair :=
    (continuous_subtype_val.subtype_mk _).prodMk
      (((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _).prodMk
        (continuousOn_iff_continuous_domRestrict.mp hφ_cont))
  exact hG.continuous_hamiltonian.comp hpair_cont

omit [MeasurableSpace U] [BorelSpace U] in
/-- When `0 ≤ s`, `r ≤ G.horizon`, and `m` is continuous on `[s, r]` with values in `Σ^d`,
`G.SolvesBellmanOn s r m φ` is equivalent to `φ` having derivative
`-G.hamiltonian t (m t) (φ t)` within `[s, r]` at every `t ∈ [s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesBellmanOn_iff_hasDerivWithinAt {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d)) :
    G.SolvesBellmanOn s r m φ ↔
      ∀ t ∈ Icc s r, HasDerivWithinAt φ (-G.hamiltonian t (m t) (φ t)) (Icc s r) t := by
  constructor
  · rintro ⟨hφ_cont, hφ_eq⟩ t ht
    have hH_cont := hG.continuousOn_hamiltonian_comp hs hr hm_cont hm_simp hφ_cont
    have hH_int : IntervalIntegrable (fun τ ↦ G.hamiltonian τ (m τ) (φ τ)) volume t r :=
      (hH_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have h_ftc : HasDerivWithinAt (fun u ↦ ∫ τ in u..r, G.hamiltonian τ (m τ) (φ τ))
        (-G.hamiltonian t (m t) (φ t)) (Icc s r) t := by
      have : Fact (t ∈ Icc s r) := ⟨ht⟩
      exact intervalIntegral.integral_hasDerivWithinAt_left hH_int
        (hH_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hH_cont t ht)
    have h_ftc2 : HasDerivWithinAt (fun u ↦ φ r + ∫ τ in u..r, G.hamiltonian τ (m τ) (φ τ))
        (-G.hamiltonian t (m t) (φ t)) (Icc s r) t :=
      ((hasDerivWithinAt_const t (Icc s r) (φ r)).add h_ftc).congr_deriv (zero_add _)
    exact h_ftc2.congr (fun u hu ↦ hφ_eq u hu) (hφ_eq t ht)
  · intro hderiv
    have hφ_cont : ContinuousOn φ (Icc s r) := fun t ht ↦
      (hderiv t ht).continuousWithinAt
    have hH_cont := hG.continuousOn_hamiltonian_comp hs hr hm_cont hm_simp hφ_cont
    refine ⟨hφ_cont, fun t ht ↦ ?_⟩
    have h_ii : IntervalIntegrable (fun τ ↦ -G.hamiltonian τ (m τ) (φ τ)) volume t r :=
      (hH_cont.neg.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.2
      (hφ_cont.mono (Icc_subset_Icc_left ht.1))
      (fun τ hτ ↦ by
        have hτsr : τ ∈ Icc s r := ⟨ht.1.trans hτ.1.le, hτ.2.le⟩
        have hnhds : Icc s r ∈ 𝓝[Ioi τ] τ :=
          ordConnected_Icc.mem_nhdsGT hτsr ⟨ht.1.trans ht.2, le_rfl⟩ hτ.2
        exact (hderiv τ hτsr).mono_of_mem_nhdsWithin hnhds)
      h_ii
    rw [intervalIntegral.integral_neg] at hftc
    calc φ t
      _ = φ r - (φ r - φ t) := (sub_sub_cancel (φ r) (φ t)).symm
      _ = φ r - (-∫ τ in t..r, G.hamiltonian τ (m τ) (φ τ)) := by rw [hftc]
      _ = φ r + ∫ τ in t..r, G.hamiltonian τ (m τ) (φ τ) := sub_neg_eq_add _ _

omit [MeasurableSpace U] [BorelSpace U] in
/-- A Bellman solution on `[s, r]` (`s ≤ r`) is absolutely continuous on `[s, r]` and satisfies
`HasDerivAt φ (-G.hamiltonian t (m t) (φ t)) t` for a.e. `t ∈ [s, r]`. -/
theorem MeanFieldGame.IsRegular.bellman_absolutelyContinuousOnInterval_and_ae_hasDerivAt
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {m φ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hφ : G.SolvesBellmanOn s r m φ) :
    AbsolutelyContinuousOnInterval φ s r ∧
      ∀ᵐ t ∂volume.restrict (Icc s r), HasDerivAt φ (-G.hamiltonian t (m t) (φ t)) t := by
  have hH_int : IntegrableOn (fun τ ↦ -G.hamiltonian τ (m τ) (φ τ)) (Icc s r) :=
    (hG.continuousOn_hamiltonian_comp hs hr hm_cont hm_simp hφ.1).neg.integrableOn_Icc
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    hsr hH_int).mpr fun t ht ↦ ?_
  rw [intervalIntegral.integral_neg, sub_neg_eq_add]; exact hφ.2 t ht
/-- Equivalence between `IsOptimalRelaxedControl` and pointwise a.e. argmax over
`ProbabilityMeasure U`. -/
theorem MeanFieldGame.IsRegular.isOptimalRelaxedControl_iff_ae_argmax_probabilityMeasure
    [Nonempty U] {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_simp : ∀ t ∈ Icc t₀ G.horizon,
      m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsOptimalRelaxedControl t₀ m φ ν ↔
      ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), ∀ i : Fin d,
        ∀ μ : ProbabilityMeasure U,
          ∑ j : Fin d, (∫ u, G.rateMatrix t (m t) u i j ∂(μ : Measure U)) * φ t j +
            ∫ u, G.runningPayoff t i (m t) u ∂(μ : Measure U) ≤
          ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
            G.relaxedRunningPayoff t (m t) (ν t) i := by
  constructor
  · intro hopt
    filter_upwards [hopt, ae_restrict_mem measurableSet_Icc] with t ht htI i μ
    rw [ht i]
    exact hG.relaxed_hamiltonian_le_hamiltonianCoord ⟨ht₀.trans htI.1, htI.2⟩ (hm_simp t htI)
      (φ t) (fun _ ↦ μ) i
  · intro hmax
    filter_upwards [hmax, ae_restrict_mem measurableSet_Icc] with t ht htI i
    have htT : t ∈ Icc 0 G.horizon := ⟨ht₀.trans htI.1, htI.2⟩
    refine le_antisymm
      (hG.relaxed_hamiltonian_le_hamiltonianCoord htT (hm_simp t htI) (φ t) (ν t) i) ?_
    obtain ⟨μ₀, _, hμ₀⟩ := hG.exists_isGreatest_probabilityMeasure_hamiltonianCoord htT
      (hm_simp t htI) (φ t) i
    rw [← hμ₀]
    exact ht i μ₀

omit [BorelSpace U] in
/-- Equivalence between `IsOptimalRelaxedControl` and the a.e. differential optimality equation
`deriv φ t + WithLp.toLp 2 (fun i ↦ ∑ j, 𝒬_{i,j}(t, m t, ν t) φ_j(t)) + g(t, m t, ν t) = 0`
along a Bellman solution `φ`. -/
theorem MeanFieldGame.IsRegular.isOptimalRelaxedControl_iff_ae_deriv_eq
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ G.horizon)
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    (hφ : G.SolvesBellmanOn t₀ G.horizon m φ)
    {ν : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsOptimalRelaxedControl t₀ m φ ν ↔
      ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon),
        deriv φ t +
          WithLp.toLp 2 (fun i : Fin d ↦
            ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j) +
          G.relaxedRunningPayoff t (m t) (ν t) = 0 := by
  have hderiv := (hG.bellman_absolutelyContinuousOnInterval_and_ae_hasDerivAt
    ht₀ ht₀T le_rfl hm_cont hm_simp hφ).2
  constructor
  · intro hopt
    filter_upwards [hopt, hderiv] with t hopt_t hderiv_t
    ext i
    rw [hderiv_t.deriv]
    simp only [PiLp.add_apply, PiLp.neg_apply, MeanFieldGame.hamiltonian_apply, PiLp.zero_apply]
    linarith [hopt_t i]
  · intro heq
    filter_upwards [heq, hderiv] with t heq_t hderiv_t i
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq_t
    rw [hderiv_t.deriv] at hcoord
    simp only [PiLp.add_apply, PiLp.neg_apply, MeanFieldGame.hamiltonian_apply,
      PiLp.zero_apply] at hcoord
    linarith

end WellPosednessAndEquivalences

end Papers.arxiv_2103_07493
