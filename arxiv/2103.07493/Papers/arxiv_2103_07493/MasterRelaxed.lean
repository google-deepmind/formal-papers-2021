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
public import Papers.arxiv_2103_07493.MasterClassical
public import Papers.arxiv_2103_07493.RelaxedInclusion

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.MeasureTheory.Constructions.SuslinSpace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_07493.WellPosedness
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Smooth Solutions of the Relaxed Master Equation and Value Multifunctions

Derivation of a relaxed MFG solution and singleton value multifunction from a smooth solution
`Φ` of the relaxed multivalued master equation (``), together with the
counterexample (`twoStateMasterValueShifted`) showing that omitting the terminal condition
`Φ(T, μ) = σ(μ)` in `` allows non-value solutions, and the joint
non-vacuity witness on `twoStateMasterMFG` (`twoStateMasterValue`). All proofs use standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2103_07493.`
  `MeanFieldGame.IsRegular.isMFGSolutionWith_of_isSmoothRelaxedMasterSolution`
* `Papers.arxiv_2103_07493.`
  `MeanFieldGame.IsRegular.isValueMultifunction_singleton_of_isSmoothRelaxedMasterSolution`
* `Papers.arxiv_2103_07493.twoStateMasterValueShifted`
* `Papers.arxiv_2103_07493.isPrintedSmoothRelaxedMasterSolution_twoStateMasterValueShifted`
* `Papers.arxiv_2103_07493.not_isValueMultifunction_twoStateMasterValueShifted`
* `Papers.arxiv_2103_07493.isSmoothRelaxedMasterSolution_twoStateMasterValue`
* `Papers.arxiv_2103_07493.isValueMultifunction_singleton_twoStateMasterValue`

## Source correspondence

`averboukh_finite_mfg_b.tex`, Section ``
(lines 405–455): ``, ``,
``, ``, ``–
``.

## Formalization Notes

* In `` (lines 411–412), the printed definition omits the terminal
  boundary condition `Φ(T, μ) = σ(μ)`, whereas the proof of `` (line 451,
  ``) uses `Φ(T, m(T)) = σ(m(T))`. Shifting `twoStateMasterValue` by
  the constant vector `(1, 1)` yields `twoStateMasterValueShifted`, which satisfies
  `IsPrintedSmoothRelaxedMasterSolution` on `twoStateMasterMFG` while failing
  `IsValueMultifunction` (`not_isValueMultifunction_twoStateMasterValueShifted`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Value multifunction from a smooth relaxed master solution (``) -/

section ValueMultifunctionOfSmoothRelaxedMaster

private lemma integrable_of_continuous_prob {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] [NormedAddCommGroup E]
    {f : U → E} (hf : Continuous f) (μ : ProbabilityMeasure U) : Integrable f (μ : Measure U) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_integral_pair {U : Type*} [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] :
    Continuous fun p : C(U, ℝ) × ProbabilityMeasure U ↦ ∫ u, p.1 u ∂(p.2 : Measure U) := by
  rw [continuous_iff_continuousAt]; rintro ⟨f₀, μ₀⟩; rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hμ := (Metric.tendsto_nhds.mp ((ProbabilityMeasure.continuous_integral_continuousMap
    f₀).continuousAt (x := μ₀))) (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds f₀ (half_pos hε)) hμ] with ⟨f, μ⟩ hp
  have hp2 : |∫ u, f₀ u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2 := hp.2
  have hdiff : |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ : Measure U)| < ε / 2 := by
    rcases isEmpty_or_nonempty U with _ | _
    · simp [Measure.eq_zero_of_isEmpty (μ : Measure U), half_pos hε]
    · have hi1 := integrable_of_continuous_prob f.continuous μ
      have hi2 := integrable_of_continuous_prob f₀.continuous μ
      rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_lt (lt_of_le_of_lt ?_ hp.1)
      simpa only [integral_const, probReal_univ, one_smul, Pi.sub_apply] using integral_mono
        (hi1.sub hi2).norm (integrable_const _) fun u ↦ by
          simpa only [Real.norm_eq_abs, Real.dist_eq, Pi.sub_apply] using
            ContinuousMap.dist_apply_le_dist (f := f) (g := f₀) u
  change |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε
  exact (abs_sub_le _ (∫ u, f₀ u ∂(μ : Measure U)) _).trans_lt (by linarith)

private lemma continuous_integral_curried {α U : Type*} [TopologicalSpace α] [TopologicalSpace U]
    [CompactSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] {F : α × U → ℝ}
    (hF : Continuous F) :
    Continuous fun p : α × ProbabilityMeasure U ↦ ∫ u, F (p.1, u) ∂(p.2 : Measure U) :=
  continuous_integral_pair.comp
    (((⟨F, hF⟩ : C(α × U, ℝ)).curry.continuous.comp continuous_fst).prodMk continuous_snd)

/-- From any regular game `G`, smooth solution `Φ` of the relaxed master equation (including
`Φ(T, μ) = σ(μ)`), initial time `t₀ ∈ [0, T]`, and initial distribution `m₀ ∈ Σ^d`, Filippov
measurable selection on `m'(t) ∈ 𝒪^#(t, m(t))` constructs a witnessed relaxed MFG solution
`(φ, m, ν)` with `φ t = Φ (t, m t)` on `[t₀, T]` and `m t₀ = m₀`. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_of_isSmoothRelaxedMasterSolution
    {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : G.IsSmoothRelaxedMasterSolution Φ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d), ∃ ν : ℝ → Fin d → ProbabilityMeasure U,
      G.IsMFGSolutionWith t₀ m₀ φ m ν ∧ φ t₀ = Φ (t₀, m₀) ∧ m t₀ = m₀ ∧
        ∀ t ∈ Icc t₀ G.horizon, φ t = Φ (t, m t) := by
  have : NeZero d := ⟨fun hd ↦ by subst hd; simpa using (Convex.mem_probSimplex_iff.mp hm₀).2⟩
  have : Nonempty U := by
    obtain ⟨_, ⟨ν₀, -, -⟩, -⟩ := hΦ.2.1 t₀ ht₀ m₀ hm₀
    exact (ν₀ 0).nonempty
  rcases ht₀.2.eq_or_lt with rfl | ht₀_lt
  · let m : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ m₀
    let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Φ (t, m t)
    let ν : ℝ → Fin d → ProbabilityMeasure U :=
      fun _ _ ↦ MeasureTheory.diracProba (Classical.arbitrary U)
    refine ⟨φ, m, ν, ?_, rfl, rfl, fun _ _ ↦ rfl⟩
    refine MeanFieldGame.isMFGSolutionWith_iff.mpr ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · exact isRelaxedStrategyOn_iff_measurable.mpr fun _ ↦ measurable_const
    · refine MeanFieldGame.solvesKolmogorovOn_iff.mpr
        (MeanFieldGame.solvesLinearKolmogorovOn_iff.mpr ⟨continuousOn_const, fun _ _ ↦ hm₀, ?_⟩)
      intro t ht j
      have hteq : t = G.horizon := le_antisymm ht.2 ht.1
      subst hteq
      simp [m]
    · refine MeanFieldGame.solvesBellmanOn_iff.mpr ⟨?_, fun t ht ↦ ?_⟩
      · rw [Icc_self]; exact continuousOn_singleton φ G.horizon
      · have hteq : t = G.horizon := le_antisymm ht.2 ht.1
        subst hteq
        simp
    · exact hΦ.2.2 m₀ hm₀
    · exact MeanFieldGame.isOptimalRelaxedControl_iff.mpr <| by
        simp [Icc_self, Measure.restrict_singleton]
  · obtain ⟨m, hm_init, hm_simp, hm_ac, hm_ae⟩ :=
      hG.exists_diffInclusion_sol_relaxedMasterDriftSet hΦ ⟨ht₀.1, ht₀_lt⟩ hm₀
    have hm_cont : ContinuousOn m (Icc t₀ G.horizon) := uIcc_of_le ht₀.2 ▸ hm_ac.continuousOn
    let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Φ (t, m t)
    have hφ_cont : ContinuousOn φ (Icc t₀ G.horizon) :=
      hΦ.1.continuousOn.comp (continuousOn_id.prodMk hm_cont)
        fun t ht ↦ ⟨⟨ht₀.1.trans ht.1, ht.2⟩, hm_simp t ht⟩
    let T := Icc t₀ G.horizon
    let μ : Measure T := Measure.comap Subtype.val volume
    have hμ_fin : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      rw [comap_subtype_coe_apply measurableSet_Icc volume Set.univ, image_univ, Subtype.range_coe]
      exact measure_Icc_lt_top
    have : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
    let X := Fin d → ProbabilityMeasure U
    have : Nonempty X := ⟨fun _ ↦ MeasureTheory.diracProba (Classical.arbitrary U)⟩
    let Y := EuclideanSpace ℝ (Fin d)
    have hT_cont : Continuous fun t : T ↦
        (⟨t.1, ⟨ht₀.1.trans t.2.1, t.2.2⟩⟩ : Icc (0 : ℝ) G.horizon) :=
      continuous_subtype_val.subtype_mk _
    have hm_sub_cont : Continuous fun t : T ↦
        (⟨m t.1, hm_simp t.1 t.2⟩ : ↥(Convex.probSimplex (Fin d))) :=
      (continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _
    have hφ_sub_cont : Continuous fun t : T ↦ φ t.1 :=
      continuousOn_iff_continuous_domRestrict.mp hφ_cont
    have hpmu : Continuous fun q : T × U ↦
        ((⟨q.1.1, ⟨ht₀.1.trans q.1.2.1, q.1.2.2⟩⟩ : Icc (0 : ℝ) G.horizon),
          (⟨m q.1.1, hm_simp q.1.1 q.1.2⟩ : ↥(Convex.probSimplex (Fin d))), q.2) :=
      (hT_cont.comp continuous_fst).prodMk
        ((hm_sub_cont.comp continuous_fst).prodMk continuous_snd)
    have hQ_cont (i j : Fin d) : Continuous fun p : T × X ↦
        G.relaxedRateMatrix p.1.1 (m p.1.1) p.2 i j :=
      (continuous_integral_curried ((hG.continuous_rateMatrix i j).comp hpmu)).comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have hg_cont (i : Fin d) : Continuous fun p : T × X ↦
        G.relaxedRunningPayoff p.1.1 (m p.1.1) p.2 i :=
      (continuous_integral_curried ((hG.continuous_runningPayoff i).comp hpmu)).comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have hH_cont (i : Fin d) : Continuous fun p : T × X ↦
        G.hamiltonianCoord p.1.1 (m p.1.1) (φ p.1.1) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp <|
        hG.continuous_hamiltonian.comp <|
          (hT_cont.comp continuous_fst).prodMk
            ((hm_sub_cont.comp continuous_fst).prodMk (hφ_sub_cont.comp continuous_fst))
    let U_set : T → Set X := fun t ↦ {ν : X | ∀ i : Fin d,
      ∑ j : Fin d, G.relaxedRateMatrix t.1 (m t.1) ν i j * φ t.1 j +
        G.relaxedRunningPayoff t.1 (m t.1) ν i = G.hamiltonianCoord t.1 (m t.1) (φ t.1) i}
    have hU_closed : IsClosed (SetValuedMap.graph U_set) := by
      have heq : SetValuedMap.graph U_set = ⋂ i : Fin d, {p : T × X |
          ∑ j : Fin d, G.relaxedRateMatrix p.1.1 (m p.1.1) p.2 i j * φ p.1.1 j +
            G.relaxedRunningPayoff p.1.1 (m p.1.1) p.2 i =
          G.hamiltonianCoord p.1.1 (m p.1.1) (φ p.1.1) i} := by
        ext ⟨t, ν⟩; simp [U_set, SetValuedMap.mem_graph_iff]
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_eq ?_ (hH_cont i)
      refine (continuous_finsetSum Finset.univ fun j _ ↦ (hQ_cont i j).mul ?_).add (hg_cont i)
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hφ_sub_cont.comp continuous_fst)
    let Φ_map : T × X → Y := fun p ↦
      WithLp.toLp 2 ((WithLp.ofLp (m p.1.1)) ᵥ* G.relaxedRateMatrix p.1.1 (m p.1.1) p.2)
    have hΦ_cont : Continuous Φ_map := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
      continuous_finsetSum Finset.univ fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (continuous_subtype_val.comp (hm_sub_cont.comp continuous_fst))).mul (hQ_cont i j)
    let g_deriv : T → Y := fun t ↦ deriv m t.1
    have hg_meas : Measurable g_deriv :=
      (measurable_deriv m).comp continuous_subtype_val.measurable
    have hmem_sub : ∀ᵐ t : T ∂μ, g_deriv t ∈ (fun x ↦ Φ_map (t, x)) '' U_set t := by
      have hP : ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), ∃ ν : X, (∀ i : Fin d,
          ∑ j : Fin d, G.relaxedRateMatrix t (m t) ν i j * φ t j +
            G.relaxedRunningPayoff t (m t) ν i = G.hamiltonianCoord t (m t) (φ t) i) ∧
          WithLp.toLp 2 ((WithLp.ofLp (m t)) ᵥ* G.relaxedRateMatrix t (m t) ν) = deriv m t := by
        filter_upwards [hm_ae] with t ⟨_, ht_drift⟩
        obtain ⟨ν, hν_opt, hν_eq⟩ := MeanFieldGame.mem_relaxedOptimalDriftSet_iff.mp ht_drift.1
        exact ⟨ν, hν_opt, hν_eq.symm⟩
      exact (ae_restrict_iff_subtype measurableSet_Icc).mp hP
    obtain ⟨ν_sub, hν_sub_meas, hν_sub_ae⟩ := MeasureTheory.exists_measurable_ae_filippov μ
      hU_closed.measurableSet hΦ_cont.measurable hg_meas.aemeasurable hmem_sub
    let ν : ℝ → Fin d → ProbabilityMeasure U := fun t ↦
      if ht : t ∈ Icc t₀ G.horizon then ν_sub ⟨t, ht⟩
      else fun _ ↦ MeasureTheory.diracProba (Classical.arbitrary U)
    have hQ_ae : ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon),
        (∀ i : Fin d, ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
          G.relaxedRunningPayoff t (m t) (ν t) i = G.hamiltonianCoord t (m t) (φ t) i) ∧
        WithLp.toLp 2 ((WithLp.ofLp (m t)) ᵥ* G.relaxedRateMatrix t (m t) (ν t)) =
          deriv m t := by
      refine (ae_restrict_iff_subtype measurableSet_Icc).mpr ?_
      filter_upwards [hν_sub_ae] with t ⟨ht_U, ht_eq⟩
      have hν_eq : ν t.1 = ν_sub t := dite_eq_left t.2
      exact ⟨fun i ↦ by rw [hν_eq]; exact ht_U i, by rw [hν_eq]; exact ht_eq⟩
    let drift : ℝ → Y := fun t ↦
      WithLp.toLp 2 ((WithLp.ofLp (m t)) ᵥ* G.relaxedRateMatrix t (m t) (ν t))
    obtain ⟨C, hC0, hC⟩ := hG.exists_rateMatrix_bound
    have h_int_deriv : IntegrableOn (deriv m) (Icc t₀ G.horizon) := by
      refine (integrableOn_const (C := (d : ℝ) * C) (hs := measure_Icc_lt_top.ne)).mono'
        (measurable_deriv m).aestronglyMeasurable ?_
      filter_upwards [hm_ae, ae_restrict_mem measurableSet_Icc] with t ⟨_, ht_drift⟩ ht_icc
      exact hG.norm_le_of_mem_relaxedOptimalDriftSet_of_le hC0 hC
        ⟨ht₀.1.trans ht_icc.1, ht_icc.2⟩ (hm_simp t ht_icc)
        (MeanFieldGame.mem_relaxedMasterDriftSet_iff.mp ht_drift).1
    have hdrift_int : IntegrableOn drift (Icc t₀ G.horizon) :=
      h_int_deriv.congr_fun_ae (hQ_ae.mono fun _ ht ↦ ht.2.symm)
    have hm_deriv_drift : ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), HasDerivAt m (drift t) t := by
      filter_upwards [hm_ae, hQ_ae] with t ⟨hdm, _⟩ ⟨_, hdeq⟩
      have hdeq' : deriv m t = drift t := hdeq.symm
      exact hdeq' ▸ hdm
    have hm_eq_vec :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        ht₀.2 hdrift_int).mp ⟨hm_ac, hm_deriv_drift⟩
    have hφ_ac : AbsolutelyContinuousOnInterval φ t₀ G.horizon :=
      hΦ.1.absolutelyContinuousOnInterval_comp ht₀.1 ht₀.2 le_rfl hm_ac hm_simp
    have hφ_chain := hΦ.1.ae_hasDerivAt_comp ht₀.1 ht₀.2 le_rfl hm_simp (hm_ae.mono fun _ h ↦ h.1)
    have hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon),
        HasDerivAt φ (-G.hamiltonian t (m t) (φ t)) t := by
      filter_upwards [hφ_chain, hm_ae] with t hdt ⟨_, ht_drift⟩
      have hinc := (MeanFieldGame.mem_relaxedMasterDriftSet_iff.mp ht_drift).2
      have heq : timeDeriv G.horizon Φ t (m t) +
          WithLp.toLp 2 ((WithLp.ofLp (deriv m t)) ᵥ* simplexMeasureDeriv Φ t (m t)) =
          -G.hamiltonian t (m t) (φ t) := by
        ext k
        have hk := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) hinc
        simp only [PiLp.add_apply, PiLp.zero_apply] at hk
        simp only [PiLp.add_apply, PiLp.neg_apply, φ]
        linarith
      exact heq ▸ hdt
    have hH_int : IntegrableOn (fun τ ↦ -G.hamiltonian τ (m τ) (φ τ)) (Icc t₀ G.horizon) :=
      (hG.continuousOn_hamiltonian_comp ht₀.1 le_rfl hm_cont hm_simp hφ_cont).neg.integrableOn_Icc
    have hφ_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        ht₀.2 hH_int).mp ⟨hφ_ac, hφ_deriv⟩
    refine ⟨φ, m, ν, ?_, congrArg (fun x ↦ Φ (t₀, x)) hm_init, hm_init, fun _ _ ↦ rfl⟩
    refine MeanFieldGame.isMFGSolutionWith_iff.mpr ⟨?_, ?_, hm_init, ?_, ?_, ?_⟩
    · refine isRelaxedStrategyOn_iff_measurable.mpr fun i ↦ ?_
      have heq : (fun t : T ↦ ν t.1 i) = fun t : T ↦ ν_sub t i :=
        funext fun t ↦ congrFun (dite_eq_left t.2) i
      rw [heq]
      exact (continuous_apply i).measurable.comp hν_sub_meas
    · refine MeanFieldGame.solvesKolmogorovOn_iff.mpr
        (MeanFieldGame.solvesLinearKolmogorovOn_iff.mpr ⟨hm_cont, hm_simp, fun t ht j ↦ ?_⟩)
      have hii : IntervalIntegrable drift volume t₀ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hdrift_int.mono_set (Icc_subset_Icc_right ht.2))
      have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) (hm_eq_vec t ht)
      rw [map_add, ← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm hii] at hproj
      exact hproj
    · refine MeanFieldGame.solvesBellmanOn_iff.mpr ⟨hφ_cont, fun t ht ↦ ?_⟩
      have h1 := hφ_eq t ht
      rwa [intervalIntegral.integral_neg, sub_neg_eq_add] at h1
    · exact hΦ.2.2 (m G.horizon) (hm_simp G.horizon (right_mem_Icc.mpr ht₀.2))
    · exact MeanFieldGame.isOptimalRelaxedControl_iff.mpr (hQ_ae.mono fun _ ht ↦ ht.1)

/-- **Master equation sufficiency for a value multifunction (``)**: if `G` is
regular and `Φ` is a smooth solution of the relaxed master equation satisfying the terminal
condition `Φ(T, μ) = σ(μ)`, then `V(t₀, m₀) = {Φ(t₀, m₀)}` is a value multifunction of `G`. -/
theorem MeanFieldGame.IsRegular.isValueMultifunction_singleton_of_isSmoothRelaxedMasterSolution
    {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : G.IsSmoothRelaxedMasterSolution Φ) :
    G.IsValueMultifunction (fun t₀ m₀ ↦ {Φ (t₀, m₀)}) := by
  intro t₀ ht₀ m₀ hm₀ φ₀ hφ₀
  rw [mem_singleton_iff] at hφ₀
  obtain ⟨φ, m, ν, hsol, hφ_init, hm_init, _⟩ :=
    hG.isMFGSolutionWith_of_isSmoothRelaxedMasterSolution hΦ ht₀ hm₀
  exact ⟨φ, m, ⟨ν, hsol⟩, hφ_init.trans hφ₀.symm, hm_init⟩

end ValueMultifunctionOfSmoothRelaxedMaster

/-! ### 2. Terminal-condition counterexample and joint non-vacuity witness -/

section RelaxedMasterWitnessAndCounterexample

/-- Constant-shifted master value candidate `Φ(s, μ) + (1, 1)` on `twoStateMasterMFG`. -/
@[expose] def twoStateMasterValueShifted (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  twoStateMasterValue p + WithLp.toLp 2 (fun _ : Fin 2 ↦ 1)

/-- Definitional expansion of `twoStateMasterValueShifted`. -/
theorem twoStateMasterValueShifted_def (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    twoStateMasterValueShifted p =
      twoStateMasterValue p + WithLp.toLp 2 (fun _ : Fin 2 ↦ 1) := rfl

@[simp, grind =]
theorem twoStateMasterValueShifted_apply (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    twoStateMasterValueShifted p i = (1 - p.1) / 2 + p.2 0 + 1 := rfl

private lemma twoStateMasterMFG_isC1_add_const (c : ℝ) :
    IsC1OnTimeSimplex twoStateMasterMFG.horizon
      (fun p ↦ twoStateMasterValue p + WithLp.toLp 2 (fun _ : Fin 2 ↦ c)) := by
  obtain ⟨L, hL_cont, hL_deriv⟩ := isC1OnTimeSimplex_iff.mp isC1OnTimeSimplex_twoStateMasterValue
  exact isC1OnTimeSimplex_iff.mpr ⟨L, hL_cont, fun p hp ↦ (hL_deriv p hp).add_const _⟩

private lemma twoStateMasterMFG_satisfiesRelaxedMasterInclusion_add_const (c : ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 twoStateMasterMFG.horizon)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ Convex.probSimplex (Fin 2)) :
    twoStateMasterMFG.SatisfiesRelaxedMasterInclusion
      (fun p ↦ twoStateMasterValue p + WithLp.toLp 2 (fun _ : Fin 2 ↦ c)) s μ := by
  let Φc : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ twoStateMasterValue p + WithLp.toLp 2 (fun _ : Fin 2 ↦ c)
  let uHalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let uBar : Fin 2 → Icc (0 : ℝ) 1 := fun _ ↦ uHalf
  let ξ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ((WithLp.ofLp μ) ᵥ* twoStateMasterMFG.policyRateMatrix s μ uBar)
  have hφ_eq (i : Fin 2) : Φc (s, μ) i = (1 - s) / 2 + μ 0 + c := rfl
  have hpre (i : Fin 2) (u : Icc (0 : ℝ) 1) :
      twoStateMasterMFG.hamiltonianPre s μ (Φc (s, μ)) i u = -(u.1 - 1 / 2) ^ 2 + μ 0 := by
    fin_cases i <;> simp [MeanFieldGame.hamiltonianPre_def, twoStateMasterMFG_def,
      Fin.sum_univ_two, hφ_eq]
  have hH_coord (i : Fin 2) : twoStateMasterMFG.hamiltonianCoord s μ (Φc (s, μ)) i = μ 0 := by
    rw [MeanFieldGame.hamiltonianCoord_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨twoStateMasterMFG.hamiltonianPre s μ (Φc (s, μ)) i uHalf,
        mem_image_of_mem _ (mem_univ uHalf)⟩ ?_
      rintro _ ⟨u, -, rfl⟩; rw [hpre i u]; nlinarith [sq_nonneg (u.1 - 1 / 2)]
    · have hbd : BddAbove (twoStateMasterMFG.hamiltonianPre s μ (Φc (s, μ)) i '' Set.univ) :=
        ⟨μ 0, by rintro _ ⟨u, -, rfl⟩; rw [hpre i u]; nlinarith [sq_nonneg (u.1 - 1 / 2)]⟩
      have hle := le_csSup hbd (mem_image_of_mem _ (mem_univ uHalf))
      have heval : twoStateMasterMFG.hamiltonianPre s μ (Φc (s, μ)) i uHalf = μ 0 := by
        rw [hpre i uHalf]; dsimp only [uHalf]; ring
      linarith
  have hξ_opt : ξ ∈ twoStateMasterMFG.optimalDriftSet s μ (Φc (s, μ)) :=
    MeanFieldGame.mem_optimalDriftSet_iff_vecMul.mpr ⟨uBar, fun i ↦ by
      rw [hpre i (uBar i), hH_coord i]; dsimp only [uBar, uHalf]; ring, rfl⟩
  have htd : timeDeriv twoStateMasterMFG.horizon Φc s μ =
      WithLp.toLp 2 (fun _ : Fin 2 ↦ -1 / 2) := by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) / 2 + μ 0 + c) (-1 / 2) s := by
      have hd := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const 2).add
        (hasDerivAt_const s (μ 0 + c))
      exact (hd.congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by
          simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring)).congr_deriv (by ring)
    have hvec : HasDerivAt (fun τ ↦ Φc (τ, μ)) (WithLp.toLp 2 (fun _ : Fin 2 ↦ -1 / 2)) s := by
      have hsm := hd1.smul_const (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
      refine (hsm.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
      · ext k; simp [Φc, add_assoc]
      · ext k; simp
    exact hvec.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc isRegular_twoStateMasterMFG.horizon_pos s hs)
  have hmd (i k : Fin 2) :
      simplexMeasureDeriv Φc s μ i k = EuclideanSpace.single i (1 : ℝ) 0 - μ 0 := by
    rw [simplexMeasureDeriv_apply]
    have haffine (θ : ℝ) : Φc (s, (1 - θ) • μ + θ • EuclideanSpace.single i 1) k =
        (1 - s) / 2 + ((1 - θ) * μ 0 + θ * (EuclideanSpace.single i (1 : ℝ)) 0) + c := by
      simp [Φc, smul_eq_mul]
    have hderiv : HasDerivAt
        (fun θ : ℝ ↦ Φc (s, (1 - θ) • μ + θ • EuclideanSpace.single i 1) k)
        (EuclideanSpace.single i (1 : ℝ) 0 - μ 0) 0 := by
      have hd := (hasDerivAt_const (0 : ℝ) ((1 - s) / 2)).add
        ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (μ 0)).add
          ((hasDerivAt_id 0).mul_const ((EuclideanSpace.single i (1 : ℝ)) 0))) |>.add
        (hasDerivAt_const (0 : ℝ) c)
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall haffine)).congr_deriv (by ring)
    exact hderiv.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))
  have hμ_sum : μ 0 + μ 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (Convex.mem_probSimplex_iff.mp hμ).2
  have hξ_sum : ξ 0 + ξ 1 = 0 := by
    simpa only [Fin.sum_univ_two] using
      isRegular_twoStateMasterMFG.sum_eq_zero_of_mem_optimalDriftSet hs hμ hξ_opt
  have hξ0 : ξ 0 = 1 / 2 - μ 0 := by
    have h0 : ξ 0 = μ 0 * (-1 / 2) + μ 1 * (1 / 2) := by
      simp [ξ, Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoStateMasterMFG_def, uBar, uHalf]
      ring
    linarith
  refine MeanFieldGame.satisfiesRelaxedMasterInclusion_iff.mpr
    ⟨ξ, twoStateMasterMFG.optimalDriftSet_subset_relaxedOptimalDriftSet
      s μ (Φc (s, μ)) hξ_opt, ?_⟩
  ext k
  have hvm : ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φc s μ) k = ξ 0 := by
    have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    have hs1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hmd, hmd, hs0, hs1]
    calc ξ 0 * (1 - μ 0) + ξ 1 * (0 - μ 0)
        = ξ 0 - (ξ 0 + ξ 1) * μ 0 := by ring
      _ = ξ 0 := by rw [hξ_sum]; ring
  change (timeDeriv twoStateMasterMFG.horizon Φc s μ +
      twoStateMasterMFG.hamiltonian s μ (Φc (s, μ)) +
      WithLp.toLp 2 ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φc s μ)) k =
    (0 : EuclideanSpace ℝ (Fin 2)) k
  simp only [PiLp.add_apply, PiLp.zero_apply, htd, MeanFieldGame.hamiltonian_apply, hH_coord]
  change (-1 / 2) + μ 0 + ((WithLp.ofLp ξ) ᵥ* simplexMeasureDeriv Φc s μ) k = 0
  rw [hvm, hξ0]
  ring

/-- `twoStateMasterValueShifted` satisfies the printed smooth relaxed master equation predicate
`IsPrintedSmoothRelaxedMasterSolution` on `twoStateMasterMFG`. -/
theorem isPrintedSmoothRelaxedMasterSolution_twoStateMasterValueShifted :
    twoStateMasterMFG.IsPrintedSmoothRelaxedMasterSolution twoStateMasterValueShifted := by
  have hfun : twoStateMasterValueShifted =
      fun p ↦ twoStateMasterValue p + WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) :=
    funext twoStateMasterValueShifted_def
  rw [hfun]
  exact MeanFieldGame.isPrintedSmoothRelaxedMasterSolution_iff.mpr
    ⟨twoStateMasterMFG_isC1_add_const 1, fun s hs μ hμ ↦
      twoStateMasterMFG_satisfiesRelaxedMasterInclusion_add_const 1 hs hμ⟩

/-- **Counterexample refuting `` without the terminal condition**:
`twoStateMasterValueShifted` satisfies `IsPrintedSmoothRelaxedMasterSolution` on
`twoStateMasterMFG`, yet `V(t₀, m₀) = {twoStateMasterValueShifted (t₀, m₀)}` is not a value
multifunction of `twoStateMasterMFG`. -/
theorem not_isValueMultifunction_twoStateMasterValueShifted :
    ¬ twoStateMasterMFG.IsValueMultifunction
      (fun t₀ m₀ ↦ {twoStateMasterValueShifted (t₀, m₀)}) := by
  intro hV
  let m₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hm₀ : m₀ ∈ Convex.probSimplex (Fin 2) := by
    refine Convex.mem_probSimplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [m₀]
    · simp [m₀]
  have hT : twoStateMasterMFG.horizon ∈ Icc 0 twoStateMasterMFG.horizon :=
    ⟨isRegular_twoStateMasterMFG.horizon_nonneg, le_rfl⟩
  obtain ⟨φ, m, ⟨ν, hsol⟩, hφ_init, hm_init⟩ :=
    hV twoStateMasterMFG.horizon hT m₀ hm₀
      (twoStateMasterValueShifted (twoStateMasterMFG.horizon, m₀)) rfl
  have hterm := hsol.2.2.2.2.1
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (hφ_init.symm.trans hterm)
  rw [hm_init] at h0
  simp [twoStateMasterMFG_def] at h0

/-- Joint non-vacuity witness: `twoStateMasterValue` satisfies `IsSmoothRelaxedMasterSolution` on
the regular two-state benchmark game `twoStateMasterMFG`. -/
theorem isSmoothRelaxedMasterSolution_twoStateMasterValue :
    twoStateMasterMFG.IsSmoothRelaxedMasterSolution twoStateMasterValue := by
  refine MeanFieldGame.isSmoothRelaxedMasterSolution_iff.mpr
    ⟨isC1OnTimeSimplex_twoStateMasterValue, fun s hs μ hμ ↦ ?_, fun μ _ ↦ ?_⟩
  · have h0 : (fun p ↦ twoStateMasterValue p + WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ))) =
        twoStateMasterValue := by ext p i; simp
    simpa only [h0] using twoStateMasterMFG_satisfiesRelaxedMasterInclusion_add_const 0 hs hμ
  · ext i; simp [twoStateMasterMFG_def]

/-- `V(t₀, m₀) = {twoStateMasterValue (t₀, m₀)}` is a value multifunction of `twoStateMasterMFG`.
-/
theorem isValueMultifunction_singleton_twoStateMasterValue :
    twoStateMasterMFG.IsValueMultifunction (fun t₀ m₀ ↦ {twoStateMasterValue (t₀, m₀)}) :=
  isRegular_twoStateMasterMFG.isValueMultifunction_singleton_of_isSmoothRelaxedMasterSolution
    isSmoothRelaxedMasterSolution_twoStateMasterValue

end RelaxedMasterWitnessAndCounterexample

end Papers.arxiv_2103_07493
