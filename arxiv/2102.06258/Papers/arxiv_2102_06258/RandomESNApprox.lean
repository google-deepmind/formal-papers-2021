module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06258.Defs
public import Papers.arxiv_2102_06258.ProcESN

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Polish

/-!
# Random ESN Universal Approximation (Theorem 2.6)

This module proves the universal approximation theorem for random ReLU Echo State Networks
(Gonon–Grigoryeva–Ortega 2020) from Section 2 of *Using Echo State Networks to Approximate Value
Functions for Control* (`arXiv:2102.06258v2`), building on the Procedure 1 state representation
in `Papers.arxiv_2102_06258.ProcESN`, under standard Lean axioms.

## Main declarations

- `general_ESN_approximation_theorem_open`, `general_ESN_approximation_theorem`,
  `general_ESN_approximation_theorem_sq`: random ESN universal `L²` approximation theorem with
  explicit open high-probability event and measurable bounded readout selection.

## Source correspondence

- `main.tex:478-489` (``): random ESN universal
  approximation theorem (`general_ESN_approximation_theorem`).
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal Matrix Uniformity

namespace Papers.arxiv_2102_06258

public section

/-! ### Auxiliary `L²`, cylinder approximation, and random-hitting helpers -/

private lemma norm_toLp_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma sqrt_integral_sq_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    Real.sqrt (∫ x, (f x - h x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) + Real.sqrt (∫ x, (g x - h x) ^ 2 ∂μ) := by
  change Real.sqrt (∫ x, ((f - h) x) ^ 2 ∂μ) ≤
    Real.sqrt (∫ x, ((f - g) x) ^ 2 ∂μ) + Real.sqrt (∫ x, ((g - h) x) ^ 2 ∂μ)
  rw [← norm_toLp_eq_sqrt_integral_sq (hf.sub hh), ← norm_toLp_eq_sqrt_integral_sq (hf.sub hg),
    ← norm_toLp_eq_sqrt_integral_sq (hg.sub hh)]
  have hsub : (hf.sub hh).toLp (f - h) = (hf.sub hg).toLp (f - g) + (hg.sub hh).toLp (g - h) := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [hsub]
  exact norm_add_le _ _

private lemma sqrt_integral_sq_le_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ x ∂μ, |f x| ≤ C) :
    Real.sqrt (∫ x, (f x) ^ 2 ∂μ) ≤ C := by
  have hsq : ∀ᵐ x ∂μ, (f x) ^ 2 ≤ C ^ 2 := by
    filter_upwards [hbd] with x hx
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hint : Integrable (fun x ↦ (f x) ^ 2) μ :=
    (integrable_const (C ^ 2)).mono' ((continuous_pow 2).comp_aestronglyMeasurable hf) <| by
      filter_upwards [hsq] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ∫ x, (f x) ^ 2 ∂μ ≤ C ^ 2 :=
    (integral_mono_ae hint (integrable_const _) hsq).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hC)

private lemma exists_trunc_approx_of_isCompact {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (g₀ : BoundedContinuousFunction (ℕ → EuclideanSpace ℝ (Fin d)) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ u ∈ Set.pi Set.univ (fun _ : ℕ ↦ D),
      |g₀ u - g₀ (fun n ↦ if n ≤ T₀ then u n else x₀)| < ε := by
  let Y := ℕ → EuclideanSpace ℝ (Fin d)
  let K : Set Y := Set.pi Set.univ (fun _ : ℕ ↦ D)
  have huc : UniformContinuousOn g₀ K :=
    (isCompact_univ_pi fun _ ↦ hD).uniformContinuousOn_of_continuous g₀.continuous.continuousOn
  have hmem : {p : Y × Y | p ∈ K ×ˢ K → dist (g₀ p.1) (g₀ p.2) < ε} ∈ 𝓤 Y := by
    have hpre := huc (Metric.dist_mem_uniformity hε)
    rwa [Filter.mem_map, Filter.mem_inf_principal] at hpre
  rw [Pi.uniformity, Filter.mem_iInf] at hmem
  obtain ⟨I, hIfin, V, hV, hsub⟩ := hmem
  let S : Finset ℕ := hIfin.toFinset
  refine ⟨S.sup id, fun u hu ↦ ?_⟩
  let u' : Y := fun n ↦ if n ≤ S.sup id then u n else x₀
  have hu' : u' ∈ K := fun n _ ↦ by
    dsimp only [u']; split_ifs; exacts [hu n (Set.mem_univ n), hx₀]
  have hpair : (u, u') ∈ ⋂ i : I, V i := by
    rw [Set.mem_iInter]
    intro ⟨n, hn⟩
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (hV ⟨n, hn⟩)
    apply hWV
    have heq : u' n = u n := by
      have hle : n ≤ S.sup id := Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr hn)
      simp [u', hle]
    change (u n, u' n) ∈ W
    rw [heq]
    exact refl_mem_uniformity hW
  rw [← hsub] at hpair
  simpa [Real.dist_eq, u'] using hpair ⟨hu, hu'⟩

private def winOfPast (d T₀ : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d * (T₀ + 1))) :=
  WithLp.toLp 2 fun idx ↦ let p := (windowEquiv d T₀).symm idx; u p.1 p.2

private lemma continuous_winOfPast (d T₀ : ℕ) : Continuous (winOfPast d T₀) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ _).comp (continuous_apply _))

private def liftWindow (d T₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) : ℕ → EuclideanSpace ℝ (Fin d) :=
  fun n ↦ if h : n < T₀ + 1 then
    WithLp.toLp 2 fun j : Fin d ↦ v (windowEquiv d T₀ (⟨n, h⟩, j))
  else x₀

private lemma continuous_liftWindow (d T₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (liftWindow d T₀ x₀) := by
  refine continuous_pi fun n ↦ ?_
  by_cases h : n < T₀ + 1
  · exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      PiLp.continuous_apply 2 _ (windowEquiv d T₀ (⟨n, h⟩, j)))).congr fun v ↦ by
      ext j; simp [liftWindow, h]
  · exact (continuous_const (y := x₀)).congr fun v ↦ by simp [liftWindow, h]

private lemma liftWindow_pastWindowVec (d T₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (z : SeqSpace d) :
    liftWindow d T₀ x₀ (pastWindowVec d T₀ z) =
      fun n ↦ if n ≤ T₀ then pastSeqMap d z n else x₀ := by
  funext n
  by_cases h : n < T₀ + 1
  · have hle : n ≤ T₀ := by omega
    simp only [liftWindow, h, ↓reduceDIte, hle, ↓reduceIte]
    ext j; simp [pastWindowVec_apply_windowEquiv, pastSeqMap_apply]
  · have hnot : ¬ n ≤ T₀ := by omega
    simp only [liftWindow, h, ↓reduceDIte, hnot, ↓reduceIte]

private lemma pastWindowVec_eq_winOfPast (d T₀ : ℕ) (z : SeqSpace d) :
    pastWindowVec d T₀ z = winOfPast d T₀ (pastSeqMap d z) := by
  ext idx
  obtain ⟨⟨t, j⟩, rfl⟩ := (windowEquiv d T₀).surjective idx
  simp [winOfPast, pastWindowVec_apply_windowEquiv, pastSeqMap_apply]

private lemma exists_cylinder_L2_approx {d : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hsupp : SupportedInSet μ D)
    {R_target : SeqSpace d → ℝ} (hR_causal : IsCausalFunctional R_target)
    (hR_meas : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T₀ : ℕ) (g : EuclideanSpace ℝ (Fin (d * (T₀ + 1))) → ℝ)
      (KT₀ : Set (EuclideanSpace ℝ (Fin (d * (T₀ + 1))))) (M : ℝ),
      Continuous g ∧ IsCompact KT₀ ∧ 0 < M ∧ (∀ v ∈ KT₀, ‖v‖ ≤ M) ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, pastWindowVec d T₀ ((timeShift d ^ k) z) ∈ KT₀) ∧
      MemLp (fun z ↦ g (pastWindowVec d T₀ z)) 2 μ ∧
      Real.sqrt (∫ z, (g (pastWindowVec d T₀ z) - R_target z) ^ 2 ∂μ) < ε := by
  let Y := ℕ → EuclideanSpace ℝ (Fin d)
  let ν : Measure Y := μ.map (pastSeqMap d)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hsupp' : ∀ k : ℤ, ∀ᵐ z ∂μ, z k ∈ D := supportedInSet_iff.mp hsupp
  obtain ⟨z₀, hz₀⟩ := (hsupp' 0).exists
  let x₀ : EuclideanSpace ℝ (Fin d) := z₀ 0
  let K : Set Y := Set.pi Set.univ (fun _ : ℕ ↦ D)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ hD
  have hae_D : ∀ᵐ z ∂μ, ∀ k : ℤ, z k ∈ D := ae_all_iff.mpr hsupp'
  have hae_K : ∀ᵐ z ∂μ, pastSeqMap d z ∈ K := by
    filter_upwards [hae_D] with z hz n _; rw [pastSeqMap_apply]; exact hz (-(n : ℤ))
  have hR_embed_meas : Measurable (R_target ∘ embedPast d) :=
    hR_meas.comp (measurable_embedPast d)
  have hR_embed_L2 : MemLp (R_target ∘ embedPast d) 2 ν := by
    rw [memLp_map_measure_iff hR_embed_meas.aestronglyMeasurable
      (measurable_pastSeqMap d).aemeasurable]
    have hcomp : (R_target ∘ embedPast d) ∘ pastSeqMap d = R_target := by
      ext z; exact isCausalFunctional_comp_embedPast_pastSeqMap hR_causal z
    rwa [hcomp]
  have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hR_embed_L2' : MemLp (R_target ∘ embedPast d) (ENNReal.ofReal (2 : ℝ)) ν := by rwa [h2_eq]
  obtain ⟨g₀, hg₀_int, hg₀_L2⟩ :=
    hR_embed_L2'.exists_boundedContinuous_integral_rpow_sub_le
      (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < (ε / 3) ^ 2)
  have hg₀_L2_μ : MemLp (fun z ↦ g₀ (pastSeqMap d z)) 2 μ := by
    rw [h2_eq] at hg₀_L2
    exact hg₀_L2.comp_of_map (measurable_pastSeqMap d).aemeasurable
  have hg₀_err : Real.sqrt (∫ z, (g₀ (pastSeqMap d z) - R_target z) ^ 2 ∂μ) ≤ ε / 3 := by
    have hmap : ∫ z, (g₀ (pastSeqMap d z) - R_target z) ^ 2 ∂μ =
        ∫ u, ‖(R_target ∘ embedPast d) u - g₀ u‖ ^ (2 : ℝ) ∂ν := by
      have hmeas_sq : AEStronglyMeasurable
          (fun u : Y ↦ ‖(R_target ∘ embedPast d) u - g₀ u‖ ^ (2 : ℝ)) ν := by
        have h1 : Measurable (fun u : Y ↦ ((R_target ∘ embedPast d) u - g₀ u) ^ 2) :=
          (hR_embed_meas.sub g₀.continuous.measurable).pow_const 2
        refine h1.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [integral_map (measurable_pastSeqMap d).aemeasurable hmeas_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [isCausalFunctional_comp_embedPast_pastSeqMap hR_causal z, Real.rpow_two,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [hmap]
    exact (Real.sqrt_le_sqrt hg₀_int).trans_eq (Real.sqrt_sq (by positivity))
  obtain ⟨T₀, hT₀⟩ := exists_trunc_approx_of_isCompact hD hz₀ g₀ (by positivity : 0 < ε / 2)
  let g : EuclideanSpace ℝ (Fin (d * (T₀ + 1))) → ℝ := g₀ ∘ liftWindow d T₀ x₀
  have hg_cont : Continuous g := g₀.continuous.comp (continuous_liftWindow d T₀ x₀)
  let KT₀ : Set (EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) := winOfPast d T₀ '' K
  have hKT₀ : IsCompact KT₀ := hK.image (continuous_winOfPast d T₀)
  obtain ⟨M₀, hM₀⟩ := hKT₀.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
  let M : ℝ := max M₀ 1
  have hKT₀_norm : ∀ v ∈ KT₀, ‖v‖ ≤ M := fun v hv ↦ by
    have hmem := hM₀ hv; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left M₀ 1)
  have hae_KT₀ : ∀ k : ℤ, ∀ᵐ z ∂μ, pastWindowVec d T₀ ((timeShift d ^ k) z) ∈ KT₀ := fun k ↦ by
    filter_upwards [hae_D] with z hz
    rw [pastWindowVec_eq_winOfPast]
    refine ⟨pastSeqMap d ((timeShift d ^ k) z), fun n _ ↦ ?_, rfl⟩
    rw [pastSeqMap_apply, timeShift_zpow_apply]; exact hz (-(n : ℤ) + k)
  have hg_L2_μ : MemLp (fun z ↦ g (pastWindowVec d T₀ z)) 2 μ := by
    obtain ⟨Cg, hCg⟩ := (hKT₀.image hg_cont).isBounded.subset_closedBall (0 : ℝ)
    refine MemLp.of_bound
      (hg_cont.comp (continuous_pastWindowVec d T₀)).aestronglyMeasurable (max Cg 0) ?_
    filter_upwards [hae_KT₀ 0] with z hz
    have hmem : g (pastWindowVec d T₀ z) ∈ Metric.closedBall (0 : ℝ) Cg :=
      hCg ⟨pastWindowVec d T₀ z, by simpa using hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left Cg 0)
  have hg_trunc_err :
      Real.sqrt (∫ z, (g (pastWindowVec d T₀ z) - g₀ (pastSeqMap d z)) ^ 2 ∂μ) ≤ ε / 2 := by
    refine sqrt_integral_sq_le_of_ae_abs_le
      ((hg_cont.comp (continuous_pastWindowVec d T₀)).sub
        (g₀.continuous.comp (continuous_pastSeqMap d))).aestronglyMeasurable
      (by positivity) ?_
    filter_upwards [hae_K] with z hz
    dsimp only [Pi.sub_apply, Function.comp_apply]
    have hlift : g (pastWindowVec d T₀ z) =
        g₀ (fun n ↦ if n ≤ T₀ then pastSeqMap d z n else x₀) := by
      simp only [g, Function.comp_apply, liftWindow_pastWindowVec]
    rw [hlift, abs_sub_comm]; exact (hT₀ (pastSeqMap d z) hz).le
  have htri := sqrt_integral_sq_sub_le hg_L2_μ hg₀_L2_μ hR_L2
  exact ⟨T₀, g, KT₀, M, hg_cont, hKT₀, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1),
    hKT₀_norm, hae_KT₀, hg_L2_μ, by linarith⟩

private lemma measureReal_compl_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le (prob_le_one (s := s)) ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma procWeightMeasure_miss_event {d N T₀ : ℕ} {R M : ℝ} (hR : 0 < R)
    {B : Set (EuclideanSpace ℝ (Fin (d * (T₀ + 1))))} (hB : IsOpen B)
    {I : Set ℝ} (hI : IsOpen I) :
    (procWeightMeasure d N T₀ R M).real
        {ω : ProcSampleSpace d N T₀ | ∀ i : Fin N, ¬ (ω.1 i ∈ B ∧ ω.2 i ∈ I)} =
      (1 - ((TauCeti.Probability.uniformBallMeasure
          (0 : EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) R).prod
        (TauCeti.Probability.uniformMeasure (-(max (M * R) 1)) (max (M * R) 1))).real
          (B ×ˢ I)) ^ N := by
  let μB := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) R
  let L : ℝ := max (M * R) 1
  let μI := TauCeti.Probability.uniformMeasure (-L) L
  have hμB : IsProbabilityMeasure μB :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  have hL : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hμI : IsProbabilityMeasure μI :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let e := MeasurableEquiv.arrowProdEquivProdArrow
    (EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) ℝ (Fin N)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin N ↦ μB.prod μI)
      (procWeightMeasure d N T₀ R M) := by
    rw [procWeightMeasure_def]
    exact measurePreserving_arrowProdEquivProdArrow _ _ (Fin N) (fun _ ↦ μB) (fun _ ↦ μI)
  let S : Set (ProcSampleSpace d N T₀) := {ω | ∀ i : Fin N, ¬ (ω.1 i ∈ B ∧ ω.2 i ∈ I)}
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋂ i : Fin N, {ω : ProcSampleSpace d N T₀ | ω.1 i ∈ B ∧ ω.2 i ∈ I}ᶜ := by
      ext ω; simp [S]
    rw [hEq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.compl ?_
    exact (hB.measurableSet.preimage ((measurable_pi_apply i).comp measurable_fst)).inter
      (hI.measurableSet.preimage ((measurable_pi_apply i).comp measurable_snd))
  have hpre : e ⁻¹' S = Set.univ.pi (fun _ : Fin N ↦ (B ×ˢ I)ᶜ) := by
    ext f; simp [S]; rfl
  have hmeas_eq : procWeightMeasure d N T₀ R M S = ((μB.prod μI) (B ×ˢ I)ᶜ) ^ N := by
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, hpre, Measure.pi_pi]; simp
  rw [measureReal_def, hmeas_eq, ENNReal.toReal_pow, ← measureReal_def,
    measureReal_compl_prob (μB.prod μI) (hB.measurableSet.prod hI.measurableSet)]

private lemma tendsto_sum_pow_zero {m : ℕ} {q : Fin m → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin m, (q j) ^ N) atTop (nhds 0) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsum : (fun N : ℕ ↦ ∑ j : Fin (k + 1), (q j) ^ N) =
        fun N ↦ (∑ j : Fin k, (q j.castSucc) ^ N) + (q (Fin.last k)) ^ N := by
      ext N; exact Fin.sum_univ_castSucc _
    rw [hsum, ← add_zero (0 : ℝ)]
    exact (ih (fun j ↦ hq0 j.castSucc) (fun j ↦ hq1 j.castSucc)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hq0 (Fin.last k)) (hq1 (Fin.last k)))

private def firstHitAux {α : Type*} {N : ℕ} (hN : 0 < N) (P : Fin N → α → Prop)
    [∀ i x, Decidable (P i x)] : (k : ℕ) → k ≤ N → α → Fin N
  | 0, _, _ => ⟨0, hN⟩
  | k + 1, hk, x =>
    if P ⟨k, by omega⟩ x then ⟨k, by omega⟩ else firstHitAux hN P k (by omega) x

private lemma firstHitAux_spec {α : Type*} {N : ℕ} (hN : 0 < N) (P : Fin N → α → Prop)
    [∀ i x, Decidable (P i x)] (k : ℕ) (hk : k ≤ N) (x : α)
    (hx : ∃ i : Fin N, (i : ℕ) < k ∧ P i x) :
    P (firstHitAux hN P k hk x) x := by
  induction k with
  | zero => obtain ⟨i, hi, _⟩ := hx; exact (Nat.not_lt_zero i.1 hi).elim
  | succ m ih =>
    dsimp only [firstHitAux]
    by_cases hm : P ⟨m, by omega⟩ x
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      apply ih (by omega)
      obtain ⟨i, hi, hPi⟩ := hx
      have hne : (i : ℕ) ≠ m := by
        intro heq; apply hm; have hfin : i = ⟨m, by omega⟩ := Fin.ext heq; rwa [← hfin]
      exact ⟨i, by omega, hPi⟩

private lemma measurable_firstHitAux {α : Type*} [MeasurableSpace α] {N : ℕ} (hN : 0 < N)
    (P : Fin N → α → Prop) [∀ i x, Decidable (P i x)]
    (hP : ∀ i : Fin N, MeasurableSet {x : α | P i x}) (k : ℕ) (hk : k ≤ N) :
    Measurable (firstHitAux hN P k hk) := by
  induction k with
  | zero => exact measurable_const
  | succ m ih => exact Measurable.ite (hP ⟨m, by omega⟩) measurable_const (ih (by omega))

private lemma exists_random_ridge_hit {d T₀ m' : ℕ} {R M ε δ : ℝ}
    (hR_pos : 0 < R) (hM_pos : 0 < M) (hε : 0 < ε) (hδ : 0 < δ)
    (c'' : Fin m' → ℝ) (w'' : Fin m' → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (b'' : Fin m' → ℝ)
    (hw'' : ∀ j, ‖w'' j‖ < R / 2) (hb'' : ∀ j, |b'' j| < max (M * R) 1 / 2) :
    ∃ (N : ℕ) (C_W : ℝ) (E : Set (ProcSampleSpace d N T₀))
      (W : ProcSampleSpace d N T₀ → EuclideanSpace ℝ (Fin (esnDim d N T₀))),
      0 < N ∧ 0 ≤ C_W ∧ IsOpen E ∧ Measurable W ∧ (∀ ω, ‖W ω‖ ≤ C_W) ∧
      1 - δ < (procWeightMeasure d N T₀ R M).real E ∧
      ∀ ω ∈ E, ∀ z : SeqSpace d, ‖pastWindowVec d T₀ z‖ ≤ M →
        |esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
            (procESN_hasCausalESP d N T₀ ω.1 ω.2) (W ω) z -
          ∑ j : Fin m', c'' j * Real.relu (inner ℝ (w'' j) (pastWindowVec d T₀ z) + b'' j)| ≤
            ε := by
  classical
  let L : ℝ := max (M * R) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_tot : ℝ := (∑ j : Fin m', |c'' j|) + 1
  have hC_tot_pos : 0 < C_tot := by
    have hsum : 0 ≤ ∑ j : Fin m', |c'' j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  let η : ℝ := min (min (R / 2) (L / 2)) (ε / ((M + 1) * C_tot))
  have hη_pos : 0 < η :=
    lt_min (lt_min (half_pos hR_pos) (half_pos hL_pos)) (div_pos hε (by positivity))
  have hη_ε : η ≤ ε / ((M + 1) * C_tot) := min_le_right _ _
  let B : Fin m' → Set (EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) := fun j ↦ Metric.ball (w'' j) η
  let I : Fin m' → Set ℝ := fun j ↦ Set.Ioo (b'' j - η) (b'' j + η)
  have hB_sub : ∀ j,
      B j ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) R := fun j a' ha' ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at ha'
    have hηR : η ≤ R / 2 := (min_le_left _ _).trans (min_le_left _ _)
    calc ‖a'‖ = ‖(a' - w'' j) + w'' j‖ := by rw [sub_add_cancel]
      _ ≤ ‖a' - w'' j‖ + ‖w'' j‖ := norm_add_le _ _
      _ < R := by linarith [hw'' j]
  have hI_sub : ∀ j, I j ⊆ Set.Ioc (-L) L := fun j ζ' hζ' ↦ by
    have hηL : η ≤ L / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h1 := abs_lt.mp (hb'' j)
    exact ⟨by linarith [hζ'.1], by linarith [hζ'.2]⟩
  let μB := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) R
  let μI := TauCeti.Probability.uniformMeasure (-L) L
  have hμB_prob : IsProbabilityMeasure μB :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR_pos.le
  have hμI_prob : IsProbabilityMeasure μI :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let p_hit : Fin m' → ℝ := fun j ↦ (μB.prod μI).real (B j ×ˢ I j)
  have hp_pos : ∀ j, 0 < p_hit j := fun j ↦ by
    have hB_pos : 0 < μB (B j) := by
      dsimp only [μB]
      rw [TauCeti.Probability.uniformBallMeasure_apply hR_pos.ne',
        Set.inter_eq_right.mpr (hB_sub j)]
      exact ENNReal.div_pos (Metric.measure_ball_pos volume (w'' j) hη_pos).ne'
        measure_ball_lt_top.ne
    have hI_pos : 0 < μI (I j) := by
      dsimp only [μI]
      rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.mpr (hI_sub j),
        Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'
        ((ENNReal.ofReal_pos.mpr (by linarith)).ne')
    have hpos_enn : (0 : ℝ≥0∞) < (μB.prod μI) (B j ×ˢ I j) := by
      rw [Measure.prod_prod]; exact ENNReal.mul_pos hB_pos.ne' hI_pos.ne'
    exact ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top _ _)
  have hp_le_one : ∀ j, p_hit j ≤ 1 := fun j ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have htend := tendsto_sum_pow_zero (q := fun j ↦ 1 - p_hit j)
    (fun j ↦ by linarith [hp_le_one j]) (fun j ↦ by linarith [hp_pos j])
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hsum_lt_δ : ∑ j : Fin m', (1 - p_hit j) ^ N < δ := hN₀ N (le_max_left N₀ 1)
  let Hit : Fin m' → Set (ProcSampleSpace d N T₀) :=
    fun j ↦ {ω | ∃ i : Fin N, ω.1 i ∈ B j ∧ ω.2 i ∈ I j}
  have hHit_open : ∀ j, IsOpen (Hit j) := fun j ↦ by
    have hEq : Hit j = ⋃ i : Fin N,
        ((fun ω : ProcSampleSpace d N T₀ ↦ ω.1 i) ⁻¹' B j) ∩
          ((fun ω : ProcSampleSpace d N T₀ ↦ ω.2 i) ⁻¹' I j) := by ext ω; simp [Hit]
    rw [hEq]
    exact isOpen_iUnion fun i ↦
      (Metric.isOpen_ball.preimage ((continuous_apply i).comp continuous_fst)).inter
        (isOpen_Ioo.preimage ((continuous_apply i).comp continuous_snd))
  let E : Set (ProcSampleSpace d N T₀) := ⋂ j : Fin m', Hit j
  have hE_open : IsOpen E := isOpen_iInter_of_finite hHit_open
  have hE_prob : 1 - δ < (procWeightMeasure d N T₀ R M).real E := by
    have hprob := isProbabilityMeasure_procWeightMeasure d N T₀ hR_pos M
    have hcompl_le : (procWeightMeasure d N T₀ R M).real Eᶜ ≤ ∑ j : Fin m', (1 - p_hit j) ^ N := by
      have hEq : Eᶜ = ⋃ j : Fin m', (Hit j)ᶜ := by simp [E]
      rw [hEq]
      calc (procWeightMeasure d N T₀ R M).real (⋃ j : Fin m', (Hit j)ᶜ)
          ≤ ∑ j : Fin m', (procWeightMeasure d N T₀ R M).real (Hit j)ᶜ :=
            measureReal_iUnion_fintype_le _
        _ = ∑ j : Fin m', (1 - p_hit j) ^ N := Finset.sum_congr rfl fun j _ ↦ by
            have hHitc : (Hit j)ᶜ = {ω : ProcSampleSpace d N T₀ |
                ∀ i : Fin N, ¬ (ω.1 i ∈ B j ∧ ω.2 i ∈ I j)} := by ext ω; simp [Hit]
            rw [hHitc]; exact procWeightMeasure_miss_event hR_pos Metric.isOpen_ball isOpen_Ioo
    have hcompl_eq := measureReal_compl_prob (procWeightMeasure d N T₀ R M) hE_open.measurableSet
    linarith
  let P : Fin m' → Fin N → ProcSampleSpace d N T₀ → Prop := fun j i ω ↦ ω.1 i ∈ B j ∧ ω.2 i ∈ I j
  let hitIdx : Fin m' → ProcSampleSpace d N T₀ → Fin N := fun j ↦ firstHitAux hN_pos (P j) N le_rfl
  have hhit_meas : ∀ (j : Fin m') (i : Fin N), MeasurableSet {ω | hitIdx j ω = i} := fun j i ↦ by
    have hcell : ∀ k : Fin N, MeasurableSet {ω : ProcSampleSpace d N T₀ | P j k ω} := fun k ↦
      (Metric.isOpen_ball.measurableSet.preimage
          ((measurable_pi_apply k).comp measurable_fst)).inter
        (measurableSet_Ioo.preimage ((measurable_pi_apply k).comp measurable_snd))
    exact measurable_firstHitAux hN_pos (P j) hcell N le_rfl (measurableSet_singleton i)
  let W_sel : ProcSampleSpace d N T₀ → EuclideanSpace ℝ (Fin (esnDim d N T₀)) := fun ω ↦
    procNeuronReadout d N T₀ (fun i ↦ ∑ j : Fin m', if hitIdx j ω = i then c'' j else 0)
  have hW_meas : Measurable W_sel := (continuous_procNeuronReadout d N T₀).measurable.comp
    (Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (hhit_meas j i) measurable_const measurable_const)
  let C_W : ℝ := ∑ j : Fin m', |c'' j|
  have hCW_nonneg : 0 ≤ C_W := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hW_bound : ∀ ω, ‖W_sel ω‖ ≤ C_W := fun ω ↦ by
    have hsq : ‖W_sel ω‖ ^ 2 ≤ C_W ^ 2 := by
      rw [norm_sq_procNeuronReadout]
      have h1 : ∀ i : Fin N, (∑ j : Fin m', if hitIdx j ω = i then c'' j else 0) ^ 2 ≤
          (∑ j : Fin m', if hitIdx j ω = i then |c'' j| else 0) ^ 2 := fun i ↦ by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |∑ j : Fin m', if hitIdx j ω = i then c'' j else 0|
            ≤ ∑ j : Fin m', |if hitIdx j ω = i then c'' j else 0| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin m', if hitIdx j ω = i then |c'' j| else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      calc ∑ i : Fin N, (∑ j : Fin m', if hitIdx j ω = i then c'' j else 0) ^ 2
          ≤ ∑ i : Fin N, (∑ j : Fin m', if hitIdx j ω = i then |c'' j| else 0) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ h1 i
        _ ≤ (∑ i : Fin N, ∑ j : Fin m', if hitIdx j ω = i then |c'' j| else 0) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
              Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
        _ = C_W ^ 2 := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by simp
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hCW_nonneg))
  refine ⟨N, C_W, E, W_sel, hN_pos, hCW_nonneg, hE_open, hW_meas, hW_bound, hE_prob,
    fun ω hω z hv_norm ↦ ?_⟩
  have hhit : ∀ j : Fin m', P j (hitIdx j ω) ω := fun j ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iInter.mp hω j
    exact firstHitAux_spec hN_pos (P j) N le_rfl ω ⟨i, i.isLt, hi⟩
  let v := pastWindowVec d T₀ z
  have hH_eq :
      esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
          (procESN_hasCausalESP d N T₀ ω.1 ω.2) (W_sel ω) z =
        ∑ j : Fin m', c'' j *
          Real.relu (inner ℝ (ω.1 (hitIdx j ω)) v + ω.2 (hitIdx j ω)) := by
    dsimp only [W_sel]
    rw [esnOutputFunctional_procNeuronReadout]
    calc ∑ i : Fin N, (∑ j : Fin m', if hitIdx j ω = i then c'' j else 0) *
            Real.relu (inner ℝ (ω.1 i) v + ω.2 i)
        = ∑ i : Fin N, ∑ j : Fin m',
            if hitIdx j ω = i then c'' j * Real.relu (inner ℝ (ω.1 i) v + ω.2 i) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ = ∑ j : Fin m', ∑ i : Fin N,
            if hitIdx j ω = i then c'' j * Real.relu (inner ℝ (ω.1 i) v + ω.2 i) else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin m', c'' j * Real.relu (inner ℝ (ω.1 (hitIdx j ω)) v + ω.2 (hitIdx j ω)) :=
          Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hH_eq, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin m', (c'' j * Real.relu (inner ℝ (ω.1 (hitIdx j ω)) v + ω.2 (hitIdx j ω)) -
          c'' j * Real.relu (inner ℝ (w'' j) v + b'' j))|
      ≤ ∑ j : Fin m', |c'' j * Real.relu (inner ℝ (ω.1 (hitIdx j ω)) v + ω.2 (hitIdx j ω)) -
          c'' j * Real.relu (inner ℝ (w'' j) v + b'' j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m', |c'' j| * ((M + 1) * η) := Finset.sum_le_sum fun j _ ↦ by
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have ⟨hB_mem, hI_mem⟩ := hhit j
        have ha_dist : ‖ω.1 (hitIdx j ω) - w'' j‖ < η := by
          simpa [B, Metric.mem_ball, dist_eq_norm] using hB_mem
        have hζ_dist : |ω.2 (hitIdx j ω) - b'' j| < η :=
          abs_lt.mpr ⟨by linarith [hI_mem.1], by linarith [hI_mem.2]⟩
        calc |Real.relu (inner ℝ (ω.1 (hitIdx j ω)) v + ω.2 (hitIdx j ω)) -
                Real.relu (inner ℝ (w'' j) v + b'' j)|
            ≤ |(inner ℝ (ω.1 (hitIdx j ω)) v + ω.2 (hitIdx j ω)) -
                (inner ℝ (w'' j) v + b'' j)| := Real.abs_relu_sub_relu_le _ _
          _ = |inner ℝ (ω.1 (hitIdx j ω) - w'' j) v + (ω.2 (hitIdx j ω) - b'' j)| := by
              rw [inner_sub_left]; ring_nf
          _ ≤ |inner ℝ (ω.1 (hitIdx j ω) - w'' j) v| + |ω.2 (hitIdx j ω) - b'' j| :=
              abs_add_le _ _
          _ ≤ ‖ω.1 (hitIdx j ω) - w'' j‖ * ‖v‖ + |ω.2 (hitIdx j ω) - b'' j| :=
              add_le_add (abs_real_inner_le_norm _ _) le_rfl
          _ ≤ (M + 1) * η := by
              have hmul : ‖ω.1 (hitIdx j ω) - w'' j‖ * ‖v‖ ≤ η * M :=
                mul_le_mul ha_dist.le hv_norm (norm_nonneg _) hη_pos.le
              linarith
    _ = (∑ j : Fin m', |c'' j|) * ((M + 1) * η) := (Finset.sum_mul _ _ _).symm
    _ ≤ C_tot * ((M + 1) * η) := mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith)
        (by positivity)
    _ ≤ C_tot * ((M + 1) * (ε / ((M + 1) * C_tot))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_ε (by positivity)) hC_tot_pos.le
    _ = ε := by
        have hM1 : M + 1 ≠ 0 := by positivity
        have hCt : C_tot ≠ 0 := hC_tot_pos.ne'
        field_simp

/-! ### Universal approximation by Procedure 1 random ESNs -/

/-- Strong open-event form of the random ESN universal approximation theorem
(Gonon–Grigoryeva–Ortega 2020): for any compactly supported probability input process `μ`, causal
measurable `L²(μ)` target `R_target`, accuracy `ε > 0`, and failure probability `δ ∈ (0, 1)`,
there exist Procedure 1 parameters `(N, T₀, R, M)`, an open high-probability event `E` with
`ℙ(E) > 1 - δ`, and a uniformly bounded measurable readout map `W` achieving `L²(μ)` error `< ε`
for every `ω ∈ E`. -/
theorem general_ESN_approximation_theorem_open {d : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hsupp : SupportedInSet μ D)
    {R_target : SeqSpace d → ℝ} (hR_causal : IsCausalFunctional R_target)
    (hR_meas : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M C_W : ℝ) (E : Set (ProcSampleSpace d N T₀))
      (W : ProcSampleSpace d N T₀ → EuclideanSpace ℝ (Fin (esnDim d N T₀))),
      0 < N ∧ 0 < R ∧ 0 < M ∧ 0 ≤ C_W ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      IsOpen E ∧ Measurable W ∧ (∀ ω, ‖W ω‖ ≤ C_W) ∧
      1 - δ < (procWeightMeasure d N T₀ R M).real E ∧
      ∀ ω ∈ E,
        Real.sqrt (∫ z, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
          (procESN_hasCausalESP d N T₀ ω.1 ω.2) (W ω) z - R_target z) ^ 2 ∂μ) < ε := by
  obtain ⟨T₀, g, KT₀, M, hg_cont, hKT₀, hM_pos, hKT₀_norm, hae_KT₀, hg_L2_μ, hg_err⟩ :=
    exists_cylinder_L2_approx hD hsupp hR_causal hR_meas hR_L2 (by positivity : 0 < ε / 2)
  have hae_M : ∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M := fun k ↦ by
    filter_upwards [hae_KT₀ k] with z hz; exact hKT₀_norm _ hz
  obtain ⟨m, c, w, b, bias, hridge⟩ :=
    Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact hKT₀ hg_cont.continuousOn
      (by positivity : 0 < ε / 4)
  let m' : ℕ := m + 1
  let c' : Fin m' → ℝ := Fin.snoc c (2 * bias)
  let w' : Fin m' → EuclideanSpace ℝ (Fin (d * (T₀ + 1))) := Fin.snoc w 0
  let b' : Fin m' → ℝ := Fin.snoc b (1 / 2)
  have hfold : ∀ v : EuclideanSpace ℝ (Fin (d * (T₀ + 1))),
      ∑ j : Fin m', c' j * Real.relu (inner ℝ (w' j) v + b' j) =
        Real.reluRidgeNet c w b bias v := fun v ↦ by
    rw [Real.reluRidgeNet_def, Fin.sum_univ_castSucc]
    simp only [c', w', b', Fin.snoc_castSucc, Fin.snoc_last, inner_zero_left, zero_add]
    rw [Real.relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  let R : ℝ := 1
  have hR_pos : 0 < R := zero_lt_one
  let L : ℝ := max (M * R) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let s : Fin m' → ℝ := fun j ↦ min (R / (2 * (‖w' j‖ + 1))) (L / (2 * (|b' j| + 1)))
  have hs_pos : ∀ j : Fin m', 0 < s j := fun j ↦
    lt_min (div_pos hR_pos (by positivity)) (div_pos hL_pos (by positivity))
  let w'' : Fin m' → EuclideanSpace ℝ (Fin (d * (T₀ + 1))) := fun j ↦ s j • w' j
  let b'' : Fin m' → ℝ := fun j ↦ s j * b' j
  let c'' : Fin m' → ℝ := fun j ↦ c' j / s j
  have hw''_norm : ∀ j : Fin m', ‖w'' j‖ < R / 2 := fun j ↦ by
    have h1 : s j ≤ R / (2 * (‖w' j‖ + 1)) := min_le_left _ _
    have hden : 0 < 2 * (‖w' j‖ + 1) := by positivity
    rw [norm_smul, Real.norm_of_nonneg (hs_pos j).le]
    exact ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hR_pos hden))).trans_eq (by field_simp)
  have hb''_abs : ∀ j : Fin m', |b'' j| < L / 2 := fun j ↦ by
    have h1 : s j ≤ L / (2 * (|b' j| + 1)) := min_le_right _ _
    have hden : 0 < 2 * (|b' j| + 1) := by positivity
    rw [abs_mul, abs_of_pos (hs_pos j)]
    exact ((mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hL_pos hden))).trans_eq (by field_simp)
  have hscale : ∀ v : EuclideanSpace ℝ (Fin (d * (T₀ + 1))),
      ∑ j : Fin m', c'' j * Real.relu (inner ℝ (w'' j) v + b'' j) =
        Real.reluRidgeNet c w b bias v := fun v ↦ by
    rw [← hfold v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsj : s j ≠ 0 := (hs_pos j).ne'
    dsimp only [c'', w'', b'']
    rw [real_inner_smul_left, ← mul_add, Real.relu_smul_of_nonneg (hs_pos j).le]; field_simp
  obtain ⟨N, C_W, E, W_sel, hN_pos, hCW_nonneg, hE_open, hW_meas, hW_bound, hE_prob, hE_hit⟩ :=
    exists_random_ridge_hit hR_pos hM_pos (by positivity : 0 < ε / 4) hδ.1
      c'' w'' b'' hw''_norm hb''_abs
  refine ⟨N, T₀, R, M, C_W, E, W_sel, hN_pos, hR_pos, hM_pos, hCW_nonneg, hae_M, hE_open,
    hW_meas, hW_bound, hE_prob, fun ω hω ↦ ?_⟩
  let H : SeqSpace d → ℝ :=
    esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
      (procESN_hasCausalESP d N T₀ ω.1 ω.2) (W_sel ω)
  have hH_cont : Continuous H := by
    have h1 : Continuous (fun z : SeqSpace d ↦
        inner ℝ (W_sel ω) (procFullState d N T₀ ω.1 ω.2 z)) :=
      continuous_const.inner (continuous_procFullState d N T₀ ω.1 ω.2)
    simpa only [H, esnOutputFunctional_def, esnFunctional_procESN_eq] using h1
  have hH_pt : ∀ z : SeqSpace d, pastWindowVec d T₀ z ∈ KT₀ →
      |H z - g (pastWindowVec d T₀ z)| ≤ ε / 2 := fun z hz ↦ by
    let v := pastWindowVec d T₀ z
    have h1 : |g v - Real.reluRidgeNet c w b bias v| < ε / 4 := hridge v hz
    have h2 : |H z - Real.reluRidgeNet c w b bias v| ≤ ε / 4 := by
      rw [← hscale v]; exact hE_hit ω hω z (hKT₀_norm v hz)
    have htri := abs_sub_le (H z) (Real.reluRidgeNet c w b bias v) (g v)
    rw [abs_sub_comm (Real.reluRidgeNet c w b bias v) (g v)] at htri
    linarith
  have hH_L2_μ : MemLp H 2 μ := by
    have hdiff : MemLp (fun z ↦ H z - g (pastWindowVec d T₀ z)) 2 μ := by
      refine MemLp.of_bound
        (hH_cont.sub (hg_cont.comp (continuous_pastWindowVec d T₀))).aestronglyMeasurable
        (ε / 2) ?_
      filter_upwards [hae_KT₀ 0] with z hz
      simpa [Real.norm_eq_abs] using hH_pt z (by simpa using hz)
    have heq : H = (fun z ↦ H z - g (pastWindowVec d T₀ z)) +
        (fun z ↦ g (pastWindowVec d T₀ z)) := by ext z; simp
    rw [heq]; exact hdiff.add hg_L2_μ
  have hH_g_err : Real.sqrt (∫ z, (H z - g (pastWindowVec d T₀ z)) ^ 2 ∂μ) ≤ ε / 2 := by
    refine sqrt_integral_sq_le_of_ae_abs_le
      (hH_cont.sub (hg_cont.comp (continuous_pastWindowVec d T₀))).aestronglyMeasurable
      (by positivity) ?_
    filter_upwards [hae_KT₀ 0] with z hz; exact hH_pt z (by simpa using hz)
  have htri := sqrt_integral_sq_sub_le hH_L2_μ hg_L2_μ hR_L2
  change Real.sqrt (∫ z, (H z - R_target z) ^ 2 ∂μ) < ε
  linarith

/-- Universal `L²` approximation of causal square-integrable functionals on compactly supported
input processes by randomly initialised ReLU Echo State Networks from Procedure 1
(Gonon–Grigoryeva–Ortega 2020). -/
theorem general_ESN_approximation_theorem {d : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hsupp : SupportedInSet μ D)
    {R_target : SeqSpace d → ℝ} (hR_causal : IsCausalFunctional R_target)
    (hR_meas : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M : ℝ),
      0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      1 - δ ≤ (procWeightMeasure d N T₀ R M).real
        {ω | ∃ W : EuclideanSpace ℝ (Fin (esnDim d N T₀)),
          Real.sqrt (∫ z, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
            (procESN_hasCausalESP d N T₀ ω.1 ω.2) W z - R_target z) ^ 2 ∂μ) < ε} := by
  obtain ⟨N, T₀, R, M, _, E, W, _, hR_pos, hM_pos, _, hae_M, _, _, _, hE_prob, hE_err⟩ :=
    general_ESN_approximation_theorem_open hD hsupp hR_causal hR_meas hR_L2 hε hδ
  have hprob := isProbabilityMeasure_procWeightMeasure d N T₀ hR_pos M
  exact ⟨N, T₀, R, M, hR_pos, hM_pos, hae_M,
    hE_prob.le.trans (measureReal_mono (fun ω hω ↦ ⟨W ω, hE_err ω hω⟩))⟩

/-- Squared-error form (`∫ (H_W - R_target)^2 dμ < ε`) of the random ESN universal approximation
theorem with an explicit open high-probability event and measurable bounded readout selection. -/
theorem general_ESN_approximation_theorem_sq {d : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hsupp : SupportedInSet μ D)
    {R_target : SeqSpace d → ℝ} (hR_causal : IsCausalFunctional R_target)
    (hR_meas : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M C_W : ℝ) (E : Set (ProcSampleSpace d N T₀))
      (W : ProcSampleSpace d N T₀ → EuclideanSpace ℝ (Fin (esnDim d N T₀))),
      0 < N ∧ 0 < R ∧ 0 < M ∧ 0 ≤ C_W ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      IsOpen E ∧ Measurable W ∧ (∀ ω, ‖W ω‖ ≤ C_W) ∧
      1 - δ < (procWeightMeasure d N T₀ R M).real E ∧
      ∀ ω ∈ E,
        ∫ z, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
          (procESN_hasCausalESP d N T₀ ω.1 ω.2) (W ω) z - R_target z) ^ 2 ∂μ < ε := by
  obtain ⟨N, T₀, R, M, C_W, E, W, hN, hR, hM, hCW, hae_M, hE_open, hW_meas, hW_bd,
      hE_prob, hE_err⟩ :=
    general_ESN_approximation_theorem_open hD hsupp hR_causal hR_meas hR_L2
      (Real.sqrt_pos.mpr hε) hδ
  refine ⟨N, T₀, R, M, C_W, E, W, hN, hR, hM, hCW, hae_M, hE_open, hW_meas, hW_bd, hE_prob,
    fun ω hω ↦ ?_⟩
  have hlt := hE_err ω hω
  have hnn : 0 ≤ ∫ z, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
      (procESN_hasCausalESP d N T₀ ω.1 ω.2) (W ω) z - R_target z) ^ 2 ∂μ :=
    integral_nonneg fun z ↦ sq_nonneg _
  have hsq : (Real.sqrt (∫ z, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
      (procESN_hasCausalESP d N T₀ ω.1 ω.2) (W ω) z - R_target z) ^ 2 ∂μ)) ^ 2 <
      (Real.sqrt ε) ^ 2 :=
    pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt hnn, Real.sq_sqrt hε.le] at hsq

end

end Papers.arxiv_2102_06258
