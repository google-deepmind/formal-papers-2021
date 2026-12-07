module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Survival.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim

/-!
# Single-Point Pricing Model, Objectives, and $\alpha$-Strong Regularity

This module formalizes Section 2 (Problem Formulation and Approach Overview) of Amine Allouah,
Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point* (`arXiv:2103.05611v2`).

## Main definitions

* `Papers.arxiv_2103_05611.survival`: left-continuous complementary cumulative distribution
  function $\overline{F}_\mu(v) = \mathbb{P}_\mu[V \ge v] = (\mu(\mathrm{Ici}\ v)).\mathrm{toReal}$.
* `Papers.arxiv_2103_05611.mechSet`, `Papers.arxiv_2103_05611.detMechSet`,
  `Papers.arxiv_2103_05611.scaleMeasure`: general randomized pricing mechanisms $\mathcal{P}$,
  deterministic posted-price mechanisms $\mathcal{P}_d$, and positive price rescaling
  $\hat{\Psi}(u) = \Psi(u w)$.
* `Papers.arxiv_2103_05611.expectedRevenue`, `Papers.arxiv_2103_05611.oracleOpt`,
  `Papers.arxiv_2103_05611.IsOptimalReserve`, `Papers.arxiv_2103_05611.competitiveRatio`,
  `Papers.arxiv_2103_05611.worstCaseRatio`, `Papers.arxiv_2103_05611.maximinRatio`: seller
  expected revenue, full-information benchmark $\mathrm{opt}(F)$, competitive ratio $R(\Psi, F)$,
  and maximin ratio $\mathcal{R}(\mathcal{P}', \mathcal{F})$.
* `Papers.arxiv_2103_05611.generalDistSet`,
  `Papers.arxiv_2103_05611.IsAlphaStronglyRegular`,
  `Papers.arxiv_2103_05611.alphaRegularDistSet`: nonparametric class $\mathcal{G}(w, I)$ and
  $\alpha$-strongly regular subclass $\mathcal{F}_\alpha(w, I)$ ($\alpha = 0$ regular,
  $\alpha = 1$ monotone hazard rate).

## Main results

* `Papers.arxiv_2103_05611.survival_eq_leftLim_survivalFun`: identification of `survival μ` with
  the left limit of `ProbabilityTheory.survivalFun μ`.
* `Papers.arxiv_2103_05611.expectedRevenue_eq_integral_indicator`: Fubini revenue identity
  $\int p \, \overline{F}_\mu(p) \, d\Psi(p) =
  \int (\int p \mathbf{1}_{v \ge p} \, d\mu(v)) \, d\Psi(p)$.
* `Papers.arxiv_2103_05611.exists_isOptimalReserve`: attainment of
  $\mathrm{opt}(\mu) \in (0, \infty)$ at a positive optimal reserve price $r > 0$ for every
  $\mu \in \mathcal{G}(w, I)$.
* `Papers.arxiv_2103_05611.maximinRatio_eq_sSup_feasible`: epigraph linear-program equivalence
  for $\mathcal{R}(\mathcal{P}', \mathcal{F})$.
* `Papers.arxiv_2103_05611.alphaRegularDistSet_antitone`: nesting
  $\mathcal{F}_{\alpha_2}(w, I) \subseteq \mathcal{F}_{\alpha_1}(w, I)$ for
  $0 \le \alpha_1 \le \alpha_2 \le 1$, with canonical witnesses
  `Papers.arxiv_2103_05611.dirac_mem_alphaRegularDistSet` and
  `Papers.arxiv_2103_05611.unitExpMeasure_mem_alphaRegularDistSet`.
* `Papers.arxiv_2103_05611.maximinRatio_le_finset_avg`,
  `Papers.arxiv_2103_05611.maximinRatio_le_integral`: Yao's minimax upper bounds for finite
  and continuous adversarial mixtures.

## Formalization notes

* Section 2 (`Main_MS_paper_R1.tex:779,860`) writes $(1 - \alpha)v - \overline{F}(v)/f(v)$
  (and $(1 - \alpha)v - f(v)/\overline{F}(v)$) non-increasing; consistent with l. 775 and
  Appendix A (`l. 2203`), `Papers.arxiv_2103_05611.IsAlphaStronglyRegular` uses the monotone
  non-decreasing $\alpha$-virtual value $(1 - \alpha)v - \overline{F}(v)/f(v)$ on the open
  support interval.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_05611

/-! ### Left-continuous survival function $\overline{F}_\mu$ -/

/-- Left-continuous survival (complementary cumulative distribution) function
$\overline{F}_\mu(v) = \mathbb{P}_\mu[V \ge v] = (\mu(\mathrm{Ici}\ v)).\mathrm{toReal}$. -/
@[expose]
def survival (μ : Measure ℝ) (v : ℝ) : ℝ :=
  (μ (Set.Ici v)).toReal

theorem survival_def (μ : Measure ℝ) (v : ℝ) :
    survival μ v = (μ (Set.Ici v)).toReal :=
  rfl

@[simp]
theorem survival_nonneg (μ : Measure ℝ) (v : ℝ) : 0 ≤ survival μ v :=
  ENNReal.toReal_nonneg

@[simp]
theorem survival_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
    survival μ v ≤ 1 := by
  rw [survival_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

theorem survival_antitone (μ : Measure ℝ) [IsFiniteMeasure μ] : Antitone (survival μ) := by
  intro x y hxy
  rw [survival_def, survival_def]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ici_subset_Ici.2 hxy))

theorem measurable_survival (μ : Measure ℝ) : Measurable (survival μ) :=
  ENNReal.measurable_toReal.comp
    (Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ici_subset_Ici.2 h))

theorem survival_eq_one_of_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {v : ℝ} (hv : v ≤ 0) : survival μ v = 1 := by
  rw [survival_def]
  have hsub : (Set.Iio (0 : ℝ))ᶜ ⊆ Set.Ici v := fun x hx ↦ hv.trans (not_lt.1 hx)
  have hge : 1 ≤ μ (Set.Ici v) := by
    calc
      (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (Set.Iio 0) + μ ((Set.Iio 0)ᶜ) := (measure_add_measure_compl measurableSet_Iio).symm
      _ = μ ((Set.Iio 0)ᶜ) := by rw [h0, zero_add]
      _ ≤ μ (Set.Ici v) := measure_mono hsub
  have heq : μ (Set.Ici v) = 1 := le_antisymm prob_le_one hge
  rw [heq, ENNReal.toReal_one]

@[simp]
theorem survival_dirac (r v : ℝ) :
    survival (Measure.dirac r) v = if v ≤ r then 1 else 0 := by
  rw [survival_def, Measure.dirac_apply' _ measurableSet_Ici]
  split_ifs with h
  · simp [Set.mem_Ici.2 h]
  · simp [Set.mem_Ici, h]

theorem tendsto_survival_nhdsWithin_Iio (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Tendsto (survival μ) (nhdsWithin x (Set.Iio x)) (nhds (survival μ x)) := by
  have hiInter : Set.Ici x = ⋂ n : ℕ, Set.Ici (x - 1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_Ici, Set.mem_iInter, sub_le_iff_le_add]
    refine ⟨fun h n ↦ h.trans (le_add_of_nonneg_right (by positivity)), fun h ↦ ?_⟩
    have htend : Tendsto (fun n : ℕ ↦ y + 1 / ((n : ℝ) + 1)) atTop (nhds y) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using (tendsto_const_nhds (x := y)).add hdiv
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds (x := x)) htend (Eventually.of_forall h)
  have hanti : Antitone (fun n : ℕ ↦ Set.Ici (x - 1 / ((n : ℝ) + 1))) := by
    intro m n hmn
    refine Set.Ici_subset_Ici.2 (sub_le_sub_left ?_ x)
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)
  have hmeas : Tendsto (fun n : ℕ ↦ μ (Set.Ici (x - 1 / ((n : ℝ) + 1)))) atTop
      (nhds (μ (Set.Ici x))) := by
    rw [hiInter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
  have hreal : Tendsto (fun n : ℕ ↦ survival μ (x - 1 / ((n : ℝ) + 1))) atTop
      (nhds (survival μ x)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hmeas
  rw [Metric.tendsto_nhds] at hreal ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hreal ε hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hyIio ↦ ?_⟩
  rw [Real.dist_eq] at hy
  have hyx : y < x := hyIio
  have hNx : x - 1 / ((N : ℝ) + 1) ≤ y := by linarith [abs_sub_lt_iff.1 hy]
  have hmono1 : survival μ x ≤ survival μ y := survival_antitone μ hyx.le
  have hmono2 : survival μ y ≤ survival μ (x - 1 / ((N : ℝ) + 1)) := survival_antitone μ hNx
  have hdistN := hN N le_rfl
  rw [Real.dist_eq] at hdistN ⊢
  have hmonoN : survival μ x ≤ survival μ (x - 1 / ((N : ℝ) + 1)) :=
    survival_antitone μ (by linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity])
  rw [abs_of_nonneg (sub_nonneg.2 hmono1)]
  rw [abs_of_nonneg (sub_nonneg.2 hmonoN)] at hdistN
  linarith

theorem tendsto_survival_atTop_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (survival μ) atTop (nhds 0) := by
  have hiInter : (∅ : Set ℝ) = ⋂ n : ℕ, Set.Ici (n : ℝ) := by
    ext y
    simp only [Set.mem_empty_iff_false, Set.mem_iInter, Set.mem_Ici, false_iff,
      not_forall, not_le]
    exact exists_nat_gt y
  have hanti : Antitone (fun n : ℕ ↦ Set.Ici (n : ℝ)) :=
    fun m n hmn ↦ Set.Ici_subset_Ici.2 (Nat.cast_le.2 hmn)
  have hmeas : Tendsto (fun n : ℕ ↦ μ (Set.Ici (n : ℝ))) atTop (nhds 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun _ ↦ measurableSet_Ici.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rw [← hiInter, measure_empty] at h
    exact h
  have hreal : Tendsto (fun n : ℕ ↦ survival μ (n : ℝ)) atTop (nhds 0) := by
    simpa only [survival_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas
  rw [Metric.tendsto_nhds] at hreal ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hreal ε hε)
  refine eventually_atTop.2 ⟨(N : ℝ), fun y hy ↦ ?_⟩
  have hdistN := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (survival_nonneg μ _)] at hdistN ⊢
  exact (survival_antitone μ hy).trans_lt hdistN

theorem survival_eq_leftLim_survivalFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
    survival μ v = leftLim (survivalFun μ) v :=
  (leftLim_survivalFun μ v).symm

theorem survival_eq_survivalFun_of_continuousAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v : ℝ} (hcont : ContinuousAt (survivalFun μ) v) :
    survival μ v = survivalFun μ v := by
  rw [survival_eq_leftLim_survivalFun,
    leftLim_eq_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)]

theorem survival_eq_survivalFun_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (v : ℝ) :
    survival μ v = survivalFun μ v :=
  survival_eq_survivalFun_of_continuousAt (continuous_survivalFun_of_noAtoms μ).continuousAt

theorem survival_eq_one_sub_leftLim_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    survival μ x = 1 - leftLim (cdf μ) x := by
  rw [survival_def, Measure.leftLim_cdf μ x, measureReal_def,
    show Set.Ici x = (Set.Iio x)ᶜ by ext; simp,
    measure_compl measurableSet_Iio (measure_ne_top μ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

theorem survival_measure_of_isCdf {F : ℝ → ℝ} (hF : IsCdf F) (x : ℝ) :
    survival hF.toStieltjesFunction.measure x = 1 - leftLim F x := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  rw [survival_eq_one_sub_leftLim_cdf, hF.cdf_measure]

theorem measure_Iio_zero_of_isCdf {F : ℝ → ℝ} (hF : IsCdf F) (h0 : ∀ x < 0, F x = 0) :
    hF.toStieltjesFunction.measure (Set.Iio 0) = 0 := by
  have hiUnion : Set.Iio (0 : ℝ) = ⋃ n : ℕ, Set.Iic (-(1 / ((n : ℝ) + 1))) := by
    ext x
    simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic, le_neg]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hx)
    exact ⟨n, by linarith⟩
  rw [hiUnion, measure_iUnion_null_iff]
  intro n
  have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_lt_zero.2 (by positivity)
  rw [StieltjesFunction.measure_Iic _
    (by simpa [hF.coe_toStieltjesFunction] using hF.tendsto_atBot),
    hF.coe_toStieltjesFunction, sub_zero, h0 _ hneg, ENNReal.ofReal_zero]

/-! ### Pricing mechanisms, expected revenue, and competitive ratio -/

/-- General randomized pricing mechanisms $\mathcal{P}$: Borel probability measures on
$\mathbb{R}$ supported on $[0, \infty)$. -/
@[expose]
def mechSet : Set (Measure ℝ) :=
  {Ψ | IsProbabilityMeasure Ψ ∧ Ψ (Set.Iio 0) = 0}

theorem mechSet_def :
    mechSet = {Ψ | IsProbabilityMeasure Ψ ∧ Ψ (Set.Iio 0) = 0} :=
  rfl

theorem mem_mechSet_iff {Ψ : Measure ℝ} :
    Ψ ∈ mechSet ↔ IsProbabilityMeasure Ψ ∧ Ψ (Set.Iio 0) = 0 :=
  Iff.rfl

private lemma ae_nonneg_of_mem_mechSet {μ : Measure ℝ} (hμ : μ ∈ mechSet) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [ae_iff, hset]
  exact hμ.2

/-- Deterministic posted-price mechanisms $\mathcal{P}_d = \{\delta_\gamma : \gamma \ge 0\}$. -/
@[expose]
def detMechSet : Set (Measure ℝ) :=
  {Ψ | ∃ γ ≥ 0, Ψ = Measure.dirac γ}

theorem detMechSet_def :
    detMechSet = {Ψ | ∃ γ ≥ 0, Ψ = Measure.dirac γ} :=
  rfl

theorem mem_detMechSet_iff {Ψ : Measure ℝ} :
    Ψ ∈ detMechSet ↔ ∃ γ ≥ 0, Ψ = Measure.dirac γ :=
  Iff.rfl

theorem detMechSet_subset_mechSet : detMechSet ⊆ mechSet := by
  rintro Ψ ⟨γ, hγ, rfl⟩
  refine ⟨inferInstance, ?_⟩
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp [Set.mem_Iio, hγ]

theorem dirac_mem_detMechSet {γ : ℝ} (hγ : 0 ≤ γ) : Measure.dirac γ ∈ detMechSet :=
  ⟨γ, hγ, rfl⟩

theorem dirac_mem_mechSet {γ : ℝ} (hγ : 0 ≤ γ) : Measure.dirac γ ∈ mechSet :=
  detMechSet_subset_mechSet (dirac_mem_detMechSet hγ)

theorem nonempty_detMechSet : detMechSet.Nonempty :=
  ⟨Measure.dirac 1, dirac_mem_detMechSet zero_le_one⟩

theorem nonempty_mechSet : mechSet.Nonempty :=
  nonempty_detMechSet.mono detMechSet_subset_mechSet

/-- Rescaled measure $x \mapsto c x$, used to normalize prices by the historical price $w > 0$
via $\hat{\Psi}(u) = \Psi(u w)$. -/
@[expose]
def scaleMeasure (c : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  Measure.map (fun x ↦ c * x) μ

theorem scaleMeasure_def (c : ℝ) (μ : Measure ℝ) :
    scaleMeasure c μ = Measure.map (fun x ↦ c * x) μ :=
  rfl

theorem scaleMeasure_mem_mechSet {c : ℝ} (hc : 0 < c) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    scaleMeasure c Ψ ∈ mechSet := by
  obtain ⟨hprob, h0⟩ := hΨ
  have : IsProbabilityMeasure Ψ := hprob
  refine ⟨by rw [scaleMeasure_def]; infer_instance, ?_⟩
  rw [scaleMeasure_def, Measure.map_apply (continuous_const_mul c).measurable measurableSet_Iio]
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, mul_neg_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 (not_lt_of_gt hc)),
      fun hx ↦ Or.inl ⟨hc, hx⟩⟩
  rw [hpre, h0]

theorem survival_scaleMeasure {c : ℝ} (hc : 0 < c) (μ : Measure ℝ) (v : ℝ) :
    survival (scaleMeasure c μ) v = survival μ (v / c) := by
  rw [survival_def, survival_def, scaleMeasure_def,
    Measure.map_apply (continuous_const_mul c).measurable measurableSet_Ici]
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Set.Ici v = Set.Ici (v / c) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici]
    exact (div_le_iff₀' hc).symm
  rw [hpre]

theorem integral_scaleMeasure {c : ℝ} (μ : Measure ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ u, g u ∂(scaleMeasure c μ) = ∫ x, g (c * x) ∂μ := by
  rw [scaleMeasure_def]
  exact integral_map (continuous_const_mul c).measurable.aemeasurable hg.aestronglyMeasurable

/-- Seller's expected revenue $\int_{[0, \infty)} p \, \overline{F}_\mu(p) \, d\Psi(p)$ under
mechanism $\Psi$ and value distribution $\mu$. -/
@[expose]
def expectedRevenue (Ψ μ : Measure ℝ) : ℝ :=
  ∫ p, p * survival μ p ∂Ψ

theorem expectedRevenue_def (Ψ μ : Measure ℝ) :
    expectedRevenue Ψ μ = ∫ p, p * survival μ p ∂Ψ :=
  rfl

@[simp]
theorem expectedRevenue_dirac {γ : ℝ} (_hγ : 0 ≤ γ) (μ : Measure ℝ) :
    expectedRevenue (Measure.dirac γ) μ = γ * survival μ γ := by
  rw [expectedRevenue_def, integral_dirac]

theorem expectedRevenue_nonneg {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) (μ : Measure ℝ) :
    0 ≤ expectedRevenue Ψ μ := by
  rw [expectedRevenue_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
  exact mul_nonneg hp (survival_nonneg μ p)

theorem expectedRevenue_eq_integral_indicator {Ψ μ : Measure ℝ}
    (hΨ : Ψ ∈ mechSet) (hμ : μ ∈ mechSet) :
    expectedRevenue Ψ μ = ∫ p, (∫ v, (if p ≤ v then p else 0) ∂μ) ∂Ψ := by
  have : IsProbabilityMeasure μ := hμ.1
  rw [expectedRevenue_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p _
  have hind : (fun v : ℝ ↦ if p ≤ v then p else 0) = Set.indicator (Set.Ici p) (fun _ ↦ p) := by
    ext v; simp [Set.indicator]
  rw [hind, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
    measureReal_def, mul_comm, survival_def]

/-- Full-information oracle benchmark
$\mathrm{opt}(\mu) = \sup_{p \ge 0} p \, \overline{F}_\mu(p)$. -/
@[expose]
def oracleOpt (μ : Measure ℝ) : ℝ :=
  sSup ((fun p : ℝ ↦ p * survival μ p) '' Set.Ici 0)

theorem oracleOpt_def (μ : Measure ℝ) :
    oracleOpt μ = sSup ((fun p : ℝ ↦ p * survival μ p) '' Set.Ici 0) :=
  rfl

theorem mul_survival_le_integral {μ : Measure ℝ} (hμ : μ ∈ mechSet) (hint : Integrable id μ)
    {p : ℝ} (_hp : 0 ≤ p) :
    p * survival μ p ≤ ∫ v, v ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have h1 : p * survival μ p = ∫ v, Set.indicator (Set.Ici p) (fun _ ↦ p) v ∂μ := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      measureReal_def, mul_comm, survival_def]
  rw [h1]
  refine integral_mono_ae ((integrable_const p).indicator measurableSet_Ici) hint ?_
  filter_upwards [ae_nonneg_of_mem_mechSet hμ] with v hv
  by_cases hvp : p ≤ v
  · simp [Set.indicator, hvp]
  · simpa [Set.indicator, hvp] using hv

theorem bddAbove_rev_image {μ : Measure ℝ} (hμ : μ ∈ mechSet) (hint : Integrable id μ) :
    BddAbove ((fun p : ℝ ↦ p * survival μ p) '' Set.Ici 0) :=
  ⟨∫ v, v ∂μ, by rintro _ ⟨p, hp, rfl⟩; exact mul_survival_le_integral hμ hint hp⟩

theorem mul_survival_le_oracleOpt {μ : Measure ℝ} (hμ : μ ∈ mechSet) (hint : Integrable id μ)
    {p : ℝ} (hp : 0 ≤ p) :
    p * survival μ p ≤ oracleOpt μ :=
  le_csSup (bddAbove_rev_image hμ hint) ⟨p, hp, rfl⟩

theorem oracleOpt_le_integral {μ : Measure ℝ} (hμ : μ ∈ mechSet) (hint : Integrable id μ) :
    oracleOpt μ ≤ ∫ v, v ∂μ := by
  refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact mul_survival_le_integral hμ hint hp

theorem oracleOpt_pos {μ : Measure ℝ} (hμ : μ ∈ mechSet) (hmean : 0 < ∫ v, v ∂μ) :
    0 < oracleOpt μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hint : Integrable id μ :=
    not_not.1 fun h ↦ absurd (integral_undef h) hmean.ne'
  by_contra! hle
  have h0 : ∀ p ≥ 0, p * survival μ p ≤ 0 :=
    fun p hp ↦ (mul_survival_le_oracleOpt hμ hint hp).trans hle
  have hsurv0 : ∀ p > 0, survival μ p = 0 := by
    intro p hp
    have hmul := h0 p hp.le
    exact le_antisymm (nonpos_of_mul_nonpos_right hmul hp) (survival_nonneg μ p)
  have hμpos : μ (Set.Ioi 0) = 0 := by
    have hiUnion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)) := by
      ext v
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      exact ⟨fun hv ↦ (exists_nat_one_div_lt hv).imp fun n hn ↦ hn.le,
        fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
    rw [hiUnion, measure_iUnion_null_iff]
    intro n
    have hs := hsurv0 (1 / ((n : ℝ) + 1)) (by positivity)
    rw [survival_def, ENNReal.toReal_eq_zero_iff] at hs
    exact hs.resolve_right (measure_ne_top μ _)
  have hae0 : ∀ᵐ v ∂μ, v = 0 := by
    have hlt : μ (Set.Iio 0) = 0 := hμ.2
    have hgt : μ (Set.Ioi 0) = 0 := hμpos
    rw [ae_iff]
    have hsub : {v : ℝ | v ≠ 0} ⊆ Set.Iio 0 ∪ Set.Ioi 0 := fun v hv ↦ lt_or_gt_of_ne hv
    exact measure_mono_null hsub (measure_union_null hlt hgt)
  have hint0 : ∫ v, v ∂μ = 0 := by
    rw [integral_congr_ae hae0, integral_zero]
  linarith

@[simp]
theorem oracleOpt_dirac {r : ℝ} (hr : 0 ≤ r) : oracleOpt (Measure.dirac r) = r := by
  have hmem : Measure.dirac r ∈ mechSet := dirac_mem_mechSet hr
  have hint : Integrable id (Measure.dirac r) := integrable_dirac (by simp)
  refine le_antisymm ?_ ?_
  · exact (oracleOpt_le_integral hmem hint).trans_eq (by simp)
  · simpa using mul_survival_le_oracleOpt hmem hint hr

/-- Predicate asserting that $r \ge 0$ is an optimal oracle reserve price for distribution
$\mu$. -/
@[expose]
def IsOptimalReserve (μ : Measure ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ r * survival μ r = oracleOpt μ

theorem isOptimalReserve_def (μ : Measure ℝ) (r : ℝ) :
    IsOptimalReserve μ r ↔ 0 ≤ r ∧ r * survival μ r = oracleOpt μ :=
  Iff.rfl

theorem exists_isOptimalReserve {μ : Measure ℝ} (hμ : μ ∈ mechSet)
    (hint : Integrable id μ) (hmean : 0 < ∫ v, v ∂μ) :
    ∃ r > 0, IsOptimalReserve μ r := by
  have : IsProbabilityMeasure μ := hμ.1
  let rev : ℝ → ℝ := fun p ↦ p * survival μ p
  have hopt : 0 < oracleOpt μ := oracleOpt_pos hμ hmean
  have hlim : Tendsto rev atTop (nhds 0) := by
    have ht : Tendsto (fun p : ℝ ↦ ∫ v, Set.indicator (Set.Ici p) id v ∂μ)
        atTop (nhds 0) := by
      have hzero : ∫ _ : ℝ, (0 : ℝ) ∂μ = 0 := by simp
      rw [← hzero]
      refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖v‖)
        (Eventually.of_forall fun p ↦ (hint.indicator measurableSet_Ici).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ Eventually.of_forall fun v ↦ by
          by_cases h : p ≤ v <;> simp [Set.indicator, h])
        hint.norm (by
          filter_upwards with v
          have hev : ∀ᶠ p : ℝ in atTop, Set.indicator (Set.Ici p) id v = 0 :=
            eventually_atTop.2 ⟨v + 1, fun p hp ↦ by
              simp [Set.indicator, show ¬(p ≤ v) by linarith]⟩
          exact tendsto_const_nhds.congr' (hev.mono fun p hp ↦ hp.symm))
    rw [Metric.tendsto_nhds] at ht ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ht ε hε)
    refine eventually_atTop.2 ⟨max 0 M, fun p hp ↦ ?_⟩
    have hp0 : 0 ≤ p := (le_max_left 0 M).trans hp
    have hpM : M ≤ p := (le_max_right 0 M).trans hp
    have h1 : rev p ≤ ∫ v, Set.indicator (Set.Ici p) id v ∂μ := by
      have hind1 : rev p = ∫ v, Set.indicator (Set.Ici p) (fun _ ↦ p) v ∂μ := by
        dsimp [rev]
        rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
          measureReal_def, mul_comm, survival_def]
      rw [hind1]
      refine integral_mono ((integrable_const p).indicator measurableSet_Ici)
        (hint.indicator measurableSet_Ici) fun v ↦ ?_
      by_cases hvp : p ≤ v
      · simp [Set.indicator, hvp]
      · simp [Set.indicator, hvp]
    have h2 := hM p hpM
    rw [Real.dist_eq, sub_zero] at h2 ⊢
    rw [abs_of_nonneg (mul_nonneg hp0 (survival_nonneg μ p))]
    exact h1.trans_lt (lt_of_le_of_lt (le_abs_self _) h2)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds (half_pos hopt)))
  let M : ℝ := max 1 B
  have hM0 : 0 ≤ M := by positivity
  have husc : UpperSemicontinuousOn rev (Set.Icc 0 M) := by
    intro p hp y hy
    have hrev_cont_left : Tendsto rev (nhdsWithin p (Set.Iio p)) (nhds (rev p)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul (tendsto_survival_nhdsWithin_Iio μ p)
    obtain ⟨δ1, hδ1, hleft⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hrev_cont_left (Iio_mem_nhds hy)))
    have hSurv_le : ∀ z, p ≤ z → survival μ z ≤ survival μ p :=
      fun z hz ↦ survival_antitone μ hz
    by_cases hsp : survival μ p = 0
    · have hp_pos : rev p = 0 := by simp [rev, hsp]
      have hy_pos : 0 < y := hp_pos ▸ hy
      refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨δ1, hδ1, fun z hz _ ↦ ?_⟩)
      rcases lt_or_ge z p with hzp | hpz
      · exact hleft hz hzp
      · have hsz : survival μ z = 0 :=
          le_antisymm ((hSurv_le z hpz).trans_eq hsp) (survival_nonneg μ z)
        simpa [rev, hsz] using hy_pos
    · have hsp_pos : 0 < survival μ p := lt_of_le_of_ne (survival_nonneg μ p) (Ne.symm hsp)
      let δ2 : ℝ := (y - rev p) / (2 * survival μ p)
      have hδ2 : 0 < δ2 := div_pos (sub_pos.2 hy) (by positivity)
      refine eventually_nhdsWithin_iff.2
        (Metric.eventually_nhds_iff.2 ⟨min δ1 δ2, lt_min hδ1 hδ2, fun z hz _ ↦ ?_⟩)
      rcases lt_or_ge z p with hzp | hpz
      · exact hleft (lt_of_lt_of_le hz (min_le_left _ _)) hzp
      · have hzp_lt : z - p < δ2 := by
          have := lt_of_lt_of_le hz (min_le_right _ _)
          rw [Real.dist_eq] at this
          exact (le_abs_self _).trans_lt this
        have h1 : z * survival μ z ≤ z * survival μ p :=
          mul_le_mul_of_nonneg_left (hSurv_le z hpz) (hp.1.trans hpz)
        have h2 : z * survival μ p < rev p + (y - rev p) / 2 := by
          have : (z - p) * survival μ p < (y - rev p) / 2 := by
            calc
              (z - p) * survival μ p < δ2 * survival μ p :=
                mul_lt_mul_of_pos_right hzp_lt hsp_pos
              _ = (y - rev p) / 2 := by
                dsimp [δ2]
                field_simp
          dsimp [rev] at this ⊢
          linarith
        linarith
  obtain ⟨r, hrIcc, hrmax⟩ := husc.exists_isMaxOn ⟨0, left_mem_Icc.2 hM0⟩ isCompact_Icc
  have hreq : rev r = oracleOpt μ := by
    refine le_antisymm (mul_survival_le_oracleOpt hμ hint hrIcc.1) ?_
    refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
    rintro _ ⟨p, hp0, rfl⟩
    by_cases hpM : p ≤ M
    · exact hrmax ⟨hp0, hpM⟩
    · have hpB : B ≤ p := (le_max_right 1 B).trans (le_of_not_ge hpM)
      have hlt : rev p < oracleOpt μ / 2 := hB p hpB
      have hor_le : oracleOpt μ / 2 ≤ rev r := by
        by_contra! hcon
        have hmax_le : ∀ x ∈ Set.Icc 0 M, rev x < oracleOpt μ / 2 :=
          fun x hx ↦ (hrmax hx).trans_lt hcon
        have hall : ∀ x ≥ 0, rev x < oracleOpt μ / 2 := by
          intro x hx
          by_cases hxM : x ≤ M
          · exact hmax_le x ⟨hx, hxM⟩
          · exact hB x ((le_max_right 1 B).trans (le_of_not_ge hxM))
        have hsup_le : oracleOpt μ ≤ oracleOpt μ / 2 := by
          refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          exact (hall x hx).le
        linarith
      linarith
  have hrpos : 0 < r := by
    rcases eq_or_lt_of_le hrIcc.1 with rfl | hlt
    · simp [rev] at hreq
      linarith
    · exact hlt
  exact ⟨r, hrpos, hrIcc.1, hreq⟩

theorem expectedRevenue_le_oracleOpt {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {μ : Measure ℝ} (hμ : μ ∈ mechSet) (hint : Integrable id μ) :
    expectedRevenue Ψ μ ≤ oracleOpt μ := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  rw [expectedRevenue_def]
  have h1 : ∀ᵐ p ∂Ψ, p * survival μ p ≤ oracleOpt μ := by
    filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
    exact mul_survival_le_oracleOpt hμ hint hp
  calc
    ∫ p, p * survival μ p ∂Ψ ≤ ∫ _, oracleOpt μ ∂Ψ := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) h1
      filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
      exact mul_nonneg hp (survival_nonneg μ p)
    _ = oracleOpt μ := by simp

/-- Competitive ratio
$R(\Psi, \mu) = \frac{\mathbb{E}_\Psi[p \, \overline{F}_\mu(p)]}{\mathrm{opt}(\mu)}$
of mechanism $\Psi$ against value distribution $\mu$. -/
@[expose]
def competitiveRatio (Ψ μ : Measure ℝ) : ℝ :=
  expectedRevenue Ψ μ / oracleOpt μ

theorem competitiveRatio_def (Ψ μ : Measure ℝ) :
    competitiveRatio Ψ μ = expectedRevenue Ψ μ / oracleOpt μ :=
  rfl

theorem competitiveRatio_nonneg {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) (μ : Measure ℝ) :
    0 ≤ competitiveRatio Ψ μ := by
  rw [competitiveRatio_def]
  refine div_nonneg (expectedRevenue_nonneg hΨ μ) ?_
  by_cases hne : ((fun p : ℝ ↦ p * survival μ p) '' Set.Ici 0).Nonempty
  · exact Real.sSup_nonneg (by rintro _ ⟨p, hp, rfl⟩; exact mul_nonneg hp (survival_nonneg μ p))
  · simp [oracleOpt_def, Set.not_nonempty_iff_eq_empty.1 hne]

theorem competitiveRatio_le_one {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {μ : Measure ℝ} (hμ : μ ∈ mechSet) (hint : Integrable id μ) (hmean : 0 < ∫ v, v ∂μ) :
    competitiveRatio Ψ μ ≤ 1 := by
  rw [competitiveRatio_def]
  exact (div_le_one (oracleOpt_pos hμ hmean)).2 (expectedRevenue_le_oracleOpt hΨ hμ hint)

@[simp]
theorem competitiveRatio_dirac {γ : ℝ} (hγ : 0 ≤ γ) (μ : Measure ℝ) :
    competitiveRatio (Measure.dirac γ) μ = γ * survival μ γ / oracleOpt μ := by
  rw [competitiveRatio_def, expectedRevenue_dirac hγ]

/-- Nature's worst-case ratio $\inf_{\mu \in \mathcal{F}} R(\Psi, \mu)$ for a fixed mechanism
$\Psi$ against distribution class $\mathcal{F}$. -/
@[expose]
def worstCaseRatio (Ψ : Measure ℝ) (F : Set (Measure ℝ)) : ℝ :=
  sInf ((fun μ ↦ competitiveRatio Ψ μ) '' F)

theorem worstCaseRatio_def (Ψ : Measure ℝ) (F : Set (Measure ℝ)) :
    worstCaseRatio Ψ F = sInf ((fun μ ↦ competitiveRatio Ψ μ) '' F) :=
  rfl

theorem worstCaseRatio_le {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) {F : Set (Measure ℝ)}
    {μ : Measure ℝ} (hμ : μ ∈ F) :
    worstCaseRatio Ψ F ≤ competitiveRatio Ψ μ := by
  rw [worstCaseRatio_def]
  refine csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩
  rintro _ ⟨ν, _, rfl⟩
  exact competitiveRatio_nonneg hΨ ν

theorem le_worstCaseRatio_iff {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) {F : Set (Measure ℝ)}
    (hF : F.Nonempty) {c : ℝ} :
    c ≤ worstCaseRatio Ψ F ↔ ∀ μ ∈ F, c ≤ competitiveRatio Ψ μ := by
  rw [worstCaseRatio_def,
    le_csInf_iff ⟨0, by rintro _ ⟨ν, _, rfl⟩; exact competitiveRatio_nonneg hΨ ν⟩ (hF.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem worstCaseRatio_nonneg {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) {F : Set (Measure ℝ)}
    (hF : F.Nonempty) :
    0 ≤ worstCaseRatio Ψ F :=
  (le_worstCaseRatio_iff hΨ hF).2 fun μ _ ↦ competitiveRatio_nonneg hΨ μ

theorem worstCaseRatio_antitone {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {F₁ F₂ : Set (Measure ℝ)} (hF₁ : F₁.Nonempty) (hsub : F₁ ⊆ F₂) :
    worstCaseRatio Ψ F₂ ≤ worstCaseRatio Ψ F₁ :=
  (le_worstCaseRatio_iff hΨ hF₁).2 fun _ hμ ↦ worstCaseRatio_le hΨ (hsub hμ)

/-- Seller's maximin competitive ratio $\mathcal{R}(\mathcal{P}', \mathcal{F}) =
\sup_{\Psi \in \mathcal{P}'} \inf_{\mu \in \mathcal{F}} R(\Psi, \mu)$. -/
@[expose]
def maximinRatio (P' F : Set (Measure ℝ)) : ℝ :=
  sSup ((fun Ψ ↦ worstCaseRatio Ψ F) '' P')

theorem maximinRatio_def (P' F : Set (Measure ℝ)) :
    maximinRatio P' F = sSup ((fun Ψ ↦ worstCaseRatio Ψ F) '' P') :=
  rfl

theorem worstCaseRatio_le_maximinRatio {P' F : Set (Measure ℝ)}
    (hP' : P' ⊆ mechSet) (hF : F.Nonempty)
    (hF_valid : ∀ μ ∈ F, μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ)
    {Ψ : Measure ℝ} (hΨ : Ψ ∈ P') :
    worstCaseRatio Ψ F ≤ maximinRatio P' F := by
  rw [maximinRatio_def]
  refine le_csSup ⟨1, ?_⟩ ⟨Ψ, hΨ, rfl⟩
  rintro _ ⟨Φ, hΦ, rfl⟩
  have ⟨μ, hμ⟩ := hF
  obtain ⟨hμm, hint, hmean⟩ := hF_valid μ hμ
  exact (worstCaseRatio_le (hP' hΦ) hμ).trans (competitiveRatio_le_one (hP' hΦ) hμm hint hmean)

theorem maximinRatio_mono_left {P₁ P₂ F : Set (Measure ℝ)}
    (hP₁ : P₁.Nonempty) (hP₂ : P₂ ⊆ mechSet) (hsub : P₁ ⊆ P₂)
    (hF : F.Nonempty) (hF_valid : ∀ μ ∈ F, μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ) :
    maximinRatio P₁ F ≤ maximinRatio P₂ F := by
  rw [maximinRatio_def]
  refine csSup_le (hP₁.image _) ?_
  rintro _ ⟨Ψ, hΨ, rfl⟩
  exact worstCaseRatio_le_maximinRatio hP₂ hF hF_valid (hsub hΨ)

theorem maximinRatio_antitone_right {P' F₁ F₂ : Set (Measure ℝ)}
    (hP' : P'.Nonempty) (hP'_sub : P' ⊆ mechSet)
    (hF₁ : F₁.Nonempty) (hF₁_valid : ∀ μ ∈ F₁, μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ)
    (hsub : F₁ ⊆ F₂) :
    maximinRatio P' F₂ ≤ maximinRatio P' F₁ := by
  have hbdd : BddAbove ((fun Ψ ↦ worstCaseRatio Ψ F₁) '' P') := by
    have ⟨μ, hμ⟩ := hF₁
    obtain ⟨hμm, hint, hmean⟩ := hF₁_valid μ hμ
    refine ⟨1, ?_⟩
    rintro _ ⟨Ψ, hΨ, rfl⟩
    exact (worstCaseRatio_le (hP'_sub hΨ) hμ).trans
      (competitiveRatio_le_one (hP'_sub hΨ) hμm hint hmean)
  rw [maximinRatio_def, maximinRatio_def]
  refine csSup_le (hP'.image _) ?_
  rintro _ ⟨Ψ, hΨ, rfl⟩
  exact (worstCaseRatio_antitone (hP'_sub hΨ) hF₁ hsub).trans (le_csSup hbdd ⟨Ψ, hΨ, rfl⟩)

theorem maximinRatio_eq_sSup_feasible {P' F : Set (Measure ℝ)}
    (hP' : P'.Nonempty) (hP'_sub : P' ⊆ mechSet) (hF : F.Nonempty)
    (hF_valid : ∀ μ ∈ F, μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ) :
    maximinRatio P' F =
      sSup {c : ℝ | c ∈ Set.Icc 0 1 ∧
        ∃ Ψ ∈ P', ∀ μ ∈ F, c * oracleOpt μ ≤ expectedRevenue Ψ μ} := by
  have hratio_iff : ∀ Ψ ∈ P', ∀ c : ℝ,
      (∀ μ ∈ F, c ≤ competitiveRatio Ψ μ) ↔
        (∀ μ ∈ F, c * oracleOpt μ ≤ expectedRevenue Ψ μ) := by
    intro Ψ _ c
    refine forall₂_congr fun μ hμ ↦ ?_
    obtain ⟨hμm, _, hmean⟩ := hF_valid μ hμ
    rw [competitiveRatio_def, le_div_iff₀ (oracleOpt_pos hμm hmean)]
  let S := {c : ℝ | c ∈ Set.Icc 0 1 ∧
    ∃ Ψ ∈ P', ∀ μ ∈ F, c * oracleOpt μ ≤ expectedRevenue Ψ μ}
  have hS_ne : S.Nonempty := by
    have ⟨Ψ, hΨ⟩ := hP'
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, Ψ, hΨ, fun μ _ ↦ ?_⟩
    rw [zero_mul]
    exact expectedRevenue_nonneg (hP'_sub hΨ) μ
  have hS_bdd : BddAbove S := ⟨1, fun _ hc ↦ hc.1.2⟩
  have ⟨μ₀, hμ₀⟩ := hF
  obtain ⟨hμ₀m, hint₀, hmean₀⟩ := hF_valid μ₀ hμ₀
  refine le_antisymm ?_ ?_
  · rw [maximinRatio_def]
    refine csSup_le (hP'.image _) ?_
    rintro _ ⟨Ψ, hΨ, rfl⟩
    have hw0 : 0 ≤ worstCaseRatio Ψ F := worstCaseRatio_nonneg (hP'_sub hΨ) hF
    have hw1 : worstCaseRatio Ψ F ≤ 1 :=
      (worstCaseRatio_le (hP'_sub hΨ) hμ₀).trans
        (competitiveRatio_le_one (hP'_sub hΨ) hμ₀m hint₀ hmean₀)
    refine le_csSup hS_bdd ⟨⟨hw0, hw1⟩, Ψ, hΨ, (hratio_iff Ψ hΨ _).1 fun μ hμ ↦
      worstCaseRatio_le (hP'_sub hΨ) hμ⟩
  · refine csSup_le hS_ne ?_
    rintro c ⟨_, Ψ, hΨ, hle⟩
    have hwc : c ≤ worstCaseRatio Ψ F :=
      (le_worstCaseRatio_iff (hP'_sub hΨ) hF).2 ((hratio_iff Ψ hΨ c).2 hle)
    exact hwc.trans (worstCaseRatio_le_maximinRatio hP'_sub hF hF_valid hΨ)

/-! ### Scale invariance under positive price rescaling -/

theorem expectedRevenue_scaleMeasure {c : ℝ} (hc : 0 < c) (Ψ μ : Measure ℝ) :
    expectedRevenue (scaleMeasure c Ψ) (scaleMeasure c μ) = c * expectedRevenue Ψ μ := by
  rw [expectedRevenue_def, expectedRevenue_def]
  have hm : Measurable (fun p : ℝ ↦ p * survival (scaleMeasure c μ) p) :=
    measurable_id.mul (measurable_survival (scaleMeasure c μ))
  rw [integral_scaleMeasure Ψ hm]
  simp_rw [survival_scaleMeasure hc, mul_div_cancel_left₀ _ hc.ne', mul_assoc]
  exact integral_const_mul c _

theorem oracleOpt_scaleMeasure {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : μ ∈ mechSet) (hint : Integrable id μ) :
    oracleOpt (scaleMeasure c μ) = c * oracleOpt μ := by
  have hle_right : ∀ p ≥ 0, p * survival (scaleMeasure c μ) p ≤ c * oracleOpt μ := by
    intro p hp
    rw [survival_scaleMeasure hc]
    have h1 := mul_survival_le_oracleOpt hμ hint (div_nonneg hp hc.le)
    calc
      p * survival μ (p / c) = c * ((p / c) * survival μ (p / c)) := by field_simp [hc.ne']
      _ ≤ c * oracleOpt μ := mul_le_mul_of_nonneg_left h1 hc.le
  have hbdd : BddAbove ((fun p : ℝ ↦ p * survival (scaleMeasure c μ) p) '' Set.Ici 0) :=
    ⟨c * oracleOpt μ, by rintro _ ⟨p, hp, rfl⟩; exact hle_right p hp⟩
  refine le_antisymm ?_ ?_
  · rw [oracleOpt_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hle_right p hp
  · rw [← le_div_iff₀' hc, oracleOpt_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    have h1 : (c * q) * survival (scaleMeasure c μ) (c * q) ≤ oracleOpt (scaleMeasure c μ) :=
      le_csSup hbdd ⟨c * q, mul_nonneg hc.le hq, rfl⟩
    rw [survival_scaleMeasure hc, mul_div_cancel_left₀ _ hc.ne'] at h1
    rw [mul_assoc] at h1
    exact (le_div_iff₀' hc).2 h1

theorem competitiveRatio_scaleMeasure {c : ℝ} (hc : 0 < c) (Ψ : Measure ℝ)
    {μ : Measure ℝ} (hμ : μ ∈ mechSet) (hint : Integrable id μ) :
    competitiveRatio (scaleMeasure c Ψ) (scaleMeasure c μ) = competitiveRatio Ψ μ := by
  rw [competitiveRatio_def, competitiveRatio_def, expectedRevenue_scaleMeasure hc,
    oracleOpt_scaleMeasure hc hμ hint, mul_div_mul_left _ _ hc.ne']

/-! ### Nonparametric distribution classes $\mathcal{G}(w, I)$ and $\mathcal{F}_\alpha(w, I)$ -/

/-- General distribution class $\mathcal{G}(w, I)$ (Section 2, `eq:GwI`,
`Main_MS_paper_R1.tex:744`): Borel probability distributions supported on $[0, \infty)$ with finite
positive mean $0 < \mathbb{E}_\mu[V] < \infty$ and conversion rate $\overline{F}_\mu(w) \in I$ at
the incumbent price $w$. -/
@[expose]
def IsGeneralPricingDist (w : ℝ) (I : Set ℝ) (μ : Measure ℝ) : Prop :=
  μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ ∧ survival μ w ∈ I

theorem isGeneralPricingDist_def (w : ℝ) (I : Set ℝ) (μ : Measure ℝ) :
    IsGeneralPricingDist w I μ ↔
      μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ ∧ survival μ w ∈ I :=
  Iff.rfl

/-- Set $\mathcal{G}(w, I)$ of admissible distributions with conversion rate in $I$ at $w$. -/
@[expose]
def generalDistSet (w : ℝ) (I : Set ℝ) : Set (Measure ℝ) :=
  {μ | IsGeneralPricingDist w I μ}

theorem generalDistSet_def (w : ℝ) (I : Set ℝ) :
    generalDistSet w I = {μ | IsGeneralPricingDist w I μ} :=
  rfl

@[simp]
theorem mem_generalDistSet_iff {w : ℝ} {I : Set ℝ} {μ : Measure ℝ} :
    μ ∈ generalDistSet w I ↔ IsGeneralPricingDist w I μ :=
  Iff.rfl

/-- $\alpha$-strong regularity of a probability law $\mu$ supported on $[0, \infty)$: there exist
support endpoints $0 \le a \le b \le \infty$ and a strictly positive measurable density $f$ on
$(a, b)$ such that $\overline{F}_\mu = 1$ on $(-\infty, a]$, $\overline{F}_\mu = 0$ on
$(b, \infty)$, $\overline{F}_\mu$ is continuous on $(-\infty, b)$ (allowing a possible point mass
at finite $b$), $f$ is locally integrable on $[a, b)$ with
$\overline{F}_\mu(x) - \overline{F}_\mu(y) = \int_x^y f(t)\,dt$ for all
$a \le x \le y < b$, and the $\alpha$-virtual value
$v \mapsto (1 - \alpha)v - \overline{F}_\mu(v)/f(v)$ is monotone non-decreasing on $(a, b)$. -/
@[expose]
def IsAlphaStronglyRegular (α : ℝ) (μ : Measure ℝ) : Prop :=
  μ ∈ mechSet ∧
  ∃ (a : ℝ) (b : WithTop ℝ) (f : ℝ → ℝ),
    0 ≤ a ∧ (a : WithTop ℝ) ≤ b ∧
    (∀ v ≤ a, survival μ v = 1) ∧
    (∀ v : ℝ, b < (v : WithTop ℝ) → survival μ v = 0) ∧
    ContinuousOn (survival μ) {v : ℝ | (v : WithTop ℝ) < b} ∧
    Measurable f ∧
    (∀ v : ℝ, (a : WithTop ℝ) < (v : WithTop ℝ) → (v : WithTop ℝ) < b → 0 < f v) ∧
    (∀ x y : ℝ, a ≤ x → x ≤ y → (y : WithTop ℝ) < b →
      IntervalIntegrable f volume x y ∧ survival μ x - survival μ y = ∫ t in x..y, f t) ∧
    MonotoneOn (fun v ↦ (1 - α) * v - survival μ v / f v)
      {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < b}

theorem isAlphaStronglyRegular_def (α : ℝ) (μ : Measure ℝ) :
    IsAlphaStronglyRegular α μ ↔
      μ ∈ mechSet ∧
      ∃ (a : ℝ) (b : WithTop ℝ) (f : ℝ → ℝ),
        0 ≤ a ∧ (a : WithTop ℝ) ≤ b ∧
        (∀ v ≤ a, survival μ v = 1) ∧
        (∀ v : ℝ, b < (v : WithTop ℝ) → survival μ v = 0) ∧
        ContinuousOn (survival μ) {v : ℝ | (v : WithTop ℝ) < b} ∧
        Measurable f ∧
        (∀ v : ℝ, (a : WithTop ℝ) < (v : WithTop ℝ) → (v : WithTop ℝ) < b → 0 < f v) ∧
        (∀ x y : ℝ, a ≤ x → x ≤ y → (y : WithTop ℝ) < b →
          IntervalIntegrable f volume x y ∧ survival μ x - survival μ y = ∫ t in x..y, f t) ∧
        MonotoneOn (fun v ↦ (1 - α) * v - survival μ v / f v)
          {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < b} :=
  Iff.rfl

/-- Focal class $\mathcal{F}_\alpha(w, I) =
\{\mu \in \mathcal{G}(w, I) : \mu \text{ is }\alpha\text{-strongly regular}\}$. -/
@[expose]
def alphaRegularDistSet (α w : ℝ) (I : Set ℝ) : Set (Measure ℝ) :=
  {μ | IsGeneralPricingDist w I μ ∧ IsAlphaStronglyRegular α μ}

theorem alphaRegularDistSet_def (α w : ℝ) (I : Set ℝ) :
    alphaRegularDistSet α w I = {μ | IsGeneralPricingDist w I μ ∧ IsAlphaStronglyRegular α μ} :=
  rfl

theorem mem_alphaRegularDistSet_iff {α w : ℝ} {I : Set ℝ} {μ : Measure ℝ} :
    μ ∈ alphaRegularDistSet α w I ↔ IsGeneralPricingDist w I μ ∧ IsAlphaStronglyRegular α μ :=
  Iff.rfl

theorem alphaRegularDistSet_subset_generalDistSet (α w : ℝ) (I : Set ℝ) :
    alphaRegularDistSet α w I ⊆ generalDistSet w I :=
  fun _ hμ ↦ hμ.1

theorem generalDistSet_valid {w : ℝ} {I : Set ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ generalDistSet w I) :
    μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ :=
  ⟨hμ.1, hμ.2.1, hμ.2.2.1⟩

theorem alphaRegularDistSet_valid {α w : ℝ} {I : Set ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ alphaRegularDistSet α w I) :
    μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ :=
  generalDistSet_valid hμ.1

theorem oracleOpt_pos_of_mem_generalDistSet {w : ℝ} {I : Set ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ generalDistSet w I) : 0 < oracleOpt μ :=
  oracleOpt_pos hμ.1 hμ.2.2.1

theorem exists_isOptimalReserve_of_mem_generalDistSet {w : ℝ} {I : Set ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ generalDistSet w I) : ∃ r > 0, IsOptimalReserve μ r :=
  exists_isOptimalReserve hμ.1 hμ.2.1 hμ.2.2.1

private lemma integral_pos_of_Ioo {f : ℝ → ℝ} {a x y : ℝ} {b : WithTop ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : (y : WithTop ℝ) < b)
    (hfpos : ∀ v : ℝ, (a : WithTop ℝ) < (v : WithTop ℝ) → (v : WithTop ℝ) < b → 0 < f v)
    (hint : IntervalIntegrable f volume x y) :
    0 < ∫ t in x..y, f t := by
  rw [intervalIntegral.integral_of_le hxy.le,
    setIntegral_pos_iff_support_of_nonneg_ae _
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).1 hint)]
  · have hsub : Set.Ioc x y ⊆ Function.support f ∩ Set.Ioc x y := fun t ht ↦
      ⟨ne_of_gt (hfpos t (WithTop.coe_lt_coe.2 (hax.trans_lt ht.1))
        ((WithTop.coe_le_coe.2 ht.2).trans_lt hyb)), ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hxy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hfpos t (WithTop.coe_lt_coe.2 (hax.trans_lt ht.1))
      ((WithTop.coe_le_coe.2 ht.2).trans_lt hyb)).le

theorem survival_pos_of_lt_upper {μ : Measure ℝ} {a : ℝ} {b : WithTop ℝ} {f : ℝ → ℝ}
    (_ha0 : 0 ≤ a) (hle : ∀ v ≤ a, survival μ v = 1)
    (hfpos : ∀ v : ℝ, (a : WithTop ℝ) < (v : WithTop ℝ) → (v : WithTop ℝ) < b → 0 < f v)
    (hfint : ∀ x y : ℝ, a ≤ x → x ≤ y → (y : WithTop ℝ) < b →
      IntervalIntegrable f volume x y ∧ survival μ x - survival μ y = ∫ t in x..y, f t)
    {v : ℝ} (hv : (v : WithTop ℝ) < b) : 0 < survival μ v := by
  by_cases hva : v ≤ a
  · rw [hle v hva]; exact zero_lt_one
  · have hav : a < v := lt_of_not_ge hva
    have hy_ex : ∃ y : ℝ, v < y ∧ (y : WithTop ℝ) < b := by
      rcases hb : b with _ | b0
      · exact ⟨v + 1, lt_add_one v, WithTop.coe_lt_top _⟩
      · subst hb
        have hvb : v < b0 := WithTop.coe_lt_coe.1 hv
        exact ⟨(v + b0) / 2, by linarith, WithTop.coe_lt_coe.2 (by linarith)⟩
    obtain ⟨y, hvy, hyb⟩ := hy_ex
    obtain ⟨hint, heq⟩ := hfint v y hav.le hvy.le hyb
    have hpos : 0 < ∫ t in v..y, f t :=
      integral_pos_of_Ioo hav.le hvy hyb hfpos hint
    have hsy : 0 ≤ survival μ y := survival_nonneg μ y
    linarith

theorem isAlphaStronglyRegular_antitone {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {μ : Measure ℝ}
    (hμ : IsAlphaStronglyRegular α₂ μ) :
    IsAlphaStronglyRegular α₁ μ := by
  rcases hμ with ⟨hm, a, b, f, ha0, hab, hle, hgt, hcont, hfm, hfpos, hint, hmono⟩
  refine ⟨hm, a, b, f, ha0, hab, hle, hgt, hcont, hfm, hfpos, hint, ?_⟩
  intro x hx y hy hxy
  have h1 := hmono hx hy hxy
  have h2 : (α₂ - α₁) * x ≤ (α₂ - α₁) * y := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hα)
  linarith

theorem alphaRegularDistSet_antitone {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (w : ℝ) (I : Set ℝ) :
    alphaRegularDistSet α₂ w I ⊆ alphaRegularDistSet α₁ w I :=
  fun _ ⟨hg, hr⟩ ↦ ⟨hg, isAlphaStronglyRegular_antitone hα hr⟩

theorem isAlphaStronglyRegular_dirac (α : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsAlphaStronglyRegular α (Measure.dirac r) := by
  refine ⟨dirac_mem_mechSet hr, r, (r : WithTop ℝ), fun _ ↦ 1, hr, le_rfl, ?_, ?_, ?_,
    measurable_const, ?_, ?_, ?_⟩
  · intro v hv; simp [hv]
  · intro v hv
    have hlt : r < v := WithTop.coe_lt_coe.1 hv
    simp [hlt.not_ge]
  · have heq : Set.EqOn (survival (Measure.dirac r)) (fun _ ↦ 1)
        {v : ℝ | (v : WithTop ℝ) < r} := by
      intro v hv
      have hlt : v < r := WithTop.coe_lt_coe.1 hv
      simp [hlt.le]
    exact continuousOn_const.congr heq
  · intro v ha hb
    exfalso
    exact (WithTop.coe_lt_coe.1 ha).not_gt (WithTop.coe_lt_coe.1 hb)
  · intro x y hax hxy hyb
    exfalso
    exact (hax.trans hxy).not_gt (WithTop.coe_lt_coe.1 hyb)
  · intro x hx
    exfalso
    exact (WithTop.coe_lt_coe.1 hx.1).not_gt (WithTop.coe_lt_coe.1 hx.2)

theorem dirac_mem_alphaRegularDistSet (α w : ℝ) {I : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hI : (if w ≤ r then (1 : ℝ) else 0) ∈ I) :
    Measure.dirac r ∈ alphaRegularDistSet α w I := by
  refine ⟨⟨dirac_mem_mechSet hr.le, integrable_dirac (by simp), by simpa using hr,
    by simpa using hI⟩, isAlphaStronglyRegular_dirac α hr.le⟩

/-- Reusable constructor building an $\alpha$-strongly regular law on $[0, B]$ from a
cumulative distribution function `F` with a possible jump at `B`. -/
theorem isAlphaRegularDist_of_isCdf {α w : ℝ} {I : Set ℝ} {F f : ℝ → ℝ} {a B : ℝ}
    (hF : IsCdf F) (ha0 : 0 ≤ a) (hab : a < B)
    (hFa : ∀ x ≤ a, F x = 0) (hFB : ∀ x ≥ B, F x = 1)
    (hFcont : ContinuousOn F (Set.Iio B))
    (hfm : Measurable f) (hfpos : ∀ v ∈ Set.Ioo a B, 0 < f v)
    (hfint : ∀ x y : ℝ, a ≤ x → x ≤ y → y < B → IntervalIntegrable f volume x y)
    (hFint : ∀ x y : ℝ, a ≤ x → x ≤ y → y < B → F y - F x = ∫ t in x..y, f t)
    (hmono : MonotoneOn (fun v ↦ (1 - α) * v - (1 - F v) / f v) (Set.Ioo a B))
    (hI : (1 - F w) ∈ I) (hwB : w < B) :
    hF.toStieltjesFunction.measure ∈ alphaRegularDistSet α w I := by
  let μ := hF.toStieltjesFunction.measure
  have : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
  have hB0 : 0 < B := ha0.trans_lt hab
  have hIio : μ (Set.Iio 0) = 0 :=
    measure_Iio_zero_of_isCdf hF fun x hx ↦ hFa x (hx.le.trans ha0)
  have hm : μ ∈ mechSet := ⟨inferInstance, hIio⟩
  have hsupp_Iic : μ (Set.Iic B) = 1 := by
    rw [StieltjesFunction.measure_Iic _
      (by simpa [hF.coe_toStieltjesFunction] using hF.tendsto_atBot)]
    simp [hFB B le_rfl]
  have hIoi : μ (Set.Ioi B) = 0 := by
    have hsub : Set.Ioi B ⊆ (Set.Iic B)ᶜ := fun x hx ↦ not_le.2 hx
    have hcomp : μ ((Set.Iic B)ᶜ) = 0 := by
      rw [measure_compl measurableSet_Iic (measure_ne_top μ _), hsupp_Iic, measure_univ]
      norm_num
    exact measure_mono_null hsub hcomp
  have hae_B : ∀ᵐ v ∂μ, ‖v‖ ≤ B := by
    have hae_nonneg : ∀ᵐ v ∂μ, 0 ≤ v := by
      have hset : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by ext; simp
      rw [ae_iff, hset]; exact hIio
    have hae_le : ∀ᵐ v ∂μ, v ≤ B := by
      have hset : {a : ℝ | ¬a ≤ B} = Set.Ioi B := by ext; simp
      rw [ae_iff, hset]; exact hIoi
    filter_upwards [hae_nonneg, hae_le] with v hv0 hvB
    rw [Real.norm_of_nonneg hv0]
    exact hvB
  have hint : Integrable id μ :=
    Integrable.of_bound measurable_id.aestronglyMeasurable B hae_B
  have hsurv_Iio : ∀ v < B, survival μ v = 1 - F v := by
    intro v hv
    rw [survival_measure_of_isCdf hF v, leftLim_eq_of_tendsto
      ((hFcont.continuousAt (Iio_mem_nhds hv)).tendsto.mono_left nhdsWithin_le_nhds)]
  have hmean : 0 < ∫ v, v ∂μ := by
    have hhalf : 0 < (B / 2) * survival μ (B / 2) := by
      rw [hsurv_Iio (B / 2) (half_lt_self hB0)]
      have hFlt : F (B / 2) < 1 := by
        by_cases hle : B / 2 ≤ a
        · rw [hFa (B / 2) hle]; exact zero_lt_one
        · have ha_half : a < B / 2 := lt_of_not_ge hle
          set y : ℝ := (B / 2 + B) / 2
          have hy_gt : B / 2 < y := by dsimp [y]; linarith
          have hy_lt : y < B := by dsimp [y]; linarith
          have hint_pos : 0 < ∫ t in (B / 2)..y, f t :=
            integral_pos_of_Ioo ha_half.le hy_gt (WithTop.coe_lt_coe.2 hy_lt)
              (fun v hv1 hv2 ↦ hfpos v ⟨WithTop.coe_lt_coe.1 hv1, WithTop.coe_lt_coe.1 hv2⟩)
              (hfint (B / 2) y ha_half.le hy_gt.le hy_lt)
          have hdiff := hFint (B / 2) y ha_half.le hy_gt.le hy_lt
          have hy1 : F y ≤ 1 := hF.le_one y
          linarith
      exact mul_pos (half_pos hB0) (sub_pos.2 hFlt)
    exact hhalf.trans_le (mul_survival_le_integral hm hint (half_pos hB0).le)
  have hgen : IsGeneralPricingDist w I μ := ⟨hm, hint, hmean, by rwa [hsurv_Iio w hwB]⟩
  refine ⟨hgen, hm, a, (B : WithTop ℝ), f, ha0, WithTop.coe_le_coe.2 hab.le, ?_, ?_, ?_, hfm,
    ?_, ?_, ?_⟩
  · intro v hv
    rw [hsurv_Iio v (hv.trans_lt hab), hFa v hv, sub_zero]
  · intro v hv
    have hvgt : B < v := WithTop.coe_lt_coe.1 hv
    have hsub : Set.Ici v ⊆ Set.Ioi B := fun x hx ↦ hvgt.trans_le hx
    have hnull : μ (Set.Ici v) = 0 := measure_mono_null hsub hIoi
    rw [survival_def, hnull, ENNReal.toReal_zero]
  · have hEqOn : Set.EqOn (survival μ) (fun v ↦ 1 - F v) {v : ℝ | (v : WithTop ℝ) < B} :=
      fun v hv ↦ hsurv_Iio v (WithTop.coe_lt_coe.1 hv)
    refine ContinuousOn.congr ?_ hEqOn
    exact continuousOn_const.sub (hFcont.mono fun v hv ↦ WithTop.coe_lt_coe.1 hv)
  · intro v ha hb
    exact hfpos v ⟨WithTop.coe_lt_coe.1 ha, WithTop.coe_lt_coe.1 hb⟩
  · intro x y hax hxy hyb
    have hyB : y < B := WithTop.coe_lt_coe.1 hyb
    refine ⟨hfint x y hax hxy hyB, ?_⟩
    rw [hsurv_Iio x (hxy.trans_lt hyB), hsurv_Iio y hyB, ← hFint x y hax hxy hyB]
    ring
  · have hEq : Set.EqOn (fun v ↦ (1 - α) * v - survival μ v / f v)
        (fun v ↦ (1 - α) * v - (1 - F v) / f v)
        {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < B} := by
      intro v hv
      dsimp only
      rw [hsurv_Iio v (WithTop.coe_lt_coe.1 hv.2)]
    refine (hmono.congr ?_).mono
      (fun v hv ↦ ⟨WithTop.coe_lt_coe.1 hv.1, WithTop.coe_lt_coe.1 hv.2⟩)
    intro v hv
    exact (hEq ⟨WithTop.coe_lt_coe.2 hv.1, WithTop.coe_lt_coe.2 hv.2⟩).symm

/-- Non-degenerate continuous unbounded-support witness: the standard exponential distribution
$\mathrm{Exp}(1)$ belongs to $\mathcal{F}_\alpha(w, I)$ whenever $\alpha \le 1$, $0 \le w$, and
$e^{-w} \in I$. -/
theorem unitExpMeasure_mem_alphaRegularDistSet {α w : ℝ} {I : Set ℝ}
    (hα1 : α ≤ 1) (hw : 0 ≤ w) (hI : Real.exp (-w) ∈ I) :
    expMeasure 1 ∈ alphaRegularDistSet α w I := by
  let μ : Measure ℝ := expMeasure 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure (zero_lt_one : (0 : ℝ) < 1)
  have : NullSingletonClass μ := TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hIio : μ (Set.Iio 0) = 0 := by
    have hae : ∀ᵐ x ∂μ, 0 < x := TauCeti.Probability.ae_pos_expMeasure 1
    rw [ae_iff] at hae
    exact measure_mono_null (fun x hx ↦ not_lt.2 hx.le) hae
  have hm : μ ∈ mechSet := ⟨inferInstance, hIio⟩
  have hint : Integrable id μ :=
    (TauCeti.Probability.integrable_pow_expMeasure (zero_lt_one : (0 : ℝ) < 1) 1).congr
      (ae_of_all _ fun x ↦ pow_one x)
  have hmean : 0 < ∫ v, v ∂μ := by
    rw [TauCeti.Probability.integral_id_expMeasure (r := (1 : ℝ)) zero_lt_one, inv_one]
    exact zero_lt_one
  have hsurv_le : ∀ v ≤ 0, survival μ v = 1 := by
    intro v hv
    rw [survival_eq_survivalFun_of_noAtoms μ v]
    rcases eq_or_lt_of_le hv with rfl | hlt
    · simpa using survivalFun_expMeasure_of_nonneg (zero_lt_one : (0 : ℝ) < 1) le_rfl
    · exact survivalFun_expMeasure_of_neg (zero_lt_one : (0 : ℝ) < 1) hlt
  have hsurv_ge : ∀ v ≥ 0, survival μ v = Real.exp (-v) := by
    intro v hv
    rw [survival_eq_survivalFun_of_noAtoms μ v,
      survivalFun_expMeasure_of_nonneg (zero_lt_one : (0 : ℝ) < 1) hv]
    simp
  have hgen : IsGeneralPricingDist w I μ := ⟨hm, hint, hmean, by rwa [hsurv_ge w hw]⟩
  refine ⟨hgen, hm, 0, ⊤, fun t ↦ Real.exp (-t), le_rfl, le_top, hsurv_le,
    fun _ hv ↦ absurd hv (not_lt_of_ge le_top), ?_, by fun_prop,
    fun _ _ _ ↦ Real.exp_pos _, ?_, ?_⟩
  · have heq : Set.EqOn (survival μ) (survivalFun μ) {v : ℝ | (v : WithTop ℝ) < ⊤} :=
      fun v _ ↦ survival_eq_survivalFun_of_noAtoms μ v
    exact (continuous_survivalFun_of_noAtoms μ).continuousOn.congr heq
  · intro x y hx hxy _
    refine ⟨(Continuous.continuousOn (by fun_prop)).intervalIntegrable, ?_⟩
    rw [hsurv_ge x hx, hsurv_ge y (hx.trans hxy)]
    have hd : ∀ t ∈ Set.uIcc x y,
        HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t := fun t _ ↦ by
      have h : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      simpa using h.fun_neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) x y)
    linarith
  · intro x hx y hy hxy
    have hx0 : 0 ≤ x := (WithTop.coe_lt_coe.1 hx.1).le
    have hy0 : 0 ≤ y := (WithTop.coe_lt_coe.1 hy.1).le
    dsimp only
    change (1 - α) * x - survival μ x / Real.exp (-x) ≤
      (1 - α) * y - survival μ y / Real.exp (-y)
    rw [hsurv_ge x hx0, hsurv_ge y hy0, div_self (Real.exp_pos _).ne',
      div_self (Real.exp_pos _).ne']
    linarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hα1)]

/-! ### Rescaling of distribution classes and maximin ratios -/

theorem scaleMeasure_comp {c₁ c₂ : ℝ} (μ : Measure ℝ) :
    scaleMeasure c₁ (scaleMeasure c₂ μ) = scaleMeasure (c₁ * c₂) μ := by
  rw [scaleMeasure_def, scaleMeasure_def, scaleMeasure_def,
    Measure.map_map (continuous_const_mul c₁).measurable (continuous_const_mul c₂).measurable]
  congr 1
  ext x
  dsimp
  ring

@[simp]
theorem scaleMeasure_one (μ : Measure ℝ) : scaleMeasure 1 μ = μ := by
  rw [scaleMeasure_def]
  simp

theorem scaleMeasure_mem_detMechSet {c : ℝ} (hc : 0 < c) {Ψ : Measure ℝ} (hΨ : Ψ ∈ detMechSet) :
    scaleMeasure c Ψ ∈ detMechSet := by
  rcases hΨ with ⟨γ, hγ, rfl⟩
  refine ⟨c * γ, mul_nonneg hc.le hγ, ?_⟩
  rw [scaleMeasure_def, Measure.map_dirac' (continuous_const_mul c).measurable]

theorem scaleMeasure_mem_generalDistSet {c w : ℝ} (hc : 0 < c) {I : Set ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ generalDistSet w I) :
    scaleMeasure c μ ∈ generalDistSet (c * w) I := by
  rcases hμ with ⟨hm, hint, hmean, hsurv⟩
  have hm' : scaleMeasure c μ ∈ mechSet := scaleMeasure_mem_mechSet hc hm
  have hint' : Integrable id (scaleMeasure c μ) := by
    rw [scaleMeasure_def]
    refine integrable_map_measure measurable_id.aestronglyMeasurable
      (continuous_const_mul c).measurable.aemeasurable |>.2 ?_
    simpa [Function.comp_def] using hint.const_mul c
  have hmean' : 0 < ∫ v, v ∂(scaleMeasure c μ) := by
    change 0 < ∫ u, id u ∂(scaleMeasure c μ)
    rw [integral_scaleMeasure μ measurable_id]
    simp only [id_eq]
    rw [integral_const_mul c (fun x ↦ x)]
    exact mul_pos hc hmean
  have hsurv' : survival (scaleMeasure c μ) (c * w) ∈ I := by
    rwa [survival_scaleMeasure hc, mul_div_cancel_left₀ _ hc.ne']
  exact ⟨hm', hint', hmean', hsurv'⟩

private lemma intervalIntegrable_scale_div {c : ℝ} (hc0 : c ≠ 0) {f : ℝ → ℝ} {x y : ℝ}
    (hfi : IntervalIntegrable f volume (x / c) (y / c)) :
    IntervalIntegrable (fun t ↦ c⁻¹ * f (t / c)) volume x y := by
  have h := hfi.comp_mul_right (c := c⁻¹)
  have hx : (x / c) / c⁻¹ = x := by field_simp [hc0]
  have hy : (y / c) / c⁻¹ = y := by field_simp [hc0]
  rw [hx, hy] at h
  simpa [div_eq_mul_inv] using h.const_mul c⁻¹

theorem scaleMeasure_mem_alphaRegularDistSet {α c w : ℝ} (hc : 0 < c) {I : Set ℝ}
    {μ : Measure ℝ} (hμ : μ ∈ alphaRegularDistSet α w I) :
    scaleMeasure c μ ∈ alphaRegularDistSet α (c * w) I := by
  rcases hμ with ⟨hgen, hm, a, b, f, ha0, hab, hle, hgt, hcont, hfm, hfpos, hint, hmono⟩
  refine ⟨scaleMeasure_mem_generalDistSet hc hgen, scaleMeasure_mem_mechSet hc hm, ?_⟩
  have hc0 : c ≠ 0 := hc.ne'
  have hdiv_meas : Measurable (fun v : ℝ ↦ c⁻¹ * f (v / c)) :=
    measurable_const.mul (hfm.comp (measurable_id.div_const c))
  have hsurv_eq : ∀ v, survival (scaleMeasure c μ) v = survival μ (v / c) :=
    fun v ↦ survival_scaleMeasure hc μ v
  rcases hb : b with _ | b0
  · subst hb
    refine ⟨c * a, ⊤, fun v ↦ c⁻¹ * f (v / c), mul_nonneg hc.le ha0, le_top, ?_, ?_, ?_,
      hdiv_meas, ?_, ?_, ?_⟩
    · intro v hv
      rw [hsurv_eq]
      exact hle (v / c) ((div_le_iff₀ hc).2 (by linarith))
    · intro v hv
      exact absurd hv (not_lt_of_ge le_top)
    · have heq : Set.EqOn (survival (scaleMeasure c μ)) (fun v ↦ survival μ (v / c))
          {v : ℝ | (v : WithTop ℝ) < ⊤} := fun v _ ↦ hsurv_eq v
      refine ContinuousOn.congr ?_ heq
      exact hcont.comp (continuous_id.div_const c).continuousOn fun v _ ↦ WithTop.coe_lt_top _
    · intro v ha _
      have hva : a < v / c := (lt_div_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 ha])
      exact mul_pos (inv_pos.2 hc)
        (hfpos (v / c) (WithTop.coe_lt_coe.2 hva) (WithTop.coe_lt_top _))
    · intro x y hax hxy _
      have hax' : a ≤ x / c := (le_div_iff₀ hc).2 (by linarith)
      have hxy' : x / c ≤ y / c := div_le_div_of_nonneg_right hxy hc.le
      obtain ⟨hfi, heq⟩ := hint (x / c) (y / c) hax' hxy' (WithTop.coe_lt_top _)
      refine ⟨intervalIntegrable_scale_div hc0 hfi, ?_⟩
      rw [hsurv_eq x, hsurv_eq y, heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun t ↦ f t) hc0, smul_eq_mul]
      field_simp [hc0]
    · intro x hx y hy hxy
      have hx' : x / c ∈ {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < ⊤} :=
        ⟨WithTop.coe_lt_coe.2 ((lt_div_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hx.1])),
          WithTop.coe_lt_top _⟩
      have hy' : y / c ∈ {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < ⊤} :=
        ⟨WithTop.coe_lt_coe.2 ((lt_div_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hy.1])),
          WithTop.coe_lt_top _⟩
      have h1 := hmono hx' hy' (div_le_div_of_nonneg_right hxy hc.le)
      have h2 : (1 - α) * x - survival (scaleMeasure c μ) x / (c⁻¹ * f (x / c)) =
          c * ((1 - α) * (x / c) - survival μ (x / c) / f (x / c)) := by
        rw [hsurv_eq]; field_simp [hc0]
      have h3 : (1 - α) * y - survival (scaleMeasure c μ) y / (c⁻¹ * f (y / c)) =
          c * ((1 - α) * (y / c) - survival μ (y / c) / f (y / c)) := by
        rw [hsurv_eq]; field_simp [hc0]
      dsimp only
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left h1 hc.le
  · subst hb
    have hab0 : a ≤ b0 := WithTop.coe_le_coe.1 hab
    refine ⟨c * a, ((c * b0 : ℝ) : WithTop ℝ), fun v ↦ c⁻¹ * f (v / c), mul_nonneg hc.le ha0,
      WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_left hab0 hc.le), ?_, ?_, ?_, hdiv_meas, ?_, ?_,
      ?_⟩
    · intro v hv
      rw [hsurv_eq]
      exact hle (v / c) ((div_le_iff₀ hc).2 (by linarith))
    · intro v hv
      rw [hsurv_eq]
      have hvb : b0 < v / c := (lt_div_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hv])
      exact hgt (v / c) (WithTop.coe_lt_coe.2 hvb)
    · have heq : Set.EqOn (survival (scaleMeasure c μ)) (fun v ↦ survival μ (v / c))
          {v : ℝ | (v : WithTop ℝ) < c * b0} := fun v _ ↦ hsurv_eq v
      refine ContinuousOn.congr ?_ heq
      refine hcont.comp (continuous_id.div_const c).continuousOn fun v hv ↦ ?_
      exact WithTop.coe_lt_coe.2 ((div_lt_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hv]))
    · intro v ha hb'
      have hva : a < v / c := (lt_div_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 ha])
      have hvb : v / c < b0 := (div_lt_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hb'])
      exact mul_pos (inv_pos.2 hc)
        (hfpos (v / c) (WithTop.coe_lt_coe.2 hva) (WithTop.coe_lt_coe.2 hvb))
    · intro x y hax hxy hyb
      have hax' : a ≤ x / c := (le_div_iff₀ hc).2 (by linarith)
      have hxy' : x / c ≤ y / c := div_le_div_of_nonneg_right hxy hc.le
      have hyb' : ((y / c : ℝ) : WithTop ℝ) < (b0 : WithTop ℝ) :=
        WithTop.coe_lt_coe.2 ((div_lt_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hyb]))
      obtain ⟨hfi, heq⟩ := hint (x / c) (y / c) hax' hxy' hyb'
      refine ⟨intervalIntegrable_scale_div hc0 hfi, ?_⟩
      rw [hsurv_eq x, hsurv_eq y, heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun t ↦ f t) hc0, smul_eq_mul]
      field_simp [hc0]
    · intro x hx y hy hxy
      have hx' : x / c ∈ {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧
          (v : WithTop ℝ) < (b0 : WithTop ℝ)} :=
        ⟨WithTop.coe_lt_coe.2 ((lt_div_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hx.1])),
          WithTop.coe_lt_coe.2 ((div_lt_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hx.2]))⟩
      have hy' : y / c ∈ {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧
          (v : WithTop ℝ) < (b0 : WithTop ℝ)} :=
        ⟨WithTop.coe_lt_coe.2 ((lt_div_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hy.1])),
          WithTop.coe_lt_coe.2 ((div_lt_iff₀ hc).2 (by linarith [WithTop.coe_lt_coe.1 hy.2]))⟩
      have h1 := hmono hx' hy' (div_le_div_of_nonneg_right hxy hc.le)
      have h2 : (1 - α) * x - survival (scaleMeasure c μ) x / (c⁻¹ * f (x / c)) =
          c * ((1 - α) * (x / c) - survival μ (x / c) / f (x / c)) := by
        rw [hsurv_eq]; field_simp [hc0]
      have h3 : (1 - α) * y - survival (scaleMeasure c μ) y / (c⁻¹ * f (y / c)) =
          c * ((1 - α) * (y / c) - survival μ (y / c) / f (y / c)) := by
        rw [hsurv_eq]; field_simp [hc0]
      dsimp only
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left h1 hc.le

private lemma maximinRatio_scale_aux {c : ℝ} (hc : 0 < c) {P' F₁ F₂ : Set (Measure ℝ)}
    (hP' : ∀ Ψ, Ψ ∈ P' ↔ scaleMeasure c Ψ ∈ P')
    (hF : ∀ μ, μ ∈ F₁ ↔ scaleMeasure c μ ∈ F₂)
    (hF_valid : ∀ μ ∈ F₁, μ ∈ mechSet ∧ Integrable id μ ∧ 0 < ∫ v, v ∂μ) :
    maximinRatio P' F₁ = maximinRatio P' F₂ := by
  have hwc : ∀ Ψ, worstCaseRatio (scaleMeasure c Ψ) F₂ = worstCaseRatio Ψ F₁ := by
    intro Ψ
    rw [worstCaseRatio_def, worstCaseRatio_def]
    congr 1
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨scaleMeasure c⁻¹ ν, ?_, ?_⟩
      · rw [hF, scaleMeasure_comp, mul_inv_cancel₀ hc.ne', scaleMeasure_one]
        exact hν
      · obtain ⟨hm, hint, _⟩ := hF_valid (scaleMeasure c⁻¹ ν) (by
          rw [hF, scaleMeasure_comp, mul_inv_cancel₀ hc.ne', scaleMeasure_one]
          exact hν)
        have hcr := competitiveRatio_scaleMeasure hc Ψ hm hint
        rw [scaleMeasure_comp, mul_inv_cancel₀ hc.ne', scaleMeasure_one] at hcr
        exact hcr.symm
    · rintro ⟨μ, hμ, rfl⟩
      refine ⟨scaleMeasure c μ, (hF μ).1 hμ, ?_⟩
      obtain ⟨hm, hint, _⟩ := hF_valid μ hμ
      exact competitiveRatio_scaleMeasure hc Ψ hm hint
  rw [maximinRatio_def, maximinRatio_def]
  congr 1
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨Ψ, hΨ, rfl⟩
    refine ⟨scaleMeasure c Ψ, (hP' Ψ).1 hΨ, hwc Ψ⟩
  · rintro ⟨Φ, hΦ, rfl⟩
    refine ⟨scaleMeasure c⁻¹ Φ, ?_, ?_⟩
    · rw [hP', scaleMeasure_comp, mul_inv_cancel₀ hc.ne', scaleMeasure_one]
      exact hΦ
    · have heq := hwc (scaleMeasure c⁻¹ Φ)
      rw [scaleMeasure_comp, mul_inv_cancel₀ hc.ne', scaleMeasure_one] at heq
      exact heq.symm

theorem maximinRatio_scale_mechSet {α w : ℝ} (hw : 0 < w) (I : Set ℝ) :
    maximinRatio mechSet (alphaRegularDistSet α w I) =
      maximinRatio mechSet (alphaRegularDistSet α 1 I) := by
  refine maximinRatio_scale_aux (inv_pos.2 hw) ?_ ?_ (fun _ h ↦ alphaRegularDistSet_valid h)
  · intro Ψ
    refine ⟨fun h ↦ scaleMeasure_mem_mechSet (inv_pos.2 hw) h, fun h ↦ ?_⟩
    have := scaleMeasure_mem_mechSet hw h
    rwa [scaleMeasure_comp, mul_inv_cancel₀ hw.ne', scaleMeasure_one] at this
  · intro μ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := scaleMeasure_mem_alphaRegularDistSet (inv_pos.2 hw) h
      rwa [inv_mul_cancel₀ hw.ne'] at this
    · have := scaleMeasure_mem_alphaRegularDistSet hw h
      rwa [mul_one, scaleMeasure_comp, mul_inv_cancel₀ hw.ne', scaleMeasure_one] at this

theorem maximinRatio_scale_detMechSet {α w : ℝ} (hw : 0 < w) (I : Set ℝ) :
    maximinRatio detMechSet (alphaRegularDistSet α w I) =
      maximinRatio detMechSet (alphaRegularDistSet α 1 I) := by
  refine maximinRatio_scale_aux (inv_pos.2 hw) ?_ ?_ (fun _ h ↦ alphaRegularDistSet_valid h)
  · intro Ψ
    refine ⟨fun h ↦ scaleMeasure_mem_detMechSet (inv_pos.2 hw) h, fun h ↦ ?_⟩
    have := scaleMeasure_mem_detMechSet hw h
    rwa [scaleMeasure_comp, mul_inv_cancel₀ hw.ne', scaleMeasure_one] at this
  · intro μ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := scaleMeasure_mem_alphaRegularDistSet (inv_pos.2 hw) h
      rwa [inv_mul_cancel₀ hw.ne'] at this
    · have := scaleMeasure_mem_alphaRegularDistSet hw h
      rwa [mul_one, scaleMeasure_comp, mul_inv_cancel₀ hw.ne', scaleMeasure_one] at this

/-! ### Integrability and Yao's minimax upper bounds -/

theorem integrable_mul_survival {Ψ μ : Measure ℝ} (hΨ : Ψ ∈ mechSet) (hμ : μ ∈ mechSet)
    (hint : Integrable id μ) :
    Integrable (fun p : ℝ ↦ p * survival μ p) Ψ := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hm : Measurable (fun p : ℝ ↦ p * survival μ p) :=
    measurable_id.mul (measurable_survival μ)
  refine Integrable.of_bound hm.aestronglyMeasurable (oracleOpt μ) ?_
  filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
  rw [Real.norm_of_nonneg (mul_nonneg hp (survival_nonneg μ p))]
  exact mul_survival_le_oracleOpt hμ hint hp

/-- Discrete Yao's minimax upper bound: the maximin ratio against a class $\mathcal{F}$ is at most
the supremum over deterministic prices $p \ge 0$ of the uniform average competitive ratio over any
nonempty finite subset of $\mathcal{F}$. -/
theorem maximinRatio_le_finset_avg {P' F : Set (Measure ℝ)} (hP' : P'.Nonempty)
    (hP'_sub : P' ⊆ mechSet) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (μ : ι → Measure ℝ) (hμF : ∀ i ∈ s, μ i ∈ F)
    (hμ_valid : ∀ i ∈ s, μ i ∈ mechSet ∧ Integrable id (μ i) ∧ 0 < ∫ v, v ∂(μ i))
    {B : ℝ} (hB : ∀ p ≥ 0, (∑ i ∈ s, competitiveRatio (Measure.dirac p) (μ i)) / s.card ≤ B) :
    maximinRatio P' F ≤ B := by
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  rw [maximinRatio_def]
  refine csSup_le (hP'.image _) ?_
  rintro _ ⟨Ψ, hΨ, rfl⟩
  have hΨm : Ψ ∈ mechSet := hP'_sub hΨ
  have : IsProbabilityMeasure Ψ := hΨm.1
  have hint : ∀ i ∈ s, Integrable (fun p ↦ p * survival (μ i) p / oracleOpt (μ i)) Ψ := by
    intro i hi
    exact (integrable_mul_survival hΨm (hμ_valid i hi).1 (hμ_valid i hi).2.1).div_const _
  have hsum_le : (∑ i ∈ s, competitiveRatio Ψ (μ i)) / s.card ≤ B := by
    have heq : (∑ i ∈ s, competitiveRatio Ψ (μ i)) / s.card =
        ∫ p, (∑ i ∈ s, competitiveRatio (Measure.dirac p) (μ i)) / s.card ∂Ψ := by
      have hcomm : ∑ i ∈ s, competitiveRatio Ψ (μ i) =
          ∫ p, ∑ i ∈ s, (p * survival (μ i) p / oracleOpt (μ i)) ∂Ψ := by
        rw [integral_finsetSum s hint]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [competitiveRatio_def, expectedRevenue_def, integral_div]
      rw [hcomm, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_of_mem_mechSet hΨm] with p hp
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [competitiveRatio_dirac hp]
    rw [heq]
    have hint_avg : Integrable
        (fun p ↦ (∑ i ∈ s, competitiveRatio (Measure.dirac p) (μ i)) / s.card) Ψ := by
      have heq_f : ∀ᵐ p ∂Ψ, (∑ i ∈ s, competitiveRatio (Measure.dirac p) (μ i)) / s.card =
          (∑ i ∈ s, p * survival (μ i) p / oracleOpt (μ i)) / s.card := by
        filter_upwards [ae_nonneg_of_mem_mechSet hΨm] with p hp
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ competitiveRatio_dirac hp (μ i)
      refine Integrable.congr ((integrable_finsetSum s hint).div_const (s.card : ℝ))
        (heq_f.mono fun _ h ↦ h.symm)
    calc
      ∫ p, (∑ i ∈ s, competitiveRatio (Measure.dirac p) (μ i)) / s.card ∂Ψ
        ≤ ∫ _, B ∂Ψ := by
            refine integral_mono_ae hint_avg (integrable_const B) ?_
            filter_upwards [ae_nonneg_of_mem_mechSet hΨm] with p hp
            exact hB p hp
      _ = B := by simp
  have hwc : worstCaseRatio Ψ F ≤ (∑ i ∈ s, competitiveRatio Ψ (μ i)) / s.card := by
    rw [le_div_iff₀ hs_pos]
    calc
      worstCaseRatio Ψ F * s.card = ∑ _ ∈ s, worstCaseRatio Ψ F := by simp [mul_comm]
      _ ≤ ∑ i ∈ s, competitiveRatio Ψ (μ i) :=
          Finset.sum_le_sum fun i hi ↦ worstCaseRatio_le hΨm (hμF i hi)
  exact hwc.trans hsum_le

/-- Continuous Yao's minimax upper bound: the maximin ratio against $\mathcal{F}$ is bounded
above by the supremum over deterministic prices $p \ge 0$ of the $\Lambda$-averaged competitive
ratio for any adversarial probability measure $\Lambda$ supported on $\mathcal{F}$. -/
theorem maximinRatio_le_integral {P' F : Set (Measure ℝ)} (hP' : P'.Nonempty)
    (hP'_sub : P' ⊆ mechSet) (Λ : Measure ℝ) [IsProbabilityMeasure Λ]
    (μ : ℝ → Measure ℝ) (hμF : ∀ᵐ r ∂Λ, μ r ∈ F)
    (hF_valid : ∀ ν ∈ F, ν ∈ mechSet ∧ Integrable id ν ∧ 0 < ∫ v, v ∂ν)
    (hmeas : Measurable (fun z : ℝ × ℝ ↦ z.2 * survival (μ z.1) z.2 / oracleOpt (μ z.1)))
    {B : ℝ}
    (hB : ∀ p ≥ 0, (∫ r, p * survival (μ r) p / oracleOpt (μ r) ∂Λ) ≤ B) :
    maximinRatio P' F ≤ B := by
  rw [maximinRatio_def]
  refine csSup_le (hP'.image _) ?_
  rintro _ ⟨Ψ, hΨ, rfl⟩
  have hΨm : Ψ ∈ mechSet := hP'_sub hΨ
  have : IsProbabilityMeasure Ψ := hΨm.1
  let g : ℝ → ℝ → ℝ := fun r p ↦ p * survival (μ r) p / oracleOpt (μ r)
  have hae_nonneg : ∀ᵐ p ∂Ψ, 0 ≤ p := ae_nonneg_of_mem_mechSet hΨm
  have hint_prod : Integrable (Function.uncurry g) (Λ.prod Ψ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    have hprod_ae : ∀ᵐ z ∂(Λ.prod Ψ), μ z.1 ∈ F ∧ 0 ≤ z.2 := by
      have h1 : ∀ᵐ z ∂(Λ.prod Ψ), μ z.1 ∈ F := Measure.quasiMeasurePreserving_fst.ae hμF
      have h2 : ∀ᵐ z ∂(Λ.prod Ψ), 0 ≤ z.2 := Measure.quasiMeasurePreserving_snd.ae hae_nonneg
      filter_upwards [h1, h2] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    filter_upwards [hprod_ae] with z ⟨hzF, hz2⟩
    obtain ⟨hm, hint, hmean⟩ := hF_valid (μ z.1) hzF
    have hnn : 0 ≤ g z.1 z.2 :=
      div_nonneg (mul_nonneg hz2 (survival_nonneg _ _)) (oracleOpt_pos hm hmean).le
    have hle : g z.1 z.2 ≤ 1 :=
      (div_le_one (oracleOpt_pos hm hmean)).2 (mul_survival_le_oracleOpt hm hint hz2)
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hnn]
    exact hle
  have hswap := integral_integral_swap hint_prod
  have hLHS : ∀ᵐ r ∂Λ, worstCaseRatio Ψ F ≤ ∫ p, g r p ∂Ψ := by
    filter_upwards [hμF] with r hr
    have hwc : worstCaseRatio Ψ F ≤ competitiveRatio Ψ (μ r) := worstCaseRatio_le hΨm hr
    have heq : competitiveRatio Ψ (μ r) = ∫ p, g r p ∂Ψ := by
      rw [competitiveRatio_def, expectedRevenue_def, integral_div]
    rwa [← heq]
  have hint_outer1 : Integrable (fun r ↦ ∫ p, g r p ∂Ψ) Λ := hint_prod.integral_prod_left
  have hint_outer2 : Integrable (fun p ↦ ∫ r, g r p ∂Λ) Ψ := hint_prod.integral_prod_right
  have h1 : worstCaseRatio Ψ F ≤ ∫ r, (∫ p, g r p ∂Ψ) ∂Λ := by
    calc
      worstCaseRatio Ψ F = ∫ _, worstCaseRatio Ψ F ∂Λ := by simp
      _ ≤ ∫ r, (∫ p, g r p ∂Ψ) ∂Λ := integral_mono_ae (integrable_const _) hint_outer1 hLHS
  have h2 : ∫ p, (∫ r, g r p ∂Λ) ∂Ψ ≤ B := by
    calc
      ∫ p, (∫ r, g r p ∂Λ) ∂Ψ ≤ ∫ _, B ∂Ψ := by
          refine integral_mono_ae hint_outer2 (integrable_const B) ?_
          filter_upwards [hae_nonneg] with p hp
          exact hB p hp
      _ = B := by simp
  linarith

end Papers.arxiv_2103_05611
