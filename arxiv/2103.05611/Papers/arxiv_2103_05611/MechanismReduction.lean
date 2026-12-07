module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.NatureReduction

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mechanism Truncation, Discretization, and Interval-Uncertainty Reduction

This module formalizes the finite-support mechanism approximation machinery from Section 5.1,
Section 6, and Appendices E–F (`lem:bsupport`, `lem:epsupport`, `thm:mechanismreduction`,
`thm:LB_1D_uncertainty_1`, and `thm:mechanismreduction_uncertainty_1`) of Amine Allouah,
Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point* (`arXiv:2103.05611v2`).

## Main definitions

* `Papers.arxiv_2103_05611.discreteMech`, `Papers.arxiv_2103_05611.mechSetOn`: discrete
  pricing mechanisms supported on a finite price grid $a : \mathrm{Fin}\ n \to \mathbb{R}$ and the
  corresponding mechanism subclass $\mathcal{P}_{\mathbb{A}}$.
* `Papers.arxiv_2103_05611.truncateMech`, `Papers.arxiv_2103_05611.shiftMassMech`,
  `Papers.arxiv_2103_05611.liftBelowMech`: truncation $\Psi_b$ at an upper cap $b$, local mass
  shift $\Psi_{\varepsilon, v}$ from $(v - \varepsilon, v]$ to $v - \varepsilon$, and upward
  floor shift onto $[a_0, \infty)$.
* `Papers.arxiv_2103_05611.gridMesh`, `Papers.arxiv_2103_05611.discretizeToGrid`: mesh width
  $\Delta(\mathbb{A}) = \max_i (a_{i+1} - a_i)$ and canonical grid discretization.
* `Papers.arxiv_2103_05611.reducedDistSetInterval`: interval-uncertainty extremal distribution
  family $\mathcal{S}_{\alpha, w, q_l, q_h}$.

## Main results

* `Papers.arxiv_2103_05611.competitiveRatio_truncateMech_ge`: truncation bound (`lem:bsupport`,
  `Main_MS_paper_R1.tex:3508`).
* `Papers.arxiv_2103_05611.competitiveRatio_shiftMassMech_ge`: local mass-shift bound
  (`lem:epsupport`, `l. 3515`).
* `Papers.arxiv_2103_05611.exists_discreteMech_worstCaseRatio_ge`: repaired discretization
  reduction (`thm:mechanismreduction`, `l. 1795--1801`) for $0 < a_0 \le \underline{r}_\alpha(w,
  q)$ and $w \le a_N$.
* `Papers.arxiv_2103_05611.maximinRatio_alphaRegularDistSet_Icc_eq_reduced`: interval
  uncertainty reduction (`thm:LB_1D_uncertainty_1`, `l. 4264`) and epigraph integral
  characterization.
* `Papers.arxiv_2103_05611.exists_discreteMech_worstCaseRatio_Icc_ge`: discretization reduction
  under interval uncertainty (`thm:mechanismreduction_uncertainty_1`, `l. 4283--4289`), strictly
  generalizing the grid floor hypothesis from $a_0 = \underline{r}_\alpha(w, q_l)$ to
  $0 < a_0 \le \underline{r}_\alpha(w, q_l)$.

## Formalization notes

* `lem:bsupport` (`Main_MS_paper_R1.tex:3508`) in `v2` fixes the `v1` squared denominator and
  missing $b / w$ scaling, matching `competitiveRatio_truncateMech_ge` (strict `<` indicator).
* In `thm:mechanismreduction` (`l. 1795--1801`), `v2` still states $0 < a_1 \le w \le a_N$ and omits
  the $1 / w$ scaling in $a_N$ (though its proof at `l. 3580` cites `lem:bsupport`);
  `exists_discreteMech_worstCaseRatio_ge` requires $0 < a_0 \le \underline{r}_\alpha(w, q)$ and
  includes $a_N / w$ scaling.
* In `thm:mechanismreduction_uncertainty_1` (`l. 4283--4289`) and `eq:subset-u` (`l. 4259`), `v2`
  already includes the split domain $[\underline{r}_\alpha(w, q_l), w) \cup [w,
  \overline{r}_\alpha(w, q_h)]$, $a_0 = \underline{r}_\alpha(w, q_l)$, and $a_N / w$ scaling
  (minor normalizing-denominator typos $(w, q)$ remain at `l. 4750, 4772` of the proof).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2103_05611

private lemma ae_nonneg_of_mem_mechSet {μ : Measure ℝ} (hμ : μ ∈ mechSet) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [ae_iff, hset]; exact hμ.2

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    {t : Set ℝ} (_ht : MeasurableSet t) :
    (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma integrable_finset_sum_dirac {ι : Type*} (s : Finset ι) (a p : ι → ℝ) (f : ℝ → ℝ) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne).add_measure ih

private lemma integral_finset_sum_dirac {ι : Type*} (s : Finset ι) (a p : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (f : ℝ → ℝ) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (a i)) =
      ∑ i ∈ s, p i * f (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp_i : 0 ≤ p i := hp0 i (Finset.mem_insert_self i s)
    have hp_s : ∀ j ∈ s, 0 ≤ p j := fun j hj ↦ hp0 j (Finset.mem_insert_of_mem hj)
    have hint1 : Integrable f (ENNReal.ofReal (p i) • Measure.dirac (a i)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have hint2 : Integrable f (∑ j ∈ s, ENNReal.ofReal (p j) • Measure.dirac (a j)) :=
      integrable_finset_sum_dirac s a p f
    rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add_measure hint1 hint2,
      integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hp_i, ih hp_s]

/-! ### Discrete mechanisms $\mathcal{P}_{\mathbb{A}}$ -/

/-- Discrete pricing mechanism $\sum_{i} p_i \delta_{a_i}$ supported on a finite price vector
`a : Fin n → ℝ` with weights `p : Fin n → ℝ`. -/
def discreteMech {n : ℕ} (a p : Fin n → ℝ) : Measure ℝ :=
  ∑ i : Fin n, ENNReal.ofReal (p i) • Measure.dirac (a i)

theorem discreteMech_def {n : ℕ} (a p : Fin n → ℝ) :
    discreteMech a p = ∑ i : Fin n, ENNReal.ofReal (p i) • Measure.dirac (a i) := by
  rfl

/-- Set $\mathcal{P}_{\mathbb{A}}$ of discrete randomized pricing mechanisms supported on the
price grid `a : Fin n → ℝ`. -/
def mechSetOn {n : ℕ} (a : Fin n → ℝ) : Set (Measure ℝ) :=
  {Ψ | ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ Ψ = discreteMech a p}

theorem mechSetOn_def {n : ℕ} (a : Fin n → ℝ) :
    mechSetOn a =
      {Ψ | ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ Ψ = discreteMech a p} := by
  rfl

theorem mem_mechSetOn_iff {n : ℕ} (a : Fin n → ℝ) {Ψ : Measure ℝ} :
    Ψ ∈ mechSetOn a ↔
      ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ Ψ = discreteMech a p := by
  rfl

theorem isProbabilityMeasure_discreteMech {n : ℕ} {a p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (discreteMech a p) := by
  refine ⟨?_⟩
  rw [discreteMech_def, finset_sum_measure_apply _ _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one]

theorem discreteMech_mem_mechSet {n : ℕ} {a p : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    discreteMech a p ∈ mechSet := by
  have : IsProbabilityMeasure (discreteMech a p) := isProbabilityMeasure_discreteMech hp0 hp1
  refine ⟨this, ?_⟩
  rw [discreteMech_def, finset_sum_measure_apply _ _ measurableSet_Iio]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_notMem (Set.notMem_Iio.2 (ha i)), mul_zero]

theorem discreteMech_mem_mechSetOn {n : ℕ} {a p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    discreteMech a p ∈ mechSetOn a :=
  ⟨p, hp0, hp1, rfl⟩

theorem mechSetOn_subset_mechSet {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    mechSetOn a ⊆ mechSet := by
  rintro _ ⟨p, hp0, hp1, rfl⟩
  exact discreteMech_mem_mechSet ha hp0 hp1

theorem nonempty_mechSetOn {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    (mechSetOn a).Nonempty := by
  let i0 : Fin n := ⟨0, hn⟩
  let p : Fin n → ℝ := fun i ↦ if i = i0 then 1 else 0
  refine ⟨discreteMech a p, p, fun i ↦ by dsimp [p]; split_ifs <;> norm_num, ?_, rfl⟩
  simp [p]

theorem integral_discreteMech {n : ℕ} {a p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (f : ℝ → ℝ) :
    ∫ x, f x ∂(discreteMech a p) = ∑ i : Fin n, p i * f (a i) := by
  rw [discreteMech_def]
  exact integral_finset_sum_dirac Finset.univ a p (fun i _ ↦ hp0 i) f

theorem expectedRevenue_discreteMech {n : ℕ} {a p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (μ : Measure ℝ) :
    expectedRevenue (discreteMech a p) μ = ∑ i : Fin n, p i * (a i * survival μ (a i)) := by
  rw [expectedRevenue_def, integral_discreteMech hp0]

theorem scaleMeasure_discreteMech {n : ℕ} (c : ℝ) (a p : Fin n → ℝ) :
    scaleMeasure c (discreteMech a p) = discreteMech (fun i ↦ c * a i) p := by
  rw [scaleMeasure_def, discreteMech_def, discreteMech_def,
    Measure.map_finset_sum' (continuous_const_mul c).measurable.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul _ (continuous_const_mul c).measurable.aemeasurable,
    Measure.map_dirac' (continuous_const_mul c).measurable]

private lemma discreteMech_eq_of_support {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {Φ : Measure ℝ} [IsProbabilityMeasure Φ]
    (hsupp : Φ ((Finset.image a Finset.univ : Finset ℝ)ᶜ) = 0) :
    Φ = discreteMech a (fun i ↦ (Φ {a i}).toReal) := by
  have hp0 : ∀ i, 0 ≤ (Φ {a i}).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hdisj : Pairwise fun i j : Fin n ↦ Disjoint ({a i} : Set ℝ) ({a j} : Set ℝ) := by
    intro i j hij
    rw [Set.disjoint_singleton]
    exact fun heq ↦ hij (ha.injective heq)
  have hmeas_s : ∀ i : Fin n, MeasurableSet ({a i} : Set ℝ) :=
    fun _ ↦ measurableSet_singleton _
  have hunion : (Finset.image a Finset.univ : Set ℝ) = ⋃ i : Fin n, {a i} := by
    ext x; simp [eq_comm]
  have hp1 : ∑ i : Fin n, (Φ {a i}).toReal = 1 := by
    have hsum_enn : ∑ i : Fin n, Φ {a i} = Φ (Finset.image a Finset.univ) := by
      rw [hunion, measure_iUnion hdisj hmeas_s]
      exact (tsum_fintype _).symm
    have huniv : Φ (Finset.image a Finset.univ) = 1 := by
      have h1 := measure_add_measure_compl (μ := Φ)
        (Finset.image a Finset.univ).measurableSet
      rw [measure_univ, hsupp, add_zero] at h1
      exact h1
    rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top Φ _), hsum_enn, huniv, ENNReal.toReal_one]
  have : IsProbabilityMeasure (discreteMech a (fun i ↦ (Φ {a i}).toReal)) :=
    isProbabilityMeasure_discreteMech hp0 hp1
  ext s hs
  have hs_eq : Φ s = Φ (s ∩ (Finset.image a Finset.univ : Set ℝ)) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc
      Φ s ≤ Φ (s ∩ (Finset.image a Finset.univ : Set ℝ) ∪
          (Finset.image a Finset.univ : Set ℝ)ᶜ) := by
            refine measure_mono fun x hx ↦ ?_
            by_cases hmem : x ∈ (Finset.image a Finset.univ : Set ℝ)
            · exact Or.inl ⟨hx, hmem⟩
            · exact Or.inr hmem
      _ ≤ Φ (s ∩ (Finset.image a Finset.univ : Set ℝ)) +
            Φ ((Finset.image a Finset.univ : Set ℝ)ᶜ) := measure_union_le _ _
      _ = Φ (s ∩ (Finset.image a Finset.univ : Set ℝ)) := by rw [hsupp, add_zero]
  have hs_union : s ∩ (Finset.image a Finset.univ : Set ℝ) = ⋃ i : Fin n, s ∩ {a i} := by
    rw [hunion, Set.inter_iUnion]
  have hs_disj : Pairwise fun i j : Fin n ↦ Disjoint (s ∩ {a i}) (s ∩ {a j}) :=
    fun i j hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hs_meas : ∀ i : Fin n, MeasurableSet (s ∩ {a i}) :=
    fun _ ↦ hs.inter (measurableSet_singleton _)
  rw [hs_eq, hs_union, measure_iUnion hs_disj hs_meas, tsum_fintype, discreteMech_def,
    finset_sum_measure_apply _ _ hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
    ENNReal.ofReal_toReal (measure_ne_top Φ _)]
  by_cases hi : a i ∈ s
  · have heq : s ∩ {a i} = {a i} := Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hi)
    rw [heq, Set.indicator_of_mem hi, Pi.one_apply, mul_one]
  · have heq : s ∩ {a i} = ∅ := Set.inter_singleton_eq_empty.2 hi
    rw [heq, measure_empty, Set.indicator_of_notMem hi, mul_zero]

/-! ### Truncation mechanism $\Psi_b$ and repaired `lem:bsupport` -/

/-- Upper-truncated mechanism $\Psi_b$ obtained by pushing forward $\Psi$ under
$x \mapsto \min(x, b)$. -/
def truncateMech (b : ℝ) (Ψ : Measure ℝ) : Measure ℝ :=
  Measure.map (fun x ↦ min x b) Ψ

theorem truncateMech_def (b : ℝ) (Ψ : Measure ℝ) :
    truncateMech b Ψ = Measure.map (fun x ↦ min x b) Ψ := by
  rfl

theorem truncateMech_mem_mechSet {b : ℝ} (hb : 0 ≤ b) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    truncateMech b Ψ ∈ mechSet := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hm : Measurable (fun x : ℝ ↦ min x b) := (continuous_id.min continuous_const).measurable
  refine ⟨by rw [truncateMech_def]; infer_instance, ?_⟩
  rw [truncateMech_def, Measure.map_apply hm measurableSet_Iio]
  have hpre : (fun x : ℝ ↦ min x b) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, min_lt_iff]
    exact ⟨fun h ↦ h.elim id (fun hb0 ↦ absurd hb hb0.not_ge), Or.inl⟩
  rw [hpre, hΨ.2]

theorem truncateMech_Ioi_eq_zero {b : ℝ} {Ψ : Measure ℝ} :
    truncateMech b Ψ (Set.Ioi b) = 0 := by
  have hm : Measurable (fun x : ℝ ↦ min x b) := (continuous_id.min continuous_const).measurable
  rw [truncateMech_def, Measure.map_apply hm measurableSet_Ioi]
  have hpre : (fun x : ℝ ↦ min x b) ⁻¹' Set.Ioi b = ∅ := by
    ext x; simp [Set.mem_preimage, Set.mem_Ioi]
  rw [hpre, measure_empty]

private lemma expectedRevenue_truncateMech {b : ℝ} (Ψ μ : Measure ℝ) :
    expectedRevenue (truncateMech b Ψ) μ = ∫ x, min x b * survival μ (min x b) ∂Ψ := by
  have hm : Measurable (fun x : ℝ ↦ min x b) := (continuous_id.min continuous_const).measurable
  have hmeas_g : Measurable (fun x : ℝ ↦ x * survival μ x) :=
    measurable_id.mul (measurable_survival μ)
  rw [expectedRevenue_def, truncateMech_def,
    integral_map hm.aemeasurable hmeas_g.aestronglyMeasurable]

private lemma integrable_mul_survival_min {b : ℝ} {Ψ μ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    (hμ : μ ∈ mechSet) (hint : Integrable id μ) :
    Integrable (fun x : ℝ ↦ min x b * survival μ (min x b)) Ψ := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hm : Measurable (fun x : ℝ ↦ min x b * survival μ (min x b)) :=
    (continuous_id.min continuous_const).measurable.mul
      ((measurable_survival μ).comp (continuous_id.min continuous_const).measurable)
  by_cases hb0 : 0 ≤ b
  · refine Integrable.of_bound hm.aestronglyMeasurable (oracleOpt μ) ?_
    filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with x hx
    have hnn : 0 ≤ min x b := le_min hx hb0
    rw [Real.norm_of_nonneg (mul_nonneg hnn (survival_nonneg μ _))]
    exact mul_survival_le_oracleOpt hμ hint hnn
  · have : IsProbabilityMeasure μ := hμ.1
    refine Integrable.of_bound hm.aestronglyMeasurable (max (-b) (oracleOpt μ)) ?_
    filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with x hx
    have hmin_eq : min x b = b := min_eq_right ((lt_of_not_ge hb0).le.trans hx)
    rw [hmin_eq, survival_eq_one_of_le μ hμ.2 (lt_of_not_ge hb0).le, mul_one, Real.norm_of_nonpos
      (lt_of_not_ge hb0).le]
    exact le_max_left _ _

/-- Key concavity and single-crossing revenue ratio lower bound: for $\alpha \in [0, 1]$,
$w > 0$, $q \in (0, 1)$, $\mu \in \mathcal{F}_\alpha(w, \{q\})$, and $w \le b$ with optimal
reserve $r$ of $\mu$ satisfying $b < r$,
$$\frac{b \overline{F}_\mu(b)}{\mathrm{opt}(\mu)} \ge
1 - \frac{1}{q (1 + (q^{-1} - 1)(b / w))}.$$ -/
theorem mul_survival_div_oracleOpt_ge_of_alphaRegular {α w q b r : ℝ} (hα0 : 0 ≤ α)
    (_hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (hwb : w ≤ b)
    {μ : Measure ℝ} (hμ : μ ∈ alphaRegularDistSet α w {q}) (hopt : IsOptimalReserve μ r)
    (hbr : b < r) :
    1 - 1 / (q * (1 + (q⁻¹ - 1) * (b / w))) ≤ b * survival μ b / oracleOpt μ := by
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hopt_pos : 0 < oracleOpt μ := oracleOpt_pos_of_mem_generalDistSet hμ.1
  have hr0 : 0 < r := hw.trans_le (hwb.trans hbr.le)
  have hb0 : 0 < b := hw.trans_le hwb
  have hsw : survival μ w = q := hμ.1.2.2.2
  have h0 : survival μ 0 = 1 := survival_eq_one_of_le μ hμ.1.1.2 le_rfl
  set qb : ℝ := survival μ b
  set qs : ℝ := survival μ r
  have hqs_pos : 0 < qs := by
    by_contra! hle
    have hqs0 : qs = 0 := le_antisymm hle (survival_nonneg μ r)
    have ho : oracleOpt μ = 0 := by rw [← hopt.2]; change r * qs = 0; rw [hqs0, mul_zero]
    linarith
  have hqs_lt_q : qs < q := by
    rw [← hsw]
    exact survival_lt_of_lt hμ.2 (hwb.trans_lt hbr) (hsw ▸ hq0) (hsw ▸ hq1)
  have hqb_le_q : qb ≤ q := hsw ▸ survival_antitone μ hwb
  have hqs_le_qb : qs ≤ qb := survival_antitone μ hbr.le
  have hsec := rev_secant_ge_of_alphaRegular hα0 hμ.2 hwb hbr.le
  rw [hsw] at hsec
  have hqb_rqs : (q - qb) * (r * qs) ≤ (q - qs) * (b * qb) := by
    have hnonneg : 0 ≤ (qb - qs) * (w * q) :=
      mul_nonneg (sub_nonneg.2 hqs_le_qb) (mul_nonneg hw.le hq0.le)
    linarith
  have hqqs_pos : 0 < q - qs := sub_pos.2 hqs_lt_q
  have hrqs_eq : r * qs = oracleOpt μ := hopt.2
  have hstep1 : (q - qb) / (q - qs) ≤ b * qb / oracleOpt μ := by
    rw [← hrqs_eq, div_le_div_iff₀ hqqs_pos (mul_pos hr0 hqs_pos)]
    linarith
  have hstep2 : 1 - qb / q ≤ (q - qb) / (q - qs) := by
    have heq1 : 1 - qb / q = (q - qb) / q := by field_simp [hq0.ne']
    rw [heq1]
    exact div_le_div_of_nonneg_left (sub_nonneg.2 hqb_le_q) hqqs_pos (by linarith)
  have hsc : qb ≤ condSurvivalH 0 b 0 1 w q := by
    have hμ0 : IsAlphaStronglyRegular 0 μ := isAlphaStronglyRegular_antitone hα0 hμ.2
    have hle := singleCrossing_alphaRegular_ge (α := 0) zero_le_one hμ0 hw
      (by rw [h0]; exact zero_lt_one) hwb
    rwa [h0, hsw] at hle
  have hcond_eq : condSurvivalH 0 b 0 1 w q = 1 / (1 + (q⁻¹ - 1) * (b / w)) := by
    rw [condSurvivalH_of_gt (hw.trans_le hwb) hq0, one_mul, div_one, sub_zero, sub_zero,
      gammaAlphaInv_zero_alpha]
    have hq_inv : 0 ≤ q⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hq0).2 hq1.le)
    have harg : -1 < (q⁻¹ - 1) * (b / w) := by
      have : 0 ≤ (q⁻¹ - 1) * (b / w) := mul_nonneg hq_inv (div_nonneg hb0.le hw.le)
      linarith
    rw [gammaAlpha_zero_alpha harg, one_div]
  have hqb_div : qb / q ≤ 1 / (q * (1 + (q⁻¹ - 1) * (b / w))) := by
    rw [hcond_eq] at hsc
    calc
      qb / q ≤ (1 / (1 + (q⁻¹ - 1) * (b / w))) / q := div_le_div_of_nonneg_right hsc hq0.le
      _ = 1 / (q * (1 + (q⁻¹ - 1) * (b / w))) := by rw [div_div, mul_comm]
  linarith

private lemma optimalReserve_le_of_rUpper_le {α w q b r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) {μ : Measure ℝ}
    (hμ : μ ∈ alphaRegularDistSet α w {q}) (hopt : IsOptimalReserve μ r)
    (hwb : w ≤ b) (hbu : rUpper α w q ≤ (b : WithTop ℝ)) :
    r ≤ b := by
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hmem : (r, survival μ r) ∈ feasibleReservePairSet α w q := by
    rw [feasibleReservePairSet_def]
    exact ⟨hopt.1, ⟨survival_nonneg μ r, survival_le_one μ r⟩, μ, hμ, hopt, rfl⟩
  have hred := (mem_reducedParamSet_iff).1
    (mem_reducedParamSet_of_mem_feasibleReservePairSet hα0 hα1 hw hq0 hq1 hmem)
  rcases hred.2 with hrw | hru
  · exact hrw.le.trans hwb
  · exact WithTop.coe_le_coe.1 (hru.trans hbu)

/-- Repaired upper-truncation lemma (`lem:bsupport`): for $\alpha \in [0, 1]$, $w > 0$,
$q \in (0, 1)$, $w \le b$, $\Psi \in \mathcal{P}$, and $\mu \in \mathcal{F}_\alpha(w, \{q\})$,
$$R(\Psi, \mu) - \frac{1}{q(1 + (q^{-1} - 1)(b / w))} \mathbf{1}\{b < \overline{r}_\alpha(w, q)\}
\le R(\Psi_b, \mu).$$ -/
theorem competitiveRatio_truncateMech_ge_of_lt {α w q b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (hwb : w ≤ b) {Ψ μ : Measure ℝ}
    (hΨ : Ψ ∈ mechSet) (hμ : μ ∈ alphaRegularDistSet α w {q}) :
    competitiveRatio Ψ μ -
        (if (b : WithTop ℝ) < rUpper α w q then 1 / (q * (1 + (q⁻¹ - 1) * (b / w))) else 0) ≤
      competitiveRatio (truncateMech b Ψ) μ := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hb0 : 0 < b := hw.trans_le hwb
  have hopt_pos : 0 < oracleOpt μ := oracleOpt_pos_of_mem_generalDistSet hμ.1
  obtain ⟨r, _, hopt⟩ := exists_isOptimalReserve_of_mem_generalDistSet hμ.1
  have hdiff : competitiveRatio (truncateMech b Ψ) μ - competitiveRatio Ψ μ =
      (∫ x in Set.Ioi b, (b * survival μ b - x * survival μ x) ∂Ψ) / oracleOpt μ := by
    rw [competitiveRatio_def, competitiveRatio_def, ← sub_div,
      expectedRevenue_truncateMech Ψ μ, expectedRevenue_def]
    have h1 := integrable_mul_survival_min (b := b) hΨ hμ.1.1 hμ.1.2.1
    have h2 := integrable_mul_survival hΨ hμ.1.1 hμ.1.2.1
    have hdiff_int : Integrable (fun x ↦ min x b * survival μ (min x b) - x * survival μ x) Ψ :=
      h1.sub h2
    have hsub_int : (∫ x, min x b * survival μ (min x b) ∂Ψ) - (∫ x, x * survival μ x ∂Ψ) =
        ∫ x, (min x b * survival μ (min x b) - x * survival μ x) ∂Ψ := by
      simpa only [Pi.sub_apply] using (integral_sub h1 h2).symm
    have hcompl : ∫ x in (Set.Ioi b)ᶜ, (min x b * survival μ (min x b) - x * survival μ x) ∂Ψ =
        0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [min_eq_left (Set.notMem_Ioi.1 hx), sub_self]
    rw [hsub_int, ← integral_add_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi b)) hdiff_int,
      hcompl, add_zero]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [min_eq_right (Set.mem_Ioi.1 hx).le]
  have hint_diff : Integrable (fun x ↦ b * survival μ b - x * survival μ x)
      (Ψ.restrict (Set.Ioi b)) :=
    ((integrable_const _).sub (integrable_mul_survival hΨ hμ.1.1 hμ.1.2.1)).integrableOn
  rcases le_or_gt r b with hrb | hbr
  · have hanti := antitoneOn_mul_survival_of_isOptimalReserve hα0 hμ.2 hopt hopt_pos
    have hint_nn : 0 ≤ ∫ x in Set.Ioi b, (b * survival μ b - x * survival μ x) ∂Ψ :=
      setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        sub_nonneg.2 (hanti hrb (hrb.trans (Set.mem_Ioi.1 hx).le) (Set.mem_Ioi.1 hx).le)
    have hcr_le : competitiveRatio Ψ μ ≤ competitiveRatio (truncateMech b Ψ) μ := by
      rw [← sub_nonneg, hdiff]
      exact div_nonneg hint_nn hopt_pos.le
    have hpen_nn : 0 ≤ (if (b : WithTop ℝ) < rUpper α w q then
        1 / (q * (1 + (q⁻¹ - 1) * (b / w))) else 0) := by
      split_ifs
      · have : 0 ≤ (q⁻¹ - 1) * (b / w) :=
          mul_nonneg (sub_nonneg.2 ((one_le_inv₀ hq0).2 hq1.le)) (div_nonneg hb0.le hw.le)
        positivity
      · exact le_rfl
    linarith
  · have hbu : (b : WithTop ℝ) < rUpper α w q := by
      by_contra! hle
      exact hbr.not_ge (optimalReserve_le_of_rUpper_le hα0 hα1 hw hq0 hq1 hμ hopt hwb hle)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hbu h]
    have hpt_ge : ∀ x ∈ Set.Ioi b, b * survival μ b - oracleOpt μ ≤
        b * survival μ b - x * survival μ x := fun x hx ↦
      sub_le_sub_left (mul_survival_le_oracleOpt hμ.1.1 hμ.1.2.1 (hb0.le.trans hx.le)) _
    have hint_ge : (Ψ (Set.Ioi b)).toReal * (b * survival μ b - oracleOpt μ) ≤
        ∫ x in Set.Ioi b, (b * survival μ b - x * survival μ x) ∂Ψ := by
      have hconst : ∫ _ in Set.Ioi b, (b * survival μ b - oracleOpt μ) ∂Ψ =
          (Ψ (Set.Ioi b)).toReal * (b * survival μ b - oracleOpt μ) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
      rw [← hconst]
      exact setIntegral_mono_on (integrable_const _).integrableOn hint_diff measurableSet_Ioi hpt_ge
    have hneg : b * survival μ b - oracleOpt μ ≤ 0 :=
      sub_nonpos.2 (mul_survival_le_oracleOpt hμ.1.1 hμ.1.2.1 hb0.le)
    have hm_le : (Ψ (Set.Ioi b)).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h1_ge : b * survival μ b - oracleOpt μ ≤
        (Ψ (Set.Ioi b)).toReal * (b * survival μ b - oracleOpt μ) := by nlinarith
    have hdiv_ge : b * survival μ b / oracleOpt μ - 1 ≤
        (∫ x in Set.Ioi b, (b * survival μ b - x * survival μ x) ∂Ψ) / oracleOpt μ := by
      calc
        b * survival μ b / oracleOpt μ - 1 = (b * survival μ b - oracleOpt μ) / oracleOpt μ := by
            field_simp [hopt_pos.ne']
        _ ≤ (∫ x in Set.Ioi b, (b * survival μ b - x * survival μ x) ∂Ψ) / oracleOpt μ :=
            div_le_div_of_nonneg_right (h1_ge.trans hint_ge) hopt_pos.le
    have hrat := mul_survival_div_oracleOpt_ge_of_alphaRegular hα0 hα1 hw hq0 hq1 hwb hμ hopt hbr
    rw [← hdiff] at hdiv_ge
    linarith

/-- Weakened `≤` version of `competitiveRatio_truncateMech_ge_of_lt` matching `lem:bsupport`
(`Main_MS_paper_R1.tex:3508`, where `v2` fixes the `v1` squared denominator and $b/w$ scaling). -/
theorem competitiveRatio_truncateMech_ge {α w q b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (hwb : w ≤ b) {Ψ μ : Measure ℝ}
    (hΨ : Ψ ∈ mechSet) (hμ : μ ∈ alphaRegularDistSet α w {q}) :
    competitiveRatio Ψ μ -
        (if (b : WithTop ℝ) ≤ rUpper α w q then 1 / (q * (1 + (q⁻¹ - 1) * (b / w))) else 0) ≤
      competitiveRatio (truncateMech b Ψ) μ := by
  have hb0 : 0 < b := hw.trans_le hwb
  have hpen_nn : 0 ≤ 1 / (q * (1 + (q⁻¹ - 1) * (b / w))) := by
    have : 0 ≤ (q⁻¹ - 1) * (b / w) :=
      mul_nonneg (sub_nonneg.2 ((one_le_inv₀ hq0).2 hq1.le)) (div_nonneg hb0.le hw.le)
    positivity
  refine le_trans ?_ (competitiveRatio_truncateMech_ge_of_lt hα0 hα1 hw hq0 hq1 hwb hΨ hμ)
  split_ifs with hle hlt hlt <;> try linarith
  exact absurd (hlt.le) hle

/-! ### Local mass-shifting mechanism $\Psi_{\varepsilon, v}$ and `lem:epsupport` -/

/-- Local mass-shifting mechanism $\Psi_{\varepsilon, v}$ pushing probability mass on
$(v - \varepsilon, v]$ down to $v - \varepsilon$. -/
def shiftMassMech (ε v : ℝ) (Ψ : Measure ℝ) : Measure ℝ :=
  Measure.map (fun x ↦ if v - ε < x ∧ x ≤ v then v - ε else x) Ψ

theorem shiftMassMech_def (ε v : ℝ) (Ψ : Measure ℝ) :
    shiftMassMech ε v Ψ = Measure.map (fun x ↦ if v - ε < x ∧ x ≤ v then v - ε else x) Ψ := by
  rfl

private lemma measurable_shiftMassMap (ε v : ℝ) :
    Measurable (fun x : ℝ ↦ if v - ε < x ∧ x ≤ v then v - ε else x) :=
  Measurable.ite measurableSet_Ioc measurable_const measurable_id

theorem shiftMassMech_mem_mechSet {ε v : ℝ} (hεv : ε ≤ v) {Ψ : Measure ℝ}
    (hΨ : Ψ ∈ mechSet) :
    shiftMassMech ε v Ψ ∈ mechSet := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hm := measurable_shiftMassMap ε v
  refine ⟨by rw [shiftMassMech_def]; infer_instance, ?_⟩
  rw [shiftMassMech_def, Measure.map_apply hm measurableSet_Iio]
  have hpre : (fun x : ℝ ↦ if v - ε < x ∧ x ≤ v then v - ε else x) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio]
    split_ifs with h
    · refine ⟨fun hneg ↦ by linarith, fun hx0 ↦ by linarith [h.1]⟩
    · rfl
  rw [hpre, hΨ.2]

/-- Local mass-shift bound (`lem:epsupport`): for $0 < \varepsilon < v$, $\alpha \in [0, 1]$,
$\Psi \in \mathcal{P}$, and $\mu \in \mathcal{F}_\alpha(w, \{q\})$,
$$R(\Psi, \mu) - \frac{\varepsilon}{v} \Psi((v - \varepsilon, v]) \le
R(\Psi_{\varepsilon, v}, \mu).$$ -/
theorem competitiveRatio_shiftMassMech_ge {α w q ε v : ℝ} (hα0 : 0 ≤ α) (_hα1 : α ≤ 1)
    (hε : 0 < ε) (hεv : ε < v) {Ψ μ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    (hμ : μ ∈ alphaRegularDistSet α w {q}) :
    competitiveRatio Ψ μ - (ε / v) * (Ψ (Set.Ioc (v - ε) v)).toReal ≤
      competitiveRatio (shiftMassMech ε v Ψ) μ := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hv0 : 0 < v := hε.trans hεv
  have hve0 : 0 < v - ε := sub_pos.2 hεv
  have hopt_pos : 0 < oracleOpt μ := oracleOpt_pos_of_mem_generalDistSet hμ.1
  obtain ⟨r, _, hopt⟩ := exists_isOptimalReserve_of_mem_generalDistSet hμ.1
  have hm := measurable_shiftMassMap ε v
  have hmeas_g : Measurable (fun x : ℝ ↦ x * survival μ x) :=
    measurable_id.mul (measurable_survival μ)
  have hΨ_shift : shiftMassMech ε v Ψ ∈ mechSet := shiftMassMech_mem_mechSet hεv.le hΨ
  have hint_map : Integrable (fun x : ℝ ↦
      (if v - ε < x ∧ x ≤ v then v - ε else x) *
        survival μ (if v - ε < x ∧ x ≤ v then v - ε else x)) Ψ := by
    have h1 := integrable_mul_survival hΨ_shift hμ.1.1 hμ.1.2.1
    rw [shiftMassMech_def,
      integrable_map_measure hmeas_g.aestronglyMeasurable hm.aemeasurable] at h1
    exact h1
  have hexp_shift : expectedRevenue (shiftMassMech ε v Ψ) μ =
      ∫ x, (if v - ε < x ∧ x ≤ v then v - ε else x) *
        survival μ (if v - ε < x ∧ x ≤ v then v - ε else x) ∂Ψ := by
    rw [expectedRevenue_def, shiftMassMech_def,
      integral_map hm.aemeasurable hmeas_g.aestronglyMeasurable]
  have hdiff : competitiveRatio (shiftMassMech ε v Ψ) μ - competitiveRatio Ψ μ =
      (∫ x in Set.Ioc (v - ε) v,
        ((v - ε) * survival μ (v - ε) - x * survival μ x) ∂Ψ) / oracleOpt μ := by
    rw [competitiveRatio_def, competitiveRatio_def, ← sub_div, hexp_shift, expectedRevenue_def]
    have h2 := integrable_mul_survival hΨ hμ.1.1 hμ.1.2.1
    have hdiff_int : Integrable (fun x ↦
        (if v - ε < x ∧ x ≤ v then v - ε else x) *
          survival μ (if v - ε < x ∧ x ≤ v then v - ε else x) - x * survival μ x) Ψ :=
      hint_map.sub h2
    have hsub_int :
        (∫ x, (if v - ε < x ∧ x ≤ v then v - ε else x) *
            survival μ (if v - ε < x ∧ x ≤ v then v - ε else x) ∂Ψ) -
          (∫ x, x * survival μ x ∂Ψ) =
        ∫ x, ((if v - ε < x ∧ x ≤ v then v - ε else x) *
          survival μ (if v - ε < x ∧ x ≤ v then v - ε else x) - x * survival μ x) ∂Ψ := by
      simpa only [Pi.sub_apply] using (integral_sub hint_map h2).symm
    have hcompl : ∫ x in (Set.Ioc (v - ε) v)ᶜ,
        ((if v - ε < x ∧ x ≤ v then v - ε else x) *
          survival μ (if v - ε < x ∧ x ≤ v then v - ε else x) - x * survival μ x) ∂Ψ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hn : ¬(v - ε < x ∧ x ≤ v) := hx
      simp [hn]
    rw [hsub_int,
      ← integral_add_compl (measurableSet_Ioc : MeasurableSet (Set.Ioc (v - ε) v)) hdiff_int,
      hcompl, add_zero]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    simp [hx.1, hx.2]
  have hint_diff : Integrable (fun x ↦ (v - ε) * survival μ (v - ε) - x * survival μ x)
      (Ψ.restrict (Set.Ioc (v - ε) v)) :=
    ((integrable_const _).sub (integrable_mul_survival hΨ hμ.1.1 hμ.1.2.1)).integrableOn
  have hpen_nn : 0 ≤ (ε / v) * (Ψ (Set.Ioc (v - ε) v)).toReal :=
    mul_nonneg (div_nonneg hε.le hv0.le) ENNReal.toReal_nonneg
  rcases le_or_gt r (v - ε) with hr_le | hlt_r
  · have hanti := antitoneOn_mul_survival_of_isOptimalReserve hα0 hμ.2 hopt hopt_pos
    have hint_nn : 0 ≤ ∫ x in Set.Ioc (v - ε) v,
        ((v - ε) * survival μ (v - ε) - x * survival μ x) ∂Ψ := by
      refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
      exact sub_nonneg.2 (hanti hr_le (hr_le.trans hx.1.le) hx.1.le)
    have hcr_le : competitiveRatio Ψ μ ≤ competitiveRatio (shiftMassMech ε v Ψ) μ := by
      rw [← sub_nonneg, hdiff]
      exact div_nonneg hint_nn hopt_pos.le
    linarith
  · have hpt_ge (B : ℝ) (hB : ∀ x ∈ Set.Ioc (v - ε) v, x * survival μ x ≤ B) :
        (Ψ (Set.Ioc (v - ε) v)).toReal * ((v - ε) * survival μ (v - ε) - B) ≤
          ∫ x in Set.Ioc (v - ε) v,
            ((v - ε) * survival μ (v - ε) - x * survival μ x) ∂Ψ := by
      have hconst : ∫ _ in Set.Ioc (v - ε) v, ((v - ε) * survival μ (v - ε) - B) ∂Ψ =
          (Ψ (Set.Ioc (v - ε) v)).toReal * ((v - ε) * survival μ (v - ε) - B) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
      rw [← hconst]
      exact setIntegral_mono_on (integrable_const _).integrableOn hint_diff measurableSet_Ioc
        fun x hx ↦ sub_le_sub_left (hB x hx) _
    rcases le_or_gt r v with hr_le_v | hv_lt_r
    · have hopt_le : oracleOpt μ ≤ v * survival μ (v - ε) := by
        rw [← hopt.2]
        exact mul_le_mul hr_le_v (survival_antitone μ hlt_r.le) (survival_nonneg μ r) hv0.le
      have hlb : -(ε / v) * oracleOpt μ ≤ (v - ε) * survival μ (v - ε) - oracleOpt μ := by
        have h1 : (v - ε) / v * oracleOpt μ ≤ (v - ε) * survival μ (v - ε) := by
          have hmul := mul_le_mul_of_nonneg_left hopt_le (div_nonneg hve0.le hv0.le)
          have hl : (v - ε) / v * (v * survival μ (v - ε)) =
              (v - ε) * survival μ (v - ε) := by
            field_simp [hv0.ne']
          linarith
        have h2 : (v - ε) / v * oracleOpt μ - oracleOpt μ = -(ε / v) * oracleOpt μ := by
          field_simp [hv0.ne']; ring
        linarith
      have hbound := hpt_ge (oracleOpt μ) fun x hx ↦
        mul_survival_le_oracleOpt hμ.1.1 hμ.1.2.1 (hve0.le.trans hx.1.le)
      have hmul_lb : (Ψ (Set.Ioc (v - ε) v)).toReal * (-(ε / v) * oracleOpt μ) ≤
          ∫ x in Set.Ioc (v - ε) v,
            ((v - ε) * survival μ (v - ε) - x * survival μ x) ∂Ψ :=
        (mul_le_mul_of_nonneg_left hlb ENNReal.toReal_nonneg).trans hbound
      have hdiv_lb := div_le_div_of_nonneg_right hmul_lb hopt_pos.le
      rw [← hdiff] at hdiv_lb
      have heq_l : (Ψ (Set.Ioc (v - ε) v)).toReal * (-(ε / v) * oracleOpt μ) / oracleOpt μ =
          -((ε / v) * (Ψ (Set.Ioc (v - ε) v)).toReal) := by
        field_simp [hopt_pos.ne']
      linarith
    · have hmono := monotoneOn_mul_survival_of_isOptimalReserve hα0 hμ.2 hopt hopt_pos
      have hv_surv_pos : 0 < v * survival μ v := by
        rcases hμ.2 with ⟨_, a, b, f, ha0, _, hle, hgt, _, _, _, _, _⟩
        obtain ⟨_, _, _, hsr⟩ := isOptimalReserve_support_bounds ha0 hle hgt hopt hopt_pos
        exact mul_pos hv0 (lt_of_lt_of_le hsr (survival_antitone μ hv_lt_r.le))
      have hv_le_opt : v * survival μ v ≤ oracleOpt μ :=
        mul_survival_le_oracleOpt hμ.1.1 hμ.1.2.1 hv0.le
      have hpt_le : ∀ x ∈ Set.Ioc (v - ε) v, x * survival μ x ≤ v * survival μ v := fun x hx ↦
        hmono ⟨hve0.le.trans hx.1.le, hx.2.trans hv_lt_r.le⟩ ⟨hv0.le, hv_lt_r.le⟩ hx.2
      have hbound := hpt_ge (v * survival μ v) hpt_le
      have hsurv_le : survival μ v ≤ survival μ (v - ε) :=
        survival_antitone μ (sub_le_self v hε.le)
      have hlb_num : -ε * survival μ v ≤ (v - ε) * survival μ (v - ε) - v * survival μ v := by
        have h1 : (v - ε) * survival μ v ≤ (v - ε) * survival μ (v - ε) :=
          mul_le_mul_of_nonneg_left hsurv_le hve0.le
        linarith
      have hmul_lb : (Ψ (Set.Ioc (v - ε) v)).toReal * (-ε * survival μ v) ≤
          ∫ x in Set.Ioc (v - ε) v,
            ((v - ε) * survival μ (v - ε) - x * survival μ x) ∂Ψ :=
        (mul_le_mul_of_nonneg_left hlb_num ENNReal.toReal_nonneg).trans hbound
      have hdiv_lb : (Ψ (Set.Ioc (v - ε) v)).toReal * (-ε * survival μ v) / oracleOpt μ ≤
          competitiveRatio (shiftMassMech ε v Ψ) μ - competitiveRatio Ψ μ := by
        rw [hdiff]
        exact div_le_div_of_nonneg_right hmul_lb hopt_pos.le
      have hcmp : -((ε / v) * (Ψ (Set.Ioc (v - ε) v)).toReal) ≤
          (Ψ (Set.Ioc (v - ε) v)).toReal * (-ε * survival μ v) / oracleOpt μ := by
        have hm_pos : 0 ≤ (Ψ (Set.Ioc (v - ε) v)).toReal * (ε * survival μ v) :=
          mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hε.le (survival_nonneg μ v))
        have hdiv : ((Ψ (Set.Ioc (v - ε) v)).toReal * (ε * survival μ v)) / oracleOpt μ ≤
            ((Ψ (Set.Ioc (v - ε) v)).toReal * (ε * survival μ v)) / (v * survival μ v) :=
          div_le_div_of_nonneg_left hm_pos hv_surv_pos hv_le_opt
        have hs_ne : survival μ v ≠ 0 := right_ne_zero_of_mul hv_surv_pos.ne'
        have heq1 : ((Ψ (Set.Ioc (v - ε) v)).toReal * (ε * survival μ v)) / (v * survival μ v) =
            (ε / v) * (Ψ (Set.Ioc (v - ε) v)).toReal := by
          field_simp [hv_surv_pos.ne', hv0.ne', hs_ne]
        have heq2 : (Ψ (Set.Ioc (v - ε) v)).toReal * (-ε * survival μ v) / oracleOpt μ =
            -(((Ψ (Set.Ioc (v - ε) v)).toReal * (ε * survival μ v)) / oracleOpt μ) := by
          ring
        linarith
      linarith

/-! ### Floor shift, grid discretization, and repaired `thm:mechanismreduction` -/

/-- Lower-floor shift pushing probability mass on $[0, a_0)$ up to $a_0$ via
$x \mapsto \max(x, a_0)$. -/
def liftBelowMech (a₀ : ℝ) (Ψ : Measure ℝ) : Measure ℝ :=
  Measure.map (fun x ↦ max x a₀) Ψ

theorem liftBelowMech_def (a₀ : ℝ) (Ψ : Measure ℝ) :
    liftBelowMech a₀ Ψ = Measure.map (fun x ↦ max x a₀) Ψ := by
  rfl

theorem liftBelowMech_mem_mechSet {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    liftBelowMech a₀ Ψ ∈ mechSet := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hm : Measurable (fun x : ℝ ↦ max x a₀) := (continuous_id.max continuous_const).measurable
  refine ⟨by rw [liftBelowMech_def]; infer_instance, ?_⟩
  rw [liftBelowMech_def, Measure.map_apply hm measurableSet_Iio]
  have hpre : (fun x : ℝ ↦ max x a₀) ⁻¹' Set.Iio 0 = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact le_max_of_le_right ha₀
  rw [hpre, measure_empty]

theorem liftBelowMech_Iio_eq_zero {a₀ : ℝ} {Ψ : Measure ℝ} :
    liftBelowMech a₀ Ψ (Set.Iio a₀) = 0 := by
  have hm : Measurable (fun x : ℝ ↦ max x a₀) := (continuous_id.max continuous_const).measurable
  rw [liftBelowMech_def, Measure.map_apply hm measurableSet_Iio]
  have hpre : (fun x : ℝ ↦ max x a₀) ⁻¹' Set.Iio a₀ = ∅ := by
    ext x; simp [Set.mem_preimage, Set.mem_Iio]
  rw [hpre, measure_empty]

theorem liftBelowMech_Ioi_eq {a₀ b : ℝ} (hab : a₀ ≤ b) (Ψ : Measure ℝ) :
    liftBelowMech a₀ Ψ (Set.Ioi b) = Ψ (Set.Ioi b) := by
  have hm : Measurable (fun x : ℝ ↦ max x a₀) := (continuous_id.max continuous_const).measurable
  rw [liftBelowMech_def, Measure.map_apply hm measurableSet_Ioi]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, lt_max_iff]
  exact ⟨fun h ↦ h.elim id (fun hba ↦ absurd hba hab.not_gt), Or.inl⟩

theorem competitiveRatio_liftBelowMech_ge {α w q a₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (ha₀ : 0 ≤ a₀) (ha₀_le : a₀ ≤ rLower α w q)
    {Ψ μ : Measure ℝ} (hΨ : Ψ ∈ mechSet) (hμ : μ ∈ alphaRegularDistSet α w {q}) :
    competitiveRatio Ψ μ ≤ competitiveRatio (liftBelowMech a₀ Ψ) μ := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hopt_pos : 0 < oracleOpt μ := oracleOpt_pos_of_mem_generalDistSet hμ.1
  obtain ⟨r, _, hopt⟩ := exists_isOptimalReserve_of_mem_generalDistSet hμ.1
  have hmem : (r, survival μ r) ∈ feasibleReservePairSet α w q := by
    rw [feasibleReservePairSet_def]
    exact ⟨hopt.1, ⟨survival_nonneg μ r, survival_le_one μ r⟩, μ, hμ, hopt, rfl⟩
  have hr_ge : rLower α w q ≤ r :=
    ((mem_reducedParamSet_iff).1
      (mem_reducedParamSet_of_mem_feasibleReservePairSet hα0 hα1 hw hq0 hq1 hmem)).1
  have ha₀_r : a₀ ≤ r := ha₀_le.trans hr_ge
  have hmono := monotoneOn_mul_survival_of_isOptimalReserve hα0 hμ.2 hopt hopt_pos
  have hm : Measurable (fun x : ℝ ↦ max x a₀) := (continuous_id.max continuous_const).measurable
  have hmeas_g : Measurable (fun x : ℝ ↦ x * survival μ x) :=
    measurable_id.mul (measurable_survival μ)
  have hΨ_lift : liftBelowMech a₀ Ψ ∈ mechSet := liftBelowMech_mem_mechSet ha₀ hΨ
  have hint_map : Integrable (fun x : ℝ ↦ max x a₀ * survival μ (max x a₀)) Ψ := by
    have h1 := integrable_mul_survival hΨ_lift hμ.1.1 hμ.1.2.1
    rw [liftBelowMech_def,
      integrable_map_measure hmeas_g.aestronglyMeasurable hm.aemeasurable] at h1
    exact h1
  rw [competitiveRatio_def, competitiveRatio_def]
  refine div_le_div_of_nonneg_right ?_ hopt_pos.le
  rw [expectedRevenue_def, expectedRevenue_def, liftBelowMech_def,
    integral_map hm.aemeasurable hmeas_g.aestronglyMeasurable]
  refine integral_mono_ae (integrable_mul_survival hΨ hμ.1.1 hμ.1.2.1) hint_map ?_
  filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with x hx
  rcases le_or_gt x a₀ with hxa | hax
  · rw [max_eq_right hxa]; exact hmono ⟨hx, hxa.trans ha₀_r⟩ ⟨ha₀, ha₀_r⟩ hxa
  · rw [max_eq_left hax.le]

/-- Maximum grid spacing $\Delta(\mathbb{A}) = \max_i (a_{i+1} - a_i)$ of a finite price grid
`a : Fin (n + 2) → ℝ`. -/
def gridMesh {n : ℕ} (a : Fin (n + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ a i.succ - a i.castSucc)

theorem gridMesh_def {n : ℕ} (a : Fin (n + 2) → ℝ) :
    gridMesh a =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ a i.succ - a i.castSucc) := by
  rfl

theorem sub_le_gridMesh {n : ℕ} (a : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    a i.succ - a i.castSucc ≤ gridMesh a := by
  rw [gridMesh_def]
  exact Finset.le_sup' (fun j : Fin (n + 1) ↦ a j.succ - a j.castSucc) (Finset.mem_univ i)

theorem gridMesh_pos {n : ℕ} {a : Fin (n + 2) → ℝ} (ha : StrictMono a) : 0 < gridMesh a :=
  (sub_pos.2 (ha (Fin.castSucc_lt_succ (i := (0 : Fin (n + 1)))))).trans_le (sub_le_gridMesh a 0)

private def seqShift {n : ℕ} (a : Fin (n + 2) → ℝ) : ℕ → Measure ℝ → Measure ℝ
  | 0, Ψ => Ψ
  | k + 1, Ψ =>
    if hk : k < n + 1 then
      shiftMassMech (a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩) (seqShift a k Ψ)
    else seqShift a k Ψ

private lemma seqShift_succ_of_lt {n : ℕ} (a : Fin (n + 2) → ℝ) {k : ℕ} (hk : k < n + 1)
    (Ψ : Measure ℝ) :
    seqShift a (k + 1) Ψ =
      shiftMassMech (a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩)
        (seqShift a k Ψ) := by
  dsimp [seqShift]; split_ifs; rfl

private def stepClamp {n : ℕ} (a : Fin (n + 2) → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x =>
    if hk : k < n + 1 then
      let y := stepClamp a k x
      let u := a ⟨k, by omega⟩
      let v := a ⟨k + 1, by omega⟩
      if u < y ∧ y ≤ v then u else y
    else stepClamp a k x

private lemma stepClamp_succ_of_lt {n : ℕ} (a : Fin (n + 2) → ℝ) {k : ℕ} (hk : k < n + 1)
    (x : ℝ) :
    stepClamp a (k + 1) x =
      if a ⟨k, by omega⟩ < stepClamp a k x ∧ stepClamp a k x ≤ a ⟨k + 1, by omega⟩ then
        a ⟨k, by omega⟩
      else stepClamp a k x := by
  dsimp [stepClamp]; split_ifs <;> rfl

private lemma stepClamp_lt_unchanged {n : ℕ} {a : Fin (n + 2) → ℝ} (ha : StrictMono a)
    {k : ℕ} (hk : k ≤ n + 1) {x : ℝ} (hx : a ⟨k, by omega⟩ < x) :
    ∀ j ≤ k, stepClamp a j x = x := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj_lt : j < k := hj
    have hj1 : j < n + 1 := hj_lt.trans_le hk
    rw [stepClamp_succ_of_lt a hj1, ih hj_lt.le]
    have hle : a ⟨j + 1, by omega⟩ ≤ a ⟨k, by omega⟩ := ha.monotone (Fin.mk_le_mk.2 hj_lt)
    have hnot : ¬(a ⟨j, by omega⟩ < x ∧ x ≤ a ⟨j + 1, by omega⟩) :=
      fun h ↦ (h.2.trans hle).not_gt hx
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private lemma stepClamp_mem_image {n : ℕ} {a : Fin (n + 2) → ℝ} (ha : StrictMono a)
    (k : ℕ) (hk : k ≤ n + 1) {x : ℝ} (hx0 : a 0 ≤ x) (hxk : x ≤ a ⟨k, by omega⟩) :
    ∃ m : Fin (n + 2), m.1 < k + 1 ∧ m.1 ≤ n ∧ stepClamp a k x = a m := by
  induction k with
  | zero => exact ⟨0, Nat.zero_lt_one, Nat.zero_le n, le_antisymm hxk hx0⟩
  | succ k ih =>
    rcases le_or_gt x (a ⟨k, by omega⟩) with hle | hgt
    · obtain ⟨m, hmk, hmn, hm_eq⟩ := ih (by omega) hle
      rw [stepClamp_succ_of_lt a (by omega), hm_eq]
      have hnot : ¬(a ⟨k, by omega⟩ < a m ∧ a m ≤ a ⟨k + 1, by omega⟩) := by
        intro h
        have h1 : a m ≤ a ⟨k, by omega⟩ := ha.monotone (Fin.mk_le_mk.2 (by omega))
        linarith [h.1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact ⟨m, by omega, hmn, rfl⟩
    · have h_eq := stepClamp_lt_unchanged ha (by omega : k ≤ n + 1) hgt k le_rfl
      rw [stepClamp_succ_of_lt a (by omega), h_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgt, hxk⟩ h]
      exact ⟨⟨k, by omega⟩, by simp, by simp; omega, rfl⟩

private lemma seqShift_mem_mechSet {n : ℕ} {a : Fin (n + 2) → ℝ} (ha : StrictMono a)
    (ha0 : 0 ≤ a 0) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) (k : ℕ) :
    seqShift a k Ψ ∈ mechSet := by
  induction k with
  | zero => exact hΨ
  | succ k ih =>
    dsimp [seqShift]
    split_ifs with hk
    · refine shiftMassMech_mem_mechSet ?_ ih
      have hu0 : 0 ≤ a ⟨k, by omega⟩ := ha0.trans (ha.monotone (Fin.zero_le _))
      linarith
    · exact ih

private lemma seqShift_Ioc_eq {n : ℕ} {a : Fin (n + 2) → ℝ} (ha : StrictMono a)
    (Ψ : Measure ℝ) {k : ℕ} (hk : k < n + 1) :
    ∀ j ≤ k, seqShift a j Ψ (Set.Ioc (a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩)) =
      Ψ (Set.Ioc (a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩)) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj_lt : j < k := hj
    have hj1 : j < n + 1 := hj_lt.trans hk
    rw [seqShift_succ_of_lt a hj1, shiftMassMech_def,
      Measure.map_apply (measurable_shiftMassMap _ _) measurableSet_Ioc]
    have heq : (fun x : ℝ ↦ if a ⟨j + 1, by omega⟩ - (a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩) < x ∧
        x ≤ a ⟨j + 1, by omega⟩ then
          a ⟨j + 1, by omega⟩ - (a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩) else x) ⁻¹'
        Set.Ioc (a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩) =
        Set.Ioc (a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩) := by
      have hajk : a ⟨j, by omega⟩ < a ⟨k, by omega⟩ := ha (Fin.mk_lt_mk.2 hj_lt)
      have haj1k : a ⟨j + 1, by omega⟩ ≤ a ⟨k, by omega⟩ := ha.monotone (Fin.mk_le_mk.2 hj_lt)
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc, sub_sub_cancel]
      split_ifs with h
      · exact ⟨fun hmem ↦ absurd hmem.1 hajk.not_gt,
          fun hmem ↦ absurd (h.2.trans haj1k) hmem.1.not_ge⟩
      · rfl
    rw [heq]; exact ih hj_lt.le

private lemma measurable_stepClamp {n : ℕ} (a : Fin (n + 2) → ℝ) (k : ℕ) :
    Measurable (stepClamp a k) := by
  induction k with
  | zero => exact measurable_id
  | succ m ihm =>
    dsimp [stepClamp]; split_ifs
    · exact Measurable.ite (measurableSet_Ioc.preimage ihm) measurable_const ihm
    · exact ihm

private lemma seqShift_eq_map_stepClamp {n : ℕ} (a : Fin (n + 2) → ℝ) (Ψ : Measure ℝ) (k : ℕ) :
    seqShift a k Ψ = Measure.map (stepClamp a k) Ψ := by
  induction k with
  | zero => simp [seqShift, stepClamp]
  | succ k ih =>
    dsimp [seqShift, stepClamp]
    split_ifs with hk
    · rw [ih, shiftMassMech_def,
        Measure.map_map (measurable_shiftMassMap _ _) (measurable_stepClamp a k)]
      congr 1; ext x; simp
    · exact ih

private lemma liftBelow_truncate_compl_null {n : ℕ} {a : Fin (n + 2) → ℝ} (ha : StrictMono a)
    (Ψ : Measure ℝ) :
    liftBelowMech (a 0) (truncateMech (a (Fin.last (n + 1))) Ψ)
      ((Set.Icc (a 0) (a (Fin.last (n + 1))))ᶜ) = 0 := by
  have hsub : (Set.Icc (a 0) (a (Fin.last (n + 1))))ᶜ ⊆
      Set.Iio (a 0) ∪ Set.Ioi (a (Fin.last (n + 1))) := by
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
    exact hx
  refine measure_mono_null hsub (measure_union_null liftBelowMech_Iio_eq_zero ?_)
  rw [liftBelowMech_Ioi_eq (ha.monotone (Fin.zero_le _)), truncateMech_Ioi_eq_zero]

private def discretizeToGrid {n : ℕ} (a : Fin (n + 2) → ℝ) (Ψ : Measure ℝ) : Measure ℝ :=
  seqShift a (n + 1) (liftBelowMech (a 0) (truncateMech (a (Fin.last (n + 1))) Ψ))

private lemma discretizeToGrid_mem_mechSetOn {n : ℕ} {a : Fin (n + 2) → ℝ} (ha : StrictMono a)
    (ha0 : 0 ≤ a 0) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    discretizeToGrid a Ψ ∈ mechSetOn a := by
  let Ψ₂ := liftBelowMech (a 0) (truncateMech (a (Fin.last (n + 1))) Ψ)
  have hΨ₁ : truncateMech (a (Fin.last (n + 1))) Ψ ∈ mechSet :=
    truncateMech_mem_mechSet (ha0.trans (ha.monotone (Fin.zero_le _))) hΨ
  have hΨ₂ : Ψ₂ ∈ mechSet := liftBelowMech_mem_mechSet ha0 hΨ₁
  have hΦ : discretizeToGrid a Ψ ∈ mechSet := seqShift_mem_mechSet ha ha0 hΨ₂ (n + 1)
  have : IsProbabilityMeasure (discretizeToGrid a Ψ) := hΦ.1
  have hsupp₂ := liftBelow_truncate_compl_null ha Ψ
  have hsupp : discretizeToGrid a Ψ ((Finset.image a Finset.univ : Finset ℝ)ᶜ) = 0 := by
    rw [discretizeToGrid, seqShift_eq_map_stepClamp, Measure.map_apply
      (measurable_stepClamp a (n + 1)) (Finset.image a Finset.univ : Finset ℝ).measurableSet.compl]
    refine measure_mono_null (fun x hx ↦ ?_) hsupp₂
    by_contra hx_icc
    rw [Set.mem_compl_iff, not_not] at hx_icc
    obtain ⟨m, _, _, hm_eq⟩ := stepClamp_mem_image ha (n + 1) le_rfl hx_icc.1 hx_icc.2
    refine hx ?_; rw [hm_eq]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [discreteMech_eq_of_support ha hsupp]
  refine discreteMech_mem_mechSetOn (fun _ ↦ ENNReal.toReal_nonneg) ?_
  have hdisj : Pairwise fun i j : Fin (n + 2) ↦ Disjoint ({a i} : Set ℝ) ({a j} : Set ℝ) :=
    fun i j hij ↦ by dsimp only; rw [Set.disjoint_singleton]; exact fun h ↦ hij (ha.injective h)
  have hunion : (Finset.image a Finset.univ : Set ℝ) = ⋃ i : Fin (n + 2), {a i} := by
    ext x; simp [eq_comm]
  have hsum : ∑ i : Fin (n + 2), (discretizeToGrid a Ψ) {a i} =
      discretizeToGrid a Ψ (Finset.image a Finset.univ) := by
    rw [hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype]
  have huniv : discretizeToGrid a Ψ (Finset.image a Finset.univ) = 1 := by
    have h1 := measure_add_measure_compl (μ := discretizeToGrid a Ψ)
      (Finset.image a Finset.univ).measurableSet
    rw [measure_univ, hsupp, add_zero] at h1; exact h1
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), hsum, huniv, ENNReal.toReal_one]

private lemma discretizeToGrid_singleton_last {n : ℕ} {a : Fin (n + 2) → ℝ} (ha : StrictMono a)
    (Ψ : Measure ℝ) :
    discretizeToGrid a Ψ {a (Fin.last (n + 1))} = 0 := by
  rw [discretizeToGrid, seqShift_eq_map_stepClamp,
    Measure.map_apply (measurable_stepClamp a (n + 1)) (measurableSet_singleton _)]
  refine measure_mono_null (fun x hx ↦ ?_) (liftBelow_truncate_compl_null ha Ψ)
  by_contra hx_icc
  rw [Set.mem_compl_iff, not_not] at hx_icc
  obtain ⟨m, _, hmn, hm_eq⟩ := stepClamp_mem_image ha (n + 1) le_rfl hx_icc.1 hx_icc.2
  rw [Set.mem_preimage, Set.mem_singleton_iff, hm_eq] at hx
  have hm_lt : m.1 < (Fin.last (n + 1)).1 := by simpa [Fin.val_last] using Nat.lt_succ_of_le hmn
  exact hm_lt.ne (congrArg Fin.val (ha.injective hx))

private lemma competitiveRatio_discretizeToGrid_ge {α w q : ℝ} {n : ℕ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) {a : Fin (n + 2) → ℝ}
    (ha : StrictMono a) (ha0 : 0 < a 0) (ha0_le : a 0 ≤ rLower α w q)
    (hwa : w ≤ a (Fin.last (n + 1))) {Ψ μ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    (hμ : μ ∈ alphaRegularDistSet α w {q}) :
    competitiveRatio Ψ μ - gridMesh a / a 0 -
        (if (a (Fin.last (n + 1)) : WithTop ℝ) < rUpper α w q then
          1 / (q * (1 + (q⁻¹ - 1) * (a (Fin.last (n + 1)) / w))) else 0) ≤
      competitiveRatio (discretizeToGrid a Ψ) μ := by
  let b := a (Fin.last (n + 1))
  let Ψ₁ := truncateMech b Ψ
  let Ψ₂ := liftBelowMech (a 0) Ψ₁
  have hΨ₁ : Ψ₁ ∈ mechSet := truncateMech_mem_mechSet (hw.trans_le hwa).le hΨ
  have hΨ₂ : Ψ₂ ∈ mechSet := liftBelowMech_mem_mechSet ha0.le hΨ₁
  have hstep1 := competitiveRatio_truncateMech_ge_of_lt hα0 hα1 hw hq0 hq1 hwa hΨ hμ
  have hstep2 := competitiveRatio_liftBelowMech_ge hα0 hα1 hw hq0 hq1 ha0.le ha0_le hΨ₁ hμ
  have hstep3 : ∀ k ≤ n + 1,
      competitiveRatio Ψ₂ μ -
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < k),
          ((a i.succ - a i.castSucc) / a i.succ) *
            (Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ))).toReal ≤
        competitiveRatio (seqShift a k Ψ₂) μ := by
    intro k hk
    induction k with
    | zero => simp [seqShift]
    | succ k ih =>
      have hk1 : k < n + 1 := hk
      let idx : Fin (n + 1) := ⟨k, hk1⟩
      have h_eps : competitiveRatio (seqShift a k Ψ₂) μ -
          ((a idx.succ - a idx.castSucc) / a idx.succ) *
            (seqShift a k Ψ₂ (Set.Ioc (a idx.castSucc) (a idx.succ))).toReal ≤
          competitiveRatio (seqShift a (k + 1) Ψ₂) μ := by
        rw [seqShift_succ_of_lt a hk1]
        have hε_pos : 0 < a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩ :=
          sub_pos.2 (ha (Fin.mk_lt_mk.2 (Nat.lt_succ_self k)))
        have hε_lt : a ⟨k + 1, by omega⟩ - a ⟨k, by omega⟩ < a ⟨k + 1, by omega⟩ := by
          have ha_k : 0 < a ⟨k, by omega⟩ := ha0.trans_le (ha.monotone (Fin.zero_le _))
          linarith
        have hcr := competitiveRatio_shiftMassMech_ge hα0 hα1 hε_pos hε_lt
          (seqShift_mem_mechSet ha ha0.le hΨ₂ k) hμ
        simpa [sub_sub_cancel, idx] using hcr
      have hmeas_eq : seqShift a k Ψ₂ (Set.Ioc (a idx.castSucc) (a idx.succ)) =
          Ψ₂ (Set.Ioc (a idx.castSucc) (a idx.succ)) :=
        seqShift_Ioc_eq ha Ψ₂ hk1 k le_rfl
      rw [hmeas_eq] at h_eps
      have hsplit : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < k) := by simp [idx]
      rw [hsplit, Finset.sum_insert hnotmem]
      linarith [ih (by omega)]
  have hsum_bound :
      ∑ i : Fin (n + 1), ((a i.succ - a i.castSucc) / a i.succ) *
        (Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ))).toReal ≤ gridMesh a / a 0 := by
    have : IsProbabilityMeasure Ψ₂ := hΨ₂.1
    have hterm : ∀ i : Fin (n + 1),
        ((a i.succ - a i.castSucc) / a i.succ) * (Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ))).toReal ≤
          (gridMesh a / a 0) * (Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ))).toReal := fun i ↦ by
      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      have ha_succ : a 0 < a i.succ := ha (Fin.pos_iff_ne_zero.2 (Fin.succ_ne_zero i))
      exact div_le_div₀ (gridMesh_pos ha).le (sub_le_gridMesh a i) ha0 ha_succ.le
    have hdisj : Pairwise fun i j : Fin (n + 1) ↦
        Disjoint (Set.Ioc (a i.castSucc) (a i.succ)) (Set.Ioc (a j.castSucc) (a j.succ)) := by
      intro i j hij; rw [Set.disjoint_left]; intro x hi hj
      rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
      · have := ha.monotone (Fin.succ_le_castSucc_iff.2 hij_lt); linarith [hi.2, hj.1]
      · have := ha.monotone (Fin.succ_le_castSucc_iff.2 hji_lt); linarith [hj.2, hi.1]
    have hsum_enn : ∑ i : Fin (n + 1), Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ)) =
        Ψ₂ (⋃ i : Fin (n + 1), Set.Ioc (a i.castSucc) (a i.succ)) := by
      rw [measure_iUnion hdisj (fun _ ↦ measurableSet_Ioc), tsum_fintype]
    have hsum_m : ∑ i : Fin (n + 1), (Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ))).toReal ≤ 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Ψ₂ _), hsum_enn, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    calc
      ∑ i : Fin (n + 1), ((a i.succ - a i.castSucc) / a i.succ) *
          (Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ))).toReal
        ≤ ∑ i : Fin (n + 1), (gridMesh a / a 0) *
            (Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ))).toReal := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (gridMesh a / a 0) *
            ∑ i : Fin (n + 1), (Ψ₂ (Set.Ioc (a i.castSucc) (a i.succ))).toReal := by
          rw [← Finset.mul_sum]
      _ ≤ (gridMesh a / a 0) * 1 :=
          mul_le_mul_of_nonneg_left hsum_m (div_nonneg (gridMesh_pos ha).le ha0.le)
      _ = gridMesh a / a 0 := mul_one _
  have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  have hstep3' := hstep3 (n + 1) le_rfl
  rw [hfilt] at hstep3'
  change _ ≤ competitiveRatio (discretizeToGrid a Ψ) μ at hstep3'
  linarith

/-- Repaired mechanism discretization reduction (`thm:mechanismreduction`): for any mechanism
$\Psi \in \mathcal{P}$, $q \in (0, 1)$, and strictly increasing price grid $a : \mathrm{Fin}\ (n+2)
\to \mathbb{R}$ with $0 < a_0 \le \underline{r}_\alpha(w, q)$ and $w \le a_{n+1}$, there exists
$\Psi_{\mathbb{A}} \in \mathcal{P}_{\mathbb{A}}$ satisfying
$$\inf_{\mu \in \mathcal{F}_\alpha(w, \{q\})} R(\Psi, \mu) - \frac{\Delta(\mathbb{A})}{a_0} -
\frac{1}{q(1 + (q^{-1} - 1)(a_{n+1} / w))} \mathbf{1}\{a_{n+1} < \overline{r}_\alpha(w, q)\}
\le \inf_{\mu \in \mathcal{F}_\alpha(w, \{q\})} R(\Psi_{\mathbb{A}}, \mu).$$ -/
theorem exists_discreteMech_worstCaseRatio_ge {α w q : ℝ} {n : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) {a : Fin (n + 2) → ℝ} (ha : StrictMono a)
    (ha0 : 0 < a 0) (ha0_le : a 0 ≤ rLower α w q) (hwa : w ≤ a (Fin.last (n + 1)))
    {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    ∃ Ψ_A ∈ mechSetOn a,
      worstCaseRatio Ψ (alphaRegularDistSet α w {q}) - gridMesh a / a 0 -
          (if (a (Fin.last (n + 1)) : WithTop ℝ) < rUpper α w q then
            1 / (q * (1 + (q⁻¹ - 1) * (a (Fin.last (n + 1)) / w))) else 0) ≤
        worstCaseRatio Ψ_A (alphaRegularDistSet α w {q}) := by
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ (ha0.le).trans (ha.monotone (Fin.zero_le i))
  refine ⟨discretizeToGrid a Ψ, discretizeToGrid_mem_mechSetOn ha ha0.le hΨ, ?_⟩
  have hΨ_A : discretizeToGrid a Ψ ∈ mechSet :=
    mechSetOn_subset_mechSet ha_nonneg (discretizeToGrid_mem_mechSetOn ha ha0.le hΨ)
  have hne : (alphaRegularDistSet α w {q}).Nonempty :=
    (reducedDistSet_nonempty hw hq0 hq1).mono
      (reducedDistSet_subset_alphaRegularDistSet hα1 hw hq0 hq1)
  rw [le_worstCaseRatio_iff hΨ_A hne]
  intro μ hμ
  have hwc := worstCaseRatio_le hΨ hμ
  linarith [competitiveRatio_discretizeToGrid_ge hα0 hα1 hw hq0 hq1 ha ha0 ha0_le hwa hΨ hμ]

/-! ### Interval uncertainty reduction (`thm:LB_1D_uncertainty_1`) and
`thm:mechanismreduction_uncertainty_1` -/

/-- Repaired one-parameter extremal family $\mathcal{S}_{\alpha, w, q_l, q_h}$ for interval
uncertainty $I = [q_l, q_h]$, using $F_{\alpha, r, w, q_l}$ on $[\underline{r}_\alpha(w, q_l), w)$
and $F_{\alpha, r, w, q_h}$ on $[w, \overline{r}_\alpha(w, q_h)]$. -/
def reducedDistSetInterval (α w ql qh : ℝ) : Set (Measure ℝ) :=
  ((fun r ↦ worstCaseDistF α r w ql) '' {r : ℝ | rLower α w ql ≤ r ∧ r < w}) ∪
    ((fun r ↦ worstCaseDistF α r w qh) ''
      {r : ℝ | w ≤ r ∧ (r : WithTop ℝ) ≤ rUpper α w qh})

theorem reducedDistSetInterval_def (α w ql qh : ℝ) :
    reducedDistSetInterval α w ql qh =
      ((fun r ↦ worstCaseDistF α r w ql) '' {r : ℝ | rLower α w ql ≤ r ∧ r < w}) ∪
        ((fun r ↦ worstCaseDistF α r w qh) ''
          {r : ℝ | w ≤ r ∧ (r : WithTop ℝ) ≤ rUpper α w qh}) := by
  rfl

theorem reducedDistSetInterval_nonempty {α w ql qh : ℝ} (hw : 0 < w) (hql0 : 0 < ql)
    (hql1 : ql < 1) :
    (reducedDistSetInterval α w ql qh).Nonempty :=
  ⟨worstCaseDistF α (rLower α w ql) w ql,
    Or.inl ⟨rLower α w ql, ⟨le_rfl, rLower_lt_w hw hql0 hql1⟩, rfl⟩⟩

theorem reducedDistSetInterval_subset_alphaRegularDistSet {α w ql qh : ℝ} (hα1 : α ≤ 1)
    (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1) :
    reducedDistSetInterval α w ql qh ⊆ alphaRegularDistSet α w (Set.Icc ql qh) := by
  rw [reducedDistSetInterval_def]
  rintro μ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
  · have hmem := worstCaseDistF_mem_alphaRegularDistSet hα1 hw hql0 (hqlh.trans_lt hqh1)
      ((mem_reducedParamSet_iff).2 ⟨hr.1, Or.inl hr.2⟩)
    refine ⟨⟨hmem.1.1, hmem.1.2.1, hmem.1.2.2.1, ?_⟩, hmem.2⟩
    rw [show survival (worstCaseDistF α r w ql) w = ql from hmem.1.2.2.2]
    exact Set.left_mem_Icc.2 hqlh
  · have hmem := worstCaseDistF_mem_alphaRegularDistSet hα1 hw (hql0.trans_le hqlh) hqh1
      ((mem_reducedParamSet_iff).2 ⟨(rLower_lt_w hw (hql0.trans_le hqlh) hqh1).le.trans hr.1,
        Or.inr hr.2⟩)
    refine ⟨⟨hmem.1.1, hmem.1.2.1, hmem.1.2.2.1, ?_⟩, hmem.2⟩
    rw [show survival (worstCaseDistF α r w qh) w = qh from hmem.1.2.2.2]
    exact Set.right_mem_Icc.2 hqlh

private lemma rLower_antitoneOn_q {α w q₁ q₂ : ℝ} (hα1 : α ≤ 1) (hw : 0 < w) (hq₁ : 0 < q₁)
    (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    rLower α w q₁ ≤ rLower α w q₂ := by
  rw [rLower_def, rLower_def]
  refine div_le_div_of_nonneg_left hw.le ?_ ?_
  · linarith [gammaAlphaInv_nonneg hα1 (hq₁.trans_le hq₁₂) hq₂]
  · linarith [(gammaAlphaInv_le_iff α (hq₁.trans_le hq₁₂) hq₁).2 hq₁₂]

private lemma rUpper_monotoneOn_q {α w q₁ q₂ : ℝ} (hα0 : 0 ≤ α) (hw : 0 < w) (hq₁ : 0 < q₁)
    (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ < 1) :
    rUpper α w q₁ ≤ rUpper α w q₂ := by
  rcases eq_or_lt_of_le hα0 with rfl | hα
  · simp
  · rw [rUpper_of_pos hα, rUpper_of_pos hα, WithTop.coe_le_coe]
    have hinv2 : 0 < gammaAlphaInv α q₂ := gammaAlphaInv_pos (hq₁.trans_le hq₁₂) hq₂
    refine div_le_div_of_nonneg_left hw.le (mul_pos hα hinv2) ?_
    exact mul_le_mul_of_nonneg_left ((gammaAlphaInv_le_iff α (hq₁.trans_le hq₁₂) hq₁).2 hq₁₂) hα.le

/-- Pointwise worst-case ratio reduction under interval uncertainty (`thm:LB_1D_uncertainty_1`).
-/
theorem worstCaseRatio_alphaRegularDistSet_Icc_eq_reduced {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w ql qh : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql)
    (hqlh : ql ≤ qh) (hqh1 : qh < 1) :
    worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) =
      worstCaseRatio Ψ (reducedDistSetInterval α w ql qh) := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hne := reducedDistSetInterval_nonempty (α := α) (qh := qh) hw hql0 (hqlh.trans_lt hqh1)
  have hsub := reducedDistSetInterval_subset_alphaRegularDistSet hα1 hw hql0 hqlh hqh1
  refine le_antisymm (worstCaseRatio_antitone hΨ hne hsub) ?_
  refine (le_worstCaseRatio_iff hΨ (hne.mono hsub)).2 fun μ hμ ↦ ?_
  set q : ℝ := survival μ w
  have hqIcc : q ∈ Set.Icc ql qh := hμ.1.2.2.2
  have hq0 : 0 < q := hql0.trans_le hqIcc.1
  have hq1 : q < 1 := hqIcc.2.trans_lt hqh1
  have hμq : μ ∈ alphaRegularDistSet α w {q} :=
    ⟨⟨hμ.1.1, hμ.1.2.1, hμ.1.2.2.1, rfl⟩, hμ.2⟩
  have hwc_q : worstCaseRatio Ψ (reducedDistSet α w q) ≤ competitiveRatio Ψ μ := by
    rw [← worstCaseRatio_alphaRegularDistSet_eq_reduced hΨ hα0 hα1 hw hq0 hq1]
    exact worstCaseRatio_le hΨ hμq
  suffices hred : worstCaseRatio Ψ (reducedDistSetInterval α w ql qh) ≤
      worstCaseRatio Ψ (reducedDistSet α w q) from hred.trans hwc_q
  rw [le_worstCaseRatio_iff hΨ (reducedDistSet_nonempty hw hq0 hq1), reducedDistSet_def]
  rintro _ ⟨r, hr, rfl⟩
  rw [mem_reducedParamSet_iff] at hr
  rcases lt_or_ge r w with hrw | hwr
  · have hr_lo : rLower α w ql ≤ r :=
      (rLower_antitoneOn_q hα1 hw hql0 hqIcc.1 hq1.le).trans hr.1
    refine (worstCaseRatio_le hΨ (Or.inl ⟨r, ⟨hr_lo, hrw⟩, rfl⟩)).trans ?_
    rw [competitiveRatio_worstCaseDistF_lt hΨ hα0 hα1 hw hql0 (hqlh.trans_lt hqh1) hr_lo hrw,
      competitiveRatio_worstCaseDistF_lt hΨ hα0 hα1 hw hq0 hq1 hr.1 hrw]
    have hr0 : 0 < r := (rLower_pos hα1 hw hq0 hq1.le).trans_le hr.1
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (one_div_nonneg.2 hr0.le)
    have hint_f (q' : ℝ) (hq'0 : 0 < q') (hq'1 : q' < 1) (hr_lo' : rLower α w q' ≤ r) :
        Integrable (fun u ↦ u * condSurvivalH α u r 1 w q') (Ψ.restrict (Set.Icc r w)) := by
      have hd := worstCaseDistF_mem_alphaRegularDistSet hα1 hw hq'0 hq'1
        ((mem_reducedParamSet_iff).2 ⟨hr_lo', Or.inl hrw⟩)
      refine (integrable_mul_survival hΨ hd.1.1 hd.1.2.1).integrableOn.congr_fun
        (fun u hu ↦ ?_) measurableSet_Icc
      dsimp only
      rcases eq_or_lt_of_le hu.1 with rfl | hru
      · rw [survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hrw hq'0 hq'1.le le_rfl,
          condSurvivalH_self]
      · rw [survival_worstCaseDistF_of_lt_mid hα1 hr0.le hrw hq'0 hq'1.le hru hu.2]
    refine setIntegral_mono_on (hint_f ql hql0 (hqlh.trans_lt hqh1) hr_lo)
      (hint_f q hq0 hq1 hr.1) measurableSet_Icc fun u hu ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (condSurvivalH_mono_qw' hα1 hrw zero_lt_one hql0 hqIcc.1 hq1.le hu.1) (hr0.le.trans hu.1)
  · have hru_q : (r : WithTop ℝ) ≤ rUpper α w q := hr.2.resolve_left (not_lt.2 hwr)
    have hru_h : (r : WithTop ℝ) ≤ rUpper α w qh :=
      hru_q.trans (rUpper_monotoneOn_q hα0 hw hq0 hqIcc.2 hqh1)
    refine (worstCaseRatio_le hΨ (Or.inr ⟨r, ⟨hwr, hru_h⟩, rfl⟩)).trans ?_
    rw [competitiveRatio_worstCaseDistF_ge hΨ hα0 hα1 hw (hql0.trans_le hqlh) hqh1 hwr hru_h,
      competitiveRatio_worstCaseDistF_ge hΨ hα0 hα1 hw hq0 hq1 hwr hru_q]
    have hr0 : 0 < r := hw.trans_le hwr
    rw [one_div_mul_eq_div, one_div_mul_eq_div, ← integral_div, ← integral_div]
    have hint_g (q' : ℝ) (hq'0 : 0 < q') (hq'1 : q' < 1)
        (hru' : (r : WithTop ℝ) ≤ rUpper α w q') :
        Integrable (fun u ↦ u * condSurvivalH α u 0 1 w q' / (r * condSurvivalH α r 0 1 w q'))
          (Ψ.restrict (Set.Icc 0 r)) := by
      have hd := worstCaseDistF_mem_alphaRegularDistSet hα1 hw hq'0 hq'1
        ((mem_reducedParamSet_iff).2 ⟨(rLower_lt_w hw hq'0 hq'1).le.trans hwr, Or.inr hru'⟩)
      refine ((integrable_mul_survival hΨ hd.1.1 hd.1.2.1).div_const
        (r * condSurvivalH α r 0 1 w q')).integrableOn.congr_fun
        (fun u hu ↦ ?_) measurableSet_Icc
      dsimp only
      rw [survival_worstCaseDistF_of_ge_le hα1 hw hwr hq'0 hq'1.le hu.2]
    refine setIntegral_mono_on (hint_g qh (hql0.trans_le hqlh) hqh1 hru_h)
      (hint_g q hq0 hq1 hru_q) measurableSet_Icc fun u hu ↦ ?_
    have hs0 : 0 ≤ u / r := div_nonneg hu.1 hr0.le
    have hy_h : 0 ≤ gammaAlphaInv α qh * (r / w) :=
      mul_nonneg (gammaAlphaInv_nonneg hα1 (hql0.trans_le hqlh) hqh1.le) (div_nonneg hr0.le hw.le)
    have hy_q : 0 ≤ gammaAlphaInv α q * (r / w) :=
      mul_nonneg (gammaAlphaInv_nonneg hα1 hq0 hq1.le) (div_nonneg hr0.le hw.le)
    have hy_le : gammaAlphaInv α qh * (r / w) ≤ gammaAlphaInv α q * (r / w) :=
      mul_le_mul_of_nonneg_right ((gammaAlphaInv_le_iff α (hql0.trans_le hqlh) hq0).2 hqIcc.2)
        (div_nonneg hr0.le hw.le)
    have hmono := monotoneOn_gammaAlpha_mul_div_gammaAlpha hα1 hs0 ((div_le_one hr0).2 hu.2)
      hy_h hy_q hy_le
    dsimp only at hmono
    rw [condSurvivalH_zero_one_eq (hql0.trans_le hqlh) hu.1,
      condSurvivalH_zero_one_eq (hql0.trans_le hqlh) hr0.le,
      condSurvivalH_zero_one_eq hq0 hu.1, condSurvivalH_zero_one_eq hq0 hr0.le]
    have harg (q' : ℝ) :
        (u / r) * (gammaAlphaInv α q' * (r / w)) = gammaAlphaInv α q' * (u / w) := by
      field_simp [hr0.ne']
    rw [harg qh, harg q] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hs0
    have hrewrite (q' : ℝ) :
        (u / r) * (gammaAlpha α (gammaAlphaInv α q' * (u / w)) /
          gammaAlpha α (gammaAlphaInv α q' * (r / w))) =
        u * gammaAlpha α (gammaAlphaInv α q' * (u / w)) /
          (r * gammaAlpha α (gammaAlphaInv α q' * (r / w))) := by ring
    rwa [hrewrite qh, hrewrite q] at hmul

/-- Interval uncertainty reduction (`thm:LB_1D_uncertainty_1`): for any $\alpha \in [0, 1]$,
$w > 0$, $0 < q_l \le q_h < 1$, and mechanism subclass $\mathcal{P}' \subseteq \mathcal{P}$,
$$\mathcal{R}(\mathcal{P}', \mathcal{F}_\alpha(w, [q_l, q_h])) =
\mathcal{R}(\mathcal{P}', \mathcal{S}_{\alpha, w, q_l, q_h}).$$ -/
theorem maximinRatio_alphaRegularDistSet_Icc_eq_reduced {α w ql qh : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {P' : Set (Measure ℝ)} (hP' : P' ⊆ mechSet) :
    maximinRatio P' (alphaRegularDistSet α w (Set.Icc ql qh)) =
      maximinRatio P' (reducedDistSetInterval α w ql qh) := by
  rw [maximinRatio_def, maximinRatio_def]
  congr 1
  exact Set.image_congr fun Ψ hΨ ↦
    worstCaseRatio_alphaRegularDistSet_Icc_eq_reduced (hP' hΨ) hα0 hα1 hw hql0 hqlh hqh1

/-- Repaired epigraph integral characterization under interval uncertainty
(`thm:LB_1D_uncertainty_1`, repairing the lower integration limit $0$ and $(1, q_h)$). -/
theorem le_worstCaseRatio_reducedDistSetInterval_iff {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w ql qh c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql)
    (hqlh : ql ≤ qh) (hqh1 : qh < 1) :
    c ≤ worstCaseRatio Ψ (reducedDistSetInterval α w ql qh) ↔
      (∀ r, rLower α w ql ≤ r → r < w →
        c ≤ (1 / r) * (∫ u in Set.Ico 0 r, u ∂Ψ +
          ∫ u in Set.Icc r w, u * condSurvivalH α u r 1 w ql ∂Ψ)) ∧
      (∀ r, w ≤ r → (r : WithTop ℝ) ≤ rUpper α w qh →
        c ≤ (1 / (r * condSurvivalH α r 0 1 w qh)) *
          ∫ u in Set.Icc 0 r, u * condSurvivalH α u 0 1 w qh ∂Ψ) := by
  have hne := reducedDistSetInterval_nonempty (α := α) (qh := qh) hw hql0 (hqlh.trans_lt hqh1)
  rw [le_worstCaseRatio_iff hΨ hne, reducedDistSetInterval_def]
  constructor
  · intro h
    refine ⟨fun r hrl hrw ↦ ?_, fun r hwr hru ↦ ?_⟩
    · rw [← competitiveRatio_worstCaseDistF_lt hΨ hα0 hα1 hw hql0 (hqlh.trans_lt hqh1) hrl hrw]
      exact h _ (Or.inl ⟨r, ⟨hrl, hrw⟩, rfl⟩)
    · rw [← competitiveRatio_worstCaseDistF_ge hΨ hα0 hα1 hw (hql0.trans_le hqlh) hqh1 hwr hru]
      exact h _ (Or.inr ⟨r, ⟨hwr, hru⟩, rfl⟩)
  · rintro ⟨hlt, hge⟩ _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · rw [competitiveRatio_worstCaseDistF_lt hΨ hα0 hα1 hw hql0 (hqlh.trans_lt hqh1) hr.1 hr.2]
      exact hlt r hr.1 hr.2
    · rw [competitiveRatio_worstCaseDistF_ge hΨ hα0 hα1 hw (hql0.trans_le hqlh) hqh1 hr.1 hr.2]
      exact hge r hr.1 hr.2

/-- Discretization witness with zero mass at the upper endpoint $a_{n+1}$, used in the
factor-revealing LP approximation proof (`thm:LB_LP_robust`). -/
theorem exists_discrete_weights_worstCaseRatio_Icc_ge {α w ql qh : ℝ} {n : ℕ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (n + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0) (ha0_le : a 0 ≤ rLower α w ql)
    (hwa : w ≤ a (Fin.last (n + 1))) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    ∃ p : Fin (n + 2) → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ p (Fin.last (n + 1)) = 0 ∧
      worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) - gridMesh a / a 0 -
          (if (a (Fin.last (n + 1)) : WithTop ℝ) < rUpper α w qh then
            1 / (qh * (1 + (qh⁻¹ - 1) * (a (Fin.last (n + 1)) / w))) else 0) ≤
        worstCaseRatio (discreteMech a p) (alphaRegularDistSet α w (Set.Icc ql qh)) := by
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ (ha0.le).trans (ha.monotone (Fin.zero_le i))
  have hmemOn := discretizeToGrid_mem_mechSetOn ha ha0.le hΨ
  obtain ⟨p, hp0, hp1, hp_eq⟩ := (mem_mechSetOn_iff a).1 hmemOn
  refine ⟨p, hp0, hp1, ?_, ?_⟩
  · have hlast := discretizeToGrid_singleton_last ha Ψ
    rw [hp_eq, discreteMech_def, finset_sum_measure_apply _ _ (measurableSet_singleton _)] at hlast
    simp only [smul_apply, smul_eq_mul] at hlast
    have hterm : ENNReal.ofReal (p (Fin.last (n + 1))) *
        Measure.dirac (a (Fin.last (n + 1))) {a (Fin.last (n + 1))} = 0 :=
      le_antisymm ((Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_univ (Fin.last (n + 1)))).trans_eq hlast) bot_le
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
      Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hterm
    exact le_antisymm hterm (hp0 _)
  · rw [← hp_eq]
    have hΨ_A : discretizeToGrid a Ψ ∈ mechSet := mechSetOn_subset_mechSet ha_nonneg hmemOn
    have hne : (alphaRegularDistSet α w (Set.Icc ql qh)).Nonempty :=
      (reducedDistSetInterval_nonempty (α := α) (qh := qh) hw hql0 (hqlh.trans_lt hqh1)).mono
        (reducedDistSetInterval_subset_alphaRegularDistSet hα1 hw hql0 hqlh hqh1)
    rw [le_worstCaseRatio_iff hΨ_A hne]
    intro μ hμ
    set q : ℝ := survival μ w
    have hqIcc : q ∈ Set.Icc ql qh := hμ.1.2.2.2
    have hq0 : 0 < q := hql0.trans_le hqIcc.1
    have hq1 : q < 1 := hqIcc.2.trans_lt hqh1
    have hμq : μ ∈ alphaRegularDistSet α w {q} := ⟨⟨hμ.1.1, hμ.1.2.1, hμ.1.2.2.1, rfl⟩, hμ.2⟩
    have ha0_q : a 0 ≤ rLower α w q :=
      ha0_le.trans (rLower_antitoneOn_q hα1 hw hql0 hqIcc.1 hq1.le)
    have hcr := competitiveRatio_discretizeToGrid_ge hα0 hα1 hw hq0 hq1 ha ha0 ha0_q hwa hΨ hμq
    have hwc := worstCaseRatio_le hΨ hμ
    set b : ℝ := a (Fin.last (n + 1))
    have hb_pos : 0 < b := hw.trans_le hwa
    have hqh0 : 0 < qh := hql0.trans_le hqlh
    have hpen_le :
        (if (b : WithTop ℝ) < rUpper α w q then
          1 / (q * (1 + (q⁻¹ - 1) * (b / w))) else 0) ≤
        (if (b : WithTop ℝ) < rUpper α w qh then
          1 / (qh * (1 + (qh⁻¹ - 1) * (b / w))) else 0) := by
      have hqh_inv : 0 ≤ (qh⁻¹ - 1) * (b / w) :=
        mul_nonneg (sub_nonneg.2 ((one_le_inv₀ hqh0).2 hqh1.le)) (div_nonneg hb_pos.le hw.le)
      split_ifs with hbq hbh hbh
      · have hden_h : 0 < qh * (1 + (qh⁻¹ - 1) * (b / w)) := by positivity
        refine one_div_le_one_div_of_le hden_h ?_
        have heq_q : q * (1 + (q⁻¹ - 1) * (b / w)) = q + (1 - q) * (b / w) := by
          field_simp [hq0.ne', hw.ne']
        have heq_h : qh * (1 + (qh⁻¹ - 1) * (b / w)) = qh + (1 - qh) * (b / w) := by
          field_simp [hqh0.ne', hw.ne']
        rw [heq_q, heq_h]
        have hbw : 1 ≤ b / w := (one_le_div hw).2 hwa
        nlinarith [hqIcc.2]
      · exact absurd (hbq.trans_le (rUpper_monotoneOn_q hα0 hw hq0 hqIcc.2 hqh1)) hbh
      · positivity
      · exact le_rfl
    linarith

/-- Mechanism discretization reduction under interval uncertainty
(`thm:mechanismreduction_uncertainty_1`, `Main_MS_paper_R1.tex:4283--4289`), strictly
generalizing $a_0 = \underline{r}_\alpha(w, q_l)$ to $0 < a_0 \le \underline{r}_\alpha(w, q_l)$
and including the $a_N / w$ scaling in the truncation term. -/
theorem exists_discreteMech_worstCaseRatio_Icc_ge {α w ql qh : ℝ} {n : ℕ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (n + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0) (ha0_le : a 0 ≤ rLower α w ql)
    (hwa : w ≤ a (Fin.last (n + 1))) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    ∃ Ψ_A ∈ mechSetOn a,
      worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) - gridMesh a / a 0 -
          (if (a (Fin.last (n + 1)) : WithTop ℝ) < rUpper α w qh then
            1 / (qh * (1 + (qh⁻¹ - 1) * (a (Fin.last (n + 1)) / w))) else 0) ≤
        worstCaseRatio Ψ_A (alphaRegularDistSet α w (Set.Icc ql qh)) := by
  obtain ⟨p, hp0, hp1, _, hbound⟩ :=
    exists_discrete_weights_worstCaseRatio_Icc_ge hα0 hα1 hw hql0 hqlh hqh1 ha ha0 ha0_le hwa hΨ
  exact ⟨discreteMech a p, discreteMech_mem_mechSetOn hp0 hp1, hbound⟩

end Papers.arxiv_2103_05611
