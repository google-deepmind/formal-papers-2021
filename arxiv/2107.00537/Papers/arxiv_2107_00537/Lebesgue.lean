module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.Compact

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Basic

/-!
# Measure-Theoretic Uplift Curves and Riemann-to-Lebesgue Transformation

This module formalizes, under standard Lean axioms, the measure-theoretic definitions of the
transferred uplift distribution, the normalized uplift curve $\mathrm{V_N}$, the Area Under the
Normalized Uplift Curve ($\mathrm{AUNUC}$), their feature-indexed variants
$\mathrm{V_N^{\mathcal{X}}}$ and $\mathrm{AUNUC^{\mathcal{X}}}$, and the Riemann-to-Lebesgue
transformation on closed rank sets.

## Main declarations

* `Papers.arxiv_2107_00537.transferredMeasure`: pushforward law $\widehat{u}_{\#}\mathbb{P}$.
* `Papers.arxiv_2107_00537.upliftThresholdEReal`,
  `Papers.arxiv_2107_00537.upliftThreshold`: extended-real and real quantile thresholds
  $\xi(r) = \inf\{\xi \in \mathbb{R} : \mathbb{P}(\widehat{u}(x) \ge \xi) \le r\}$.
* `Papers.arxiv_2107_00537.normUpliftCurve`, `Papers.arxiv_2107_00537.aunuc`: normalized uplift
  curve $\mathrm{V_N}(r)$ and cumulative integral $\mathrm{AUNUC}(p)$.
* `Papers.arxiv_2107_00537.tailRank`, `Papers.arxiv_2107_00537.normUpliftCurveX`,
  `Papers.arxiv_2107_00537.aunucX`: feature-indexed rank $R(x)$ and variants
  $\mathrm{V_N^{\mathcal{X}}}(x)$, $\mathrm{AUNUC^{\mathcal{X}}}(x)$.
* `Papers.arxiv_2107_00537.IsGrowingMeasureFamily`,
  `Papers.arxiv_2107_00537.minRank`, `Papers.arxiv_2107_00537.nextRank`,
  `Papers.arxiv_2107_00537.map_minRank_eq_map_nextRank`,
  `Papers.arxiv_2107_00537.setIntegral_nextRank_eq_integral_minRank`: Riemann-to-Lebesgue
  pushforward measure identity and integral transformation.

## Source correspondence

* Section 4.4 (`main.tex` lines 687–746): Definitions 2–3 (`transferredMeasure`,
  `upliftThresholdEReal`, `upliftThreshold`, `normUpliftCurve`, `aunuc`).
* Section 6.3 (`section_unbalanced_dataset.tex` lines 52–63): `tailRank`, `normUpliftCurveX`,
  `aunucX`.
* Appendix A.1 (`appendix_lebesgue.tex` lines 10–221): `IsGrowingMeasureFamily`, `minRank`,
  `nextRank`, Theorem A.1 (`OX_eq_minRank_le`), Theorem A.2
  (`setIntegral_nextRank_eq_integral_minRank`), singleton-atom remark
  (`measureReal_minRank_eq_pos_iff`), and Section A.1.3 gap linear interpolation.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2107_00537

/-! ### 1. Core Measure-Theoretic Uplift Definitions -/

section CoreDefinitions

variable {X : Type*} [MeasurableSpace X]

/-- Pushforward (`transferred`) measure $\widehat{u}_{\#}\mathbb{P}$ of a feature measure $\mu$
along an uplift model $\widehat{u} : X \to \mathbb{R}$. -/
noncomputable def transferredMeasure (μ : Measure X) (uHat : X → ℝ) : Measure ℝ :=
  Measure.map uHat μ

theorem transferredMeasure_def (μ : Measure X) (uHat : X → ℝ) :
    transferredMeasure μ uHat = Measure.map uHat μ := rfl

@[simp, grind =]
theorem transferredMeasure_apply {μ : Measure X} {uHat : X → ℝ} (hu : Measurable uHat)
    {A : Set ℝ} (hA : MeasurableSet A) :
    transferredMeasure μ uHat A = μ (uHat ⁻¹' A) :=
  Measure.map_apply hu hA

/-- Evaluation of `transferredMeasure` on measurable sets for an a.e.-measurable uplift model. -/
theorem transferredMeasure_apply_of_aemeasurable {μ : Measure X} {uHat : X → ℝ}
    (hu : AEMeasurable uHat μ) {A : Set ℝ} (hA : MeasurableSet A) :
    transferredMeasure μ uHat A = μ (uHat ⁻¹' A) :=
  Measure.map_apply_of_aemeasurable hu hA

@[simp, grind =]
theorem transferredMeasure_real_apply {μ : Measure X} {uHat : X → ℝ} (hu : Measurable uHat)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (transferredMeasure μ uHat).real A = μ.real (uHat ⁻¹' A) :=
  map_measureReal_apply hu hA

/-- Real-measure evaluation of `transferredMeasure` for an a.e.-measurable uplift model. -/
theorem transferredMeasure_real_apply_of_aemeasurable {μ : Measure X} {uHat : X → ℝ}
    (hu : AEMeasurable uHat μ) {A : Set ℝ} (hA : MeasurableSet A) :
    (transferredMeasure μ uHat).real A = μ.real (uHat ⁻¹' A) :=
  map_measureReal_apply_of_aemeasurable hu hA

/-- The transferred measure of a probability measure along an a.e.-measurable uplift model is a
probability measure. -/
theorem isProbabilityMeasure_transferredMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hu : AEMeasurable uHat μ) :
    IsProbabilityMeasure (transferredMeasure μ uHat) :=
  (Measure.isProbabilityMeasure_map_iff hu).mpr ‹_›

/-- Extended-real quantile threshold
$\xi(r) = \inf\{\xi \in \mathbb{R} : \mathbb{P}(\widehat{u}(x) \ge \xi) \le r\}$, taking value
$\bot = -\infty$ at $r = 1$ on probability spaces. -/
noncomputable def upliftThresholdEReal (μ : Measure X) (uHat : X → ℝ) (r : ℝ) : EReal :=
  sInf {(ξ : EReal) | ∃ u : ℝ, ξ = u ∧ μ.real {x | u ≤ uHat x} ≤ r}

theorem upliftThresholdEReal_def (μ : Measure X) (uHat : X → ℝ) (r : ℝ) :
    upliftThresholdEReal μ uHat r =
      sInf {(ξ : EReal) | ∃ u : ℝ, ξ = u ∧ μ.real {x | u ≤ uHat x} ≤ r} := rfl

/-- Real-valued quantile threshold
$\xi(r) = \inf\{\xi \in \mathbb{R} : \mathbb{P}(\widehat{u}(x) \ge \xi) \le r\}$. -/
noncomputable def upliftThreshold (μ : Measure X) (uHat : X → ℝ) (r : ℝ) : ℝ :=
  sInf {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r}

theorem upliftThreshold_def (μ : Measure X) (uHat : X → ℝ) (r : ℝ) :
    upliftThreshold μ uHat r = sInf {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r} := rfl

/-- Equivalent expression of upper-tail feature probabilities via the transferred measure on
$[\xi, +\infty)$. -/
theorem measureReal_ge_eq_transferredMeasure_Ici (μ : Measure X) {uHat : X → ℝ}
    (hu : Measurable uHat) (ξ : ℝ) :
    μ.real {x | ξ ≤ uHat x} = (transferredMeasure μ uHat).real (Set.Ici ξ) :=
  (transferredMeasure_real_apply hu measurableSet_Ici).symm

/-- Equivalence between feature-space and transferred-measure real quantile thresholds. -/
theorem upliftThreshold_eq_sInf_transferredMeasure (μ : Measure X) {uHat : X → ℝ}
    (hu : Measurable uHat) (r : ℝ) :
    upliftThreshold μ uHat r =
      sInf {ξ : ℝ | (transferredMeasure μ uHat).real (Set.Ici ξ) ≤ r} := by
  simp_rw [upliftThreshold_def, measureReal_ge_eq_transferredMeasure_Ici μ hu]

/-- Equivalence between feature-space and transferred-measure extended-real quantile thresholds. -/
theorem upliftThresholdEReal_eq_sInf_transferredMeasure (μ : Measure X) {uHat : X → ℝ}
    (hu : Measurable uHat) (r : ℝ) :
    upliftThresholdEReal μ uHat r =
      sInf {(ξ : EReal) | ∃ u : ℝ, ξ = u ∧
        (transferredMeasure μ uHat).real (Set.Ici u) ≤ r} := by
  simp_rw [upliftThresholdEReal_def, measureReal_ge_eq_transferredMeasure_Ici μ hu]

private theorem sInf_coe_eq_coe_sInf {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddBelow s) :
    sInf {(ξ : EReal) | ∃ u : ℝ, ξ = u ∧ u ∈ s} = ((sInf s : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u₀, hu₀⟩ := hne
    obtain ⟨B, hB⟩ := hbdd
    have hle_u₀ : sInf {(ξ : EReal) | ∃ u : ℝ, ξ = u ∧ u ∈ s} ≤ (u₀ : EReal) :=
      sInf_le ⟨u₀, rfl, hu₀⟩
    have hge_B : (B : EReal) ≤ sInf {(ξ : EReal) | ∃ u : ℝ, ξ = u ∧ u ∈ s} :=
      le_sInf fun ξ ⟨u, hξ, hu⟩ ↦ hξ ▸ EReal.coe_le_coe_iff.mpr (hB hu)
    generalize hz : sInf {(ξ : EReal) | ∃ u : ℝ, ξ = u ∧ u ∈ s} = z at hle_u₀ hge_B
    induction z using EReal.rec with
    | bot => exact absurd hge_B (not_le.mpr (EReal.bot_lt_coe B))
    | top => exact absurd hle_u₀ (not_le.mpr (EReal.coe_lt_top u₀))
    | coe w =>
      rw [EReal.coe_le_coe_iff]
      refine le_csInf ⟨u₀, hu₀⟩ fun u hu ↦ EReal.coe_le_coe_iff.mp ?_
      rw [← hz]; exact sInf_le ⟨u, rfl, hu⟩
  · exact le_sInf fun ξ ⟨u, hξ, hu⟩ ↦ hξ ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd hu)

/-- For $r > 0$ on a probability space with measurable $\widehat{u}$, the threshold defining set
$\{\xi \in \mathbb{R} : \mathbb{P}(\widehat{u}(x) \ge \xi) \le r\}$ is nonempty. -/
theorem upliftThresholdSet_nonempty_of_pos (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hu : Measurable uHat) {r : ℝ} (hr : 0 < r) :
    {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r}.Nonempty := by
  let A : ℕ → Set X := fun n ↦ {x | (n : ℝ) ≤ uHat x}
  have hanti : Antitone A := fun m n hmn x hx ↦
    le_trans (Nat.cast_le.mpr hmn) (Set.mem_ofPred_eq.mp hx)
  have hmeas : ∀ n, NullMeasurableSet (A n) μ :=
    fun n ↦ (hu measurableSet_Ici).nullMeasurableSet
  have hinter : (⋂ n : ℕ, A n) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le, A]
    exact exists_nat_gt (uHat x)
  have htend : Tendsto (μ ∘ A) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at h
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hr))).exists
  refine ⟨(n : ℝ), ?_⟩
  simp only [Set.mem_ofPred_eq]
  simpa [Measure.real, hr.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le

/-- For $r \ge 0$ when $\widehat{u}$ is bounded above, the threshold defining set is nonempty. -/
theorem upliftThresholdSet_nonempty_of_bddAbove (μ : Measure X) {uHat : X → ℝ}
    (hbdd : BddAbove (Set.range uHat)) {r : ℝ} (hr : 0 ≤ r) :
    {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r}.Nonempty := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M + 1, ?_⟩
  have hemp : {x : X | M + 1 ≤ uHat x} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [hM (Set.mem_range_self x)]
  simp [hemp, hr]

/-- For $r < 1$ on a probability space, the threshold defining set is bounded below. -/
theorem upliftThresholdSet_bddBelow (μ : Measure X) [IsProbabilityMeasure μ]
    (uHat : X → ℝ) {r : ℝ} (hr : r < 1) :
    BddBelow {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r} := by
  let B : ℕ → Set X := fun n ↦ {x | -(n : ℝ) ≤ uHat x}
  have hmono : Monotone B := fun m n hmn x hx ↦
    le_trans (neg_le_neg (Nat.cast_le.mpr hmn)) (Set.mem_ofPred_eq.mp hx)
  have hunion : (⋃ n : ℕ, B n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, B]
    obtain ⟨n, hn⟩ := exists_nat_gt (-uHat x); exact ⟨n, by linarith⟩
  have htend : Tendsto (μ ∘ B) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [hunion, measure_univ] at h
  have hofReal_lt : ENNReal.ofReal r < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr
  obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hofReal_lt)).exists
  refine ⟨-(n : ℝ), fun ξ hξ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h1 : μ (B n) ≤ μ {x | ξ ≤ uHat x} :=
    measure_mono fun x hx ↦ le_trans hlt.le (Set.mem_ofPred_eq.mp hx)
  have h2 : μ {x | ξ ≤ uHat x} ≤ ENNReal.ofReal r := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hξ
  exact not_lt_of_ge (h1.trans h2) hn

/-- For $r \in (0, 1)$ on a probability space with measurable $\widehat{u}$, the extended-real
threshold equals the coerced real threshold. -/
theorem upliftThresholdEReal_eq_coe (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hu : Measurable uHat) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    upliftThresholdEReal μ uHat r = (upliftThreshold μ uHat r : EReal) :=
  sInf_coe_eq_coe_sInf (upliftThresholdSet_nonempty_of_pos μ hu hr.1)
    (upliftThresholdSet_bddBelow μ uHat hr.2)

/-- For $r \in [0, 1)$ on a probability space when $\widehat{u}$ is bounded above, the
extended-real threshold equals the coerced real threshold. -/
theorem upliftThresholdEReal_eq_coe_of_bddAbove (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hbdd : BddAbove (Set.range uHat)) {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    upliftThresholdEReal μ uHat r = (upliftThreshold μ uHat r : EReal) :=
  sInf_coe_eq_coe_sInf (upliftThresholdSet_nonempty_of_bddAbove μ hbdd hr.1)
    (upliftThresholdSet_bddBelow μ uHat hr.2)

/-- At $r = 1$ on a probability space, the extended-real threshold equals $\bot = -\infty$. -/
@[simp, grind =]
theorem upliftThresholdEReal_one (μ : Measure X) [IsProbabilityMeasure μ] (uHat : X → ℝ) :
    upliftThresholdEReal μ uHat 1 = ⊥ := by
  have hmem : ∀ u : ℝ, (u : EReal) ∈
      {(ξ : EReal) | ∃ u' : ℝ, ξ = u' ∧ μ.real {x | u' ≤ uHat x} ≤ 1} := fun u ↦
    ⟨u, rfl, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  rw [upliftThresholdEReal_def, eq_bot_iff]
  generalize hz : sInf {(ξ : EReal) | ∃ u' : ℝ, ξ = u' ∧ μ.real {x | u' ≤ uHat x} ≤ 1} = z
  induction z using EReal.rec with
  | bot => exact le_rfl
  | top => exact absurd (hz ▸ sInf_le (hmem 0)) (not_le.mpr (EReal.coe_lt_top 0))
  | coe w =>
    have hw := EReal.coe_le_coe_iff.mp (hz ▸ sInf_le (hmem (w - 1)))
    linarith

private theorem upliftThreshold_le_iff_aux {μ : Measure X} [IsProbabilityMeasure μ]
    {uHat : X → ℝ} {r : ℝ}
    (hne : {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r}.Nonempty)
    (hbdd : BddBelow {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r})
    (hr0 : 0 ≤ r) (u₀ : ℝ) :
    upliftThreshold μ uHat r ≤ u₀ ↔ μ.real {x | u₀ < uHat x} ≤ r := by
  constructor
  · intro hle
    let A : ℕ → Set X := fun n ↦ {x | u₀ + 1 / ((n : ℝ) + 1) ≤ uHat x}
    have hmono : Monotone A := fun m n hmn x hx ↦ by
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      exact le_trans (by linarith) (Set.mem_ofPred_eq.mp hx)
    have hunion : (⋃ n : ℕ, A n) = {x | u₀ < uHat x} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hlt; obtain ⟨n, hn⟩ := exists_nat_gt (1 / (uHat x - u₀))
        have hdiv : 1 / ((n : ℝ) + 1) < uHat x - u₀ :=
          (one_div_lt (sub_pos.mpr hlt) (by positivity)).mp (by linarith)
        exact ⟨n, by linarith⟩
    have hbound : ∀ n : ℕ, μ (A n) ≤ ENNReal.ofReal r := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : upliftThreshold μ uHat r < u₀ + 1 / ((n : ℝ) + 1) := by linarith
      obtain ⟨ξ, hξS, hξlt⟩ := exists_lt_of_csInf_lt hne hlt
      calc μ (A n) ≤ μ {x | ξ ≤ uHat x} := measure_mono fun x hx ↦ le_trans hξlt.le hx
        _ = ENNReal.ofReal (μ.real {x | ξ ≤ uHat x}) :=
          (ofReal_measureReal (measure_ne_top μ _)).symm
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hξS
    have htend : Tendsto (μ ∘ A) atTop (𝓝 (μ {x | u₀ < uHat x})) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) hmono; rwa [hunion] at h
    simpa [Measure.real, hr0] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_tendsto' htend hbound)
  · intro htail
    by_contra hlt; push Not at hlt
    set ε : ℝ := (upliftThreshold μ uHat r - u₀) / 2
    have hmem : u₀ + ε ∈ {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r} := by
      simp only [Set.mem_ofPred_eq]
      have hsub : {x | u₀ + ε ≤ uHat x} ⊆ {x | u₀ < uHat x} := fun x hx ↦ by
        change u₀ + ε ≤ uHat x at hx; change u₀ < uHat x; linarith [show 0 < ε by positivity]
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans htail
    have hcsInf : upliftThreshold μ uHat r ≤ u₀ + ε := csInf_le hbdd hmem
    change upliftThreshold μ uHat r ≤ u₀ + (upliftThreshold μ uHat r - u₀) / 2 at hcsInf
    linarith

/-- Threshold-tail equivalence on $(0, 1)$: $\xi(r) \le u_0 \iff \mathbb{P}(\widehat{u} > u_0)
\le r$. -/
theorem upliftThreshold_le_iff_of_Ioo (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hu : Measurable uHat) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (u₀ : ℝ) :
    upliftThreshold μ uHat r ≤ u₀ ↔ μ.real {x | u₀ < uHat x} ≤ r :=
  upliftThreshold_le_iff_aux (upliftThresholdSet_nonempty_of_pos μ hu hr.1)
    (upliftThresholdSet_bddBelow μ uHat hr.2) hr.1.le u₀

/-- Key threshold-tail equivalence at feature values:
$\xi(r) \le \widehat{u}(x') \iff \mathbb{P}(\widehat{u}(x) > \widehat{u}(x')) \le r$. -/
theorem upliftThreshold_le_uHat_iff (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hu : Measurable uHat) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (x' : X) :
    upliftThreshold μ uHat r ≤ uHat x' ↔ μ.real {x | uHat x' < uHat x} ≤ r :=
  upliftThreshold_le_iff_of_Ioo μ hu hr (uHat x')

/-- Threshold-tail equivalence on $[0, 1)$ when $\widehat{u}$ is bounded above. -/
theorem upliftThreshold_le_iff_of_bddAbove (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hbdd : BddAbove (Set.range uHat)) {r : ℝ} (hr : r ∈ Set.Ico 0 1)
    (u₀ : ℝ) :
    upliftThreshold μ uHat r ≤ u₀ ↔ μ.real {x | u₀ < uHat x} ≤ r :=
  upliftThreshold_le_iff_aux (upliftThresholdSet_nonempty_of_bddAbove μ hbdd hr.1)
    (upliftThresholdSet_bddBelow μ uHat hr.2) hr.1 u₀

/-- Normalized Uplift Curve
$\mathrm{V_N}(r) = \int_X \tau(x)\,\mathbf{1}_{[\widehat{u}(x) \ge \xi(r)]}\,\mathrm{d}\mu(x)$. -/
noncomputable def normUpliftCurve (μ : Measure X) (τ uHat : X → ℝ) (r : ℝ) : ℝ :=
  ∫ x, {x' | upliftThresholdEReal μ uHat r ≤ (uHat x' : EReal)}.indicator τ x ∂μ

theorem normUpliftCurve_def (μ : Measure X) (τ uHat : X → ℝ) (r : ℝ) :
    normUpliftCurve μ τ uHat r =
      ∫ x, {x' | upliftThresholdEReal μ uHat r ≤ (uHat x' : EReal)}.indicator τ x ∂μ := rfl

/-- On $(0, 1)$, `normUpliftCurve` coincides with the real-threshold integral. -/
theorem normUpliftCurve_eq_real (μ : Measure X) [IsProbabilityMeasure μ] (τ : X → ℝ)
    {uHat : X → ℝ} (hu : Measurable uHat) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    normUpliftCurve μ τ uHat r =
      ∫ x, {x' | upliftThreshold μ uHat r ≤ uHat x'}.indicator τ x ∂μ := by
  rw [normUpliftCurve_def, upliftThresholdEReal_eq_coe μ hu hr]; simp_rw [EReal.coe_le_coe_iff]

/-- On $[0, 1)$ when $\widehat{u}$ is bounded above, `normUpliftCurve` coincides with the
real-threshold integral. -/
theorem normUpliftCurve_eq_real_of_bddAbove (μ : Measure X) [IsProbabilityMeasure μ] (τ : X → ℝ)
    {uHat : X → ℝ} (hbdd : BddAbove (Set.range uHat)) {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    normUpliftCurve μ τ uHat r =
      ∫ x, {x' | upliftThreshold μ uHat r ≤ uHat x'}.indicator τ x ∂μ := by
  rw [normUpliftCurve_def, upliftThresholdEReal_eq_coe_of_bddAbove μ hbdd hr]
  simp_rw [EReal.coe_le_coe_iff]

/-- At $r = 1$ on a probability space, `normUpliftCurve` equals $\int_X \tau\,\mathrm{d}\mu$. -/
@[simp, grind =]
theorem normUpliftCurve_one (μ : Measure X) [IsProbabilityMeasure μ] (τ uHat : X → ℝ) :
    normUpliftCurve μ τ uHat 1 = ∫ x, τ x ∂μ := by
  simp [normUpliftCurve_def]

/-- Area Under the Normalized Uplift Curve $\mathrm{AUNUC}(p)$. -/
noncomputable def aunuc (μ : Measure X) (τ uHat : X → ℝ) (p : ℝ) : ℝ :=
  ∫ r in Set.Icc 0 p, normUpliftCurve μ τ uHat r

theorem aunuc_def (μ : Measure X) (τ uHat : X → ℝ) (p : ℝ) :
    aunuc μ τ uHat p = ∫ r in Set.Icc 0 p, normUpliftCurve μ τ uHat r := rfl

@[simp, grind =]
theorem aunuc_zero (μ : Measure X) (τ uHat : X → ℝ) : aunuc μ τ uHat 0 = 0 := by
  rw [aunuc_def, Set.Icc_self, Measure.restrict_singleton, measure_singleton, zero_smul,
    integral_zero_measure]

/-- Feature-indexed upper-tail rank $R(x) = \mathbb{P}(\widehat{u}(x') \ge \widehat{u}(x))$. -/
noncomputable def tailRank (μ : Measure X) (uHat : X → ℝ) (x : X) : ℝ :=
  μ.real {x' | uHat x ≤ uHat x'}

theorem tailRank_def (μ : Measure X) (uHat : X → ℝ) (x : X) :
    tailRank μ uHat x = μ.real {x' | uHat x ≤ uHat x'} := rfl

@[simp]
theorem tailRank_nonneg (μ : Measure X) (uHat : X → ℝ) (x : X) : 0 ≤ tailRank μ uHat x :=
  measureReal_nonneg

/-- On a probability space, `tailRank` is bounded above by $1$. -/
theorem tailRank_le_one (μ : Measure X) [IsProbabilityMeasure μ] (uHat : X → ℝ) (x : X) :
    tailRank μ uHat x ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- On a probability space, `tailRank` takes values in $[0, 1]$. -/
theorem tailRank_mem_Icc (μ : Measure X) [IsProbabilityMeasure μ] (uHat : X → ℝ) (x : X) :
    tailRank μ uHat x ∈ Set.Icc 0 1 :=
  ⟨tailRank_nonneg μ uHat x, tailRank_le_one μ uHat x⟩

/-- Feature-indexed normalized uplift curve $\mathrm{V_N^{\mathcal{X}}}(x)$. -/
noncomputable def normUpliftCurveX (μ : Measure X) (τ uHat : X → ℝ) (x : X) : ℝ :=
  ∫ x', {x'' | uHat x ≤ uHat x''}.indicator τ x' ∂μ

theorem normUpliftCurveX_def (μ : Measure X) (τ uHat : X → ℝ) (x : X) :
    normUpliftCurveX μ τ uHat x = ∫ x', {x'' | uHat x ≤ uHat x''}.indicator τ x' ∂μ := rfl

/-- Set-integral representation of `normUpliftCurveX` over the upper-tail feature set. -/
theorem normUpliftCurveX_eq_setIntegral (μ : Measure X) (τ : X → ℝ) {uHat : X → ℝ}
    (hu : Measurable uHat) (x : X) :
    normUpliftCurveX μ τ uHat x = ∫ x' in {x'' | uHat x ≤ uHat x''}, τ x' ∂μ :=
  integral_indicator (hu measurableSet_Ici)

/-- Feature-indexed Area Under the Normalized Uplift Curve $\mathrm{AUNUC^{\mathcal{X}}}(x)$. -/
noncomputable def aunucX (μ : Measure X) (τ uHat : X → ℝ) (x : X) : ℝ :=
  ∫ x', {x'' | uHat x ≤ uHat x''}.indicator (normUpliftCurveX μ τ uHat) x' ∂μ

theorem aunucX_def (μ : Measure X) (τ uHat : X → ℝ) (x : X) :
    aunucX μ τ uHat x =
      ∫ x', {x'' | uHat x ≤ uHat x''}.indicator (normUpliftCurveX μ τ uHat) x' ∂μ := rfl

/-- Set-integral representation of `aunucX` over the upper-tail feature set. -/
theorem aunucX_eq_setIntegral (μ : Measure X) (τ : X → ℝ) {uHat : X → ℝ}
    (hu : Measurable uHat) (x : X) :
    aunucX μ τ uHat x =
      ∫ x' in {x'' | uHat x ≤ uHat x''}, normUpliftCurveX μ τ uHat x' ∂μ :=
  integral_indicator (hu measurableSet_Ici)

end CoreDefinitions

/-! ### 2. Riemann-to-Lebesgue Transformation -/

section RiemannToLebesgue

variable {X : Type*}

/-- Minimal rank $R(x) = \inf\{r \in \mathcal{R} : x \in \mathcal{O}_{\mathcal{X}}(r)\}$. -/
noncomputable def minRank (Rset : Set ℝ) (OX : ℝ → Set X) (x : X) : ℝ :=
  sInf {r ∈ Rset | x ∈ OX r}

theorem minRank_def (Rset : Set ℝ) (OX : ℝ → Set X) (x : X) :
    minRank Rset OX x = sInf {r ∈ Rset | x ∈ OX r} := rfl

/-- Next-rank ceiling map $N(r) = \inf\{r' \in \mathcal{R} : r \le r'\}$. -/
noncomputable def nextRank (Rset : Set ℝ) (r : ℝ) : ℝ :=
  sInf {r' ∈ Rset | r ≤ r'}

theorem nextRank_def (Rset : Set ℝ) (r : ℝ) :
    nextRank Rset r = sInf {r' ∈ Rset | r ≤ r'} := rfl

/-- Hypothesis bundle for a closed rank set $\mathcal{R} \subseteq [0, 1]$ containing $0$ and $1$
and a growing measurable family $\mathcal{O}_{\mathcal{X}}$ with exact measure $r$ and
right-attained minimal rank. -/
structure IsGrowingMeasureFamily [MeasurableSpace X] (μ : Measure X) (Rset : Set ℝ)
    (OX : ℝ → Set X) : Prop where
  /-- The rank set $\mathcal{R}$ is closed in $\mathbb{R}$. -/
  isClosed_Rset : IsClosed Rset
  /-- Every rank in $\mathcal{R}$ lies in $[0, 1]$. -/
  subset_Icc : Rset ⊆ Set.Icc 0 1
  /-- The boundary rank $0$ belongs to $\mathcal{R}$. -/
  zero_mem : (0 : ℝ) ∈ Rset
  /-- The boundary rank $1$ belongs to $\mathcal{R}$. -/
  one_mem : (1 : ℝ) ∈ Rset
  /-- The subsets $\mathcal{O}_{\mathcal{X}}(r)$ grow monotonically for $r \in \mathcal{R}$. -/
  monotoneOn_OX : ∀ ⦃r₁ r₂⦄, r₁ ∈ Rset → r₂ ∈ Rset → r₁ ≤ r₂ → OX r₁ ⊆ OX r₂
  /-- Each subset $\mathcal{O}_{\mathcal{X}}(r)$ for $r \in \mathcal{R}$ is measurable. -/
  measurableSet_OX : ∀ ⦃r⦄, r ∈ Rset → MeasurableSet (OX r)
  /-- Each subset $\mathcal{O}_{\mathcal{X}}(r)$ for $r \in \mathcal{R}$ has real measure $r$. -/
  measureReal_OX : ∀ ⦃r⦄, r ∈ Rset → μ.real (OX r) = r
  /-- Every point $x$ attains its minimal rank in $\mathcal{R}$ inside $\mathcal{O}_{\mathcal{X}}$.
  -/
  minRank_attained : ∀ x, minRank Rset OX x ∈ Rset ∧ x ∈ OX (minRank Rset OX x)

/-- Right-attainment holds automatically for any sublevel family
$\mathcal{O}_{\mathcal{X}}(r) = \{x : R(x) \le r\}$ with $\mathrm{range}(R) \subseteq
\mathcal{R}$. -/
theorem minRank_sublevel_eq {Rset : Set ℝ} {R : X → ℝ} (x : X) (hx : R x ∈ Rset) :
    minRank Rset (fun r ↦ {x' | R x' ≤ r}) x = R x := by
  rw [minRank_def]
  exact le_antisymm (csInf_le ⟨R x, fun _ hr ↦ hr.2⟩ ⟨hx, Set.mem_ofPred_eq.mpr le_rfl⟩)
    (le_csInf ⟨R x, hx, Set.mem_ofPred_eq.mpr le_rfl⟩ fun _ hr ↦ hr.2)

/-- Sublevel right-attainment specialized to `tailRank`. -/
theorem minRank_tailRank_sublevel_attained [MeasurableSpace X] (μ : Measure X) (U : X → ℝ)
    {Rset : Set ℝ} (x : X) (hx : tailRank μ U x ∈ Rset) :
    minRank Rset (fun r ↦ {x' | tailRank μ U x' ≤ r}) x ∈ Rset ∧
      x ∈ (fun r ↦ {x' | tailRank μ U x' ≤ r})
        (minRank Rset (fun r ↦ {x' | tailRank μ U x' ≤ r}) x) := by
  rw [minRank_sublevel_eq x hx]; exact ⟨hx, Set.mem_ofPred_eq.mpr le_rfl⟩

/-- For $r \le 1$, `nextRank Rset r` belongs to $\mathcal{R}$ and satisfies $r \le N(r)$. -/
theorem nextRank_mem_of_le_one {Rset : Set ℝ} (hcl : IsClosed Rset) (hsub : Rset ⊆ Set.Icc 0 1)
    (h1 : (1 : ℝ) ∈ Rset) {r : ℝ} (hr : r ≤ 1) :
    nextRank Rset r ∈ Rset ∧ r ≤ nextRank Rset r :=
  (hcl.inter isClosed_Ici).csInf_mem ⟨1, h1, hr⟩ ⟨0, fun _ hy ↦ (hsub hy.1).1⟩

@[simp, grind =]
theorem nextRank_eq_self {Rset : Set ℝ} (hsub : Rset ⊆ Set.Icc 0 1) {r : ℝ} (hr : r ∈ Rset) :
    nextRank Rset r = r := by
  rw [nextRank_def]
  exact le_antisymm (csInf_le ⟨0, fun _ hy ↦ (hsub hy.1).1⟩ ⟨hr, le_rfl⟩)
    (le_csInf ⟨r, hr, le_rfl⟩ fun _ hy ↦ hy.2)

/-- Ceiling-order characterization $N(r) \le r' \iff r \le r'$ for $r \le 1$ and
$r' \in \mathcal{R}$. -/
theorem nextRank_le_iff {Rset : Set ℝ} (hcl : IsClosed Rset) (hsub : Rset ⊆ Set.Icc 0 1)
    (h1 : (1 : ℝ) ∈ Rset) {r r' : ℝ} (hr : r ≤ 1) (hr' : r' ∈ Rset) :
    nextRank Rset r ≤ r' ↔ r ≤ r' :=
  ⟨le_trans (nextRank_mem_of_le_one hcl hsub h1 hr).2,
    fun hle ↦ csInf_le ⟨0, fun _ hy ↦ (hsub hy.1).1⟩ ⟨hr', hle⟩⟩

/-- Monotonicity of the ceiling rank map `nextRank Rset` on $(-\infty, 1]$. -/
theorem monotoneOn_nextRank {Rset : Set ℝ} (hsub : Rset ⊆ Set.Icc 0 1) (h1 : (1 : ℝ) ∈ Rset) :
    MonotoneOn (nextRank Rset) (Set.Iic 1) :=
  fun _ _ _ hr₂ hle ↦ csInf_le_csInf ⟨0, fun _ hy ↦ (hsub hy.1).1⟩ ⟨1, h1, hr₂⟩
    fun _ hy ↦ ⟨hy.1, le_trans hle hy.2⟩

private theorem sSup_Rset_inter_Iic_mem {Rset : Set ℝ} (hcl : IsClosed Rset)
    (hsub : Rset ⊆ Set.Icc 0 1) (h0 : (0 : ℝ) ∈ Rset) {a : ℝ} (ha : 0 ≤ a) :
    sSup (Rset ∩ Set.Iic a) ∈ Rset ∧ sSup (Rset ∩ Set.Iic a) ≤ a :=
  (hcl.inter isClosed_Iic).csSup_mem ⟨0, h0, ha⟩ ⟨1, fun _ hy ↦ (hsub hy.1).2⟩

/-- Borel measurability of the ceiling projection $N(r)$ on $\mathbb{R}$. -/
theorem measurable_nextRank {Rset : Set ℝ} (hcl : IsClosed Rset) (hsub : Rset ⊆ Set.Icc 0 1)
    (h0 : (0 : ℝ) ∈ Rset) (h1 : (1 : ℝ) ∈ Rset) :
    Measurable (nextRank Rset) := by
  refine measurable_of_Iic fun a ↦ ?_
  have hsplit : nextRank Rset ⁻¹' Set.Iic a =
      (nextRank Rset ⁻¹' Set.Iic a ∩ Set.Iic 1) ∪
      (nextRank Rset ⁻¹' Set.Iic a ∩ Set.Ioi 1) := by
    rw [← Set.inter_union_distrib_left, Set.Iic_union_Ioi, Set.inter_univ]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · by_cases ha : 0 ≤ a
    · obtain ⟨hr₁R, hr₁a⟩ := sSup_Rset_inter_Iic_mem hcl hsub h0 ha
      have heq : nextRank Rset ⁻¹' Set.Iic a ∩ Set.Iic 1 = Set.Iic (sSup (Rset ∩ Set.Iic a)) := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
        constructor
        · rintro ⟨hra, hr1⟩
          have hmem := nextRank_mem_of_le_one hcl hsub h1 hr1
          exact le_trans hmem.2 (le_csSup ⟨1, fun _ hy ↦ (hsub hy.1).2⟩ ⟨hmem.1, hra⟩)
        · intro hle
          have hr1 : r ≤ 1 := le_trans hle (hsub hr₁R).2
          exact ⟨le_trans ((nextRank_le_iff hcl hsub h1 hr1 hr₁R).mpr hle) hr₁a, hr1⟩
      rw [heq]; exact measurableSet_Iic
    · push Not at ha
      have hemp : nextRank Rset ⁻¹' Set.Iic a ∩ Set.Iic 1 = ∅ := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hra hr1; linarith [(hsub (nextRank_mem_of_le_one hcl hsub h1 hr1).1).1]
      rw [hemp]; exact MeasurableSet.empty
  · have hgt : ∀ r : ℝ, 1 < r → nextRank Rset r = 0 := by
      intro r hr
      have hemp : {r' ∈ Rset | r ≤ r'} = ∅ := by
        ext r'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hr'; linarith [(hsub hr').2]
      simp [nextRank_def, hemp]
    by_cases ha : 0 ≤ a
    · have heq : nextRank Rset ⁻¹' Set.Iic a ∩ Set.Ioi 1 = Set.Ioi 1 := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi,
          and_iff_right_iff_imp]
        intro hr; rw [hgt r hr]; exact ha
      rw [heq]; exact measurableSet_Ioi
    · push Not at ha
      have hemp : nextRank Rset ⁻¹' Set.Iic a ∩ Set.Ioi 1 = ∅ := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hra hr; rw [hgt r hr] at hra; linarith
      rw [hemp]; exact MeasurableSet.empty

section GrowingFamily

variable [MeasurableSpace X]

/-- Every point's minimal rank belongs to $\mathcal{R}$. -/
theorem IsGrowingMeasureFamily.minRank_mem {μ : Measure X} {Rset : Set ℝ} {OX : ℝ → Set X}
    (h : IsGrowingMeasureFamily μ Rset OX) (x : X) :
    minRank Rset OX x ∈ Rset :=
  (h.minRank_attained x).1

/-- Every point belongs to the growing subset at its minimal rank. -/
theorem IsGrowingMeasureFamily.mem_OX_minRank {μ : Measure X} {Rset : Set ℝ} {OX : ℝ → Set X}
    (h : IsGrowingMeasureFamily μ Rset OX) (x : X) :
    x ∈ OX (minRank Rset OX x) :=
  (h.minRank_attained x).2

/-- No rank strictly below $R(x)$ in $\mathcal{R}$ belongs to $x$'s growing family. -/
theorem notMem_OX_of_lt_minRank {μ : Measure X} {Rset : Set ℝ} {OX : ℝ → Set X}
    (h : IsGrowingMeasureFamily μ Rset OX) {x : X} {r : ℝ} (hr : r ∈ Rset)
    (hlt : r < minRank Rset OX x) :
    x ∉ OX r := by
  intro hx
  have hle : minRank Rset OX x ≤ r :=
    csInf_le ⟨0, fun _ hy ↦ (h.subset_Icc hy.1).1⟩ ⟨hr, hx⟩
  linarith

/-- Equivalence between strict rank order and strict measure order on $\mathcal{R}$. -/
theorem measureReal_OX_lt_iff {μ : Measure X} {Rset : Set ℝ} {OX : ℝ → Set X}
    (h : IsGrowingMeasureFamily μ Rset OX) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset) :
    μ.real (OX r₁) < μ.real (OX r₂) ↔ r₁ < r₂ := by
  rw [h.measureReal_OX hr₁, h.measureReal_OX hr₂]

/-- Proper-subset characterization on $\mathcal{R}$: $r_1 < r_2$ iff
$\mathcal{O}_{\mathcal{X}}(r_1) \subset \mathcal{O}_{\mathcal{X}}(r_2)$. -/
theorem OX_ssubset_OX_iff {μ : Measure X} {Rset : Set ℝ} {OX : ℝ → Set X}
    (h : IsGrowingMeasureFamily μ Rset OX) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset) :
    r₁ < r₂ ↔ OX r₁ ⊂ OX r₂ := by
  constructor
  · intro hlt
    refine ssubset_iff_subset_ne.mpr ⟨h.monotoneOn_OX hr₁ hr₂ hlt.le, ?_⟩
    intro heq
    have hmr : r₁ = r₂ := by rw [← h.measureReal_OX hr₁, ← h.measureReal_OX hr₂, heq]
    linarith
  · intro hssub; by_contra hge; push Not at hge
    exact not_subset_of_ssubset hssub (h.monotoneOn_OX hr₂ hr₁ hge)

/-- Sublevel characterization of $\mathcal{O}_{\mathcal{X}}$ via minimal rank: for every
$r \in \mathcal{R}$, $\mathcal{O}_{\mathcal{X}}(r) = \{x \in X : R(x) \le r\}$. -/
theorem OX_eq_minRank_le {μ : Measure X} {Rset : Set ℝ} {OX : ℝ → Set X}
    (h : IsGrowingMeasureFamily μ Rset OX) {r : ℝ} (hr : r ∈ Rset) :
    OX r = {x | minRank Rset OX x ≤ r} := by
  ext x; simp only [Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ csInf_le ⟨0, fun _ hy ↦ (h.subset_Icc hy.1).1⟩ ⟨hr, hx⟩,
    fun hle ↦ h.monotoneOn_OX (h.minRank_mem x) hr hle (h.mem_OX_minRank x)⟩

/-- Borel measurability of the minimal-rank map $R : X \to \mathbb{R}$. -/
theorem measurable_minRank {μ : Measure X} {Rset : Set ℝ} {OX : ℝ → Set X}
    (h : IsGrowingMeasureFamily μ Rset OX) :
    Measurable (minRank Rset OX) := by
  refine measurable_of_Iic fun a ↦ ?_
  by_cases ha : 0 ≤ a
  · obtain ⟨hr₁R, hr₁a⟩ := sSup_Rset_inter_Iic_mem h.isClosed_Rset h.subset_Icc h.zero_mem ha
    have heq : minRank Rset OX ⁻¹' Set.Iic a = OX (sSup (Rset ∩ Set.Iic a)) := by
      rw [OX_eq_minRank_le h hr₁R]; ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      exact ⟨fun hle ↦ le_csSup ⟨1, fun _ hy ↦ (h.subset_Icc hy.1).2⟩ ⟨h.minRank_mem x, hle⟩,
        fun hle ↦ le_trans hle hr₁a⟩
    rw [heq]; exact h.measurableSet_OX hr₁R
  · push Not at ha
    have hemp : minRank Rset OX ⁻¹' Set.Iic a = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ha (h.subset_Icc (h.minRank_mem x)).1
    rw [hemp]; exact MeasurableSet.empty

/-- Half-open interval preimage of `minRank` as a set difference of growing subsets. -/
theorem minRank_preimage_Ioc {μ : Measure X} {Rset : Set ℝ} {OX : ℝ → Set X}
    (h : IsGrowingMeasureFamily μ Rset OX) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset) :
    {x | r₁ < minRank Rset OX x ∧ minRank Rset OX x ≤ r₂} = OX r₂ \ OX r₁ := by
  rw [OX_eq_minRank_le h hr₁, OX_eq_minRank_le h hr₂]
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm

/-- Feature-space probability of $\{x : r_1 < R(x) \le r_2\}$ equals $r_2 - r_1$. -/
theorem measureReal_minRank_Ioc {μ : Measure X} [IsProbabilityMeasure μ] {Rset : Set ℝ}
    {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset) (hle : r₁ ≤ r₂) :
    μ.real {x | r₁ < minRank Rset OX x ∧ minRank Rset OX x ≤ r₂} = r₂ - r₁ := by
  rw [minRank_preimage_Ioc h hr₁ hr₂,
    measureReal_sdiff (h.monotoneOn_OX hr₁ hr₂ hle) (h.measurableSet_OX hr₁),
    h.measureReal_OX hr₂, h.measureReal_OX hr₁]

/-- Preimage of $(r_1, r_2]$ under $N$ inside $[0, 1]$ equals $(r_1, r_2]$. -/
theorem nextRank_preimage_Ioc_inter_Icc {Rset : Set ℝ} (hcl : IsClosed Rset)
    (hsub : Rset ⊆ Set.Icc 0 1) (h1 : (1 : ℝ) ∈ Rset) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset) :
    {r | r₁ < nextRank Rset r ∧ nextRank Rset r ≤ r₂} ∩ Set.Icc 0 1 = Set.Ioc r₁ r₂ := by
  ext r; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨hlt, hle⟩, _, hr_one⟩
    exact ⟨lt_of_not_ge fun h ↦ not_le_of_gt hlt ((nextRank_le_iff hcl hsub h1 hr_one hr₁).mpr h),
      (nextRank_le_iff hcl hsub h1 hr_one hr₂).mp hle⟩
  · rintro ⟨hr₁_lt, hr_le⟩
    have hr_one : r ≤ 1 := le_trans hr_le (hsub hr₂).2
    exact ⟨⟨lt_of_not_ge fun h ↦
      not_le_of_gt hr₁_lt ((nextRank_le_iff hcl hsub h1 hr_one hr₁).mp h),
      (nextRank_le_iff hcl hsub h1 hr_one hr₂).mpr hr_le⟩,
      le_trans (hsub hr₁).1 hr₁_lt.le, hr_one⟩

/-- Restricted Lebesgue measure on $[0, 1]$ of $\{r : r_1 < N(r) \le r_2\}$ equals $r_2 - r_1$. -/
theorem measureReal_nextRank_Ioc {Rset : Set ℝ} (hcl : IsClosed Rset)
    (hsub : Rset ⊆ Set.Icc 0 1) (h1 : (1 : ℝ) ∈ Rset) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset) (hle : r₁ ≤ r₂) :
    (volume.restrict (Set.Icc 0 1)).real {r | r₁ < nextRank Rset r ∧ nextRank Rset r ≤ r₂} =
      r₂ - r₁ := by
  rw [measureReal_restrict_apply' measurableSet_Icc,
    nextRank_preimage_Ioc_inter_Icc hcl hsub h1 hr₁ hr₂, Real.volume_real_Ioc_of_le hle]

/-- Pushforward measure equality: the law of $R(x)$ under $\mu$ equals the law of $N(r)$ under
Lebesgue measure restricted to $[0, 1]$. -/
theorem map_minRank_eq_map_nextRank {μ : Measure X} [IsProbabilityMeasure μ] {Rset : Set ℝ}
    {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX) :
    Measure.map (minRank Rset OX) μ =
      Measure.map (nextRank Rset) (volume.restrict (Set.Icc 0 1)) := by
  have hMeasR : Measurable (minRank Rset OX) := measurable_minRank h
  have hMeasN : Measurable (nextRank Rset) :=
    measurable_nextRank h.isClosed_Rset h.subset_Icc h.zero_mem h.one_mem
  have _ : IsProbabilityMeasure (Measure.map (minRank Rset OX) μ) :=
    (Measure.isProbabilityMeasure_map_iff hMeasR.aemeasurable).mpr ‹_›
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply hMeasR measurableSet_Iic, Measure.map_apply hMeasN measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Icc]
  by_cases ha : 0 ≤ a
  · obtain ⟨hr₁R, hr₁a⟩ := sSup_Rset_inter_Iic_mem h.isClosed_Rset h.subset_Icc h.zero_mem ha
    let r₁ := sSup (Rset ∩ Set.Iic a)
    have hpreR : minRank Rset OX ⁻¹' Set.Iic a = OX r₁ := by
      rw [OX_eq_minRank_le h hr₁R]; ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      exact ⟨fun hle ↦ le_csSup ⟨1, fun _ hy ↦ (h.subset_Icc hy.1).2⟩ ⟨h.minRank_mem x, hle⟩,
        fun hle ↦ le_trans hle hr₁a⟩
    have hpreN : nextRank Rset ⁻¹' Set.Iic a ∩ Set.Icc 0 1 = Set.Icc 0 r₁ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨hra, hr0, hr1⟩
        have hmem := nextRank_mem_of_le_one h.isClosed_Rset h.subset_Icc h.one_mem hr1
        exact ⟨hr0, le_trans hmem.2 (le_csSup ⟨1, fun _ hy ↦ (h.subset_Icc hy.1).2⟩
          ⟨hmem.1, hra⟩)⟩
      · rintro ⟨hr0, hle⟩
        have hr1 : r ≤ 1 := le_trans hle (h.subset_Icc hr₁R).2
        refine ⟨le_trans ((nextRank_le_iff h.isClosed_Rset h.subset_Icc h.one_mem hr1 hr₁R).mpr
          hle) hr₁a, hr0, hr1⟩
    rw [hpreR, hpreN, ← ofReal_measureReal (μ := μ) (s := OX r₁), h.measureReal_OX hr₁R,
      Real.volume_Icc, sub_zero]
  · push Not at ha
    have hpreR : minRank Rset OX ⁻¹' Set.Iic a = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ha (h.subset_Icc (h.minRank_mem x)).1
    have hpreN : nextRank Rset ⁻¹' Set.Iic a ∩ Set.Icc 0 1 = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hra _ hr1
      have h0le : 0 ≤ nextRank Rset r :=
        (h.subset_Icc
          (nextRank_mem_of_le_one h.isClosed_Rset h.subset_Icc h.one_mem hr1).1).1
      linarith
    simp [hpreR, hpreN]

/-- Integrability equivalence for the Riemann-to-Lebesgue transformation. -/
theorem integrableOn_nextRank_iff_integrable_minRank {μ : Measure X} [IsProbabilityMeasure μ]
    {Rset : Set ℝ} {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX)
    {f : ℝ → ℝ} (hf : Measurable f) :
    IntegrableOn (fun r ↦ f (nextRank Rset r)) (Set.Icc 0 1) volume ↔
      Integrable (fun x ↦ f (minRank Rset OX x)) μ := by
  have hMeasR := measurable_minRank h
  have hMeasN := measurable_nextRank h.isClosed_Rset h.subset_Icc h.zero_mem h.one_mem
  have h1 := integrable_map_measure (μ := volume.restrict (Set.Icc 0 1)) (f := nextRank Rset)
    (g := f) hf.aestronglyMeasurable hMeasN.aemeasurable
  have h2 := integrable_map_measure (μ := μ) (f := minRank Rset OX) (g := f)
    hf.aestronglyMeasurable hMeasR.aemeasurable
  rw [map_minRank_eq_map_nextRank h] at h2
  exact h1.symm.trans h2

/-- Riemann-to-Lebesgue transformation theorem: for every Borel-measurable $f : \mathbb{R} \to
\mathbb{R}$, $\int_{[0, 1]} f(N(r))\,\mathrm{d}r = \int_X f(R(x))\,\mathrm{d}\mu(x)$. -/
theorem setIntegral_nextRank_eq_integral_minRank {μ : Measure X} [IsProbabilityMeasure μ]
    {Rset : Set ℝ} {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ r in Set.Icc 0 1, f (nextRank Rset r) = ∫ x, f (minRank Rset OX x) ∂μ := by
  have hMeasR := measurable_minRank h
  have hMeasN := measurable_nextRank h.isClosed_Rset h.subset_Icc h.zero_mem h.one_mem
  rw [← integral_map_of_stronglyMeasurable hMeasN hf.stronglyMeasurable,
    ← map_minRank_eq_map_nextRank h,
    integral_map_of_stronglyMeasurable hMeasR hf.stronglyMeasurable]

/-- Exact singleton mass at the right endpoint of an open gap $(r_1, r_2)$ of $\mathcal{R}$. -/
theorem measureReal_minRank_eq_sub_of_gap {μ : Measure X} [IsProbabilityMeasure μ]
    {Rset : Set ℝ} {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset) (hlt : r₁ < r₂)
    (hgap : Set.Ioo r₁ r₂ ∩ Rset = ∅) :
    μ.real {x | minRank Rset OX x = r₂} = r₂ - r₁ := by
  have heq : {x | minRank Rset OX x = r₂} =
      {x | r₁ < minRank Rset OX x ∧ minRank Rset OX x ≤ r₂} := by
    ext x; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨hlt, le_rfl⟩
    · rintro ⟨hgt, hle⟩
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exfalso
        have hmem : minRank Rset OX x ∈ Set.Ioo r₁ r₂ ∩ Rset := ⟨⟨hgt, hlt'⟩, h.minRank_mem x⟩
        rw [hgap] at hmem; exact hmem
      · exact heq'
  rw [heq, measureReal_minRank_Ioc h hr₁ hr₂ hlt.le]

/-- Singleton-atom characterization of $R$: for $r_2 \in \mathcal{R}$,
$\mu(\{x : R(x) = r_2\}) > 0$ iff $r_2$ is the right endpoint of an open gap $(r_1, r_2)$
disjoint from $\mathcal{R}$. -/
theorem measureReal_minRank_eq_pos_iff {μ : Measure X} [IsProbabilityMeasure μ]
    {Rset : Set ℝ} {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX)
    {r₂ : ℝ} (hr₂ : r₂ ∈ Rset) :
    0 < μ.real {x | minRank Rset OX x = r₂} ↔
      ∃ r₁ ∈ Rset, r₁ < r₂ ∧ Set.Ioo r₁ r₂ ∩ Rset = ∅ := by
  constructor
  · intro hpos
    set a := μ.real {x | minRank Rset OX x = r₂}
    have hsub_ox : {x | minRank Rset OX x = r₂} ⊆ OX r₂ := by
      rw [OX_eq_minRank_le h hr₂]
      exact fun x hx ↦ le_of_eq (Set.mem_ofPred_eq.mp hx)
    have ha_le : a ≤ r₂ := (measureReal_mono hsub_ox).trans_eq (h.measureReal_OX hr₂)
    have hdisj : Set.Ioo (r₂ - a) r₂ ∩ Rset = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, hr_lt⟩ hrR
      have hsub' : {x | minRank Rset OX x = r₂} ⊆
          {x | r < minRank Rset OX x ∧ minRank Rset OX x ≤ r₂} :=
        fun x hx ↦ ⟨(Set.mem_ofPred_eq.mp hx) ▸ hr_lt, le_of_eq (Set.mem_ofPred_eq.mp hx)⟩
      have hle' : a ≤ r₂ - r :=
        (measureReal_mono hsub').trans_eq (measureReal_minRank_Ioc h hrR hr₂ hr_lt.le)
      linarith
    obtain ⟨hr₁R, hr₁_le⟩ :=
      sSup_Rset_inter_Iic_mem h.isClosed_Rset h.subset_Icc h.zero_mem (sub_nonneg.mpr ha_le)
    let r₁ := sSup (Rset ∩ Set.Iic (r₂ - a))
    refine ⟨r₁, hr₁R, by linarith, ?_⟩
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hy_gt, hy_lt⟩ hyR
    by_cases hy_le : y ≤ r₂ - a
    · have hbdd : BddAbove (Rset ∩ Set.Iic (r₂ - a)) :=
        ⟨1, fun z hz ↦ (h.subset_Icc hz.left).2⟩
      linarith [le_csSup hbdd ⟨hyR, hy_le⟩]
    · push Not at hy_le
      have hmem : y ∈ Set.Ioo (r₂ - a) r₂ ∩ Rset := ⟨⟨hy_le, hy_lt⟩, hyR⟩
      rw [hdisj] at hmem; exact hmem
  · rintro ⟨r₁, hr₁, hlt, hgap⟩
    rw [measureReal_minRank_eq_sub_of_gap h hr₁ hr₂ hlt hgap]; linarith

/-- Left-isolated characterization of singleton atoms of $R$. -/
theorem measureReal_minRank_eq_pos_iff_left_isolated {μ : Measure X} [IsProbabilityMeasure μ]
    {Rset : Set ℝ} {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX)
    {r₂ : ℝ} (hr₂ : r₂ ∈ Rset) :
    0 < μ.real {x | minRank Rset OX x = r₂} ↔
      0 < r₂ ∧ ∃ δ < r₂, Set.Ioo δ r₂ ∩ Rset = ∅ := by
  rw [measureReal_minRank_eq_pos_iff h hr₂]
  constructor
  · rintro ⟨r₁, hr₁, hlt, hgap⟩; exact ⟨lt_of_le_of_lt (h.subset_Icc hr₁).1 hlt, r₁, hlt, hgap⟩
  · rintro ⟨hr₂_pos, δ, hδ, hgap⟩
    let δ' := max 0 δ
    obtain ⟨hr₁R, hr₁_le⟩ :=
      sSup_Rset_inter_Iic_mem h.isClosed_Rset h.subset_Icc h.zero_mem (le_max_left 0 δ)
    let r₁ := sSup (Rset ∩ Set.Iic δ')
    refine ⟨r₁, hr₁R, lt_of_le_of_lt hr₁_le (max_lt hr₂_pos hδ), ?_⟩
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hy_gt, hy_lt⟩ hyR
    by_cases hy_le : y ≤ δ'
    · have hbdd : BddAbove (Rset ∩ Set.Iic δ') :=
        ⟨1, fun z hz ↦ (h.subset_Icc hz.left).2⟩
      linarith [le_csSup hbdd ⟨hyR, hy_le⟩]
    · push Not at hy_le
      have hmem : y ∈ Set.Ioo δ r₂ ∩ Rset := ⟨⟨lt_of_le_of_lt (le_max_right 0 δ) hy_le, hy_lt⟩, hyR⟩
      rw [hgap] at hmem; exact hmem

/-- Cumulative Riemann-to-Lebesgue identity at points $r \in \mathcal{R}$:
$\int_{[0, r]} f(N(r'))\,\mathrm{d}r' =
  \int_X f(R(x))\,\mathbf{1}_{[R(x) \le r]}\,\mathrm{d}\mu(x)$. -/
theorem setIntegral_nextRank_Icc_eq_indicator {μ : Measure X} [IsProbabilityMeasure μ]
    {Rset : Set ℝ} {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX)
    {f : ℝ → ℝ} (hf : Measurable f) {r : ℝ} (hr : r ∈ Rset) :
    ∫ r' in Set.Icc 0 r, f (nextRank Rset r') =
      ∫ x, {x' | minRank Rset OX x' ≤ r}.indicator (f ∘ minRank Rset OX) x ∂μ := by
  have hr_sub := h.subset_Icc hr
  have hIcc : Set.Icc 0 r = Set.Icc 0 1 ∩ Set.Iic r := by
    ext r'; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun ⟨h0, hle⟩ ↦ ⟨⟨h0, le_trans hle hr_sub.2⟩, hle⟩, fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩⟩
  calc ∫ r' in Set.Icc 0 r, f (nextRank Rset r')
      = ∫ r' in Set.Icc 0 1 ∩ Set.Iic r, f (nextRank Rset r') := by rw [hIcc]
    _ = ∫ r' in Set.Icc 0 1, (Set.Iic r).indicator (fun r' ↦ f (nextRank Rset r')) r' := by
          rw [setIntegral_indicator measurableSet_Iic]
    _ = ∫ r' in Set.Icc 0 1, (Set.Iic r).indicator f (nextRank Rset r') := by
          refine setIntegral_congr_fun measurableSet_Icc fun r' hr' ↦ ?_
          have hiff : nextRank Rset r' ≤ r ↔ r' ≤ r :=
            nextRank_le_iff h.isClosed_Rset h.subset_Icc h.one_mem hr'.2 hr
          by_cases hle : r' ≤ r
          · rw [Set.indicator_of_mem hle, Set.indicator_of_mem (hiff.mpr hle)]
          · rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem (mt hiff.mp hle)]
    _ = ∫ x, (Set.Iic r).indicator f (minRank Rset OX x) ∂μ :=
          setIntegral_nextRank_eq_integral_minRank h (hf.indicator measurableSet_Iic)
    _ = ∫ x, {x' | minRank Rset OX x' ≤ r}.indicator (f ∘ minRank Rset OX) x ∂μ := rfl

/-- Set-integral form of the cumulative Riemann-to-Lebesgue identity over
$\mathcal{O}_{\mathcal{X}}(r)$ for $r \in \mathcal{R}$. -/
theorem setIntegral_nextRank_Icc_eq_setIntegral_OX {μ : Measure X} [IsProbabilityMeasure μ]
    {Rset : Set ℝ} {OX : ℝ → Set X} (h : IsGrowingMeasureFamily μ Rset OX)
    {f : ℝ → ℝ} (hf : Measurable f) {r : ℝ} (hr : r ∈ Rset) :
    ∫ r' in Set.Icc 0 r, f (nextRank Rset r') =
      ∫ x in OX r, f (minRank Rset OX x) ∂μ := by
  rw [setIntegral_nextRank_Icc_eq_indicator h hf hr, ← OX_eq_minRank_le h hr,
    integral_indicator (h.measurableSet_OX hr)]
  rfl

end GrowingFamily

/-- Unique open-gap endpoints in $\mathcal{R}$ enclosing $r \in [0, 1] \setminus \mathcal{R}$.
-/
theorem existsUnique_gap_endpoints {Rset : Set ℝ} (hcl : IsClosed Rset)
    (hsub : Rset ⊆ Set.Icc 0 1) (h0 : (0 : ℝ) ∈ Rset) (h1 : (1 : ℝ) ∈ Rset)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1 \ Rset) :
    ∃! p : ℝ × ℝ, p.1 ∈ Rset ∧ p.2 ∈ Rset ∧ r ∈ Set.Ioo p.1 p.2 ∧
      Set.Ioo p.1 p.2 ∩ Rset = ∅ := by
  rcases hr with ⟨⟨hr0, hr1⟩, hr_not⟩
  obtain ⟨hr₁R, hr₁_le⟩ := sSup_Rset_inter_Iic_mem hcl hsub h0 hr0
  obtain ⟨hr₂R, hr_le₂⟩ := nextRank_mem_of_le_one hcl hsub h1 hr1
  let r₁ := sSup (Rset ∩ Set.Iic r)
  let r₂ := nextRank Rset r
  have hr₁_lt : r₁ < r := lt_of_le_of_ne hr₁_le fun heq ↦ hr_not (heq ▸ hr₁R)
  have hr_lt₂ : r < r₂ := lt_of_le_of_ne hr_le₂ fun heq ↦ hr_not (heq.symm ▸ hr₂R)
  have hgap : Set.Ioo r₁ r₂ ∩ Rset = ∅ := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hy1, hy2⟩ hyR
    rcases le_or_gt y r with hle | hgt
    · have hbdd : BddAbove (Rset ∩ Set.Iic r) :=
        ⟨1, fun z hz ↦ (hsub hz.left).2⟩
      linarith [le_csSup hbdd ⟨hyR, hle⟩]
    · have hbdd : BddBelow {r' ∈ Rset | r ≤ r'} :=
        ⟨0, fun z hz ↦ (hsub (Set.mem_ofPred_eq.mp hz).1).1⟩
      have hle2 : r₂ ≤ y := csInf_le hbdd ⟨hyR, hgt.le⟩
      linarith
  refine ⟨(r₁, r₂), ⟨hr₁R, hr₂R, ⟨hr₁_lt, hr_lt₂⟩, hgap⟩, ?_⟩
  rintro ⟨r₁', r₂'⟩ ⟨hr₁'R, hr₂'R, ⟨hr₁'_lt, hr_lt₂'⟩, hgap'⟩
  ext <;> dsimp only
  · have hle : r₁' ≤ r₁ := le_csSup ⟨1, fun _ hz ↦ (hsub hz.1).2⟩ ⟨hr₁'R, hr₁'_lt.le⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hmem : r₁ ∈ Set.Ioo r₁' r₂' ∩ Rset := ⟨⟨hlt, lt_trans hr₁_lt hr_lt₂'⟩, hr₁R⟩
      rw [hgap'] at hmem; exact hmem
    · exact heq
  · have hle : r₂ ≤ r₂' := csInf_le ⟨0, fun _ hz ↦ (hsub hz.1).1⟩ ⟨hr₂'R, hr_lt₂'.le⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hmem : r₂ ∈ Set.Ioo r₁' r₂' ∩ Rset := ⟨⟨lt_trans hr₁'_lt hr_lt₂, hlt⟩, hr₂R⟩
      rw [hgap'] at hmem; exact hmem
    · exact heq.symm

/-- Linear interpolation of $g(r) = \int_{[0, r]} f(N(r'))\,\mathrm{d}r'$ across an open gap
$(r_1, r_2)$ disjoint from $\mathcal{R}$: $g(r) = g(r_1) + f(r_2)(r - r_1)$. -/
theorem setIntegral_nextRank_Icc_gap_linear {Rset : Set ℝ} (hcl : IsClosed Rset)
    (hsub : Rset ⊆ Set.Icc 0 1) (h1 : (1 : ℝ) ∈ Rset) {f : ℝ → ℝ}
    {r r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset)
    (hr : r ∈ Set.Ioo r₁ r₂) (hgap : Set.Ioo r₁ r₂ ∩ Rset = ∅)
    (hint : IntegrableOn (fun r' ↦ f (nextRank Rset r')) (Set.Icc 0 r₁) volume) :
    (∫ r' in Set.Icc 0 r, f (nextRank Rset r')) =
      (∫ r' in Set.Icc 0 r₁, f (nextRank Rset r')) + f r₂ * (r - r₁) := by
  have hr₁0 : 0 ≤ r₁ := (hsub hr₁).1
  have hconst : ∀ r' ∈ Set.Ioc r₁ r, f (nextRank Rset r') = f r₂ := by
    intro r' ⟨hr'_gt, hr'_le⟩
    have hr'_lt₂ : r' < r₂ := lt_of_le_of_lt hr'_le hr.2
    have hr'1 : r' ≤ 1 := le_trans hr'_lt₂.le (hsub hr₂).2
    obtain ⟨hmem, hr'_le_N⟩ := nextRank_mem_of_le_one hcl hsub h1 hr'1
    have hN_le₂ : nextRank Rset r' ≤ r₂ :=
      (nextRank_le_iff hcl hsub h1 hr'1 hr₂).mpr hr'_lt₂.le
    rcases lt_or_eq_of_le hN_le₂ with hlt | heq
    · exfalso
      have hbad : nextRank Rset r' ∈ Set.Ioo r₁ r₂ ∩ Rset :=
        ⟨⟨lt_of_lt_of_le hr'_gt hr'_le_N, hlt⟩, hmem⟩
      rw [hgap] at hbad; exact hbad
    · rw [heq]
  have hint_Ioc : IntegrableOn (fun r' ↦ f (nextRank Rset r')) (Set.Ioc r₁ r) volume :=
    IntegrableOn.congr_fun (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun r' hr' ↦ (hconst r' hr').symm) measurableSet_Ioc
  have hunion : Set.Icc 0 r = Set.Icc 0 r₁ ∪ Set.Ioc r₁ r :=
    (Set.Icc_union_Ioc_eq_Icc hr₁0 hr.1.le).symm
  have hdisj : Disjoint (Set.Icc 0 r₁) (Set.Ioc r₁ r) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint hint_Ioc]
  congr 1
  calc ∫ r' in Set.Ioc r₁ r, f (nextRank Rset r')
      = ∫ _ in Set.Ioc r₁ r, f r₂ := setIntegral_congr_fun measurableSet_Ioc hconst
    _ = f r₂ * (r - r₁) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr.1.le, mul_comm]

end RiemannToLebesgue

end Papers.arxiv_2107_00537
