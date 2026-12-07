module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.Discrepancy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Continuity of the 1-Wasserstein Distance with Respect to the Discrepancy Distance

This module formalizes the Appendix of Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`,
`\section*{Appendix: Continuity of $W_1$ w.r.t. $\mathrm{dist}_{\mathrm{disc}}$}`), proved under
standard Lean axioms:

1. **Finite Besicovitch disjoint-ball exhaustion
   (`exists_finset_disjoint_closedBall_measure_compl_le`)**: iterating
   `Besicovitch.exist_finset_disjoint_balls_large_measure` on a finite-dimensional normed space to
   cover all but `η` of a set `s` under a finite measure `μ` by finitely many pairwise disjoint
   closed balls of positive radius at most `δ₁`.
2. **Quantitative `W₁` bound from `discrepancyDist`
   (`wassersteinEDist_toReal_le_of_discrepancyDist_lt`)**: for probability measures `μ, ν` on
   `EuclideanSpace ℝ (Fin d)` supported in `Metric.closedBall 0 R`, decomposing
   Kantorovich–Rubinstein test functions `f` (`1`-Lipschitz with `f 0 = 0`) into the complement
   and union of the Besicovitch balls (`A + B` estimate) to obtain
   `(TauCeti.wassersteinEDist 1 μ ν).toReal ≤ ε` whenever `discrepancyDist μ ν < δ₂`.
3. **Sequential continuity and weak convergence
   (`tendsto_wassersteinEDist_toReal_of_tendsto_discrepancyDist`,
   `tendsto_wassersteinSpace_of_tendsto_discrepancyDist`,
   `tendsto_probabilityMeasure_of_tendsto_discrepancyDist`)**: for sequences of probability
   measures uniformly supported in `Metric.closedBall 0 R`, convergence in `discrepancyDist`
   implies convergence in `TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))` and weak
   convergence in `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))`.

## Main declarations

* `hasFiniteMoment_one_of_compl_closedBall_eq_zero`
* `wassersteinEDist_toReal_le_of_discrepancyDist_lt`
* `tendsto_wassersteinEDist_toReal_of_tendsto_discrepancyDist`
* `tendsto_wassersteinSpace_of_tendsto_discrepancyDist`
* `tendsto_probabilityMeasure_of_tendsto_discrepancyDist`

## Source correspondence

* Appendix (`\section*{Appendix: Continuity of W_1 w.r.t. dist_disc}`, `main.tex:1246-1289`):
  `Papers.arxiv_2110_08099.wassersteinEDist_toReal_le_of_discrepancyDist_lt`,
  `Papers.arxiv_2110_08099.tendsto_wassersteinSpace_of_tendsto_discrepancyDist`,
  `Papers.arxiv_2110_08099.tendsto_probabilityMeasure_of_tendsto_discrepancyDist`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_08099

private lemma exists_finset_disjoint_closedBall_measure_compl_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (s : Set E)
    {δ₁ η : ℝ} (hδ₁ : 0 < δ₁) (hη : 0 < η) :
    ∃ t : Finset (E × ℝ),
      (∀ p ∈ t, p.1 ∈ s ∧ 0 < p.2 ∧ p.2 ≤ δ₁) ∧
      (t : Set (E × ℝ)).PairwiseDisjoint (fun p ↦ Metric.closedBall p.1 p.2) ∧
      μ (s \ ⋃ p ∈ t, Metric.closedBall p.1 p.2) ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)
  let P : Finset (E × ℝ) → Prop := fun t ↦
    (∀ p ∈ t, p.1 ∈ s ∧ 0 < p.2 ∧ p.2 ≤ δ₁) ∧
      (t : Set (E × ℝ)).PairwiseDisjoint (fun p ↦ Metric.closedBall p.1 p.2)
  have hstep : ∀ t : Finset (E × ℝ), P t → ∃ u : Finset (E × ℝ), P u ∧
      μ (s \ ⋃ p ∈ u, Metric.closedBall p.1 p.2) ≤
        (N : ℝ≥0∞) / (N + 1) * μ (s \ ⋃ p ∈ t, Metric.closedBall p.1 p.2) := by
    intro t ht
    set B : Set E := ⋃ p ∈ t, Metric.closedBall p.1 p.2 with hB
    have hB_closed : IsClosed B := isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
    set s' : Set E := s \ B
    have hex_r : ∀ x ∈ s', ∃ r : ℝ,
        0 < r ∧ r ≤ min δ₁ 1 ∧ Disjoint B (Metric.closedBall x r) := by
      intro x hx
      rcases eq_empty_or_nonempty B with hBe | hBne
      · exact ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, le_rfl, by simp [hBe]⟩
      · have hinf : 0 < Metric.infDist x B :=
          (hB_closed.notMem_iff_infDist_pos hBne).mp ((mem_sdiff x).mp hx).2
        refine ⟨min (Metric.infDist x B / 2) (min δ₁ 1),
          lt_min (half_pos hinf) (lt_min hδ₁ zero_lt_one), min_le_right _ _, ?_⟩
        rw [disjoint_comm]
        exact Metric.disjoint_closedBall_of_lt_infDist
          ((min_le_left _ _).trans_lt (half_lt_self hinf))
    choose! r hr using hex_r
    obtain ⟨v, hvs', hμv, hv⟩ :=
      Besicovitch.exist_finset_disjoint_balls_large_measure μ hτ hN s' r
        (fun x hx ↦ (hr x hx).1)
        (fun x hx ↦ (hr x hx).2.1.trans (min_le_right _ _))
    refine ⟨t ∪ v.image (fun x ↦ (x, r x)), ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpt | hpv
      · exact ht.1 p hpt
      · rcases Finset.mem_image.mp hpv with ⟨x, hxv, rfl⟩
        have hxs' : x ∈ s' := hvs' (Finset.mem_coe.mpr hxv)
        exact ⟨((mem_sdiff x).mp hxs').1, (hr x hxs').1,
          (hr x hxs').2.1.trans (min_le_left _ _)⟩
    · simp only [Finset.coe_union, pairwiseDisjoint_union, ht.2, true_and, Finset.coe_image]
      refine ⟨?_, ?_⟩
      · intro p hp q hq hpq
        rcases (mem_image _ _ _).mp hp with ⟨x, hxv, rfl⟩
        rcases (mem_image _ _ _).mp hq with ⟨y, hyv, rfl⟩
        refine hv hxv hyv fun hxy ↦ hpq ?_
        rw [hxy]
      · intro p hp q hq _
        rcases (mem_image _ _ _).mp hq with ⟨x, hxv, rfl⟩
        have hsub : Metric.closedBall p.1 p.2 ⊆ B := by
          rw [hB, ← Finset.set_biUnion_coe]
          exact subset_biUnion_of_mem (u := fun z : E × ℝ ↦ Metric.closedBall z.1 z.2) hp
        exact disjoint_of_subset_left hsub (hr x (hvs' hxv)).2.2
    · convert hμv using 2
      rw [Finset.set_biUnion_union, ← sdiff_sdiff, Finset.set_biUnion_finset_image]
  choose! F hF using hstep
  let u : ℕ → Finset (E × ℝ) := fun n ↦ F^[n] ∅
  have hu_succ : ∀ n : ℕ, u (n + 1) = F (u n) := fun n ↦ by
    simp only [u, Function.comp_apply, Function.iterate_succ']
  have hPu : ∀ n : ℕ, P (u n) := by
    intro n
    induction n with
    | zero =>
      simp [P, u]
    | succ n ih =>
      rw [hu_succ]
      exact (hF (u n) ih).1
  have hmeas : ∀ n : ℕ,
      μ (s \ ⋃ p ∈ u n, Metric.closedBall p.1 p.2) ≤
        ((N : ℝ≥0∞) / (N + 1)) ^ n * μ s := by
    intro n
    induction n with
    | zero =>
      simp [u]
    | succ n ih =>
      rw [hu_succ]
      calc μ (s \ ⋃ p ∈ F (u n), Metric.closedBall p.1 p.2)
          ≤ (N : ℝ≥0∞) / (N + 1) * μ (s \ ⋃ p ∈ u n, Metric.closedBall p.1 p.2) :=
            (hF (u n) (hPu n)).2
        _ ≤ (N : ℝ≥0∞) / (N + 1) * (((N : ℝ≥0∞) / (N + 1)) ^ n * μ s) := by gcongr
        _ = ((N : ℝ≥0∞) / (N + 1)) ^ (n + 1) * μ s := by rw [pow_succ', mul_assoc]
  have htend : Tendsto (fun n : ℕ ↦ ((N : ℝ≥0∞) / (N + 1)) ^ n * μ s) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [ENNReal.div_lt_iff (by simp) (Or.inr (ENNReal.natCast_ne_top N)), one_mul]
        conv_lhs => rw [← add_zero (N : ℝ≥0∞)]
        exact ENNReal.add_lt_add_left (ENNReal.natCast_ne_top N) zero_lt_one))
        (Or.inr (measure_lt_top μ s).ne)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  exact ⟨u n, (hPu n).1, (hPu n).2, (hmeas n).trans hn.le⟩

/-- Any probability measure supported in a closed ball `Metric.closedBall 0 R` has finite first
moment (`TauCeti.HasFiniteMoment 1 μ`). -/
theorem hasFiniteMoment_one_of_compl_closedBall_eq_zero
    {E : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {R : ℝ}
    (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0) :
    TauCeti.HasFiniteMoment 1 μ :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E) Metric.isBounded_closedBall
    (ae_iff.mpr hμ)

/-- **Appendix (`main.tex:1246-1289`)**: for any `R > 0`, `ε > 0`, and probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` supported in `Metric.closedBall 0 R`, there exists `δ₂ > 0` such that
every probability measure `ν` supported in `Metric.closedBall 0 R` with `discrepancyDist μ ν < δ₂`
satisfies `(TauCeti.wassersteinEDist 1 μ ν).toReal ≤ ε`. -/
theorem wassersteinEDist_toReal_le_of_discrepancyDist_lt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hμ : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν],
        ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0 →
        discrepancyDist μ ν < δ₂ →
        (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ ε := by
  set E := EuclideanSpace ℝ (Fin d)
  let BR : Set E := Metric.closedBall (0 : E) R
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_one : ε' ≤ 1 := min_le_right _ _
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  let δ₁ : ℝ := ε' / 6
  let η : ℝ := ε' / (6 * R)
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le_one : δ₁ ≤ 1 := by dsimp [δ₁]; linarith
  have hη_pos : 0 < η := by positivity
  obtain ⟨t, ht_ball, ht_disj, ht_cov⟩ :=
    exists_finset_disjoint_closedBall_measure_compl_le μ BR hδ₁_pos hη_pos
  let δ₂ : ℝ := ε' / (3 * (2 * R + 1) * ((t.card : ℝ) + 1))
  refine ⟨δ₂, by positivity, fun ν _ hν hdisc ↦ ?_⟩
  let U : Set E := ⋃ p ∈ t, Metric.closedBall p.1 p.2
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion t fun _ _ ↦ Metric.isClosed_closedBall.measurableSet
  have hB_meas : ∀ p : E × ℝ, MeasurableSet (Metric.closedBall p.1 p.2) :=
    fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have hμ_compl_U : μ.real Uᶜ ≤ η := by
    have hsub : Uᶜ ⊆ (BR \ U) ∪ BRᶜ := fun x hxU ↦
      by_cases (fun hxB : x ∈ BR ↦ Or.inl ⟨hxB, hxU⟩) (fun hxB ↦ Or.inr hxB)
    have hle : μ Uᶜ ≤ ENNReal.ofReal η := by
      calc μ Uᶜ ≤ μ ((BR \ U) ∪ BRᶜ) := measure_mono hsub
        _ ≤ μ (BR \ U) + μ BRᶜ := measure_union_le _ _
        _ = μ (BR \ U) := by rw [hμ, add_zero]
        _ ≤ ENNReal.ofReal η := ht_cov
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hη_pos.le)
  have hball_diff : ∀ p ∈ t,
      |μ.real (Metric.closedBall p.1 p.2) - ν.real (Metric.closedBall p.1 p.2)| ≤
        discrepancyDist μ ν := by
    intro p hp
    rw [Measure.real_def, Measure.real_def, ← rankMass_def, ← rankMass_def]
    exact abs_rankMass_sub_rankMass_le_discrepancyDist μ ν p.1 (ht_ball p hp).2.1
  have hU_sum (ρ : Measure E) [IsFiniteMeasure ρ] :
      ρ.real U = ∑ p ∈ t, ρ.real (Metric.closedBall p.1 p.2) := by
    rw [Measure.real_def, measure_biUnion_finset ht_disj (fun p _ ↦ hB_meas p),
      ENNReal.toReal_sum (fun p _ ↦ measure_ne_top ρ _)]
    rfl
  have hcompl_add (ρ : Measure E) [IsProbabilityMeasure ρ] :
      ρ.real U + ρ.real Uᶜ = 1 := by
    rw [Measure.real_def, Measure.real_def, measure_compl hU_meas (measure_ne_top ρ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    ring
  have hν_compl_U : ν.real Uᶜ ≤ η + (t.card : ℝ) * discrepancyDist μ ν := by
    have h1 := hcompl_add μ
    have h2 := hcompl_add ν
    have hsum_le : ∑ p ∈ t, (μ.real (Metric.closedBall p.1 p.2) -
        ν.real (Metric.closedBall p.1 p.2)) ≤ (t.card : ℝ) * discrepancyDist μ ν := by
      calc ∑ p ∈ t, (μ.real (Metric.closedBall p.1 p.2) - ν.real (Metric.closedBall p.1 p.2))
          ≤ ∑ p ∈ t, |μ.real (Metric.closedBall p.1 p.2) - ν.real (Metric.closedBall p.1 p.2)| :=
            Finset.sum_le_sum fun p _ ↦ le_abs_self _
        _ ≤ ∑ _ ∈ t, discrepancyDist μ ν := Finset.sum_le_sum hball_diff
        _ = (t.card : ℝ) * discrepancyDist μ ν := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hU_sum μ] at h1
    rw [hU_sum ν] at h2
    rw [Finset.sum_sub_distrib] at hsum_le
    linarith
  have hmμ := hasFiniteMoment_one_of_compl_closedBall_eq_zero hμ
  have hmν := hasFiniteMoment_one_of_compl_closedBall_eq_zero hν
  have hKR := TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hmμ hmν (0 : E)
  have hW_le : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal ε' := by
    rw [hKR]
    refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
    have hf_BR : ∀ x ∈ BR, |f x| ≤ R := by
      intro x hx
      have h1 : |f x - f 0| ≤ dist x 0 := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x 0
      rw [hf0, sub_zero] at h1
      exact h1.trans (Metric.mem_closedBall.mp hx)
    have hf_ae (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : ρ BRᶜ = 0) :
        ∀ᵐ x ∂ρ, |f x| ≤ R := by
      filter_upwards [ae_iff.mpr hρ] with x hx
      exact hf_BR x hx
    have hsplit (ρ : Measure E) [IsProbabilityMeasure ρ] (hf_int : Integrable f ρ) :
        ∫ x, f x ∂ρ = (∫ x in Uᶜ, f x ∂ρ) + ∫ x in U, f x ∂ρ := by
      rw [← integral_add_compl hU_meas hf_int, add_comm]
    have hf_int_μ : Integrable f μ := hmμ.integrable_of_lipschitzWith hf
    have hf_int_ν : Integrable f ν := hmν.integrable_of_lipschitzWith hf
    have hA_μ : ∫ x in Uᶜ, f x ∂μ ≤ μ.real Uᶜ * R := by
      calc ∫ x in Uᶜ, f x ∂μ
          ≤ ∫ _ in Uᶜ, R ∂μ :=
            setIntegral_mono_ae hf_int_μ.integrableOn
              (integrableOn_const (hs := measure_ne_top μ _))
              ((hf_ae μ hμ).mono fun x hx ↦ (le_abs_self (f x)).trans hx)
        _ = μ.real Uᶜ * R := by rw [setIntegral_const, smul_eq_mul]
    have hA_ν : -∫ x in Uᶜ, f x ∂ν ≤ ν.real Uᶜ * R := by
      calc -∫ x in Uᶜ, f x ∂ν
          = ∫ x in Uᶜ, (-f x) ∂ν := (integral_neg f).symm
        _ ≤ ∫ _ in Uᶜ, R ∂ν :=
            setIntegral_mono_ae hf_int_ν.neg.integrableOn
              (integrableOn_const (hs := measure_ne_top ν _))
              ((hf_ae ν hν).mono fun x hx ↦ (neg_le_abs (f x)).trans hx)
        _ = ν.real Uᶜ * R := by rw [setIntegral_const, smul_eq_mul]
    have hA : (∫ x in Uᶜ, f x ∂μ) - ∫ x in Uᶜ, f x ∂ν ≤
        2 * R * η + R * (t.card : ℝ) * discrepancyDist μ ν := by
      have hD_nonneg : 0 ≤ discrepancyDist μ ν := discrepancyDist_nonneg μ ν
      nlinarith
    have hB_term : ∀ p ∈ t,
        (∫ x in Metric.closedBall p.1 p.2, f x ∂μ) -
          (∫ x in Metric.closedBall p.1 p.2, f x ∂ν) ≤
          (μ.real (Metric.closedBall p.1 p.2) + ν.real (Metric.closedBall p.1 p.2)) * δ₁ +
            (R + δ₁) * discrepancyDist μ ν := by
      intro p hp
      let Bp : Set E := Metric.closedBall p.1 p.2
      by_cases hdisj : Disjoint Bp BR
      · have hμBp : μ Bp = 0 := measure_mono_null hdisj.subset_compl_right hμ
        have hνBp : ν Bp = 0 := measure_mono_null hdisj.subset_compl_right hν
        rw [setIntegral_measure_zero f hμBp, setIntegral_measure_zero f hνBp, sub_self]
        have h1 : 0 ≤ (μ.real Bp + ν.real Bp) * δ₁ :=
          mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hδ₁_pos.le
        have h2 : 0 ≤ (R + δ₁) * discrepancyDist μ ν :=
          mul_nonneg (by linarith) (discrepancyDist_nonneg μ ν)
        linarith
      · obtain ⟨z, hzBp, hzBR⟩ := Set.not_disjoint_iff.mp hdisj
        have hp1_norm : dist p.1 0 ≤ R + δ₁ := by
          have hz1 : dist p.1 z ≤ p.2 := by
            rw [dist_comm]
            exact Metric.mem_closedBall.mp hzBp
          have hz2 : dist z 0 ≤ R := Metric.mem_closedBall.mp hzBR
          have hp2 : p.2 ≤ δ₁ := (ht_ball p hp).2.2
          linarith [dist_triangle p.1 z 0]
        have hfp1 : |f p.1| ≤ R + δ₁ := by
          have h1 : |f p.1 - f 0| ≤ dist p.1 0 := by
            simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul p.1 0
          rw [hf0, sub_zero] at h1
          exact h1.trans hp1_norm
        have hBp_μ : ∫ x in Bp, f x ∂μ ≤ μ.real Bp * (f p.1 + δ₁) := by
          calc ∫ x in Bp, f x ∂μ
              ≤ ∫ _ in Bp, (f p.1 + δ₁) ∂μ :=
                setIntegral_mono_on hf_int_μ.integrableOn
                  (integrableOn_const (hs := measure_ne_top μ _)) (hB_meas p) fun x hx ↦ by
                    have h1 : |f x - f p.1| ≤ dist x p.1 := by
                      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
                        hf.dist_le_mul x p.1
                    have h2 : dist x p.1 ≤ δ₁ :=
                      (Metric.mem_closedBall.mp hx).trans (ht_ball p hp).2.2
                    linarith [(le_abs_self (f x - f p.1)).trans (h1.trans h2)]
            _ = μ.real Bp * (f p.1 + δ₁) := by rw [setIntegral_const, smul_eq_mul]
        have hBp_ν : ν.real Bp * (f p.1 - δ₁) ≤ ∫ x in Bp, f x ∂ν := by
          calc ν.real Bp * (f p.1 - δ₁)
              = ∫ _ in Bp, (f p.1 - δ₁) ∂ν := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ ∫ x in Bp, f x ∂ν :=
                setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
                  hf_int_ν.integrableOn (hB_meas p) fun x hx ↦ by
                    have h1 : |f p.1 - f x| ≤ dist p.1 x := by
                      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
                        hf.dist_le_mul p.1 x
                    have h2 : dist p.1 x ≤ δ₁ := by
                      rw [dist_comm]
                      exact (Metric.mem_closedBall.mp hx).trans (ht_ball p hp).2.2
                    linarith [(le_abs_self (f p.1 - f x)).trans (h1.trans h2)]
        have hdiff_Bp : |μ.real Bp - ν.real Bp| ≤ discrepancyDist μ ν := hball_diff p hp
        have hprod_le : f p.1 * (μ.real Bp - ν.real Bp) ≤ (R + δ₁) * discrepancyDist μ ν := by
          calc f p.1 * (μ.real Bp - ν.real Bp)
              ≤ |f p.1 * (μ.real Bp - ν.real Bp)| := le_abs_self _
            _ = |f p.1| * |μ.real Bp - ν.real Bp| := abs_mul _ _
            _ ≤ (R + δ₁) * discrepancyDist μ ν :=
                mul_le_mul hfp1 hdiff_Bp (abs_nonneg _) (by linarith)
        linarith
    have hU_le_one (ρ : Measure E) [IsProbabilityMeasure ρ] : ρ.real U ≤ 1 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono (by simp) (measure_mono (subset_univ U))).trans_eq
        (by simp [measure_univ])
    have hB : (∫ x in U, f x ∂μ) - ∫ x in U, f x ∂ν ≤
        2 * δ₁ + (R + δ₁) * (t.card : ℝ) * discrepancyDist μ ν := by
      rw [integral_biUnion_finset t (fun p _ ↦ hB_meas p) ht_disj (fun _ _ ↦ hf_int_μ.integrableOn),
        integral_biUnion_finset t (fun p _ ↦ hB_meas p) ht_disj (fun _ _ ↦ hf_int_ν.integrableOn),
        ← Finset.sum_sub_distrib]
      calc ∑ p ∈ t, ((∫ x in Metric.closedBall p.1 p.2, f x ∂μ) -
              (∫ x in Metric.closedBall p.1 p.2, f x ∂ν))
          ≤ ∑ p ∈ t, ((μ.real (Metric.closedBall p.1 p.2) + ν.real (Metric.closedBall p.1 p.2)) *
              δ₁ + (R + δ₁) * discrepancyDist μ ν) := Finset.sum_le_sum hB_term
        _ = (∑ p ∈ t, μ.real (Metric.closedBall p.1 p.2) +
              ∑ p ∈ t, ν.real (Metric.closedBall p.1 p.2)) * δ₁ +
              (t.card : ℝ) * ((R + δ₁) * discrepancyDist μ ν) := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
            ring
        _ = (μ.real U + ν.real U) * δ₁ + (R + δ₁) * (t.card : ℝ) * discrepancyDist μ ν := by
            rw [← hU_sum μ, ← hU_sum ν]
            ring
        _ ≤ (1 + 1) * δ₁ + (R + δ₁) * (t.card : ℝ) * discrepancyDist μ ν := by
            gcongr
            · exact hU_le_one μ
            · exact hU_le_one ν
        _ = 2 * δ₁ + (R + δ₁) * (t.card : ℝ) * discrepancyDist μ ν := by ring
    have hterm1 : 2 * R * η = ε' / 3 := by
      dsimp [η]
      field_simp
      ring
    have hterm2 : 2 * δ₁ = ε' / 3 := by
      dsimp [δ₁]
      ring
    have hterm3 : (2 * R + δ₁) * (t.card : ℝ) * discrepancyDist μ ν ≤ ε' / 3 := by
      have hcard_nonneg : (0 : ℝ) ≤ (t.card : ℝ) := Nat.cast_nonneg _
      have hcard_lt : (t.card : ℝ) ≤ (t.card : ℝ) + 1 := by linarith
      calc (2 * R + δ₁) * (t.card : ℝ) * discrepancyDist μ ν
          ≤ (2 * R + 1) * ((t.card : ℝ) + 1) * δ₂ := by
            refine mul_le_mul (mul_le_mul (by linarith) hcard_lt hcard_nonneg (by linarith))
              hdisc.le (discrepancyDist_nonneg μ ν) (by positivity)
        _ = ε' / 3 := by
            dsimp [δ₂]
            field_simp
    rw [hsplit μ hf_int_μ, hsplit ν hf_int_ν]
    linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_le).trans
    ((ENNReal.toReal_ofReal hε'_pos.le).le.trans hε'_le_ε)

/-- For sequences of probability measures uniformly supported in `Metric.closedBall 0 R`
(`0 < R`) on `EuclideanSpace ℝ (Fin d)`, convergence in `discrepancyDist` implies convergence of
`(TauCeti.wassersteinEDist 1 (μ n) μ₀).toReal` to `0`. -/
theorem tendsto_wassersteinEDist_toReal_of_tendsto_discrepancyDist {d : ℕ}
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {R : ℝ} (hR : 0 < R)
    (hμ : ∀ n, μ n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hμ₀ : μ₀ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (htend : Tendsto (fun n ↦ discrepancyDist (μ n) μ₀) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (TauCeti.wassersteinEDist 1 (μ n) μ₀).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₂, hδ₂, hbound⟩ := wassersteinEDist_toReal_le_of_discrepancyDist_lt hR (half_pos hε) hμ₀
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend δ₂ hδ₂
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdisc : discrepancyDist μ₀ (μ n) < δ₂ := by
    rw [discrepancyDist_comm]
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (discrepancyDist_nonneg (μ n) μ₀)] at h1
    exact h1
  have hW : (TauCeti.wassersteinEDist 1 μ₀ (μ n)).toReal ≤ ε / 2 :=
    hbound (μ n) (hμ n) hdisc
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hW
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hW.trans_lt (half_lt_self hε)

/-- Sequential continuity of the inclusion from uniformly compactly supported probability
measures equipped with `discrepancyDist` into
`TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))`. -/
theorem tendsto_wassersteinSpace_of_tendsto_discrepancyDist {d : ℕ}
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R)
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hμ₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (htend : Tendsto (fun n ↦ discrepancyDist (μ n : Measure (EuclideanSpace ℝ (Fin d)))
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ TauCeti.WassersteinSpace.mk (μ n)
        (hasFiniteMoment_one_of_compl_closedBall_eq_zero (hμ n)))
      atTop
      (𝓝 (TauCeti.WassersteinSpace.mk μ₀
        (hasFiniteMoment_one_of_compl_closedBall_eq_zero hμ₀))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : (fun n ↦ dist
      (TauCeti.WassersteinSpace.mk (μ n) (hasFiniteMoment_one_of_compl_closedBall_eq_zero (hμ n)))
      (TauCeti.WassersteinSpace.mk μ₀ (hasFiniteMoment_one_of_compl_closedBall_eq_zero hμ₀))) =
      fun n ↦ (TauCeti.wassersteinEDist 1 (μ n : Measure (EuclideanSpace ℝ (Fin d)))
        (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
    ext n
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.coe_mk,
      TauCeti.WassersteinSpace.coe_mk]
  rw [hdist]
  exact tendsto_wassersteinEDist_toReal_of_tendsto_discrepancyDist hR hμ hμ₀ htend

/-- Weak convergence in `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))` for uniformly compactly
supported sequences converging in `discrepancyDist`. -/
theorem tendsto_probabilityMeasure_of_tendsto_discrepancyDist {d : ℕ}
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R)
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hμ₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (htend : Tendsto (fun n ↦ discrepancyDist (μ n : Measure (EuclideanSpace ℝ (Fin d)))
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 μ₀) := by
  let w : ℕ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)) := fun n ↦
    TauCeti.WassersteinSpace.mk (μ n) (hasFiniteMoment_one_of_compl_closedBall_eq_zero (hμ n))
  let w₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)) :=
    TauCeti.WassersteinSpace.mk μ₀ (hasFiniteMoment_one_of_compl_closedBall_eq_zero hμ₀)
  have hcoe : (TauCeti.WassersteinSpace.toProbabilityMeasure :
      TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)) →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) ∘ w = μ := by
    ext1 n
    exact TauCeti.WassersteinSpace.coe_mk (μ n) _
  have hcoe0 : TauCeti.WassersteinSpace.toProbabilityMeasure w₀ = μ₀ :=
    TauCeti.WassersteinSpace.coe_mk μ₀ _
  rw [← hcoe, ← hcoe0]
  exact (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto w₀).comp
    (tendsto_wassersteinSpace_of_tendsto_discrepancyDist hR hμ hμ₀ htend)

end Papers.arxiv_2110_08099
