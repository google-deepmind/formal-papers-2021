module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Optimal Portfolio with
   Power Utility of Absolute and Relative Wealth", arXiv:2105.08139 (v2),
   https://arxiv.org/abs/2105.08139. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08139.TerminalUtility
public import PaperLib.Probability.StochasticCalculus.Girsanov

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Novikov
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Girsanov Measure Representation and Expectation Comparison Principles

This module formalizes the Girsanov measure representation of expected terminal utility and the
pointwise-to-expectation comparison principles on an arbitrary filtered probability space
`(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})` carrying an `M`-dimensional
independent filtered continuous Brownian motion `W`, from `arXiv:2105.08139v2` (Andrey
Sarantsev, "Optimal Portfolio with Power Utility of Absolute and Relative Wealth"), Section 3.1
(unnumbered displays between Eqs. (16) and (17)), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.expectedTerminalUtility_eq_girsanov`: Novikov/Girsanov probability
  measure existence, integrability of $\mathcal{U}$, and expectation representation
  $\mathbb{E}[\mathcal{U}] = \mathbb{E}^*\bigl[\exp\int_0^T H(s, \pi(s))\,\mathrm{d}s\bigr]$.
* `Papers.arxiv_2105_08139.expectedTerminalUtility_det_eq_exp`,
  `Papers.arxiv_2105_08139.expectedTerminalUtility_const_eq_exp`: closed-form evaluations for
  deterministic bounded portfolios and constant portfolios in time-homogeneous markets.
* `Papers.arxiv_2105_08139.expectedTerminalUtility_le_of_pointwise_le`,
  `Papers.arxiv_2105_08139.expectedTerminalUtility_lt_of_pointwise_lt`: pointwise Hamiltonian
  dominance and strict constant-portfolio suboptimality principles.

## Source correspondence

* `main.tex` (`arXiv:2105.08139v2`):
  Section 3.1 (unnumbered Girsanov displays between Eqs. (16) and (17)).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

section GirsanovComparison

private lemma exists_bound_terminalHamiltonian {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) :
    ∃ B : ℝ, ∀ (s : ℝ≥0) (ω : Ω),
      |terminalHamiltonian mkt γ γBench ρ s (π s ω)| ≤ B := by
  obtain ⟨Cg, hCg⟩ := mkt.bounded_drift
  obtain ⟨Cr, hCr⟩ := mkt.bounded_rate
  obtain ⟨CA, hCA⟩ := mkt.bounded_cov
  obtain ⟨Cπ, hCπ⟩ := hπ.exists_bound
  choose Cρ hCρ using fun j : Fin k ↦ ((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).2
  let quadBound : ℝ → ℝ := fun Cq ↦ (N : ℝ) * (Cq * max 0 Cg) +
    (1 + (N : ℝ) * Cq) * max 0 Cr +
    (1 / 2 : ℝ) * ((N : ℝ) * (Cq * ((N : ℝ) * (max 0 CA * Cq))))
  let BF : ℝ := |1 - γ| * quadBound (max 0 Cπ) +
    ∑ j : Fin k, |γBench j| * quadBound (max 0 (Cρ j))
  let Cv : ℝ := |1 - γ| * max 0 Cπ + ∑ j : Fin k, |γBench j| * max 0 (Cρ j)
  let BG : ℝ := (N : ℝ) * (Cv * ((N : ℝ) * (max 0 CA * Cv)))
  refine ⟨BF + (1 / 2 : ℝ) * BG, fun s ω ↦ ?_⟩
  rw [terminalHamiltonian_apply, quadHamiltonianSlice_def]
  have hF_le : |quadDriftSlice (mkt.cov s) (mkt.drift s) (mkt.rate s) γ γBench
      (fun j ↦ ρ j s) (π s ω)| ≤ BF := by
    rw [quadDriftSlice_def]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_quadSlice_le (mkt.cov s) (mkt.drift s) (mkt.rate s) (le_max_left 0 CA)
          (le_max_left 0 Cπ)
          (fun i l ↦ (hCA s i l).trans (le_max_right 0 CA))
          (fun i ↦ (hCg s i).trans (le_max_right 0 Cg))
          ((hCr s).trans (le_max_right 0 Cr))
          (fun i ↦ (hCπ s ω i).trans (le_max_right 0 Cπ)))
        (abs_nonneg _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_quadSlice_le (mkt.cov s) (mkt.drift s) (mkt.rate s) (le_max_left 0 CA)
          (le_max_left 0 (Cρ j))
          (fun i l ↦ (hCA s i l).trans (le_max_right 0 CA))
          (fun i ↦ (hCg s i).trans (le_max_right 0 Cg))
          ((hCr s).trans (le_max_right 0 Cr))
          (fun i ↦ (hCρ j s i).trans (le_max_right 0 (Cρ j))))
        (abs_nonneg _)
  have hv_le (s' : ℝ≥0) (i : Fin N) :
      |quadDiffVecSlice γ γBench (fun j ↦ ρ j s') (π s' ω) i| ≤ Cv := by
    rw [quadDiffVecSlice_apply]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hCπ s' ω i).trans (le_max_right 0 Cπ)) (abs_nonneg _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hCρ j s' i).trans (le_max_right 0 (Cρ j))) (abs_nonneg _)
  have hG_le : |quadDiffSlice (mkt.cov s) γ γBench (fun j ↦ ρ j s) (π s ω)| ≤ BG := by
    rw [quadDiffSlice_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |quadDiffVecSlice γ γBench (fun j ↦ ρ j s) (π s ω) i *
          (mkt.cov s).mulVec (quadDiffVecSlice γ γBench (fun j ↦ ρ j s) (π s ω)) i|
        ≤ ∑ _i : Fin N, Cv * ((N : ℝ) * (max 0 CA * Cv)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul (hv_le s i) ?_ (abs_nonneg _) (by positivity)
          simp only [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ l : Fin N, |mkt.cov s i l *
                quadDiffVecSlice γ γBench (fun j ↦ ρ j s) (π s ω) l|
              ≤ ∑ _l : Fin N, max 0 CA * Cv := Finset.sum_le_sum fun l _ ↦ by
                rw [abs_mul]
                exact mul_le_mul ((hCA s i l).trans (le_max_right 0 CA)) (hv_le s l)
                  (abs_nonneg _) (le_max_left 0 CA)
            _ = (N : ℝ) * (max 0 CA * Cv) := by simp
      _ = BG := by simp [BG]
  have hhalf_G : |(1 / 2 : ℝ) * quadDiffSlice (mkt.cov s) γ γBench (fun j ↦ ρ j s) (π s ω)| =
      (1 / 2 : ℝ) * |quadDiffSlice (mkt.cov s) γ γBench (fun j ↦ ρ j s) (π s ω)| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  calc |quadDriftSlice (mkt.cov s) (mkt.drift s) (mkt.rate s) γ γBench (fun j ↦ ρ j s) (π s ω) +
        (1 / 2 : ℝ) * quadDiffSlice (mkt.cov s) γ γBench (fun j ↦ ρ j s) (π s ω)|
      ≤ |quadDriftSlice (mkt.cov s) (mkt.drift s) (mkt.rate s) γ γBench
          (fun j ↦ ρ j s) (π s ω)| +
        |(1 / 2 : ℝ) * quadDiffSlice (mkt.cov s) γ γBench (fun j ↦ ρ j s) (π s ω)| :=
        abs_add_le _ _
    _ = |quadDriftSlice (mkt.cov s) (mkt.drift s) (mkt.rate s) γ γBench
          (fun j ↦ ρ j s) (π s ω)| +
        (1 / 2 : ℝ) * |quadDiffSlice (mkt.cov s) γ γBench (fun j ↦ ρ j s) (π s ω)| := by
        rw [hhalf_G]
    _ ≤ BF + (1 / 2 : ℝ) * BG := by gcongr

private lemma integrableOn_terminalHamiltonian {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) (T : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s ↦ terminalHamiltonian mkt γ γBench ρ s (π s ω))
      (Set.Ioc 0 T) nnvolume := by
  have hmeas_π (i : Fin N) : Measurable (fun s ↦ π s ω i) :=
    ((((isPortfolio_iff ℱ N π).mp hπ.isPortfolio i).mono ℱ.predictable_le_prod).measurable).comp
      (measurable_id.prodMk measurable_const)
  have hρ_meas (j : Fin k) : ∀ i : Fin N, Measurable (fun s ↦ ρ j s i) :=
    ((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).1
  have hmeas_F : Measurable (fun s ↦ terminalDriftTerm mkt γ γBench ρ s (π s ω)) := by
    simp only [terminalDriftTerm_apply, quadDriftSlice_def]
    exact (measurable_const.mul (measurable_quadSlice mkt hmeas_π)).sub
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_quadSlice mkt (hρ_meas j)))
  have hmeas_v (i : Fin N) :
      Measurable (fun s ↦ quadDiffVecSlice γ γBench (fun j ↦ ρ j s) (π s ω) i) := by
    simp only [quadDiffVecSlice_apply]
    exact (measurable_const.mul (hmeas_π i)).sub
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hρ_meas j i))
  have hmeas_G : Measurable (fun s ↦ terminalDiffTerm mkt γ γBench ρ s (π s ω)) := by
    simp only [terminalDiffTerm_apply, quadDiffSlice_def]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (hmeas_v i).mul (Finset.measurable_sum Finset.univ fun l _ ↦
        ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp mkt.measurable_cov)).mul
          (hmeas_v l))
  have hmeas_H : Measurable (fun s ↦ terminalHamiltonian mkt γ γBench ρ s (π s ω)) := by
    simp only [terminalHamiltonian_apply, quadHamiltonianSlice_def,
      ← terminalDriftTerm_apply, ← terminalDiffTerm_apply]
    exact hmeas_F.add (measurable_const.mul hmeas_G)
  obtain ⟨BH, hBH⟩ := exists_bound_terminalHamiltonian mkt γ γBench hρ hπ
  refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    hmeas_H.aestronglyMeasurable BH (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hBH s ω

private lemma stronglyMeasurable_integral_terminalHamiltonian {N M : ℕ}
    (mkt : ContinuousMarket N M) {k : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ} (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) (T : ℝ≥0) :
    StronglyMeasurable (fun ω : Ω ↦
      Real.exp (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume)) := by
  have hH_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ terminalHamiltonian mkt γ γBench ρ s (π s ω)) := by
    have hπ_m (i : Fin N) : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ π p.1 p.2 i) := (isPortfolio_iff ℱ N π).mp hπ.isPortfolio i
    have hg_m (i : Fin N) : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ mkt.drift p.1 i) :=
      (((measurable_pi_apply i).comp mkt.measurable_drift).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable
    have hr_m : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ mkt.rate p.1) :=
      (mkt.measurable_rate.comp ℱ.measurable_fst_predictable).stronglyMeasurable
    have hA_m (i l : Fin N) : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ mkt.cov p.1 i l) :=
      (((measurable_pi_apply l).comp ((measurable_pi_apply i).comp mkt.measurable_cov)).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable
    have hρ_m (j : Fin k) (i : Fin N) : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ ρ j p.1 i) :=
      ((((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).1 i).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable
    have hq_m (q : ℝ≥0 → Ω → Fin N → ℝ)
        (hq : ∀ i, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 i)) :
        StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦
            q p.1 p.2 ⬝ᵥ mkt.drift p.1 + (1 - ∑ i : Fin N, q p.1 p.2 i) * mkt.rate p.1 -
              (1 / 2 : ℝ) * (q p.1 p.2 ⬝ᵥ (mkt.cov p.1).mulVec (q p.1 p.2))) := by
      have h1 : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 ⬝ᵥ mkt.drift p.1) :=
        Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hq i).mul (hg_m i)
      have h2 : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ (1 - ∑ i : Fin N, q p.1 p.2 i) * mkt.rate p.1) :=
        (stronglyMeasurable_const.sub
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hq i)).mul hr_m
      have h3 : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦
            (1 / 2 : ℝ) * (q p.1 p.2 ⬝ᵥ (mkt.cov p.1).mulVec (q p.1 p.2))) :=
        stronglyMeasurable_const.mul
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
            (hq i).mul (Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
              (hA_m i l).mul (hq l)))
      exact (h1.add h2).sub h3
    have hF_m : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ terminalDriftTerm mkt γ γBench ρ p.1 (π p.1 p.2)) := by
      simp only [terminalDriftTerm_apply, quadDriftSlice_def]
      exact (stronglyMeasurable_const.mul (hq_m π hπ_m)).sub
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          stronglyMeasurable_const.mul (hq_m (fun s _ ↦ ρ j s) (hρ_m j)))
    have hv_m (i : Fin N) : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ quadDiffVecSlice γ γBench (fun j ↦ ρ j p.1) (π p.1 p.2) i) := by
      simp only [quadDiffVecSlice_apply]
      exact (stronglyMeasurable_const.mul (hπ_m i)).sub
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          stronglyMeasurable_const.mul (hρ_m j i))
    have hG_m : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ terminalDiffTerm mkt γ γBench ρ p.1 (π p.1 p.2)) := by
      simp only [terminalDiffTerm_apply, quadDiffSlice_def]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (hv_m i).mul (Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
          (hA_m i l).mul (hv_m l))
    have hH_eq : (fun p : ℝ≥0 × Ω ↦ terminalHamiltonian mkt γ γBench ρ p.1 (π p.1 p.2)) =
        fun p : ℝ≥0 × Ω ↦ terminalDriftTerm mkt γ γBench ρ p.1 (π p.1 p.2) +
          (1 / 2 : ℝ) * terminalDiffTerm mkt γ γBench ρ p.1 (π p.1 p.2) := by
      ext p
      rw [terminalHamiltonian_apply, quadHamiltonianSlice_def,
        ← terminalDriftTerm_apply, ← terminalDiffTerm_apply]
    change StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ terminalHamiltonian mkt γ γBench ρ p.1 (π p.1 p.2))
    rw [hH_eq]
    exact hF_m.add (stronglyMeasurable_const.mul hG_m)
  have hint_sm : StronglyMeasurable (fun ω : Ω ↦
      ∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume) :=
    ((isStronglyPredictable_integral_Ioc hH_pred).stronglyAdapted T).mono (ℱ.le T)
  exact Real.continuous_exp.comp_stronglyMeasurable hint_sm

private lemma integral_terminalHamiltonian_le_bound {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) (T : ℝ≥0) :
    ∃ B : ℝ, ∀ ω : Ω,
      ∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume ≤ (T : ℝ) * B := by
  obtain ⟨B, hB⟩ := exists_bound_terminalHamiltonian mkt γ γBench hρ hπ
  refine ⟨B, fun ω ↦ ?_⟩
  have hint_const : IntegrableOn (fun _ : ℝ≥0 ↦ B) (Set.Ioc 0 T) nnvolume :=
    integrableOn_const (by rw [nnvolume_Ioc]; simp)
  have hle := setIntegral_mono (integrableOn_terminalHamiltonian mkt γ γBench hρ hπ T ω)
    hint_const fun s ↦ (le_abs_self _).trans (hB s ω)
  have hvol : nnvolume.real (Set.Ioc 0 T) = (T : ℝ) := by simp [Measure.real_def, nnvolume_Ioc]
  rw [setIntegral_const, hvol, smul_eq_mul] at hle
  exact hle

/-- Girsanov change-of-measure formula for `expectedTerminalUtility`: for any bounded portfolio
`π` and deterministic bounded benchmarks `ρ`, `terminalUtility hW mkt γ γBench ρ T π` is
integrable and its expectation equals the `girsanovMeasure`-expectation of
`exp (∫ s in Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω))`. -/
theorem expectedTerminalUtility_eq_girsanov {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    (T : ℝ≥0) {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π) :
    IsProbabilityMeasure
        (girsanovMeasure P (indepStochasticExp hW (girsanovWeight mkt γ γBench ρ π)) T) ∧
      Integrable (terminalUtility hW mkt γ γBench ρ T π) P ∧
      expectedTerminalUtility hW mkt γ γBench ρ T π =
        ∫ ω, Real.exp (∫ s in Set.Ioc 0 T,
            terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume)
          ∂(girsanovMeasure P
            (indepStochasticExp hW (girsanovWeight mkt γ γBench ρ π)) T) := by
  have : IsProbabilityMeasure P := hW.1
  let θ := girsanovWeight mkt γ γBench ρ π
  have hθ_pred := isStronglyPredictable_girsanovWeight ℱ mkt γ γBench hρ hπ.isPortfolio
  obtain ⟨Kθ, hKθ⟩ := exists_bound_girsanovWeight mkt γ γBench hρ hπ
  have hθ_loc (m : Fin M) : LocallyBrownianIntegrable ℱ P (θ m) :=
    (brownianIntegrable_of_bound (hθ_pred m) (hKθ m)).locallyBrownianIntegrable
  have hNov := hW.martingale_indepStochasticExp_of_bdd_on_Ioc hcW hθ_loc T (K := Kθ)
    (fun m s _ ω ↦ hKθ m s ω)
  have hZ_int : Integrable (indepStochasticExp hW θ T) P :=
    (by simpa using (hNov.1 1 le_rfl).1 : MemLp (indepStochasticExp hW θ T) 1 P).integrable
      le_rfl
  have hZ_nn : 0 ≤ᵐ[P] indepStochasticExp hW θ T :=
    .of_forall fun ω ↦ indepStochasticExp_nonneg hW θ T ω
  have hZ_one : ∫ ω, indepStochasticExp hW θ T ω ∂P = 1 := hNov.2.2.2
  have hProb : IsProbabilityMeasure (girsanovMeasure P (indepStochasticExp hW θ) T) :=
    isProbabilityMeasure_girsanovMeasure hZ_int hZ_nn hZ_one
  obtain ⟨B, hB⟩ := integral_terminalHamiltonian_le_bound mkt γ γBench hρ hπ T
  have hf_sm := stronglyMeasurable_integral_terminalHamiltonian mkt γ γBench hρ hπ T
  have hmul_int : Integrable (fun ω : Ω ↦
      Real.exp (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume) *
        indepStochasticExp hW θ T ω) P :=
    hZ_int.bdd_mul hf_sm.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (hB ω))
  have hae : (fun ω : Ω ↦ terminalUtility hW mkt γ γBench ρ T π ω) =ᵐ[P]
      fun ω ↦ Real.exp (∫ s in Set.Ioc 0 T,
        terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume) *
        indepStochasticExp hW θ T ω :=
    terminalUtility_eq_exp_integral_mul_stochasticExp hW hcW mkt γ γBench hρ T hπ
  have hU_int : Integrable (terminalUtility hW mkt γ γBench ρ T π) P :=
    hmul_int.congr hae.symm
  have hQ_eq :
      ∫ ω, Real.exp (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume)
          ∂(girsanovMeasure P (indepStochasticExp hW θ) T) =
        ∫ ω, indepStochasticExp hW θ T ω * Real.exp (∫ s in Set.Ioc 0 T,
            terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume) ∂P := by
    have hs := setIntegral_girsanovMeasure_eq hZ_int.aestronglyMeasurable.aemeasurable
      hZ_nn MeasurableSet.univ
      (fun ω ↦ Real.exp (∫ s in Set.Ioc 0 T,
        terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume))
    simpa only [setIntegral_univ, smul_eq_mul] using hs
  have hExp_eq :
      expectedTerminalUtility hW mkt γ γBench ρ T π =
        ∫ ω, Real.exp (∫ s in Set.Ioc 0 T,
            terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume)
          ∂(girsanovMeasure P (indepStochasticExp hW θ) T) := by
    rw [expectedTerminalUtility_def, integral_congr_ae hae, hQ_eq]
    exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  exact ⟨hProb, hU_int, hExp_eq⟩

/-- Exact closed-form evaluation of `expectedTerminalUtility` for any deterministic bounded
portfolio `p : ℝ≥0 → Fin N → ℝ`:
$\mathbb{E}[\mathcal{U}(\mathbf{p})] = \exp(\int_0^T H(s, \mathbf{p}(s))\,\mathrm{d}s)$. -/
theorem expectedTerminalUtility_det_eq_exp {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    (T : ℝ≥0) {p : ℝ≥0 → Fin N → ℝ} (hp : IsDeterministicBoundedPortfolio N p) :
    expectedTerminalUtility hW mkt γ γBench ρ T (fun s _ ↦ p s) =
      Real.exp (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (p s) ∂nnvolume) := by
  rcases expectedTerminalUtility_eq_girsanov hW hcW mkt γ γBench hρ T (hp.isBoundedPortfolio ℱ)
    with ⟨hProb, -, hExp⟩
  rw [hExp]
  have : IsProbabilityMeasure
      (girsanovMeasure P
        (indepStochasticExp hW (girsanovWeight mkt γ γBench ρ fun s _ ↦ p s)) T) :=
    hProb
  simp

/-- Exact closed-form evaluation of `expectedTerminalUtility` for a constant portfolio
`p : Fin N → ℝ` in a time-homogeneous market with constant benchmarks `ρ`:
$\mathbb{E}[\mathcal{U}(\mathbf{p})] = \exp\bigl(T \cdot H(0, \mathbf{p})\bigr)$. -/
theorem expectedTerminalUtility_const_eq_exp {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (hmkt_drift : ∀ s : ℝ≥0, mkt.drift s = mkt.drift 0)
    (hmkt_rate : ∀ s : ℝ≥0, mkt.rate s = mkt.rate 0)
    (hmkt_cov : ∀ s : ℝ≥0, mkt.cov s = mkt.cov 0)
    (hρ_const : ∀ (j : Fin k) (s : ℝ≥0), ρ j s = ρ j 0)
    (T : ℝ≥0) (p : Fin N → ℝ) :
    expectedTerminalUtility hW mkt γ γBench ρ T (fun _ _ ↦ p) =
      Real.exp ((T : ℝ) * terminalHamiltonian mkt γ γBench ρ 0 p) := by
  have hρ_det : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j) := fun j ↦
    (isDeterministicBoundedPortfolio_iff _ _).mpr
      ⟨fun i ↦ by
        have heq : (fun s : ℝ≥0 ↦ ρ j s i) = fun _ ↦ ρ j 0 i :=
          funext fun s ↦ by rw [hρ_const j s]
        rw [heq]; exact measurable_const,
      ⟨∑ i : Fin N, |ρ j 0 i|, fun s i ↦ by
        rw [hρ_const j s]
        exact Finset.single_le_sum (fun l _ ↦ abs_nonneg (ρ j 0 l)) (Finset.mem_univ i)⟩⟩
  have hp_det : IsDeterministicBoundedPortfolio N (fun _ : ℝ≥0 ↦ p) :=
    (isDeterministicBoundedPortfolio_iff _ _).mpr
      ⟨fun _ ↦ measurable_const,
      ⟨∑ i : Fin N, |p i|, fun _ i ↦
        Finset.single_le_sum (fun l _ ↦ abs_nonneg (p l)) (Finset.mem_univ i)⟩⟩
  rw [expectedTerminalUtility_det_eq_exp hW hcW mkt γ γBench hρ_det T hp_det]
  have hH_const (s : ℝ≥0) :
      terminalHamiltonian mkt γ γBench ρ s p = terminalHamiltonian mkt γ γBench ρ 0 p := by
    have hρ_s : (fun j ↦ ρ j s) = (fun j ↦ ρ j 0) := funext fun j ↦ hρ_const j s
    simp only [terminalHamiltonian_apply, hmkt_cov s, hmkt_drift s, hmkt_rate s, hρ_s]
  have hvol : nnvolume.real (Set.Ioc 0 T) = (T : ℝ) := by simp [Measure.real_def, nnvolume_Ioc]
  rw [show (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s p ∂nnvolume) =
      ∫ _ in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ 0 p ∂nnvolume from
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hH_const s]
  rw [setIntegral_const, hvol, smul_eq_mul]

/-- General pointwise-to-expectation comparison principle: if a deterministic bounded portfolio
`pOpt` pointwise dominates the Girsanov Hamiltonian `H(s, π(s, ω))` on `(0, T] × Ω` for a bounded
portfolio `π`, then `expectedTerminalUtility hW mkt γ γBench ρ T π ≤
expectedTerminalUtility hW mkt γ γBench ρ T (fun s _ ↦ pOpt s)`. -/
theorem expectedTerminalUtility_le_of_pointwise_le {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    (T : ℝ≥0) {π : ℝ≥0 → Ω → Fin N → ℝ} (hπ : IsBoundedPortfolio ℱ N π)
    {pOpt : ℝ≥0 → Fin N → ℝ} (hpOpt : IsDeterministicBoundedPortfolio N pOpt)
    (hDom : ∀ (s : ℝ≥0) (ω : Ω),
      s ∈ Set.Ioc 0 T →
        terminalHamiltonian mkt γ γBench ρ s (π s ω) ≤
          terminalHamiltonian mkt γ γBench ρ s (pOpt s)) :
    expectedTerminalUtility hW mkt γ γBench ρ T π ≤
      expectedTerminalUtility hW mkt γ γBench ρ T (fun s _ ↦ pOpt s) := by
  have : IsProbabilityMeasure P := hW.1
  rcases expectedTerminalUtility_eq_girsanov hW hcW mkt γ γBench hρ T hπ with
    ⟨hProbπ, -, hExpπ⟩
  have hExpOpt := expectedTerminalUtility_det_eq_exp hW hcW mkt γ γBench hρ T hpOpt
  rw [hExpπ, hExpOpt]
  set IOpt : ℝ := ∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (pOpt s) ∂nnvolume
  have hNonempty : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact absurd (Measure.eq_zero_of_isEmpty P) (IsProbabilityMeasure.ne_zero P)
  let ω₀ : Ω := Classical.arbitrary Ω
  have hIntOpt : IntegrableOn (fun s ↦ terminalHamiltonian mkt γ γBench ρ s (pOpt s))
      (Set.Ioc 0 T) nnvolume :=
    integrableOn_terminalHamiltonian mkt γ γBench hρ (hpOpt.isBoundedPortfolio ℱ) T ω₀
  have hPt (ω : Ω) :
      Real.exp (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume) ≤
        Real.exp IOpt := by
    refine Real.exp_le_exp.mpr ?_
    exact setIntegral_mono_on (integrableOn_terminalHamiltonian mkt γ γBench hρ hπ T ω)
      hIntOpt measurableSet_Ioc fun s hs ↦ hDom s ω hs
  have : IsProbabilityMeasure
      (girsanovMeasure P
        (indepStochasticExp hW (girsanovWeight mkt γ γBench ρ π)) T) :=
    hProbπ
  have hIntLhs : Integrable (fun ω : Ω ↦
      Real.exp (∫ s in Set.Ioc 0 T, terminalHamiltonian mkt γ γBench ρ s (π s ω) ∂nnvolume))
      (girsanovMeasure P (indepStochasticExp hW (girsanovWeight mkt γ γBench ρ π)) T) := by
    obtain ⟨B, hB⟩ := integral_terminalHamiltonian_le_bound mkt γ γBench hρ hπ T
    exact Integrable.of_bound
      (stronglyMeasurable_integral_terminalHamiltonian mkt γ γBench hρ hπ T).aestronglyMeasurable
      (Real.exp ((T : ℝ) * B))
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (hB ω))
  simpa using integral_mono hIntLhs (integrable_const (Real.exp IOpt)) hPt

/-- Strict suboptimality comparison for constant portfolios in a time-homogeneous market with
positive horizon `T > 0`. -/
theorem expectedTerminalUtility_lt_of_pointwise_lt {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (hmkt_drift : ∀ s : ℝ≥0, mkt.drift s = mkt.drift 0)
    (hmkt_rate : ∀ s : ℝ≥0, mkt.rate s = mkt.rate 0)
    (hmkt_cov : ∀ s : ℝ≥0, mkt.cov s = mkt.cov 0)
    (hρ_const : ∀ (j : Fin k) (s : ℝ≥0), ρ j s = ρ j 0)
    {T : ℝ≥0} (hT : 0 < T) {p pOpt : Fin N → ℝ}
    (hLt : terminalHamiltonian mkt γ γBench ρ 0 p <
      terminalHamiltonian mkt γ γBench ρ 0 pOpt) :
    expectedTerminalUtility hW mkt γ γBench ρ T (fun _ _ ↦ p) <
      expectedTerminalUtility hW mkt γ γBench ρ T (fun _ _ ↦ pOpt) := by
  have h1 := expectedTerminalUtility_const_eq_exp hW hcW mkt γ γBench ρ hmkt_drift hmkt_rate
    hmkt_cov hρ_const T p
  have h2 := expectedTerminalUtility_const_eq_exp hW hcW mkt γ γBench ρ hmkt_drift hmkt_rate
    hmkt_cov hρ_const T pOpt
  rw [h1, h2]
  have hT_pos : (0 : ℝ) < (T : ℝ) := hT
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hLt hT_pos)

end GirsanovComparison

end Papers.arxiv_2105_08139

end
