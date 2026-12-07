module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Gopalan, Venkatesh Saligrama,
   Braghadeesh Lakshminarayanan, "Bandit Quickest Changepoint Detection", arXiv:2107.10492 (v3),
   https://arxiv.org/abs/2107.10492. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2107_10492.StoppedDivergence

/-!
# Bandit Quickest Changepoint Detection: Fundamental Detection Delay Lower Bounds

This module formalizes the universal information-theoretic detection delay lower bounds for causal
bandit changepoint detection algorithms in Gopalan, Saligrama, and Lakshminarayanan,
*Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`), including the anytime conditional
detection delay lower bound, the changepoint-at-round-`1` stopping-time lower bound, and the sharp
asymptotic lower bound as $\alpha \to 0^+$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_10492.anytime_detection_delay_lower_bound_lintegral`,
  `anytime_detection_delay_lower_bound`: anytime conditional detection delay lower bounds in
  `ℝ≥0∞` and `ℝ`.
- `Papers.arxiv_2107_10492.excess_delay_one_lower_bound`,
  `detection_delay_lower_bound_lintegral`, `detection_delay_lower_bound`: excess delay and
  stopping-time lower bounds when change occurs at round `1`.
- `Papers.arxiv_2107_10492.asymptotic_detection_delay_lower_bound_lintegral`,
  `asymptotic_detection_delay_lower_bound_eventually`,
  `asymptotic_detection_delay_lower_bound`: sharp asymptotic detection delay lower bounds as
  $\alpha \to 0^+$ with $m(\alpha) / \log(1 / \alpha) \to \infty$.

## Source correspondence

- `bqcd_arxiv.tex:818-824`, `969-993`: Theorem 4, anytime
  conditional detection delay lower bound (`anytime_detection_delay_lower_bound_lintegral`,
  `anytime_detection_delay_lower_bound`; holds for all $m \in \mathbb{N}$, generalizing $m \geq 1$).
- `bqcd_arxiv.tex:239-249`, `826`: Theorem 2, detection delay lower
  bound at changepoint round $\nu = 1$ (`excess_delay_one_lower_bound`,
  `detection_delay_lower_bound_lintegral`, `detection_delay_lower_bound`; holds for all
  $m \in \mathbb{N}$, generalizing $m \geq 1$).
- `bqcd_arxiv.tex:222-225`: Theorem 1 asymptotic lower bound
  (`asymptotic_detection_delay_lower_bound_lintegral`,
  `asymptotic_detection_delay_lower_bound_eventually`,
  `asymptotic_detection_delay_lower_bound`).

## Formalization Notes

None (the binary Kullback–Leibler step in `bqcd_arxiv.tex:979-982` holds directly with the stated
constant $1/20$ via `binaryKLDiv_ge_one_twentieth_log_inv` in `StoppedDivergence.lean`).
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

universe u v

public section

/-! ### Anytime, finite-sample, and asymptotic detection delay lower bounds -/

section DetectionDelayLowerBounds

variable {Θ : Type v} {V A X : Type u} [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace X]

private lemma measurableSet_stoppingTime_lt_stoppedSteps [Countable A]
    [MeasurableSingletonClass A] (D : BanditChangeDetector V A X) (k : ℕ) :
    MeasurableSet[(isStoppingTime_stoppedSteps D).measurableSpace]
      {ω | stoppingTime D ω < (k : WithTop ℕ)} := by
  match k with
  | 0 =>
    convert @MeasurableSet.empty _ (isStoppingTime_stoppedSteps D).measurableSpace using 1
    ext; simp
  | 1 =>
    convert @MeasurableSet.empty _ (isStoppingTime_stoppedSteps D).measurableSpace using 1
    ext ω; simp [not_lt_of_ge (one_le_stoppingTime D ω)]
  | n + 2 =>
    convert (isStoppingTime_stoppedSteps D).measurableSet_le' n using 1
    ext ω; simp only [Set.mem_ofPred_eq, stoppingTime_def]
    cases stoppedSteps D ω with
    | top => simp
    | coe s =>
      rw [← WithTop.coe_one, ← WithTop.coe_add, Nat.cast_withTop,
        WithTop.coe_lt_coe, WithTop.coe_le_coe]; omega

private lemma measurable_postChangePlayCountFin [DecidableEq A] [Countable A]
    [MeasurableSingletonClass A] (D : BanditChangeDetector V A X) (ν : ℕ) (a : A) :
    Measurable (fun ω : TrajSpace V A X ↦ (postChangePlayCountFin D ν a ω : ℝ≥0∞)) := by
  refine measurable_from_nat.comp fun s hs ↦ ?_
  have hm_stop : Measurable (fun ω ↦ (stoppedSteps D ω).untopA) :=
    (isStoppingTime_stoppedSteps D).measurable'.untopA
  have heq : postChangePlayCountFin D ν a ⁻¹' s =
      ⋃ T : ℕ, {ω | (stoppedSteps D ω).untopA = T} ∩
        (fun ω ↦ ∑ n ∈ Finset.Ico (ν - 1) T, if actionAt D n ω = a then 1 else 0) ⁻¹' s := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      postChangePlayCountFin_def]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hT, h⟩ ↦ hT ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun T ↦ (hm_stop (measurableSet_singleton T)).inter <|
    (Finset.measurable_sum _ fun n _ ↦ Measurable.ite
      ((measurable_actionAt D n) (measurableSet_singleton a))
      measurable_const measurable_const) hs

private lemma natCast_le_toENNReal_sub {t : WithTop ℕ} {m ν : ℕ}
    (h : ((ν + m : ℕ) : WithTop ℕ) ≤ t) :
    (m : ℝ≥0∞) ≤ ENat.toENNReal (t - (ν : WithTop ℕ)) := by
  cases t with
  | top =>
    have hsub : (⊤ : WithTop ℕ) - (ν : WithTop ℕ) = ⊤ := by simp
    have hval : ENat.toENNReal ((⊤ : WithTop ℕ) - (ν : WithTop ℕ)) = ⊤ :=
      (congrArg (fun x : WithTop ℕ ↦ ENat.toENNReal x) hsub).trans ENat.toENNReal_top
    exact le_top.trans_eq hval.symm
  | coe k =>
    rw [Nat.cast_withTop, WithTop.coe_le_coe] at h
    have hsub : (k : WithTop ℕ) - (ν : WithTop ℕ) = ((k - ν : ℕ) : WithTop ℕ) :=
      (WithTop.coe_sub (a := k) (b := ν)).symm
    have hval : ENat.toENNReal ((k : WithTop ℕ) - (ν : WithTop ℕ)) = ((k - ν : ℕ) : ℝ≥0∞) :=
      (congrArg (fun x : WithTop ℕ ↦ ENat.toENNReal x) hsub).trans (ENat.toENNReal_coe (k - ν))
    exact (Nat.cast_le.mpr (by omega : m ≤ k - ν)).trans_eq hval.symm

private lemma untopA_eq_toENNReal {t : WithTop ℕ} (ht : t ≠ ⊤) :
    (t.untopA : ℝ≥0∞) = ENat.toENNReal t := by
  cases t with
  | top => exact absurd rfl ht
  | coe d => exact (ENat.toENNReal_coe d).symm

private lemma toENNReal_eq_ofReal_untopA {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENat.toENNReal t = ENNReal.ofReal ((t.untopA : ℝ)) := by
  cases t with
  | top => exact absurd rfl ht
  | coe k => exact (ENat.toENNReal_coe k).trans (ENNReal.ofReal_natCast k).symm

private lemma mul_inv_mul_self_ennreal {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) :
    a * (a⁻¹ * b) = b := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]

private lemma kl_div_le_lintegral_excessDelay [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ)
    (hE0 : noChangeMeasure Pobs θ₀ D {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω} ≠ 0)
    {F : Set (TrajSpace V A X)}
    (hF : MeasurableSet[(isStoppingTime_stoppedSteps D).measurableSpace] F)
    {p₀ α : ℝ} (hα0 : 0 < α) (hαp₀ : α < p₀) (hp₀1 : p₀ < 1)
    (hq : ((noChangeMeasure Pobs θ₀ D)[|{ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}]).real F ≤ α)
    (hp : p₀ ≤
      ((changeMeasure Pobs θ₀ D ν θStar)[|{ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}]).real F) :
    ENNReal.ofReal (binaryKLDiv p₀ α) / maxMarginalKL Pobs θStar θ₀ ≤
      ∫⁻ ω, ENat.toENNReal (excessDelay D ν ω)
        ∂((changeMeasure Pobs θ₀ D ν θStar)[|{ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}]) := by
  classical
  let E_ν : Set (TrajSpace V A X) := {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}
  let P := changeMeasure Pobs θ₀ D ν θStar; let Q := noChangeMeasure Pobs θ₀ D
  have hE_meas := measurableSet_coe_le_stoppingTime_trajFiltration D hν
  have hE_amb : MeasurableSet E_ν := (trajFiltration D).le (ν - 1) E_ν hE_meas
  have hPE0 : P E_ν ≠ 0 :=
    (changeMeasure_eq_noChangeMeasure_of_measurableSet Pobs θ₀ D hν θStar hE_meas).symm ▸ hE0
  have _ : IsProbabilityMeasure (P[|E_ν]) := ProbabilityTheory.cond_isProbabilityMeasure hPE0
  have _ : IsProbabilityMeasure (Q[|E_ν]) := ProbabilityTheory.cond_isProbabilityMeasure hE0
  have hkl_ge : ENNReal.ofReal (binaryKLDiv p₀ α) ≤
      klDiv (stoppedCondLaw P D E_ν) (stoppedCondLaw Q D E_ν) := by
    let mτ := (isStoppingTime_stoppedSteps D).measurableSpace
    let μτ : @Measure _ mτ := stoppedCondLaw P D E_ν
    let ντ : @Measure _ mτ := stoppedCondLaw Q D E_ν
    have hprob_μτ : @IsProbabilityMeasure _ mτ μτ :=
      ⟨by rw [stoppedCondLaw_apply P D E_ν (@MeasurableSet.univ _ mτ), measure_univ]⟩
    have hprob_ντ : @IsProbabilityMeasure _ mτ ντ :=
      ⟨by rw [stoppedCondLaw_apply Q D E_ν (@MeasurableSet.univ _ mτ), measure_univ]⟩
    have hμF : μτ F = (P[|E_ν]) F := stoppedCondLaw_apply P D E_ν hF
    have hνF : ντ F = (Q[|E_ν]) F := stoppedCondLaw_apply Q D E_ν hF
    by_cases hQF0 : (Q[|E_ν]) F = 0
    · have hPF0 : (P[|E_ν]) F ≠ 0 := fun h0 ↦ by
        rw [measureReal_def, h0, ENNReal.toReal_zero] at hp; linarith
      have hnot_ac : ¬ (@Measure.AbsolutelyContinuous _ mτ μτ ντ) := fun hac ↦
        hPF0 (hμF ▸ hac (hνF.trans hQF0))
      rw [@klDiv_of_not_ac _ mτ μτ ντ hnot_ac]; exact le_top
    · have hq_pos : 0 < (Q[|E_ν]).real F := ENNReal.toReal_pos hQF0 (measure_ne_top _ _)
      have hνr : @Measure.real _ mτ ντ F = (Q[|E_ν]).real F := by
        rw [measureReal_def, measureReal_def, hνF]
      have hμr : @Measure.real _ mτ μτ F = (P[|E_ν]).real F := by
        rw [measureReal_def, measureReal_def, hμF]
      refine (ENNReal.ofReal_le_ofReal (binaryKLDiv_mono_of_le hq_pos hq hαp₀.le hp₀1 hp
        measureReal_le_one)).trans ?_
      rw [← hμr, ← hνr]
      exact @ofReal_binaryKLDiv_measureReal_le_klDiv _ mτ μτ ντ hprob_μτ hprob_ντ F hF
        ⟨hνr ▸ hq_pos, hνr ▸ (hq.trans_lt (hαp₀.trans hp₀1))⟩
  by_cases hfin : P ({ω | stoppingTime D ω = ⊤} ∩ E_ν) = 0
  · have hsum_le : klDiv (stoppedCondLaw P D E_ν) (stoppedCondLaw Q D E_ν) ≤
        maxMarginalKL Pobs θStar θ₀ *
          ∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂(P[|E_ν]) := by
      rw [lemma_divergence_cond Pobs θ₀ D hν θStar hE_meas hE0 hfin]
      calc ∑ a : A, marginalKL Pobs θStar θ₀ a *
              ∫⁻ ω, (postChangePlayCountFin D ν a ω : ℝ≥0∞) ∂(P[|E_ν])
          ≤ ∑ a : A, maxMarginalKL Pobs θStar θ₀ *
              ∫⁻ ω, (postChangePlayCountFin D ν a ω : ℝ≥0∞) ∂(P[|E_ν]) :=
            Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_right (le_maxMarginalKL Pobs θStar θ₀ a) bot_le
        _ = maxMarginalKL Pobs θStar θ₀ *
              ∫⁻ ω, (∑ a : A, (postChangePlayCountFin D ν a ω : ℝ≥0∞)) ∂(P[|E_ν]) := by
            rw [← Finset.mul_sum,
              ← lintegral_finsetSum _ fun a _ ↦ measurable_postChangePlayCountFin D ν a]
        _ = maxMarginalKL Pobs θStar θ₀ *
              ∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂(P[|E_ν]) := by
            congr 1
            have hae : ∀ᵐ ω ∂(P[|E_ν]), stoppedSteps D ω ≠ ⊤ := by
              rw [ae_iff]; simp only [not_not, ← stoppingTime_eq_top_iff]
              rw [ProbabilityTheory.cond_apply hE_amb, Set.inter_comm, hfin, mul_zero]
            refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
            have hsum_nat : (∑ a : A, (postChangePlayCountFin D ν a ω : ℝ≥0∞)) =
                ((excessDelay D ν ω).untopA : ℝ≥0∞) := by
              rw [← Nat.cast_sum, sum_postChangePlayCountFin D hν hω]
            have hex_ne : excessDelay D ν ω ≠ ⊤ := by
              rw [excessDelay_def, stoppingTime_def]
              obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hω
              rw [← hs, ← WithTop.coe_one, ← WithTop.coe_add, Nat.cast_withTop, ← WithTop.coe_sub]
              exact WithTop.coe_ne_top
            exact hsum_nat.trans (untopA_eq_toENNReal hex_ne)
    have hbound := hkl_ge.trans hsum_le
    have hbkl_pos : 0 < binaryKLDiv p₀ α :=
      (binaryKLDiv_pos_iff ⟨(hα0.trans hαp₀).le, hp₀1.le⟩ ⟨hα0, hαp₀.trans hp₀1⟩).mpr hαp₀.ne'
    have hof_pos : 0 < ENNReal.ofReal (binaryKLDiv p₀ α) := ENNReal.ofReal_pos.mpr hbkl_pos
    rcases eq_or_ne (maxMarginalKL Pobs θStar θ₀) 0 with hM0 | hM0
    · rw [hM0, zero_mul] at hbound; exact absurd hbound hof_pos.not_ge
    · rcases eq_or_ne (maxMarginalKL Pobs θStar θ₀) ⊤ with hMtop | hMtop
      · rw [hMtop, ENNReal.div_top]; exact bot_le
      · refine (ENNReal.div_le_div_right hbound _).trans_eq ?_
        rw [div_eq_mul_inv, mul_comm (maxMarginalKL Pobs θStar θ₀) _, mul_assoc,
          ENNReal.mul_inv_cancel hM0 hMtop, mul_one]
  · have hStop_meas : MeasurableSet {ω : TrajSpace V A X | stoppingTime D ω = ⊤} := by
      have heq : {ω | stoppingTime D ω = ⊤} =
          ⋂ k : ℕ, {ω | stoppingTime D ω < (k : WithTop ℕ)}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_lt]
        refine ⟨fun h k ↦ h ▸ le_top, fun h ↦ ?_⟩
        cases hs : stoppingTime D ω with
        | top => rfl
        | coe t =>
          have hle := h (t + 1)
          rw [hs, Nat.cast_withTop, WithTop.coe_le_coe] at hle; omega
      exact heq ▸ MeasurableSet.iInter fun k ↦ (measurableSet_stoppingTime_lt D k).compl
    have hcond_ne : (P[|E_ν]) {ω | stoppingTime D ω = ⊤} ≠ 0 := by
      rw [ProbabilityTheory.cond_apply hE_amb, Set.inter_comm]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P E_ν)) hfin
    have htop_int : ∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂(P[|E_ν]) = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞)
          = ⊤ * (P[|E_ν]) {ω | stoppingTime D ω = ⊤} := (ENNReal.top_mul hcond_ne).symm
        _ = ∫⁻ _ in {ω | stoppingTime D ω = ⊤}, (⊤ : ℝ≥0∞) ∂(P[|E_ν]) :=
            (setLIntegral_const _ (⊤ : ℝ≥0∞)).symm
        _ ≤ ∫⁻ ω in {ω | stoppingTime D ω = ⊤}, ENat.toENNReal (excessDelay D ν ω) ∂(P[|E_ν]) := by
            refine setLIntegral_mono' hStop_meas fun ω hω ↦ ?_
            have hex_top : excessDelay D ν ω = ⊤ := by rw [excessDelay_def, hω]; simp
            have hval : ENat.toENNReal (excessDelay D ν ω) = ⊤ :=
              (congrArg (fun x : WithTop ℕ ↦ ENat.toENNReal x) hex_top).trans ENat.toENNReal_top
            exact le_top.trans_eq hval.symm
        _ ≤ ∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂(P[|E_ν]) :=
            setLIntegral_le_lintegral _ _
    rw [htop_int]; exact le_top

private lemma lintegral_toENNReal_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → WithTop ℕ} (hfin : μ {ω | f ω = ⊤} = 0)
    (hint : Integrable (fun ω ↦ ((f ω).untopA : ℝ)) μ) :
    ∫⁻ ω, ENat.toENNReal (f ω) ∂μ = ENNReal.ofReal (∫ ω, ((f ω).untopA : ℝ) ∂μ) := by
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  have hae : ∀ᵐ ω ∂μ, f ω ≠ ⊤ := by rw [ae_iff]; simpa using hfin
  exact lintegral_congr_ae (hae.mono fun _ hω ↦ toENNReal_eq_ofReal_untopA hω)

/-- Anytime conditional detection delay lower bound in `ℝ≥0∞`: for `0 < α ≤ 1 / 10`, `ν ≥ 1`, and
any detector whose conditional false-alarm probability on `{ν ≤ τ}` before `ν + m` is at most `α`,
the conditional Lebesgue integral of `excessDelay D ν` under `changeMeasure Pobs θ₀ D ν θStar` is
at least `min (((1 / 20) * log (1 / α)) / maxMarginalKL Pobs θStar θ₀, m / 2)`. -/
theorem anytime_detection_delay_lower_bound_lintegral [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 10)
    (m : ℕ) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ)
    (hE0 : noChangeMeasure Pobs θ₀ D {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω} ≠ 0)
    (hfa : ((noChangeMeasure Pobs θ₀ D)[|{ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}]).real
      {ω | stoppingTime D ω < ((ν + m : ℕ) : WithTop ℕ)} ≤ α) :
    min (ENNReal.ofReal ((1 / 20 : ℝ) * Real.log (1 / α)) / maxMarginalKL Pobs θStar θ₀)
        (ENNReal.ofReal ((m : ℝ) / 2)) ≤
      ∫⁻ ω, ENat.toENNReal (excessDelay D ν ω)
        ∂((changeMeasure Pobs θ₀ D ν θStar)[|{ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}]) := by
  let E_ν : Set (TrajSpace V A X) := {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}
  let F : Set (TrajSpace V A X) := {ω | stoppingTime D ω < ((ν + m : ℕ) : WithTop ℕ)}
  let P := changeMeasure Pobs θ₀ D ν θStar
  have hPE0 : P E_ν ≠ 0 :=
    (changeMeasure_eq_noChangeMeasure_of_measurableSet Pobs θ₀ D hν θStar
      (measurableSet_coe_le_stoppingTime_trajFiltration D hν)).symm ▸ hE0
  have _ : IsProbabilityMeasure (P[|E_ν]) := ProbabilityTheory.cond_isProbabilityMeasure hPE0
  rcases le_or_gt (1 / 2 : ℝ) ((P[|E_ν]).real F) with hp | hp
  · refine (min_le_left _ _).trans <| (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
      (binaryKLDiv_ge_one_twentieth_log_inv le_rfl (by norm_num) hα0 le_rfl hα1)) _).trans ?_
    exact kl_div_le_lintegral_excessDelay (p₀ := 1 / 2) Pobs θ₀ D hν θStar hE0
      (measurableSet_stoppingTime_lt_stoppedSteps D (ν + m)) hα0
      (hα1.trans_lt (by norm_num)) (by norm_num) hfa hp
  · refine (min_le_right _ _).trans ?_
    have hFc_meas : MeasurableSet Fᶜ := (measurableSet_stoppingTime_lt D (ν + m)).compl
    have hFc_prob : (1 / 2 : ℝ) ≤ (P[|E_ν]).real Fᶜ := by
      have hunion : (P[|E_ν]).real F + (P[|E_ν]).real Fᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hFc_meas, Set.union_compl_self, probReal_univ]
      linarith
    have hFc_enn : ENNReal.ofReal (1 / 2 : ℝ) ≤ (P[|E_ν]) Fᶜ :=
      (ENNReal.ofReal_le_ofReal hFc_prob).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    calc ENNReal.ofReal ((m : ℝ) / 2)
        = (m : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [show (m : ℝ) / 2 = (m : ℝ) * (1 / 2) by ring,
            ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
      _ ≤ (m : ℝ≥0∞) * (P[|E_ν]) Fᶜ := mul_le_mul_of_nonneg_left hFc_enn bot_le
      _ = ∫⁻ _ in Fᶜ, (m : ℝ≥0∞) ∂(P[|E_ν]) := (setLIntegral_const Fᶜ (m : ℝ≥0∞)).symm
      _ ≤ ∫⁻ ω in Fᶜ, ENat.toENNReal (excessDelay D ν ω) ∂(P[|E_ν]) := by
          refine setLIntegral_mono' hFc_meas fun ω hω ↦ ?_
          simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
          exact (natCast_le_toENNReal_sub hω).trans_eq
            (congrArg (fun x : WithTop ℕ ↦ ENat.toENNReal x) (excessDelay_def D ν ω).symm)
      _ ≤ ∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂(P[|E_ν]) := setLIntegral_le_lintegral _ _

/-- Anytime conditional expected detection delay lower bound in `ℝ` under finite positive
`maxMarginalKLReal Pobs θStar θ₀`, conditionally almost surely finite stopping time, and
conditional integrability of `excessDelay D ν`. -/
theorem anytime_detection_delay_lower_bound [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 10)
    (m : ℕ) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ)
    (hkl_pos : 0 < maxMarginalKLReal Pobs θStar θ₀)
    (hkl_fin : maxMarginalKL Pobs θStar θ₀ ≠ ⊤)
    (hE0 : noChangeMeasure Pobs θ₀ D {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω} ≠ 0)
    (hfa : ((noChangeMeasure Pobs θ₀ D)[|{ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}]).real
      {ω | stoppingTime D ω < ((ν + m : ℕ) : WithTop ℕ)} ≤ α)
    (hfin : changeMeasure Pobs θ₀ D ν θStar
      ({ω | stoppingTime D ω = ⊤} ∩ {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}) = 0)
    (hint : Integrable (fun ω ↦ ((excessDelay D ν ω).untopA : ℝ))
      ((changeMeasure Pobs θ₀ D ν θStar)[|{ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}])) :
    min (((1 / 20 : ℝ) * Real.log (1 / α)) / maxMarginalKLReal Pobs θStar θ₀) ((m : ℝ) / 2) ≤
      ∫ ω, ((excessDelay D ν ω).untopA : ℝ)
        ∂((changeMeasure Pobs θ₀ D ν θStar)[|{ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}]) := by
  let E_ν : Set (TrajSpace V A X) := {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω}
  let P := changeMeasure Pobs θ₀ D ν θStar
  have hE_amb : MeasurableSet E_ν :=
    (trajFiltration D).le (ν - 1) E_ν (measurableSet_coe_le_stoppingTime_trajFiltration D hν)
  have hex_top : (P[|E_ν]) {ω | excessDelay D ν ω = ⊤} = 0 := by
    have hsub : {ω | excessDelay D ν ω = ⊤} = {ω | stoppingTime D ω = ⊤} := by
      ext ω; simp only [Set.mem_ofPred_eq, excessDelay_def]
      cases stoppingTime D ω with
      | top => simp
      | coe t => rw [Nat.cast_withTop, ← WithTop.coe_sub]; simp
    rw [hsub, ProbabilityTheory.cond_apply hE_amb, Set.inter_comm, hfin, mul_zero]
  have hlint := anytime_detection_delay_lower_bound_lintegral Pobs θ₀ D hα0 hα1 m hν θStar hE0 hfa
  rw [lintegral_toENNReal_eq_ofReal_integral hex_top hint,
    ← ENNReal.ofReal_toReal hkl_fin, toReal_maxMarginalKL hkl_fin,
    ← ENNReal.ofReal_div_of_pos hkl_pos, ← ENNReal.ofReal_min] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)).mp hlint

/-- Expected excess delay lower bound `𝔼^{(1, θ*)}[τ - 1] ≥ min(((1/20) log(1/α)) / D*, m / 2)`
at changepoint round `ν = 1` for any `(1 + m, α)`-admissible bandit changepoint detector. -/
theorem excess_delay_one_lower_bound [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 10)
    (m : ℕ) (θStar : Θ)
    (hkl_pos : 0 < maxMarginalKLReal Pobs θStar θ₀)
    (hkl_fin : maxMarginalKL Pobs θStar θ₀ ≠ ⊤)
    (hfa : IsFalseAlarmAdmissible Pobs θ₀ D (1 + m) α)
    (hfin : changeMeasure Pobs θ₀ D 1 θStar {ω | stoppingTime D ω = ⊤} = 0)
    (hint : Integrable (fun ω ↦ ((excessDelay D 1 ω).untopA : ℝ))
      (changeMeasure Pobs θ₀ D 1 θStar)) :
    min (((1 / 20 : ℝ) * Real.log (1 / α)) / maxMarginalKLReal Pobs θStar θ₀) ((m : ℝ) / 2) ≤
      ∫ ω, ((excessDelay D 1 ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ D 1 θStar) := by
  have huniv : {ω : TrajSpace V A X | ((1 : ℕ) : WithTop ℕ) ≤ stoppingTime D ω} = Set.univ :=
    Set.eq_univ_of_forall (one_le_stoppingTime D)
  have h := anytime_detection_delay_lower_bound Pobs θ₀ D hα0 hα1 m le_rfl θStar hkl_pos hkl_fin
    (by rw [huniv, measure_univ]; exact one_ne_zero)
    (by rw [huniv, ProbabilityTheory.cond_univ]; exact isFalseAlarmAdmissible_iff.mp hfa)
    (by rw [huniv, Set.inter_univ]; exact hfin)
    (by rw [huniv, ProbabilityTheory.cond_univ]; exact hint)
  simpa only [huniv, ProbabilityTheory.cond_univ] using h

/-- Stopping-time lower bound in `ℝ≥0∞` under changepoint at round `1` for any
`(m, α)`-admissible bandit changepoint detector with `0 < α ≤ 1 / 10`. -/
theorem detection_delay_lower_bound_lintegral [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 10)
    (m : ℕ) (θStar : Θ) (hfa : IsFalseAlarmAdmissible Pobs θ₀ D m α) :
    min (ENNReal.ofReal ((1 / 20 : ℝ) * Real.log (1 / α)) / maxMarginalKL Pobs θStar θ₀)
        (ENNReal.ofReal ((m : ℝ) / 2)) ≤
      ∫⁻ ω, ENat.toENNReal (stoppingTime D ω) ∂(changeMeasure Pobs θ₀ D 1 θStar) := by
  let P := changeMeasure Pobs θ₀ D 1 θStar
  let F : Set (TrajSpace V A X) := {ω | stoppingTime D ω < (m : WithTop ℕ)}
  have huniv : {ω : TrajSpace V A X | ((1 : ℕ) : WithTop ℕ) ≤ stoppingTime D ω} = Set.univ :=
    Set.eq_univ_of_forall (one_le_stoppingTime D)
  rcases le_or_gt (1 / 2 : ℝ) (P.real F) with hp | hp
  · refine (min_le_left _ _).trans <| (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
      (binaryKLDiv_ge_one_twentieth_log_inv le_rfl (by norm_num) hα0 le_rfl hα1)) _).trans ?_
    have hkl := kl_div_le_lintegral_excessDelay (p₀ := 1 / 2) Pobs θ₀ D le_rfl θStar
      (by rw [huniv, measure_univ]; exact one_ne_zero)
      (measurableSet_stoppingTime_lt_stoppedSteps D m) hα0
      (hα1.trans_lt (by norm_num : (1 / 10 : ℝ) < 1 / 2))
      (by norm_num : (1 / 2 : ℝ) < 1)
      (by rw [huniv, ProbabilityTheory.cond_univ]; exact isFalseAlarmAdmissible_iff.mp hfa)
      (by rw [huniv, ProbabilityTheory.cond_univ]; exact hp)
    rw [huniv, ProbabilityTheory.cond_univ] at hkl
    have hle : ∀ ω, excessDelay D 1 ω ≤ stoppingTime D ω := fun ω ↦ by
      rw [excessDelay_one, stoppingTime_def]; exact le_self_add
    exact hkl.trans (lintegral_mono fun ω ↦ ENat.toENNReal_mono (hle ω))
  · refine (min_le_right _ _).trans ?_
    have hFc_meas : MeasurableSet Fᶜ := (measurableSet_stoppingTime_lt D m).compl
    have hFc_prob : (1 / 2 : ℝ) ≤ P.real Fᶜ := by
      have hunion : P.real F + P.real Fᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hFc_meas, Set.union_compl_self, probReal_univ]
      linarith
    have hFc_enn : ENNReal.ofReal (1 / 2 : ℝ) ≤ P Fᶜ :=
      (ENNReal.ofReal_le_ofReal hFc_prob).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    calc ENNReal.ofReal ((m : ℝ) / 2)
        = (m : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [show (m : ℝ) / 2 = (m : ℝ) * (1 / 2) by ring,
            ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
      _ ≤ (m : ℝ≥0∞) * P Fᶜ := mul_le_mul_of_nonneg_left hFc_enn bot_le
      _ = ∫⁻ _ in Fᶜ, (m : ℝ≥0∞) ∂P := (setLIntegral_const Fᶜ (m : ℝ≥0∞)).symm
      _ ≤ ∫⁻ ω in Fᶜ, ENat.toENNReal (stoppingTime D ω) ∂P :=
          setLIntegral_mono' hFc_meas fun ω hω ↦
            (ENat.toENNReal_coe m).symm.trans_le (ENat.toENNReal_mono (not_lt.mp hω))
      _ ≤ ∫⁻ ω, ENat.toENNReal (stoppingTime D ω) ∂P := setLIntegral_le_lintegral _ _

/-- Expected stopping-time lower bound
`𝔼^{(1, θ*)}[τ] ≥ min(((1/20) log(1/α)) / max_a D(θ*(a) ‖ θ₀(a)), m / 2)` in `ℝ` for any
`(m, α)`-admissible bandit changepoint detector with `0 < α ≤ 1 / 10`. -/
theorem detection_delay_lower_bound [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 10)
    (m : ℕ) (θStar : Θ)
    (hkl_pos : 0 < maxMarginalKLReal Pobs θStar θ₀)
    (hkl_fin : maxMarginalKL Pobs θStar θ₀ ≠ ⊤)
    (hfa : IsFalseAlarmAdmissible Pobs θ₀ D m α)
    (hfin : changeMeasure Pobs θ₀ D 1 θStar {ω | stoppingTime D ω = ⊤} = 0)
    (hint : Integrable (fun ω ↦ ((stoppingTime D ω).untopA : ℝ))
      (changeMeasure Pobs θ₀ D 1 θStar)) :
    min (((1 / 20 : ℝ) * Real.log (1 / α)) / maxMarginalKLReal Pobs θStar θ₀) ((m : ℝ) / 2) ≤
      ∫ ω, ((stoppingTime D ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ D 1 θStar) := by
  have hlint := detection_delay_lower_bound_lintegral Pobs θ₀ D hα0 hα1 m θStar hfa
  rw [lintegral_toENNReal_eq_ofReal_integral hfin hint,
    ← ENNReal.ofReal_toReal hkl_fin, toReal_maxMarginalKL hkl_fin,
    ← ENNReal.ofReal_div_of_pos hkl_pos, ← ENNReal.ofReal_min] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)).mp hlint

private lemma eventually_lintegral_excessDelay_div_log_ge [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ) {m : ℝ → ℕ}
    (hm : Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop)
    {D : ℝ → BanditChangeDetector V A X}
    (hfa : ∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (D α) (m α) α)
    {δ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hB : 0 < B) :
    ∀ᶠ α : ℝ in 𝓝[>] 0,
      min (ENNReal.ofReal ((1 - δ) * (1 - 2 * δ)) / maxMarginalKL Pobs θStar θ₀)
          (ENNReal.ofReal ((1 - δ) * B)) ≤
        (∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω)
          ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
          ENNReal.ofReal (Real.log (1 / α)) := by
  have hlog_top : Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  let Cδ : ℝ := (1 - δ) * Real.log (1 - δ) + δ * Real.log δ - Real.log 2
  have hIoo : Set.Ioo (0 : ℝ) (δ / 2) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (δ / 2), Iio_mem_nhds (half_pos hδ0), fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hIoo, hfa, hlog_top.eventually_ge_atTop 1,
    hlog_top.eventually_ge_atTop ((|Cδ| + 1) / δ),
    hm.eventually_ge_atTop (ν + B / δ + 1)] with α ⟨hα0, hαδ2⟩ hfaα hlog1 hlogC hmα
  have hαδ : α < δ := hαδ2.trans (half_lt_self hδ0)
  have hlog_pos : 0 < Real.log (1 / α) := zero_lt_one.trans_le hlog1
  have hfa_le : (noChangeMeasure Pobs θ₀ (D α)).real
      {ω | stoppingTime (D α) ω < (m α : WithTop ℕ)} ≤ α :=
    isFalseAlarmAdmissible_iff.mp hfaα
  have hm_gt_ν : ν < m α := by
    have h1 : (ν : ℝ) < (m α : ℝ) := by
      have hmul := (le_div_iff₀ hlog_pos).mp hmα
      have hBδ : 0 < B / δ := div_pos hB hδ0
      have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
      nlinarith
    exact_mod_cast h1
  let E_ν : Set (TrajSpace V A X) := {ω | (ν : WithTop ℕ) ≤ stoppingTime (D α) ω}
  let P := changeMeasure Pobs θ₀ (D α) ν θStar
  let Q := noChangeMeasure Pobs θ₀ (D α)
  have hE_meas := measurableSet_coe_le_stoppingTime_trajFiltration (D α) hν
  have hE_amb : MeasurableSet E_ν := (trajFiltration (D α)).le (ν - 1) E_ν hE_meas
  have hEc_le : Q.real E_νᶜ ≤ α := by
    have hsub : E_νᶜ ⊆ {ω | stoppingTime (D α) ω < (m α : WithTop ℕ)} := fun ω hω ↦
      (not_le.mp hω).trans_le (WithTop.coe_le_coe.mpr hm_gt_ν.le)
    exact (measureReal_mono hsub).trans hfa_le
  have hQE_ge : 1 - α ≤ Q.real E_ν := by
    have hunion : Q.real E_ν + Q.real E_νᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hE_amb.compl, Set.union_compl_self,
        probReal_univ]
    linarith
  have hQE_pos : 0 < Q.real E_ν := by linarith
  have hQE0 : Q E_ν ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hQE_pos; linarith
  have hPE_eq : P E_ν = Q E_ν :=
    changeMeasure_eq_noChangeMeasure_of_measurableSet Pobs θ₀ (D α) hν θStar hE_meas
  have hPE_ge : ENNReal.ofReal (1 - δ) ≤ P E_ν :=
    (ENNReal.ofReal_le_ofReal (by linarith : 1 - δ ≤ Q.real E_ν)).trans_eq
      ((ENNReal.ofReal_toReal (measure_ne_top Q E_ν)).trans hPE_eq.symm)
  let F : Set (TrajSpace V A X) := {ω | stoppingTime (D α) ω < (m α : WithTop ℕ)}
  let β : ℝ := α / (1 - α)
  have h1α_pos : 0 < 1 - α := by linarith
  have hβ0 : 0 < β := div_pos hα0 h1α_pos
  have hβ_lt : β < 1 - δ := by
    rw [div_lt_iff₀ h1α_pos]; nlinarith
  have hq_cond : (Q[|E_ν]).real F ≤ β := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hE_amb, ENNReal.toReal_mul,
      ENNReal.toReal_inv, inv_mul_eq_div]
    exact div_le_div₀ hα0.le
      ((ENNReal.toReal_mono (measure_ne_top Q F) (measure_mono Set.inter_subset_right)).trans
        hfa_le)
      h1α_pos (measureReal_def (μ := Q) (s := E_ν) ▸ hQE_ge)
  have hlint_split : P E_ν * ∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω) ∂(P[|E_ν]) ≤
      ∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω) ∂P := by
    have heq_cond : ∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω) ∂(P[|E_ν]) =
        (P E_ν)⁻¹ * ∫⁻ ω in E_ν, ENat.toENNReal (excessDelay (D α) ν ω) ∂P := by
      rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    exact (congrArg (P E_ν * ·) heq_cond).trans
      (mul_inv_mul_self_ennreal (hPE_eq ▸ hQE0) (measure_ne_top P E_ν)) |>.le.trans
      (setLIntegral_le_lintegral E_ν _)
  have hcond_ge :
      min (ENNReal.ofReal ((1 - 2 * δ) * Real.log (1 / α)) / maxMarginalKL Pobs θStar θ₀)
          (ENNReal.ofReal (B * Real.log (1 / α))) ≤
        ∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω) ∂(P[|E_ν]) := by
    have _ : IsProbabilityMeasure (P[|E_ν]) :=
      ProbabilityTheory.cond_isProbabilityMeasure (hPE_eq ▸ hQE0)
    rcases le_or_gt (1 - δ) ((P[|E_ν]).real F) with hp | hp
    · refine (min_le_left _ _).trans ?_
      have hbkl : (1 - 2 * δ) * Real.log (1 / α) ≤ binaryKLDiv (1 - δ) β := by
        rw [binaryKLDiv_def, sub_sub_cancel]
        have h1β_pos : 0 < 1 - β := by linarith
        have hlog_div1 : Real.log ((1 - δ) / β) =
            Real.log (1 - δ) + Real.log (1 / α) + Real.log (1 - α) := by
          rw [Real.log_div (by linarith) hβ0.ne', Real.log_div hα0.ne' h1α_pos.ne',
            one_div, Real.log_inv]; ring
        have hlog_div2 : Real.log δ ≤ Real.log (δ / (1 - β)) := by
          rw [Real.log_div hδ0.ne' h1β_pos.ne']
          linarith [Real.log_nonpos h1β_pos.le (by linarith : 1 - β ≤ 1)]
        have hlog_1α : -Real.log 2 ≤ Real.log (1 - α) := by
          have : (1 / 2 : ℝ) ≤ 1 - α := by linarith
          have h := Real.log_le_log (by norm_num) this
          rwa [one_div, Real.log_inv] at h
        have hC_ge : -|Cδ| ≤ (1 - δ) * Real.log (1 - δ) + δ * Real.log δ - Real.log 2 :=
          neg_abs_le Cδ
        have hδlog : |Cδ| + 1 ≤ Real.log (1 / α) * δ := (div_le_iff₀ hδ0).mp hlogC
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        rw [hlog_div1]
        nlinarith [mul_le_mul_of_nonneg_left hlog_div2 hδ0.le,
          mul_le_mul_of_nonneg_left hlog_1α (by linarith : 0 ≤ 1 - δ)]
      refine (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hbkl) _).trans ?_
      exact kl_div_le_lintegral_excessDelay (p₀ := 1 - δ) Pobs θ₀ (D α) hν θStar hQE0
        (measurableSet_stoppingTime_lt_stoppedSteps (D α) (m α)) hβ0 hβ_lt (by linarith)
        hq_cond hp
    · refine (min_le_right _ _).trans ?_
      have hFc_meas : MeasurableSet Fᶜ := (measurableSet_stoppingTime_lt (D α) (m α)).compl
      have hFc_prob : δ ≤ (P[|E_ν]).real Fᶜ := by
        have hunion : (P[|E_ν]).real F + (P[|E_ν]).real Fᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hFc_meas, Set.union_compl_self,
            probReal_univ]
        linarith
      have hFc_enn : ENNReal.ofReal δ ≤ (P[|E_ν]) Fᶜ :=
        (ENNReal.ofReal_le_ofReal hFc_prob).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
      have hm_sub : B * Real.log (1 / α) ≤ ((m α - ν : ℕ) : ℝ) * δ := by
        rw [Nat.cast_sub hm_gt_ν.le]
        have h1 := (le_div_iff₀ hlog_pos).mp hmα
        have h2 : (B / δ) * Real.log (1 / α) = (B * Real.log (1 / α)) / δ := by ring
        have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
        have h3 : (ν : ℝ) + (B * Real.log (1 / α)) / δ ≤ (m α : ℝ) := by nlinarith
        exact (div_le_iff₀ hδ0).mp (by linarith)
      calc ENNReal.ofReal (B * Real.log (1 / α))
          ≤ ENNReal.ofReal (((m α - ν : ℕ) : ℝ) * δ) := ENNReal.ofReal_le_ofReal hm_sub
        _ = ((m α - ν : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ((m α - ν : ℕ) : ℝ≥0∞) * (P[|E_ν]) Fᶜ := mul_le_mul_of_nonneg_left hFc_enn bot_le
        _ = ∫⁻ _ in Fᶜ, ((m α - ν : ℕ) : ℝ≥0∞) ∂(P[|E_ν]) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in Fᶜ, ENat.toENNReal (excessDelay (D α) ν ω) ∂(P[|E_ν]) := by
            refine setLIntegral_mono' hFc_meas fun ω hω ↦ ?_
            simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
            have hω' : ((ν + (m α - ν) : ℕ) : WithTop ℕ) ≤ stoppingTime (D α) ω := by
              rwa [Nat.add_sub_of_le hm_gt_ν.le]
            exact (natCast_le_toENNReal_sub hω').trans_eq
              (congrArg (fun x : WithTop ℕ ↦ ENat.toENNReal x) (excessDelay_def (D α) ν ω).symm)
        _ ≤ ∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω) ∂(P[|E_ν]) := setLIntegral_le_lintegral _ _
  let L := ENNReal.ofReal (Real.log (1 / α))
  have hL0 : L ≠ 0 := (ENNReal.ofReal_pos.mpr hlog_pos).ne'
  have hLtop : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprod_le : ENNReal.ofReal (1 - δ) *
      min (ENNReal.ofReal ((1 - 2 * δ) * Real.log (1 / α)) / maxMarginalKL Pobs θStar θ₀)
          (ENNReal.ofReal (B * Real.log (1 / α))) ≤
      ∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω) ∂P :=
    (mul_le_mul_of_nonneg_left hcond_ge bot_le).trans
      ((mul_le_mul_of_nonneg_right hPE_ge bot_le).trans hlint_split)
  rcases le_total
      (ENNReal.ofReal ((1 - 2 * δ) * Real.log (1 / α)) / maxMarginalKL Pobs θStar θ₀)
      (ENNReal.ofReal (B * Real.log (1 / α))) with hle | hge
  · rw [min_eq_left hle] at hprod_le
    refine (min_le_left _ _).trans (le_trans ?_ (ENNReal.div_le_div_right hprod_le L))
    have h1 : ENNReal.ofReal ((1 - 2 * δ) * Real.log (1 / α)) = ENNReal.ofReal (1 - 2 * δ) * L :=
      ENNReal.ofReal_mul (by linarith)
    have h2 : ENNReal.ofReal ((1 - δ) * (1 - 2 * δ)) =
        ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - 2 * δ) := ENNReal.ofReal_mul (by linarith)
    rw [h1, h2, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    exact le_of_eq <|
      calc ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - 2 * δ) * (maxMarginalKL Pobs θStar θ₀)⁻¹
          = ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - 2 * δ) *
              (maxMarginalKL Pobs θStar θ₀)⁻¹ * (L * L⁻¹) := by
            rw [ENNReal.mul_inv_cancel hL0 hLtop, mul_one]
        _ = ENNReal.ofReal (1 - δ) *
              (ENNReal.ofReal (1 - 2 * δ) * L * (maxMarginalKL Pobs θStar θ₀)⁻¹) * L⁻¹ := by ring
  · rw [min_eq_right hge] at hprod_le
    refine (min_le_right _ _).trans (le_trans ?_ (ENNReal.div_le_div_right hprod_le L))
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - δ), ENNReal.ofReal_mul hB.le, div_eq_mul_inv,
      mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hL0 hLtop, mul_one]

/-- Asymptotic detection delay lower bound in `ℝ≥0∞`: for any changepoint round `ν ≥ 1`,
false-alarm window `m(α)` satisfying `m(α) / log (1 / α) → ∞` as `α → 0⁺`, and detector family
`D(α)` eventually in `𝒟_{m(α), α}`, the `liminf` of the normalized expected excess detection delay
is at least `(maxMarginalKL Pobs θStar θ₀)⁻¹`. -/
theorem asymptotic_detection_delay_lower_bound_lintegral [Fintype A]
    [Nonempty A] [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ)
    {m : ℝ → ℕ} (hm : Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop)
    {D : ℝ → BanditChangeDetector V A X}
    (hfa : ∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (D α) (m α) α) :
    (maxMarginalKL Pobs θStar θ₀)⁻¹ ≤
      Filter.liminf
        (fun α : ℝ ↦
          (∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω)
            ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
            ENNReal.ofReal (Real.log (1 / α)))
        (𝓝[>] 0) := by
  let M := maxMarginalKL Pobs θStar θ₀
  change M⁻¹ ≤ _
  rcases eq_or_ne M ⊤ with hMtop | hMtop
  · simp [hMtop]
  rcases eq_or_ne M 0 with hM0 | hM0
  · rw [show M⁻¹ = ⊤ by simp [hM0], top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have hev := eventually_lintegral_excessDelay_div_log_ge Pobs θ₀ hν θStar hm hfa
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by positivity : (0 : ℝ) < 2 * (r : ℝ) + 1)
    rw [Filter.liminf_eq]
    refine le_sSup ?_
    filter_upwards [hev] with α hα
    refine le_trans ?_ hα
    have hdiv_top : ENNReal.ofReal ((1 - (1 / 4 : ℝ)) * (1 - 2 * (1 / 4 : ℝ))) / M = ⊤ := by
      rw [hM0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
    rw [show maxMarginalKL Pobs θStar θ₀ = M from rfl, hdiv_top, min_top_left,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [NNReal.coe_nonneg r])
  · have hMpos : 0 < M.toReal := ENNReal.toReal_pos hM0 hMtop
    have hstep : ∀ n : ℕ,
        ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 3)) * (1 - 2 * (1 / ((n : ℝ) + 3)))) * M⁻¹ ≤
          Filter.liminf
            (fun α : ℝ ↦
              (∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω)
                ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
                ENNReal.ofReal (Real.log (1 / α)))
            (𝓝[>] 0) := fun n ↦ by
      let δ : ℝ := 1 / ((n : ℝ) + 3)
      have hδ0 : 0 < δ := by positivity
      have hδ1 : δ < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hev := eventually_lintegral_excessDelay_div_log_ge Pobs θ₀ hν θStar hm hfa hδ0 hδ1
        (div_pos one_pos hMpos)
      rw [Filter.liminf_eq]; refine le_sSup ?_
      filter_upwards [hev] with α hα
      refine le_trans (le_min ?_ ?_) hα
      · exact (div_eq_mul_inv (ENNReal.ofReal ((1 - δ) * (1 - 2 * δ))) M).symm.le
      · have hle_real : (1 - δ) * (1 - 2 * δ) ≤ 1 - δ :=
          mul_le_of_le_one_right (by linarith) (by linarith)
        calc ENNReal.ofReal ((1 - δ) * (1 - 2 * δ)) * M⁻¹
            ≤ ENNReal.ofReal (1 - δ) * M⁻¹ :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle_real) bot_le
          _ = ENNReal.ofReal ((1 - δ) * (1 / M.toReal)) := by
              rw [ENNReal.ofReal_mul (by linarith), one_div, ENNReal.ofReal_inv_of_pos hMpos,
                ENNReal.ofReal_toReal hMtop]
    have hlim_real : Tendsto
        (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 3)) * (1 - 2 * (1 / ((n : ℝ) + 3))))
        atTop (𝓝 ((1 - 0) * (1 - 2 * 0))) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; push_cast; ring
      exact (tendsto_const_nhds.sub h0).mul (tendsto_const_nhds.sub (h0.const_mul 2))
    simp only [sub_zero, mul_zero, mul_one] at hlim_real
    have hlim_enn : Tendsto
        (fun n : ℕ ↦
          ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 3)) * (1 - 2 * (1 / ((n : ℝ) + 3)))) * M⁻¹)
        atTop (𝓝 (ENNReal.ofReal 1 * M⁻¹)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 1).comp hlim_real)
        (Or.inr (ENNReal.inv_ne_top.mpr hM0))
    simpa only [ENNReal.ofReal_one, one_mul] using le_of_tendsto' hlim_enn hstep

/-- Eventual real-valued asymptotic detection delay lower bound: for every `ε > 0`, eventually as
`α → 0⁺` under `m(α) / log (1 / α) → ∞` and `(m(α), α)`-admissibility, the normalized expected
excess detection delay is at least `(1 - ε) / maxMarginalKLReal Pobs θStar θ₀`. -/
theorem asymptotic_detection_delay_lower_bound_eventually [Fintype A]
    [Nonempty A] [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ)
    (hkl_pos : 0 < maxMarginalKLReal Pobs θStar θ₀)
    (hkl_fin : maxMarginalKL Pobs θStar θ₀ ≠ ⊤)
    {m : ℝ → ℕ} (hm : Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop)
    {D : ℝ → BanditChangeDetector V A X}
    (hfa : ∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (D α) (m α) α)
    (hfin : ∀ᶠ α : ℝ in 𝓝[>] 0,
      changeMeasure Pobs θ₀ (D α) ν θStar {ω | stoppingTime (D α) ω = ⊤} = 0)
    (hint : ∀ᶠ α : ℝ in 𝓝[>] 0,
      Integrable (fun ω ↦ ((excessDelay (D α) ν ω).untopA : ℝ))
        (changeMeasure Pobs θ₀ (D α) ν θStar))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α : ℝ in 𝓝[>] 0,
      (1 - ε) / maxMarginalKLReal Pobs θStar θ₀ ≤
        (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) / Real.log (1 / α) := by
  have hlog_top : Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  rcases le_or_gt 1 ε with hε1 | hε1
  · filter_upwards [hlog_top.eventually_ge_atTop 1] with α hlog1
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hkl_pos.le).trans
      (div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (zero_lt_one.trans_le hlog1).le)
  · let δ : ℝ := min (ε / 3) (1 / 4)
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hev := eventually_lintegral_excessDelay_div_log_ge Pobs θ₀ hν θStar hm hfa hδ0 hδ1
      (div_pos one_pos hkl_pos)
    filter_upwards [hev, hfin, hint, hlog_top.eventually_ge_atTop 1] with α hα hfinα hintα hlog1
    have hlog_pos : 0 < Real.log (1 / α) := zero_lt_one.trans_le hlog1
    have hex_top : changeMeasure Pobs θ₀ (D α) ν θStar {ω | excessDelay (D α) ν ω = ⊤} = 0 := by
      convert hfinα using 2
      ext ω; simp only [Set.mem_ofPred_eq, excessDelay_def]
      cases stoppingTime (D α) ω with
      | top => simp
      | coe t => rw [Nat.cast_withTop, ← WithTop.coe_sub]; simp
    rw [lintegral_toENNReal_eq_ofReal_integral hex_top hintα,
      ← ENNReal.ofReal_div_of_pos hlog_pos,
      ← ENNReal.ofReal_toReal hkl_fin, toReal_maxMarginalKL hkl_fin,
      ← ENNReal.ofReal_div_of_pos hkl_pos, ← ENNReal.ofReal_min] at hα
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hlog_pos.le)).mp hα
    refine le_trans (le_min ?_ ?_) hreal
    · refine div_le_div_of_nonneg_right ?_ hkl_pos.le
      have hδ_le : δ ≤ ε / 3 := min_le_left _ _
      nlinarith
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith [min_le_left (ε / 3) (1 / 4)]) hkl_pos.le

/-- Real-valued `liminf` asymptotic detection delay lower bound: when the normalized expected
excess delay family is cobounded above (`IsCoboundedUnder (· ≥ ·)`) along `𝓝[>] 0`, its `liminf`
as `α → 0⁺` is at least `1 / maxMarginalKLReal Pobs θStar θ₀`. -/
theorem asymptotic_detection_delay_lower_bound [Fintype A]
    [Nonempty A] [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ)
    (hkl_pos : 0 < maxMarginalKLReal Pobs θStar θ₀)
    (hkl_fin : maxMarginalKL Pobs θStar θ₀ ≠ ⊤)
    {m : ℝ → ℕ} (hm : Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop)
    {D : ℝ → BanditChangeDetector V A X}
    (hfa : ∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (D α) (m α) α)
    (hfin : ∀ᶠ α : ℝ in 𝓝[>] 0,
      changeMeasure Pobs θ₀ (D α) ν θStar {ω | stoppingTime (D α) ω = ⊤} = 0)
    (hint : ∀ᶠ α : ℝ in 𝓝[>] 0,
      Integrable (fun ω ↦ ((excessDelay (D α) ν ω).untopA : ℝ))
        (changeMeasure Pobs θ₀ (D α) ν θStar))
    (hcobdd : IsCoboundedUnder (· ≥ ·) (𝓝[>] 0)
      (fun α : ℝ ↦
        (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) / Real.log (1 / α))) :
    1 / maxMarginalKLReal Pobs θStar θ₀ ≤
      Filter.liminf
        (fun α : ℝ ↦
          (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ)
            ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) / Real.log (1 / α))
        (𝓝[>] 0) := by
  have hstep : ∀ n : ℕ,
      (1 - 1 / ((n : ℝ) + 1)) / maxMarginalKLReal Pobs θStar θ₀ ≤
        Filter.liminf
          (fun α : ℝ ↦
            (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ)
              ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) / Real.log (1 / α))
          (𝓝[>] 0) := fun n ↦
    Filter.le_liminf_of_le hcobdd
      (asymptotic_detection_delay_lower_bound_eventually Pobs θ₀ hν θStar hkl_pos hkl_fin hm hfa
        hfin hint (by positivity))
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) / maxMarginalKLReal Pobs θStar θ₀)
      atTop (𝓝 ((1 - 0) / maxMarginalKLReal Pobs θStar θ₀)) :=
    (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).div_const _
  simpa only [sub_zero] using le_of_tendsto' hlim hstep

end DetectionDelayLowerBounds

end

end Papers.arxiv_2107_10492
