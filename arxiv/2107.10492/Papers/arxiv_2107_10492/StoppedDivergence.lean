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
public import Papers.arxiv_2107_10492.Trajectory

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.Martingale.Convergence
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Bandit Quickest Changepoint Detection: Stopped-Trajectory Kullback–Leibler Divergence

This module formalizes the logarithmic and binary Kullback–Leibler divergence lower bounds and the
exact conditional stopped-trajectory Kullback–Leibler divergence decomposition for causal bandit
changepoint detection algorithms in Gopalan, Saligrama, and Lakshminarayanan,
*Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_10492.lemma_logineq_iff`, `lemma_logineq_counterexample`,
  `lemma_logineq_repaired`, `binaryKLDiv_mono_of_le`, `binaryKLDiv_ge_one_twentieth_log_inv`:
  sharp domain characterization, near-$0.1$ counterexample, repaired constant, joint monotonicity,
  and direct binary Kullback–Leibler lower bound.
- `Papers.arxiv_2107_10492.stoppedStepsMin`, `isStoppingTime_stoppedStepsMin`,
  `stoppedCondLaw`, `stoppedCondLawMin`: horizon-truncated stopping times and conditional
  stopped-trajectory probability laws $\mathrm{Law}_E(I_\tau)$.
- `Papers.arxiv_2107_10492.klDiv_stoppedCondLawMin`, `lemma_divergence_cond`: finite-horizon and
  unbounded-horizon conditional stopped-trajectory Kullback–Leibler divergence identities.

## Source correspondence

- `bqcd_arxiv.tex:926-965`: Lemma 1, conditional stopped-trajectory
  Kullback–Leibler divergence identity (`stoppedCondLaw`, `klDiv_stoppedCondLawMin`,
  `lemma_divergence_cond`).
- `bqcd_arxiv.tex:979-982`, `995-999`: Lemma 2 (appendix logarithmic
  inequality) and binary Kullback–Leibler divergence lower bound (`lemma_logineq_iff`,
  `lemma_logineq_counterexample`, `lemma_logineq_repaired`,
  `binaryKLDiv_ge_one_twentieth_log_inv`).

## Formalization Notes

- `bqcd_arxiv.tex:995-999`: states
  $\frac{1}{2}\log\frac{1}{2x} - \log 2 \geq \frac{1}{20}\log\frac{1}{x}$ for $0 < x < 1/10$, which
  holds if and only if $x \leq 2^{-10/3} \approx 0.09921$ (`lemma_logineq_iff`) and fails at
  $x = 999 / 10000 \in (0, 1/10)$ (`lemma_logineq_counterexample`). The repaired constant $1/21$
  holds across $(0, 1/10]$ (`lemma_logineq_repaired`), while the binary Kullback–Leibler inequality
  $\mathrm{kl}(p \| q) \geq \frac{1}{20}\log\frac{1}{\alpha}$ invoked in `bqcd_arxiv.tex:979-982`
  holds directly with the stated constant $1/20$ on all $0 < q \leq \alpha \leq 1/10$ and
  $1/2 \leq p \leq 1$ (`binaryKLDiv_ge_one_twentieth_log_inv`).
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

universe u v

public section

/-! ### Logarithmic inequality analysis and binary Kullback–Leibler lower bound -/

section LogAndBinaryKL

/-- For `x > 0`, the logarithmic inequality
`(1 / 20) * log (1 / x) ≤ (1 / 2) * log (1 / (2 * x)) - log 2` holds if and only if
`x ≤ 2 ^ (-10 / 3)`. -/
theorem lemma_logineq_iff {x : ℝ} (hx : 0 < x) :
    (1 / 20 : ℝ) * Real.log (1 / x) ≤ (1 / 2 : ℝ) * Real.log (1 / (2 * x)) - Real.log 2 ↔
      x ≤ (2 : ℝ) ^ (-(10 : ℝ) / 3) := by
  have hlog1 : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (1 / (2 * x)) = -Real.log 2 - Real.log x := by
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hx.ne']; ring
  rw [hlog1, hlog2, ← Real.log_le_log_iff hx (Real.rpow_pos_of_pos zero_lt_two _),
    Real.log_rpow zero_lt_two]
  constructor <;> intro h <;> linarith
/-- Existence of `x ∈ (0, 1 / 10)` (witnessed by `x = 999 / 10000`) for which
`(1 / 2) * log (1 / (2 * x)) - log 2 < (1 / 20) * log (1 / x)`. -/
theorem lemma_logineq_counterexample :
    ∃ x : ℝ, 0 < x ∧ x < 1 / 10 ∧
      (1 / 2 : ℝ) * Real.log (1 / (2 * x)) - Real.log 2 < (1 / 20 : ℝ) * Real.log (1 / x) := by
  refine ⟨999 / 10000, by norm_num, by norm_num, not_le.mp ?_⟩
  rw [lemma_logineq_iff (by norm_num : (0 : ℝ) < 999 / 10000), not_le,
    ← Real.log_lt_log_iff (Real.rpow_pos_of_pos zero_lt_two _) (by norm_num),
    Real.log_rpow zero_lt_two]
  have hpos : 0 < Real.log ((2 : ℝ) ^ (10 : ℕ) * (999 / 10000 : ℝ) ^ (3 : ℕ)) :=
    Real.log_pos (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hpos
  push_cast at hpos; linarith
/-- Repaired logarithmic inequality `(1 / 21) * log (1 / x) ≤ (1 / 2) * log (1 / (2 * x)) - log 2`
valid for all `x ∈ (0, 1 / 10]`. -/
theorem lemma_logineq_repaired {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 10) :
    (1 / 21 : ℝ) * Real.log (1 / x) ≤ (1 / 2 : ℝ) * Real.log (1 / (2 * x)) - Real.log 2 := by
  have hlog1 : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (1 / (2 * x)) = -Real.log 2 - Real.log x := by
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hx0.ne']; ring
  have hlog_le := Real.log_nonpos (by positivity)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx1 19) (by positivity)).trans
      (by norm_num) : (2 : ℝ) ^ (63 : ℕ) * x ^ (19 : ℕ) ≤ 1)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_le
  push_cast at hlog_le; rw [hlog1, hlog2]; linarith
/-- Joint monotonicity of the binary Kullback–Leibler divergence `binaryKLDiv p q` on the ordered
regime `0 < q ≤ α ≤ p₀ ≤ p ≤ 1` with `p₀ < 1`. -/
theorem binaryKLDiv_mono_of_le {p₀ p q α : ℝ} (hq0 : 0 < q) (hqα : q ≤ α)
    (hαp₀ : α ≤ p₀) (hp₀1 : p₀ < 1) (hp₀p : p₀ ≤ p) (hp1 : p ≤ 1) :
    binaryKLDiv p₀ α ≤ binaryKLDiv p q := by
  have hq_mem : q ∈ Set.Ioo 0 1 := ⟨hq0, (hqα.trans hαp₀).trans_lt hp₀1⟩
  have hp₀_cc : p₀ ∈ Set.Icc 0 1 := ⟨(hq0.le.trans hqα).trans hαp₀, hp₀1.le⟩
  have hp_cc : p ∈ Set.Icc 0 1 := ⟨hp₀_cc.1.trans hp₀p, hp1⟩
  have hstep1 : binaryKLDiv p₀ α ≤ binaryKLDiv p₀ q := by
    rcases eq_or_lt_of_le (hqα.trans hαp₀) with hqp₀ | hqp₀
    · rw [le_antisymm (hαp₀.trans hqp₀.symm.le) hqα]
    · have hden : 0 < p₀ - q := sub_pos.mpr hqp₀
      let a : ℝ := (p₀ - α) / (p₀ - q); let b : ℝ := (α - q) / (p₀ - q)
      have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hαp₀) hden.le
      have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hqα) hden.le
      have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
      have hconv := (convexOn_binaryKLDiv_right hp₀_cc).2 hq_mem ⟨hq0.trans hqp₀, hp₀1⟩ ha0 hb0 hab
      simp only [smul_eq_mul, binaryKLDiv_self, mul_zero, add_zero] at hconv
      rw [show a * q + b * p₀ = α by dsimp [a, b]; field_simp [hden.ne']; ring] at hconv
      exact hconv.trans (mul_le_of_le_one_left (binaryKLDiv_nonneg hp₀_cc hq_mem) (by linarith))
  refine hstep1.trans ?_
  rcases eq_or_lt_of_le ((hqα.trans hαp₀).trans hp₀p) with hqp | hqp
  · rw [le_antisymm hp₀p (hqp ▸ hqα.trans hαp₀)]
  · have hden : 0 < p - q := sub_pos.mpr hqp
    let a : ℝ := (p - p₀) / (p - q); let b : ℝ := (p₀ - q) / (p - q)
    have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hp₀p) hden.le
    have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr (hqα.trans hαp₀)) hden.le
    have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hq1_pos : 0 < 1 - q := sub_pos.mpr hq_mem.2
    have hk1 := convexOn_klFun.2 (div_nonneg hq0.le hq0.le) (div_nonneg hp_cc.1 hq0.le) ha0 hb0 hab
    have hk2 := convexOn_klFun.2 (div_nonneg hq1_pos.le hq1_pos.le)
      (div_nonneg (sub_nonneg.mpr hp1) hq1_pos.le) ha0 hb0 hab
    simp only [smul_eq_mul] at hk1 hk2
    rw [show a * (q / q) + b * (p / q) = p₀ / q by
        dsimp [a, b]; field_simp [hden.ne', hq0.ne']; ring,
      div_self hq0.ne', klFun_one, mul_zero, zero_add] at hk1
    rw [show a * ((1 - q) / (1 - q)) + b * ((1 - p) / (1 - q)) = (1 - p₀) / (1 - q) by
        dsimp [a, b]; field_simp [hden.ne', hq1_pos.ne']; ring,
      div_self hq1_pos.ne', klFun_one, mul_zero, zero_add] at hk2
    have hsum : binaryKLDiv p₀ q ≤ b * binaryKLDiv p q := by
      rw [binaryKLDiv_eq_add_mul_klFun p₀ hq_mem, binaryKLDiv_eq_add_mul_klFun p hq_mem]
      nlinarith [mul_le_mul_of_nonneg_left hk1 hq0.le, mul_le_mul_of_nonneg_left hk2 hq1_pos.le]
    exact hsum.trans (mul_le_of_le_one_left (binaryKLDiv_nonneg hp_cc hq_mem) (by linarith))
/-- Direct binary Kullback–Leibler divergence lower bound
`(1 / 20) * log (1 / α) ≤ binaryKLDiv p q` for all `1 / 2 ≤ p ≤ 1` and `0 < q ≤ α ≤ 1 / 10`. -/
theorem binaryKLDiv_ge_one_twentieth_log_inv {p q α : ℝ}
    (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hqα : q ≤ α) (hα : α ≤ 1 / 10) :
    (1 / 20 : ℝ) * Real.log (1 / α) ≤ binaryKLDiv p q := by
  have hα0 : 0 < α := hq0.trans_le hqα
  refine le_trans ?_
    (binaryKLDiv_mono_of_le hq0 hqα (hα.trans (by norm_num)) (by norm_num) hp0 hp1)
  rw [binaryKLDiv_def, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog1 : Real.log ((1 / 2 : ℝ) / α) = -Real.log 2 - Real.log α := by
    rw [Real.log_div (by norm_num) hα0.ne', hhalf]
  have h1sub : 0 < 1 - α := by linarith
  have hlog2 : -Real.log 2 ≤ Real.log ((1 / 2 : ℝ) / (1 - α)) := by
    rw [Real.log_div (by norm_num) h1sub.ne', hhalf]
    linarith [Real.log_nonpos h1sub.le (by linarith : 1 - α ≤ 1)]
  have hlog_pow := Real.log_nonpos (by positivity)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα0.le hα 9) (by positivity)).trans
      (by norm_num) : (2 : ℝ) ^ (20 : ℕ) * α ^ (9 : ℕ) ≤ 1)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_pow
  push_cast at hlog_pow
  rw [show Real.log (1 / α) = -Real.log α by rw [one_div, Real.log_inv], hlog1]; linarith
end LogAndBinaryKL

/-! ### Conditional stopped-trajectory Kullback–Leibler divergence identity -/

section MeasureAndKLHelpers
private lemma klDiv_restrict_add_compl {γ : Type*} [MeasurableSpace γ]
    (M₁ M₂ : Measure γ) [IsFiniteMeasure M₁] [IsFiniteMeasure M₂] {S : Set γ}
    (hS : MeasurableSet S) :
    klDiv M₁ M₂ = klDiv (M₁.restrict S) (M₂.restrict S) +
      klDiv (M₁.restrict Sᶜ) (M₂.restrict Sᶜ) := by
  have hac_iff : M₁ ≪ M₂ ↔ M₁.restrict S ≪ M₂.restrict S ∧ M₁.restrict Sᶜ ≪ M₂.restrict Sᶜ := by
    refine ⟨fun h ↦ ⟨h.restrict S, h.restrict Sᶜ⟩,
      fun ⟨h1, h2⟩ ↦ Measure.AbsolutelyContinuous.mk fun U hU h0 ↦ ?_⟩
    have hUS : M₁ (U ∩ S) = 0 := Measure.restrict_apply hU ▸
      h1 (Measure.restrict_apply hU ▸ measure_mono_null Set.inter_subset_left h0)
    have hUSc : M₁ (U ∩ Sᶜ) = 0 := Measure.restrict_apply hU ▸
      h2 (Measure.restrict_apply hU ▸ measure_mono_null Set.inter_subset_left h0)
    rw [← Set.inter_union_compl U S, measure_union (Disjoint.mono Set.inter_subset_right
      Set.inter_subset_right disjoint_compl_right) (hU.inter hS.compl), hUS, hUSc, add_zero]
  by_cases hac : M₁ ≪ M₂
  · obtain ⟨hac1, hac2⟩ := hac_iff.mp hac
    have hrn : ∀ {T : Set γ}, MeasurableSet T →
        (M₁.restrict T).rnDeriv (M₂.restrict T) =ᵐ[M₂.restrict T] M₁.rnDeriv M₂ := fun {T} _ ↦
      (show M₁.restrict T = (M₂.restrict T).withDensity (M₁.rnDeriv M₂) by
        ext U hU; rw [Measure.restrict_apply hU, withDensity_apply _ hU,
          Measure.restrict_restrict hU, Measure.setLIntegral_rnDeriv hac]) ▸
      Measure.rnDeriv_withDensity (M₂.restrict T) (Measure.measurable_rnDeriv M₁ M₂)
    rw [klDiv_eq_lintegral_klFun_of_ac hac, klDiv_eq_lintegral_klFun_of_ac hac1,
      klDiv_eq_lintegral_klFun_of_ac hac2, ← lintegral_add_compl _ hS]
    exact congr_arg₂ (· + ·)
      (lintegral_congr_ae ((hrn hS).mono fun _ hx ↦ by dsimp only; rw [hx]))
      (lintegral_congr_ae ((hrn hS.compl).mono fun _ hx ↦ by dsimp only; rw [hx]))
  · rw [klDiv_of_not_ac hac]
    rcases not_and_or.mp (hac ∘ hac_iff.mpr) with h1 | h2
    · rw [klDiv_of_not_ac h1, top_add]
    · rw [klDiv_of_not_ac h2, add_top]
private lemma klDiv_eq_sum_restrict_partition {γ ι : Type*} [MeasurableSpace γ] [Fintype ι]
    (M₁ M₂ : Measure γ) [IsFiniteMeasure M₁] [IsFiniteMeasure M₂] {E : ι → Set γ}
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Function.onFun Disjoint E))
    (hEu : (⋃ i, E i) = Set.univ) :
    klDiv M₁ M₂ = ∑ i : ι, klDiv (M₁.restrict (E i)) (M₂.restrict (E i)) := by
  classical
  have hfin : ∀ s : Finset ι, klDiv (M₁.restrict (⋃ i ∈ s, E i)) (M₂.restrict (⋃ i ∈ s, E i)) =
      ∑ i ∈ s, klDiv (M₁.restrict (E i)) (M₂.restrict (E i)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have hdisj : Disjoint (E a) (⋃ i ∈ s, E i) :=
        Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hEd (fun h ↦ ha (h ▸ hi))
      have h1 : E a ∩ (E a ∪ ⋃ i ∈ s, E i) = E a := Set.inter_comm _ _ ▸ Set.union_inter_cancel_left
      have h2 : (E a)ᶜ ∩ (E a ∪ ⋃ i ∈ s, E i) = ⋃ i ∈ s, E i := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
        exact ⟨fun ⟨hna, hx⟩ ↦ hx.resolve_left hna,
          fun hx ↦ ⟨Disjoint.notMem_of_mem_right hdisj hx, Or.inr hx⟩⟩
      rw [Finset.set_biUnion_insert a s E, klDiv_restrict_add_compl _ _ (hEm a),
        Measure.restrict_restrict (hEm a), Measure.restrict_restrict (hEm a),
        Measure.restrict_restrict (hEm a).compl, Measure.restrict_restrict (hEm a).compl,
        h1, h2, ih, Finset.sum_insert ha]
  have h := hfin Finset.univ
  rwa [show (⋃ i ∈ (Finset.univ : Finset ι), E i) = Set.univ by simpa using hEu,
    Measure.restrict_univ, Measure.restrict_univ] at h
private lemma klDiv_trim_eq_of_eq {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} (h : m₁ = m₂)
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (ν μ : @Measure Ω m₀) :
    klDiv (ν.trim hm₁) (μ.trim hm₁) = klDiv (ν.trim hm₂) (μ.trim hm₂) := by subst h; rfl
private lemma klDiv_trim_self {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : @Measure Ω m₀) [IsFiniteMeasure μ] : klDiv (μ.trim hm) (μ.trim hm) = 0 :=
  @klDiv_self Ω m (μ.trim hm) (@IsFiniteMeasure.toSigmaFinite Ω m _ (isFiniteMeasure_trim hm))
private lemma klDiv_map_inr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map (Sum.inr : β → α ⊕ β)) (ν.map (Sum.inr : β → α ⊕ β)) = klDiv μ ν := by
  have hcomap : MeasurableSpace.comap (Sum.inr : β → α ⊕ β) inferInstance =
      (inferInstance : MeasurableSpace β) := le_antisymm measurable_inr.comap_le fun s hs ↦
    ⟨Sum.inr '' s, hs.inr_image, Set.preimage_image_eq s Sum.inr_injective⟩
  rw [klDiv_map_eq_klDiv_trim_comap μ ν measurable_inr,
    klDiv_trim_eq_of_eq hcomap measurable_inr.comap_le le_rfl, trim_eq_self, trim_eq_self]
private lemma measurableEmbedding_inr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inr : β → α ⊕ β) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩
private lemma iSup_add_iSup_of_monotone {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) + (⨆ n, g n) = ⨆ n, (f n + g n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ add_le_add (le_iSup f n) (le_iSup g n))
  rw [ENNReal.iSup_add]; refine iSup_le fun n ↦ ?_; rw [ENNReal.add_iSup]
  exact iSup_le fun m ↦ (add_le_add (hf (le_max_left n m)) (hg (le_max_right n m))).trans
    (le_iSup (fun k ↦ f k + g k) (max n m))
private lemma finset_sum_iSup_of_monotone {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Monotone (f i)) : (∑ i ∈ s, ⨆ n, f i n) = ⨆ n, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      iSup_add_iSup_of_monotone (hf a (Finset.mem_insert_self a s))
        (fun _ _ hmn ↦ Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) hmn)]
    exact iSup_congr fun n ↦ (Finset.sum_insert (f := fun i ↦ f i n) ha).symm
private lemma klDiv_trim_iSup_filtration {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (ν μ : @Measure Ω m₀) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv (ν.trim (iSup_le ℱ.le)) (μ.trim (iSup_le ℱ.le)) =
      ⨆ K : ℕ, klDiv (ν.trim (ℱ.le K)) (μ.trim (ℱ.le K)) := by
  refine le_antisymm ?_ (iSup_le fun K ↦ klDiv_trim_mono (le_iSup ℱ K) (iSup_le ℱ.le) ν μ)
  rw [klDiv_trim_eq_iSup_bounded_measurable (iSup_le ℱ.le) ν μ]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C₀, hC₀⟩ ↦ ?_
  let C : ℝ := max C₀ 0; have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ x, |f x| ≤ C := fun x ↦ (hC₀ x).trans (le_max_left _ _)
  let lam : Measure Ω := ν + μ
  have hf_int : Integrable f lam :=
    Integrable.of_bound (hf.mono (iSup_le ℱ.le) le_rfl).aestronglyMeasurable C (ae_of_all _ hC)
  have hae_lam := hf_int.tendsto_ae_condExp hf.stronglyMeasurable
  let clamp : ℝ → ℝ := fun y ↦ max (-C) (min y C)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  let g : ℕ → Ω → ℝ := fun K x ↦ clamp ((lam[f | ℱ K]) x)
  have hg_meas : ∀ K, @Measurable Ω ℝ (ℱ K) _ (g K) := fun _ ↦
    hclamp_cont.measurable.comp stronglyMeasurable_condExp.measurable
  have hg_bdd : ∀ K x, |g K x| ≤ C := fun _ _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC0) (min_le_right _ _)⟩
  have hgx_lim : ∀ {x : Ω}, Tendsto (fun K ↦ (lam[f | ℱ K]) x) atTop (𝓝 (f x)) →
      Tendsto (fun K ↦ g K x) atTop (𝓝 (f x)) := fun {x} hx ↦
    (show clamp (f x) = f x by
      obtain ⟨h1, h2⟩ := abs_le.mp (hC x); simp [clamp, min_eq_left h2, max_eq_right h1]) ▸
      (hclamp_cont.tendsto (f x)).comp hx
  have hint_ν : Tendsto (fun K ↦ ∫ x, g K x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun K ↦ ((hg_meas K).mono (ℱ.le K) le_rfl).aestronglyMeasurable) (integrable_const C)
      (fun K ↦ ae_of_all _ fun x ↦ le_of_eq_of_le (Real.norm_eq_abs _) (hg_bdd K x))
      ((ae_iff.mpr ((Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
        (ae_iff.mp hae_lam))).mono fun _ hx ↦ hgx_lim hx)
  have hint_μ : Tendsto (fun K ↦ ∫ x, (Real.exp (g K x) - 1) ∂μ) atTop
      (𝓝 (∫ x, (Real.exp (f x) - 1) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp C + 1)
      (fun K ↦ (((hg_meas K).mono (ℱ.le K) le_rfl).exp.sub measurable_const).aestronglyMeasurable)
      (integrable_const (Real.exp C + 1)) (fun K ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; have hexp := Real.exp_le_exp.mpr (le_of_abs_le (hg_bdd K x))
        have hpos := (Real.exp_pos (g K x)).le; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      ((ae_iff.mpr ((Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
        (ae_iff.mp hae_lam))).mono fun _ hx ↦
        ((Real.continuous_exp.tendsto (f _)).comp (hgx_lim hx)).sub tendsto_const_nhds)
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hint_ν.sub hint_μ)) fun K ↦ ?_
  refine le_trans ?_ (le_iSup (fun N ↦ klDiv (ν.trim (ℱ.le N)) (μ.trim (ℱ.le N))) K)
  rw [klDiv_trim_eq_iSup_bounded_measurable (ℱ.le K) ν μ]
  exact le_iSup₂_of_le (g K) (hg_meas K) (le_iSup_of_le ⟨C, hg_bdd K⟩ le_rfl)
private lemma stoppingTime_measurableSpace_eq_iSup_min_const {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {f : Filtration ℕ m₀} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime f τ) :
    hτ.measurableSpace = ⨆ K : ℕ, (hτ.min_const K).measurableSpace := by
  let ℳ : MeasurableSpace Ω := ⨆ K : ℕ, (hτ.min_const K).measurableSpace
  refine le_antisymm ?_
    (iSup_le fun K ↦ (hτ.min_const K).measurableSpace_mono hτ fun _ ↦ min_le_left _ _)
  have hgt_mem : ∀ {N K : ℕ} {B : Set Ω}, N ≤ K → MeasurableSet[f N] B →
      MeasurableSet[ℳ] (B ∩ {ω | (K : WithTop ℕ) < τ ω}) := fun {N K B} hNK hB ↦ by
    refine le_iSup (fun n ↦ (hτ.min_const n).measurableSpace) K _ ?_
    rw [hτ.measurableSet_min_const_iff]
    have hSK : MeasurableSet[f K] (B ∩ {ω | (K : WithTop ℕ) < τ ω}) := (f.mono hNK B hB).inter
      ((show {ω | (K : WithTop ℕ) < τ ω} = {ω | τ ω ≤ (K : WithTop ℕ)}ᶜ by ext; simp) ▸
        (hτ K).compl)
    refine ⟨⟨le_iSup f K _ hSK, fun j ↦ ?_⟩, hSK⟩
    rcases le_or_gt j K with hjK | hKj
    · convert @MeasurableSet.empty _ (f j)
      exact Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨⟨_, hgt⟩, hle⟩ ↦
        absurd (lt_of_lt_of_le hgt (hle.trans (WithTop.coe_le_coe.mpr hjK))) (lt_irrefl _)
    · exact (f.mono hKj.le _ hSK).inter (hτ j)
  have htop_inter : ∀ {N : ℕ} {B : Set Ω}, MeasurableSet[f N] B →
      MeasurableSet[ℳ] (B ∩ {ω | τ ω = ⊤}) := fun {N B} hB ↦ by
    have heq : B ∩ {ω | τ ω = ⊤} = ⋂ k : ℕ, (B ∩ {ω | ((N + k : ℕ) : WithTop ℕ) < τ ω}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun ⟨hωB, htop⟩ k ↦ ⟨hωB, htop ▸ WithTop.coe_lt_top _⟩, fun h ↦ ⟨(h 0).1, ?_⟩⟩
      cases hτw : τ ω with
      | top => rfl
      | coe t =>
        have hlt := (h (t + 1)).2; rw [hτw, Nat.cast_withTop, WithTop.coe_lt_coe] at hlt; omega
    exact heq ▸ @MeasurableSet.iInter _ _ ℳ _ _ fun k ↦ hgt_mem (Nat.le_add_right N k) hB
  have htop_set : MeasurableSet[ℳ] {ω | τ ω = ⊤} := by
    simpa using htop_inter (@MeasurableSet.univ _ (f 0))
  let 𝒞 : MeasurableSpace Ω :=
    { MeasurableSet' s := MeasurableSet[ℳ] (s ∩ {ω | τ ω = ⊤}), measurableSet_empty := by simp
      measurableSet_compl s hs := (show sᶜ ∩ {ω | τ ω = ⊤} =
        {ω | τ ω = ⊤} \ (s ∩ {ω | τ ω = ⊤}) by ext; simp [and_comm]) ▸ htop_set.diff hs
      measurableSet_iUnion g hg := Set.iUnion_inter _ _ ▸ @MeasurableSet.iUnion _ _ ℳ _ _ hg }
  intro s hs
  have hs_fin : ∀ K : ℕ, MeasurableSet[ℳ] (s ∩ {ω | τ ω ≤ (K : WithTop ℕ)}) := fun K ↦
    le_iSup (fun n ↦ (hτ.min_const n).measurableSpace) K _
      ((hτ.measurableSet_min_const_iff _).mpr ⟨hs.inter (hτ.measurableSet_le' K), hs.2 K⟩)
  have hs_eq : s = (⋃ K : ℕ, (s ∩ {ω | τ ω ≤ (K : WithTop ℕ)})) ∪ (s ∩ {ω | τ ω = ⊤}) := by
    ext ω; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hωs ↦ ?_, fun h ↦ h.elim (fun ⟨_, hωs, _⟩ ↦ hωs) And.left⟩
    cases τ ω with | top => exact Or.inr ⟨hωs, rfl⟩ | coe K => exact Or.inl ⟨K, hωs, le_rfl⟩
  exact hs_eq ▸ (@MeasurableSet.iUnion _ _ ℳ _ _ hs_fin).union
    ((iSup_le fun _ _ hB ↦ htop_inter hB : (⨆ N : ℕ, f N) ≤ 𝒞) s hs.1)
end MeasureAndKLHelpers
@[reducible] private def StoppedHist (V X : Type u) : ℕ → Type _
  | 0 => StepHist V X 0 | K + 1 => StoppedHist V X K × (Bool ⊕ (X × V))
@[reducible] private instance instMeasurableSpaceStoppedHist (V X : Type u) [MeasurableSpace V]
    [MeasurableSpace X] : (K : ℕ) → MeasurableSpace (StoppedHist V X K)
  | 0 => inferInstanceAs (MeasurableSpace (StepHist V X 0))
  | K + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceStoppedHist V X K) inferInstance

section StoppedTrajectoryKL
variable {Θ : Type v} {V A X : Type u} [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace X]

/-- Horizon-truncated number of completed sensing rounds $\min(\tau - 1, K)$ at horizon `K`. -/
noncomputable def stoppedStepsMin (D : BanditChangeDetector V A X) (K : ℕ)
    (ω : TrajSpace V A X) : WithTop ℕ := min (stoppedSteps D ω) (K : WithTop ℕ)

theorem stoppedStepsMin_def (D : BanditChangeDetector V A X) (K : ℕ) (ω : TrajSpace V A X) :
    stoppedStepsMin D K ω = min (stoppedSteps D ω) (K : WithTop ℕ) := by rw [stoppedStepsMin]
/-- The horizon-truncated round count `stoppedStepsMin D K` is a stopping time with respect to
`trajFiltration D`. -/
theorem isStoppingTime_stoppedStepsMin [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (K : ℕ) :
    IsStoppingTime (trajFiltration D) (stoppedStepsMin D K) :=
  (isStoppingTime_stoppedSteps D).min_const K
/-- Conditional stopped-trajectory law $\mathrm{Law}_E(I_\tau)$ obtained by conditioning `μ` on
`E` and trimming to `(isStoppingTime_stoppedSteps D).measurableSpace`. -/
noncomputable def stoppedCondLaw [Countable A] [MeasurableSingletonClass A]
    (μ : Measure (TrajSpace V A X)) (D : BanditChangeDetector V A X) (E : Set (TrajSpace V A X)) :
    @Measure (TrajSpace V A X) (isStoppingTime_stoppedSteps D).measurableSpace :=
  (μ[|E]).trim (isStoppingTime_stoppedSteps D).measurableSpace_le
theorem stoppedCondLaw_def [Countable A] [MeasurableSingletonClass A]
    (μ : Measure (TrajSpace V A X)) (D : BanditChangeDetector V A X) (E : Set (TrajSpace V A X)) :
    stoppedCondLaw μ D E = (μ[|E]).trim (isStoppingTime_stoppedSteps D).measurableSpace_le := by
  rw [stoppedCondLaw]
/-- Evaluation of `stoppedCondLaw μ D E` on a stopped-sigma-algebra measurable event `F`. -/
@[simp] theorem stoppedCondLaw_apply [Countable A] [MeasurableSingletonClass A]
    (μ : Measure (TrajSpace V A X)) (D : BanditChangeDetector V A X) (E : Set (TrajSpace V A X))
    {F : Set (TrajSpace V A X)}
    (hF : MeasurableSet[(isStoppingTime_stoppedSteps D).measurableSpace] F) :
    stoppedCondLaw μ D E F = (μ[|E]) F :=
  trim_measurableSet_eq (isStoppingTime_stoppedSteps D).measurableSpace_le hF
/-- Horizon-`K` truncated conditional stopped-trajectory law obtained by conditioning `μ` on `E`
and trimming to `(isStoppingTime_stoppedStepsMin D K).measurableSpace`. -/
noncomputable def stoppedCondLawMin [Countable A] [MeasurableSingletonClass A]
    (μ : Measure (TrajSpace V A X)) (D : BanditChangeDetector V A X) (K : ℕ)
    (E : Set (TrajSpace V A X)) :
    @Measure (TrajSpace V A X) (isStoppingTime_stoppedStepsMin D K).measurableSpace :=
  (μ[|E]).trim (isStoppingTime_stoppedStepsMin D K).measurableSpace_le
theorem stoppedCondLawMin_def [Countable A] [MeasurableSingletonClass A]
    (μ : Measure (TrajSpace V A X)) (D : BanditChangeDetector V A X) (K : ℕ)
    (E : Set (TrajSpace V A X)) :
    stoppedCondLawMin μ D K E =
      (μ[|E]).trim (isStoppingTime_stoppedStepsMin D K).measurableSpace_le := by
  rw [stoppedCondLawMin]

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
private lemma measurableSet_singleton_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (o : α ⊕ β) :
    MeasurableSet ({o} : Set (α ⊕ β)) := by
  rcases o with a | b
  · simpa [Set.image_singleton] using (measurableSet_singleton a).inl_image (β := β)
  · simpa [Set.image_singleton] using (measurableSet_singleton b).inr_image (α := α)
private def hasStoppedBy (D : BanditChangeDetector V A X) (K : ℕ) (ω : TrajSpace V A X) : Bool :=
  (List.range (K + 1)).any fun k ↦ stopDecision D k ω
private lemma hasStoppedBy_eq_true_iff {D : BanditChangeDetector V A X} {K : ℕ}
    {ω : TrajSpace V A X} : hasStoppedBy D K ω = true ↔ stoppedSteps D ω ≤ (K : WithTop ℕ) := by
  simp [hasStoppedBy, List.any_eq_true, List.mem_range, stoppedSteps_le_coe_iff]
private lemma hasStoppedBy_eq_false_iff {D : BanditChangeDetector V A X} {K : ℕ}
    {ω : TrajSpace V A X} : hasStoppedBy D K ω = false ↔ (K : WithTop ℕ) < stoppedSteps D ω := by
  rw [Bool.eq_false_iff, Ne, hasStoppedBy_eq_true_iff, not_le]
private def stoppedStepOut (D : BanditChangeDetector V A X) (K : ℕ)
    (ω : TrajSpace V A X) : Bool ⊕ (X × V) :=
  match hasStoppedBy D K ω with
  | true => Sum.inl false | false => Sum.inr (obsAt D K ω, randAt (K + 1) ω)
private def stoppedHist (D : BanditChangeDetector V A X) :
    (K : ℕ) → TrajSpace V A X → StoppedHist V X K
  | 0, ω => stepHist D 0 ω | K + 1, ω => (stoppedHist D K ω, stoppedStepOut D K ω)
private def snocStepHist (K : ℕ) (h : StepHist V X K) (xv : X × V) : StepHist V X (K + 1) :=
  (Fin.snoc h.1 (h.2, xv.1), xv.2)
private lemma snocStepHist_stepHist (D : BanditChangeDetector V A X) (K : ℕ)
    (ω : TrajSpace V A X) :
    snocStepHist K (stepHist D K ω) (obsAt D K ω, randAt (K + 1) ω) = stepHist D (K + 1) ω := by
  rw [snocStepHist, stepHist_def, stepHist_def, pastPairs_succ, obsAt_def, actionAt_def,
    stepHist_def]
private lemma measurable_snocStepHist (K : ℕ) :
    Measurable (Function.uncurry (snocStepHist (V := V) (X := X) K)) := by
  unfold snocStepHist Function.uncurry
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ i)
    (measurable_snd.comp measurable_snd)
  · simp only [Fin.snoc_last]
    exact (measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  · intro j; simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
private def recoverStepHist : (K : ℕ) → StoppedHist V X K → Bool ⊕ StepHist V X K
  | 0, z => Sum.inr z
  | K + 1, z => Sum.elim (fun _ ↦ Sum.inl false)
      (fun h ↦ Sum.elim (fun _ ↦ Sum.inl false) (fun xv ↦ Sum.inr (snocStepHist K h xv)) z.2)
      (recoverStepHist K z.1)
private lemma measurable_recoverStepHist :
    ∀ K : ℕ, Measurable (recoverStepHist (V := V) (X := X) K)
  | 0 => measurable_inr
  | K + 1 => by
      let ψ : (Bool ⊕ StepHist V X K) × (Bool ⊕ (X × V)) → Bool ⊕ StepHist V X (K + 1) :=
        fun p ↦ Sum.elim (fun _ ↦ Sum.inl false)
          (fun h ↦ Sum.elim (fun _ ↦ Sum.inl false) (fun xv ↦ Sum.inr (snocStepHist K h xv)) p.2)
          p.1
      have hψ : Measurable ψ := fun T hT ↦ by
        have hU := ((measurableEmbedding_inr (α := Bool) (β := StepHist V X K)).prodMap
          (measurableEmbedding_inr (α := Bool) (β := X × V))).measurableSet_image.mpr
          ((measurable_snocStepHist K) (measurable_inr hT))
        have hR : MeasurableSet ((Set.range (Sum.inr : StepHist V X K → Bool ⊕ StepHist V X K)) ×ˢ
            Set.range (Sum.inr : X × V → Bool ⊕ (X × V))) :=
          measurableSet_range_inr.prod measurableSet_range_inr
        by_cases hin : Sum.inl false ∈ T
        · convert hR.compl.union hU using 1; ext ⟨a | h, b | xv⟩ <;> simp [ψ, hin]
        · convert hU using 1; ext ⟨a | h, b | xv⟩ <;> simp [ψ, hin]
      exact hψ.comp (((measurable_recoverStepHist K).comp measurable_fst).prodMk measurable_snd)
private lemma recoverStepHist_stoppedHist_succ (D : BanditChangeDetector V A X) (K : ℕ)
    (ω : TrajSpace V A X) :
    recoverStepHist (K + 1) (stoppedHist D (K + 1) ω) =
      match hasStoppedBy D K ω with
      | true => Sum.inl false | false => Sum.inr (stepHist D (K + 1) ω) := by
  induction K with
  | zero =>
    cases hb : hasStoppedBy D 0 ω <;>
      simp [recoverStepHist, stoppedHist, stoppedStepOut, hb, snocStepHist_stepHist]
  | succ k ih =>
    change Sum.elim (fun _ ↦ Sum.inl false) (fun h ↦ Sum.elim (fun _ ↦ Sum.inl false)
      (fun xv ↦ Sum.inr (snocStepHist (k + 1) h xv)) (stoppedStepOut D (k + 1) ω))
      (recoverStepHist (k + 1) (stoppedHist D (k + 1) ω)) = _
    cases hb1 : hasStoppedBy D (k + 1) ω
    · rw [ih, show hasStoppedBy D k ω = false from hasStoppedBy_eq_false_iff.mpr <|
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.le_succ k)) (hasStoppedBy_eq_false_iff.mp hb1)]
      simp [stoppedStepOut, hb1, snocStepHist_stepHist]
    · rcases recoverStepHist (k + 1) (stoppedHist D (k + 1) ω) with _ | _ <;>
        simp [stoppedStepOut, hb1]
private def activeAction (D : BanditChangeDetector V A X) (K : ℕ)
    (z : StoppedHist V X K) : Bool ⊕ A :=
  Sum.elim (fun _ ↦ Sum.inl false)
    (fun h ↦ if D.stopRule K h then Sum.inl false else Sum.inr (D.actionRule K h))
    (recoverStepHist K z)
private lemma measurable_activeAction (D : BanditChangeDetector V A X) (K : ℕ) :
    Measurable (activeAction D K) :=
  (measurable_const.sumElim (Measurable.ite
    ((D.measurable_stopRule K) (measurableSet_singleton true))
    measurable_const (measurable_inr.comp (D.measurable_actionRule K)))).comp
    (measurable_recoverStepHist K)
private lemma activeAction_stoppedHist (D : BanditChangeDetector V A X) (K : ℕ)
    (ω : TrajSpace V A X) :
    activeAction D K (stoppedHist D K ω) =
      match hasStoppedBy D K ω with
      | true => Sum.inl false | false => Sum.inr (actionAt D K ω) := by
  cases K with
  | zero =>
    dsimp [activeAction, recoverStepHist, stoppedHist]; rw [← stopDecision_def, ← actionAt_def]
    cases hb : hasStoppedBy D 0 ω
    · rw [stopDecision_of_lt_stoppedSteps (hasStoppedBy_eq_false_iff.mp hb)]; rfl
    · obtain ⟨j, hj0, hj⟩ := stoppedSteps_le_coe_iff.mp (hasStoppedBy_eq_true_iff.mp hb)
      obtain rfl := Nat.le_zero.mp hj0; rw [hj]; rfl
  | succ k =>
    unfold activeAction; rw [recoverStepHist_stoppedHist_succ]
    cases hb : hasStoppedBy D k ω
    · simp only [Sum.elim_inr, ← stopDecision_def, ← actionAt_def]
      cases hb1 : hasStoppedBy D (k + 1) ω
      · rw [stopDecision_of_lt_stoppedSteps (hasStoppedBy_eq_false_iff.mp hb1)]; rfl
      · obtain ⟨j, hjle, hj⟩ := stoppedSteps_le_coe_iff.mp (hasStoppedBy_eq_true_iff.mp hb1)
        rcases Nat.of_le_succ hjle with hjk | rfl
        · exact absurd (hasStoppedBy_eq_true_iff.mpr (stoppedSteps_le_coe_iff.mpr ⟨j, hjk, hj⟩))
            (by simp [hb])
        · rw [hj]; rfl
    · rw [show hasStoppedBy D (k + 1) ω = true from hasStoppedBy_eq_true_iff.mpr <|
        (hasStoppedBy_eq_true_iff.mp hb).trans (WithTop.coe_le_coe.mpr (Nat.le_succ k))]; rfl
private lemma measurableSpace_stoppedStepsMin_eq_comap [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (K : ℕ) :
    (isStoppingTime_stoppedStepsMin D K).measurableSpace =
      MeasurableSpace.comap (stoppedHist D K) inferInstance := by
  let hτ := isStoppingTime_stoppedSteps D
  induction K with
  | zero =>
    exact le_antisymm ((isStoppingTime_stoppedStepsMin D 0).measurableSpace_le_of_le_const fun _ ↦
        min_le_right _ _)
      ((isStoppingTime_stoppedStepsMin D 0).le_measurableSpace_of_const_le fun _ ↦ bot_le) |>.trans
      (by rw [trajFiltration_def]; rfl)
  | succ K ih =>
    have hcomap_le : MeasurableSpace.comap (stoppedHist D (K + 1)) inferInstance ≤
        (isStoppingTime_stoppedStepsMin D (K + 1)).measurableSpace := by
      refine Measurable.comap_le ?_
      dsimp only [StoppedHist, instMeasurableSpaceStoppedHist, stoppedHist]
      refine ((ih ▸ comap_measurable (stoppedHist D K)).mono
          ((isStoppingTime_stoppedStepsMin D K).measurableSpace_mono
            (isStoppingTime_stoppedStepsMin D (K + 1)) fun _ ↦
              min_le_min_left _ (WithTop.coe_le_coe.mpr (Nat.le_succ K))) le_rfl).prodMk
        fun T hT ↦ ?_
      let Ale : Set (TrajSpace V A X) := {ω | stoppedSteps D ω ≤ (K : WithTop ℕ)}
      have hAle : MeasurableSet[(isStoppingTime_stoppedStepsMin D (K + 1)).measurableSpace] Ale :=
        (hτ.measurableSet_min_const_iff _).mpr
          ⟨hτ.measurableSet_le' K, (trajFiltration D).mono (Nat.le_succ K) _ (hτ K)⟩
      let W : Set (TrajSpace V A X) :=
        Aleᶜ ∩ (fun ω ↦ (obsAt D K ω, randAt (K + 1) ω)) ⁻¹' (Sum.inr ⁻¹' T)
      have hWK1 : MeasurableSet[trajFiltration D (K + 1)] W :=
        ((trajFiltration D).mono (Nat.le_succ K) _ (hτ K).compl).inter
          (((measurable_obsAt_trajFiltration_succ D K).prodMk
            (measurable_randAt_trajFiltration D (K + 1))) (measurable_inr hT))
      have hW : MeasurableSet[(isStoppingTime_stoppedStepsMin D (K + 1)).measurableSpace] W := by
        refine (hτ.measurableSet_min_const_iff _).mpr
          ⟨⟨le_iSup (trajFiltration D) (K + 1) _ hWK1, fun j ↦ ?_⟩, hWK1⟩
        rcases le_or_gt j K with hjK | hKj
        · convert @MeasurableSet.empty _ (trajFiltration D j)
          exact Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨⟨hnot, _⟩, hlej⟩ ↦
            hnot (hlej.trans (WithTop.coe_le_coe.mpr hjK))
        · exact ((trajFiltration D).mono hKj _ hWK1).inter (hτ j)
      by_cases hin : Sum.inl false ∈ T
      · convert hAle.union hW using 1; ext ω; simp only [stoppedStepOut, Ale, W, Set.mem_preimage,
          Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        cases hb : hasStoppedBy D K ω
        · simp [not_le.mpr (hasStoppedBy_eq_false_iff.mp hb)]
        · simp [hasStoppedBy_eq_true_iff.mp hb, hin]
      · convert hW using 1; ext ω; simp only [stoppedStepOut, Ale, W, Set.mem_preimage,
          Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        cases hb : hasStoppedBy D K ω
        · simp [not_le.mpr (hasStoppedBy_eq_false_iff.mp hb)]
        · simp [hasStoppedBy_eq_true_iff.mp hb, hin]
    refine le_antisymm (fun S hS ↦ ?_) hcomap_le
    change MeasurableSet[(hτ.min_const (K + 1)).measurableSpace] S at hS
    rw [hτ.measurableSet_min_const_iff] at hS
    have hS1 : MeasurableSet[MeasurableSpace.comap (stoppedHist D (K + 1)) inferInstance]
        (S ∩ {ω | stoppedSteps D ω ≤ (K : WithTop ℕ)}) := by
      have h1 : MeasurableSet[(isStoppingTime_stoppedStepsMin D K).measurableSpace]
          (S ∩ {ω | stoppedSteps D ω ≤ (K : WithTop ℕ)}) :=
        (hτ.measurableSet_min_const_iff _).mpr ⟨hS.1.inter (hτ.measurableSet_le' K), hS.1.2 K⟩
      rw [ih] at h1; rcases h1 with ⟨U1, hU1, hU1_eq⟩
      exact ⟨Prod.fst ⁻¹' U1, measurable_fst hU1, hU1_eq⟩
    rw [trajFiltration_def] at hS; rcases hS.2 with ⟨U2, hU2, rfl⟩
    refine (Set.inter_union_compl (stepHist D (K + 1) ⁻¹' U2) _).symm ▸ hS1.union
      ⟨recoverStepHist (K + 1) ⁻¹' (Sum.inr '' U2),
        (measurable_recoverStepHist (K + 1)) hU2.inr_image, ?_⟩
    ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      recoverStepHist_stoppedHist_succ]
    cases hb : hasStoppedBy D K ω
    · simp [not_le.mpr (hasStoppedBy_eq_false_iff.mp hb)]
    · simp [hasStoppedBy_eq_true_iff.mp hb]
private lemma measurable_stoppedHist [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (K : ℕ) : Measurable (stoppedHist D K) :=
  (measurableSpace_stoppedStepsMin_eq_comap D K ▸ comap_measurable (stoppedHist D K)).mono
    (isStoppingTime_stoppedStepsMin D K).measurableSpace_le le_rfl
private lemma measurable_stoppedHist_trajFiltration [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (K : ℕ) : Measurable[trajFiltration D K] (stoppedHist D K) :=
  (measurableSpace_stoppedStepsMin_eq_comap D K ▸ comap_measurable (stoppedHist D K)).mono
    ((isStoppingTime_stoppedStepsMin D K).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _)
    le_rfl
private noncomputable def stepLaw (Pobs : Θ → A → Measure X) (D : BanditChangeDetector V A X)
    (ϑ : Θ) : Bool ⊕ A → Measure (Bool ⊕ (X × V))
  | Sum.inl b => Measure.dirac (Sum.inl b) | Sum.inr a => ((Pobs ϑ a).prod D.randLaw).map Sum.inr
private instance instIsProbabilityMeasureStepLaw (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (D : BanditChangeDetector V A X)
    (ϑ : Θ) (o : Bool ⊕ A) : IsProbabilityMeasure (stepLaw Pobs D ϑ o) := by
  rcases o with b | a; · dsimp [stepLaw]; infer_instance
  · exact isProbabilityMeasure_map_of_measurable _ measurable_inr
private lemma klDiv_stepLaw (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (D : BanditChangeDetector V A X) (θ θ₀ : Θ) (o : Bool ⊕ A) :
    klDiv (stepLaw Pobs D θ o) (stepLaw Pobs D θ₀ o) =
      Sum.elim (fun _ ↦ 0) (fun a ↦ marginalKL Pobs θ θ₀ a) o := by
  rcases o with b | a; · exact klDiv_self _
  · dsimp [stepLaw]
    rw [klDiv_map_inr, MeasureTheory.Measure.klDiv_prod_left, measure_univ, one_mul, marginalKL_def]
private def localCoords (K : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (Finset.range (K + 1)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.range K).map ⟨Sum.inr, Sum.inr_injective⟩
private lemma localCoords_subset_succ {K : ℕ} {p : ℕ ⊕ ℕ} (hp : p ∈ localCoords K) :
    p ∈ localCoords (K + 1) := by
  simp only [localCoords, Finset.mem_union, Finset.mem_map, Finset.mem_range,
    Function.Embedding.coeFn_mk] at hp ⊢
  exact hp.imp (fun ⟨j, hj, h⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, h⟩)
    (fun ⟨j, hj, h⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, h⟩)
private lemma trajFiltration_le_comap_localCoords [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (K : ℕ) :
    trajFiltration D K ≤
      MeasurableSpace.comap ((localCoords K).restrict (π := TrajCoord V A X)) inferInstance := by
  let mL : ℕ → MeasurableSpace (TrajSpace V A X) := fun N ↦
    MeasurableSpace.comap ((localCoords N).restrict (π := TrajCoord V A X)) inferInstance
  have hm_res : ∀ N, Measurable[mL N] ((localCoords N).restrict (π := TrajCoord V A X)) :=
    fun N ↦ comap_measurable _
  rw [trajFiltration_def]; refine Measurable.comap_le ?_
  induction K with
  | zero =>
    exact (show stepHist D 0 =
        (fun z : ∀ p : localCoords 0, TrajCoord V A X p.1 ↦
          ((Fin.elim0 : Fin 0 → V × X), (z ⟨Sum.inl 0, by simp [localCoords]⟩ : V))) ∘
        (localCoords 0).restrict by
      ext ω i <;> try (rw [stepHist_def, pastPairs_zero]; exact Fin.elim0 i)
      rw [stepHist_def, randAt_def]; rfl) ▸ ((measurable_pi_iff.mpr fun i ↦ Fin.elim0 i).prodMk
      (measurable_pi_apply (⟨Sum.inl 0, by simp [localCoords]⟩ : localCoords 0))).comp (hm_res 0)
  | succ K ih =>
    let subProj : (∀ p : localCoords (K + 1), TrajCoord V A X p.1) →
        (∀ q : localCoords K, TrajCoord V A X q.1) := fun g q ↦ g ⟨q.1, localCoords_subset_succ q.2⟩
    have hprev : Measurable[mL (K + 1)] (stepHist D K) := ih.mono (Measurable.comap_le
      (show Measurable[mL (K + 1)] (subProj ∘ (localCoords (K + 1)).restrict) from
        (measurable_pi_iff.mpr fun q : localCoords K ↦
          measurable_pi_apply (⟨q.1, localCoords_subset_succ q.2⟩ : localCoords (K + 1))).comp
          (hm_res (K + 1)))) le_rfl
    have harm : Measurable[mL (K + 1)] (armObsAt (V := V) (A := A) (X := X) K) :=
      (show armObsAt (V := V) (A := A) (X := X) K =
          (fun z : ∀ p : localCoords (K + 1), TrajCoord V A X p.1 ↦
            z ⟨Sum.inr K, by simp [localCoords]⟩) ∘ (localCoords (K + 1)).restrict by
        ext ω a; rw [armObsAt_def]; rfl) ▸
      (measurable_pi_apply (⟨Sum.inr K, by simp [localCoords]⟩ : localCoords (K + 1))).comp
        (hm_res (K + 1))
    have hobs : Measurable[mL (K + 1)] (obsAt D K) :=
      (show obsAt D K = fun ω ↦ armObsAt K ω (D.actionRule K (stepHist D K ω)) by
        ext ω; rw [obsAt_def, actionAt_def]) ▸
      @measurable_eval_action _ _ _ (mL (K + 1)) _ _ _ _ _ _ harm
        ((D.measurable_actionRule K).comp hprev)
    rw [show stepHist D (K + 1) =
        fun ω ↦ snocStepHist K (stepHist D K ω) (obsAt D K ω, randAt (K + 1) ω) by
      ext ω : 1; exact (snocStepHist_stepHist D K ω).symm]
    exact (measurable_snocStepHist K).comp (hprev.prodMk (hobs.prodMk
      ((show randAt (V := V) (A := A) (X := X) (K + 1) =
          (fun z : ∀ p : localCoords (K + 1), TrajCoord V A X p.1 ↦
            z ⟨Sum.inl (K + 1), by simp [localCoords]⟩) ∘ (localCoords (K + 1)).restrict by
        ext ω; rw [randAt_def]; rfl) ▸
      (measurable_pi_apply (⟨Sum.inl (K + 1), by simp [localCoords]⟩ : localCoords (K + 1))).comp
        (hm_res (K + 1)))))
private lemma indep_trajFiltration_armObs_rand [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (D : BanditChangeDetector V A X) (θseq : ℕ → Θ) (K : ℕ) (a : A) :
    Indep (trajFiltration D K)
      (MeasurableSpace.comap
        (fun ω : TrajSpace V A X ↦ (armObsAt K ω a, randAt (K + 1) ω)) inferInstance)
      (Measure.infinitePi (coordMeasureFamily Pobs D θseq)) ∧
    (Measure.infinitePi (coordMeasureFamily Pobs D θseq)).map
      (fun ω : TrajSpace V A X ↦ (armObsAt K ω a, randAt (K + 1) ω)) =
        (Pobs (θseq K) a).prod D.randLaw := by
  classical
  let M := Measure.infinitePi (coordMeasureFamily Pobs D θseq)
  let Tset : Finset (ℕ ⊕ ℕ) := {Sum.inr K, Sum.inl (K + 1)}
  have hdisj : Disjoint (localCoords K) Tset := by
    rw [Finset.disjoint_right]; rintro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
    · simp [localCoords]
    · rw [Finset.mem_singleton.mp hp]; simp [localCoords]
  have hpair_le : MeasurableSpace.comap
      (fun ω : TrajSpace V A X ↦ (armObsAt K ω a, randAt (K + 1) ω)) inferInstance ≤
      MeasurableSpace.comap (Tset.restrict (π := TrajCoord V A X)) inferInstance :=
    (show (fun ω : TrajSpace V A X ↦ (armObsAt K ω a, randAt (K + 1) ω)) =
        (fun (g : ∀ p : Tset, TrajCoord V A X p.1) ↦
          ((g ⟨Sum.inr K, by simp [Tset]⟩ : A → X) a,
            (g ⟨Sum.inl (K + 1), by simp [Tset]⟩ : V))) ∘ Tset.restrict by
      ext ω <;> [rw [armObsAt_def]; rw [randAt_def]] <;> rfl) ▸
    Measurable.comap_le ((((measurable_pi_apply a).comp
      (measurable_pi_apply (⟨Sum.inr K, by simp [Tset]⟩ : Tset))).prodMk
      (measurable_pi_apply (⟨Sum.inl (K + 1), by simp [Tset]⟩ : Tset))).comp (comap_measurable _))
  refine ⟨indep_of_indep_of_le_left (indep_of_indep_of_le_right
    ((iIndepFun_coord_infinitePi Pobs D θseq).indepFun_finset (localCoords K) Tset hdisj
      fun p ↦ measurable_pi_apply p) hpair_le) (trajFiltration_le_comap_localCoords D K), ?_⟩
  have hind_coords : IndepFun (armObsAt (V := V) (A := A) (X := X) K) (randAt (K + 1)) M := by
    rw [funext (armObsAt_def K), funext (randAt_def (K + 1))]
    exact (iIndepFun_coord_infinitePi Pobs D θseq).indepFun Sum.inr_ne_inl
  have hmap_eq := (indepFun_iff_map_prod_eq_prod_map_map
    ((measurable_pi_apply a).comp (measurable_armObsAt K)).aemeasurable
    (measurable_randAt (K + 1)).aemeasurable).mp
      (hind_coords.comp (measurable_pi_apply a) measurable_id)
  change M.map (fun ω ↦ (armObsAt K ω a, randAt (K + 1) ω)) =
    (M.map (fun ω ↦ armObsAt K ω a)).prod (M.map (randAt (K + 1))) at hmap_eq
  rw [hmap_eq, map_armObsAt_eval_infinitePi, map_randAt_infinitePi]
private lemma restrict_map_stoppedHist_succ [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (D : BanditChangeDetector V A X) (θseq : ℕ → Θ) (K : ℕ)
    {E : Set (TrajSpace V A X)} (hEK : MeasurableSet[trajFiltration D K] E)
    (hME : Measure.infinitePi (coordMeasureFamily Pobs D θseq) E ≠ 0) (o : Bool ⊕ A) :
    let M := Measure.infinitePi (coordMeasureFamily Pobs D θseq)
    (((M[|E]).map (stoppedHist D (K + 1))).restrict
      ((activeAction D K ⁻¹' {o}) ×ˢ (Set.univ : Set (Bool ⊕ (X × V))))) =
      (((M[|E]).map (stoppedHist D K)).restrict (activeAction D K ⁻¹' {o})).prod
        (stepLaw Pobs D (θseq K) o) := by
  intro M
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hME
  have _ := isProbabilityMeasure_map_of_measurable (M[|E]) (measurable_stoppedHist D K)
  have hE_amb : MeasurableSet E := (trajFiltration D).le K E hEK
  let So : Set (StoppedHist V X K) := activeAction D K ⁻¹' {o}
  have hSo : MeasurableSet So := (measurable_activeAction D K) (measurableSet_singleton_sum o)
  symm; refine MeasureTheory.Measure.prod_eq fun U T hU hT ↦ ?_
  rw [Measure.restrict_apply (hU.prod hT), show (U ×ˢ T) ∩ (So ×ˢ Set.univ) = (U ∩ So) ×ˢ T by
      ext ⟨_, _⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]; tauto,
    Measure.restrict_apply hU,
    Measure.map_apply (measurable_stoppedHist D (K + 1)) ((hU.inter hSo).prod hT),
    Measure.map_apply (measurable_stoppedHist D K) (hU.inter hSo)]
  rcases o with b | a
  · cases b
    · dsimp [stepLaw]; rw [Measure.dirac_apply' _ hT]
      by_cases hin : Sum.inl false ∈ T
      · rw [show stoppedHist D (K + 1) ⁻¹' ((U ∩ So) ×ˢ T) = stoppedHist D K ⁻¹' (U ∩ So) by
            ext ω; simp only [stoppedHist, stoppedStepOut, So, Set.mem_preimage, Set.mem_prod,
              Set.mem_inter_iff, Set.mem_singleton_iff, activeAction_stoppedHist]
            cases hasStoppedBy D K ω <;> simp [hin],
          Set.indicator_of_mem hin, Pi.one_apply, mul_one]; rfl
      · rw [show stoppedHist D (K + 1) ⁻¹' ((U ∩ So) ×ˢ T) = ∅ by
            ext ω; simp only [stoppedHist, stoppedStepOut, So, Set.mem_preimage, Set.mem_prod,
              Set.mem_inter_iff, Set.mem_singleton_iff, activeAction_stoppedHist]
            cases hasStoppedBy D K ω <;> simp [hin],
          Set.indicator_of_notMem hin, measure_empty, mul_zero]
    · have hempty : stoppedHist D K ⁻¹' (U ∩ So) = ∅ := by
        ext ω; simp only [So, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff,
          activeAction_stoppedHist]; cases hasStoppedBy D K ω <;> simp
      have hempty2 : stoppedHist D (K + 1) ⁻¹' ((U ∩ So) ×ˢ T) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦
          Set.eq_empty_iff_forall_notMem.mp hempty ω (Set.mem_prod.mp h).1
      rw [hempty, hempty2, measure_empty, zero_mul]
  · let F : Set (TrajSpace V A X) := stoppedHist D K ⁻¹' (U ∩ So)
    let G : Set (TrajSpace V A X) :=
      (fun ω ↦ (armObsAt K ω a, randAt (K + 1) ω)) ⁻¹' (Sum.inr ⁻¹' T)
    have hm_pair :
        Measurable (fun ω : TrajSpace V A X ↦ (armObsAt K ω a, randAt (K + 1) ω)) :=
      ((measurable_pi_apply a).comp (measurable_armObsAt K)).prodMk (measurable_randAt (K + 1))
    obtain ⟨hind, hmap_pair⟩ := indep_trajFiltration_armObs_rand Pobs D θseq K a
    have hpre : stoppedHist D (K + 1) ⁻¹' ((U ∩ So) ×ˢ T) = F ∩ G := by
      ext ω; simp only [stoppedHist, stoppedStepOut, F, G, So, Set.mem_preimage, Set.mem_prod,
        Set.mem_inter_iff, Set.mem_singleton_iff, activeAction_stoppedHist, obsAt_def]
      cases hasStoppedBy D K ω
      · simp only [Sum.inr.injEq]; exact ⟨fun ⟨⟨h1, ha⟩, h2⟩ ↦ ⟨⟨h1, ha⟩, ha ▸ h2⟩,
          fun ⟨⟨h1, ha⟩, h2⟩ ↦ ⟨⟨h1, ha⟩, ha.symm ▸ h2⟩⟩
      · simp
    have hEF_ind := (Indep_iff _ _ M).mp hind (E ∩ F) G
      (hEK.inter ((measurable_stoppedHist_trajFiltration D K) (hU.inter hSo)))
      ⟨Sum.inr ⁻¹' T, measurable_inr hT, rfl⟩
    have hMG : M G = stepLaw Pobs D (θseq K) (Sum.inr a) T := by
      dsimp [stepLaw, G]
      rw [Measure.map_apply measurable_inr hT, ← hmap_pair,
        Measure.map_apply hm_pair (measurable_inr hT)]
    rw [hpre, ProbabilityTheory.cond_apply hE_amb, ProbabilityTheory.cond_apply hE_amb,
      ← Set.inter_assoc, hEF_ind, hMG, mul_assoc]
private lemma measurable_postChangePlayCountMin [DecidableEq A] [Countable A]
    [MeasurableSingletonClass A] (D : BanditChangeDetector V A X) (η K : ℕ) (a : A) :
    Measurable (fun ω : TrajSpace V A X ↦
      ((∑ n ∈ Finset.Ico (η - 1) (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA,
        if actionAt D n ω = a then 1 else 0 : ℕ) : ℝ≥0∞)) :=
  (show (fun ω : TrajSpace V A X ↦
      ((∑ n ∈ Finset.Ico (η - 1) (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA,
        if actionAt D n ω = a then 1 else 0 : ℕ) : ℝ≥0∞)) =
      fun ω ↦ ∑ n ∈ Finset.Ico (η - 1) K,
        if n < (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA ∧ actionAt D n ω = a
          then (1 : ℝ≥0∞) else 0 by
    ext ω
    have hleK : (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA ≤ K :=
      WithTop.untopA_le (min_le_right _ _)
    rw [Nat.cast_sum, ← show (Finset.Ico (η - 1) K).filter
        (fun n ↦ n < (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA) =
        Finset.Ico (η - 1) (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA by
      ext n; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n < (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA <;>
      by_cases ha : actionAt D n ω = a <;> simp [hn, ha]) ▸
  Finset.measurable_sum _ fun n _ ↦ Measurable.ite ((measurableSet_lt measurable_const
    (((isStoppingTime_stoppedSteps D).min_const K).measurable'.untopA)).inter
    ((measurable_actionAt D n) (measurableSet_singleton a))) measurable_const measurable_const
/-- Exact finite-horizon conditional stopped-trajectory Kullback–Leibler divergence identity at
truncation horizon `K` for any pre-change event `E ∈ trajFiltration D (η - 1)` of positive
no-change probability. -/
theorem klDiv_stoppedCondLawMin [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {η : ℕ} (hη : 1 ≤ η) (θ : Θ) (K : ℕ)
    {E : Set (TrajSpace V A X)} (hE : MeasurableSet[trajFiltration D (η - 1)] E)
    (hE0 : noChangeMeasure Pobs θ₀ D E ≠ 0) :
    klDiv (stoppedCondLawMin (changeMeasure Pobs θ₀ D η θ) D K E)
          (stoppedCondLawMin (noChangeMeasure Pobs θ₀ D) D K E) =
      ∑ a : A, marginalKL Pobs θ θ₀ a *
        ∫⁻ ω, ((∑ n ∈ Finset.Ico (η - 1) (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA,
          if actionAt D n ω = a then 1 else 0 : ℕ) : ℝ≥0∞)
          ∂((changeMeasure Pobs θ₀ D η θ)[|E]) := by
  let P := changeMeasure Pobs θ₀ D η θ; let Q := noChangeMeasure Pobs θ₀ D
  have hPE_eq : P E = Q E := changeMeasure_eq_noChangeMeasure_of_measurableSet Pobs θ₀ D hη θ hE
  have hPE0 : P E ≠ 0 := hPE_eq.symm ▸ hE0
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hPE0
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hE0
  have hE_amb : MeasurableSet E := (trajFiltration D).le (η - 1) E hE
  have hpre_eq : ∀ {N : ℕ}, N ≤ η - 1 →
      stoppedCondLawMin P D N E = stoppedCondLawMin Q D N E := fun {N} hN ↦ by
    refine @Measure.ext _ (isStoppingTime_stoppedStepsMin D N).measurableSpace _ _ fun S hS ↦ ?_
    have hS_η : MeasurableSet[trajFiltration D (η - 1)] S := (trajFiltration D).mono hN S
      (((isStoppingTime_stoppedStepsMin D N).measurableSpace_le_of_le_const
        fun _ ↦ min_le_right _ _) S hS)
    rw [stoppedCondLawMin, stoppedCondLawMin,
      trim_measurableSet_eq (isStoppingTime_stoppedStepsMin D N).measurableSpace_le hS,
      trim_measurableSet_eq (isStoppingTime_stoppedStepsMin D N).measurableSpace_le hS,
      ProbabilityTheory.cond_apply hE_amb, ProbabilityTheory.cond_apply hE_amb, hPE_eq,
      changeMeasure_eq_noChangeMeasure_of_measurableSet Pobs θ₀ D hη θ (hE.inter hS_η)]
  induction K with
  | zero => rw [hpre_eq (Nat.zero_le _), stoppedCondLawMin, klDiv_trim_self]; simp
  | succ K ih =>
    rcases lt_or_ge K (η - 1) with hKlt | hKge
    · rw [hpre_eq hKlt, stoppedCondLawMin, klDiv_trim_self]
      have hempty : ∀ ω : TrajSpace V A X,
          Finset.Ico (η - 1) (min (stoppedSteps D ω) ((K + 1 : ℕ) : WithTop ℕ)).untopA = ∅ :=
        fun ω ↦ Finset.Ico_eq_empty fun hlt ↦ by
          have hle : (min (stoppedSteps D ω) ((K + 1 : ℕ) : WithTop ℕ)).untopA ≤ K + 1 :=
            WithTop.untopA_le (min_le_right _ _); omega
      simp_rw [hempty]; simp
    · have hEK : MeasurableSet[trajFiltration D K] E := (trajFiltration D).mono hKge E hE
      have hkl_map : ∀ N : ℕ, klDiv (stoppedCondLawMin P D N E) (stoppedCondLawMin Q D N E) =
          klDiv ((P[|E]).map (stoppedHist D N)) ((Q[|E]).map (stoppedHist D N)) := fun N ↦ by
        rw [stoppedCondLawMin, stoppedCondLawMin,
          klDiv_map_eq_klDiv_trim_comap (P[|E]) (Q[|E]) (measurable_stoppedHist D N)]
        exact klDiv_trim_eq_of_eq (measurableSpace_stoppedStepsMin_eq_comap D N) _ _ _ _
      rw [hkl_map (K + 1)]
      let μK := (P[|E]).map (stoppedHist D K); let νK := (Q[|E]).map (stoppedHist D K)
      let μK1 := (P[|E]).map (stoppedHist D (K + 1)); let νK1 := (Q[|E]).map (stoppedHist D (K + 1))
      have _ := isProbabilityMeasure_map_of_measurable (P[|E]) (measurable_stoppedHist D K)
      have _ := isProbabilityMeasure_map_of_measurable (Q[|E]) (measurable_stoppedHist D K)
      have _ := isProbabilityMeasure_map_of_measurable (P[|E]) (measurable_stoppedHist D (K + 1))
      have _ := isProbabilityMeasure_map_of_measurable (Q[|E]) (measurable_stoppedHist D (K + 1))
      let S : Bool ⊕ A → Set (StoppedHist V X K) := fun o ↦ activeAction D K ⁻¹' {o}
      let Epart : Bool ⊕ A → Set (StoppedHist V X (K + 1)) := fun o ↦ S o ×ˢ Set.univ
      have hSm : ∀ o, MeasurableSet (S o) := fun o ↦
        (measurable_activeAction D K) (measurableSet_singleton_sum o)
      have hSd : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
        Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hterm : ∀ o : Bool ⊕ A,
          klDiv (μK1.restrict (Epart o)) (νK1.restrict (Epart o)) =
            klDiv (μK.restrict (S o)) (νK.restrict (S o)) +
              μK (S o) * klDiv (stepLaw Pobs D θ o) (stepLaw Pobs D θ₀ o) := fun o ↦ by
        rw [show μK1.restrict (Epart o) = (μK.restrict (S o)).prod (stepLaw Pobs D θ o) by
            simpa only [μK1, μK, Epart, S, P, changeMeasure_def,
              changeParam_of_ge (by omega : η ≤ K + 1)] using
              restrict_map_stoppedHist_succ Pobs D (changeParam θ₀ η θ) K hEK
                (changeMeasure_def Pobs θ₀ D η θ ▸ hPE0) o,
          show νK1.restrict (Epart o) = (νK.restrict (S o)).prod (stepLaw Pobs D θ₀ o) by
            simpa only [νK1, νK, Epart, S, Q, noChangeMeasure_def] using
              restrict_map_stoppedHist_succ Pobs D (fun _ ↦ θ₀) K hEK
                (noChangeMeasure_def Pobs θ₀ D ▸ hE0) o,
          TauCeti.klDiv_prod_prod_eq_add (by rw [measure_univ, measure_univ]),
          measure_univ, one_mul, Measure.restrict_apply_univ]
      change klDiv μK1 νK1 = _
      rw [klDiv_eq_sum_restrict_partition μK1 νK1 (E := Epart)
          (fun o ↦ (hSm o).prod MeasurableSet.univ)
          (fun _ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
            Set.disjoint_left.mp (hSd hne) h1.1 h2.1) (by ext ⟨_, _⟩; simp [Epart, S])]
      simp_rw [hterm, Finset.sum_add_distrib,
        ← klDiv_eq_sum_restrict_partition μK νK (E := S) hSm hSd (by ext; simp [S])]
      change klDiv ((P[|E]).map (stoppedHist D K)) ((Q[|E]).map (stoppedHist D K)) + _ = _
      rw [← hkl_map K, ih]; simp_rw [klDiv_stepLaw]; rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, mul_zero, Finset.sum_const_zero, zero_add, Sum.elim_inr]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show μK (S (Sum.inr a)) =
            (P[|E]) {ω | (K : WithTop ℕ) < stoppedSteps D ω ∧ actionAt D K ω = a} by
          rw [Measure.map_apply (measurable_stoppedHist D K) (hSm (Sum.inr a))]
          congr 1; ext ω; simp only [S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            activeAction_stoppedHist]
          cases hb : hasStoppedBy D K ω
          · simp [hasStoppedBy_eq_false_iff.mp hb]
          · simp [not_lt.mpr (hasStoppedBy_eq_true_iff.mp hb)],
        mul_comm _ (marginalKL Pobs θ θ₀ a), ← mul_add, ← lintegral_indicator_one
          (show MeasurableSet {ω | (K : WithTop ℕ) < stoppedSteps D ω ∧ actionAt D K ω = a} by
            convert ((trajFiltration D).le K _ (isStoppingTime_stoppedSteps D K).compl).inter
              ((measurable_actionAt D K) (measurableSet_singleton a)) using 1
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
              Set.mem_preimage, Set.mem_singleton_iff, not_le]; rfl),
        ← lintegral_add_left (measurable_postChangePlayCountMin D η K a)]
      congr 1; refine lintegral_congr fun ω ↦ ?_
      rcases le_or_gt (stoppedSteps D ω) (K : WithTop ℕ) with hle | hgt
      · have hle1 : stoppedSteps D ω ≤ ((K + 1 : ℕ) : WithTop ℕ) :=
          hle.trans (WithTop.coe_le_coe.mpr (Nat.le_succ K))
        rw [min_eq_left hle, min_eq_left hle1,
          Set.indicator_of_notMem (show ¬((K : WithTop ℕ) < stoppedSteps D ω ∧ actionAt D K ω = a)
            from fun h ↦ absurd h.1 (not_lt.mpr hle)), add_zero]
      · have hge1 : ((K + 1 : ℕ) : WithTop ℕ) ≤ stoppedSteps D ω := by
          cases hs : stoppedSteps D ω with
          | top => exact le_top
          | coe t =>
            rw [hs, Nat.cast_withTop, WithTop.coe_lt_coe] at hgt
            exact Nat.cast_withTop (K + 1) ▸ WithTop.coe_le_coe.mpr hgt
        rw [show (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA = K from
            by rw [min_eq_right hgt.le]; rfl,
          show (min (stoppedSteps D ω) ((K + 1 : ℕ) : WithTop ℕ)).untopA = K + 1 from
            by rw [min_eq_right hge1]; rfl,
          Nat.Ico_succ_right_eq_insert_Ico hKge, Finset.sum_insert Finset.right_notMem_Ico,
          Nat.cast_add, add_comm]
        congr 1; by_cases ha : actionAt D K ω = a <;> simp [hgt, ha]
/-- Conditional stopped-trajectory Kullback–Leibler divergence decomposition into expected
post-change arm play counts weighted by marginal arm divergences `marginalKL Pobs θ θ₀ a`. -/
theorem lemma_divergence_cond [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {η : ℕ} (hη : 1 ≤ η) (θ : Θ)
    {E : Set (TrajSpace V A X)} (hE : MeasurableSet[trajFiltration D (η - 1)] E)
    (hE0 : noChangeMeasure Pobs θ₀ D E ≠ 0)
    (hfin : changeMeasure Pobs θ₀ D η θ ({ω | stoppingTime D ω = ⊤} ∩ E) = 0) :
    klDiv (stoppedCondLaw (changeMeasure Pobs θ₀ D η θ) D E)
          (stoppedCondLaw (noChangeMeasure Pobs θ₀ D) D E) =
      ∑ a : A, marginalKL Pobs θ θ₀ a *
        ∫⁻ ω, (postChangePlayCountFin D η a ω : ℝ≥0∞)
          ∂((changeMeasure Pobs θ₀ D η θ)[|E]) := by
  let P := changeMeasure Pobs θ₀ D η θ; let Q := noChangeMeasure Pobs θ₀ D
  have hPE0 : P E ≠ 0 :=
    (changeMeasure_eq_noChangeMeasure_of_measurableSet Pobs θ₀ D hη θ hE).symm ▸ hE0
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hPE0
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hE0
  let ℱmin : Filtration ℕ (inferInstance : MeasurableSpace (TrajSpace V A X)) :=
    { seq K := (isStoppingTime_stoppedStepsMin D K).measurableSpace
      mono' j k hjk := (isStoppingTime_stoppedStepsMin D j).measurableSpace_mono
        (isStoppingTime_stoppedStepsMin D k) fun _ ↦ min_le_min_left _ (WithTop.coe_le_coe.mpr hjk)
      le' K := (isStoppingTime_stoppedStepsMin D K).measurableSpace_le }
  have hℱ_sup : (isStoppingTime_stoppedSteps D).measurableSpace = ⨆ K : ℕ, ℱmin K :=
    stoppingTime_measurableSpace_eq_iSup_min_const (isStoppingTime_stoppedSteps D)
  have hlhs : klDiv (stoppedCondLaw P D E) (stoppedCondLaw Q D E) =
      ⨆ K : ℕ, klDiv (stoppedCondLawMin P D K E) (stoppedCondLawMin Q D K E) := by
    rw [stoppedCondLaw, stoppedCondLaw,
      klDiv_trim_eq_of_eq hℱ_sup (isStoppingTime_stoppedSteps D).measurableSpace_le
        (iSup_le ℱmin.le), klDiv_trim_iSup_filtration ℱmin (P[|E]) (Q[|E])]; rfl
  let countK : A → ℕ → TrajSpace V A X → ℝ≥0∞ := fun a K ω ↦
    ((∑ n ∈ Finset.Ico (η - 1) (min (stoppedSteps D ω) (K : WithTop ℕ)).untopA,
      if actionAt D n ω = a then 1 else 0 : ℕ) : ℝ≥0∞)
  have hK : ∀ K : ℕ, klDiv (stoppedCondLawMin P D K E) (stoppedCondLawMin Q D K E) =
      ∑ a : A, marginalKL Pobs θ θ₀ a * ∫⁻ ω, countK a K ω ∂(P[|E]) := fun K ↦
    klDiv_stoppedCondLawMin Pobs θ₀ D hη θ K hE hE0
  have hcount_mono : ∀ a : A, Monotone (fun K ↦ countK a K) := fun a j k hjk ω ↦
    Nat.cast_le.mpr <| Finset.sum_le_sum_of_subset <| Finset.Ico_subset_Ico_right <|
      WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
        (min_le_min_left _ (WithTop.coe_le_coe.mpr hjk))
  rw [hlhs]; simp_rw [hK]
  rw [← finset_sum_iSup_of_monotone (f := fun a K ↦
      marginalKL Pobs θ θ₀ a * ∫⁻ ω, countK a K ω ∂(P[|E])) Finset.univ
    (fun a _ _ _ hjk ↦ mul_le_mul_of_nonneg_left (lintegral_mono (hcount_mono a hjk)) bot_le)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← ENNReal.mul_iSup,
    ← lintegral_iSup (fun K ↦ measurable_postChangePlayCountMin D η K a) (hcount_mono a)]
  congr 1; refine lintegral_congr_ae ((ae_iff.mpr (by
    simp only [not_not, ← stoppingTime_eq_top_iff]
    rw [ProbabilityTheory.cond_apply ((trajFiltration D).le (η - 1) E hE),
      Set.inter_comm, hfin, mul_zero]) : ∀ᵐ ω ∂(P[|E]), stoppedSteps D ω ≠ ⊤).mono fun ω hω ↦ ?_)
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hω
  dsimp [countK]; rw [postChangePlayCountFin_def]
  refine le_antisymm (iSup_le fun K ↦ Nat.cast_le.mpr <| Finset.sum_le_sum_of_subset <|
    Finset.Ico_subset_Ico_right (WithTop.untopA_mono (hT ▸ WithTop.coe_ne_top) (min_le_left _ _)))
    (le_iSup_of_le T ?_)
  rw [← hT, Nat.cast_withTop, min_self]
end StoppedTrajectoryKL
end
end Papers.arxiv_2107_10492
