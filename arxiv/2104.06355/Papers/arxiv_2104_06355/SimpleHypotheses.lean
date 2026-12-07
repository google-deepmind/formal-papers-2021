module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Martingale.VonBahrEsseen
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2104_06355.Defs
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Simple Hypothesis Testing Bounds for `arXiv:2104.06355v1`

This module formalizes Section 2 and Appendix (Proof of Corollary 1) of M. V. Burnashev,
*"On Minimax Detection of Gaussian Stochastic Sequences and Gaussian Stationary Signals"*
(`arXiv:2104.06355v1`):

* Theorem 3 (Eq. (33) and Eq. (34)): non-asymptotic lower and upper bounds on
  `β(α, M_n)` in terms of `D(I_n || M_n)` and the quantile `μ₀(α, M_n)` (Eq. (35)).
* Corollary 1 (Eq. (37)): the `(3 C_p n / α)^{1/p}` bound on `μ₀(α, M_n)` for `1 < p ≤ 2`
  via the Von Bahr--Esseen inequality (`PaperLib.Probability.Martingale.VonBahrEsseen`).
* Fixed-`α` strong converse and Stein's limit (Eq. (20)) under Assumptions I--II, plus a
  general Chernoff upper bound on LRT miss probabilities used in minimax and counterexample modules.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. Binary entropy and Theorem 3 lower bound (Eq. (33)) -/

private lemma binEntropy_eq (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [Real.negMulLog]
  ring

/-- `p ↦ Real.binEntropy p / p` is antitone on `(0, 1]`. -/
theorem binEntropy_div_antitoneOn :
    AntitoneOn (fun p ↦ Real.binEntropy p / p) (Set.Ioc 0 1) := by
  have hd_h (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
      HasDerivAt Real.binEntropy (Real.log (1 - p) - Real.log p) p := by
    have hp0 : 0 < p := hp.1
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hd_log1 : HasDerivAt (fun x ↦ Real.log x) p⁻¹ p := Real.hasDerivAt_log hp0.ne'
    have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
    have hd_log2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-(1 - p)⁻¹) p := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log h1p.ne').comp p hd_sub
    have h1 : HasDerivAt (fun x ↦ -x * Real.log x) (-1 * Real.log p + (-p) * p⁻¹) p :=
      ((hasDerivAt_id p).neg).mul hd_log1
    have h2 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - p) + (1 - p) * (-(1 - p)⁻¹)) p :=
      hd_sub.mul hd_log2
    have heq : (fun x ↦ -x * Real.log x - (1 - x) * Real.log (1 - x)) = Real.binEntropy :=
      funext fun x ↦ (binEntropy_eq x).symm
    rw [← heq]
    convert h1.sub h2 using 1
    field_simp [hp0.ne', h1p.ne']
    ring
  have hIoo : AntitoneOn (fun p ↦ Real.binEntropy p / p) (Set.Ioo 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
    · exact Real.binEntropy_continuous.continuousOn.div continuousOn_id (fun p hp ↦ hp.1.ne')
    · intro p hp
      rw [interior_Ioo] at hp
      exact ((hd_h p hp).div (hasDerivAt_id p) hp.1.ne').differentiableAt.differentiableWithinAt
    · intro p hp
      rw [interior_Ioo] at hp
      have hd_div : HasDerivAt (fun x ↦ Real.binEntropy x / x)
          (Real.log (1 - p) / p ^ 2) p := by
        convert (hd_h p hp).div (hasDerivAt_id p) hp.1.ne' using 1
        · rfl
        · rw [binEntropy_eq]
          dsimp only [id]
          field_simp [hp.1.ne']
          ring
      rw [hd_div.deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (sub_pos.mpr hp.2).le (by linarith [hp.1])) (sq_nonneg p)
  intro a ha b hb hab
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · have hnonneg : 0 ≤ Real.binEntropy a / a :=
      div_nonneg (Real.binEntropy_nonneg ha.1.le ha.2) ha.1.le
    simpa using hnonneg
  · have ha1 : a < 1 := hab.trans_lt hb1
    exact hIoo ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ hab

/-- Pointwise data-processing lower bound (Eq. (33) for any single test `D`). -/
theorem log_missProbMatrix_ge_of_falseAlarmProb_le {n : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDm : MeasurableSet D) (hDα : falseAlarmProb D ≤ α) :
    Real.exp (-(klDivOne M + Real.binEntropy α) / (1 - α)) ≤ missProbMatrix D M ∧
    -(klDivOne M + Real.binEntropy α) / (1 - α) ≤ Real.log (missProbMatrix D M) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hp_ge : 1 - α ≤ (noiseLaw n).real D := by
    have hsum : (noiseLaw n).real D + (noiseLaw n).real Dᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl hDm (μ := noiseLaw n)
    rw [falseAlarmProb_def] at hDα
    linarith
  have hp0 : 0 < (noiseLaw n).real D := h1α.trans_le hp_ge
  have hp1 : (noiseLaw n).real D ≤ 1 := measureReal_le_one
  have hkl_fin : klDiv (noiseLaw n) (altLaw M) ≠ ∞ := by
    rw [noiseLaw_def, altLaw_def]
    exact klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hM
  have hbin := binaryKL_measureReal_le_klDiv (noiseLaw n) (altLaw M) hDm
  set p : unitInterval := ⟨(noiseLaw n).real D, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  set q : unitInterval := ⟨(altLaw M).real D, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  have hq_val : (q : ℝ) = missProbMatrix D M := by rw [missProbMatrix_def]
  have hp_val : (p : ℝ) = (noiseLaw n).real D := rfl
  have hq0 : 0 < (q : ℝ) := by
    by_contra hq_le
    have hq_zero : q = 0 := Subtype.ext (le_antisymm (not_lt.mp hq_le) measureReal_nonneg)
    have hp_ne : p ≠ 0 := fun hp_z ↦ hp0.ne' (congrArg Subtype.val hp_z)
    rw [hq_zero, binaryKL_zero_right, ite_eq_right hp_ne] at hbin
    exact hkl_fin (top_le_iff.mp hbin)
  have hlog_lb : -(klDivOne M + Real.binEntropy α) / (1 - α) ≤ Real.log (q : ℝ) := by
    rcases eq_or_lt_of_le (show (q : ℝ) ≤ 1 from measureReal_le_one) with hq1 | hq1
    · rw [hq1, Real.log_one]
      have hnum : 0 ≤ klDivOne M + Real.binEntropy α :=
        add_nonneg (klDivOne_nonneg M) (Real.binEntropy_nonneg hα0 hα1.le)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) h1α.le
    · rw [binaryKL_of_pos_of_lt_one p hq0 hq1, ← ENNReal.ofReal_toReal hkl_fin,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← klDivOne_def] at hbin
      have hp_log : -(klDivOne M + Real.binEntropy (p : ℝ)) / (p : ℝ) ≤ Real.log (q : ℝ) := by
        rcases eq_or_lt_of_le (show (p : ℝ) ≤ 1 from hp1) with hp_one | hp_lt
        · have hbin1 : -Real.log (q : ℝ) ≤ klDivOne M := by
            rw [hp_one, one_mul, sub_self, zero_mul, add_zero, one_div, Real.log_inv] at hbin
            exact hbin
          rw [hp_one, Real.binEntropy_one, add_zero, div_one]
          linarith
        · have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
          have h1q_le : 1 - (q : ℝ) ≤ 1 := sub_le_self _ hq0.le
          have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
          have hdecomp :
              (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
                (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) =
              -Real.binEntropy (p : ℝ) - (p : ℝ) * Real.log (q : ℝ) -
                (1 - (p : ℝ)) * Real.log (1 - (q : ℝ)) := by
            rw [Real.log_div (hp_val.symm ▸ hp0).ne' hq0.ne',
              Real.log_div h1p_pos.ne' h1q_pos.ne', binEntropy_eq]
            ring
          have hneg : 0 ≤ -(1 - (p : ℝ)) * Real.log (1 - (q : ℝ)) := by
            rw [neg_mul, neg_nonneg]
            exact mul_nonpos_of_nonneg_of_nonpos h1p_pos.le (Real.log_nonpos h1q_pos.le h1q_le)
          rw [hdecomp] at hbin
          have h1 : -(p : ℝ) * Real.log (q : ℝ) ≤ klDivOne M + Real.binEntropy (p : ℝ) := by
            linarith
          have h2 : -Real.log (q : ℝ) ≤ (klDivOne M + Real.binEntropy (p : ℝ)) / (p : ℝ) :=
            (le_div_iff₀' (hp_val.symm ▸ hp0)).mpr (by linarith)
          rw [neg_div]
          linarith
      have hmono :
          (klDivOne M + Real.binEntropy (p : ℝ)) / (p : ℝ) ≤
            (klDivOne M + Real.binEntropy (1 - α)) / (1 - α) := by
        have hd : klDivOne M / (p : ℝ) ≤ klDivOne M / (1 - α) :=
          div_le_div_of_nonneg_left (klDivOne_nonneg M) h1α hp_ge
        have hh : Real.binEntropy (p : ℝ) / (p : ℝ) ≤ Real.binEntropy (1 - α) / (1 - α) :=
          binEntropy_div_antitoneOn ⟨h1α, by linarith⟩ ⟨hp0, hp1⟩ hp_ge
        rw [add_div, add_div]
        exact add_le_add hd hh
      rw [Real.binEntropy_one_sub] at hmono
      rw [neg_div] at *
      linarith
  rw [← hq_val]
  refine ⟨?_, hlog_lb⟩
  have h1 : Real.exp (-(klDivOne M + Real.binEntropy α) / (1 - α)) ≤
      Real.exp (Real.log (q : ℝ)) :=
    Real.exp_le_exp.mpr hlog_lb
  rwa [Real.exp_log hq0] at h1

/-- **Theorem 3 (Lower Bound, Eq. (33))**:
For `0 ≤ α < 1` and `M.PosDef`, `β(α, M) > 0` and
`ln β(α, M) ≥ -(D(I_n || M_n) + h(α)) / (1 - α)`. -/
theorem theorem_3_lower {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    0 < simpleMissProb α M ∧
    -(klDivOne M + Real.binEntropy α) / (1 - α) ≤ Real.log (simpleMissProb α M) := by
  have hle : Real.exp (-(klDivOne M + Real.binEntropy α) / (1 - α)) ≤ simpleMissProb α M := by
    rw [simpleMissProb_def]
    refine le_csInf ?_ ?_
    · refine ⟨missProbMatrix Set.univ M, Set.univ, MeasurableSet.univ, ?_, rfl⟩
      simp [falseAlarmProb_def, hα0]
    · rintro _ ⟨D, hDm, hDα, rfl⟩
      exact (log_missProbMatrix_ge_of_falseAlarmProb_le hα0 hα1 hM hDm hDα).1
  have hpos : 0 < simpleMissProb α M := (Real.exp_pos _).trans_le hle
  refine ⟨hpos, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rwa [Real.log_exp] at hlog

theorem simpleMissProb_pos {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    0 < simpleMissProb α M :=
  (theorem_3_lower hα0 hα1 hM).1

theorem LRTRateClass.minimaxRateClass {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    {D : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    (h : LRTRateClass α M ℳ D) : MinimaxRateClass α M ℳ := by
  rw [lrtRateClass_def] at h
  rw [minimaxRateClass_def]
  rcases h with ⟨hD, hM, hpos, d, hlimM, hlimD⟩
  refine ⟨hM, hpos, d, hlimM, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimM hlimD ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hM_pd := hpos n (M n) (hM n)
    have hsm_pos : 0 < simpleMissProb α (M n) := simpleMissProb_pos hα0 hα1 hM_pd
    have hle := simpleMissProb_le_minimaxMissProb hα0 (hM n)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hsm_pos hle) hn_nonneg
  · refine Eventually.of_forall fun n ↦ ?_
    have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hℳ : (ℳ n).Nonempty := ⟨M n, hM n⟩
    have hM_pd := hpos n (M n) (hM n)
    have hsm_pos : 0 < simpleMissProb α (M n) := simpleMissProb_pos hα0 hα1 hM_pd
    have hmm_pos : 0 < minimaxMissProb α (ℳ n) :=
      hsm_pos.trans_le (simpleMissProb_le_minimaxMissProb hα0 (hM n))
    have hle := minimaxMissProb_le_missProb hℳ (hD n).1 (hD n).2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hmm_pos hle) hn_nonneg

/-! ### 2. Quantile `μ₀(α, M_n)` (Eq. (35)) and Theorem 3 upper bound (Eq. (34)) -/

/-- Quantile `μ₀(α, M_n)` (Eq. (35)):
`inf { μ | P_{I_n}(f_M(x) < D(I_n || M_n) - μ) ≤ α }`. -/
def mu0 {n : ℕ} (α : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { μ : ℝ | (noiseLaw n).real { x | llrFun M x < klDivOne M - μ } ≤ α }

theorem mu0_def {n : ℕ} (α : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    mu0 α M = sInf { μ : ℝ | (noiseLaw n).real { x | llrFun M x < klDivOne M - μ } ≤ α } := by rfl

theorem mu0_eq_zero_of_eq_one {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    mu0 α (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have hkl : klDivOne (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    rw [klDivOne_eq_closed_form Matrix.PosDef.one]; simp
  have hllr : ∀ x : EuclideanSpace ℝ (Fin n),
      llrFun (1 : Matrix (Fin n) (Fin n) ℝ) x = 0 := fun x ↦ by
    simp [llrFun_def]
  have hset : { μ : ℝ | (noiseLaw n).real { x | llrFun (1 : Matrix (Fin n) (Fin n) ℝ) x <
      klDivOne (1 : Matrix (Fin n) (Fin n) ℝ) - μ } ≤ α } = Set.Ici (0 : ℝ) := by
    ext μ
    simp only [Set.mem_ofPred_eq, hkl, hllr, zero_sub, Set.mem_Ici]
    by_cases hμ : 0 ≤ μ
    · have hemp : { _x : EuclideanSpace ℝ (Fin n) | (0 : ℝ) < -μ } = ∅ := by
        ext x; simp; linarith
      rw [hemp, measureReal_empty]
      simp [hα0, hμ]
    · have huniv : { _x : EuclideanSpace ℝ (Fin n) | (0 : ℝ) < -μ } = Set.univ := by
        ext x; simp; linarith
      rw [huniv, probReal_univ]
      simp [not_le.mpr hα1, hμ]
  rw [mu0_def, hset, csInf_Ici]

theorem mu0_set_nonempty_bddBelow {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    { μ : ℝ | (noiseLaw n).real { x | llrFun M x < klDivOne M - μ } ≤ α }.Nonempty ∧
    BddBelow { μ : ℝ | (noiseLaw n).real { x | llrFun M x < klDivOne M - μ } ≤ α } := by
  let S := { μ : ℝ | (noiseLaw n).real { x | llrFun M x < klDivOne M - μ } ≤ α }
  have htop_tend : Tendsto (fun k : ℕ ↦
      (noiseLaw n).real { x | llrFun M x < klDivOne M - (k : ℝ) }) atTop (𝓝 0) := by
    have hanti : Antitone fun k : ℕ ↦
        { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - (k : ℝ) } := by
      intro a b hab x hx
      change llrFun M x < klDivOne M - (b : ℝ) at hx
      change llrFun M x < klDivOne M - (a : ℝ)
      have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      linarith
    have hinter :
        ⋂ k : ℕ, { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - (k : ℝ) } = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨k, hk⟩ := exists_nat_gt (klDivOne M - llrFun M x)
      exact ⟨k, by linarith⟩
    have ht := tendsto_measure_iInter_atTop (μ := noiseLaw n)
      (fun k ↦ ((measurable_llrFun M) measurableSet_Iio).nullMeasurableSet) hanti
      ⟨0, measure_ne_top (noiseLaw n) _⟩
    have hinter' :
        (⋂ k : ℕ, llrFun M ⁻¹' Set.Iio (klDivOne M - (k : ℝ))) = ∅ := hinter
    rw [hinter', measure_empty] at ht
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hne : S.Nonempty := by
    obtain ⟨k, hk⟩ := (htop_tend.eventually (gt_mem_nhds hα0)).exists
    exact ⟨(k : ℝ), hk.le⟩
  have hbot_tend : Tendsto (fun k : ℕ ↦
      (noiseLaw n).real { x | llrFun M x < klDivOne M + (k : ℝ) }) atTop (𝓝 1) := by
    have hmono : Monotone fun k : ℕ ↦
        { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M + (k : ℝ) } := by
      intro a b hab x hx
      change llrFun M x < klDivOne M + (a : ℝ) at hx
      change llrFun M x < klDivOne M + (b : ℝ)
      have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      linarith
    have hunion : ⋃ k : ℕ, { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M + (k : ℝ) } =
        Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt (llrFun M x - klDivOne M)
      exact ⟨k, by linarith⟩
    have ht := tendsto_measure_iUnion_atTop (μ := noiseLaw n) hmono
    rw [hunion, measure_univ] at ht
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  have hbdd : BddBelow S := by
    obtain ⟨k, hk⟩ := (hbot_tend.eventually (lt_mem_nhds hα1)).exists
    refine ⟨-(k : ℝ), fun μ hμ ↦ ?_⟩
    by_contra hlt
    dsimp only [S, Set.mem_ofPred_eq] at hμ
    have hle : klDivOne M + (k : ℝ) ≤ klDivOne M - μ := by linarith [not_le.mp hlt]
    have hsub : { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M + (k : ℝ) } ⊆
        { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - μ } := fun x hx ↦
      hx.trans_le hle
    have hmeas_le := measureReal_mono hsub (μ := noiseLaw n) (measure_ne_top _ _)
    linarith [hμ, hk]
  exact ⟨hne, hbdd⟩

/-- The LRT acceptance region at threshold `D(I_n || M_n) - μ₀(α, M_n)` satisfies
`α(D_LR) ≤ α`. -/
theorem falseAlarmProb_acceptRegion_mu0_le {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    falseAlarmProb (acceptRegion M (klDivOne M - mu0 α M)) ≤ α := by
  have hcompl : (acceptRegion M (klDivOne M - mu0 α M))ᶜ =
      { x | llrFun M x < klDivOne M - mu0 α M } := by
    ext x
    simp only [Set.mem_compl_iff, acceptRegion_def, Set.mem_ofPred_eq, not_le]
  rw [falseAlarmProb_def, hcompl]
  obtain ⟨hne, hbdd⟩ := mu0_set_nonempty_bddBelow hα0 hα1 M
  let S := { μ : ℝ | (noiseLaw n).real { x | llrFun M x < klDivOne M - μ } ≤ α }
  have hup : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S := by
    intro a b ha hab
    have hsub : { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - b } ⊆
        { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - a } := fun x hx ↦ by
      change llrFun M x < klDivOne M - b at hx
      change llrFun M x < klDivOne M - a
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans ha
  have hmem_k (k : ℕ) : (noiseLaw n).real
      { x | llrFun M x < klDivOne M - (mu0 α M + ((k : ℝ) + 1)⁻¹) } ≤ α := by
    have hpos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (mu0 α M) hpos)
    exact hup huS hu_lt.le
  have hmono : Monotone fun k : ℕ ↦
      { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - (mu0 α M + ((k : ℝ) + 1)⁻¹) } := by
    intro a b hab x hx
    change llrFun M x < klDivOne M - (mu0 α M + ((a : ℝ) + 1)⁻¹) at hx
    change llrFun M x < klDivOne M - (mu0 α M + ((b : ℝ) + 1)⁻¹)
    have hle : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    linarith
  have hunion : (⋃ k : ℕ, { x : EuclideanSpace ℝ (Fin n) |
      llrFun M x < klDivOne M - (mu0 α M + ((k : ℝ) + 1)⁻¹) }) =
      { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - mu0 α M } := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨k, ?_⟩
      rw [one_div] at hk
      linarith
  have ht := tendsto_measure_iUnion_atTop (μ := noiseLaw n) hmono
  rw [hunion] at ht
  have ht_real : Tendsto (fun k : ℕ ↦
      (noiseLaw n).real { x | llrFun M x < klDivOne M - (mu0 α M + ((k : ℝ) + 1)⁻¹) })
      atTop (𝓝 ((noiseLaw n).real { x | llrFun M x < klDivOne M - mu0 α M })) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top (noiseLaw n) _)).comp ht
  exact le_of_tendsto ht_real (Eventually.of_forall hmem_k)

/-- Upper bound Eq. (47) for any threshold `μ : ℝ` on the acceptance region
`A_μ = { f_M ≥ D(I_n || M_n) - μ }`. -/
theorem missProbMatrix_acceptRegion_le_exp {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (μ : ℝ) :
    missProbMatrix (acceptRegion M (klDivOne M - μ)) M ≤ Real.exp (-klDivOne M + μ) := by
  rw [missProbMatrix_def, altLaw_def, multivariateGaussian_eq_withDensity hM,
    measureReal_def, withDensity_apply _ (measurableSet_acceptRegion M _)]
  have hnoise_eq : noiseLaw n = volume.withDensity (multivariateGaussianPDF 0 1) := by
    rw [noiseLaw_def, multivariateGaussian_eq_withDensity Matrix.PosDef.one]
  have hle_lint : ∫⁻ y in acceptRegion M (klDivOne M - μ), multivariateGaussianPDF 0 M y ∂volume ≤
      ENNReal.ofReal (Real.exp (-klDivOne M + μ)) *
        ∫⁻ y in acceptRegion M (klDivOne M - μ), multivariateGaussianPDF 0 1 y ∂volume := by
    rw [← lintegral_const_mul _ (measurable_multivariateGaussianPDF 0 1)]
    refine setLIntegral_mono_ae
      (measurable_const.mul (measurable_multivariateGaussianPDF 0 1)).aemeasurable ?_
    filter_upwards with y hy
    rw [acceptRegion_def, Set.mem_ofPred_eq] at hy
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp1 : 0 < multivariateGaussianPDFReal 0 1 y :=
      multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 y
    have hpM : 0 < multivariateGaussianPDFReal 0 M y :=
      multivariateGaussianPDFReal_pos hM.det_pos 0 y
    have hdiv : multivariateGaussianPDFReal 0 1 y / multivariateGaussianPDFReal 0 M y =
        Real.exp (llrFun M y) := by
      rw [llrFun_eq_llrPair, pdfRatio_eq_exp_llrPair Matrix.PosDef.one hM y]
    have hmul_eq : multivariateGaussianPDFReal 0 M y =
        multivariateGaussianPDFReal 0 1 y * Real.exp (-llrFun M y) := by
      rw [Real.exp_neg, ← hdiv]
      field_simp [hp1.ne', hpM.ne']
    rw [hmul_eq, mul_comm (Real.exp (-klDivOne M + μ))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (multivariateGaussianPDFReal_nonneg 0 1 y)
  have hns : (noiseLaw n) (acceptRegion M (klDivOne M - μ)) =
      ∫⁻ y in acceptRegion M (klDivOne M - μ), multivariateGaussianPDF 0 1 y ∂volume := by
    rw [hnoise_eq, withDensity_apply _ (measurableSet_acceptRegion M _)]
  rw [← hns] at hle_lint
  have hbound : (∫⁻ y in acceptRegion M (klDivOne M - μ),
      multivariateGaussianPDF 0 M y ∂volume).toReal ≤
      (ENNReal.ofReal (Real.exp (-klDivOne M + μ)) *
        (noiseLaw n) (acceptRegion M (klDivOne M - μ))).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (noiseLaw n) _)) hle_lint
  refine hbound.trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hprob : ((noiseLaw n) (acceptRegion M (klDivOne M - μ))).toReal ≤ 1 := by
    simpa [measureReal_def] using (measureReal_le_one (μ := noiseLaw n)
      (s := acceptRegion M (klDivOne M - μ)))
  exact mul_le_of_le_one_right (Real.exp_pos _).le hprob

/-- **Theorem 3 (Upper Bound, Eq. (34))**:
For `0 < α < 1` and `M.PosDef`, `ln β(α, M) ≤ -D(I_n || M_n) + μ₀(α, M_n)`. -/
theorem theorem_3_upper {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Real.log (simpleMissProb α M) ≤ -klDivOne M + mu0 α M := by
  have hfeas := falseAlarmProb_acceptRegion_mu0_le hα0 hα1 M
  have hsm_le : simpleMissProb α M ≤
      missProbMatrix (acceptRegion M (klDivOne M - mu0 α M)) M :=
    simpleMissProb_le_missProbMatrix (measurableSet_acceptRegion M _) hfeas
  have hexp_le : simpleMissProb α M ≤ Real.exp (-klDivOne M + mu0 α M) :=
    hsm_le.trans (missProbMatrix_acceptRegion_le_exp hM (mu0 α M))
  have hsm_pos := simpleMissProb_pos hα0.le hα1 hM
  have hlog := Real.log_le_log hsm_pos hexp_le
  rwa [Real.log_exp] at hlog

/-! ### 3. Coordinate diagonalization of `llrFun` and exact quantile equality (Eq. (35)) -/

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul b b b]
  rfl

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

private lemma inner_toEuclideanLin_basis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (x : Fin n → ℝ) :
    ⟪∑ j : Fin n, x j • hM.1.eigenvectorBasis j,
      (M⁻¹ - 1).toEuclideanLin (∑ j : Fin n, x j • hM.1.eigenvectorBasis j)⟫ =
      ∑ j : Fin n, ((hM.1.eigenvalues j)⁻¹ - 1) * (x j) ^ 2 := by
  have heig (j : Fin n) :
      M.toEuclideanLin (hM.1.eigenvectorBasis j) =
        hM.1.eigenvalues j • hM.1.eigenvectorBasis j := by
    simp [hM.1.toEuclideanLin_eigenvectorBasis]
  have hMinv_mul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hM_inj : Function.Injective M.toEuclideanLin := by
    intro u v huv
    have hcomp := congrArg M⁻¹.toEuclideanLin huv
    have hMinv' : M⁻¹ * M = 1 :=
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
    have h1 : M⁻¹.toEuclideanLin (M.toEuclideanLin u) = u := by
      rw [← toEuclideanLin_mul_apply, hMinv', toEuclideanLin_one_apply]
    have h2 : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
      rw [← toEuclideanLin_mul_apply, hMinv', toEuclideanLin_one_apply]
    rwa [h1, h2] at hcomp
  have hMinv_eig (j : Fin n) :
      M⁻¹.toEuclideanLin (hM.1.eigenvectorBasis j) =
        (hM.1.eigenvalues j)⁻¹ • hM.1.eigenvectorBasis j := by
    refine hM_inj ?_
    have h1 : M.toEuclideanLin (M⁻¹.toEuclideanLin (hM.1.eigenvectorBasis j)) =
        hM.1.eigenvectorBasis j := by
      rw [← toEuclideanLin_mul_apply, hMinv_mul, toEuclideanLin_one_apply]
    rw [h1, map_smul, heig j, smul_smul,
      inv_mul_cancel₀ (hM.eigenvalues_pos j).ne', one_smul]
  have hdiff_eig (j : Fin n) :
      (M⁻¹ - 1).toEuclideanLin (hM.1.eigenvectorBasis j) =
        ((hM.1.eigenvalues j)⁻¹ - 1) • hM.1.eigenvectorBasis j := by
    simp only [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
      hMinv_eig j, sub_smul, one_smul]
  have h_ortho (j k : Fin n) :
      ⟪hM.1.eigenvectorBasis j, hM.1.eigenvectorBasis k⟫ = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp hM.1.eigenvectorBasis.orthonormal j k
  simp only [map_sum, map_smul, hdiff_eig, inner_sum, sum_inner,
    real_inner_smul_left, real_inner_smul_right, h_ortho, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma llrFun_sub_klDivOne_basis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (x : Fin n → ℝ) :
    llrFun M (∑ j : Fin n, x j • hM.1.eigenvectorBasis j) - klDivOne M =
      2⁻¹ * ∑ j : Fin n, ((hM.1.eigenvalues j)⁻¹ - 1) * ((x j) ^ 2 - 1) := by
  have hdet : M.det = ∏ j : Fin n, hM.1.eigenvalues j := hM.1.det_eq_prod_eigenvalues
  have hlog : Real.log M.det = ∑ j : Fin n, Real.log (hM.1.eigenvalues j) := by
    rw [hdet, Real.log_prod fun j _ ↦ (hM.eigenvalues_pos j).ne']
  rw [llrFun_def, hlog, inner_toEuclideanLin_basis hM, klDivOne_eq_sum_eigenvalues hM]
  simp only [klScalarDiv_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← mul_sub]
  have hcancel :
      (∑ j : Fin n, Real.log (hM.1.eigenvalues j)) +
        (∑ j : Fin n, ((hM.1.eigenvalues j)⁻¹ - 1) * x j ^ 2) -
      ((∑ j : Fin n, Real.log (hM.1.eigenvalues j)) +
        (∑ j : Fin n, (hM.1.eigenvalues j)⁻¹) - ∑ _j : Fin n, (1 : ℝ)) =
      ∑ j : Fin n, ((hM.1.eigenvalues j)⁻¹ - 1) * (x j ^ 2 - 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcancel]

private lemma noiseLaw_eq_map_eigenvectorBasis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    noiseLaw n = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun x : Fin n → ℝ ↦ ∑ j : Fin n, x j • hM.1.eigenvectorBasis j) := by
  rw [noiseLaw_def, multivariateGaussian_zero_one,
    stdGaussian_eq_map_pi_orthonormalBasis hM.1.eigenvectorBasis]

private lemma noiseLaw_llrFun_eq_const_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hne : M ≠ 1) (c : ℝ) :
    (noiseLaw n) { y | llrFun M y = c } = 0 := by
  have hex : ∃ k : Fin n, (hM.1.eigenvalues k)⁻¹ - 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have heig1 : ∀ k : Fin n, hM.1.eigenvalues k = 1 := fun k ↦
      inv_eq_one.mp (sub_eq_zero.mp (hall k))
    have hdiag1 : Matrix.diagonal hM.1.eigenvalues = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, heig1, Matrix.one_apply]
    let U : Matrix (Fin n) (Fin n) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU_mul : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.mul_star_self_of_mem hM.1.eigenvectorUnitary.prop
    have hM_eq : M = U * Matrix.diagonal hM.1.eigenvalues * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
        hM.1.spectral_theorem
    have hM1 : M = 1 := by
      rw [hM_eq, hdiag1, Matrix.mul_one, hU_mul]
    exact hne hM1
  obtain ⟨k, hk⟩ := hex
  have hn_pos : 0 < n := Fin.pos k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  let mapFn : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ ∑ j : Fin (m + 1), x j • hM.1.eigenvectorBasis j
  have hmap_meas : Measurable mapFn :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).smul measurable_const
  let μ := Measure.pi (fun _ : Fin (m + 1) ↦ gaussianReal 0 1)
  rw [noiseLaw_eq_map_eigenvectorBasis hM]
  change (Measure.map mapFn μ) (llrFun M ⁻¹' {c}) = 0
  rw [Measure.map_apply hmap_meas ((measurable_llrFun M) (measurableSet_singleton c))]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hmp : MeasurePreserving e μ
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) k
  have hs_null : NullMeasurableSet (mapFn ⁻¹' (llrFun M ⁻¹' {c})) μ :=
    (hmap_meas ((measurable_llrFun M) (measurableSet_singleton c))).nullMeasurableSet
  have hpre : μ (mapFn ⁻¹' (llrFun M ⁻¹' {c})) =
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
        (e.symm ⁻¹' (mapFn ⁻¹' (llrFun M ⁻¹' {c}))) :=
    (hmp.symm.measure_preimage hs_null).symm
  have hs_prod : MeasurableSet (e.symm ⁻¹' (mapFn ⁻¹' (llrFun M ⁻¹' {c}))) :=
    MeasurableSet.preimage
      (hmap_meas ((measurable_llrFun M) (measurableSet_singleton c)))
      e.symm.measurable
  rw [hpre, Measure.prod_apply_symm hs_prod]
  suffices hzero : ∀ z' : Fin m → ℝ,
      (gaussianReal 0 1)
        ((fun t ↦ (t, z')) ⁻¹' (e.symm ⁻¹' (mapFn ⁻¹' (llrFun M ⁻¹' {c})))) = 0 by
    simp [hzero]
  intro z'
  have hac : gaussianReal 0 1 ≪ volume :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero
  let R : ℝ := ∑ j : Fin m,
    ((hM.1.eigenvalues (k.succAbove j))⁻¹ - 1) * ((z' j) ^ 2 - 1)
  let rhs : ℝ := (2 * (c - klDivOne M) - R) / ((hM.1.eigenvalues k)⁻¹ - 1) + 1
  refine hac (measure_mono_null (t := ({√rhs, -√rhs} : Set ℝ)) ?_ ?_)
  · intro t ht
    change llrFun M (mapFn (e.symm (t, z'))) = c at ht
    have hcoord_k : e.symm (t, z') k = t := by
      dsimp only [e]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
    have hcoord_succ (j : Fin m) : e.symm (t, z') (k.succAbove j) = z' j := by
      dsimp only [e]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_succAbove]
    have hsub := llrFun_sub_klDivOne_basis hM (e.symm (t, z'))
    have hsum_split :
        ∑ i : Fin (m + 1), ((hM.1.eigenvalues i)⁻¹ - 1) * ((e.symm (t, z') i) ^ 2 - 1) =
        ((hM.1.eigenvalues k)⁻¹ - 1) * (t ^ 2 - 1) +
          ∑ j : Fin m, ((hM.1.eigenvalues (k.succAbove j))⁻¹ - 1) * ((z' j) ^ 2 - 1) := by
      rw [Fin.sum_univ_succAbove _ k, hcoord_k]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoord_succ j]
    have ht_sq : t ^ 2 = rhs := by
      have h1 : llrFun M (mapFn (e.symm (t, z'))) - klDivOne M = c - klDivOne M := by
        rw [ht]
      rw [hsub, hsum_split] at h1
      have h2 : (t ^ 2 - 1) * ((hM.1.eigenvalues k)⁻¹ - 1) = 2 * (c - klDivOne M) - R := by
        dsimp [R]; linarith
      have h3 : t ^ 2 - 1 = (2 * (c - klDivOne M) - R) / ((hM.1.eigenvalues k)⁻¹ - 1) :=
        (eq_div_iff hk).mpr h2
      dsimp [rhs]; linarith
    change t ∈ ({√rhs, -√rhs} : Set ℝ)
    by_cases hr : 0 ≤ rhs
    · have hsq_eq : t ^ 2 = (√rhs) ^ 2 := by rw [ht_sq, Real.sq_sqrt hr]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exact Set.mem_insert_iff.mpr (Or.inl hpos)
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr hneg))
    · exfalso
      have hsq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
  · rw [← Set.singleton_union]
    exact measure_union_null (measure_singleton _) (measure_singleton _)

/-- When `M ≠ I_n`, `μ₀(α, M_n)` solves `P_{I_n}(f_{M_n}(x) ≤ D(I_n || M_n) - μ₀) = α`
(Eq. (35)). -/
theorem measure_llr_le_eq_alpha_of_ne_one {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hne : M ≠ 1) :
    (noiseLaw n).real { x | llrFun M x ≤ klDivOne M - mu0 α M } = α := by
  have hzero (μ : ℝ) :
      (noiseLaw n).real { x | llrFun M x ≤ klDivOne M - μ } =
      (noiseLaw n).real { x | llrFun M x < klDivOne M - μ } := by
    have hsplit :
        { x : EuclideanSpace ℝ (Fin n) | llrFun M x ≤ klDivOne M - μ } =
        { x | llrFun M x < klDivOne M - μ } ∪ { x | llrFun M x = klDivOne M - μ } := by
      ext x; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - μ }
        { x | llrFun M x = klDivOne M - μ } :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.ne hx2
    rw [hsplit, measureReal_union hdisj
      ((measurable_llrFun M) (measurableSet_singleton _)),
      show (noiseLaw n).real { x | llrFun M x = klDivOne M - μ } = 0 from by
        simp [measureReal_def, noiseLaw_llrFun_eq_const_zero hM hne _],
      add_zero]
  rw [hzero]
  have hle : (noiseLaw n).real { x | llrFun M x < klDivOne M - mu0 α M } ≤ α := by
    have := falseAlarmProb_acceptRegion_mu0_le hα0 hα1 M
    rwa [falseAlarmProb_def, show (acceptRegion M (klDivOne M - mu0 α M))ᶜ =
      { x | llrFun M x < klDivOne M - mu0 α M } from by
        ext x; simp only [Set.mem_compl_iff, acceptRegion_def, Set.mem_ofPred_eq, not_le]] at this
  refine le_antisymm hle ?_
  by_contra hlt
  have hstrict : (noiseLaw n).real { x | llrFun M x < klDivOne M - mu0 α M } < α := not_le.mp hlt
  have hanti : Antitone fun k : ℕ ↦
      { x : EuclideanSpace ℝ (Fin n) | llrFun M x < klDivOne M - (mu0 α M - ((k : ℝ) + 1)⁻¹) } := by
    intro a b hab x hx
    change llrFun M x < klDivOne M - (mu0 α M - ((b : ℝ) + 1)⁻¹) at hx
    change llrFun M x < klDivOne M - (mu0 α M - ((a : ℝ) + 1)⁻¹)
    have hle_inv : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    linarith
  have hinter : (⋂ k : ℕ, { x : EuclideanSpace ℝ (Fin n) |
      llrFun M x < klDivOne M - (mu0 α M - ((k : ℝ) + 1)⁻¹) }) =
      { x : EuclideanSpace ℝ (Fin n) | llrFun M x ≤ klDivOne M - mu0 α M } := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hk
      by_contra hx_gt
      obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hx_gt))
      have hx_k := hk k
      rw [one_div] at hk_lt
      linarith
    · intro hx k
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := noiseLaw n)
    (fun k ↦ ((measurable_llrFun M) measurableSet_Iio).nullMeasurableSet) hanti
    ⟨0, measure_ne_top (noiseLaw n) _⟩
  have hinter' : (⋂ k : ℕ,
      llrFun M ⁻¹' Set.Iio (klDivOne M - (mu0 α M - ((k : ℝ) + 1)⁻¹))) =
      { x : EuclideanSpace ℝ (Fin n) | llrFun M x ≤ klDivOne M - mu0 α M } := hinter
  rw [hinter'] at ht
  have ht_real : Tendsto (fun k : ℕ ↦
      (noiseLaw n).real { x | llrFun M x < klDivOne M - (mu0 α M - ((k : ℝ) + 1)⁻¹) })
      atTop (𝓝 ((noiseLaw n).real { x | llrFun M x ≤ klDivOne M - mu0 α M })) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top (noiseLaw n) _)).comp ht
  rw [hzero (mu0 α M)] at ht_real
  obtain ⟨k, hk⟩ := (ht_real.eventually (gt_mem_nhds hstrict)).exists
  have hmem : mu0 α M - ((k : ℝ) + 1)⁻¹ ∈
      { μ : ℝ | (noiseLaw n).real { x | llrFun M x < klDivOne M - μ } ≤ α } := hk.le
  have hbd := csInf_le (mu0_set_nonempty_bddBelow hα0 hα1 M).2 hmem
  rw [← mu0_def] at hbd
  have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  linarith

/-! ### 4. Corollary 1 (Eq. (37)), strong converse, and Stein limit (Eq. (20)) -/

private lemma integrable_pow_four_gaussianReal :
    Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
  have h : MemLp id 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  simpa [Real.norm_eq_abs, pow_abs, Even.pow_abs (by decide : Even 4)] using
    h.integrable_norm_pow (by norm_num)

private lemma integrable_pow_two_gaussianReal :
    Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
  have h : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  simpa [Real.norm_eq_abs, sq_abs] using h.integrable_norm_pow (by norm_num)

private lemma integral_sq_sub_one_sq_gaussianReal :
    ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = 2 := by
  have h4 : ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) = 3 := by
    simpa using integral_sub_pow_four_gaussianReal 0 1
  have h2 : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa using integral_sq_gaussianReal 0 1
  have hint4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) :=
    integrable_pow_four_gaussianReal
  have hint2 : Integrable (fun t : ℝ ↦ 2 * t ^ 2) (gaussianReal 0 1) :=
    integrable_pow_two_gaussianReal.const_mul 2
  have hsub_int : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) (gaussianReal 0 1) :=
    hint4.sub hint2
  have hexp : (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 := by
    ext t; ring
  rw [hexp, integral_add hsub_int (integrable_const 1),
    integral_sub hint4 hint2, integral_const_mul, integral_const, probReal_univ, one_smul,
    h4, h2]
  ring

private lemma integrable_abs_sq_sub_one_two_gaussianReal :
    Integrable (fun t : ℝ ↦ |t ^ 2 - 1| ^ (2 : ℝ)) (gaussianReal 0 1) := by
  have hint4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) :=
    integrable_pow_four_gaussianReal
  have hint2 : Integrable (fun t : ℝ ↦ 2 * t ^ 2) (gaussianReal 0 1) :=
    integrable_pow_two_gaussianReal.const_mul 2
  have heq : (fun t : ℝ ↦ |t ^ 2 - 1| ^ (2 : ℝ)) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 := by
    ext t
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    ring
  rw [heq]
  exact (hint4.sub hint2).add (integrable_const 1)

private lemma integrable_abs_sq_sub_one_rpow_gaussianReal {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Integrable (fun t : ℝ ↦ |t ^ 2 - 1| ^ p) (gaussianReal 0 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsq : Integrable (fun t : ℝ ↦ |t ^ 2 - 1| ^ (2 : ℝ)) (gaussianReal 0 1) :=
    integrable_abs_sq_sub_one_two_gaussianReal
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ |t ^ 2 - 1| ^ p) (gaussianReal 0 1) := by
    fun_prop
  refine (hsq.add (integrable_const 1)).mono' hmeas ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Pi.add_apply]
  by_cases hlt : |t ^ 2 - 1| ≤ 1
  · calc |t ^ 2 - 1| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg _) hlt hp0.le
      _ ≤ |t ^ 2 - 1| ^ (2 : ℝ) + 1 := le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  · calc |t ^ 2 - 1| ^ p ≤ |t ^ 2 - 1| ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (not_le.mp hlt).le hp2
      _ ≤ |t ^ 2 - 1| ^ (2 : ℝ) + 1 := le_add_of_nonneg_right zero_le_one

private lemma integral_abs_sq_sub_one_rpow_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∫ t : ℝ, |t ^ 2 - 1| ^ p ∂(gaussianReal 0 1) ≤ (2 : ℝ) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let f : ℝ → ℝ := fun t ↦ t ^ 2 - 1
  have hf_int2 : Integrable (fun t : ℝ ↦ |f t| ^ (2 : ℝ)) (gaussianReal 0 1) :=
    integrable_abs_sq_sub_one_two_gaussianReal
  have hf_intp : Integrable (fun t : ℝ ↦ |f t| ^ p) (gaussianReal 0 1) :=
    integrable_abs_sq_sub_one_rpow_gaussianReal hp1 hp2
  have hp_le_2 : ENNReal.ofReal p ≤ (2 : ℝ≥0∞) := by
    calc ENNReal.ofReal p ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hp2
      _ = 2 := by simp
  have hnorm_le := eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := gaussianReal 0 1) hp_le_2
  have h2_eq : eLpNorm f 2 (gaussianReal 0 1) = ENNReal.ofReal (2 ^ (1 / 2 : ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (by fun_prop),
      eLpNorm'_eq_lintegral_eNorm, show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
    have hfin : (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) ∂(gaussianReal 0 1)) = ENNReal.ofReal 2 := by
      have heq_lint : (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) ∂(gaussianReal 0 1)) =
          ENNReal.ofReal (∫ t : ℝ, |f t| ^ (2 : ℝ) ∂(gaussianReal 0 1)) := by
        calc (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) ∂(gaussianReal 0 1))
            = ∫⁻ t : ℝ, ENNReal.ofReal (|f t| ^ (2 : ℝ)) ∂(gaussianReal 0 1) := by
              refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
              dsimp only
              rw [Real.eNorm_eq_ofReal_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
          _ = ENNReal.ofReal (∫ t : ℝ, |f t| ^ (2 : ℝ) ∂(gaussianReal 0 1)) :=
              (ofReal_integral_eq_lintegral_ofReal hf_int2
                (Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
      have hint_val : ∫ t : ℝ, |f t| ^ (2 : ℝ) ∂(gaussianReal 0 1) = 2 := by
        have heq : (fun t : ℝ ↦ |f t| ^ (2 : ℝ)) = fun t ↦ (t ^ 2 - 1) ^ 2 := by
          ext t; dsimp [f]
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
        rw [heq, integral_sq_sub_one_sq_gaussianReal]
      rw [heq_lint, hint_val]
    rw [hfin, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  have hp_eq : eLpNorm f (ENNReal.ofReal p) (gaussianReal 0 1) =
      ENNReal.ofReal ((∫ t : ℝ, |f t| ^ p ∂(gaussianReal 0 1)) ^ (1 / p)) := by
    have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hneT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_eLpNorm' hne0 hneT (by fun_prop), eLpNorm'_eq_lintegral_eNorm,
      ENNReal.toReal_ofReal hp0.le]
    have hl : (∫⁻ t : ℝ, ‖f t‖ₑ ^ p ∂(gaussianReal 0 1)) =
        ENNReal.ofReal (∫ t : ℝ, |f t| ^ p ∂(gaussianReal 0 1)) := by
      calc (∫⁻ t : ℝ, ‖f t‖ₑ ^ p ∂(gaussianReal 0 1))
          = ∫⁻ t : ℝ, ENNReal.ofReal (|f t| ^ p) ∂(gaussianReal 0 1) := by
            refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        _ = ENNReal.ofReal (∫ t : ℝ, |f t| ^ p ∂(gaussianReal 0 1)) :=
            (ofReal_integral_eq_lintegral_ofReal hf_intp
              (Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
    have hint_nn : 0 ≤ ∫ t : ℝ, |f t| ^ p ∂(gaussianReal 0 1) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [hl, ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
  rw [hp_eq, h2_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hnorm_le
  have hpow := Real.rpow_le_rpow (by positivity) hnorm_le hp0.le
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul (by norm_num), one_div_mul_eq_div] at hpow
  simpa [f] using hpow

/-- Von Bahr--Esseen concentration bound for `llrFun M - klDivOne M` under `P_{I_n}`
(Eq. (83)). -/
theorem noiseLaw_abs_llrFun_sub_klDivOne_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {ν : ℝ} (hν : 0 < ν) :
    (noiseLaw n).real { y | ν ≤ |llrFun M y - klDivOne M| } ≤
      3 * eigInvSubOnePowerSum p M * ν ^ (-p) := by
  let μ := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let mapFn : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∑ j : Fin n, x j • hM.1.eigenvectorBasis j
  have hmap_meas : Measurable mapFn :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).smul measurable_const
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦
    ((hM.1.eigenvalues j)⁻¹ - 1) * ((x j) ^ 2 - 1)
  have hX_meas (j : Fin n) : Measurable (X j) := by
    unfold X; fun_prop
  have h_indep : iIndepFun X μ := by
    have hbase := iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (X := fun _ (t : ℝ) ↦ t) (fun _ ↦ measurable_id.aemeasurable)
    exact hbase.comp (fun j (t : ℝ) ↦ ((hM.1.eigenvalues j)⁻¹ - 1) * (t ^ 2 - 1))
      (fun j ↦ by fun_prop)
  have h_int_abs_p_t : Integrable (fun t : ℝ ↦ |t ^ 2 - 1| ^ p) (gaussianReal 0 1) :=
    integrable_abs_sq_sub_one_rpow_gaussianReal hp1 hp2
  have hmp_coord (j : Fin n) :
      MeasurePreserving (fun x : Fin n → ℝ ↦ x j) μ (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j
  have h_int (j : Fin n) : Integrable (fun x ↦ |X j x| ^ p) μ := by
    have heq : (fun x : Fin n → ℝ ↦ |X j x| ^ p) =
        fun x ↦ |(hM.1.eigenvalues j)⁻¹ - 1| ^ p * |(x j) ^ 2 - 1| ^ p := by
      ext x; dsimp [X]
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [heq]
    exact ((hmp_coord j).integrable_comp_of_integrable h_int_abs_p_t).const_mul _
  have h_mean (j : Fin n) : ∫ x, X j x ∂μ = 0 := by
    have h_int_eq : ∫ x, X j x ∂μ =
        ∫ t : ℝ, ((hM.1.eigenvalues j)⁻¹ - 1) * (t ^ 2 - 1) ∂(gaussianReal 0 1) := by
      change ∫ x, (fun t : ℝ ↦ ((hM.1.eigenvalues j)⁻¹ - 1) * (t ^ 2 - 1)) (x j) ∂μ = _
      rw [← (hmp_coord j).map_eq,
        integral_map (measurable_pi_apply j).aemeasurable
          (Continuous.aestronglyMeasurable (by continuity))]
    rw [h_int_eq, integral_const_mul,
      integral_sub integrable_pow_two_gaussianReal (integrable_const 1),
      integral_sq_gaussianReal, integral_const, probReal_univ]
    simp
  have hvbe := h_indep.integral_abs_sum_rpow_le (s := Finset.univ) hp1 hp2
    (fun j _ ↦ (hX_meas j).aemeasurable) (fun j _ ↦ h_int j) (fun j _ ↦ h_mean j)
  have hX_int_bound (j : Fin n) :
      ∫ x, |X j x| ^ p ∂μ ≤ |(hM.1.eigenvalues j)⁻¹ - 1| ^ p * (2 : ℝ) ^ (p / 2) := by
    have heq : (fun x : Fin n → ℝ ↦ |X j x| ^ p) =
        fun x ↦ |(hM.1.eigenvalues j)⁻¹ - 1| ^ p * |(x j) ^ 2 - 1| ^ p := by
      ext x; dsimp [X]
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [heq, integral_const_mul]
    have h_int_eq : ∫ x, |(x j) ^ 2 - 1| ^ p ∂μ =
        ∫ t : ℝ, |t ^ 2 - 1| ^ p ∂(gaussianReal 0 1) := by
      change ∫ x, (fun t : ℝ ↦ |t ^ 2 - 1| ^ p) (x j) ∂μ = _
      have hmeas_t : AEStronglyMeasurable (fun t : ℝ ↦ |t ^ 2 - 1| ^ p)
          (Measure.map (fun x : Fin n → ℝ ↦ x j) μ) :=
        ((continuous_abs.measurable.comp
          ((measurable_id.pow_const 2).sub_const 1)).pow_const p).aestronglyMeasurable
      rw [← (hmp_coord j).map_eq, integral_map (measurable_pi_apply j).aemeasurable hmeas_t]
    rw [h_int_eq]
    exact mul_le_mul_of_nonneg_left (integral_abs_sq_sub_one_rpow_le hp1 hp2)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hvbe_bound :
      ∫ x, |∑ j : Fin n, X j x| ^ p ∂μ ≤
        (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p / 2) * eigInvSubOnePowerSum p M := by
    rw [eigInvSubOnePowerSum_eq hM]
    calc ∫ x, |∑ j : Fin n, X j x| ^ p ∂μ
        ≤ (2 : ℝ) ^ (2 - p) * ∑ j : Fin n, ∫ x, |X j x| ^ p ∂μ := hvbe
      _ ≤ (2 : ℝ) ^ (2 - p) *
            ∑ j : Fin n, |(hM.1.eigenvalues j)⁻¹ - 1| ^ p * (2 : ℝ) ^ (p / 2) := by
          gcongr with j _
          exact hX_int_bound j
      _ = (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p / 2) *
            ∑ j : Fin n, |(hM.1.eigenvalues j)⁻¹ - 1| ^ p := by
          rw [← Finset.sum_mul]; ring
  have hmeas_eq :
      (noiseLaw n).real { y | ν ≤ |llrFun M y - klDivOne M| } =
      μ.real { x | 2 * ν ≤ |∑ j : Fin n, X j x| } := by
    have h_abs_llr :
        Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ |llrFun M y - klDivOne M|) :=
      continuous_abs.measurable.comp ((measurable_llrFun M).sub_const _)
    rw [noiseLaw_eq_map_eigenvectorBasis hM, measureReal_def]
    change ((Measure.map mapFn μ)
        ((fun y ↦ |llrFun M y - klDivOne M|) ⁻¹' Set.Ici ν)).toReal =
      μ.real { x | 2 * ν ≤ |∑ j : Fin n, X j x| }
    rw [Measure.map_apply hmap_meas (h_abs_llr measurableSet_Ici), measureReal_def]
    congr 2
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, mapFn,
      llrFun_sub_klDivOne_basis hM]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    constructor <;> intro h <;> linarith
  rw [hmeas_eq]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsum_int : Integrable (fun x : Fin n → ℝ ↦ |∑ j : Fin n, X j x| ^ p) μ := by
    have hle_sum (x : Fin n → ℝ) :
        (∑ j : Fin n, |X j x|) ^ p ≤ (n : ℝ) ^ p * ∑ j : Fin n, |X j x| ^ p := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [Real.zero_rpow hp0.ne']
      · have hmax (j : Fin n) : |X j x| ≤ (∑ k : Fin n, |X k x| ^ p) ^ (1 / p) := by
          have hle1 : |X j x| ^ p ≤ ∑ k : Fin n, |X k x| ^ p :=
            Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (abs_nonneg (X k x)) p)
              (Finset.mem_univ j)
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle1
            (one_div_nonneg.mpr hp0.le)
          rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne',
            Real.rpow_one] at h1
        have hsum_le1 : ∑ j : Fin n, |X j x| ≤
            (n : ℝ) * (∑ k : Fin n, |X k x| ^ p) ^ (1 / p) := by
          calc ∑ j : Fin n, |X j x|
              ≤ ∑ _j : Fin n, (∑ k : Fin n, |X k x| ^ p) ^ (1 / p) :=
                Finset.sum_le_sum fun j _ ↦ hmax j
            _ = (n : ℝ) * (∑ k : Fin n, |X k x| ^ p) ^ (1 / p) := by simp
        have hsum_nn : 0 ≤ ∑ j : Fin n, |X j x| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hrhs_nn : 0 ≤ ∑ k : Fin n, |X k x| ^ p :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        calc (∑ j : Fin n, |X j x|) ^ p
            ≤ ((n : ℝ) * (∑ k : Fin n, |X k x| ^ p) ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow hsum_nn hsum_le1 hp0.le
          _ = (n : ℝ) ^ p * ((∑ k : Fin n, |X k x| ^ p) ^ (1 / p)) ^ p :=
              Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hrhs_nn _)
          _ = (n : ℝ) ^ p * ∑ k : Fin n, |X k x| ^ p := by
              rw [← Real.rpow_mul hrhs_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hnorm : Integrable (fun x : Fin n → ℝ ↦ (∑ j : Fin n, |X j x|) ^ p) μ := by
      have hint_sum : Integrable (fun x : Fin n → ℝ ↦ ∑ j : Fin n, |X j x| ^ p) μ := by
        have hs : ∀ s : Finset (Fin n),
            Integrable (fun x : Fin n → ℝ ↦ ∑ j ∈ s, |X j x| ^ p) μ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (h_int a).add ih
        exact hs Finset.univ
      have hint_rhs :
          Integrable (fun x : Fin n → ℝ ↦ (n : ℝ) ^ p * ∑ j : Fin n, |X j x| ^ p) μ :=
        hint_sum.const_mul _
      have hmeas_norm : AEStronglyMeasurable
          (fun x : Fin n → ℝ ↦ (∑ j : Fin n, |X j x|) ^ p) μ :=
        ((Finset.measurable_sum _ fun j _ ↦
          continuous_abs.measurable.comp (hX_meas j)).pow_const p).aestronglyMeasurable
      refine hint_rhs.mono' hmeas_norm ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle_sum x
    have hmeas_sum : AEStronglyMeasurable
        (fun x : Fin n → ℝ ↦ |∑ j : Fin n, X j x| ^ p) μ :=
      ((continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun j _ ↦ hX_meas j)).pow_const p).aestronglyMeasurable
    refine hnorm.mono' hmeas_sum ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hp0.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun x : Fin n → ℝ ↦ |∑ j : Fin n, X j x| ^ p)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_int ((2 * ν) ^ p)
  have hset_eq : { x : Fin n → ℝ | 2 * ν ≤ |∑ j : Fin n, X j x| } =
      { x : Fin n → ℝ | (2 * ν) ^ p ≤ |∑ j : Fin n, X j x| ^ p } := by
    ext x
    simp only [Set.mem_ofPred_eq, Real.rpow_le_rpow_iff (by positivity : 0 ≤ 2 * ν)
      (abs_nonneg _) hp0]
  have h2v_pos : 0 < (2 * ν) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have hprob_le : μ.real { x : Fin n → ℝ | 2 * ν ≤ |∑ j : Fin n, X j x| } ≤
      (2 * ν) ^ (-p) * ∫ x, |∑ j : Fin n, X j x| ^ p ∂μ := by
    rw [hset_eq, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' h2v_pos]
    exact hmarkov
  have hrpow_split : (2 * ν) ^ (-p) = (2 : ℝ) ^ (-p) * ν ^ (-p) := by
    rw [Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hν.le, mul_inv,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hν.le]
  have hconst_le : (2 : ℝ) ^ (-p) * ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p / 2)) ≤ 3 := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    have hexp_le : -p + (2 - p + p / 2) ≤ 1 := by linarith
    calc (2 : ℝ) ^ (-p + (2 - p + p / 2))
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 2 := by norm_num
      _ ≤ 3 := by norm_num
  have heig_nn : 0 ≤ eigInvSubOnePowerSum p M := by
    rw [eigInvSubOnePowerSum_eq hM]
    exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc μ.real { x : Fin n → ℝ | 2 * ν ≤ |∑ j : Fin n, X j x| }
      ≤ (2 * ν) ^ (-p) * ∫ x, |∑ j : Fin n, X j x| ^ p ∂μ := hprob_le
    _ ≤ (2 * ν) ^ (-p) *
          ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p / 2) * eigInvSubOnePowerSum p M) :=
        mul_le_mul_of_nonneg_left hvbe_bound (Real.rpow_nonneg (by positivity) _)
    _ = ((2 : ℝ) ^ (-p) * ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p / 2))) *
          eigInvSubOnePowerSum p M * ν ^ (-p) := by
        rw [hrpow_split]; ring
    _ ≤ 3 * eigInvSubOnePowerSum p M * ν ^ (-p) := by
        gcongr

private lemma eq_one_of_eigInvSubOnePowerSum_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {p : ℝ} (hp0 : 0 < p) (hzero : eigInvSubOnePowerSum p M = 0) :
    M = 1 := by
  rw [eigInvSubOnePowerSum_eq hM] at hzero
  have hterm : ∀ i : Fin n, |(hM.1.eigenvalues i)⁻¹ - 1| ^ p = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hzero i (Finset.mem_univ i)
  have heig1 (i : Fin n) : hM.1.eigenvalues i = 1 := by
    have hbase : |(hM.1.eigenvalues i)⁻¹ - 1| = 0 :=
      (Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp (hterm i)
    exact inv_eq_one.mp (sub_eq_zero.mp (abs_eq_zero.mp hbase))
  have hdiag1 : Matrix.diagonal hM.1.eigenvalues = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, heig1, Matrix.one_apply]
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hM.1.eigenvectorUnitary.prop
  have hM_eq : M = U * Matrix.diagonal hM.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hM.1.spectral_theorem
  rw [hM_eq, hdiag1, Matrix.mul_one, hU_mul]

/-- Explicit quantile bound in terms of `eigInvSubOnePowerSum`. -/
theorem mu0_le_of_eigInvSubOnePowerSum {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    mu0 α M ≤ (3 * eigInvSubOnePowerSum p M / α) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have heig_nn : 0 ≤ eigInvSubOnePowerSum p M := by
    rw [eigInvSubOnePowerSum_eq hM]
    exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le heig_nn with hzero | heig_pos
  · have hM1 : M = 1 := eq_one_of_eigInvSubOnePowerSum_eq_zero hM hp0 hzero.symm
    subst hM1
    rw [mu0_eq_zero_of_eq_one hα0.le hα1]
    positivity
  · let ν : ℝ := (3 * eigInvSubOnePowerSum p M / α) ^ (1 / p)
    have hν : 0 < ν := Real.rpow_pos_of_pos (by positivity) _
    have hsub : { y : EuclideanSpace ℝ (Fin n) | llrFun M y < klDivOne M - ν } ⊆
        { y : EuclideanSpace ℝ (Fin n) | ν ≤ |llrFun M y - klDivOne M| } := by
      intro y hy
      change llrFun M y < klDivOne M - ν at hy
      change ν ≤ |llrFun M y - klDivOne M|
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    have hmeas_le : (noiseLaw n).real { y | llrFun M y < klDivOne M - ν } ≤ α := by
      calc (noiseLaw n).real { y | llrFun M y < klDivOne M - ν }
          ≤ (noiseLaw n).real { y | ν ≤ |llrFun M y - klDivOne M| } :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ 3 * eigInvSubOnePowerSum p M * ν ^ (-p) :=
            noiseLaw_abs_llrFun_sub_klDivOne_le hM hp1 hp2 hν
        _ = α := by
            have hν_neg : ν ^ (-p) = α / (3 * eigInvSubOnePowerSum p M) := by
              dsimp [ν]
              rw [← Real.rpow_mul (by positivity),
                show (1 / p) * -p = -1 by field_simp [hp0.ne'],
                Real.rpow_neg_one, inv_div]
            rw [hν_neg]
            field_simp [heig_pos.ne']
    rw [mu0_def]
    exact csInf_le (mu0_set_nonempty_bddBelow hα0 hα1 M).2 hmeas_le

/-- **Corollary 1 (Eq. (37))**:
If `n⁻¹ ∑ |λ_i(M_n)⁻¹ - 1|^p ≤ C_p` for some `1 < p ≤ 2`, then
`μ₀(α, M_n) ≤ (3 C_p n / α)^{1/p}`. -/
theorem corollary_1 {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {Cp : ℝ} (hCp : (n : ℝ)⁻¹ * eigInvSubOnePowerSum p M ≤ Cp) :
    mu0 α M ≤ (3 * Cp * (n : ℝ) / α) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hM1 : M = 1 := by ext i; exact Fin.elim0 i
    subst hM1
    rw [mu0_eq_zero_of_eq_one hα0.le hα1]
    simp [Real.zero_rpow (inv_ne_zero hp0.ne')]
  · have hsum_le : eigInvSubOnePowerSum p M ≤ Cp * (n : ℝ) := by
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      calc eigInvSubOnePowerSum p M
          = (n : ℝ) * ((n : ℝ)⁻¹ * eigInvSubOnePowerSum p M) := by
            field_simp [hn.ne']
        _ ≤ (n : ℝ) * Cp := mul_le_mul_of_nonneg_left hCp hn.le
        _ = Cp * (n : ℝ) := mul_comm _ _
    refine (mu0_le_of_eigInvSubOnePowerSum hα0 hα1 hM hp1 hp2).trans ?_
    refine Real.rpow_le_rpow (by
      rw [eigInvSubOnePowerSum_eq hM]
      exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)) hα0.le) ?_ (by positivity)
    have hnum : 3 * eigInvSubOnePowerSum p M ≤ 3 * Cp * (n : ℝ) := by linarith
    exact div_le_div_of_nonneg_right hnum hα0.le

/-- Sequence version of Corollary 1 matching Eq. (36)--Eq. (37). -/
theorem corollary_1_of_sup {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} (hM : ∀ n, (M n).PosDef)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {Cp : ℝ}
    (hCp : ∀ n : ℕ, (n : ℝ)⁻¹ * eigInvSubOnePowerSum p (M n) ≤ Cp) (n : ℕ) :
    mu0 α (M n) ≤ (3 * Cp * (n : ℝ) / α) ^ (1 / p) :=
  corollary_1 hα0 hα1 (hM n) hp1 hp2 (hCp n)

/-- Density factorization `p_M(y) = p_{I_n}(y) * exp(-f_M(y))` for `M > 0`. -/
theorem multivariateGaussianPDFReal_eq_noise_mul_exp {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal 0 M y =
      multivariateGaussianPDFReal 0 1 y * Real.exp (-llrFun M y) := by
  have hp1 : 0 < multivariateGaussianPDFReal 0 1 y :=
    multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 y
  have hpM : 0 < multivariateGaussianPDFReal 0 M y :=
    multivariateGaussianPDFReal_pos hM.det_pos 0 y
  have hdiv :
      multivariateGaussianPDFReal 0 1 y / multivariateGaussianPDFReal 0 M y =
        Real.exp (llrFun M y) := by
    rw [llrFun_eq_llrPair, pdfRatio_eq_exp_llrPair Matrix.PosDef.one hM y]
  rw [Real.exp_neg, ← hdiv]
  field_simp [hp1.ne', hpM.ne']

end Papers.arxiv_2104_06355

end
