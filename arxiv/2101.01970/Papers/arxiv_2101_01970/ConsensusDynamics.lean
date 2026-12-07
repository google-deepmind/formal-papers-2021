module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01970.ClosedLoopBounds
public import Papers.arxiv_2101_01970.InteractionKernels

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential First-Moment Decay, Variance Envelope Comparisons, and Source Discrepancies

Formalizes the closed-form hyperbolic (`cosh`-ratio) first-moment decay under mean-field Riccati
gains, the variance envelope comparison between closed-loop and open-loop / inexact control,
end-to-end Cucker–Smale consensus and attraction–repulsion instantiations, and counterexample
disproofs of the compiled source discrepancies in Giacomo Albi, Michael Herty, Dante Kalise, and
Chiara
Segala, *Moment-Driven Predictive Control of Mean-Field Collective Dynamics* (`arXiv:2101.01970v2`),
under standard Lean axioms:

1. **Exponential (`cosh`-ratio) first-moment decay**:
   `firstMoment_eq_cosh_ratio_of_hasDerivAt`, `cosh_ratio_nonneg_and_le_one`,
   `firstMoment_closedLoop_eq_cosh_ratio`, `norm_firstMoment_closedLoop_le`,
   `firstMoment_snd_openLoop_eq_cosh_ratio`, `firstMoment_fst_openLoop_eq_cosh_ratio`, and
   `firstMoment_snd_kinetic_riccati_eq_cosh_ratio`.
2. **Closed-loop vs open-loop and inexact variance envelope comparisons (Section 3.2)**:
   `closedLoop_upper_le_openLoop_upper`, `closedLoop_gap_le_openLoop_gap`,
   `closedLoop_upper_le_inexact_upper`, and `closedLoop_gap_le_inexact_gap`.
3. **End-to-end Cucker–Smale kernel instantiations (Section 5)**:
   `exists_cuckerSmale_attractive_closedLoop_decay`,
   `exists_cuckerSmale_attrRep_closedLoop_bounds`, and
   `exists_cuckerSmale_attrRep_openLoop_bounds`.
4. **Compiled source discrepancy disproofs**:
   `erratum1_linear_variance_ode_false`, `erratum2a_printed_envelope_negative_and_upper_false`,
   `erratum2b_openLoop_lower_bound_false`, and `erratum2b_inexact_lower_bound_false`.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Section 3.1–3.2 (`\eqref{eq:mf_linear_average}`, `\eqref{eq:ave}`, `\label{lemma_sigmag*}`,
    lines 352–585): `cosh`-ratio first-moment decay and closed-loop vs open-loop variance
    comparison.
  * Section 5 (`\eqref{eq:kernel_P}`, Section 5.1–5.2, lines 490–506, 747–830): end-to-end
    Cucker–Smale attractive and attraction–repulsion control bounds.

## Formalization notes
* Erratum 1 (`\eqref{sigmaf}`, `AHKS21.tex:360`): `erratum1_linear_variance_ode_false` refutes the
  printed factor `2 * pbar` in the linearized variance ODE.
* Erratum 2a (`\eqref{B}`, `AHKS21.tex:422-423`):
  `erratum2a_printed_envelope_negative_and_upper_false` shows the printed upper limit `t - t₀`
  yields `B⁻ < 0` and violates the upper variance bound.
* Erratum 2b (`\eqref{ul_bounds}`, `AHKS21.tex:412`; `\eqref{ul_bounds_0}`, `AHKS21.tex:523`):
  `erratum2b_openLoop_lower_bound_false` and `erratum2b_inexact_lower_bound_false` show the
  unguarded lower-bound square `(1 - B⁺)²` fails when `B⁺ > 1`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2101_01970

section CoshMomentDecay

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Closed-form `cosh`-ratio decay for any `EuclideanSpace ℝ (Fin d)`-valued trajectory `m`
solving `m'(t) = -((kd(t) + ko(t)) / ν) • m(t)` when `kd(t) + ko(t) = riccatiSumProfile ν T t`. -/
theorem firstMoment_eq_cosh_ratio_of_hasDerivAt {d : ℕ} {ν t₀ T : ℝ} {kd ko : ℝ → ℝ}
    {m : ℝ → Euc(d)} (hν : 0 < ν) (ht₀T : t₀ ≤ T)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    (hsum : ∀ t ∈ Set.Icc t₀ T, kd t + ko t = riccatiSumProfile ν T t)
    (hm_cont : ContinuousOn m (Set.Icc t₀ T))
    (hm_deriv : ∀ t ∈ Set.Ioo t₀ T, HasDerivAt m (-((kd t + ko t) / ν) • m t) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    m t = (cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν)) • m t₀ := by
  have hsq_pos : 0 < sqrt ν := sqrt_pos.mpr hν
  have hsq_ne : sqrt ν ≠ 0 := hsq_pos.ne'
  have hsq_mul : sqrt ν * sqrt ν = ν := mul_self_sqrt hν.le
  have hq_cont : ContinuousOn (fun s ↦ -((kd s + ko s) / ν)) (Set.Icc t₀ T) :=
    ((hkd.add hko).div_const ν).neg
  let u : ℝ → ℝ := fun s ↦ (T - s) / sqrt ν
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (-(sqrt ν)⁻¹) s := fun s ↦ by
    refine (((hasDerivAt_id s).const_sub T).div_const (sqrt ν)).congr_deriv ?_
    ring
  let logCosh : ℝ → ℝ := fun s ↦ Real.log (cosh (u s))
  let dLogCosh : ℝ → ℝ := fun s ↦ -(tanh (u s) / sqrt ν)
  have hlog_deriv : ∀ s : ℝ, HasDerivAt logCosh (dLogCosh s) s := fun s ↦ by
    have hc : HasDerivAt (fun r ↦ cosh (u r)) (sinh (u s) * (-(sqrt ν)⁻¹)) s :=
      (Real.hasDerivAt_cosh (u s)).comp s (hu_deriv s)
    refine (hc.log (cosh_pos (u s)).ne').congr_deriv ?_
    dsimp only [dLogCosh]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hsq_ne, (cosh_pos (u s)).ne']
  have hd_cont : Continuous dLogCosh := by
    have hu_cont : Continuous u := (continuous_const.sub continuous_id).div_const (sqrt ν)
    have htanh_cont : Continuous (fun s ↦ tanh (u s)) := by
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact (Real.continuous_sinh.comp hu_cont).div (Real.continuous_cosh.comp hu_cont)
        fun s ↦ (cosh_pos (u s)).ne'
    exact (htanh_cont.div_const (sqrt ν)).neg
  have hint_eq : (∫ s in t₀..t, -((kd s + ko s) / ν)) = logCosh t - logCosh t₀ := by
    have hcongr : ∀ s ∈ Set.uIcc t₀ t, -((kd s + ko s) / ν) = dLogCosh s := fun s hs ↦ by
      have hs_cc : s ∈ Set.Icc t₀ T := (uIcc_subset_Icc ⟨le_rfl, ht₀T⟩ ht) hs
      rw [hsum s hs_cc, riccatiSumProfile_apply]
      dsimp only [dLogCosh, u]
      rw [neg_inj, div_eq_div_iff hν.ne' hsq_ne, mul_right_comm, hsq_mul, mul_comm]
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hlog_deriv s)
      (hd_cont.intervalIntegrable t₀ t)
  have hexp_eq : exp (∫ s in t₀..t, -((kd s + ko s) / ν)) =
      cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν) := by
    rw [hint_eq]
    dsimp only [logCosh, u]
    rw [Real.exp_sub, Real.exp_log (cosh_pos _), Real.exp_log (cosh_pos _)]
  ext j
  let pj : Euc(d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp := integral_eq_mul_exp_integral_of_hasDerivAt
    (y := fun s ↦ m s j) (q := fun s ↦ -((kd s + ko s) / ν))
    (pj.continuous.comp_continuousOn hm_cont) hq_cont
    (fun s hs ↦ (pj.hasFDerivAt.comp_hasDerivAt s (hm_deriv s hs)).congr_deriv
      (by simp [pj, neg_mul])) ht
  rw [hcomp, hexp_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Bounds `0 ≤ cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν) ≤ 1` for `0 < ν` and
`t₀ ≤ t ≤ T` (without requiring `0 ≤ t₀`). -/
theorem cosh_ratio_nonneg_and_le_one {ν t₀ T t : ℝ} (hν : 0 < ν) (ht₀ : t₀ ≤ t) (htT : t ≤ T) :
    0 ≤ cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν) ∧
      cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν) ≤ 1 := by
  have hsq : 0 < sqrt ν := sqrt_pos.mpr hν
  have h1 : 0 ≤ (T - t) / sqrt ν := div_nonneg (sub_nonneg.mpr htT) hsq.le
  have h2 : (T - t) / sqrt ν ≤ (T - t₀) / sqrt ν :=
    div_le_div_of_nonneg_right (sub_le_sub_left ht₀ T) hsq.le
  have hcosh : cosh ((T - t) / sqrt ν) ≤ cosh ((T - t₀) / sqrt ν) :=
    Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)])
  exact ⟨div_nonneg (cosh_pos _).le (cosh_pos _).le, (div_le_one (cosh_pos _)).mpr hcosh⟩

private lemma riccati_gains_on_Icc {pbar ν t₀ T : ℝ} {kd ko : ℝ → ℝ}
    (hν : 0 < ν) (ht₀ : 0 ≤ t₀) (hric : IsMeanFieldRiccatiSol pbar ν T kd ko) :
    ContinuousOn kd (Set.Icc t₀ T) ∧ ContinuousOn ko (Set.Icc t₀ T) ∧
      ∀ s ∈ Set.Icc t₀ T, kd s + ko s = riccatiSumProfile ν T s := by
  obtain ⟨hkd0, hko0, _, _, _⟩ := isMeanFieldRiccatiSol_iff.mp hric
  have hsub : Set.Icc t₀ T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left ht₀
  exact ⟨hkd0.mono hsub, hko0.mono hsub, fun s hs ↦ (hric.sum_and_kd_pos hν).1 s (hsub hs)⟩

/-- Closed-form `cosh`-ratio first-moment decay along `IsMeanFieldClosedLoopSol` when
`(kd, ko)` solves `IsMeanFieldRiccatiSol pbar ν T` and `0 ≤ t₀`. -/
theorem firstMoment_closedLoop_eq_cosh_ratio {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀)
    {kd ko : ℝ → ℝ} (hric : IsMeanFieldRiccatiSol pbar ν T kd ko)
    {g₀ : ProbabilityMeasure (Euc(d))} {g : ℝ → ProbabilityMeasure (Euc(d))}
    (h : IsMeanFieldClosedLoopSol P ν kd ko t₀ T g₀ g) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (g t : Measure (Euc(d))) =
      (cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν)) •
        firstMoment (g₀ : Measure (Euc(d))) := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isMeanFieldClosedLoopSol_iff.mp h
  obtain ⟨hkd, hko, hsum⟩ := riccati_gains_on_Icc hν ht₀ hric
  have heq := firstMoment_eq_cosh_ratio_of_hasDerivAt hν (ht.1.trans ht.2) hkd hko hsum
    (continuousOn_firstMoment hcont hsupp)
    (fun s hs ↦ hasDerivAt_firstMoment_closedLoop hPm hPsymm hPb h hkd hko hs) ht
  rwa [hinit] at heq

/-- Contraction of the first-moment norm along `IsMeanFieldClosedLoopSol` under Riccati gains. -/
theorem norm_firstMoment_closedLoop_le {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀)
    {kd ko : ℝ → ℝ} (hric : IsMeanFieldRiccatiSol pbar ν T kd ko)
    {g₀ : ProbabilityMeasure (Euc(d))} {g : ℝ → ProbabilityMeasure (Euc(d))}
    (h : IsMeanFieldClosedLoopSol P ν kd ko t₀ T g₀ g) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ‖firstMoment (g t : Measure (Euc(d)))‖ ≤ ‖firstMoment (g₀ : Measure (Euc(d)))‖ := by
  rw [firstMoment_closedLoop_eq_cosh_ratio hPm hPsymm hPb hν ht₀ hric h ht,
    norm_smul, Real.norm_eq_abs]
  obtain ⟨hnn, hle⟩ := cosh_ratio_nonneg_and_le_one hν ht.1 ht.2
  rw [abs_of_nonneg hnn]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

/-- Closed-form `cosh`-ratio decay for the linearized second marginal `f(t) = (lam t).snd`
along `IsMeanFieldOpenLoopSol` under Riccati gains (`0 ≤ t₀`). -/
theorem firstMoment_snd_openLoop_eq_cosh_ratio {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    {pbar ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀) {kd ko : ℝ → ℝ}
    (hric : IsMeanFieldRiccatiSol pbar ν T kd ko)
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (lam t : Measure (Phase(d))).snd =
      (cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν)) •
        firstMoment (lam₀ : Measure (Phase(d))).snd := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isMeanFieldOpenLoopSol_iff.mp h
  obtain ⟨hkd, hko, hsum⟩ := riccati_gains_on_Icc hν ht₀ hric
  have heq := firstMoment_eq_cosh_ratio_of_hasDerivAt hν (ht.1.trans ht.2) hkd hko hsum
    (continuousOn_firstMoment_snd hcont hsupp)
    (fun s hs ↦ hasDerivAt_firstMoment_snd_openLoop h hkd hko hs) ht
  rwa [hinit] at heq

/-- Closed-form `cosh`-ratio decay for the nonlinear first marginal `g(t) = (lam t).fst`
along `IsMeanFieldOpenLoopSol` when `m₁[lam₀.fst] = m₁[lam₀.snd]`. -/
theorem firstMoment_fst_openLoop_eq_cosh_ratio {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀)
    {kd ko : ℝ → ℝ} (hric : IsMeanFieldRiccatiSol pbar ν T kd ko)
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hm₀ : firstMoment (lam₀ : Measure (Phase(d))).fst =
      firstMoment (lam₀ : Measure (Phase(d))).snd)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (lam t : Measure (Phase(d))).fst =
      (cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν)) •
        firstMoment (lam₀ : Measure (Phase(d))).fst := by
  rw [firstMoment_fst_eq_snd_openLoop hPm hPsymm hPb h hm₀ ht,
    firstMoment_snd_openLoop_eq_cosh_ratio hν ht₀ hric h ht, ← hm₀]

/-- Closed-form `cosh`-ratio decay for the kinetic velocity marginal `(g t).snd` along
`IsKineticMeanFieldSol` with closed-loop velocity Riccati feedback. -/
theorem firstMoment_snd_kinetic_riccati_eq_cosh_ratio {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀)
    {kd ko : ℝ → ℝ} (hric : IsMeanFieldRiccatiSol pbar ν T kd ko)
    {g₀ : ProbabilityMeasure (Phase(d))} {g : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsKineticMeanFieldSol P
      (fun r p ↦ meanFieldCtrlTerm ν (kd r) (ko r) (g r : Measure (Phase(d))).snd p.2)
      t₀ T g₀ g)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (g t : Measure (Phase(d))).snd =
      (cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν)) •
        firstMoment (g₀ : Measure (Phase(d))).snd := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isKineticMeanFieldSol_iff.mp h
  obtain ⟨hkd, hko, hsum⟩ := riccati_gains_on_Icc hν ht₀ hric
  have heq := firstMoment_eq_cosh_ratio_of_hasDerivAt hν (ht.1.trans ht.2) hkd hko hsum
    (continuousOn_firstMoment_snd hcont hsupp)
    (fun s hs ↦ hasDerivAt_firstMoment_snd_kinetic_riccati hPm hPsymm hPb h hkd hko hs) ht
  rwa [hinit] at heq

end CoshMomentDecay

section VarianceComparisons

private lemma closedLoop_upper_le_envelope_upper {σ₀ a ν t₀ t BMinus : ℝ} {kd : ℝ → ℝ}
    (hσ₀ : 0 ≤ σ₀) (hν : 0 < ν) (ht : t₀ ≤ t) (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s)
    (hBMinus : 0 ≤ BMinus) :
    σ₀ * exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t ≤
      σ₀ * exp (2 * a * (t - t₀)) * (1 + BMinus) ^ 2 ∧
    σ₀ * exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t ≤
      σ₀ * exp (2 * a * (t - t₀)) := by
  have hC_le : closedLoopFactorC ν kd t₀ t ≤ 1 := closedLoopFactorC_le_one hν ht hkd
  have hbase_nn : 0 ≤ σ₀ * exp (2 * a * (t - t₀)) := mul_nonneg hσ₀ (exp_pos _).le
  have h1_le_sq : (1 : ℝ) ≤ (1 + BMinus) ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (hC_le.trans h1_le_sq) hbase_nn
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hC_le hbase_nn

private lemma closedLoop_gap_le_envelope_gap {σ₀ a b ν t₀ t BPlus BMinus : ℝ} {kd : ℝ → ℝ}
    (hσ₀ : 0 ≤ σ₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) (hBPlus : 0 ≤ BPlus) (hBMinus : 0 ≤ BMinus) :
    σ₀ * (exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t -
        exp (-2 * b * (t - t₀)) * closedLoopFactorC ν kd t₀ t) ≤
      σ₀ * (exp (2 * a * (t - t₀)) * (1 + BMinus) ^ 2 -
        exp (-2 * b * (t - t₀)) * (max 0 (1 - BPlus)) ^ 2) := by
  have hC_le : closedLoopFactorC ν kd t₀ t ≤ 1 := closedLoopFactorC_le_one hν ht hkd
  have hdt : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  have hE1_ge : 1 ≤ exp (2 * a * (t - t₀)) := Real.one_le_exp (by positivity)
  have hE2_le : exp (-2 * b * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hE2_nn : 0 ≤ exp (-2 * b * (t - t₀)) := (exp_pos _).le
  have hE1_nn : 0 ≤ exp (2 * a * (t - t₀)) := (exp_pos _).le
  have hdiff_nn : 0 ≤ exp (2 * a * (t - t₀)) - exp (-2 * b * (t - t₀)) :=
    sub_nonneg.mpr (hE2_le.trans hE1_ge)
  have h1_le_X : (1 : ℝ) ≤ (1 + BMinus) ^ 2 := by nlinarith
  have hY_le_1 : (max 0 (1 - BPlus)) ^ 2 ≤ 1 := by
    have hmax_le : max 0 (1 - BPlus) ≤ 1 := max_le zero_le_one (sub_le_self 1 hBPlus)
    exact pow_le_one₀ (le_max_left 0 _) hmax_le
  have hstep1 : exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t -
      exp (-2 * b * (t - t₀)) * closedLoopFactorC ν kd t₀ t ≤
      exp (2 * a * (t - t₀)) - exp (-2 * b * (t - t₀)) := by
    rw [← sub_mul]
    exact mul_le_of_le_one_right hdiff_nn hC_le
  have hstep2 : exp (2 * a * (t - t₀)) - exp (-2 * b * (t - t₀)) ≤
      exp (2 * a * (t - t₀)) * (1 + BMinus) ^ 2 -
        exp (-2 * b * (t - t₀)) * (max 0 (1 - BPlus)) ^ 2 := by
    have h1 := le_mul_of_one_le_right hE1_nn h1_le_X
    have h2 := mul_le_of_le_one_right hE2_nn hY_le_1
    linarith
  exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hσ₀

/-- Closed-loop upper variance bound is tighter than both the open-loop Petrovitsch upper
bound `(1 + B⁻)²` and the uncontrolled exponential envelope `σ₀ exp(2 a (t - t₀))`. -/
theorem closedLoop_upper_le_openLoop_upper {σ₀ a ν t₀ t : ℝ} {pbar : ℝ} {kd : ℝ → ℝ}
    (hσ₀ : 0 ≤ σ₀) (hν : 0 < ν) (ht : t₀ ≤ t) (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) :
    σ₀ * exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t ≤
      σ₀ * exp (2 * a * (t - t₀)) * (1 + riccatiEnvelopeBMinus pbar ν a kd t₀ t) ^ 2 ∧
    σ₀ * exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t ≤
      σ₀ * exp (2 * a * (t - t₀)) :=
  closedLoop_upper_le_envelope_upper hσ₀ hν ht hkd (riccatiEnvelopeBMinus_nonneg hν ht hkd)

/-- Closed-loop upper-minus-lower variance envelope gap is bounded above by the open-loop
upper-minus-lower envelope gap (`AHKS21.tex:579`, Prop 3.5 vs Prop 3.2). -/
theorem closedLoop_gap_le_openLoop_gap {σ₀ a b ν t₀ t : ℝ} {pbar : ℝ} {kd : ℝ → ℝ}
    (hσ₀ : 0 ≤ σ₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) :
    σ₀ * (exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t -
        exp (-2 * b * (t - t₀)) * closedLoopFactorC ν kd t₀ t) ≤
      σ₀ * (exp (2 * a * (t - t₀)) * (1 + riccatiEnvelopeBMinus pbar ν a kd t₀ t) ^ 2 -
        exp (-2 * b * (t - t₀)) * (max 0 (1 - riccatiEnvelopeBPlus pbar ν b kd t₀ t)) ^ 2) :=
  closedLoop_gap_le_envelope_gap hσ₀ ha hb hν ht hkd
    (riccatiEnvelopeBPlus_nonneg hν ht hkd) (riccatiEnvelopeBMinus_nonneg hν ht hkd)

/-- Closed-loop upper variance bound is tighter than both the inexact open-loop upper bound
`(1 + B⁻_inexact)²` and the uncontrolled exponential envelope `σ₀ exp(2 a (t - t₀))`. -/
theorem closedLoop_upper_le_inexact_upper {σ₀ a ν t₀ t : ℝ} {kd : ℝ → ℝ}
    (hσ₀ : 0 ≤ σ₀) (hν : 0 < ν) (ht : t₀ ≤ t) (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) :
    σ₀ * exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t ≤
      σ₀ * exp (2 * a * (t - t₀)) * (1 + inexactEnvelopeBMinus ν a kd t₀ t) ^ 2 ∧
    σ₀ * exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t ≤
      σ₀ * exp (2 * a * (t - t₀)) :=
  closedLoop_upper_le_envelope_upper hσ₀ hν ht hkd (inexactEnvelopeBMinus_nonneg hν ht hkd)

/-- Closed-loop upper-minus-lower variance envelope gap is bounded above by the inexact
open-loop upper-minus-lower envelope gap (`AHKS21.tex:579`, Prop 3.5 vs Remark 3.3). -/
theorem closedLoop_gap_le_inexact_gap {σ₀ a b ν t₀ t : ℝ} {kd : ℝ → ℝ}
    (hσ₀ : 0 ≤ σ₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Set.Icc t₀ t, 0 ≤ kd s) :
    σ₀ * (exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t -
        exp (-2 * b * (t - t₀)) * closedLoopFactorC ν kd t₀ t) ≤
      σ₀ * (exp (2 * a * (t - t₀)) * (1 + inexactEnvelopeBMinus ν a kd t₀ t) ^ 2 -
        exp (-2 * b * (t - t₀)) * (max 0 (1 - inexactEnvelopeBPlus ν b kd t₀ t)) ^ 2) :=
  closedLoop_gap_le_envelope_gap hσ₀ ha hb hν ht hkd
    (inexactEnvelopeBPlus_nonneg hν ht hkd) (inexactEnvelopeBMinus_nonneg hν ht hkd)

end VarianceComparisons

section CuckerSmaleInstantiations

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private lemma meanField_riccati_gains_props {pbar ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀) :
    IsMeanFieldRiccatiSol pbar ν T (meanFieldKd pbar ν T) (meanFieldKo pbar ν T) ∧
      Measurable (meanFieldKd pbar ν T) ∧ Measurable (meanFieldKo pbar ν T) ∧
      ContinuousOn (meanFieldKd pbar ν T) (Set.Icc t₀ T) ∧
      ContinuousOn (meanFieldKo pbar ν T) (Set.Icc t₀ T) ∧
      ∀ s ∈ Set.Icc t₀ T, 0 ≤ meanFieldKd pbar ν T s := by
  have hric := isMeanFieldRiccatiSol_meanFieldKd_meanFieldKo (pbar := pbar) hν (T := T)
  obtain ⟨hkd, hko, _⟩ := riccati_gains_on_Icc hν ht₀ hric
  have hsub : Set.Icc t₀ T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left ht₀
  exact ⟨hric, (contDiff_meanFieldKd hν T).continuous.measurable,
    (contDiff_meanFieldKo hν T).continuous.measurable, hkd, hko,
    fun s hs ↦ (hric.sum_and_kd_pos hν).2.1 s (hsub hs)⟩

/-- End-to-end closed-loop consensus and variance contraction for the attractive Cucker–Smale
kernel `cuckerSmaleKernel 0 1 1 2` (`P ∈ [0, 1]`, `a = 0, b = 1`): yields continuous particle
trajectories solving `IsMeanFieldClosedLoopSol` with exact `cosh`-ratio first-moment decay
and variance contraction `σ²[g(t)] ≤ σ²[g₀] C_ν(t₀, t)`. -/
theorem exists_cuckerSmale_attractive_closedLoop_decay {d N : ℕ} [NeZero N]
    (pbar : ℝ) {ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (v₀ : Fin N → Euc(d)) :
    ∃ v : ℝ → Fin N → Euc(d), Continuous v ∧ v t₀ = v₀ ∧
      IsMeanFieldClosedLoopSol (cuckerSmaleKernel 0 1 1 2) ν
        (meanFieldKd pbar ν T) (meanFieldKo pbar ν T) t₀ T
        (empiricalMeasure v₀) (fun t ↦ empiricalMeasure (v t)) ∧
      ∀ t ∈ Set.Icc t₀ T,
        firstMoment (empiricalMeasure (v t) : Measure (Euc(d))) =
          (cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν)) •
            firstMoment (empiricalMeasure v₀ : Measure (Euc(d))) ∧
        measureVariance (empiricalMeasure v₀ : Measure (Euc(d))) *
            exp (-2 * 1 * (t - t₀)) *
            closedLoopFactorC ν (meanFieldKd pbar ν T) t₀ t ≤
          measureVariance (empiricalMeasure (v t) : Measure (Euc(d))) ∧
        measureVariance (empiricalMeasure (v t) : Measure (Euc(d))) ≤
          measureVariance (empiricalMeasure v₀ : Measure (Euc(d))) *
            closedLoopFactorC ν (meanFieldKd pbar ν T) t₀ t := by
  let P : Euc(d) → Euc(d) → ℝ := cuckerSmaleKernel 0 1 1 2
  obtain ⟨L, hLip⟩ :=
    exists_lipschitzWith_cuckerSmalePairTerm (d := d) 0 1 (ς := 1) (γ := 2)
      zero_lt_one (by norm_num)
  have hPc : Continuous (Function.uncurry P) :=
    continuous_uncurry_cuckerSmaleKernel 0 1 2 zero_lt_one
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hPsymm : ∀ x y, P x y = P y x := cuckerSmaleKernel_symm 0 1 1 2
  have hPb : ∀ x y, P x y ∈ Set.Icc (-0) 1 := fun x y ↦ by
    rw [neg_zero]
    exact cuckerSmaleKernel_attractive_mem_Icc x y
  obtain ⟨hric, hkd_m, hko_m, hkd, hko, _⟩ := meanField_riccati_gains_props (pbar := pbar) hν ht₀
  obtain ⟨v, hv_cont, hvt0, hsol⟩ :=
    exists_isMeanFieldClosedLoopSol_empirical hLip hPm hPb ht hkd_m hko_m hkd hko v₀
  refine ⟨v, hv_cont, hvt0, hsol, fun t ht_cc ↦ ⟨?_, ?_, ?_⟩⟩
  · exact firstMoment_closedLoop_eq_cosh_ratio hPm hPsymm hPb hν ht₀ hric hsol ht_cc
  · exact (measureVariance_closedLoop_bounds hPc hPsymm hPb hsol hkd hko ht_cc).1
  · have hup := (measureVariance_closedLoop_bounds hPc hPsymm hPb hsol hkd hko ht_cc).2
    simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one] using hup

/-- End-to-end closed-loop moment decay and bilateral variance bounds (`a = 1, b = 9`) for the
attraction–repulsion Cucker–Smale kernel `cuckerSmaleKernel 9 (-1) (1 / 10) 1` (`P ∈ [-1, 9]`). -/
theorem exists_cuckerSmale_attrRep_closedLoop_bounds {d N : ℕ} [NeZero N]
    (pbar : ℝ) {ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (v₀ : Fin N → Euc(d)) :
    ∃ v : ℝ → Fin N → Euc(d), Continuous v ∧ v t₀ = v₀ ∧
      IsMeanFieldClosedLoopSol (cuckerSmaleKernel 9 (-1) (1 / 10) 1) ν
        (meanFieldKd pbar ν T) (meanFieldKo pbar ν T) t₀ T
        (empiricalMeasure v₀) (fun t ↦ empiricalMeasure (v t)) ∧
      ∀ t ∈ Set.Icc t₀ T,
        firstMoment (empiricalMeasure (v t) : Measure (Euc(d))) =
          (cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν)) •
            firstMoment (empiricalMeasure v₀ : Measure (Euc(d))) ∧
        measureVariance (empiricalMeasure v₀ : Measure (Euc(d))) *
            exp (-2 * 9 * (t - t₀)) *
            closedLoopFactorC ν (meanFieldKd pbar ν T) t₀ t ≤
          measureVariance (empiricalMeasure (v t) : Measure (Euc(d))) ∧
        measureVariance (empiricalMeasure (v t) : Measure (Euc(d))) ≤
          measureVariance (empiricalMeasure v₀ : Measure (Euc(d))) *
            exp (2 * 1 * (t - t₀)) *
            closedLoopFactorC ν (meanFieldKd pbar ν T) t₀ t := by
  let P : Euc(d) → Euc(d) → ℝ := cuckerSmaleKernel 9 (-1) (1 / 10) 1
  obtain ⟨L, hLip⟩ :=
    exists_lipschitzWith_cuckerSmalePairTerm (d := d) 9 (-1) (ς := 1 / 10) (γ := 1)
      (by norm_num) zero_le_one
  have hPc : Continuous (Function.uncurry P) :=
    continuous_uncurry_cuckerSmaleKernel 9 (-1) 1 (by norm_num)
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hPsymm : ∀ x y, P x y = P y x := cuckerSmaleKernel_symm 9 (-1) (1 / 10) 1
  have hPb : ∀ x y, P x y ∈ Set.Icc (-1) 9 := cuckerSmaleKernel_attrRep_mem_Icc
  obtain ⟨hric, hkd_m, hko_m, hkd, hko, _⟩ := meanField_riccati_gains_props (pbar := pbar) hν ht₀
  obtain ⟨v, hv_cont, hvt0, hsol⟩ :=
    exists_isMeanFieldClosedLoopSol_empirical hLip hPm hPb ht hkd_m hko_m hkd hko v₀
  refine ⟨v, hv_cont, hvt0, hsol, fun t ht_cc ↦ ⟨?_, ?_, ?_⟩⟩
  · exact firstMoment_closedLoop_eq_cosh_ratio hPm hPsymm hPb hν ht₀ hric hsol ht_cc
  · exact (measureVariance_closedLoop_bounds hPc hPsymm hPb hsol hkd hko ht_cc).1
  · exact (measureVariance_closedLoop_bounds hPc hPsymm hPb hsol hkd hko ht_cc).2

/-- End-to-end open-loop moment decay, linearized variance evolution, and bilateral nonlinear
variance bounds (`a = 1, b = 9`) for the attraction–repulsion Cucker–Smale kernel
`cuckerSmaleKernel 9 (-1) (1 / 10) 1` (`P ∈ [-1, 9]`). -/
theorem exists_cuckerSmale_attrRep_openLoop_bounds {d N : ℕ} [NeZero N]
    (pbar : ℝ) {ν t₀ T : ℝ} (hν : 0 < ν) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (v₀ : Fin N → Euc(d)) :
    ∃ v w : ℝ → Fin N → Euc(d), Continuous v ∧ Continuous w ∧ v t₀ = v₀ ∧ w t₀ = v₀ ∧
      IsMeanFieldOpenLoopSol (cuckerSmaleKernel 9 (-1) (1 / 10) 1) pbar ν
        (meanFieldKd pbar ν T) (meanFieldKo pbar ν T) t₀ T
        (empiricalJointMeasure v₀ v₀) (fun t ↦ empiricalJointMeasure (v t) (w t)) ∧
      ∀ t ∈ Set.Icc t₀ T,
        firstMoment (empiricalMeasure (v t) : Measure (Euc(d))) =
          (cosh ((T - t) / sqrt ν) / cosh ((T - t₀) / sqrt ν)) •
            firstMoment (empiricalMeasure v₀ : Measure (Euc(d))) ∧
        measureVariance (empiricalMeasure (w t) : Measure (Euc(d))) =
          measureVariance (empiricalMeasure v₀ : Measure (Euc(d))) *
            riccatiBeta pbar ν (meanFieldKd pbar ν T) t₀ t ^ 2 ∧
        measureVariance (empiricalMeasure v₀ : Measure (Euc(d))) *
            exp (-2 * 9 * (t - t₀)) *
            (max 0 (1 - riccatiEnvelopeBPlus pbar ν 9 (meanFieldKd pbar ν T) t₀ t)) ^ 2 ≤
          measureVariance (empiricalMeasure (v t) : Measure (Euc(d))) ∧
        measureVariance (empiricalMeasure (v t) : Measure (Euc(d))) ≤
          measureVariance (empiricalMeasure v₀ : Measure (Euc(d))) *
            exp (2 * 1 * (t - t₀)) *
            (1 + riccatiEnvelopeBMinus pbar ν 1 (meanFieldKd pbar ν T) t₀ t) ^ 2 := by
  let P : Euc(d) → Euc(d) → ℝ := cuckerSmaleKernel 9 (-1) (1 / 10) 1
  obtain ⟨L, hLip⟩ :=
    exists_lipschitzWith_cuckerSmalePairTerm (d := d) 9 (-1) (ς := 1 / 10) (γ := 1)
      (by norm_num) zero_le_one
  have hPc : Continuous (Function.uncurry P) :=
    continuous_uncurry_cuckerSmaleKernel 9 (-1) 1 (by norm_num)
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hPsymm : ∀ x y, P x y = P y x := cuckerSmaleKernel_symm 9 (-1) (1 / 10) 1
  have hPb : ∀ x y, P x y ∈ Set.Icc (-1) 9 := cuckerSmaleKernel_attrRep_mem_Icc
  obtain ⟨hric, hkd_m, hko_m, hkd, hko, hkd_nn⟩ :=
    meanField_riccati_gains_props (pbar := pbar) hν ht₀
  obtain ⟨v, w, hv_cont, hw_cont, hvt0, hwt0, hsol⟩ :=
    exists_isMeanFieldOpenLoopSol_empirical hLip hPm hPb ht hkd_m hko_m hkd hko v₀
  have hm₀ : firstMoment (empiricalJointMeasure v₀ v₀ : Measure (Phase(d))).fst =
      firstMoment (empiricalJointMeasure v₀ v₀ : Measure (Phase(d))).snd := by
    simp only [fst_empiricalJointMeasure, snd_empiricalJointMeasure]
  have hvar₀ : measureVariance (empiricalJointMeasure v₀ v₀ : Measure (Phase(d))).snd =
      measureVariance (empiricalJointMeasure v₀ v₀ : Measure (Phase(d))).fst := by
    simp only [fst_empiricalJointMeasure, snd_empiricalJointMeasure]
  refine ⟨v, w, hv_cont, hw_cont, hvt0, hwt0, hsol, fun t ht_cc ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hm := firstMoment_fst_openLoop_eq_cosh_ratio hPm hPsymm hPb hν ht₀ hric hsol hm₀ ht_cc
    simpa only [fst_empiricalJointMeasure] using hm
  · have hv := measureVariance_snd_openLoop_eq hsol hkd hko ht_cc
    simpa only [snd_empiricalJointMeasure] using hv
  · have hb := (measureVariance_fst_openLoop_bounds hPc hPsymm hPb hν hsol hkd hko
      hkd_nn hvar₀ ht_cc).1
    simpa only [fst_empiricalJointMeasure] using hb
  · have hb := (measureVariance_fst_openLoop_bounds hPc hPsymm hPb hν hsol hkd hko
      hkd_nn hvar₀ ht_cc).2
    simpa only [fst_empiricalJointMeasure] using hb

end CuckerSmaleInstantiations

section ErrataDisproofs

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private noncomputable def twoPointZeroMean : Fin 2 → Euc(1) :=
  fun i ↦ EuclideanSpace.single 0 (if i = 0 then (1 : ℝ) else -1)

private lemma twoPointZeroMean_sum : twoPointZeroMean 0 + twoPointZeroMean 1 = 0 := by
  ext j
  fin_cases j
  simp [twoPointZeroMean]

private lemma norm_twoPointZeroMean_sq (i : Fin 2) : ‖twoPointZeroMean i‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp [twoPointZeroMean]

private lemma firstMoment_empiricalMeasure_smul_twoPointZeroMean (c : ℝ) :
    firstMoment (empiricalMeasure (fun i ↦ c • twoPointZeroMean i) : Measure (Euc(1))) = 0 := by
  rw [firstMoment_empiricalMeasure, Fin.sum_univ_two, ← smul_add, twoPointZeroMean_sum,
    smul_zero, smul_zero]

private lemma secondMoment_empiricalMeasure_smul_twoPointZeroMean (c : ℝ) :
    secondMoment (empiricalMeasure (fun i ↦ c • twoPointZeroMean i) : Measure (Euc(1))) =
      c ^ 2 := by
  rw [secondMoment_empiricalMeasure, Fin.sum_univ_two]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_twoPointZeroMean_sq, mul_one]
  ring

private lemma measureVariance_empiricalMeasure_smul_twoPointZeroMean (c : ℝ) :
    measureVariance (empiricalMeasure (fun i ↦ c • twoPointZeroMean i) : Measure (Euc(1))) =
      c ^ 2 := by
  rw [measureVariance_def, secondMoment_empiricalMeasure_smul_twoPointZeroMean,
    firstMoment_empiricalMeasure_smul_twoPointZeroMean]
  simp

private lemma measureVariance_twoPointZeroMean :
    measureVariance (empiricalMeasure twoPointZeroMean : Measure (Euc(1))) = 1 := by
  have heq : (fun i : Fin 2 ↦ (1 : ℝ) • twoPointZeroMean i) = twoPointZeroMean := by
    ext i j; simp
  simpa only [heq, one_pow] using measureVariance_empiricalMeasure_smul_twoPointZeroMean 1

private lemma nonlocalDrift_const_one_smul_twoPointZeroMean (c : ℝ) (x : Euc(1)) :
    nonlocalDrift (fun _ _ : Euc(1) ↦ (1 : ℝ))
      (empiricalMeasure (fun i ↦ c • twoPointZeroMean i) : Measure (Euc(1))) x = -x := by
  rw [nonlocalDrift_empiricalMeasure measurable_const, Fin.sum_univ_two]
  simp only [one_smul]
  have hsum : (c • twoPointZeroMean 0 - x) + (c • twoPointZeroMean 1 - x) =
      c • (twoPointZeroMean 0 + twoPointZeroMean 1) - (2 : ℝ) • x := by
    rw [smul_add, two_smul]; abel
  rw [hsum, twoPointZeroMean_sum, smul_zero, zero_sub, smul_neg, smul_smul]
  norm_num

private lemma lipschitzWith_const_one_pairTerm :
    LipschitzWith 2 (fun p : Phase(1) ↦ (1 : ℝ) • (p.2 - p.1)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro p q
  simp only [one_smul]
  calc
    ‖(p.2 - p.1) - (q.2 - q.1)‖ = ‖(p.2 - q.2) - (p.1 - q.1)‖ := by abel_nf
    _ ≤ ‖p.2 - q.2‖ + ‖p.1 - q.1‖ := norm_sub_le _ _
    _ ≤ ‖p - q‖ + ‖p - q‖ := add_le_add (norm_snd_le (p - q)) (norm_fst_le (p - q))
    _ = (2 : ℝ≥0) * ‖p - q‖ := by push_cast; ring

private lemma continuous_empiricalJointMeasure_curves {v w : ℝ → Fin 2 → Euc(1)}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun t ↦ empiricalJointMeasure (v t) (w t)) := by
  simp_rw [empiricalJointMeasure_def]
  exact TauCeti.Probability.continuous_empiricalMeasureOfFintype.comp
    (continuous_pi fun i ↦ ((continuous_apply i).comp hv).prodMk ((continuous_apply i).comp hw))

private lemma exists_isSupportedInBall_curves {t₀ T : ℝ} (ht : t₀ ≤ T)
    {v w : ℝ → Fin 2 → Euc(1)} (hv : Continuous v) (hw : Continuous w) :
    ∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T,
      IsSupportedInBall (empiricalJointMeasure (v t) (w t) : Measure (Phase(1))) R := by
  obtain ⟨R, _, hsupp⟩ := exists_isSupportedInBall_empiricalMeasureOfFintype_curve
    (γ := fun i t ↦ (v t i, w t i)) ht fun i ↦
      (((continuous_apply i).comp hv).prodMk ((continuous_apply i).comp hw)).continuousOn
  refine ⟨R, fun t ht_cc ↦ ?_⟩
  rw [empiricalJointMeasure_def]
  exact hsupp t ht_cc

private lemma isContinuityEquation_empiricalJoint_curves {t₀ T : ℝ} (ht : t₀ ≤ T)
    {v w : ℝ → Fin 2 → Euc(1)} (hv : Continuous v) (hw : Continuous w)
    {V : ℝ → Phase(1) → Phase(1)} (hV_meas : Measurable (Function.uncurry V))
    (hV_bound : ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo t₀ T,
      ∀ p ∈ Metric.closedBall (0 : Phase(1)) R, ‖V t p‖ ≤ C)
    (hderiv : ∀ i : Fin 2, ∀ t ∈ Set.Ioo t₀ T,
      HasDerivAt (fun r ↦ (v r i, w r i)) (V t (v t i, w t i)) t) :
    TauCeti.IsContinuityEquation
      (fun t ↦ (empiricalJointMeasure (v t) (w t) : Measure (Phase(1)))) V t₀ T := by
  simp_rw [empiricalJointMeasure_def]
  exact isContinuityEquation_empiricalMeasureOfFintype (γ := fun i t ↦ (v t i, w t i)) ht
    (fun i ↦
      (((continuous_apply i).comp hv).prodMk ((continuous_apply i).comp hw)).measurable)
    (fun i ↦
      (((continuous_apply i).comp hv).prodMk ((continuous_apply i).comp hw)).continuousOn)
    hV_meas hV_bound hderiv

/-- Erratum 1 (`\eqref{sigmaf}`, `AHKS21.tex:360`): the printed linearized variance ODE
`d/dt σ²[f(t)] = -2 (2 pbar + kd(t)/ν) σ²[f(t)]` has an extra factor of `2` on `pbar` and is
false on an explicit non-degenerate (`σ²[f(1/2)] > 0`) open-loop mean-field solution. -/
theorem erratum1_linear_variance_ode_false :
    ∃ (P : Euc(1) → Euc(1) → ℝ) (pbar ν a b t₀ T : ℝ) (kd ko : ℝ → ℝ)
      (lam₀ : ProbabilityMeasure (Phase(1))) (lam : ℝ → ProbabilityMeasure (Phase(1))),
      Continuous (Function.uncurry P) ∧ (∀ v w, P v w = P w v) ∧
      (∀ v w, P v w ∈ Set.Icc (-a) b) ∧ 0 < ν ∧ t₀ < T ∧
      ContinuousOn kd (Set.Icc t₀ T) ∧ ContinuousOn ko (Set.Icc t₀ T) ∧
      IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam ∧
      (1 / 2 : ℝ) ∈ Set.Ioo t₀ T ∧
      0 < measureVariance (lam (1 / 2) : Measure (Phase(1))).snd ∧
      ¬ HasDerivAt (fun r ↦ measureVariance (lam r : Measure (Phase(1))).snd)
        (-2 * (2 * pbar + kd (1 / 2) / ν) *
          measureVariance (lam (1 / 2) : Measure (Phase(1))).snd) (1 / 2) := by
  let P : Euc(1) → Euc(1) → ℝ := fun _ _ ↦ 1
  let kd : ℝ → ℝ := fun _ ↦ 0
  let ko : ℝ → ℝ := fun _ ↦ 0
  have hPb : ∀ v w, P v w ∈ Set.Icc (-0) 1 := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  obtain ⟨v, w, _, _, _, _, hsol⟩ := exists_isMeanFieldOpenLoopSol_empirical
    (P := P) (pbar := 1) (ν := 1) (t₀ := 0) (T := 1) (kd := kd) (ko := ko)
    lipschitzWith_const_one_pairTerm measurable_const hPb zero_le_one
    measurable_const measurable_const continuousOn_const continuousOn_const twoPointZeroMean
  let lam₀ : ProbabilityMeasure (Phase(1)) :=
    empiricalJointMeasure twoPointZeroMean twoPointZeroMean
  let lam : ℝ → ProbabilityMeasure (Phase(1)) := fun t ↦ empiricalJointMeasure (v t) (w t)
  have ht_oo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht_cc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_oo
  have hvar_pos : 0 < measureVariance (lam (1 / 2) : Measure (Phase(1))).snd := by
    rw [measureVariance_snd_openLoop_eq hsol continuousOn_const continuousOn_const ht_cc,
      snd_empiricalJointMeasure, measureVariance_twoPointZeroMean, one_mul]
    exact sq_pos_of_pos (riccatiBeta_pos 1 1 kd 0 (1 / 2))
  refine ⟨P, 1, 1, 0, 1, 0, 1, kd, ko, lam₀, lam, continuous_const, fun _ _ ↦ rfl, hPb,
    zero_lt_one, zero_lt_one, continuousOn_const, continuousOn_const, hsol, ht_oo, hvar_pos, ?_⟩
  intro hfalse
  have htrue := hasDerivAt_measureVariance_snd_openLoop hsol continuousOn_const continuousOn_const
    ht_oo
  have heq := htrue.unique hfalse
  dsimp only [kd] at heq
  linarith

/-- Erratum 2a (`\eqref{B}`, `AHKS21.tex:422-423`): with `t₀ = 2` and `t = 3`, the printed
envelope integral `∫_{t₀}^{t - t₀} ...` integrates backward from `2` to `1`, making the printed
envelope `B⁻` strictly negative and violating the printed upper variance bound `(1 + B⁻)²`
(even with `max 0` around `1 + B⁻`). -/
theorem erratum2a_printed_envelope_negative_and_upper_false :
    ∃ (P : Euc(1) → Euc(1) → ℝ) (pbar ν a b t₀ T : ℝ) (kd ko : ℝ → ℝ)
      (lam₀ : ProbabilityMeasure (Phase(1))) (lam : ℝ → ProbabilityMeasure (Phase(1))),
      Continuous (Function.uncurry P) ∧ (∀ v w, P v w = P w v) ∧
      (∀ v w, P v w ∈ Set.Icc (-a) b) ∧ 0 < ν ∧ 0 ≤ t₀ ∧ t₀ ≤ T ∧
      ContinuousOn kd (Set.Icc t₀ T) ∧ ContinuousOn ko (Set.Icc t₀ T) ∧
      (∀ s ∈ Set.Icc t₀ T, 0 ≤ kd s) ∧
      measureVariance (lam₀ : Measure (Phase(1))).snd =
        measureVariance (lam₀ : Measure (Phase(1))).fst ∧
      IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam ∧
      let printedBMinus :=
        ν⁻¹ * ∫ s in t₀..(T - t₀), riccatiBeta pbar ν kd t₀ s * kd s * exp (-a * (s - t₀))
      printedBMinus < 0 ∧
      measureVariance (lam₀ : Measure (Phase(1))).fst * exp (2 * a * (T - t₀)) *
        (1 + printedBMinus) ^ 2 <
        measureVariance (lam T : Measure (Phase(1))).fst ∧
      measureVariance (lam₀ : Measure (Phase(1))).fst * exp (2 * a * (T - t₀)) *
        (max 0 (1 + printedBMinus)) ^ 2 <
        measureVariance (lam T : Measure (Phase(1))).fst := by
  let P : Euc(1) → Euc(1) → ℝ := fun _ _ ↦ 0
  let kd : ℝ → ℝ := fun _ ↦ 1 / 2
  let ko : ℝ → ℝ := fun _ ↦ 0
  let v : ℝ → Fin 2 → Euc(1) := fun t i ↦ exp (-(1 / 2 : ℝ) * (t - 2)) • twoPointZeroMean i
  let lam₀ : ProbabilityMeasure (Phase(1)) :=
    empiricalJointMeasure twoPointZeroMean twoPointZeroMean
  let lam : ℝ → ProbabilityMeasure (Phase(1)) := fun t ↦ empiricalJointMeasure (v t) (v t)
  have hv_cont : Continuous v := continuous_pi fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
      continuous_const
  have hv2 : v 2 = twoPointZeroMean := by ext i j; simp [v]
  have hvf_eq : ∀ r (p : Phase(1)),
      meanFieldOpenLoopJointVF P 0 1 kd ko lam r p =
        ((-(1 / 2 : ℝ)) • p.2, (-(1 / 2 : ℝ)) • p.2) := by
    intro r p
    have hnd : nonlocalDrift P (lam r : Measure (Phase(1))).fst p.1 = 0 := by
      dsimp only [lam, P]
      rw [fst_empiricalJointMeasure, nonlocalDrift_empiricalMeasure measurable_const]
      simp
    simp only [meanFieldOpenLoopJointVF_apply, meanFieldCtrlTerm_apply, hnd, zero_add,
      zero_smul, kd, ko, div_one, add_zero, neg_smul]
  have hV_meas : Measurable (Function.uncurry (meanFieldOpenLoopJointVF P 0 1 kd ko lam)) := by
    rw [show Function.uncurry (meanFieldOpenLoopJointVF P 0 1 kd ko lam) =
        fun q : ℝ × Phase(1) ↦ ((-(1 / 2 : ℝ)) • q.2.2, (-(1 / 2 : ℝ)) • q.2.2) from
      funext fun q ↦ hvf_eq q.1 q.2]
    have h1 : Continuous (fun q : ℝ × Phase(1) ↦ (-(1 / 2 : ℝ)) • q.2.2) :=
      (continuous_snd.comp continuous_snd).const_smul (-(1 / 2 : ℝ))
    exact (h1.prodMk h1).measurable
  have hV_bound : ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo (2 : ℝ) 3,
      ∀ p ∈ Metric.closedBall (0 : Phase(1)) R,
        ‖meanFieldOpenLoopJointVF P 0 1 kd ko lam t p‖ ≤ C := fun R ↦ by
    refine ⟨max R 0, fun t _ p hp ↦ ?_⟩
    rw [hvf_eq, Prod.norm_def, max_self]
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hp2 : ‖p.2‖ ≤ max R 0 :=
      (norm_snd_le p).trans ((mem_closedBall_zero_iff.mp hp).trans (le_max_left R 0))
    linarith [norm_nonneg p.2]
  have hce := isContinuityEquation_empiricalJoint_curves (by norm_num : (2 : ℝ) ≤ 3)
    hv_cont hv_cont hV_meas hV_bound fun i t _ ↦ by
      rw [hvf_eq]
      have hd_scalar : HasDerivAt (fun r : ℝ ↦ exp (-(1 / 2 : ℝ) * (r - 2)))
          ((-(1 / 2 : ℝ)) * exp (-(1 / 2 : ℝ) * (t - 2))) t := by
        refine ((Real.hasDerivAt_exp (-(1 / 2 : ℝ) * (t - 2))).comp t
          (((hasDerivAt_id t).sub_const 2).const_mul (-(1 / 2 : ℝ)))).congr_deriv ?_
        ring
      have hd_v : HasDerivAt (fun r ↦ v r i) ((-(1 / 2 : ℝ)) • v t i) t := by
        refine (hd_scalar.smul_const (twoPointZeroMean i)).congr_deriv ?_
        dsimp only [v]
        rw [mul_smul]
      exact hd_v.prodMk hd_v
  obtain ⟨R, hsupp⟩ := exists_isSupportedInBall_curves (by norm_num : (2 : ℝ) ≤ 3) hv_cont hv_cont
  have hsol : IsMeanFieldOpenLoopSol P 0 1 kd ko 2 3 lam₀ lam :=
    isMeanFieldOpenLoopSol_iff.mpr
      ⟨(continuous_empiricalJointMeasure_curves hv_cont hv_cont).continuousOn, ⟨R, hsupp⟩,
        by dsimp only [lam, lam₀]; rw [hv2], hce⟩
  have hprinted : (1 : ℝ)⁻¹ * ∫ s in (2 : ℝ)..(3 - 2),
      riccatiBeta 0 1 kd 2 s * kd s * exp (-0 * (s - 2)) = 1 - exp (1 / 2) := by
    have hcongr : ∀ s ∈ Set.uIcc (2 : ℝ) (3 - 2),
        riccatiBeta 0 1 kd 2 s * kd s * exp (-0 * (s - 2)) =
          (1 / 2 : ℝ) * exp (-(1 / 2 : ℝ) * (s - 2)) := fun s _ ↦ by
      rw [riccatiBeta_apply]
      dsimp only [kd]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      simp only [neg_zero, zero_mul, inv_one, one_mul, zero_sub, Real.exp_zero, mul_one]
      rw [mul_comm, show -((s - 2) * (1 / 2 : ℝ)) = -(1 / 2 : ℝ) * (s - 2) by ring]
    rw [inv_one, one_mul, intervalIntegral.integral_congr hcongr]
    have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -exp (-(1 / 2 : ℝ) * (r - 2)))
        ((1 / 2 : ℝ) * exp (-(1 / 2 : ℝ) * (s - 2))) s := fun s ↦ by
      have hd := (Real.hasDerivAt_exp (-(1 / 2 : ℝ) * (s - 2))).comp s
        (((hasDerivAt_id s).sub_const 2).const_mul (-(1 / 2 : ℝ)))
      refine hd.neg.congr_deriv ?_
      ring
    have hint_c : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * exp (-(1 / 2 : ℝ) * (s - 2))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      (hint_c.intervalIntegrable 2 (3 - 2))]
    norm_num
    ring
  have hexp_half_gt : (3 / 2 : ℝ) < exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hexp_half_lt : exp (1 / 2) < 2 := by
    have hb := Real.exp_bound (by norm_num : |(1 / 2 : ℝ)| ≤ 1) (by norm_num : 0 < 2)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have hexp_one_lt : exp 1 < 4 := by
    have hb := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 2)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have hexp_neg_one_gt : (1 / 4 : ℝ) < exp (-1) := by
    rw [Real.exp_neg]
    have hmul : exp 1 * (exp 1)⁻¹ = 1 := mul_inv_cancel₀ (exp_pos 1).ne'
    have hinv_pos : 0 < (exp 1)⁻¹ := inv_pos.mpr (exp_pos 1)
    nlinarith
  have hvar3 : measureVariance (lam 3 : Measure (Phase(1))).fst = exp (-1) := by
    dsimp only [lam, v]
    rw [fst_empiricalJointMeasure, measureVariance_empiricalMeasure_smul_twoPointZeroMean,
      ← Real.exp_nat_mul]
    norm_num
  have hvar0 : measureVariance (lam₀ : Measure (Phase(1))).fst = 1 := by
    dsimp only [lam₀]
    rw [fst_empiricalJointMeasure, measureVariance_twoPointZeroMean]
  have hmax_eq : max 0 (1 + (1 - exp (1 / 2))) = 2 - exp (1 / 2) := by
    rw [max_eq_right (by linarith)]
    ring
  have hsq_lt : (2 - exp (1 / 2)) ^ 2 < exp (-1) := by nlinarith
  refine ⟨P, 0, 1, 0, 0, 2, 3, kd, ko, lam₀, lam, continuous_const, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨by dsimp only [P]; norm_num, by dsimp only [P]; norm_num⟩,
    zero_lt_one, by norm_num, by norm_num,
    continuousOn_const, continuousOn_const, fun _ _ ↦ by norm_num,
    by simp [lam₀], hsol, ?_, ?_, ?_⟩
  · rw [hprinted]
    linarith
  · rw [hprinted, hvar0, hvar3]
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    linarith
  · rw [hprinted, hvar0, hvar3, hmax_eq]
    simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one, one_mul] using hsq_lt

/-- Erratum 2b (`\eqref{ul_bounds}`, `AHKS21.tex:412`): without `max 0` around `1 - B⁺`, the
printed open-loop lower variance bound `(1 - B⁺)²` is false once `B⁺ > 1`. -/
theorem erratum2b_openLoop_lower_bound_false :
    ∃ (P : Euc(1) → Euc(1) → ℝ) (pbar ν a b t₀ T t : ℝ) (kd ko : ℝ → ℝ)
      (lam₀ : ProbabilityMeasure (Phase(1))) (lam : ℝ → ProbabilityMeasure (Phase(1))),
      Continuous (Function.uncurry P) ∧ (∀ v w, P v w = P w v) ∧
      (∀ v w, P v w ∈ Set.Icc (-a) b) ∧ 0 < ν ∧ 0 ≤ t₀ ∧ t ∈ Set.Icc t₀ T ∧
      ContinuousOn kd (Set.Icc t₀ T) ∧ ContinuousOn ko (Set.Icc t₀ T) ∧
      (∀ s ∈ Set.Icc t₀ T, 0 ≤ kd s) ∧
      measureVariance (lam₀ : Measure (Phase(1))).snd =
        measureVariance (lam₀ : Measure (Phase(1))).fst ∧
      IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam ∧
      measureVariance (lam t : Measure (Phase(1))).fst <
        measureVariance (lam₀ : Measure (Phase(1))).fst * exp (-2 * b * (t - t₀)) *
          (1 - riccatiEnvelopeBPlus pbar ν b kd t₀ t) ^ 2 := by
  let P : Euc(1) → Euc(1) → ℝ := fun _ _ ↦ 1
  let kd : ℝ → ℝ := fun _ ↦ 2
  let ko : ℝ → ℝ := fun _ ↦ 0
  let v : ℝ → Fin 2 → Euc(1) :=
    fun t i ↦ (2 * exp (-2 * t) - exp (-t)) • twoPointZeroMean i
  let w : ℝ → Fin 2 → Euc(1) := fun t i ↦ exp (-2 * t) • twoPointZeroMean i
  let lam₀ : ProbabilityMeasure (Phase(1)) :=
    empiricalJointMeasure twoPointZeroMean twoPointZeroMean
  let lam : ℝ → ProbabilityMeasure (Phase(1)) := fun t ↦ empiricalJointMeasure (v t) (w t)
  have hv_cont : Continuous v := continuous_pi fun i ↦
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
      (Real.continuous_exp.comp continuous_id.neg)).smul continuous_const
  have hw_cont : Continuous w := continuous_pi fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hv0 : v 0 = twoPointZeroMean := by ext i j; simp [v]; norm_num
  have hw0 : w 0 = twoPointZeroMean := by ext i j; simp [w]
  have hvf_eq : ∀ r (p : Phase(1)),
      meanFieldOpenLoopJointVF P 0 1 kd ko lam r p =
        (-p.1 - (2 : ℝ) • p.2, (-(2 : ℝ)) • p.2) := by
    intro r p
    have hnd : nonlocalDrift P (lam r : Measure (Phase(1))).fst p.1 = -p.1 := by
      dsimp only [lam, P, v]
      rw [fst_empiricalJointMeasure, nonlocalDrift_const_one_smul_twoPointZeroMean]
    have hm1 : firstMoment (lam r : Measure (Phase(1))).snd = 0 := by
      dsimp only [lam, w]
      rw [snd_empiricalJointMeasure, firstMoment_empiricalMeasure_smul_twoPointZeroMean]
    simp only [meanFieldOpenLoopJointVF_apply, meanFieldCtrlTerm_apply, hnd, hm1,
      zero_smul, kd, ko, div_one, add_zero, zero_add]
    ext j <;> simp [sub_eq_add_neg]
  have hV_meas : Measurable (Function.uncurry (meanFieldOpenLoopJointVF P 0 1 kd ko lam)) := by
    rw [show Function.uncurry (meanFieldOpenLoopJointVF P 0 1 kd ko lam) =
        fun q : ℝ × Phase(1) ↦ (-q.2.1 - (2 : ℝ) • q.2.2, (-(2 : ℝ)) • q.2.2) from
      funext fun q ↦ hvf_eq q.1 q.2]
    have h1 : Continuous (fun q : ℝ × Phase(1) ↦ -q.2.1 - (2 : ℝ) • q.2.2) :=
      (continuous_fst.comp continuous_snd).neg.sub
        ((continuous_snd.comp continuous_snd).const_smul (2 : ℝ))
    have h2 : Continuous (fun q : ℝ × Phase(1) ↦ (-(2 : ℝ)) • q.2.2) :=
      (continuous_snd.comp continuous_snd).const_smul (-(2 : ℝ))
    exact (h1.prodMk h2).measurable
  have hV_bound : ∀ R : ℝ, ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ p ∈ Metric.closedBall (0 : Phase(1)) R,
        ‖meanFieldOpenLoopJointVF P 0 1 kd ko lam r p‖ ≤ C := fun R ↦ by
    refine ⟨3 * max R 0, fun r _ p hp ↦ ?_⟩
    have hp1 : ‖p.1‖ ≤ max R 0 :=
      (norm_fst_le p).trans ((mem_closedBall_zero_iff.mp hp).trans (le_max_left R 0))
    have hp2 : ‖p.2‖ ≤ max R 0 :=
      (norm_snd_le p).trans ((mem_closedBall_zero_iff.mp hp).trans (le_max_left R 0))
    rw [hvf_eq, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · calc
        ‖-p.1 - (2 : ℝ) • p.2‖ ≤ ‖-p.1‖ + ‖(2 : ℝ) • p.2‖ := norm_sub_le _ _
        _ = ‖p.1‖ + 2 * ‖p.2‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        _ ≤ max R 0 + 2 * max R 0 := by linarith
        _ = 3 * max R 0 := by ring
    · dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]
      linarith [norm_nonneg p.2]
  have hce := isContinuityEquation_empiricalJoint_curves zero_le_one
    hv_cont hw_cont hV_meas hV_bound fun i r _ ↦ by
      rw [hvf_eq]
      have hd_e2 : HasDerivAt (fun s : ℝ ↦ exp (-2 * s)) (-2 * exp (-2 * r)) r := by
        refine ((Real.hasDerivAt_exp (-2 * r)).comp r
          ((hasDerivAt_id r).const_mul (-2))).congr_deriv ?_
        ring
      have hd_e1 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-r)) r := by
        refine ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg).congr_deriv ?_
        ring
      have hd_v : HasDerivAt (fun s ↦ v s i) (-v r i - (2 : ℝ) • w r i) r := by
        refine (((hd_e2.const_mul 2).sub hd_e1).smul_const (twoPointZeroMean i)).congr_deriv ?_
        dsimp only [v, w]
        ext j
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hd_w : HasDerivAt (fun s ↦ w s i) ((-(2 : ℝ)) • w r i) r := by
        refine (hd_e2.smul_const (twoPointZeroMean i)).congr_deriv ?_
        dsimp only [w]
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      exact hd_v.prodMk hd_w
  obtain ⟨R, hsupp⟩ := exists_isSupportedInBall_curves zero_le_one hv_cont hw_cont
  have hsol : IsMeanFieldOpenLoopSol P 0 1 kd ko 0 1 lam₀ lam :=
    isMeanFieldOpenLoopSol_iff.mpr
      ⟨(continuous_empiricalJointMeasure_curves hv_cont hw_cont).continuousOn, ⟨R, hsupp⟩,
        by dsimp only [lam, lam₀]; rw [hv0, hw0], hce⟩
  let t : ℝ := Real.log 2
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.log_nonneg (by norm_num),
      by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  have hexp_t : exp t = 2 := Real.exp_log (by norm_num)
  have hexp_neg_t : exp (-t) = 1 / 2 := by rw [Real.exp_neg, hexp_t]; norm_num
  have hcoeff_zero : 2 * exp (-2 * t) - exp (-t) = 0 := by
    rw [show -2 * t = -t + -t by ring, Real.exp_add, hexp_neg_t]
    norm_num
  have hvar_t : measureVariance (lam t : Measure (Phase(1))).fst = 0 := by
    dsimp only [lam, v]
    rw [fst_empiricalJointMeasure, measureVariance_empiricalMeasure_smul_twoPointZeroMean,
      hcoeff_zero]
    norm_num
  have hBPlus : riccatiEnvelopeBPlus 0 1 3 kd 0 t = 2 := by
    rw [riccatiEnvelopeBPlus_apply]
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        riccatiBeta 0 1 kd 0 s * kd s * exp (3 * (s - 0)) = 2 * exp s := fun s _ ↦ by
      rw [riccatiBeta_apply]
      dsimp only [kd]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      simp only [neg_zero, zero_mul, sub_zero, inv_one, one_mul]
      rw [mul_comm, ← mul_assoc, ← Real.exp_add]
      ring_nf
    rw [inv_one, one_mul, intervalIntegral.integral_congr hcongr]
    have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 2 * exp r) (2 * exp s) s :=
      fun s ↦ (Real.hasDerivAt_exp s).const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 t)]
    rw [hexp_t, Real.exp_zero]
    norm_num
  have hvar0 : measureVariance (lam₀ : Measure (Phase(1))).fst = 1 := by
    dsimp only [lam₀]
    rw [fst_empiricalJointMeasure, measureVariance_twoPointZeroMean]
  refine ⟨P, 0, 1, 0, 3, 0, 1, t, kd, ko, lam₀, lam, continuous_const, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, zero_lt_one, le_rfl, ht_mem,
    continuousOn_const, continuousOn_const, fun _ _ ↦ by norm_num,
    by simp [lam₀], hsol, ?_⟩
  rw [hvar_t, hvar0, hBPlus, show (1 - 2 : ℝ) ^ 2 = 1 by norm_num]
  positivity

/-- Erratum 2b (`\eqref{ul_bounds_0}`, `AHKS21.tex:523`): without `max 0` around `1 - B⁺`, the
printed inexact open-loop lower variance bound `(1 - B⁺)²` is false once `B⁺ > 1`. -/
theorem erratum2b_inexact_lower_bound_false :
    ∃ (P : Euc(1) → Euc(1) → ℝ) (ν a b t₀ T t : ℝ) (kd ko : ℝ → ℝ)
      (lam₀ : ProbabilityMeasure (Phase(1))) (lam : ℝ → ProbabilityMeasure (Phase(1))),
      Continuous (Function.uncurry P) ∧ (∀ v w, P v w = P w v) ∧
      (∀ v w, P v w ∈ Set.Icc (-a) b) ∧ 0 < ν ∧ 0 ≤ t₀ ∧ t ∈ Set.Icc t₀ T ∧
      ContinuousOn kd (Set.Icc t₀ T) ∧ ContinuousOn ko (Set.Icc t₀ T) ∧
      (∀ s ∈ Set.Icc t₀ T, 0 ≤ kd s) ∧
      measureVariance (lam₀ : Measure (Phase(1))).snd =
        measureVariance (lam₀ : Measure (Phase(1))).fst ∧
      IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam ∧
      measureVariance (lam t : Measure (Phase(1))).fst <
        measureVariance (lam₀ : Measure (Phase(1))).fst * exp (-2 * b * (t - t₀)) *
          (1 - inexactEnvelopeBPlus ν b kd t₀ t) ^ 2 := by
  let P : Euc(1) → Euc(1) → ℝ := fun _ _ ↦ 1
  let kd : ℝ → ℝ := fun _ ↦ 1
  let ko : ℝ → ℝ := fun _ ↦ 0
  let v : ℝ → Fin 2 → Euc(1) := fun t i ↦ (2 * exp (-t) - 1) • twoPointZeroMean i
  let lam₀ : ProbabilityMeasure (Phase(1)) :=
    empiricalJointMeasure twoPointZeroMean twoPointZeroMean
  let lam : ℝ → ProbabilityMeasure (Phase(1)) :=
    fun t ↦ empiricalJointMeasure (v t) twoPointZeroMean
  have hv_cont : Continuous v := continuous_pi fun i ↦
    ((continuous_const.mul (Real.continuous_exp.comp continuous_id.neg)).sub
      continuous_const).smul continuous_const
  have hv0 : v 0 = twoPointZeroMean := by ext i j; simp [v]; norm_num
  have hvf_eq : ∀ r (p : Phase(1)),
      meanFieldInexactJointVF P 1 kd ko lam lam₀ r p = (-p.1 - p.2, 0) := by
    intro r p
    have hnd : nonlocalDrift P (lam r : Measure (Phase(1))).fst p.1 = -p.1 := by
      dsimp only [lam, P, v]
      rw [fst_empiricalJointMeasure, nonlocalDrift_const_one_smul_twoPointZeroMean]
    have hm1 : firstMoment (lam₀ : Measure (Phase(1))).snd = 0 := by
      dsimp only [lam₀]
      rw [snd_empiricalJointMeasure, ← firstMoment_empiricalMeasure_smul_twoPointZeroMean 1]
      congr 1
      ext i j
      simp
    simp only [meanFieldInexactJointVF_apply, meanFieldCtrlTerm_apply, hnd, hm1,
      zero_smul, kd, ko, div_one, one_smul, add_zero]
    ext j <;> simp [sub_eq_add_neg]
  have hV_meas : Measurable (Function.uncurry (meanFieldInexactJointVF P 1 kd ko lam lam₀)) := by
    rw [show Function.uncurry (meanFieldInexactJointVF P 1 kd ko lam lam₀) =
        fun q : ℝ × Phase(1) ↦ (-q.2.1 - q.2.2, (0 : Euc(1))) from
      funext fun q ↦ hvf_eq q.1 q.2]
    have h1 : Continuous (fun q : ℝ × Phase(1) ↦ -q.2.1 - q.2.2) :=
      (continuous_fst.comp continuous_snd).neg.sub (continuous_snd.comp continuous_snd)
    have h2 : Continuous (fun _ : ℝ × Phase(1) ↦ (0 : Euc(1))) := continuous_const
    exact (h1.prodMk h2).measurable
  have hV_bound : ∀ R : ℝ, ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ p ∈ Metric.closedBall (0 : Phase(1)) R,
        ‖meanFieldInexactJointVF P 1 kd ko lam lam₀ r p‖ ≤ C := fun R ↦ by
    refine ⟨2 * max R 0, fun r _ p hp ↦ ?_⟩
    have hp1 : ‖p.1‖ ≤ max R 0 :=
      (norm_fst_le p).trans ((mem_closedBall_zero_iff.mp hp).trans (le_max_left R 0))
    have hp2 : ‖p.2‖ ≤ max R 0 :=
      (norm_snd_le p).trans ((mem_closedBall_zero_iff.mp hp).trans (le_max_left R 0))
    rw [hvf_eq, Prod.norm_def, norm_zero, max_le_iff]
    refine ⟨?_, by positivity⟩
    calc
      ‖-p.1 - p.2‖ ≤ ‖-p.1‖ + ‖p.2‖ := norm_sub_le _ _
      _ = ‖p.1‖ + ‖p.2‖ := by rw [norm_neg]
      _ ≤ max R 0 + max R 0 := by linarith
      _ = 2 * max R 0 := by ring
  have hce := isContinuityEquation_empiricalJoint_curves zero_le_one
    hv_cont continuous_const hV_meas hV_bound fun i r _ ↦ by
      rw [hvf_eq]
      have hd_e1 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-r)) r := by
        refine ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg).congr_deriv ?_
        ring
      have hd_v : HasDerivAt (fun s ↦ v s i) (-v r i - twoPointZeroMean i) r := by
        refine (((hd_e1.const_mul 2).sub_const 1).smul_const (twoPointZeroMean i)).congr_deriv ?_
        dsimp only [v]
        ext j
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      exact hd_v.prodMk (hasDerivAt_const r (twoPointZeroMean i))
  obtain ⟨R, hsupp⟩ := exists_isSupportedInBall_curves zero_le_one hv_cont continuous_const
  have hsol : IsMeanFieldInexactSol P 1 kd ko 0 1 lam₀ lam :=
    isMeanFieldInexactSol_iff.mpr
      ⟨(continuous_empiricalJointMeasure_curves hv_cont continuous_const).continuousOn, ⟨R, hsupp⟩,
        by dsimp only [lam, lam₀]; rw [hv0], hce⟩
  let t : ℝ := Real.log 2
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.log_nonneg (by norm_num),
      by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  have hexp_t : exp t = 2 := Real.exp_log (by norm_num)
  have hexp_neg_t : exp (-t) = 1 / 2 := by rw [Real.exp_neg, hexp_t]; norm_num
  have hcoeff_zero : 2 * exp (-t) - 1 = 0 := by rw [hexp_neg_t]; norm_num
  have hvar_t : measureVariance (lam t : Measure (Phase(1))).fst = 0 := by
    dsimp only [lam, v]
    rw [fst_empiricalJointMeasure, measureVariance_empiricalMeasure_smul_twoPointZeroMean,
      hcoeff_zero]
    norm_num
  have hBPlus : inexactEnvelopeBPlus 1 2 kd 0 t = 3 / 2 := by
    rw [inexactEnvelopeBPlus_apply]
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) t, kd s * exp (2 * (s - 0)) = exp (2 * s) := fun s _ ↦ by
      dsimp only [kd]
      simp
    rw [inv_one, one_mul, intervalIntegral.integral_congr hcongr]
    have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * exp (2 * r)) (exp (2 * s)) s :=
      fun s ↦ by
        have hd :=
          ((Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).const_mul
            (1 / 2 : ℝ)
        refine hd.congr_deriv ?_
        ring
    have hint_c : Continuous (fun s : ℝ ↦ exp (2 * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      (hint_c.intervalIntegrable 0 t)]
    rw [show 2 * t = t + t by ring, Real.exp_add, hexp_t]
    norm_num
  have hvar0 : measureVariance (lam₀ : Measure (Phase(1))).fst = 1 := by
    dsimp only [lam₀]
    rw [fst_empiricalJointMeasure, measureVariance_twoPointZeroMean]
  refine ⟨P, 1, 0, 2, 0, 1, t, kd, ko, lam₀, lam, continuous_const, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, zero_lt_one, le_rfl, ht_mem,
    continuousOn_const, continuousOn_const, fun _ _ ↦ by norm_num,
    by simp [lam₀], hsol, ?_⟩
  rw [hvar_t, hvar0, hBPlus, show (1 - 3 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  positivity

end ErrataDisproofs

end Papers.arxiv_2101_01970
