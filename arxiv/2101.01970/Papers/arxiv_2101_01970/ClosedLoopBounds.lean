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

public import Papers.arxiv_2101_01970.VarianceBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Inexact Open-Loop, Closed-Loop, and Kinetic Second-Order Variance Bounds

Formalizes Remark 3.3, Lemma 3.4, Proposition 3.5, and the Section 5.2 kinetic second-order
velocity moment and variance estimates of Giacomo Albi, Michael Herty, Dante Kalise, and Chiara
Segala, *Moment-Driven Predictive Control of Mean-Field Collective Dynamics* (`arXiv:2101.01970v2`),
under standard Lean axioms:

1. **Inexact open-loop moment and variance bounds (Remark 3.3)**:
   `firstMoment_fst_inexact_eq`, `firstMoment_fst_inexact_eq_of_eq`,
   `hasDerivAt_firstMoment_fst_inexact`, `hasDerivAt_measureVariance_fst_inexact`, and repaired
   `measureVariance_fst_inexact_bounds`.
2. **Closed-loop moment and variance bounds (Lemma 3.4 & Proposition 3.5)**:
   `hasDerivAt_firstMoment_closedLoop`, `hasDerivAt_measureVariance_closedLoop`, and
   `measureVariance_closedLoop_bounds`.
3. **Second-order kinetic velocity-marginal moment and variance bounds (Section 5.2)**:
   `hasDerivAt_firstMoment_snd_kinetic_constCtrl`, `firstMoment_snd_kinetic_constCtrl_eq`,
   `hasDerivAt_firstMoment_snd_kinetic_riccati`, `hasDerivAt_measureVariance_snd_kinetic_riccati`,
   and `measureVariance_snd_kinetic_riccati_bounds`.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Remark 3.3 (`\eqref{diff_m1}`, `\eqref{eq:ave_0}`, `\eqref{sigma_0}`, `\eqref{ul_bounds_0}`,
    lines 508–531): inexact open-loop first moment and bilateral variance bounds (`β ≡ 1`).
  * Lemma 3.4 (`\label{sigma_CL}`, lines 541–547) & Proposition 3.5 (`\label{lemma_sigmag*}`,
    lines 557–575): closed-loop first moment, variance ODE, and `closedLoopFactorC` bounds.
  * Section 5.2 (`\eqref{eq:MF_CS}`, lines 810–815): kinetic velocity moment and variance bounds.

## Formalization notes
* `\eqref{ul_bounds_0}` (`AHKS21.tex:523–527`): omits the `max 0` truncation on `(1 - B⁺)` in the
  lower variance bound (`\eqref{ul_bounds_0}` itself integrates from `0` to `t`, while the `t - t₀`
  upper integration limit discrepancy appears in `\eqref{B}` at lines 422–423 and
  `\eqref{eq:chk_bound_0}` at line 646); repaired via `max 0` in
  `measureVariance_fst_inexact_bounds`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2101_01970

section InexactOpenLoopBounds

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private lemma secondMoment_fst_eq_integral {d : ℕ} (lam : Measure (Phase(d))) :
    secondMoment lam.fst = ∫ p, ‖p.1‖ ^ 2 ∂lam := by
  rw [secondMoment_def, Measure.fst]
  have hc : Continuous (fun v : Euc(d) ↦ ‖v‖ ^ 2) := continuous_norm.pow 2
  exact integral_map (μ := lam) (measurable_fst (α := Euc(d)) (β := Euc(d))).aemeasurable
    hc.aestronglyMeasurable

private lemma integral_inexactNonlinearVF_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam) {R : ℝ}
    (hsupp : ∀ r ∈ Set.Icc t₀ T, IsSupportedInBall (lam r : Measure (Phase(d))) R)
    {r : ℝ} (hr : r ∈ Set.Icc t₀ T) :
    (∫ v, meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r v
        ∂(lam r : Measure (Phase(d))).fst) =
      -((kd r + ko r) / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd := by
  have hi_nd : Integrable (nonlocalDrift P (lam r : Measure (Phase(d))).fst)
      (lam r : Measure (Phase(d))).fst :=
    integrable_nonlocalDrift hPm hPb (hsupp r hr).fst
  have hi_cf : Integrable (fun v ↦ (kd r / ν) • condFirstMoment (lam r : Measure (Phase(d))) v)
      (lam r : Measure (Phase(d))).fst :=
    (integrable_condFirstMoment (hsupp r hr)).smul (kd r / ν)
  have hi_c : Integrable (fun _ : Euc(d) ↦ (ko r / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd)
      (lam r : Measure (Phase(d))).fst := integrable_const _
  have hi_bc : Integrable (fun v ↦ (kd r / ν) • condFirstMoment (lam r : Measure (Phase(d))) v +
      (ko r / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd)
      (lam r : Measure (Phase(d))).fst := hi_cf.add hi_c
  have hsplit : ∀ v : Euc(d), meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r v =
      nonlocalDrift P (lam r : Measure (Phase(d))).fst v -
        ((kd r / ν) • condFirstMoment (lam r : Measure (Phase(d))) v +
          (ko r / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd) := fun v ↦ by
    simp only [meanFieldInexactNonlinearVF_apply, meanFieldCtrlTerm_apply, sub_eq_add_neg]
  simp_rw [hsplit]
  rw [integral_sub hi_nd hi_bc, integral_nonlocalDrift_eq_zero hPm hPsymm hPb (hsupp r hr).fst,
    zero_sub, integral_add hi_cf hi_c, MeasureTheory.integral_smul,
    integral_condFirstMoment_eq_firstMoment_snd (hsupp r hr), h.snd_eq hr,
    MeasureTheory.integral_const, probReal_univ, one_smul]
  ext j; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Exact first-moment affine evolution `\eqref{eq:ave_0}` for the nonlinear marginal
`g(t) = (lam t).fst` along any `IsMeanFieldInexactSol` on `Set.Icc t₀ T`. -/
theorem firstMoment_fst_inexact_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (lam t : Measure (Phase(d))).fst =
      firstMoment (lam₀ : Measure (Phase(d))).fst -
        (ν⁻¹ * ∫ s in t₀..t, (kd s + ko s)) • firstMoment (lam₀ : Measure (Phase(d))).snd := by
  obtain ⟨_, ⟨R, hsupp⟩, hinit, _⟩ := isMeanFieldInexactSol_iff.mp h
  have ht₀ : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsupp₀ : IsSupportedInBall (lam₀ : Measure (Phase(d))).fst R := hinit ▸ (hsupp t₀ ht₀).fst
  ext j
  let pj : Euc(d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hweak := h.fst_weak_eq hPm hPb pj.contDiff ht₀ ht
  have hl_t : (∫ v, pj v ∂(lam t : Measure (Phase(d))).fst) =
      firstMoment (lam t : Measure (Phase(d))).fst j :=
    (firstMoment_eval (hsupp t ht).fst.integrable_id j).symm
  have hl_0 : (∫ v, pj v ∂(lam t₀ : Measure (Phase(d))).fst) =
      firstMoment (lam₀ : Measure (Phase(d))).fst j := by
    rw [hinit]; exact (firstMoment_eval hsupp₀.integrable_id j).symm
  have hint : ∫ r in t₀..t, ∫ v, fderiv ℝ pj v (meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r v)
      ∂(lam r : Measure (Phase(d))).fst =
      -(ν⁻¹ * ∫ s in t₀..t, (kd s + ko s)) *
        firstMoment (lam₀ : Measure (Phase(d))).snd j := by
    have hcongr : ∀ r ∈ Set.uIcc t₀ t,
        (∫ v, fderiv ℝ pj v (meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r v)
          ∂(lam r : Measure (Phase(d))).fst) =
          -((kd r + ko r) / ν) * firstMoment (lam₀ : Measure (Phase(d))).snd j := fun r hr ↦ by
      have hrcc := (uIcc_subset_Icc ht₀ ht) hr
      have hi_nd := integrable_nonlocalDrift hPm hPb (hsupp r hrcc).fst
      have hi_cf := (integrable_condFirstMoment (hsupp r hrcc)).smul (kd r / ν)
      have hi_c : Integrable
          (fun _ : Euc(d) ↦ (ko r / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd)
          (lam r : Measure (Phase(d))).fst := integrable_const _
      have hi_bc : Integrable (fun v ↦ (kd r / ν) • condFirstMoment (lam r : Measure (Phase(d))) v +
          (ko r / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd)
          (lam r : Measure (Phase(d))).fst := hi_cf.add hi_c
      have hi_vf : Integrable (meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r)
          (lam r : Measure (Phase(d))).fst := by
        have hsplit : meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r = fun v ↦
            nonlocalDrift P (lam r : Measure (Phase(d))).fst v -
              ((kd r / ν) • condFirstMoment (lam r : Measure (Phase(d))) v +
                (ko r / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd) := funext fun v ↦ by
          simp only [meanFieldInexactNonlinearVF_apply, meanFieldCtrlTerm_apply, sub_eq_add_neg]
        rw [hsplit]
        exact hi_nd.sub hi_bc
      have hcomm := pj.integral_comp_comm hi_vf
      simp_rw [pj.fderiv]
      change (∫ v, pj (meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r v)
          ∂(lam r : Measure (Phase(d))).fst) = _
      rw [hcomm, integral_inexactNonlinearVF_eq hPm hPsymm hPb h hsupp hrcc]
      simp only [pj, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const]
    have hneg_div : ∫ s in t₀..t, -((kd s + ko s) / ν) =
        -(ν⁻¹ * ∫ s in t₀..t, (kd s + ko s)) := by
      have hrew : ∀ s, -((kd s + ko s) / ν) = (-ν⁻¹) * (kd s + ko s) := fun s ↦ by ring
      simp_rw [hrew, intervalIntegral.integral_const_mul]; ring
    rw [hneg_div]
  rw [hl_t, hl_0, hint] at hweak
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith

/-- Aligned first-moment affine formula `\eqref{eq:ave_0}` when
`firstMoment lam₀.fst = firstMoment lam₀.snd`. -/
theorem firstMoment_fst_inexact_eq_of_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    (hm₀ : firstMoment (lam₀ : Measure (Phase(d))).fst =
      firstMoment (lam₀ : Measure (Phase(d))).snd)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (lam t : Measure (Phase(d))).fst =
      (1 - ν⁻¹ * ∫ s in t₀..t, (kd s + ko s)) • firstMoment (lam₀ : Measure (Phase(d))).fst := by
  rw [firstMoment_fst_inexact_eq hPm hPsymm hPb h ht, ← hm₀, sub_smul, one_smul]

/-- First-moment ODE `\eqref{diff_m1}` for the nonlinear marginal `g(t) = (lam t).fst` along any
`IsMeanFieldInexactSol`. -/
theorem hasDerivAt_firstMoment_fst_inexact {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ firstMoment (lam r : Measure (Phase(d))).fst)
      (-((kd t + ko t) / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd) t := by
  have hsub_ii : IntervalIntegrable (fun s ↦ kd s + ko s) volume t₀ t :=
    ((hkd.add hko).mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hm : StronglyMeasurableAtFilter (fun s ↦ kd s + ko s) (𝓝 t) volume :=
    ⟨Set.Ioo t₀ T, isOpen_Ioo.mem_nhds ht,
      ((hkd.add hko).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hca : ContinuousAt (fun s ↦ kd s + ko s) t :=
    (hkd.add hko).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hftc := (((intervalIntegral.integral_hasDerivAt_right hsub_ii hm hca).const_mul
    ν⁻¹).smul_const (firstMoment (lam₀ : Measure (Phase(d))).snd)).const_sub
    (firstMoment (lam₀ : Measure (Phase(d))).fst)
  refine (hftc.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← neg_smul]; congr 1; ring
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact firstMoment_fst_inexact_eq hPm hPsymm hPb h hr

/-- Variance ODE `\eqref{sigma_0}` for the nonlinear marginal `g(t) = (lam t).fst` along any
`IsMeanFieldInexactSol`. -/
theorem hasDerivAt_measureVariance_fst_inexact {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ measureVariance (lam r : Measure (Phase(d))).fst)
      ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam t : Measure (Phase(d))).fst
            ∂(lam t : Measure (Phase(d))).fst) -
        2 * (kd t / ν) * jointCorrelation (lam t : Measure (Phase(d))) *
          sqrt (measureVariance (lam₀ : Measure (Phase(d))).snd *
            measureVariance (lam t : Measure (Phase(d))).fst)) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isMeanFieldInexactSol_iff.mp h
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hfd_eq : ∀ r ∈ Set.Icc t₀ T,
      (∫ p : Phase(d), fderiv ℝ (fun q : Phase(d) ↦ ‖q.1‖ ^ 2) p
          (meanFieldInexactJointVF P ν kd ko lam lam₀ r p) ∂(lam r : Measure (Phase(d)))) =
        (-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam r : Measure (Phase(d))).fst
            ∂(lam r : Measure (Phase(d))).fst) -
          2 * (kd r / ν) * (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam r : Measure (Phase(d)))) -
          2 * (ko r / ν) * inner ℝ (firstMoment (lam r : Measure (Phase(d))).fst)
            (firstMoment (lam₀ : Measure (Phase(d))).snd) := by
    intro r hr; let μ := (lam r : Measure (Phase(d)))
    have hsplit : ∀ p : Phase(d),
        fderiv ℝ (fun q : Phase(d) ↦ ‖q.1‖ ^ 2) p
            (meanFieldInexactJointVF P ν kd ko lam lam₀ r p) =
          2 * inner ℝ p.1 (nonlocalDrift P μ.fst p.1) +
            2 * inner ℝ p.1 (meanFieldCtrlTerm ν (kd r) (ko r)
              (lam₀ : Measure (Phase(d))).snd p.2) := fun p ↦ by
      rw [fderiv_norm_sq_fst_apply, meanFieldInexactJointVF_apply, inner_add_right]; ring
    have hi_nd := (integrable_inner_nonlocalDrift_fst hPm hPb (hsupp r hr)).const_mul 2
    have hi_ctrl : Integrable (fun p : Phase(d) ↦
        2 * inner ℝ p.1 (meanFieldCtrlTerm ν (kd r) (ko r)
          (lam₀ : Measure (Phase(d))).snd p.2)) μ := by
      simp only [meanFieldCtrlTerm_apply]
      exact ((hsupp r hr).integrable_of_continuous
        (continuous_fst.inner ((((continuous_snd (X := Euc(d)) (Y := Euc(d))).const_smul
          (kd r / ν)).add continuous_const).neg))).const_mul 2
    simp_rw [hsplit]
    rw [integral_add hi_nd hi_ctrl, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      integral_inner_nonlocalDrift_fst_eq hPm hPsymm hPb (hsupp r hr),
      integral_fst_meanFieldCtrlTerm (hsupp r hr) ν (kd r) (ko r)
        (lam₀ : Measure (Phase(d))).snd]; ring
  have hcontAt : ContinuousAt (fun r ↦ ∫ p : Phase(d), fderiv ℝ (fun q : Phase(d) ↦ ‖q.1‖ ^ 2) p
      (meanFieldInexactJointVF P ν kd ko lam lam₀ r p) ∂(lam r : Measure (Phase(d)))) t := by
    have h_inner_cont : ContinuousOn
        (fun r ↦ ∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam r : Measure (Phase(d)))) (Set.Icc t₀ T) :=
      continuousOn_integral_of_isSupportedInBall hcont hsupp
        (continuous_fst.inner continuous_snd).continuousOn
    have h_m1_inner : ContinuousOn
        (fun r ↦ inner ℝ (firstMoment (lam r : Measure (Phase(d))).fst)
          (firstMoment (lam₀ : Measure (Phase(d))).snd)) (Set.Icc t₀ T) :=
      (continuousOn_firstMoment_fst hcont hsupp).inner continuousOn_const
    have hrhs : ContinuousOn (fun r ↦
        (-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam r : Measure (Phase(d))).fst
            ∂(lam r : Measure (Phase(d))).fst) -
          2 * (kd r / ν) * (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam r : Measure (Phase(d)))) -
          2 * (ko r / ν) * inner ℝ (firstMoment (lam r : Measure (Phase(d))).fst)
            (firstMoment (lam₀ : Measure (Phase(d))).snd)) (Set.Icc t₀ T) :=
      ((continuousOn_doubleIntegral_fst_kernel hcont hsupp hPc).neg.sub
        ((continuousOn_const.mul (hkd.div_const ν)).mul h_inner_cont)).sub
        ((continuousOn_const.mul (hko.div_const ν)).mul h_m1_inner)
    exact (hrhs.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ (hfd_eq r hr).symm)
  have hm2 : HasDerivAt (fun r ↦ secondMoment (lam r : Measure (Phase(d))).fst)
      ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam t : Measure (Phase(d))).fst
            ∂(lam t : Measure (Phase(d))).fst) -
        2 * (kd t / ν) * (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam t : Measure (Phase(d)))) -
        2 * (ko t / ν) * inner ℝ (firstMoment (lam t : Measure (Phase(d))).fst)
          (firstMoment (lam₀ : Measure (Phase(d))).snd)) t := by
    simp_rw [secondMoment_fst_eq_integral]
    rw [← hfd_eq t (Ioo_subset_Icc_self ht)]
    exact hasDerivAt_integral_of_isContinuityEquation hce hcont hsupp
      ((contDiff_norm_sq ℝ).comp contDiff_fst) ht hcontAt
  have hm1 := (hasDerivAt_firstMoment_fst_inexact hPm hPsymm hPb h hkd hko ht).norm_sq
  have hvar : HasDerivAt (fun r ↦ measureVariance (lam r : Measure (Phase(d))).fst)
      (((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam t : Measure (Phase(d))).fst
            ∂(lam t : Measure (Phase(d))).fst) -
        2 * (kd t / ν) * (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam t : Measure (Phase(d)))) -
        2 * (ko t / ν) * inner ℝ (firstMoment (lam t : Measure (Phase(d))).fst)
          (firstMoment (lam₀ : Measure (Phase(d))).snd)) -
        2 * inner ℝ (firstMoment (lam t : Measure (Phase(d))).fst)
          (-((kd t + ko t) / ν) • firstMoment (lam₀ : Measure (Phase(d))).snd)) t := by
    simp_rw [measureVariance_def]; exact hm2.sub hm1
  refine hvar.congr_deriv ?_
  have hcov := jointCovariance_eq_jointCorrelation_mul_sqrt (hsupp t (Ioo_subset_Icc_self ht))
  rw [jointCovariance_def, h.snd_eq (Ioo_subset_Icc_self ht)] at hcov
  have hid : (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam t : Measure (Phase(d)))) =
      jointCorrelation (lam t : Measure (Phase(d))) *
        sqrt (measureVariance (lam₀ : Measure (Phase(d))).snd *
          measureVariance (lam t : Measure (Phase(d))).fst) +
      inner ℝ (firstMoment (lam t : Measure (Phase(d))).fst)
        (firstMoment (lam₀ : Measure (Phase(d))).snd) := by
    linarith
  rw [hid, inner_smul_right]; ring

/-- Repaired Remark 3.3 (`\eqref{ul_bounds_0}`): bilateral variance bounds for the nonlinear
marginal `g(t) = (lam t).fst` along `IsMeanFieldInexactSol` (`β ≡ 1`, with repaired integral upper
limit `t` and `max 0` in the lower-bound square). -/
theorem measureVariance_fst_inexact_bounds {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} (hν : 0 < ν) {kd ko : ℝ → ℝ}
    {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    (hkd_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ kd t)
    (hvar₀ : measureVariance (lam₀ : Measure (Phase(d))).snd =
      measureVariance (lam₀ : Measure (Phase(d))).fst)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    measureVariance (lam₀ : Measure (Phase(d))).fst * exp (-2 * b * (t - t₀)) *
        (max 0 (1 - inexactEnvelopeBPlus ν b kd t₀ t)) ^ 2 ≤
      measureVariance (lam t : Measure (Phase(d))).fst ∧
    measureVariance (lam t : Measure (Phase(d))).fst ≤
      measureVariance (lam₀ : Measure (Phase(d))).fst * exp (2 * a * (t - t₀)) *
        (1 + inexactEnvelopeBMinus ν a kd t₀ t) ^ 2 := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isMeanFieldInexactSol_iff.mp h
  have hbounds := measureVariance_petrovitsch_bounds hPc.measurable hPb hν hkd hkd_nn hsupp
    (β := fun _ ↦ 1) (vref := fun _ ↦ measureVariance (lam₀ : Measure (Phase(d))).snd)
    continuousOn_const (fun _ _ ↦ zero_le_one)
    (continuousOn_measureVariance_fst hcont hsupp)
    (fun r hr ↦ hasDerivAt_measureVariance_fst_inexact hPc hPsymm hPb h hkd hko hr)
    (fun r _ ↦ by
      rw [hvar₀, hinit, mul_one,
        Real.sqrt_mul (measureVariance_nonneg (hinit ▸ (hsupp t₀ ⟨le_rfl, ht.1.trans ht.2⟩).fst))])
    ht
  simpa only [hinit, one_mul, inexactEnvelopeBPlus_apply, inexactEnvelopeBMinus_apply] using hbounds

end InexactOpenLoopBounds

section ClosedLoopMomentBounds

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)

private lemma gronwall_closedLoopFactorC_bounds {a b ν t₀ T : ℝ} {y y' kd : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Icc t₀ T)) (hkd : ContinuousOn kd (Set.Icc t₀ T))
    (hy : ∀ r ∈ Set.Ioo t₀ T, HasDerivAt y (y' r) r)
    (hlow : ∀ r ∈ Set.Ioo t₀ T, -2 * (b + kd r / ν) * y r ≤ y' r)
    (hup : ∀ r ∈ Set.Ioo t₀ T, y' r ≤ 2 * (a - kd r / ν) * y r)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    y t₀ * exp (-2 * b * (t - t₀)) * closedLoopFactorC ν kd t₀ t ≤ y t ∧
      y t ≤ y t₀ * exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t := by
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
  have hsub_oo : Set.Ioo t₀ t ⊆ Set.Ioo t₀ T := Set.Ioo_subset_Ioo_right ht.2
  have hsub_u : Set.uIcc t₀ t ⊆ Set.Icc t₀ T := by rw [uIcc_of_le ht.1]; exact hsub
  have hk_low_cont : ContinuousOn (fun r ↦ 2 * (b + kd r / ν)) (Set.Icc t₀ T) :=
    (continuousOn_const (c := (2 : ℝ))).mul (continuousOn_const.add (hkd.div_const ν))
  have hk_up_cont : ContinuousOn (fun r ↦ 2 * (a - kd r / ν)) (Set.Icc t₀ T) :=
    (continuousOn_const (c := (2 : ℝ))).mul (continuousOn_const.sub (hkd.div_const ν))
  have h_le : y t₀ * exp (-(∫ s in t₀..t, 2 * (b + kd s / ν))) ≤ y t :=
    TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 (hy_cont.mono hsub)
      (hk_low_cont.mono (Set.Ioo_subset_Icc_self.trans hsub))
      ((hk_low_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
      (fun r hr ↦ hy r (hsub_oo hr))
      (fun r hr ↦ by linarith [hlow r (hsub_oo hr)])
  have h_ge : y t ≤ y t₀ * exp (∫ s in t₀..t, 2 * (a - kd s / ν)) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 (hy_cont.mono hsub)
      (hk_up_cont.mono (Set.Ioo_subset_Icc_self.trans hsub))
      ((hk_up_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
      (fun r hr ↦ hy r (hsub_oo hr))
      (fun r hr ↦ hup r (hsub_oo hr))
  have hint_kd : IntervalIntegrable kd volume t₀ t :=
    (hkd.mono hsub).intervalIntegrable_of_Icc ht.1
  have hexp_low : exp (-(∫ s in t₀..t, 2 * (b + kd s / ν))) =
      exp (-2 * b * (t - t₀)) * closedLoopFactorC ν kd t₀ t := by
    have hrew : ∀ s, 2 * (b + kd s / ν) = (2 * b) + (2 / ν) * kd s := fun s ↦ by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_kd.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      closedLoopFactorC_apply, ← exp_add]
    congr 1; ring
  have hexp_up : exp (∫ s in t₀..t, 2 * (a - kd s / ν)) =
      exp (2 * a * (t - t₀)) * closedLoopFactorC ν kd t₀ t := by
    have hrew : ∀ s, 2 * (a - kd s / ν) = (2 * a) + (-(2 / ν)) * kd s := fun s ↦ by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_kd.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      closedLoopFactorC_apply, ← exp_add]
    congr 1; ring
  rw [hexp_low, ← mul_assoc] at h_le
  rw [hexp_up, ← mul_assoc] at h_ge
  exact ⟨h_le, h_ge⟩

private lemma integral_closedLoopVF_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {g : ℝ → ProbabilityMeasure (Euc(d))}
    {R : ℝ} (hsupp : ∀ r ∈ Set.Icc t₀ T, IsSupportedInBall (g r : Measure (Euc(d))) R)
    {r : ℝ} (hr : r ∈ Set.Icc t₀ T) :
    (∫ v, meanFieldClosedLoopVF P ν kd ko g r v ∂(g r : Measure (Euc(d)))) =
      -((kd r + ko r) / ν) • firstMoment (g r : Measure (Euc(d))) := by
  have hi_nd := integrable_nonlocalDrift hPm hPb (hsupp r hr)
  have hi_v : Integrable (fun v : Euc(d) ↦ (kd r / ν) • v) (g r : Measure (Euc(d))) :=
    (hsupp r hr).integrable_id.smul (kd r / ν)
  have hi_c : Integrable (fun _ : Euc(d) ↦ (ko r / ν) • firstMoment (g r : Measure (Euc(d))))
      (g r : Measure (Euc(d))) := integrable_const _
  have hi_vc : Integrable (fun v : Euc(d) ↦ (kd r / ν) • v +
      (ko r / ν) • firstMoment (g r : Measure (Euc(d)))) (g r : Measure (Euc(d))) :=
    hi_v.add hi_c
  have hsplit : ∀ v : Euc(d), meanFieldClosedLoopVF P ν kd ko g r v =
      nonlocalDrift P (g r : Measure (Euc(d))) v -
        ((kd r / ν) • v + (ko r / ν) • firstMoment (g r : Measure (Euc(d)))) := fun v ↦ by
    simp only [meanFieldClosedLoopVF_apply, meanFieldCtrlTerm_apply, sub_eq_add_neg]
  simp_rw [hsplit]
  rw [integral_sub hi_nd hi_vc, integral_nonlocalDrift_eq_zero hPm hPsymm hPb (hsupp r hr),
    zero_sub, integral_add hi_v hi_c, MeasureTheory.integral_smul, ← firstMoment_def,
    MeasureTheory.integral_const, probReal_univ, one_smul]
  ext j; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- First-moment ODE `\eqref{eq:mf_linear_average}` along any `IsMeanFieldClosedLoopSol`
(Lemma 3.4). -/
theorem hasDerivAt_firstMoment_closedLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {g₀ : ProbabilityMeasure (Euc(d))} {g : ℝ → ProbabilityMeasure (Euc(d))}
    (h : IsMeanFieldClosedLoopSol P ν kd ko t₀ T g₀ g)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ firstMoment (g r : Measure (Euc(d))))
      (-((kd t + ko t) / ν) • firstMoment (g t : Measure (Euc(d)))) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isMeanFieldClosedLoopSol_iff.mp h
  have hrhs_cont : ContinuousOn
      (fun r ↦ -((kd r + ko r) / ν) • firstMoment (g r : Measure (Euc(d)))) (Set.Icc t₀ T) :=
    ((hkd.add hko).div_const ν).neg.smul (continuousOn_firstMoment hcont hsupp)
  have hcontAt : ContinuousAt
      (fun r ↦ ∫ v, meanFieldClosedLoopVF P ν kd ko g r v ∂(g r : Measure (Euc(d)))) t :=
    (hrhs_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦
        (integral_closedLoopVF_eq hPm hPsymm hPb hsupp hr).symm)
  simpa only [integral_closedLoopVF_eq hPm hPsymm hPb hsupp (Ioo_subset_Icc_self ht)] using
    hasDerivAt_firstMoment_of_isContinuityEquation hce hcont hsupp ht hcontAt

/-- Variance ODE `\eqref{sigma_CL}` along any `IsMeanFieldClosedLoopSol` (Lemma 3.4). -/
theorem hasDerivAt_measureVariance_closedLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {g₀ : ProbabilityMeasure (Euc(d))} {g : ℝ → ProbabilityMeasure (Euc(d))}
    (h : IsMeanFieldClosedLoopSol P ν kd ko t₀ T g₀ g)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ measureVariance (g r : Measure (Euc(d))))
      ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(g t : Measure (Euc(d))) ∂(g t : Measure (Euc(d)))) -
        2 * (kd t / ν) * measureVariance (g t : Measure (Euc(d)))) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isMeanFieldClosedLoopSol_iff.mp h
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hinner_eq : ∀ r ∈ Set.Icc t₀ T,
      (∫ v, inner ℝ v (meanFieldClosedLoopVF P ν kd ko g r v) ∂(g r : Measure (Euc(d)))) =
        (-(1 / 2 : ℝ)) * ∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(g r : Measure (Euc(d)))
            ∂(g r : Measure (Euc(d))) -
          (kd r / ν) * secondMoment (g r : Measure (Euc(d))) -
          (ko r / ν) * ‖firstMoment (g r : Measure (Euc(d)))‖ ^ 2 := by
    intro r hr
    have hnd := integrable_nonlocalDrift hPm hPb (hsupp r hr)
    have hae : AEStronglyMeasurable
        (fun v : Euc(d) ↦ inner ℝ v (nonlocalDrift P (g r : Measure (Euc(d))) v))
        (g r : Measure (Euc(d))) :=
      continuous_id.aestronglyMeasurable.inner hnd.aestronglyMeasurable
    have hi_nd : Integrable
        (fun v : Euc(d) ↦ inner ℝ v (nonlocalDrift P (g r : Measure (Euc(d))) v))
        (g r : Measure (Euc(d))) := by
      refine (hnd.norm.const_mul (max R 0)).mono' hae ?_
      filter_upwards [(hsupp r hr).ae_norm_le] with v hv
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hv.trans (le_max_left R 0)) (norm_nonneg _))
    have hi_v : Integrable (fun v : Euc(d) ↦ (kd r / ν) * ‖v‖ ^ 2) (g r : Measure (Euc(d))) :=
      (hsupp r hr).integrable_norm_sq.const_mul (kd r / ν)
    have hi_m : Integrable
        (fun v : Euc(d) ↦ (ko r / ν) * inner ℝ v (firstMoment (g r : Measure (Euc(d)))))
        (g r : Measure (Euc(d))) :=
      ((hsupp r hr).integrable_of_continuous (continuous_id.inner continuous_const)).const_mul _
    have hi_vm : Integrable (fun v : Euc(d) ↦ (kd r / ν) * ‖v‖ ^ 2 +
        (ko r / ν) * inner ℝ v (firstMoment (g r : Measure (Euc(d)))))
        (g r : Measure (Euc(d))) := hi_v.add hi_m
    have hsplit : ∀ v : Euc(d), inner ℝ v (meanFieldClosedLoopVF P ν kd ko g r v) =
        inner ℝ v (nonlocalDrift P (g r : Measure (Euc(d))) v) -
          ((kd r / ν) * ‖v‖ ^ 2 +
            (ko r / ν) * inner ℝ v (firstMoment (g r : Measure (Euc(d))))) := fun v ↦ by
      simp only [meanFieldClosedLoopVF_apply, meanFieldCtrlTerm_apply, inner_add_right,
        inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hm1_eq : ∫ v : Euc(d), inner ℝ v (firstMoment (g r : Measure (Euc(d))))
        ∂(g r : Measure (Euc(d))) = ‖firstMoment (g r : Measure (Euc(d)))‖ ^ 2 := by
      have hcomm := (innerSL ℝ (firstMoment (g r : Measure (Euc(d))))).integral_comp_comm
        (hsupp r hr).integrable_id
      simp only [innerSL_apply_apply, id_eq] at hcomm
      rw [integral_congr_ae (Filter.Eventually.of_forall fun v ↦
        real_inner_comm (firstMoment (g r : Measure (Euc(d)))) v), hcomm, ← firstMoment_def,
        real_inner_self_eq_norm_sq]
    have h2nd := two_mul_integral_inner_nonlocalDrift hPm hPsymm hPb (hsupp r hr)
    simp_rw [hsplit]
    rw [integral_sub hi_nd hi_vm, integral_add hi_v hi_m,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← secondMoment_def, hm1_eq]
    linarith
  have hm₁_cont : ContinuousAt
      (fun r ↦ ∫ v, meanFieldClosedLoopVF P ν kd ko g r v ∂(g r : Measure (Euc(d)))) t :=
    (((((hkd.add hko).div_const ν).neg.smul
      (continuousOn_firstMoment hcont hsupp)).continuousAt (Icc_mem_nhds ht.1 ht.2))).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦
        (integral_closedLoopVF_eq hPm hPsymm hPb hsupp hr).symm)
  have hm₂_cont : ContinuousAt (fun r ↦ ∫ v, inner ℝ v (meanFieldClosedLoopVF P ν kd ko g r v)
      ∂(g r : Measure (Euc(d)))) t := by
    have hker_cont : ContinuousOn (fun r ↦ ∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w
        ∂(g r : Measure (Euc(d))) ∂(g r : Measure (Euc(d)))) (Set.Icc t₀ T) :=
      continuousOn_doubleIntegral_of_isSupportedInBall hcont hsupp
        ((((continuous_fst.sub continuous_snd).norm).pow 2).mul hPc)
    have hrhs : ContinuousOn (fun r ↦
        (-(1 / 2 : ℝ)) * ∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(g r : Measure (Euc(d)))
            ∂(g r : Measure (Euc(d))) -
          (kd r / ν) * secondMoment (g r : Measure (Euc(d))) -
          (ko r / ν) * ‖firstMoment (g r : Measure (Euc(d)))‖ ^ 2) (Set.Icc t₀ T) :=
      (((continuousOn_const.mul hker_cont).sub ((hkd.div_const ν).mul
        (continuousOn_secondMoment hcont hsupp))).sub ((hko.div_const ν).mul
        (((continuousOn_firstMoment hcont hsupp).norm).pow 2)))
    exact (hrhs.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ (hinner_eq r hr).symm)
  have hvar := hasDerivAt_measureVariance_of_isContinuityEquation hce hcont hsupp ht
    hm₁_cont hm₂_cont
  refine hvar.congr_deriv ?_
  have htcc := Ioo_subset_Icc_self ht
  rw [hinner_eq t htcc, integral_closedLoopVF_eq hPm hPsymm hPb hsupp htcc, inner_smul_right,
    real_inner_self_eq_norm_sq, measureVariance_def]
  ring

/-- Proposition 3.5 (`\label{lemma_sigmag*}`): bilateral variance bounds for the nonlinear
closed-loop density `g(t)` via `closedLoopFactorC`. -/
theorem measureVariance_closedLoop_bounds {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {g₀ : ProbabilityMeasure (Euc(d))} {g : ℝ → ProbabilityMeasure (Euc(d))}
    (h : IsMeanFieldClosedLoopSol P ν kd ko t₀ T g₀ g)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    measureVariance (g₀ : Measure (Euc(d))) * exp (-2 * b * (t - t₀)) *
        closedLoopFactorC ν kd t₀ t ≤
      measureVariance (g t : Measure (Euc(d))) ∧
    measureVariance (g t : Measure (Euc(d))) ≤
      measureVariance (g₀ : Measure (Euc(d))) * exp (2 * a * (t - t₀)) *
        closedLoopFactorC ν kd t₀ t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isMeanFieldClosedLoopSol_iff.mp h
  have hbounds := gronwall_closedLoopFactorC_bounds (a := a) (b := b) (ν := ν)
    (continuousOn_measureVariance hcont hsupp) hkd
    (fun r hr ↦ hasDerivAt_measureVariance_closedLoop hPc hPsymm hPb h hkd hko hr)
    (fun r hr ↦ by
      have hker := neg_integral_integral_norm_sub_sq_mul_mem_Icc hPc.measurable hPb
        (hsupp r (Ioo_subset_Icc_self hr))
      linarith [hker.1])
    (fun r hr ↦ by
      have hker := neg_integral_integral_norm_sub_sq_mul_mem_Icc hPc.measurable hPb
        (hsupp r (Ioo_subset_Icc_self hr))
      linarith [hker.2])
    ht
  simpa only [hinit] using hbounds

end ClosedLoopMomentBounds

section KineticMomentBounds

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private lemma integral_kinetic_constCtrl_vf {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {uc : ℝ → Euc(d)}
    {g : ℝ → ProbabilityMeasure (Phase(d))} {R r : ℝ}
    (hsupp : IsSupportedInBall (g r : Measure (Phase(d))) R) :
    (∫ q : Phase(d), (kineticMeanFieldVF P g (fun s _ ↦ uc s) r q).2
        ∂(g r : Measure (Phase(d)))) = uc r := by
  let μ := (g r : Measure (Phase(d)))
  have hi := integrable_kineticNonlocalDrift hPm hPb hsupp
  simp only [kineticMeanFieldVF_apply]
  rw [integral_add hi (integrable_const (uc r)),
    integral_kineticNonlocalDrift_eq_zero hPm hPsymm hPb hsupp, zero_add,
    MeasureTheory.integral_const, probReal_univ, one_smul]

/-- Velocity first-moment ODE along `IsKineticMeanFieldSol` driven by a continuous
state-independent control `uc : ℝ → Euc(d)` (Section 5.2, `\eqref{eq:MF_CS}`). -/
theorem hasDerivAt_firstMoment_snd_kinetic_constCtrl {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {uc : ℝ → Euc(d)} {t₀ T : ℝ}
    {g₀ : ProbabilityMeasure (Phase(d))} {g : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsKineticMeanFieldSol P (fun r _ ↦ uc r) t₀ T g₀ g)
    (huc : ContinuousOn uc (Set.Icc t₀ T)) {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ firstMoment (g r : Measure (Phase(d))).snd) (uc t) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isKineticMeanFieldSol_iff.mp h
  have hcontAt : ContinuousAt (fun r ↦
      ∫ q : Phase(d), (kineticMeanFieldVF P g (fun s _ ↦ uc s) r q).2
        ∂(g r : Measure (Phase(d)))) t :=
    (huc.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦
        (integral_kinetic_constCtrl_vf hPm hPsymm hPb (hsupp r hr)).symm)
  simpa only [integral_kinetic_constCtrl_vf hPm hPsymm hPb (hsupp t (Ioo_subset_Icc_self ht))] using
    hasDerivAt_firstMoment_snd_of_isContinuityEquation hce hcont hsupp ht hcontAt

/-- Exact integral evolution of the velocity first moment along `IsKineticMeanFieldSol` with
state-independent control `uc`. -/
theorem firstMoment_snd_kinetic_constCtrl_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {uc : ℝ → Euc(d)} {t₀ T : ℝ}
    {g₀ : ProbabilityMeasure (Phase(d))} {g : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsKineticMeanFieldSol P (fun r _ ↦ uc r) t₀ T g₀ g)
    (huc : ContinuousOn uc (Set.Icc t₀ T)) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (g t : Measure (Phase(d))).snd =
      firstMoment (g₀ : Measure (Phase(d))).snd + ∫ s in t₀..t, uc s := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isKineticMeanFieldSol_iff.mp h
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
  have hsub_oo : Set.Ioo t₀ t ⊆ Set.Ioo t₀ T := Set.Ioo_subset_Ioo_right ht.2
  have hint : IntervalIntegrable uc volume t₀ t := (huc.mono hsub).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((continuousOn_firstMoment_snd hcont hsupp).mono hsub)
    (fun r hr ↦ hasDerivAt_firstMoment_snd_kinetic_constCtrl hPm hPsymm hPb h huc (hsub_oo hr))
    hint
  rw [hinit] at hftc; exact eq_add_of_sub_eq' hftc.symm

private lemma integral_kinetic_riccati_vf {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ}
    {g : ℝ → ProbabilityMeasure (Phase(d))} {R r : ℝ}
    (hsupp : IsSupportedInBall (g r : Measure (Phase(d))) R) :
    (∫ q : Phase(d), (kineticMeanFieldVF P g
        (fun s p ↦ meanFieldCtrlTerm ν (kd s) (ko s) (g s : Measure (Phase(d))).snd p.2) r q).2
        ∂(g r : Measure (Phase(d)))) =
      -((kd r + ko r) / ν) • firstMoment (g r : Measure (Phase(d))).snd := by
  have hi_nd := integrable_kineticNonlocalDrift hPm hPb hsupp
  have hq2 := hsupp.integrable_of_continuous continuous_snd
  have hi_v : Integrable (fun q : Phase(d) ↦ (kd r / ν) • q.2) (g r : Measure (Phase(d))) :=
    hq2.smul (kd r / ν)
  have hi_c : Integrable
      (fun _ : Phase(d) ↦ (ko r / ν) • firstMoment (g r : Measure (Phase(d))).snd)
      (g r : Measure (Phase(d))) := integrable_const _
  have hi_vc : Integrable (fun q : Phase(d) ↦ (kd r / ν) • q.2 +
      (ko r / ν) • firstMoment (g r : Measure (Phase(d))).snd)
      (g r : Measure (Phase(d))) := hi_v.add hi_c
  have hsplit : ∀ q : Phase(d), (kineticMeanFieldVF P g
      (fun s p ↦ meanFieldCtrlTerm ν (kd s) (ko s) (g s : Measure (Phase(d))).snd p.2) r q).2 =
      kineticNonlocalDrift P (g r : Measure (Phase(d))) q.1 q.2 -
        ((kd r / ν) • q.2 + (ko r / ν) • firstMoment (g r : Measure (Phase(d))).snd) := fun q ↦ by
    ext j
    simp only [kineticMeanFieldVF_apply, meanFieldCtrlTerm_apply, PiLp.sub_apply,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hsplit]
  rw [integral_sub hi_nd hi_vc, integral_kineticNonlocalDrift_eq_zero hPm hPsymm hPb hsupp,
    zero_sub, integral_add hi_v hi_c, MeasureTheory.integral_smul,
    integral_snd_eq_firstMoment_snd, MeasureTheory.integral_const, probReal_univ, one_smul]
  ext j; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Velocity first-moment ODE along `IsKineticMeanFieldSol` with closed-loop velocity Riccati
feedback (Section 5.2 / Remark 2.2). -/
theorem hasDerivAt_firstMoment_snd_kinetic_riccati {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {g₀ : ProbabilityMeasure (Phase(d))} {g : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsKineticMeanFieldSol P
      (fun r p ↦ meanFieldCtrlTerm ν (kd r) (ko r) (g r : Measure (Phase(d))).snd p.2)
      t₀ T g₀ g)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ firstMoment (g r : Measure (Phase(d))).snd)
      (-((kd t + ko t) / ν) • firstMoment (g t : Measure (Phase(d))).snd) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isKineticMeanFieldSol_iff.mp h
  have hrhs_cont : ContinuousOn
      (fun r ↦ -((kd r + ko r) / ν) • firstMoment (g r : Measure (Phase(d))).snd)
      (Set.Icc t₀ T) :=
    ((hkd.add hko).div_const ν).neg.smul (continuousOn_firstMoment_snd hcont hsupp)
  have hcontAt : ContinuousAt (fun r ↦ ∫ q : Phase(d), (kineticMeanFieldVF P g
      (fun s p ↦ meanFieldCtrlTerm ν (kd s) (ko s) (g s : Measure (Phase(d))).snd p.2) r q).2
      ∂(g r : Measure (Phase(d)))) t :=
    (hrhs_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦
        (integral_kinetic_riccati_vf hPm hPsymm hPb (hsupp r hr)).symm)
  simpa only [integral_kinetic_riccati_vf hPm hPsymm hPb (hsupp t (Ioo_subset_Icc_self ht))] using
    hasDerivAt_firstMoment_snd_of_isContinuityEquation hce hcont hsupp ht hcontAt

/-- Velocity variance ODE along `IsKineticMeanFieldSol` with closed-loop velocity Riccati
feedback (Section 5.2 / Remark 2.2). -/
theorem hasDerivAt_measureVariance_snd_kinetic_riccati {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {g₀ : ProbabilityMeasure (Phase(d))} {g : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsKineticMeanFieldSol P
      (fun r p ↦ meanFieldCtrlTerm ν (kd r) (ko r) (g r : Measure (Phase(d))).snd p.2)
      t₀ T g₀ g)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ measureVariance (g r : Measure (Phase(d))).snd)
      ((-∫ q : Phase(d), ∫ p : Phase(d), ‖q.2 - p.2‖ ^ 2 * P q.1 p.1
            ∂(g t : Measure (Phase(d))) ∂(g t : Measure (Phase(d)))) -
        2 * (kd t / ν) * measureVariance (g t : Measure (Phase(d))).snd) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isKineticMeanFieldSol_iff.mp h
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hinner_eq : ∀ r ∈ Set.Icc t₀ T,
      (∫ q : Phase(d), inner ℝ q.2 ((kineticMeanFieldVF P g (fun s p ↦
          meanFieldCtrlTerm ν (kd s) (ko s) (g s : Measure (Phase(d))).snd p.2) r q).2)
          ∂(g r : Measure (Phase(d)))) =
        (-(1 / 2 : ℝ)) * ∫ q : Phase(d), ∫ p : Phase(d), ‖q.2 - p.2‖ ^ 2 * P q.1 p.1
            ∂(g r : Measure (Phase(d))) ∂(g r : Measure (Phase(d))) -
          (kd r / ν) * secondMoment (g r : Measure (Phase(d))).snd -
          (ko r / ν) * ‖firstMoment (g r : Measure (Phase(d))).snd‖ ^ 2 := by
    intro r hr
    have hnd := integrable_kineticNonlocalDrift hPm hPb (hsupp r hr)
    have hae : AEStronglyMeasurable
        (fun q : Phase(d) ↦ inner ℝ q.2 (kineticNonlocalDrift P (g r : Measure (Phase(d))) q.1 q.2))
        (g r : Measure (Phase(d))) :=
      continuous_snd.aestronglyMeasurable.inner hnd.aestronglyMeasurable
    have hi_nd : Integrable
        (fun q : Phase(d) ↦ inner ℝ q.2 (kineticNonlocalDrift P (g r : Measure (Phase(d))) q.1 q.2))
        (g r : Measure (Phase(d))) := by
      refine (hnd.norm.const_mul (max R 0)).mono' hae ?_
      filter_upwards [(hsupp r hr).ae_norm_le] with q hq
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_snd_le q).trans (hq.trans (le_max_left R 0)))
          (norm_nonneg _))
    have hi_q2 : Integrable (fun q : Phase(d) ↦ (kd r / ν) * ‖q.2‖ ^ 2)
        (g r : Measure (Phase(d))) :=
      ((hsupp r hr).integrable_of_continuous ((continuous_snd.norm).pow 2)).const_mul _
    have hi_m : Integrable
        (fun q : Phase(d) ↦ (ko r / ν) * inner ℝ q.2 (firstMoment (g r : Measure (Phase(d))).snd))
        (g r : Measure (Phase(d))) :=
      ((hsupp r hr).integrable_of_continuous (continuous_snd.inner continuous_const)).const_mul _
    have hi_qm : Integrable (fun q : Phase(d) ↦ (kd r / ν) * ‖q.2‖ ^ 2 +
        (ko r / ν) * inner ℝ q.2 (firstMoment (g r : Measure (Phase(d))).snd))
        (g r : Measure (Phase(d))) := hi_q2.add hi_m
    have hsq_eq : ∫ q : Phase(d), ‖q.2‖ ^ 2 ∂(g r : Measure (Phase(d))) =
        secondMoment (g r : Measure (Phase(d))).snd := by
      rw [secondMoment_def, Measure.snd]
      exact (integral_map measurable_snd.aemeasurable
        ((continuous_norm (E := Euc(d))).pow 2).aestronglyMeasurable).symm
    have hm1_eq : ∫ q : Phase(d), inner ℝ q.2 (firstMoment (g r : Measure (Phase(d))).snd)
        ∂(g r : Measure (Phase(d))) = ‖firstMoment (g r : Measure (Phase(d))).snd‖ ^ 2 := by
      have hcomm := (innerSL ℝ (firstMoment (g r : Measure (Phase(d))).snd)).integral_comp_comm
        ((hsupp r hr).integrable_of_continuous continuous_snd)
      simp only [innerSL_apply_apply] at hcomm
      rw [integral_congr_ae (Filter.Eventually.of_forall fun q : Phase(d) ↦
        real_inner_comm (firstMoment (g r : Measure (Phase(d))).snd) q.2),
        show (∫ x : Phase(d), ⟪firstMoment (g r : Measure (Phase(d))).snd, x.2⟫
          ∂(g r : Measure (Phase(d)))) = _ from hcomm,
        integral_snd_eq_firstMoment_snd, real_inner_self_eq_norm_sq]
    have hsplit : ∀ q : Phase(d), inner ℝ q.2 ((kineticMeanFieldVF P g (fun s p ↦
          meanFieldCtrlTerm ν (kd s) (ko s) (g s : Measure (Phase(d))).snd p.2) r q).2) =
        inner ℝ q.2 (kineticNonlocalDrift P (g r : Measure (Phase(d))) q.1 q.2) -
          ((kd r / ν) * ‖q.2‖ ^ 2 +
            (ko r / ν) * inner ℝ q.2 (firstMoment (g r : Measure (Phase(d))).snd)) := fun q ↦ by
      simp only [kineticMeanFieldVF_apply, meanFieldCtrlTerm_apply, inner_add_right,
        inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have h2nd := two_mul_integral_inner_kineticNonlocalDrift hPm hPsymm hPb (hsupp r hr)
    simp_rw [hsplit]
    rw [integral_sub hi_nd hi_qm, integral_add hi_q2 hi_m,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsq_eq, hm1_eq]
    linarith
  have hm₁_cont : ContinuousAt (fun r ↦ ∫ q : Phase(d), (kineticMeanFieldVF P g (fun s p ↦
      meanFieldCtrlTerm ν (kd s) (ko s) (g s : Measure (Phase(d))).snd p.2) r q).2
      ∂(g r : Measure (Phase(d)))) t :=
    ((((hkd.add hko).div_const ν).neg.smul
      (continuousOn_firstMoment_snd hcont hsupp)).continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦
        (integral_kinetic_riccati_vf hPm hPsymm hPb (hsupp r hr)).symm)
  have hm₂_cont : ContinuousAt (fun r ↦ ∫ q : Phase(d), inner ℝ q.2 ((kineticMeanFieldVF P g
      (fun s p ↦ meanFieldCtrlTerm ν (kd s) (ko s) (g s : Measure (Phase(d))).snd p.2) r q).2)
      ∂(g r : Measure (Phase(d)))) t := by
    have hΦ : Continuous (Function.uncurry
        fun q p : Phase(d) ↦ ‖q.2 - p.2‖ ^ 2 * P q.1 p.1) := by
      have hsub : Continuous (fun z : Phase(d) × Phase(d) ↦ ‖z.1.2 - z.2.2‖ ^ 2) :=
        (((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd)).norm).pow 2
      have hP_comp : Continuous (fun z : Phase(d) × Phase(d) ↦ P z.1.1 z.2.1) :=
        hPc.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
      exact hsub.mul hP_comp
    have hker_cont := continuousOn_doubleIntegral_of_isSupportedInBall hcont hsupp hΦ
    have hrhs : ContinuousOn (fun r ↦
        (-(1 / 2 : ℝ)) * ∫ q : Phase(d), ∫ p : Phase(d), ‖q.2 - p.2‖ ^ 2 * P q.1 p.1
            ∂(g r : Measure (Phase(d))) ∂(g r : Measure (Phase(d))) -
          (kd r / ν) * secondMoment (g r : Measure (Phase(d))).snd -
          (ko r / ν) * ‖firstMoment (g r : Measure (Phase(d))).snd‖ ^ 2) (Set.Icc t₀ T) :=
      (((continuousOn_const.mul hker_cont).sub ((hkd.div_const ν).mul
        (continuousOn_secondMoment_snd hcont hsupp))).sub ((hko.div_const ν).mul
        (((continuousOn_firstMoment_snd hcont hsupp).norm).pow 2)))
    exact (hrhs.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ (hinner_eq r hr).symm)
  have hvar := hasDerivAt_measureVariance_snd_of_isContinuityEquation hce hcont hsupp ht hm₁_cont
    hm₂_cont
  refine hvar.congr_deriv ?_
  have htcc := Ioo_subset_Icc_self ht
  rw [hinner_eq t htcc, integral_kinetic_riccati_vf hPm hPsymm hPb (hsupp t htcc), inner_smul_right,
    real_inner_self_eq_norm_sq, measureVariance_def]
  ring

/-- Bilateral velocity variance bounds along `IsKineticMeanFieldSol` with closed-loop velocity
Riccati feedback (Section 5.2 / Remark 2.2). -/
theorem measureVariance_snd_kinetic_riccati_bounds {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {g₀ : ProbabilityMeasure (Phase(d))} {g : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsKineticMeanFieldSol P
      (fun r p ↦ meanFieldCtrlTerm ν (kd r) (ko r) (g r : Measure (Phase(d))).snd p.2)
      t₀ T g₀ g)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    measureVariance (g₀ : Measure (Phase(d))).snd * exp (-2 * b * (t - t₀)) *
        closedLoopFactorC ν kd t₀ t ≤
      measureVariance (g t : Measure (Phase(d))).snd ∧
    measureVariance (g t : Measure (Phase(d))).snd ≤
      measureVariance (g₀ : Measure (Phase(d))).snd * exp (2 * a * (t - t₀)) *
        closedLoopFactorC ν kd t₀ t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isKineticMeanFieldSol_iff.mp h
  have hbounds := gronwall_closedLoopFactorC_bounds (a := a) (b := b) (ν := ν)
    (continuousOn_measureVariance_snd hcont hsupp) hkd
    (fun r hr ↦ hasDerivAt_measureVariance_snd_kinetic_riccati hPc hPsymm hPb h hkd hko hr)
    (fun r hr ↦ by
      have hrcc := Ioo_subset_Icc_self hr
      have h2 := two_mul_integral_inner_kineticNonlocalDrift hPc.measurable hPsymm hPb
        (hsupp r hrcc)
      have hb := two_mul_integral_inner_kineticNonlocalDrift_mem_Icc hPc.measurable hPsymm hPb
        (hsupp r hrcc)
      rw [h2] at hb
      linarith [hb.1])
    (fun r hr ↦ by
      have hrcc := Ioo_subset_Icc_self hr
      have h2 := two_mul_integral_inner_kineticNonlocalDrift hPc.measurable hPsymm hPb
        (hsupp r hrcc)
      have hb := two_mul_integral_inner_kineticNonlocalDrift_mem_Icc hPc.measurable hPsymm hPb
        (hsupp r hrcc)
      rw [h2] at hb
      linarith [hb.2])
    ht
  simpa only [hinit] using hbounds

end KineticMomentBounds

end Papers.arxiv_2101_01970
