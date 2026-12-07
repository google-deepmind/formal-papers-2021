module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02059.MaximumPrinciple
public import Papers.arxiv_2103_02059.ProblemEquivalence

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximum Principle for Problem `(P1)` and Nonexistence for Problem `(P2)`

This module derives the Pontryagin Maximum Principle (in minimization form) for optimal and
`C⁰`-locally optimal trajectories of the curvature-unconstrained problem `(P1)` and establishes
nonexistence of minimizers for Problem `(P2)` unless `(P1)` attains its infimum along a continuous
course starting at `θ0`, following C. Yalçın Kaya,
*Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`, Sections 2 and 2.2).

## Main declarations

* `Papers.arxiv_2103_02059.local_maximumPrinciple_P1`,
  `Papers.arxiv_2103_02059.maximumPrinciple_P1`: necessary conditions of optimality for `(P1)`.
* `Papers.arxiv_2103_02059.exists_optimal_P1_of_optimal_P2`,
  `Papers.arxiv_2103_02059.not_isOptimalP2_of_no_optimal_P1`: nonexistence of minimizers for
  Problem `(P2)` unless `(P1)` attains its infimum along a continuous course starting at `θ0`.

## Source correspondence

* `bot6.tex`, Section 2 (Problem `(P2)` discussion) and
  Section 2.2 (Maximum Principle for Problem `(P1)`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_02059

/-! ### Pontryagin Maximum Principle for Problem `(P1)` -/

section MaximumPrincipleP1

private lemma sqrt_two_sub_one_pos : 0 < (√2 - 1) / 2 := by
  have : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  linarith

private lemma toDual_symm_comp_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (L : E) :
    (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ L).comp A) = A.adjoint L := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

private lemma contDiff_terminalCostP1 : ContDiff ℝ 1 terminalCostP1 := by
  have hp : ∀ i : Fin 5, ContDiff ℝ 1 (fun st : EuclideanSpace ℝ (Fin 5) ↦ st i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((hp 4).pow 2).sub ((hp 2).mul (hp 3))

private lemma adjoint_fderiv_regFieldP1 {δ v M Lip : ℝ} (hδ : 0 < δ)
    (hreg : Dynamics.IsRegularControlField (regFieldP1 δ v) M Lip)
    {z : EuclideanSpace ℝ (Fin 5)} (hz : δ ^ 2 < z 0 ^ 2 + z 1 ^ 2)
    (θ : ℝ) (L : EuclideanSpace ℝ (Fin 5)) :
    (fderiv ℝ (fun y ↦ regFieldP1 δ v (y, θ)) z).adjoint L =
      hamiltonianP1Grad v z 0 L := by
  rw [← hamiltonianP1Grad_eq_const_theta v z θ L, hamiltonianP1Grad_def]
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 5) | δ ^ 2 < y 0 ^ 2 + y 1 ^ 2} :=
    isOpen_lt continuous_const
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous.pow 2))
  have hev : (fun y ↦ hamiltonianP1 v y θ L) =ᶠ[𝓝 z]
      fun y ↦ inner ℝ L (regFieldP1 δ v (y, θ)) := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    rw [hamiltonianP1_def, regFieldP1_eq_of_sq_add_sq_ge hδ hy.le θ, PiLp.inner_apply,
      Fin.sum_univ_five]
    simp [RCLike.inner_apply]
    ring
  have hfd_f : HasFDerivAt (fun y ↦ regFieldP1 δ v (y, θ))
      (fderiv ℝ (fun y ↦ regFieldP1 δ v (y, θ)) z) z :=
    (hreg.differentiable_state θ z).hasFDerivAt
  have hfd_inner : HasFDerivAt (fun y ↦ inner ℝ L (regFieldP1 δ v (y, θ)))
      ((innerSL ℝ L).comp (fderiv ℝ (fun y ↦ regFieldP1 δ v (y, θ)) z)) z :=
    (innerSL ℝ L).hasFDerivAt.comp z hfd_f
  rw [hev.fderiv_eq, hfd_inner.fderiv]
  exact (toDual_symm_comp_innerSL _ L).symm

/-- Local Pontryagin Maximum Principle for Problem `(P1)`: any `C⁰`-local minimizer `(st, θ)` of
`(P1)` admits a continuous `W^{1,2}` adjoint vector `lamt` satisfying `IsAdjointP1`,
nonvanishing on `[0, tf]`, and the a.e. Hamiltonian minimization condition
`H̃(s̃(t), θ(t), λ̃(t)) ≤ H̃(s̃(t), α, λ̃(t))` for all `α : ℝ`. -/
theorem local_maximumPrinciple_P1 {tf v x0 y0 : ℝ}
    {st : Fin 5 → W12Interval tf} {θ : L2Interval tf}
    (hs : IsAdmissibleP1 tf v x0 y0 st θ)
    (hloc : ∃ ρ > 0, ∀ (st' : Fin 5 → W12Interval tf) (θ' : L2Interval tf),
      IsAdmissibleP1 tf v x0 y0 st' θ' →
      (∀ t ∈ Icc 0 tf, ‖w12VecRep hs.1 st' t - w12VecRep hs.1 st t‖ < ρ) →
      mayerObjectiveP1 tf st ≤ mayerObjectiveP1 tf st') :
    ∃ lamt : Fin 5 → W12Interval tf,
      IsAdjointP1 tf v st lamt ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hs.1 lamt t ≠ 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ α : ℝ,
        hamiltonianP1 v (w12VecRep hs.1 st t) (θ t) (w12VecRep hs.1 lamt t) ≤
          hamiltonianP1 v (w12VecRep hs.1 st t) α (w12VecRep hs.1 lamt t)) := by
  obtain ⟨htf, hv, h0, hnc, hode⟩ := hs
  obtain ⟨ρ, hρ_pos, hρ⟩ := hloc
  set rep_st := w12VecRep htf st
  obtain ⟨δ, hδ, hδ_le⟩ :=
    exists_min_sq_radius htf rep_st (w12VecRep_continuousOn htf st) 0 1 hnc
  obtain ⟨M, Lip, hreg⟩ := exists_isRegularControlField_regFieldP1 hδ hv
  let u_bar : Dynamics.EkelandControl 0 tf ℝ :=
    Dynamics.EkelandControl.mk θ (Lp.aestronglyMeasurable θ)
  have hu_eq : u_bar.rep =ᵐ[volume.restrict (Icc 0 tf)] θ :=
    Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := tf) θ (Lp.aestronglyMeasurable θ)
  let S : Set (Dynamics.EkelandControl 0 tf ℝ) :=
    {u' | MemLp u'.rep 2 (volume.restrict (Icc 0 tf))}
  have hu_mem : u_bar ∈ S := (Lp.memLp θ).ae_eq hu_eq.symm
  have hS : ∀ τ ∈ Ioo 0 tf, ∀ α : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), u_bar.needle τ ε α ∈ S := by
    intro τ _ α
    refine Eventually.of_forall fun ε ↦ ?_
    change MemLp (u_bar.needle τ ε α).rep 2 (volume.restrict (Icc 0 tf))
    have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
    have h1 : MemLp (fun t ↦ if t ∈ Ioc (τ - ε) τ then α else (0 : ℝ)) 2
        (volume.restrict (Icc 0 tf)) := by
      refine MemLp.of_bound
        ((stronglyMeasurable_const.ite measurableSet_Ioc
          stronglyMeasurable_const).aestronglyMeasurable)
        |α| (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      split_ifs <;> simp
    have h2 : MemLp (fun t ↦ if t ∈ Ioc (τ - ε) τ then (0 : ℝ) else u_bar.rep t) 2
        (volume.restrict (Icc 0 tf)) := by
      refine MemLp.mono hu_mem
        ((stronglyMeasurable_const.ite measurableSet_Ioc
          u_bar.stronglyMeasurable_rep).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      split_ifs
      · simp only [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    have hsum : (fun t ↦ (if t ∈ Ioc (τ - ε) τ then α else (0 : ℝ)) +
        (if t ∈ Ioc (τ - ε) τ then (0 : ℝ) else u_bar.rep t)) =
        fun t ↦ if t ∈ Ioc (τ - ε) τ then α else u_bar.rep t := by
      ext t; split_ifs <;> simp
    have hmem : MemLp (fun t ↦ if t ∈ Ioc (τ - ε) τ then α else u_bar.rep t) 2
        (volume.restrict (Icc 0 tf)) := by
      rw [← hsum]
      exact h1.add h2
    exact hmem.ae_eq (u_bar.rep_needle_ae τ ε α).symm
  let x₀ : EuclideanSpace ℝ (Fin 5) := !₂[x0, y0, 0, 0, 0]
  have hx_bar_eq : EqOn (Dynamics.controlTraj hreg htf.le x₀ u_bar) rep_st (Icc 0 tf) := by
    have heq_add : ∀ t ∈ Icc 0 tf,
        rep_st t = x₀ + ∫ τ in (0 : ℝ)..t, regFieldP1 δ v (rep_st τ, u_bar.rep τ) := by
      intro t ht
      have hsol_s := ((isAdmissibleP1_iff_integral tf v x0 y0 st θ).mp
        ⟨htf, hv, h0, hnc, hode⟩).2.2.2.2 t ht
      change rep_st t = x₀ + ∫ τ in (0 : ℝ)..t, dynP1 v (rep_st τ) (θ τ) at hsol_s
      rw [hsol_s]
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      have hu_Ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), u_bar.rep τ = θ τ :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          le_rfl) hu_eq
      filter_upwards [hu_Ioc, ae_restrict_mem measurableSet_Ioc] with τ hτ hmem
      have hτIcc : τ ∈ Icc 0 tf := ⟨hmem.1.le, hmem.2.trans ht.2⟩
      have hsq : δ ^ 2 ≤ rep_st τ 0 ^ 2 + rep_st τ 1 ^ 2 := by
        have := hδ_le τ hτIcc
        linarith [sq_nonneg δ]
      rw [regFieldP1_eq_of_sq_add_sq_ge hδ hsq (u_bar.rep τ), hτ, dynP1_def]
    exact (Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hreg htf.le
      (w12VecRep_continuousOn htf st) heq_add).symm
  let ρ' : ℝ := min ρ (((√2 - 1) / 2) * δ)
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos (mul_pos sqrt_two_sub_one_pos hδ)
  have hmin_pmp : ∃ r > 0, ∀ u' ∈ S,
      (∀ t ∈ Icc 0 tf,
        ‖Dynamics.controlTraj hreg htf.le x₀ u' t -
          Dynamics.controlTraj hreg htf.le x₀ u_bar t‖ < r) →
      terminalCostP1 (Dynamics.controlTraj hreg htf.le x₀ u_bar tf) ≤
        terminalCostP1 (Dynamics.controlTraj hreg htf.le x₀ u' tf) := by
    refine ⟨ρ', hρ'_pos, fun u' hu'_memLp hdist ↦ ?_⟩
    set x' := Dynamics.controlTraj hreg htf.le x₀ u'
    have hx'_dist : ∀ t ∈ Icc 0 tf, ‖x' t - rep_st t‖ < ρ' := fun t ht ↦ by
      simpa only [hx_bar_eq ht] using hdist t ht
    have hx'_nc : ∀ t ∈ Icc 0 tf, δ ^ 2 < x' t 0 ^ 2 + x' t 1 ^ 2 := fun t ht ↦
      sq_add_sq_gt_of_norm_sub_lt hδ (hδ_le t ht)
        ((hx'_dist t ht).trans_le (min_le_right _ _))
    let θ' : L2Interval tf := hu'_memLp.toLp u'.rep
    have hθ'_ae : θ' =ᵐ[volume.restrict (Icc 0 tf)] u'.rep := hu'_memLp.coeFn_toLp
    have hG_memLp : MemLp (fun t ↦ dynP1 v (x' t) (θ' t)) 2
        (volume.restrict (Icc 0 tf)) := by
      have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
      have hmeas1 : AEStronglyMeasurable (fun t ↦ regFieldP1 δ v (x' t, u'.rep t))
          (volume.restrict (Icc 0 tf)) :=
        (hreg.isCaratheodoryLipschitzOn_control htf.le
          u'.aestronglyMeasurable_rep).integrableOn_comp
          (Dynamics.continuousOn_controlTraj hreg htf.le x₀ u') |>.aestronglyMeasurable
      have hcongr : (fun t ↦ regFieldP1 δ v (x' t, u'.rep t)) =ᵐ[volume.restrict (Icc 0 tf)]
          fun t ↦ dynP1 v (x' t) (θ' t) := by
        filter_upwards [hθ'_ae, ae_restrict_mem measurableSet_Icc] with t ht hmem
        rw [regFieldP1_eq_of_sq_add_sq_ge hδ (hx'_nc t hmem).le (u'.rep t), ← ht, dynP1_def]
      refine MemLp.of_bound (hmeas1.congr hcongr) M ?_
      filter_upwards [hcongr.symm, ae_restrict_mem measurableSet_Icc] with t ht _
      rw [ht]
      exact hreg.norm_le (x' t) (u'.rep t)
    have hx'_eq_add : ∀ t ∈ Icc 0 tf,
        x' t = x' 0 + ∫ τ in (0 : ℝ)..t, dynP1 v (x' τ) (θ' τ) := fun t ht ↦ by
      have h0' : x' 0 = x₀ := Dynamics.controlTraj_initial hreg htf.le x₀ u'
      have hint' : x' t = x₀ + ∫ τ in (0 : ℝ)..t, regFieldP1 δ v (x' τ, u'.rep τ) :=
        Dynamics.controlTraj_eq_add_intervalIntegral hreg htf.le x₀ u' t ht
      rw [h0', hint']
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      have hθ'_Ioc :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          le_rfl) hθ'_ae
      filter_upwards [hθ'_Ioc, ae_restrict_mem measurableSet_Ioc] with τ hτ hmem
      have hτIcc : τ ∈ Icc 0 tf := ⟨hmem.1.le, hmem.2.trans ht.2⟩
      rw [regFieldP1_eq_of_sq_add_sq_ge hδ (hx'_nc τ hτIcc).le (u'.rep τ), hτ, dynP1_def]
    obtain ⟨st', hst'_rep, -⟩ :=
      exists_w12Vec_of_eq_add_intervalIntegral htf hG_memLp hx'_eq_add
    have hx'_ae :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        htf.le (hG_memLp.integrable one_le_two)).mpr hx'_eq_add).2
    have hst'_adm : IsAdmissibleP1 tf v x0 y0 st' θ' := by
      refine ⟨htf, hv, ?_, ?_, ?_⟩
      · rw [hst'_rep 0 (left_mem_Icc.mpr htf.le)]
        exact Dynamics.controlTraj_initial hreg htf.le x₀ u'
      · intro t ht
        rw [hst'_rep t ht]
        exact ne_of_gt ((sq_pos_of_pos hδ).trans (hx'_nc t ht))
      · have hderiv_Ioo := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hx'_ae
        refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
        filter_upwards [hderiv_Ioo, ae_restrict_mem measurableSet_Ioo] with t ht hmem
        have htIcc := Ioo_subset_Icc_self hmem
        have hev : x' =ᶠ[𝓝 t] w12VecRep htf st' := by
          filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
          exact (hst'_rep r (Ioo_subset_Icc_self hr)).symm
        have hd := ht.congr_of_eventuallyEq hev.symm
        rwa [hst'_rep t htIcc]
    have hopt := hρ st' θ' hst'_adm fun t ht ↦ by
      rw [hst'_rep t ht]
      exact (hx'_dist t ht).trans_le (min_le_left _ _)
    rw [mayerObjectiveP1_of_pos htf, mayerObjectiveP1_of_pos htf,
      hst'_rep tf (right_mem_Icc.mpr htf.le)] at hopt
    change mayerObjective (rep_st tf 2) (rep_st tf 3) (rep_st tf 4) ≤
      mayerObjective (x' tf 2) (x' tf 3) (x' tf 4) at hopt
    rw [← hx_bar_eq (right_mem_Icc.mpr htf.le)] at hopt
    simpa only [terminalCostP1_def, mayerObjective_def] using hopt
  obtain ⟨p, hp_ac, hp_tf, hp_sol, -, -, hp_max⟩ :=
    local_pmp_fixed_initial hreg htf contDiff_terminalCostP1 x₀ u_bar S hS hmin_pmp
  have hp_cont : ContinuousOn p (Icc 0 tf) := by
    simpa only [uIcc_of_le htf.le] using hp_ac.continuousOn
  obtain ⟨lamt, hlamt_rep, hlamt_deriv⟩ :=
    ae_hasDerivAt_neg_w12VecRep_of_adjoint hreg htf x₀ u_bar hp_cont hp_sol
  have hadj : IsAdjointP1 tf v st lamt := by
    refine ⟨htf, ?_, ?_⟩
    · rw [hlamt_rep tf (right_mem_Icc.mpr htf.le), hp_tf, neg_neg,
        hx_bar_eq (right_mem_Icc.mpr htf.le), terminalCostP1Grad_def, gradient]
    · filter_upwards [hlamt_deriv, ae_restrict_mem measurableSet_Icc] with t ht hmem
      have hsq : δ ^ 2 < rep_st t 0 ^ 2 + rep_st t 1 ^ 2 := by
        have := hδ_le t hmem
        have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
        linarith
      have hJ_eq : (Dynamics.controlJacobian hreg htf.le x₀ u_bar t).adjoint (-p t) =
          hamiltonianP1Grad v (rep_st t) 0 (w12VecRep htf lamt t) := by
        rw [Dynamics.controlJacobian_def, hx_bar_eq hmem, hlamt_rep t hmem]
        exact adjoint_fderiv_regFieldP1 hδ hreg hsq (u_bar.rep t) (-p t)
      rwa [hJ_eq] at ht
  refine ⟨lamt, hadj, adjointP1_ne_zero hadj ⟨htf, hv, h0, hnc, hode⟩, ?_⟩
  filter_upwards [hp_max, hu_eq, ae_restrict_mem measurableSet_Icc] with t hmax htu hmem
  intro α
  have hsq : δ ^ 2 ≤ rep_st t 0 ^ 2 + rep_st t 1 ^ 2 := by
    have := hδ_le t hmem
    linarith [sq_nonneg δ]
  have hle := hmax α
  rw [hx_bar_eq hmem, regFieldP1_eq_of_sq_add_sq_ge hδ hsq α,
    regFieldP1_eq_of_sq_add_sq_ge hδ hsq (u_bar.rep t), htu] at hle
  have hlamt_t : w12VecRep htf lamt t = -p t := hlamt_rep t hmem
  have hle_neg : -inner ℝ (w12VecRep htf lamt t) (dynP1 v (rep_st t) α) ≤
      -inner ℝ (w12VecRep htf lamt t) (dynP1 v (rep_st t) (θ t)) := by
    simpa only [hlamt_t, inner_neg_left, neg_neg, dynP1_def] using hle
  have hle' := neg_le_neg_iff.mp hle_neg
  simpa only [hamiltonianP1_eq_inner] using hle'

/-- **Pontryagin Maximum Principle for Problem `(P1)`**: any optimal pair `(st, θ)` for `(P1)`
admits a nonvanishing `W^{1,2}` adjoint vector `lamt` satisfying `IsAdjointP1` and the a.e.
Hamiltonian minimization condition over `α : ℝ`. -/
theorem maximumPrinciple_P1 {tf v x0 y0 : ℝ}
    {st : Fin 5 → W12Interval tf} {θ : L2Interval tf}
    (hopt : IsOptimalP1 tf v x0 y0 st θ) :
    ∃ lamt : Fin 5 → W12Interval tf,
      IsAdjointP1 tf v st lamt ∧
      (∀ t ∈ Icc 0 tf, w12VecRep hopt.1.1 lamt t ≠ 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ α : ℝ,
        hamiltonianP1 v (w12VecRep hopt.1.1 st t) (θ t) (w12VecRep hopt.1.1 lamt t) ≤
          hamiltonianP1 v (w12VecRep hopt.1.1 st t) α (w12VecRep hopt.1.1 lamt t)) :=
  local_maximumPrinciple_P1 hopt.1 ⟨1, one_pos, fun st' θ' hst' _ ↦ hopt.2 st' θ' hst'⟩

end MaximumPrincipleP1

/-! ### Nonexistence of solutions for Problem `(P2)` -/

section ProblemP2Nonexistence

/-- Any `(P2)`-optimal trajectory projects to a `(P1)`-optimal trajectory whose control agrees
a.e. with the continuous heading `t ↦ w12VecRep htf s t 2` starting at `θ0`. -/
theorem exists_optimal_P1_of_optimal_P2 {tf v x0 y0 θ0 : ℝ} {s : Fin 6 → W12Interval tf}
    {u : LinfInterval tf} (hopt : IsOptimalP2 tf v x0 y0 θ0 s u) :
    ∃ (st : Fin 5 → W12Interval tf) (θ : L2Interval tf) (θc : ℝ → ℝ),
      IsOptimalP1 tf v x0 y0 st θ ∧
      ContinuousOn θc (Icc 0 tf) ∧
      θc 0 = θ0 ∧
      (θ =ᵐ[volume.restrict (Icc 0 tf)] θc) := by
  obtain ⟨hs, hmin⟩ := hopt
  obtain ⟨htf, hv, h0, hnc, hode⟩ := hs
  let st : Fin 5 → W12Interval tf := fun i ↦ s (![0, 1, 3, 4, 5] i)
  let θc : ℝ → ℝ := fun t ↦ w12VecRep htf s t 2
  have hθ_cont : ContinuousOn θc (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf s)
  have hθ_memLp : MemLp θc 2 (volume.restrict (Icc 0 tf)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cont
    exact MemLp.of_bound (hθ_cont.aestronglyMeasurable measurableSet_Icc) (max C 0)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (hC t ht).trans (le_max_left _ _))
  let θ : L2Interval tf := hθ_memLp.toLp θc
  have hrep_eq : ∀ t, w12VecRep htf st t =
      !₂[w12VecRep htf s t 0, w12VecRep htf s t 1,
         w12VecRep htf s t 3, w12VecRep htf s t 4, w12VecRep htf s t 5] := fun t ↦ by
    ext i; fin_cases i <;> rfl
  have hst_adm : IsAdmissibleP1 tf v x0 y0 st θ := by
    refine ⟨htf, hv, ?_, ?_, ?_⟩
    · rw [hrep_eq 0]
      ext i
      have hi := fun j ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z j) h0
      fin_cases i <;> [exact hi 0; exact hi 1; exact hi 3; exact hi 4; exact hi 5]
    · intro t ht
      simpa [hrep_eq t] using hnc t ht
    · filter_upwards [hode, hθ_memLp.coeFn_toLp] with t ht hθt
      rw [hasDerivAt_euclideanSpace_iff] at ht ⊢
      intro i
      have hcomp : ∀ j : Fin 5,
          (fun r ↦ w12VecRep htf st r j) =
            fun r ↦ w12VecRep htf s r (![0, 1, 3, 4, 5] j) := fun j ↦ by
        ext r; fin_cases j <;> rfl
      rw [hcomp i]
      have hθ_eq : θc t = θ t := hθt.symm
      fin_cases i
      · have h0' := ht 0
        dsimp only [dynP3_0] at h0'
        rwa [show w12VecRep htf s t 2 = θ t from hθ_eq] at h0'
      · have h1' := ht 1
        dsimp only [dynP3_1] at h1'
        rwa [show w12VecRep htf s t 2 = θ t from hθ_eq] at h1'
      · simpa [hrep_eq t] using ht 3
      · simpa [hrep_eq t] using ht 4
      · simpa [hrep_eq t] using ht 5
  have hobj_eq : mayerObjectiveP1 tf st = mayerObjectiveP3 tf s := by
    simp [mayerObjectiveP1_of_pos htf, mayerObjectiveP3_of_pos htf, hrep_eq tf]
  have hst_opt : IsOptimalP1 tf v x0 y0 st θ := by
    refine ⟨hst_adm, fun st' θ' hst' ↦ ?_⟩
    by_contra! hlt
    rw [hobj_eq] at hlt
    obtain ⟨s', u', hs', hclose⟩ :=
      approx_P2_of_isAdmissibleP1 (θ0 := θ0) hst' (sub_pos.mpr hlt)
    have hle := hmin s' u' hs'
    linarith [(abs_lt.mp hclose).2]
  have hθ0 : θc 0 = θ0 := by
    simpa [θc] using congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 2) h0
  exact ⟨st, θ, θc, hst_opt, hθ_cont, hθ0, hθ_memLp.coeFn_toLp⟩

/-- **Nonexistence of `(P2)` solutions when `θ0` does not match any `(P1)`-optimal initial
course**: if no `(P1)`-optimal control agrees a.e. with a continuous course starting at `θ0`,
then Problem `(P2)` admits no optimal solution. -/
theorem not_isOptimalP2_of_no_optimal_P1 (tf v x0 y0 θ0 : ℝ)
    (hno : ∀ (st : Fin 5 → W12Interval tf) (θ : L2Interval tf),
      IsOptimalP1 tf v x0 y0 st θ →
      ¬ ∃ θc : ℝ → ℝ, ContinuousOn θc (Icc 0 tf) ∧ θc 0 = θ0 ∧
        θ =ᵐ[volume.restrict (Icc 0 tf)] θc) :
    ∀ (s : Fin 6 → W12Interval tf) (u : LinfInterval tf),
      ¬ IsOptimalP2 tf v x0 y0 θ0 s u := by
  intro s u hopt
  obtain ⟨st, θ, θc, hst, hcont, h0, hae⟩ := exists_optimal_P1_of_optimal_P2 hopt
  exact hno st θ hst ⟨θc, hcont, h0, hae⟩

end ProblemP2Nonexistence

end Papers.arxiv_2103_02059
