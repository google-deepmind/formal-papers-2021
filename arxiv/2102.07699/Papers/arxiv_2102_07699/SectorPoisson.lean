module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07699.Defs
public import Papers.arxiv_2102_07699.BrownianExitBridge
public import Papers.arxiv_2102_07699.AppendixPoisson
import PaperLib.Probability.BrownianMotion.BesselProcess
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Sector Rotational Monotonicity, Polar-Rectangle Comparison, and Truncated Mellin Bound

This module develops rotational monotonicity on $S(\delta / 2)$, automatic conjugate symmetry on
$S(\delta)$, the polar-rectangle comparison bound for $\varphi_\gamma(1)$, the Poisson-kernel
integral form of $\varphi_\gamma$, sector Poisson kernel estimates, and the lower bound on
$\varphi_\gamma(1)$ in terms of $H_{M,\delta,u}(s)$ from Michelen and Sahasrabudhe
(`arXiv:2102.07699`, *Discrete Analysis* 2022:13), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_07699.conj_eq_of_isWeaklyPositive_harmonicOnNhd_interior` and
  `Papers.arxiv_2102_07699.isSymmetricOnSector_of_isWeaklyPositive_harmonic` — automatic
  conjugate symmetry of weakly positive harmonic functions on $S(\delta)$.
* `Papers.arxiv_2102_07699.lem_decreasing_of_sum_lt`,
  `Papers.arxiv_2102_07699.lem_decreasing_pair`,
  `Papers.arxiv_2102_07699.lem_decreasing`, and
  `Papers.arxiv_2102_07699.phiGamma_nonneg_on_polarRect` — rotational monotonicity on
  $[0, \delta / 2]$ and non-negativity of $\varphi_\gamma$ on $R(\delta, \gamma)$.
* `Papers.arxiv_2102_07699.lem_vp_compare` — comparison of $\varphi_{\eta\delta}(1)$ against the
  minimum along the top side $\rho e^{i(\delta - \eta\delta)/2}$ of $R(\delta, \eta\delta)$.
* `Papers.arxiv_2102_07699.lem_IntFormForDiff` — Poisson-kernel integral representation of
  $\varphi_\gamma(\rho e^{i(\tau - \gamma)/2})$.
* `Papers.arxiv_2102_07699.poissonSectorKernel_nonneg`,
  `Papers.arxiv_2102_07699.poissonSectorKernel_scaling`,
  `Papers.arxiv_2102_07699.lem_Ratio_PKernel_and_ts`, and
  `Papers.arxiv_2102_07699.lem_phi_at_least_H_r` — non-negativity, scaling, and lower bounds for
  `poissonSectorKernel`, yielding $\varphi_\gamma(1) \geq c_\eta H_{M,\delta}(s) /
  (\delta M^{2\pi/\delta + s})$.

## Source correspondence

Formalizes Lemma 7 (Section 3) and Lemmas 10, 12, 13, and 14 (Section 4 & Appendix A) of
Michelen and Sahasrabudhe, *Anti-concentration of random variables from zero-free regions*,
`arXiv:2102.07699` (*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Real Topology

namespace Papers.arxiv_2102_07699

/-! ### Sector Topology, Automatic Symmetry, and Rotational Monotonicity -/

private lemma sector_subset_sector {α β α' β' : ℝ} (hα : α' ≤ α) (hβ : β ≤ β') :
    sector α β ⊆ sector α' β' := fun _ hz ↦ by
  obtain ⟨h0, h1, h2⟩ := mem_sector_iff.mp hz
  exact mem_sector_iff.mpr ⟨h0, hα.trans h1, h2.trans hβ⟩

private lemma symmSector_eq_compl_zero {δ : ℝ} (hδπ : Real.pi ≤ δ) :
    symmSector δ = {z : ℂ | z ≠ 0} := by
  ext z; rw [mem_symmSector_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Complex.abs_arg_le_pi z).trans hδπ⟩⟩

private lemma interior_symmSector_eq_of_lt {δ : ℝ} (hδπ : δ < Real.pi) :
    interior (symmSector δ) = {z : ℂ | z ≠ 0 ∧ -δ < Complex.arg z ∧ Complex.arg z < δ} := by
  rw [symmSector_def]; exact interior_sector_eq (by linarith [hδπ]) hδπ

private lemma interior_symmSector_eq_of_ge {δ : ℝ} (hδπ : Real.pi ≤ δ) :
    interior (symmSector δ) = {z : ℂ | z ≠ 0} := by
  rw [symmSector_eq_compl_zero hδπ]; exact isOpen_compl_singleton.interior_eq

private lemma isPreconnected_interior_symmSector {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    IsPreconnected (interior (symmSector δ)) := by
  rcases lt_or_eq_of_le hδπ with hlt | rfl
  · let strip : Set ℂ := {w : ℂ | -δ < w.im ∧ w.im < δ}
    have hconv : Convex ℝ strip := (convex_Ioo (-δ) δ).linear_preimage Complex.imCLM.toLinearMap
    have himg : interior (symmSector δ) = Complex.exp '' strip := by
      ext z; rw [interior_symmSector_eq_of_lt hlt]; constructor
      · rintro ⟨hz0, hlo, hhi⟩
        refine ⟨(Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I,
          ⟨by simp [hlo], by simp [hhi]⟩, ?_⟩
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz0),
          Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨w, ⟨hlo, hhi⟩, rfl⟩
        have hpol : Complex.exp w =
            ((Real.exp w.re : ℝ) : ℂ) * Complex.exp (Complex.I * (w.im : ℂ)) := by
          conv_lhs => rw [← Complex.re_add_im w]
          rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm Complex.I]
        obtain ⟨_, harg⟩ := norm_and_arg_polar (Real.exp_pos w.re) (θ := w.im)
          (by linarith) (by linarith)
        rw [← hpol] at harg
        exact ⟨Complex.exp_ne_zero w, by rw [harg]; exact hlo, by rw [harg]; exact hhi⟩
    rw [himg]; exact hconv.isPreconnected.image _ Complex.continuous_exp.continuousOn
  · rw [interior_symmSector_eq_of_ge le_rfl]
    have himg : {z : ℂ | z ≠ 0} = Complex.exp '' Set.univ := by
      ext z; constructor
      · intro hz0
        refine ⟨(Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I, trivial, ?_⟩
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz0),
          Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨w, _, rfl⟩; exact Complex.exp_ne_zero w
    rw [himg]; exact isPreconnected_univ.image _ Complex.continuous_exp.continuousOn

/-- Any real-valued function harmonic on the interior of $S(-\delta, \delta)$ ($0 < \delta \leq
\pi$) and weakly positive on $S(-\delta, \delta)$ is automatically conjugate-symmetric on
$\mathrm{int}(S(-\delta, \delta))$. -/
theorem conj_eq_of_isWeaklyPositive_harmonicOnNhd_interior {δ : ℝ} {u : ℂ → ℝ} (hδ0 : 0 < δ)
    (hδπ : δ ≤ Real.pi) (hwp : IsWeaklyPositiveOnSector u (-δ) δ)
    (hharm : InnerProductSpace.HarmonicOnNhd u (interior (symmSector δ))) :
    ∀ z ∈ interior (symmSector δ), u (starRingEnd ℂ z) = u z := by
  have hρ_mem : ∀ ρ : ℝ, 0 < ρ → (ρ : ℂ) ∈ interior (symmSector δ) := fun ρ hρ ↦ by
    rcases lt_or_eq_of_le hδπ with hlt | rfl
    · rw [interior_symmSector_eq_of_lt hlt]
      refine ⟨Complex.ofReal_ne_zero.mpr hρ.ne', ?_, ?_⟩ <;>
        rw [Complex.arg_ofReal_of_nonneg hρ.le] <;> linarith
    · rw [interior_symmSector_eq_of_ge le_rfl]; exact Complex.ofReal_ne_zero.mpr hρ.ne'
  have hderivI : ∀ ρ : ℝ, 0 < ρ → fderiv ℝ u (ρ : ℂ) Complex.I = 0 := fun ρ hρ ↦ by
    let γ : ℝ → ℂ := fun θ ↦ (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hγ_deriv : HasDerivAt γ ((ρ : ℂ) * Complex.I) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) Complex.I 0 := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
      simpa [γ] using h1.cexp.const_mul (ρ : ℂ)
    have hu_fd : HasFDerivAt u (fderiv ℝ u (γ 0)) (γ 0) :=
      ((hharm _ (by simpa [γ] using hρ_mem ρ hρ)).1.differentiableAt two_ne_zero).hasFDerivAt
    have hcomp : HasDerivAt (fun θ ↦ u (γ θ)) (fderiv ℝ u (ρ : ℂ) ((ρ : ℂ) * Complex.I)) 0 := by
      simpa [γ] using! hu_fd.comp_hasDerivAt 0 hγ_deriv
    have hmax : IsLocalMax (fun θ ↦ u (γ θ)) 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ0 Real.pi_pos)] with θ hθ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hθ
      obtain ⟨hδ1, hδ2⟩ := abs_lt.mp hθ.1; obtain ⟨hπ1, hπ2⟩ := abs_lt.mp hθ.2
      obtain ⟨hn, ha⟩ := norm_and_arg_polar hρ hπ1 hπ2.le
      have hmem : γ θ ∈ sector (-δ) δ := mem_sector_iff.mpr
        ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _),
          by rw [ha]; exact hδ1.le, by rw [ha]; exact hδ2.le⟩
      have hwp_θ := (isWeaklyPositiveOnSector_iff.mp hwp) (γ θ) hmem
      rw [hn] at hwp_θ; simpa [γ] using hwp_θ
    have h0 := hmax.deriv_eq_zero; rw [hcomp.deriv] at h0
    have hsm : (ρ : ℂ) * Complex.I = ρ • Complex.I := by simp [Complex.real_smul]
    rw [hsm, map_smul, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left hρ.ne'
  let d : ℂ → ℝ := fun z ↦ u (starRingEnd ℂ z) - u z
  have hconj_pre : Complex.conjLIE ⁻¹' interior (symmSector δ) = interior (symmSector δ) := by
    have hsym_pre : Complex.conjLIE.toHomeomorph ⁻¹' symmSector δ = symmSector δ := by
      ext z; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toHomeomorph,
        Complex.conjLIE_apply, mem_symmSector_iff, map_ne_zero]
      have habs : |Complex.arg (starRingEnd ℂ z)| = |Complex.arg z| := by
        rw [Complex.arg_conj]; split_ifs with h <;> simp [h]
      rw [habs]
    have hpi := Complex.conjLIE.toHomeomorph.preimage_interior (symmSector δ)
    change Complex.conjLIE.toHomeomorph ⁻¹' interior (symmSector δ) = interior (symmSector δ)
    rw [hpi, hsym_pre]
  have hd_harm : InnerProductSpace.HarmonicOnNhd d (interior (symmSector δ)) := by
    have hcomp := (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff
      Complex.conjLIE).mpr hharm
    rw [hconj_pre] at hcomp; exact fun z hz ↦ (hcomp z hz).sub (hharm z hz)
  have h1_mem : (1 : ℂ) ∈ interior (symmSector δ) := by simpa using hρ_mem 1 zero_lt_one
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (1 : ℂ) h1_mem
  set r : ℝ := min r₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hr₀ (by norm_num)
  have hr_sub : Metric.ball (1 : ℂ) r ⊆ interior (symmSector δ) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
  obtain ⟨F, hF_ana, hF_re⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (fun w hw ↦ hd_harm w (hr_sub hw))
  have hderivF_zero_real : ∀ t ∈ Set.Ioo (1 - r) (1 + r), deriv F (t : ℂ) = 0 := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1, min_le_right r₀ (1 / 2)]
    have ht_ball : (t : ℂ) ∈ Metric.ball (1 : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hF_deriv : HasDerivAt F (deriv F (t : ℂ)) (t : ℂ) :=
      (hF_ana (t : ℂ) ht_ball).differentiableAt.hasDerivAt
    have hre_deriv : HasDerivAt (fun s : ℝ ↦ (F (s : ℂ)).re) (deriv F (t : ℂ)).re t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ F (s : ℂ)) (deriv F (t : ℂ)) t := by
        simpa [Function.comp_def] using
          (hF_deriv.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
      simpa [Complex.reCLM_apply] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    have hre_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] fun s : ℝ ↦ (F (s : ℂ)).re := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hs_ball : (s : ℂ) ∈ Metric.ball (1 : ℂ) r := by
        rw [Metric.mem_ball, dist_eq_norm, show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [show (F (s : ℂ)).re = (fun z ↦ (F z).re) (s : ℂ) from rfl, hF_re hs_ball]; simp [d]
    have hre0 : (deriv F (t : ℂ)).re = 0 := by
      simpa using (hre_deriv.congr_of_eventuallyEq hre_ev).deriv.symm
    have hfderiv_eq : fderiv ℝ (fun w ↦ (F w).re) (t : ℂ) = fderiv ℝ d (t : ℂ) :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds ht_ball) fun w hw ↦ hF_re hw)
    have hLHS : fderiv ℝ (fun w ↦ (F w).re) (t : ℂ) Complex.I = -(deriv F (t : ℂ)).im := by
      have hfF := Complex.reCLM.hasFDerivAt.comp (t : ℂ) (hF_deriv.hasFDerivAt.restrictScalars ℝ)
      rw [show (fun w ↦ (F w).re) = (⇑Complex.reCLM ∘ F) from rfl, hfF.fderiv]
      simp [Complex.reCLM_apply]
    have hu_diff : DifferentiableAt ℝ u (t : ℂ) :=
      (hharm (t : ℂ) (hr_sub ht_ball)).1.differentiableAt two_ne_zero
    have hRHS : fderiv ℝ d (t : ℂ) Complex.I = 0 := by
      have hconj_diff : HasFDerivAt (fun w ↦ u (starRingEnd ℂ w))
          ((fderiv ℝ u (t : ℂ)).comp Complex.conjLIE.toLinearEquiv.toContinuousLinearMap)
          (t : ℂ) :=
        (show HasFDerivAt u (fderiv ℝ u (t : ℂ)) (Complex.conjLIE (t : ℂ)) by
          simpa using hu_diff.hasFDerivAt).comp (t : ℂ)
          Complex.conjLIE.toLinearEquiv.toContinuousLinearMap.hasFDerivAt
      have hd_fd : fderiv ℝ d (t : ℂ) =
          (fderiv ℝ u (t : ℂ)).comp Complex.conjLIE.toLinearEquiv.toContinuousLinearMap -
            fderiv ℝ u (t : ℂ) :=
        (hconj_diff.sub hu_diff.hasFDerivAt).fderiv
      rw [hd_fd, sub_apply, ContinuousLinearMap.comp_apply]
      change fderiv ℝ u (t : ℂ) (starRingEnd ℂ Complex.I) - fderiv ℝ u (t : ℂ) Complex.I = 0
      rw [Complex.conj_I, map_neg, hderivI t ht_pos]; ring
    exact Complex.ext (by simpa using hre0)
      (by
        have h := congrArg (fun f : ℂ →L[ℝ] ℝ ↦ f Complex.I) hfderiv_eq
        simp only [Complex.zero_im]; linarith)
  have hderivF_zero_ball : EqOn (deriv F) 0 (Metric.ball (1 : ℂ) r) := by
    refine hF_ana.deriv.eqOn_zero_of_preconnected_of_mem_closure
      (convex_ball (1 : ℂ) r).isPreconnected (Metric.mem_ball_self hr_pos) ?_
    rw [Metric.mem_closure_iff]; intro ε hε
    set δ₀ : ℝ := min (r / 2) (ε / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr_pos) (half_pos hε)
    refine ⟨((1 + δ₀ : ℝ) : ℂ), ⟨hderivF_zero_real _ ⟨by linarith [min_le_left (r / 2) (ε / 2)],
      by linarith [min_le_left (r / 2) (ε / 2)]⟩, fun h1 ↦ hδ₀_pos.ne' (by
        have hre := congrArg Complex.re h1
        simp only [Complex.one_re, Complex.ofReal_re] at hre
        linarith)⟩, ?_⟩
    rw [dist_eq_norm, show (1 : ℂ) - ((1 + δ₀ : ℝ) : ℂ) = ((-δ₀ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ₀_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have hF_const : ∀ w ∈ Metric.ball (1 : ℂ) r, F w = F 1 := fun w hw ↦
    ((convex_ball (1 : ℂ) r).is_const_of_fderivWithin_eq_zero
      (fun ξ hξ ↦ (hF_ana ξ hξ).differentiableAt.differentiableWithinAt) (fun ξ hξ ↦ by
        rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hξ)
            (hF_ana ξ hξ).differentiableAt,
          (hF_ana ξ hξ).differentiableAt.hasDerivAt.hasFDerivAt.fderiv,
          hderivF_zero_ball hξ]
        ext; simp) (Metric.mem_ball_self hr_pos) hw).symm
  have hd_zero_ball : d =ᶠ[𝓝 (1 : ℂ)] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with w hw
    have hw1 : (F w).re = d w := hF_re hw
    have hw2 : (F 1).re = d 1 := hF_re (Metric.mem_ball_self hr_pos)
    dsimp only [Pi.zero_apply]
    rw [← hw1, hF_const w hw, hw2]
    simp [d]
  have hd_ana : AnalyticOnNhd ℝ d (interior (symmSector δ)) :=
    fun z hz ↦ _root_.HarmonicAt.analyticAt (hd_harm z hz)
  exact fun z hz ↦ sub_eq_zero.mp (hd_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_interior_symmSector hδ0 hδπ) h1_mem hd_zero_ball hz)

/-- Any real-valued function harmonic on a neighborhood of $S(-\delta, \delta)$ ($0 < \delta \leq
\pi$) and weakly positive on $S(-\delta, \delta)$ is automatically conjugate-symmetric on
$S(-\delta, \delta)$. -/
theorem isSymmetricOnSector_of_isWeaklyPositive_harmonic {δ : ℝ} {u : ℂ → ℝ} (hδ0 : 0 < δ)
    (hδπ : δ ≤ Real.pi) (hwp : IsWeaklyPositiveOnSector u (-δ) δ)
    (hharm : InnerProductSpace.HarmonicOnNhd u (symmSector δ)) :
    IsSymmetricOnSector u (-δ) δ := by
  have hint := conj_eq_of_isWeaklyPositive_harmonicOnNhd_interior hδ0 hδπ hwp
    (hharm.mono interior_subset)
  rw [isSymmetricOnSector_iff]; intro z hz hz_conj
  rw [← symmSector_def] at hz hz_conj
  rcases lt_or_eq_of_le hδπ with hlt | rfl
  · obtain ⟨hz0, harg⟩ := mem_symmSector_iff.mp hz
    let γ : ℝ → ℂ := fun t ↦ (‖z‖ : ℂ) * Complex.exp (Complex.I * ((t * Complex.arg z : ℝ) : ℂ))
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_one : γ 1 = z := by simp [γ, mul_comm Complex.I]
    have hγ_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ interior (symmSector δ) := fun t ht ↦ by
      rw [interior_symmSector_eq_of_lt hlt]
      have harg_abs : |t * Complex.arg z| < δ := by
        rw [abs_mul, abs_of_pos ht.1]
        calc t * |Complex.arg z| ≤ t * δ := mul_le_mul_of_nonneg_left harg ht.1.le
          _ < 1 * δ := mul_lt_mul_of_pos_right ht.2 hδ0
          _ = δ := one_mul δ
      obtain ⟨h1, h2⟩ := abs_lt.mp harg_abs
      obtain ⟨_, harg_eq⟩ := norm_and_arg_polar (norm_pos_iff.mpr hz0) (θ := t * Complex.arg z)
        (by linarith [hlt]) (by linarith [hlt])
      exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz0).ne')
        (Complex.exp_ne_zero _), by rw [harg_eq]; exact h1, by rw [harg_eq]; exact h2⟩
    have ht1 : Tendsto (fun t ↦ u (γ t)) (𝓝[<] (1 : ℝ)) (𝓝 (u z)) := by
      have hu1 : ContinuousAt u (γ 1) := by rw [hγ_one]; exact (hharm z hz).1.continuousAt
      have hcomp1 : ContinuousAt (fun t ↦ u (γ t)) 1 :=
        ContinuousAt.comp (g := u) (f := γ) hu1 (hγ_cont.continuousAt (x := (1 : ℝ)))
      simpa [hγ_one] using hcomp1.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t ↦ u (starRingEnd ℂ (γ t))) (𝓝[<] (1 : ℝ))
        (𝓝 (u (starRingEnd ℂ z))) := by
      have hu2 : ContinuousAt u (starRingEnd ℂ (γ 1)) := by
        rw [hγ_one]; exact (hharm _ hz_conj).1.continuousAt
      have hcomp2 : ContinuousAt (fun t ↦ u (starRingEnd ℂ (γ t))) 1 :=
        ContinuousAt.comp (g := u) (f := fun t ↦ starRingEnd ℂ (γ t)) hu2
          ((continuous_conj.comp hγ_cont).continuousAt (x := (1 : ℝ)))
      simpa [hγ_one] using hcomp2.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (fun t ↦ u (starRingEnd ℂ (γ t))) =ᶠ[𝓝[<] (1 : ℝ)] fun t ↦ u (γ t) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; exact hint (γ t) (hγ_mem t ht)
    exact (tendsto_nhds_unique (ht2.congr' heq) ht1).symm
  · have hz_int : z ∈ interior (symmSector Real.pi) := by
      rw [interior_symmSector_eq_of_ge le_rfl]; exact (mem_symmSector_iff.mp hz).1
    exact (hint z hz_int).symm

/-- Core sector Poisson comparison for rotational monotonicity when $0 < \theta_1 < \theta_2$ and
$\theta_1 + \theta_2 < \delta \leq \pi$. -/
lemma lem_decreasing_of_sum_lt {δ : ℝ} {u : ℂ → ℝ} (hδπ : δ ≤ Real.pi)
    (hwp : IsWeaklyPositiveOnSector u (-δ) δ) (hsym : IsSymmetricOnSector u (-δ) δ)
    (hharm : InnerProductSpace.HarmonicOnNhd u (symmSector δ))
    (hgrowth : HasLogGrowthOnSector u (-δ) δ) {θ₁ θ₂ ρ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hsum : θ₁ + θ₂ < δ) (hρ : 0 < ρ) :
    u ((ρ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ))) ≤
      u ((ρ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) := by
  set θ₀ : ℝ := (θ₁ + θ₂) / 2
  have hθ₀_pos : 0 < θ₀ := by simp only [θ₀]; linarith
  have h2θ₀_lt : 2 * θ₀ < δ := by simp only [θ₀]; linarith
  have hθ₀_le_pi : θ₀ ≤ Real.pi := by linarith [Real.pi_pos]
  let r₁ : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * ((-θ₀ : ℝ) : ℂ)) * w
  let r₂ : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (θ₀ : ℂ)) * w
  let v : ℂ → ℝ := fun w ↦ u (r₁ w) - u (r₂ w)
  have hr₁_mem : ∀ w ∈ sector 0 θ₀, r₁ w ∈ symmSector δ ∧ ‖r₁ w‖ = ‖w‖ := fun w hw ↦ by
    obtain ⟨hw0, ha0, haθ₀⟩ := mem_sector_iff.mp hw
    have ha_eq : Complex.arg (r₁ w) = Complex.arg w - θ₀ := by
      simpa [r₁, sub_eq_add_neg] using arg_mul_exp_I hw0 (θ := -θ₀)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _) hw0,
      by rw [ha_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hr₂_mem : ∀ w ∈ sector 0 θ₀, r₂ w ∈ symmSector δ ∧ ‖r₂ w‖ = ‖w‖ := fun w hw ↦ by
    obtain ⟨hw0, ha0, haθ₀⟩ := mem_sector_iff.mp hw
    have ha_eq : Complex.arg (r₂ w) = Complex.arg w + θ₀ := arg_mul_exp_I hw0 (θ := θ₀)
      (by linarith [Real.pi_pos]) hθ₀_le_pi (by linarith [Real.pi_pos]) (by linarith)
    refine ⟨mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _) hw0,
      by rw [ha_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hv_harm : InnerProductSpace.HarmonicOnNhd v (sector 0 θ₀) := fun w hw ↦
    (harmonicAt_comp_analyticAt (hharm _ (hr₁_mem w hw).1)
      (analyticAt_const.mul analyticAt_id)).sub
      (harmonicAt_comp_analyticAt (hharm _ (hr₂_mem w hw).1)
        (analyticAt_const.mul analyticAt_id))
  have hv_growth : HasLogGrowthOnSector v 0 θ₀ := by
    obtain ⟨⟨C₁, R₀, hC₁, hR₀, hhi⟩, ⟨C₂, r₀, hC₂, hr₀, hr₀1, hlo⟩⟩ :=
      (hasLogGrowthOnSector_def u (-δ) δ).mp hgrowth
    rw [hasLogGrowthOnSector_def]
    refine ⟨⟨2 * C₁, R₀, by positivity, hR₀, fun w hw hR ↦ ?_⟩,
      ⟨2 * C₂, r₀, by positivity, hr₀, hr₀1, fun w hw hr ↦ ?_⟩⟩
    · have h1 := hhi _ (symmSector_def δ ▸ (hr₁_mem w hw).1) (by rwa [(hr₁_mem w hw).2])
      have h2 := hhi _ (symmSector_def δ ▸ (hr₂_mem w hw).1) (by rwa [(hr₂_mem w hw).2])
      rw [(hr₁_mem w hw).2] at h1; rw [(hr₂_mem w hw).2] at h2
      exact (abs_sub _ _).trans (by linarith)
    · have h1 := hlo _ (symmSector_def δ ▸ (hr₁_mem w hw).1) (by rwa [(hr₁_mem w hw).2])
      have h2 := hlo _ (symmSector_def δ ▸ (hr₂_mem w hw).1) (by rwa [(hr₂_mem w hw).2])
      rw [(hr₁_mem w hw).2] at h1; rw [(hr₂_mem w hw).2] at h2
      exact (abs_sub _ _).trans (by linarith)
  set α : ℝ := (θ₂ - θ₁) / 2
  have hα_pos : 0 < α := by simp only [α]; linarith
  have hα_lt : α < θ₀ := by simp only [α, θ₀]; linarith
  set w₀ : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))
  obtain ⟨_, hw₀_arg⟩ := norm_and_arg_polar hρ (θ := α)
    (by linarith [Real.pi_pos]) (by linarith)
  have hw₀_mem : w₀ ∈ sector 0 θ₀ := mem_sector_iff.mpr
    ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _),
      by rw [hw₀_arg]; exact hα_pos.le, by rw [hw₀_arg]; exact hα_lt.le⟩
  have hpoi := lem_poisson_integration_sector hθ₀_pos hθ₀_le_pi hw₀_mem
    (by rw [hw₀_arg]; exact hα_pos) (by rw [hw₀_arg]; exact hα_lt) hv_harm hv_growth
  have hint_z : w₀ ∈ interior (sector 0 θ₀) := by
    rw [interior_sector_zero_eq hθ₀_le_pi]
    exact ⟨(mem_sector_iff.mp hw₀_mem).1, by rw [hw₀_arg]; exact hα_pos,
      by rw [hw₀_arg]; exact hα_lt⟩
  obtain ⟨hker_nn, _, _⟩ := sectorKernels_nonneg_and_integrable hθ₀_pos hθ₀_le_pi hint_z
  have hlo_zero : ∀ t ∈ Set.Ioi (0 : ℝ), v (t : ℂ) = 0 := fun t ht ↦ by
    have hconj : r₁ (t : ℂ) = starRingEnd ℂ (r₂ (t : ℂ)) := by
      simp only [r₁, r₂, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
        Complex.ofReal_neg, neg_mul, mul_neg]
    have ht_mem : (t : ℂ) ∈ sector 0 θ₀ := mem_sector_iff.mpr
      ⟨Complex.ofReal_ne_zero.mpr ht.ne', by rw [Complex.arg_ofReal_of_nonneg ht.le],
        by rw [Complex.arg_ofReal_of_nonneg ht.le]; exact hθ₀_pos.le⟩
    dsimp only [v]
    have hsym_eq : u (starRingEnd ℂ (r₂ (t : ℂ))) = u (r₂ (t : ℂ)) :=
      (isSymmetricOnSector_iff.mp hsym _ (symmSector_def δ ▸ (hr₂_mem _ ht_mem).1)
        (hconj ▸ symmSector_def δ ▸ (hr₁_mem _ ht_mem).1)).symm
    rw [hconj, hsym_eq, sub_self]
  have hup_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ v (Complex.exp (Complex.I * (θ₀ : ℂ)) * (t : ℂ)) := fun t ht ↦ by
    have hr1_eq : r₁ (Complex.exp (Complex.I * (θ₀ : ℂ)) * (t : ℂ)) = (t : ℂ) := by
      simp only [r₁, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, mul_neg, neg_add_cancel,
        Complex.exp_zero, one_mul]
    have hr2_eq : r₂ (Complex.exp (Complex.I * (θ₀ : ℂ)) * (t : ℂ)) =
        (t : ℂ) * Complex.exp (Complex.I * ((2 * θ₀ : ℝ) : ℂ)) := by
      simp only [r₂, ← mul_assoc, ← Complex.exp_add]
      rw [mul_comm (t : ℂ)]; congr 2; push_cast; ring
    obtain ⟨hnorm2, harg2⟩ := norm_and_arg_polar ht (θ := 2 * θ₀)
      (by linarith [Real.pi_pos]) (by linarith)
    have hmem2 : (t : ℂ) * Complex.exp (Complex.I * ((2 * θ₀ : ℝ) : ℂ)) ∈ sector (-δ) δ :=
      mem_sector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (Complex.exp_ne_zero _),
        by rw [harg2]; linarith, by rw [harg2]; exact h2θ₀_lt.le⟩
    dsimp only [v]; rw [hr1_eq, hr2_eq, sub_nonneg]
    have hwp2 := (isWeaklyPositiveOnSector_iff.mp hwp) _ hmem2
    rwa [hnorm2] at hwp2
  have hv_nonneg : 0 ≤ v w₀ := by
    rw [hpoi.2.2]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    rw [hlo_zero t ht, mul_zero, zero_add]
    exact mul_nonneg (hker_nn t ht).2 (hup_nonneg t ht)
  have hr₁_w₀ : r₁ w₀ = starRingEnd ℂ ((ρ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) := by
    simp only [r₁, w₀, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    rw [mul_comm (ρ : ℂ) _, ← mul_assoc, ← Complex.exp_add, mul_comm (ρ : ℂ) _]
    congr 2; simp only [α, θ₀]; push_cast; ring
  have hr₂_w₀ : r₂ w₀ = (ρ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)) := by
    simp only [r₂, w₀]
    rw [mul_comm (ρ : ℂ) _, ← mul_assoc, ← Complex.exp_add, mul_comm (ρ : ℂ) _]
    congr 2; simp only [α, θ₀]; push_cast; ring
  have hθ₁_mem : (ρ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) ∈ sector (-δ) δ := by
    obtain ⟨_, harg1⟩ := norm_and_arg_polar hρ (θ := θ₁) (by linarith [Real.pi_pos]) (by linarith)
    exact mem_sector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
      (Complex.exp_ne_zero _), by rw [harg1]; linarith, by rw [harg1]; linarith⟩
  have hr₁_sym : u (r₁ w₀) = u ((ρ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) := by
    rw [hr₁_w₀]
    exact (isSymmetricOnSector_iff.mp hsym _ hθ₁_mem
      (hr₁_w₀ ▸ symmSector_def δ ▸ (hr₁_mem w₀ hw₀_mem).1)).symm
  dsimp only [v] at hv_nonneg; rw [hr₁_sym, hr₂_w₀, sub_nonneg] at hv_nonneg; exact hv_nonneg

/-- Pointwise rotational monotonicity for all angle pairs $0 \leq \theta_1 < \theta_2$ with
$\theta_1 + \theta_2 < \delta \leq \pi$. -/
theorem lem_decreasing_pair {δ : ℝ} {u : ℂ → ℝ} (hδπ : δ ≤ Real.pi)
    (hwp : IsWeaklyPositiveOnSector u (-δ) δ) (hsym : IsSymmetricOnSector u (-δ) δ)
    (hharm : InnerProductSpace.HarmonicOnNhd u (symmSector δ))
    (hgrowth : HasLogGrowthOnSector u (-δ) δ) {θ₁ θ₂ ρ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hsum : θ₁ + θ₂ < δ) (hρ : 0 < ρ) :
    u ((ρ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ))) ≤
      u ((ρ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) := by
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁_pos
  · obtain ⟨hnorm2, harg2⟩ := norm_and_arg_polar hρ (θ := θ₂)
      (by linarith [Real.pi_pos]) (by linarith)
    have hmem : (ρ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)) ∈ sector (-δ) δ :=
      mem_sector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _),
        by rw [harg2]; linarith, by rw [harg2]; linarith⟩
    have hwp2 := (isWeaklyPositiveOnSector_iff.mp hwp) _ hmem
    rw [hnorm2] at hwp2
    simpa using hwp2
  · exact lem_decreasing_of_sum_lt hδπ hwp hsym hharm hgrowth hθ₁_pos hθ₁₂ hsum hρ

/-- Lemma 7 (Section 3): any weakly positive, conjugate-symmetric
harmonic function on $S(\delta)$ with logarithmic growth is rotationally decreasing on
$[0, \delta / 2]$ (trivially for $\delta \leq 0$, and for all $\delta > 0$). -/
theorem lem_decreasing {δ : ℝ} {u : ℂ → ℝ}
    (hwp : IsWeaklyPositiveOnSector u (-δ) δ) (hsym : IsSymmetricOnSector u (-δ) δ)
    (hharm : InnerProductSpace.HarmonicOnNhd u (symmSector δ))
    (hgrowth : HasLogGrowthOnSector u (-δ) δ) :
    IsRotationallyDecreasingOn u (δ / 2) := by
  by_cases hδπ : δ ≤ Real.pi
  · rw [isRotationallyDecreasingOn_iff]
    intro ρ hρ θ₁ hθ₁ θ₂ hθ₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact lem_decreasing_pair hδπ hwp hsym hharm hgrowth hθ₁.1 hlt
        (by linarith [hθ₂.2]) hρ
  · push Not at hδπ
    obtain ⟨⟨C₁, R₀, hC₁, hR₀, hhi⟩, ⟨C₂, r₀, hC₂, hr₀, hr₀1, hlo⟩⟩ :=
      (hasLogGrowthOnSector_def u (-δ) δ).mp hgrowth
    set M₀ := max R₀ r₀⁻¹; have hM₀_gt1 : 1 < M₀ := hR₀.trans_le (le_max_left _ _)
    have hM₀_pos : 0 < M₀ := by linarith
    have hcp : IsCompact (Metric.closedBall (0 : ℂ) M₀ ∩ {z : ℂ | M₀⁻¹ ≤ ‖z‖}) :=
      (isCompact_closedBall (0 : ℂ) M₀).inter_right (isClosed_le continuous_const continuous_norm)
    have hsub_symm : Metric.closedBall (0 : ℂ) M₀ ∩ {z : ℂ | M₀⁻¹ ≤ ‖z‖} ⊆ symmSector δ :=
      fun z hz ↦ (symmSector_eq_compl_zero hδπ.le).symm ▸
        norm_pos_iff.mp ((inv_pos.mpr hM₀_pos).trans_le hz.2)
    obtain ⟨B₀, hB₀⟩ := (hcp.image_of_continuousOn
      (hharm.continuousOn.mono hsub_symm)).isBounded.exists_norm_le
    set B₁ : ℝ := max 0 B₀; set C_log : ℝ := max C₁ C₂
    have hC_log_pos : 0 < C_log := lt_of_lt_of_le hC₁ (le_max_left _ _)
    have hu_bound : ∀ z : ℂ, z ≠ 0 → |u z| ≤ B₁ + C_log * |Real.log ‖z‖| := fun z hz0 ↦ by
      have hz_mem : z ∈ sector (-δ) δ :=
        symmSector_def δ ▸ (symmSector_eq_compl_zero hδπ.le).symm ▸ hz0
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      by_cases hge : M₀ ≤ ‖z‖
      · have hln : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (hM₀_gt1.le.trans hge)
        refine (hhi z hz_mem ((le_max_left _ _).trans hge)).trans ?_; rw [abs_of_nonneg hln]
        linarith [le_max_left (0 : ℝ) B₀, mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hln]
      · by_cases hle : ‖z‖ ≤ M₀⁻¹
        · have hz_r₀ : ‖z‖ ≤ r₀ :=
            hle.trans (by rw [inv_le_comm₀ hM₀_pos hr₀]; exact le_max_right _ _)
          have h1 := hlo z hz_mem hz_r₀; rw [Real.log_inv] at h1
          have hln : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz_pos.le (hz_r₀.trans hr₀1.le)
          refine h1.trans ?_; rw [abs_of_nonpos hln]
          linarith [le_max_left (0 : ℝ) B₀,
            mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (neg_nonneg.mpr hln)]
        · push Not at hge hle
          have hb := hB₀ (u z) ⟨z, ⟨mem_closedBall_zero_iff.mpr hge.le, hle.le⟩, rfl⟩
          rw [Real.norm_eq_abs] at hb
          linarith [le_max_right (0 : ℝ) B₀,
            mul_nonneg hC_log_pos.le (abs_nonneg (Real.log ‖z‖))]
    let v : ℂ → ℝ := fun w ↦ u (Complex.exp w)
    have hv_harm : InnerProductSpace.HarmonicOnNhd v Set.univ := fun w _ ↦
      harmonicAt_comp_analyticAt
        (hharm _ ((symmSector_eq_compl_zero hδπ.le).symm ▸ Complex.exp_ne_zero w))
        (Complex.differentiable_exp.analyticAt w)
    have hv_bound : ∀ w : ℂ, |v w| ≤ B₁ + C_log * ‖w‖ := fun w ↦ by
      have h1 := hu_bound (Complex.exp w) (Complex.exp_ne_zero w)
      rw [Complex.norm_exp, Real.log_exp] at h1
      exact h1.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) hC_log_pos.le) B₁)
    obtain ⟨F, hF_ana, hF_re⟩ :=
      InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_univ_re_eq hv_harm
    have hF_diff : Differentiable ℂ F := fun w ↦ (hF_ana w trivial).differentiableAt
    have hderiv_bdd : ∀ z₀ : ℂ, ‖deriv F z₀‖ ≤ 4 * C_log := fun z₀ ↦ by
      have hR_le : ∀ R : ℝ, 1 ≤ R →
          ‖deriv F z₀‖ ≤ 2 * (B₁ + |v z₀| + C_log * ‖z₀‖) / R + 4 * C_log := fun R hR1 ↦ by
        have hR0 : 0 < R := by linarith
        let G : ℂ → ℂ := fun ζ ↦ F (z₀ + ζ) - F z₀
        have hG_diff : Differentiable ℂ G :=
          (hF_diff.comp (differentiable_const z₀ |>.add differentiable_id)).sub
            (differentiable_const _)
        set M_R : ℝ := B₁ + |v z₀| + C_log * (‖z₀‖ + 2 * R)
        have hMR_pos : 0 < M_R := by
          have hB₁_nn : 0 ≤ B₁ := le_max_left _ _
          nlinarith [norm_nonneg z₀, abs_nonneg (v z₀)]
        have hG_maps : Set.MapsTo G (Metric.ball 0 (2 * R)) {ξ : ℂ | ξ.re ≤ M_R} :=
          fun ζ hζ ↦ by
            have hζ_norm : ‖ζ‖ < 2 * R := by rwa [Metric.mem_ball, dist_zero_right] at hζ
            have hre_F : ∀ w, (F w).re = v w := fun w ↦ congrFun hF_re w
            simp only [Set.mem_ofPred_eq, G, Complex.sub_re, hre_F]
            have h1 := (abs_le.mp (hv_bound (z₀ + ζ))).2
            have h2 := neg_le_abs (v z₀)
            have hnorm_le : ‖z₀ + ζ‖ ≤ ‖z₀‖ + 2 * R :=
              (norm_add_le z₀ ζ).trans (by linarith [hζ_norm])
            have h3 := mul_le_mul_of_nonneg_left hnorm_le hC_log_pos.le
            linarith
        have hG_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖G ζ‖ ≤ 2 * M_R := fun ζ hζ ↦ by
          have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
          have hbc := Complex.borelCaratheodory_zero hMR_pos hG_diff.differentiableOn hG_maps
            (by positivity) (by rw [Metric.mem_ball, dist_zero_right, hζ_norm]; linarith)
            (by simp [G])
          rw [hζ_norm, show 2 * R - R = R by ring, mul_div_cancel_right₀ _ hR0.ne'] at hbc
          exact hbc
        have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0
          hG_diff.diffContOnCl hG_sph
        have hderiv_G0 : deriv G 0 = deriv F z₀ := by
          have h1 : HasDerivAt (fun ζ : ℂ ↦ F (z₀ + ζ)) (deriv F z₀) 0 := by
            simpa using! (hF_diff (z₀ + 0)).hasDerivAt.comp (0 : ℂ)
              ((hasDerivAt_id (0 : ℂ)).const_add z₀)
          exact (h1.sub_const (F z₀)).deriv
        rw [hderiv_G0] at hcauchy
        refine hcauchy.trans_eq ?_; dsimp only [M_R]; field_simp [hR0.ne']; ring
      have htend : Tendsto (fun R : ℝ ↦ 2 * (B₁ + |v z₀| + C_log * ‖z₀‖) / R + 4 * C_log)
          atTop (𝓝 (4 * C_log)) := by
        have hnum : Tendsto (fun _ : ℝ ↦ 2 * (B₁ + |v z₀| + C_log * ‖z₀‖))
            atTop (𝓝 (2 * (B₁ + |v z₀| + C_log * ‖z₀‖))) := tendsto_const_nhds
        simpa [zero_add] using (hnum.div_atTop tendsto_id).add tendsto_const_nhds
      exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hR_le⟩)
    have hd_diff : Differentiable ℂ (deriv F) := fun w ↦ (hF_ana w trivial).deriv.differentiableAt
    have hd_const : ∀ z : ℂ, deriv F z = deriv F 0 := fun z ↦
      hd_diff.apply_eq_apply_of_bounded
        (isBounded_iff_forall_norm_le.mpr ⟨4 * C_log, by rintro _ ⟨w, rfl⟩; exact hderiv_bdd w⟩)
        z 0
    set c : ℂ := deriv F 0
    have hv_deriv_y : ∀ x y : ℝ,
        HasDerivAt (fun θ : ℝ ↦ v ((x : ℂ) + (θ : ℂ) * Complex.I)) (-c.im) y := fun x y ↦ by
      have harg : HasDerivAt (fun θ : ℝ ↦ (x : ℂ) + (θ : ℂ) * Complex.I) Complex.I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
          (x : ℂ)
      have hF_y : HasDerivAt F c ((x : ℂ) + (y : ℂ) * Complex.I) := by
        rw [← hd_const ((x : ℂ) + (y : ℂ) * Complex.I)]; exact (hF_diff _).hasDerivAt
      simpa [show v = fun w ↦ (F w).re from funext fun w ↦ (congrFun hF_re w).symm] using!
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hF_y.comp y harg)
    have hc_im_zero : c.im = 0 := by
      let g : ℝ → ℝ := fun θ ↦ v ((0 : ℂ) + (θ : ℂ) * Complex.I) + c.im * θ
      have hg_deriv : ∀ θ : ℝ, deriv g θ = 0 := fun θ ↦ by
        have hsum : HasDerivAt (fun θ : ℝ ↦ v ((0 : ℂ) + (θ : ℂ) * Complex.I) + c.im * θ)
            (-c.im + c.im * 1) θ :=
          (hv_deriv_y 0 θ).add ((hasDerivAt_id θ).const_mul c.im)
        simpa [g] using hsum.deriv
      have hconst := is_const_of_deriv_eq_zero
        (fun θ ↦ ((hv_deriv_y 0 θ).add ((hasDerivAt_id θ).const_mul c.im)).differentiableAt)
        hg_deriv (2 * Real.pi) 0
      have hper : v (((0 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          v (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [v]
        rw [Complex.ofReal_zero, zero_add, zero_mul, add_zero, Complex.exp_zero,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
      simp only [Pi.add_apply, id_eq] at hconst
      rw [hper, mul_zero, add_zero] at hconst
      exact (mul_eq_zero.mp (by linarith : c.im * (2 * Real.pi) = 0)).resolve_right
        Real.two_pi_pos.ne'
    rw [isRotationallyDecreasingOn_iff]; intro ρ hρ θ₁ _ θ₂ _ _
    set x : ℝ := Real.log ρ
    have hconst : ∀ θ : ℝ, v ((x : ℂ) + (θ : ℂ) * Complex.I) = v (x : ℂ) := fun θ ↦ by
      simpa using is_const_of_deriv_eq_zero (fun y ↦ (hv_deriv_y x y).differentiableAt)
        (fun y ↦ by rw [(hv_deriv_y x y).deriv, hc_im_zero, neg_zero]) θ 0
    have heval : ∀ θ : ℝ, u ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = v (x : ℂ) :=
      fun θ ↦ by
        rw [← Real.exp_log hρ, Complex.ofReal_exp, ← Complex.exp_add, mul_comm Complex.I,
          ← hconst θ]
    dsimp only; rw [heval θ₂, heval θ₁]

/-- For $\delta < \pi$ and $0 < \gamma < \delta / 2$, any weakly positive,
conjugate-symmetric harmonic function on $S(\delta)$ with logarithmic growth makes
$\varphi_\gamma$ non-negative on the polar rectangle $R(\delta, \gamma)$. -/
theorem phiGamma_nonneg_on_polarRect {δ γ : ℝ} {u : ℂ → ℝ} (hδπ : δ < Real.pi)
    (hγ0 : 0 < γ) (hγ_half : γ < δ / 2) (hwp : IsWeaklyPositiveOnSector u (-δ) δ)
    (hsym : IsSymmetricOnSector u (-δ) δ)
    (hharm : InnerProductSpace.HarmonicOnNhd u (symmSector δ))
    (hgrowth : HasLogGrowthOnSector u (-δ) δ) :
    ∀ z ∈ polarRect δ γ, 0 ≤ phiGamma u γ z := by
  have hδ0 : 0 < δ := by linarith
  intro z hz
  obtain ⟨ρ, ⟨hρ1, _⟩, θ, ⟨hθ1, hθ2⟩, rfl⟩ := mem_polarRect_iff.mp hz
  have hρ0 : 0 < ρ := (Real.exp_pos (-δ)).trans_le hρ1
  rw [phiGamma_def, sub_nonneg, show Complex.exp (Complex.I * (γ : ℂ)) *
      ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (ρ : ℂ) * Complex.exp (Complex.I * ((θ + γ : ℝ) : ℂ)) by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring]
  by_cases hθ_neg : θ < 0
  · set θ' : ℝ := -θ
    have hθ'_pos : 0 < θ' := neg_pos.mpr hθ_neg
    have hθ'_le : θ' ≤ γ / 2 := by simp only [θ']; linarith
    have hmem_pos : (ρ : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)) ∈ sector (-δ) δ := by
      obtain ⟨_, harg⟩ := norm_and_arg_polar hρ0 (θ := θ')
        (by linarith [Real.pi_pos]) (by linarith)
      exact mem_sector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
        (Complex.exp_ne_zero _), by rw [harg]; linarith, by rw [harg]; linarith⟩
    have hmem_neg : (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ sector (-δ) δ := by
      obtain ⟨_, harg⟩ := norm_and_arg_polar hρ0 (θ := θ)
        (by linarith [Real.pi_pos]) (by linarith)
      exact mem_sector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
        (Complex.exp_ne_zero _), by rw [harg]; linarith, by rw [harg]; linarith⟩
    have hconj : starRingEnd ℂ ((ρ : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) =
        (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]; congr 2; simp only [θ']; push_cast; ring
    have hsym_eq : u ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        u ((ρ : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) := by
      rw [← hconj]; exact (isSymmetricOnSector_iff.mp hsym _ hmem_pos (hconj ▸ hmem_neg)).symm
    rw [hsym_eq]
    rcases eq_or_lt_of_le (by linarith : θ' ≤ θ + γ) with heq | hlt
    · rw [heq]
    · exact lem_decreasing_pair hδπ.le hwp hsym hharm hgrowth hθ'_pos.le hlt
        (by simp only [θ']; linarith) hρ0
  · push Not at hθ_neg
    rcases lt_or_eq_of_le hθ2 with hθ_lt | rfl
    · exact lem_decreasing_pair hδπ.le hwp hsym hharm hgrowth hθ_neg
        (by linarith) (by linarith) hρ0
    · set θ_top : ℝ := (δ - γ) / 2
      have hθ_top_pos : 0 < θ_top := by simp only [θ_top]; linarith
      let f₁ : ℝ → ℂ := fun t ↦ (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      let f₂ : ℝ → ℂ := fun t ↦ (ρ : ℂ) * Complex.exp (Complex.I * ((t + γ : ℝ) : ℂ))
      have hf₁_mem : f₁ θ_top ∈ symmSector δ := by
        obtain ⟨_, harg⟩ := norm_and_arg_polar hρ0 (θ := θ_top)
          (by linarith [Real.pi_pos]) (by simp only [θ_top]; linarith)
        exact mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
          (Complex.exp_ne_zero _),
          by rw [harg, abs_of_pos hθ_top_pos]; simp only [θ_top]; linarith⟩
      have hf₂_mem : f₂ θ_top ∈ symmSector δ := by
        obtain ⟨_, harg⟩ := norm_and_arg_polar hρ0 (θ := θ_top + γ)
          (by linarith [Real.pi_pos]) (by simp only [θ_top]; linarith)
        exact mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
          (Complex.exp_ne_zero _),
          by rw [harg, abs_of_pos (by linarith)]; simp only [θ_top]; linarith⟩
      have ht1 : Tendsto (fun t ↦ u (f₁ t)) (𝓝[<] θ_top) (𝓝 (u (f₁ θ_top))) :=
        ((hharm _ hf₁_mem).1.continuousAt.comp
          (by fun_prop : Continuous f₁).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun t ↦ u (f₂ t)) (𝓝[<] θ_top) (𝓝 (u (f₂ θ_top))) :=
        ((hharm _ hf₂_mem).1.continuousAt.comp
          (by fun_prop : Continuous f₂).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[<] θ_top, u (f₂ t) ≤ u (f₁ t) := by
        filter_upwards [Ioo_mem_nhdsLT hθ_top_pos] with t ht
        exact lem_decreasing_pair hδπ.le hwp hsym hharm hgrowth ht.1.le (by linarith)
          (by linarith [ht.2, show θ_top = (δ - γ) / 2 from rfl]) hρ0
      exact le_of_tendsto_of_tendsto ht2 ht1 hev

/-! ### Polar-Rectangle Comparison and Integral Representation of $\varphi_\gamma$ -/

/-- Lemma 12 (Section 4.1): polar-rectangle comparison. For
$\eta \in (0, 1/2)$, there exists $c_\eta > 0$ depending only on $\eta$ such that
$\varphi_{\eta\delta}(1)$ is bounded below by $c_\eta \inf_{\rho \in [e^{-\delta}, e^\delta]}$
$\varphi_{\eta\delta}(\rho e^{i(\delta - \eta\delta)/2})$ whenever $u$ is weakly positive,
symmetric, harmonic, and of logarithmic growth on $S(\delta)$ ($\delta \in (0, \pi)$). -/
theorem lem_vp_compare {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ cη : ℝ, 0 < cη ∧
      ∀ {δ : ℝ} {u : ℂ → ℝ} {m : ℝ},
        0 < δ → δ < Real.pi →
        IsWeaklyPositiveOnSector u (-δ) δ →
        IsSymmetricOnSector u (-δ) δ →
        InnerProductSpace.HarmonicOnNhd u (symmSector δ) →
        HasLogGrowthOnSector u (-δ) δ →
        (∀ ρ ∈ Set.Icc (Real.exp (-δ)) (Real.exp δ),
          m ≤ phiGamma u (η * δ)
            ((ρ : ℂ) * Complex.exp (Complex.I * (((δ - η * δ) / 2 : ℝ) : ℂ)))) →
        cη * m ≤ phiGamma u (η * δ) 1 := by
  obtain ⟨cη, hcη, hhits⟩ := obs_B_motion_hits_side hη0 hη_half
  refine ⟨cη, hcη, fun {δ u m} hδ0 hδπ hwp hsym hharm hgrowth hm ↦ ?_⟩
  set γ : ℝ := η * δ; have hγ0 : 0 < γ := mul_pos hη0 hδ0
  have hγ_half : γ < δ / 2 := by simp only [γ]; nlinarith
  have hnonneg := phiGamma_nonneg_on_polarRect hδπ hγ0 hγ_half hwp hsym hharm hgrowth
  have h1_rect : (1 : ℂ) ∈ polarRect δ γ := mem_polarRect_iff.mpr
    ⟨1, ⟨(Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0)).le, (Real.one_lt_exp_iff.mpr hδ0).le⟩,
      0, ⟨by linarith, by linarith⟩, by simp⟩
  by_cases hm0 : m ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hcη.le hm0).trans (hnonneg 1 h1_rect)
  · push Not at hm0
    let W := ProbabilityTheory.piGluedWienerProcess (Fin 2)
    let P := ProbabilityTheory.piGluedWienerMeasure (Fin 2)
    have hW := ProbabilityTheory.isIndepBrownian_piGluedWienerProcess (Fin 2)
    obtain ⟨W', hW'_ind, hB'_cont, hB'_zero, hB'_meas, _, _⟩ :=
      exists_clean_planarDisplacedBM hW 1
    set U : Set ℂ := interior (polarRect δ γ)
    have hlo_gt : -Real.pi < -γ / 2 := by linarith
    have hhi_lt : (δ - γ) / 2 < Real.pi := by linarith
    have hint_eq : U =
        {z : ℂ | z ≠ 0 ∧ -γ / 2 < Complex.arg z ∧ Complex.arg z < (δ - γ) / 2} ∩
          {z : ℂ | Real.exp (-δ) < ‖z‖ ∧ ‖z‖ < Real.exp δ} := by
      rw [show U = interior (polarRect δ γ) from rfl,
        polarRect_eq_sector_inter hlo_gt hhi_lt, interior_inter,
        interior_sector_eq hlo_gt hhi_lt, interior_annulus_eq (Real.exp_pos (-δ))]
    have h1_memU : (1 : ℂ) ∈ U := by
      rw [hint_eq]
      exact ⟨⟨one_ne_zero, by rw [Complex.arg_one]; linarith, by rw [Complex.arg_one]; linarith⟩,
        by simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0),
        by simpa using Real.one_lt_exp_iff.mpr hδ0⟩
    have hcl_sub : closure U ⊆ polarRect δ γ :=
      (isCompact_polarRect δ γ).isClosed.closure_subset_iff.mpr interior_subset
    have hharm_rect : InnerProductSpace.HarmonicOnNhd (phiGamma u γ) (polarRect δ γ) := by
      intro w hw
      obtain ⟨ρ, ⟨hρ1, _⟩, θ, ⟨hθ1, hθ2⟩, rfl⟩ := mem_polarRect_iff.mp hw
      have hρ0 : 0 < ρ := (Real.exp_pos (-δ)).trans_le hρ1
      obtain ⟨_, harg1⟩ := norm_and_arg_polar hρ0 (θ := θ) (by linarith) (by linarith)
      have hw_mem : (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ symmSector δ :=
        mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
          (Complex.exp_ne_zero _), by rw [harg1]; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hrot_eq : Complex.exp (Complex.I * (γ : ℂ)) *
          ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ : ℂ) * Complex.exp (Complex.I * ((θ + γ : ℝ) : ℂ)) := by
        rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
      obtain ⟨_, harg2⟩ := norm_and_arg_polar hρ0 (θ := θ + γ) (by linarith) (by linarith)
      have hrot_mem : Complex.exp (Complex.I * (γ : ℂ)) *
          ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ symmSector δ := by
        rw [hrot_eq]
        exact mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
          (Complex.exp_ne_zero _), by rw [harg2]; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hsub := (hharm _ hw_mem).sub
        (harmonicAt_comp_analyticAt (hharm _ hrot_mem) (analyticAt_const.mul analyticAt_id))
      rw [show phiGamma u γ = u - fun w ↦ u (Complex.exp (Complex.I * (γ : ℂ)) * w) from
        funext (phiGamma_def u γ)]
      exact hsub
    have hexp := integral_stopped_planarDisplacedBM_eq hW'_ind isOpen_interior
      ((isCompact_polarRect δ γ).isBounded.subset interior_subset) h1_memU
      (hharm_rect.mono hcl_sub)
    let S_top : Set (Fin 2 → ℕ → C(unitInterval, ℝ)) :=
      {ω | Complex.arg (exitPt 1 W' U ω) = (δ - γ) / 2}
    have hS_meas : MeasurableSet S_top := (measurableSet_singleton ((δ - γ) / 2)).preimage
      (Complex.measurable_arg.comp (hB'_meas isOpen_interior))
    have hmem_rect : ∀ ω, exitPt 1 W' U ω ∈ polarRect δ γ := fun ω ↦ hcl_sub <|
      mem_closure_of_le_firstExitTime (hB'_cont ω)
        (subset_closure (by rw [hB'_zero ω]; exact h1_memU)) (coe_untopD_zero_le _)
    have hpt_le : ∀ ω, S_top.indicator (fun _ ↦ m) ω ≤ phiGamma u γ (exitPt 1 W' U ω) :=
      fun ω ↦ by
        by_cases hω : ω ∈ S_top
        · rw [Set.indicator_of_mem hω]
          obtain ⟨ρ, hρ, θ, ⟨hθ1, hθ2⟩, hpolar⟩ := mem_polarRect_iff.mp (hmem_rect ω)
          have hρ0 : 0 < ρ := (Real.exp_pos (-δ)).trans_le hρ.1
          obtain ⟨_, harg⟩ := norm_and_arg_polar hρ0 (θ := θ) (by linarith) (by linarith)
          change Complex.arg (exitPt 1 W' U ω) = (δ - γ) / 2 at hω
          rw [hpolar, harg] at hω; rw [hpolar, hω]; exact hm ρ hρ
        · rw [Set.indicator_of_notMem hω]; exact hnonneg _ (hmem_rect ω)
    obtain ⟨M₀, hM₀⟩ := ((isCompact_polarRect δ γ).image_of_continuousOn
      hharm_rect.continuousOn).isBounded.exists_norm_le
    have hint_phi : Integrable (fun ω ↦ phiGamma u γ (exitPt 1 W' U ω)) P :=
      Integrable.of_bound
        ((continuousOn_iff_continuous_domRestrict.mp hharm_rect.continuousOn).measurable.comp
          (Measurable.subtype_mk (h := hmem_rect)
            (hB'_meas isOpen_interior))).aestronglyMeasurable
        M₀ (Filter.Eventually.of_forall fun ω ↦ hM₀ _ ⟨_, hmem_rect ω, rfl⟩)
    have hle_int : P.real S_top * m ≤ phiGamma u γ 1 := by
      have h1 := integral_mono ((integrable_const m).indicator hS_meas) hint_phi hpt_le
      rw [integral_indicator_const m hS_meas, smul_eq_mul, hexp] at h1; exact h1
    have hprob := hhits hW'_ind hδ0 (by linarith)
    change cη ≤ P.real S_top at hprob
    exact (mul_le_mul_of_nonneg_right hprob hm0.le).trans hle_int

private def rotConjLIE (τ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := Complex.exp (Complex.I * (τ : ℂ)) * starRingEnd ℂ w
  invFun w := Complex.exp (Complex.I * (τ : ℂ)) * starRingEnd ℂ w
  left_inv w := by
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [← mul_assoc, ← Complex.exp_add]; simp
  right_inv w := by
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [← mul_assoc, ← Complex.exp_add]; simp
  map_add' w₁ w₂ := by rw [map_add, mul_add]
  map_smul' r w := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply]; ring
  norm_map' w := by
    change ‖Complex.exp (Complex.I * (τ : ℂ)) * starRingEnd ℂ w‖ = ‖w‖
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]

/-- Lemma 13 (Section 4.2): sector Poisson integral
representation for the angular difference $\varphi_\gamma(z)$ at
$z = \rho e^{i(\tau - \gamma)/2}$ ($0 < \tau < \pi$, $0 < \gamma < \tau / 2$). -/
theorem lem_IntFormForDiff {τ γ : ℝ} (hτ0 : 0 < τ) (hτπ : τ < Real.pi) (hγ0 : 0 < γ)
    (hγ_half : γ < τ / 2) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (sector 0 τ))
    (hgrowth : HasLogGrowthOnSector u 0 τ) {ρ : ℝ} (hρ : 0 < ρ) :
    let z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (((τ - γ) / 2 : ℝ) : ℂ))
    IntegrableOn (fun t : ℝ ↦ (u (t : ℂ) - u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ))) *
      poissonSectorKernel z (τ / 2) t) (Set.Ioi 0) volume ∧
      phiGamma u γ z = ∫ t in Set.Ioi (0 : ℝ),
        (u (t : ℂ) - u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ))) *
          poissonSectorKernel z (τ / 2) t := by
  intro z
  have hτ2_pos : 0 < τ / 2 := half_pos hτ0; have hτ2_le : τ / 2 ≤ Real.pi := by linarith
  have hz_arg_pos : 0 < (τ - γ) / 2 := by linarith
  have hz_arg_lt : (τ - γ) / 2 < τ / 2 := by linarith
  obtain ⟨_, hz_arg⟩ := norm_and_arg_polar hρ (θ := (τ - γ) / 2)
    (by linarith [Real.pi_pos]) (by linarith)
  have hz_mem : z ∈ sector 0 (τ / 2) := mem_sector_iff.mpr
    ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _),
      by rw [hz_arg]; exact hz_arg_pos.le, by rw [hz_arg]; exact hz_arg_lt.le⟩
  have hpoi1 := lem_poisson_integration_sector hτ2_pos hτ2_le hz_mem
    (by rw [hz_arg]; exact hz_arg_pos) (by rw [hz_arg]; exact hz_arg_lt)
    (hu.mono (sector_subset_sector le_rfl (by linarith))) (hgrowth.mono le_rfl (by linarith))
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotConjLIE τ
  have he_app : ∀ w : ℂ, e w = Complex.exp (Complex.I * (τ : ℂ)) * starRingEnd ℂ w :=
    fun _ ↦ rfl
  have he_map : ∀ w ∈ sector 0 (τ / 2), e w ∈ sector 0 τ ∧ ‖e w‖ = ‖w‖ := fun w hw ↦ by
    obtain ⟨hw0, ha0, ha_half⟩ := mem_sector_iff.mp hw
    have ha_lt_pi : Complex.arg w < Real.pi := by linarith
    have harg_conj : Complex.arg (starRingEnd ℂ w) = -Complex.arg w := by
      rw [Complex.arg_conj, ite_eq_right]; exact fun h ↦ absurd h ha_lt_pi.ne
    have harg_ew : Complex.arg (e w) = τ - Complex.arg w := by
      rw [he_app, arg_mul_exp_I (by simp [hw0]) (by linarith [Real.pi_pos]) hτπ.le
        (by rw [harg_conj]; linarith [Real.pi_pos]) (by rw [harg_conj]; linarith), harg_conj]
      ring
    exact ⟨mem_sector_iff.mpr ⟨(e.map_ne_zero_iff).mpr hw0, by rw [harg_ew]; linarith,
      by rw [harg_ew]; linarith⟩, e.norm_map w⟩
  let v : ℂ → ℝ := fun w ↦ u (e w)
  have hv_harm : InnerProductSpace.HarmonicOnNhd v (sector 0 (τ / 2)) := fun w hw ↦
    (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff e).mpr (hu _ (he_map w hw).1)
  have hv_growth : HasLogGrowthOnSector v 0 (τ / 2) := by
    obtain ⟨⟨C₁, R₀, hC₁, hR₀, hhi⟩, ⟨C₂, r₀, hC₂, hr₀, hr₀1, hlo⟩⟩ :=
      (hasLogGrowthOnSector_def u 0 τ).mp hgrowth
    rw [hasLogGrowthOnSector_def]
    refine ⟨⟨C₁, R₀, hC₁, hR₀, fun w hw hR ↦ ?_⟩,
      ⟨C₂, r₀, hC₂, hr₀, hr₀1, fun w hw hr ↦ ?_⟩⟩
    · have h := hhi (e w) (he_map w hw).1 (by rwa [(he_map w hw).2])
      rwa [(he_map w hw).2] at h
    · have h := hlo (e w) (he_map w hw).1 (by rwa [(he_map w hw).2])
      rwa [(he_map w hw).2] at h
  have hpoi2 := lem_poisson_integration_sector hτ2_pos hτ2_le hz_mem
    (by rw [hz_arg]; exact hz_arg_pos) (by rw [hz_arg]; exact hz_arg_lt) hv_harm hv_growth
  have he_z : e z = Complex.exp (Complex.I * (γ : ℂ)) * z := by
    rw [he_app]; dsimp only [z]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    calc Complex.exp (Complex.I * (τ : ℂ)) *
          ((ρ : ℂ) * Complex.exp (-Complex.I * (((τ - γ) / 2 : ℝ) : ℂ)))
        = (ρ : ℂ) * (Complex.exp (Complex.I * (τ : ℂ)) *
            Complex.exp (-Complex.I * (((τ - γ) / 2 : ℝ) : ℂ))) := by ring
      _ = (ρ : ℂ) * Complex.exp (Complex.I * ((γ : ℂ) + (((τ - γ) / 2 : ℝ) : ℂ))) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = Complex.exp (Complex.I * (γ : ℂ)) *
            ((ρ : ℂ) * Complex.exp (Complex.I * (((τ - γ) / 2 : ℝ) : ℂ))) := by
            rw [mul_add, Complex.exp_add]; ring
  have he_lo : ∀ t : ℝ, e (t : ℂ) = Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ) := fun t ↦ by
    rw [he_app, Complex.conj_ofReal]
  have he_up : ∀ t : ℝ,
      e (Complex.exp (Complex.I * ((τ / 2 : ℝ) : ℂ)) * (t : ℂ)) =
        Complex.exp (Complex.I * ((τ / 2 : ℝ) : ℂ)) * (t : ℂ) := fun t ↦ by
    rw [he_app, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hint_sub : IntegrableOn (fun t : ℝ ↦
      (u (t : ℂ) - u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ))) *
        poissonSectorKernel z (τ / 2) t) (Set.Ioi 0) volume := by
    have h2 : IntegrableOn (fun t : ℝ ↦
        poissonSectorKernel z (τ / 2) t * u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ)))
        (Set.Ioi 0) volume := by simpa [v, he_lo] using hpoi2.1
    rw [show (fun t : ℝ ↦ (u (t : ℂ) - u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ))) *
          poissonSectorKernel z (τ / 2) t) = fun t : ℝ ↦
          poissonSectorKernel z (τ / 2) t * u (t : ℂ) -
            poissonSectorKernel z (τ / 2) t * u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ)) by
      ext t; ring]
    exact hpoi1.1.sub h2
  refine ⟨hint_sub, ?_⟩
  rw [phiGamma_def, hpoi1.2.2, ← he_z]
  change (∫ t in Set.Ioi (0 : ℝ), _) - v z = _
  rw [hpoi2.2.2]
  simp only [v, he_lo, he_up]
  have hf1 : IntegrableOn (fun t : ℝ ↦
      poissonSectorKernel z (τ / 2) t * u (t : ℂ) +
      poissonSectorUpperKernel z (τ / 2) t *
        u (Complex.exp (Complex.I * ((τ / 2 : ℝ) : ℂ)) * (t : ℂ))) (Set.Ioi 0) volume :=
    hpoi1.1.add hpoi1.2.1
  have hf2_1 : IntegrableOn (fun t : ℝ ↦ poissonSectorKernel z (τ / 2) t *
      u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ))) (Set.Ioi 0) volume := by
    simpa [v, he_lo] using hpoi2.1
  have he_up' : ∀ t : ℝ,
      e (Complex.exp (Complex.I * ((τ : ℂ) / 2)) * (t : ℂ)) =
        Complex.exp (Complex.I * ((τ : ℂ) / 2)) * (t : ℂ) := fun t ↦ by
    simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using he_up t
  have hf2_2 : IntegrableOn (fun t : ℝ ↦ poissonSectorUpperKernel z (τ / 2) t *
      u (Complex.exp (Complex.I * ((τ / 2 : ℝ) : ℂ)) * (t : ℂ))) (Set.Ioi 0) volume := by
    simpa [v, he_up', Complex.ofReal_div, Complex.ofReal_ofNat] using hpoi2.2.1
  have hf2 : IntegrableOn (fun t : ℝ ↦
      poissonSectorKernel z (τ / 2) t * u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ)) +
      poissonSectorUpperKernel z (τ / 2) t *
        u (Complex.exp (Complex.I * ((τ / 2 : ℝ) : ℂ)) * (t : ℂ))) (Set.Ioi 0) volume :=
    hf2_1.add hf2_2
  rw [← MeasureTheory.integral_sub hf1 hf2]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-! ### Sector Poisson Kernel Bounds and Lower Bound via $H_{M,\delta}(s)$ -/

/-- For $\tau \in (0, \pi)$, $t > 0$, and $z \in \mathbb{C} \setminus \{0\}$ with
$\arg(z) \in (0, \tau)$, the sector Poisson kernel $P_{z,\tau}(t)$ is non-negative. -/
theorem poissonSectorKernel_nonneg {z : ℂ} {τ t : ℝ} (hτ0 : 0 < τ) (hτπ : τ < Real.pi)
    (ht : 0 < t) (hz_ne : z ≠ 0) (harg0 : 0 < Complex.arg z) (hargτ : Complex.arg z < τ) :
    0 ≤ poissonSectorKernel z τ t := by
  have hz_int : z ∈ interior (sector 0 τ) := by
    rw [interior_sector_zero_eq hτπ.le]; exact ⟨hz_ne, harg0, hargτ⟩
  exact ((sectorKernels_nonneg_and_integrable hτ0 hτπ.le hz_int).1 t ht).1

/-- Radial scaling identity for the sector Poisson kernel: for $\sigma > 0$ and $t > 0$,
$P_{z,\tau}(t) = \sigma^{-1} P_{z/\sigma, \tau}(t/\sigma)$. -/
theorem poissonSectorKernel_scaling {z : ℂ} {τ t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    poissonSectorKernel z τ t =
      σ⁻¹ * poissonSectorKernel (z / (σ : ℂ)) τ (t / σ) := by
  rw [poissonSectorKernel_def, poissonSectorKernel_def]; dsimp only
  set g : ℝ := Real.pi / τ
  have hz_cpow : (z / (σ : ℂ)) ^ (g : ℂ) = ((σ⁻¹ ^ g : ℝ) : ℂ) * z ^ (g : ℂ) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, ofReal_mul_cpow (inv_pos.mpr hσ)]
  have ht_cpow : ((t / σ : ℝ) : ℂ) ^ (g : ℂ) = ((σ⁻¹ ^ g : ℝ) : ℂ) * (t : ℂ) ^ (g : ℂ) := by
    rw [show ((t / σ : ℝ) : ℂ) = ((σ⁻¹ : ℝ) : ℂ) * (t : ℂ) by push_cast; ring,
      ofReal_mul_cpow (inv_pos.mpr hσ)]
  have him_div : ((z / (σ : ℂ)) ^ (g : ℂ)).im = σ⁻¹ ^ g * (z ^ (g : ℂ)).im := by
    rw [hz_cpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hnorm_div : ‖(z / (σ : ℂ)) ^ (g : ℂ) - ((t / σ : ℝ) : ℂ) ^ (g : ℂ)‖ ^ 2 =
      (σ⁻¹ ^ g) ^ 2 * ‖z ^ (g : ℂ) - (t : ℂ) ^ (g : ℂ)‖ ^ 2 := by
    rw [hz_cpow, ht_cpow, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hσ.le) g), mul_pow]
  have ht_rpow : (t / σ) ^ (g - 1) = σ⁻¹ ^ (g - 1) * t ^ (g - 1) := by
    rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (inv_nonneg.mpr hσ.le) ht.le]
  have hσ_rpow_ne : σ⁻¹ ^ g ≠ 0 := (Real.rpow_pos_of_pos (inv_pos.mpr hσ) g).ne'
  have hσ_combine : σ⁻¹ * (σ⁻¹ ^ (g - 1) * σ⁻¹ ^ g) = (σ⁻¹ ^ g) ^ 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (inv_pos.mpr hσ), Real.rpow_neg_one]
    field_simp [hσ.ne', hσ_rpow_ne]
  rw [him_div, hnorm_div, ht_rpow]
  calc g * t ^ (g - 1) * (z ^ (g : ℂ)).im / (Real.pi * ‖z ^ (g : ℂ) - (t : ℂ) ^ (g : ℂ)‖ ^ 2)
      = ((σ⁻¹ ^ g) ^ 2 * (g * t ^ (g - 1) * (z ^ (g : ℂ)).im)) /
          ((σ⁻¹ ^ g) ^ 2 * (Real.pi * ‖z ^ (g : ℂ) - (t : ℂ) ^ (g : ℂ)‖ ^ 2)) := by
            rw [mul_div_mul_left _ _ (pow_ne_zero 2 hσ_rpow_ne)]
    _ = σ⁻¹ * (g * (σ⁻¹ ^ (g - 1) * t ^ (g - 1)) * (σ⁻¹ ^ g * (z ^ (g : ℂ)).im) /
          (Real.pi * ((σ⁻¹ ^ g) ^ 2 * ‖z ^ (g : ℂ) - (t : ℂ) ^ (g : ℂ)‖ ^ 2))) := by
            rw [← hσ_combine]; ring

private lemma lem_Ratio_PKernel_and_ts_of_bound {η B : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ cη : ℝ, 0 < cη ∧
      ∀ {M τ s t ρ α : ℝ},
        1 ≤ M → 0 < τ → τ < Real.pi → 0 < s → s < 1 → M⁻¹ ≤ t → t ≤ M →
        α * (2 * Real.pi / τ) ≤ B → Real.exp (-α) ≤ ρ → ρ ≤ Real.exp α →
        let z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (((τ - η * τ) / 2 : ℝ) : ℂ))
        cη * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s)) ≤
          t ^ (1 + s) * poissonSectorKernel z (τ / 2) t := by
  set cη : ℝ := Real.exp (-B) * Real.sin (Real.pi * η) / 2
  have hsin_pos : 0 < Real.sin (Real.pi * η) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hη0) (by nlinarith [Real.pi_pos])
  refine ⟨cη, div_pos (mul_pos (Real.exp_pos _) hsin_pos) two_pos, ?_⟩
  intro M τ s t ρ α hM hτ0 hτπ hs0 hs1 ht_lo ht_hi hαB hρ_lo hρ_hi
  dsimp only; set γ : ℝ := η * τ; set z₀ : ℂ := Complex.exp (Complex.I * (((τ - γ) / 2 : ℝ) : ℂ))
  have hρ_pos : 0 < ρ := (Real.exp_pos (-α)).trans_le hρ_lo
  have ht_pos : 0 < t := (inv_pos.mpr (by linarith)).trans_le ht_lo
  have hscale := poissonSectorKernel_scaling (z := (ρ : ℂ) * z₀) (τ := τ / 2) (t := t) (σ := ρ)
    ht_pos hρ_pos
  rw [mul_div_cancel_left₀ z₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')] at hscale
  set u : ℝ := t / ρ; have hu_pos : 0 < u := div_pos ht_pos hρ_pos
  set g : ℝ := Real.pi / (τ / 2); have hg_eq : g = 2 * Real.pi / τ := by simp only [g]; ring
  have hg_pos : 0 < g := div_pos Real.pi_pos (half_pos hτ0)
  have hz₀_cpow : z₀ ^ (g : ℂ) = Complex.exp (((Real.pi * (1 - η) : ℝ) : ℂ) * Complex.I) := by
    have h1 : z₀ = Complex.exp (((τ - γ) / 2 : ℝ) * Complex.I) := by simp only [z₀]; ring_nf
    rw [h1, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; simp only [γ]; nlinarith [Real.pi_pos])
        (by simp; simp only [γ]; nlinarith [Real.pi_pos])]
    congr 1
    have hangle : ((τ - γ) / 2) * g = Real.pi * (1 - η) := by
      simp only [γ, hg_eq]; field_simp [hτ0.ne']
    rw [← hangle]; push_cast; ring
  have him_z₀ : (z₀ ^ (g : ℂ)).im = Real.sin (Real.pi * η) := by
    rw [hz₀_cpow, Complex.exp_ofReal_mul_I_im,
      show Real.pi * (1 - η) = Real.pi - Real.pi * η by ring, Real.sin_pi_sub]
  have hu_cpow_norm : ‖(u : ℂ) ^ (g : ℂ)‖ = u ^ g := by
    rw [← Complex.ofReal_cpow hu_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le g)]
  have hdenom_le : ‖z₀ ^ (g : ℂ) - (u : ℂ) ^ (g : ℂ)‖ ^ 2 ≤ 4 * max 1 (u ^ (2 * g)) := by
    have htri : ‖z₀ ^ (g : ℂ) - (u : ℂ) ^ (g : ℂ)‖ ≤ 1 + u ^ g :=
      (norm_sub_le _ _).trans_eq (by
        rw [hz₀_cpow, Complex.norm_exp_ofReal_mul_I, hu_cpow_norm])
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    rcases le_total (u ^ g) 1 with hle1 | hge1
    · exact (by nlinarith [Real.rpow_nonneg hu_pos.le g] : (1 + u ^ g) ^ 2 ≤ 4).trans
        (by linarith [le_max_left (1 : ℝ) (u ^ (2 * g))])
    · have h2 : (u ^ g) ^ 2 = u ^ (2 * g) := by
        rw [← Real.rpow_natCast (u ^ g) 2, ← Real.rpow_mul hu_pos.le]; ring_nf
      exact (by nlinarith : (1 + u ^ g) ^ 2 ≤ 4 * (u ^ g) ^ 2).trans
        (h2 ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have hnorm_sq_pos : 0 < ‖z₀ ^ (g : ℂ) - (u : ℂ) ^ (g : ℂ)‖ ^ 2 := by
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
    have him0 := congrArg Complex.im (sub_eq_zero.mp h0)
    rw [← Complex.ofReal_cpow hu_pos.le, Complex.ofReal_im] at him0; linarith
  have hkernel_ge :
      (Real.sin (Real.pi * η) / (2 * τ)) * (ρ ^ s * (u ^ (g + s) / max 1 (u ^ (2 * g)))) ≤
        t ^ (1 + s) * poissonSectorKernel ((ρ : ℂ) * z₀) (τ / 2) t := by
    rw [hscale, poissonSectorKernel_def]; dsimp only; rw [him_z₀]
    have ht_pow : t ^ (1 + s) * (ρ⁻¹ * u ^ (g - 1)) = ρ ^ s * u ^ (g + s) := by
      conv_lhs => rw [(mul_div_cancel₀ t hρ_pos.ne').symm]
      rw [Real.mul_rpow hρ_pos.le hu_pos.le]
      have hρ_c : ρ ^ (1 + s) * ρ⁻¹ = ρ ^ s := by
        rw [Real.rpow_add hρ_pos, Real.rpow_one, mul_comm ρ (ρ ^ s), mul_assoc,
          mul_inv_cancel₀ hρ_pos.ne', mul_one]
      have hu_c : u ^ (1 + s) * u ^ (g - 1) = u ^ (g + s) := by
        rw [← Real.rpow_add hu_pos]; congr 1; ring
      linear_combination (u ^ (g - 1) * (u ^ (1 + s))) * hρ_c + ρ ^ s * hu_c
    have hg_pi : g / Real.pi = 2 / τ := by rw [hg_eq]; field_simp [hτ0.ne', Real.pi_ne_zero]
    rw [show t ^ (1 + s) * (ρ⁻¹ * ((g * u ^ (g - 1) * Real.sin (Real.pi * η)) /
          (Real.pi * ‖z₀ ^ (g : ℂ) - (u : ℂ) ^ (g : ℂ)‖ ^ 2))) =
        (2 * Real.sin (Real.pi * η) / τ) *
          (ρ ^ s * (u ^ (g + s) / ‖z₀ ^ (g : ℂ) - (u : ℂ) ^ (g : ℂ)‖ ^ 2)) by
      calc _ = (g / Real.pi) * Real.sin (Real.pi * η) *
              ((t ^ (1 + s) * (ρ⁻¹ * u ^ (g - 1))) / ‖z₀ ^ (g : ℂ) - (u : ℂ) ^ (g : ℂ)‖ ^ 2) := by
                ring
        _ = _ := by rw [hg_pi, ht_pow]; ring,
      show (Real.sin (Real.pi * η) / (2 * τ)) * (ρ ^ s * (u ^ (g + s) / max 1 (u ^ (2 * g)))) =
        (2 * Real.sin (Real.pi * η) / τ) *
          (ρ ^ s * (u ^ (g + s) / (4 * max 1 (u ^ (2 * g))))) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hnorm_sq_pos hdenom_le)
      (Real.rpow_nonneg hρ_pos.le _)) (by positivity)
  have hmain_ratio : Real.exp (-B) * M ^ (-(g + s)) ≤
      ρ ^ s * (u ^ (g + s) / max 1 (u ^ (2 * g))) := by
    rcases le_total u 1 with hu1 | hu1
    · rw [max_eq_left (Real.rpow_le_one hu_pos.le hu1 (by positivity)), div_one]
      have hu_exp : ρ ^ s * u ^ (g + s) = t ^ (g + s) * ρ ^ (-g) := by
        have h1 : u ^ (g + s) = t ^ (g + s) * ρ ^ (-(g + s)) := by
          simp only [u, div_eq_mul_inv]
          rw [Real.mul_rpow ht_pos.le (inv_nonneg.mpr hρ_pos.le), Real.inv_rpow hρ_pos.le,
            ← Real.rpow_neg hρ_pos.le]
        rw [h1, ← mul_assoc, mul_comm (ρ ^ s), mul_assoc, ← Real.rpow_add hρ_pos]; congr 2; ring
      rw [hu_exp, mul_comm (Real.exp (-B))]
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.rpow_nonneg ht_pos.le _)
      · calc M ^ (-(g + s)) = (M⁻¹) ^ (g + s) := by
                rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
          _ ≤ t ^ (g + s) :=
              Real.rpow_le_rpow (inv_nonneg.mpr (by linarith)) ht_lo (by positivity)
      · calc Real.exp (-B) ≤ Real.exp (α * (-g)) :=
              Real.exp_le_exp.mpr (by rw [← hg_eq] at hαB; linarith)
          _ = (Real.exp α) ^ (-g) := Real.exp_mul α (-g)
          _ ≤ ρ ^ (-g) := Real.rpow_le_rpow_of_nonpos hρ_pos hρ_hi (by linarith)
    · rw [max_eq_right (Real.one_le_rpow hu1 (by positivity)),
        show u ^ (g + s) / u ^ (2 * g) = u ^ (s - g) by
          rw [← Real.rpow_sub hu_pos]; congr 1; ring]
      have hu_exp : ρ ^ s * u ^ (s - g) = t ^ (s - g) * ρ ^ g := by
        have h1 : u ^ (s - g) = t ^ (s - g) * ρ ^ (-(s - g)) := by
          simp only [u, div_eq_mul_inv]
          rw [Real.mul_rpow ht_pos.le (inv_nonneg.mpr hρ_pos.le), Real.inv_rpow hρ_pos.le,
            ← Real.rpow_neg hρ_pos.le]
        rw [h1, ← mul_assoc, mul_comm (ρ ^ s), mul_assoc, ← Real.rpow_add hρ_pos]; congr 2; ring
      have hg_gt2 : 2 < g := by rw [hg_eq, lt_div_iff₀ hτ0]; nlinarith [Real.pi_pos]
      rw [hu_exp, mul_comm (Real.exp (-B))]
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.rpow_nonneg ht_pos.le _)
      · exact (Real.rpow_le_rpow_of_exponent_le hM (by linarith)).trans
          (Real.rpow_le_rpow_of_nonpos ht_pos ht_hi (by linarith))
      · calc Real.exp (-B) ≤ Real.exp ((-α) * g) :=
              Real.exp_le_exp.mpr (by rw [← hg_eq] at hαB; linarith)
          _ = (Real.exp (-α)) ^ g := Real.exp_mul (-α) g
          _ ≤ ρ ^ g := Real.rpow_le_rpow (Real.exp_pos _).le hρ_lo hg_pos.le
  calc cη * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s))
      = (Real.sin (Real.pi * η) / (2 * τ)) * (Real.exp (-B) * M ^ (-(g + s))) := by
          simp only [cη, hg_eq]; ring
    _ ≤ (Real.sin (Real.pi * η) / (2 * τ)) * (ρ ^ s * (u ^ (g + s) / max 1 (u ^ (2 * g)))) :=
          mul_le_mul_of_nonneg_left hmain_ratio (by positivity)
    _ ≤ t ^ (1 + s) * poissonSectorKernel ((ρ : ℂ) * z₀) (τ / 2) t := hkernel_ge

/-- Lemma 14 (Section 4.2): quantitative lower bound on
$t^{1+s} P_{z(\rho), \tau/2}(t)$ for $M \geq 1$, $\tau \in (0, \pi)$, $\eta \in (0, 1/2)$,
$s \in (0, 1)$, $t \in [M^{-1}, M]$, and $\rho \in [e^{-\tau}, e^\tau]$, where
$z(\rho) = \rho e^{i(\tau - \eta\tau)/2}$. -/
theorem lem_Ratio_PKernel_and_ts {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ cη : ℝ, 0 < cη ∧
      ∀ {M τ s t ρ : ℝ},
        1 ≤ M → 0 < τ → τ < Real.pi → 0 < s → s < 1 →
        M⁻¹ ≤ t → t ≤ M →
        Real.exp (-τ) ≤ ρ → ρ ≤ Real.exp τ →
        let z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (((τ - η * τ) / 2 : ℝ) : ℂ))
        cη * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s)) ≤
          t ^ (1 + s) * poissonSectorKernel z (τ / 2) t := by
  obtain ⟨cη, hcη, hbound⟩ := lem_Ratio_PKernel_and_ts_of_bound (B := 2 * Real.pi) hη0 hη_half
  exact ⟨cη, hcη, fun hM hτ0 hτπ hs0 hs1 ht_lo ht_hi hρ_lo hρ_hi ↦
    hbound hM hτ0 hτπ hs0 hs1 ht_lo ht_hi (by rw [mul_div_cancel₀ _ hτ0.ne']) hρ_lo hρ_hi⟩

/-- Lemma 10 (Section 4): lower bound on
$\varphi_{\eta\delta}(1)$ in terms of the truncated Mellin transform $H_{M,\delta,u}(s)$. For
$\eta \in (0, 1/2)$, there exists $c_\eta > 0$ depending only on $\eta$ such that
$\varphi_{\eta\delta}(1) \geq c_\eta H_{M,\delta,u}(s) / (\delta M^{2\pi/\delta + s})$ for all
$\delta \in (0, \pi)$, $M \geq 1$, $s \in (0, 1)$, and weakly positive harmonic $u$ on
$S(\delta)$ with logarithmic growth. -/
theorem lem_phi_at_least_H_r {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ cη : ℝ, 0 < cη ∧
      ∀ {δ M s : ℝ} {u : ℂ → ℝ},
        0 < δ → δ < Real.pi → 1 ≤ M → 0 < s → s < 1 →
        IsWeaklyPositiveOnSector u (-δ) δ →
        InnerProductSpace.HarmonicOnNhd u (symmSector δ) →
        HasLogGrowthOnSector u (-δ) δ →
        cη * truncatedMellin u M δ s / (δ * M ^ (2 * Real.pi / δ + s)) ≤
          phiGamma u (η * δ) 1 := by
  obtain ⟨c₁, hc₁, hcmp⟩ := lem_vp_compare hη0 hη_half
  obtain ⟨c₂, hc₂, hker⟩ := lem_Ratio_PKernel_and_ts_of_bound (B := 4 * Real.pi) hη0 hη_half
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun {δ M s u} hδ0 hδπ hM hs0 hs1 hwp hharm hgrowth ↦ ?_⟩
  have hsym := isSymmetricOnSector_of_isWeaklyPositive_harmonic hδ0 hδπ.le hwp hharm
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let τ : ℕ → ℝ := fun n ↦ δ * (1 - ((n : ℝ) + 3)⁻¹)
  have hτ_bounds : ∀ n : ℕ, δ / 2 < τ n ∧ τ n < δ := fun n ↦ by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_le : ((n : ℝ) + 3)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hn3
    have hinv_pos : 0 < ((n : ℝ) + 3)⁻¹ := by positivity
    exact ⟨by dsimp [τ]; nlinarith, by dsimp [τ]; nlinarith⟩
  have hτ_tend : Tendsto τ atTop (𝓝 δ) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 3)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop))
    simpa [τ] using h1.const_mul δ
  have hu_diff_nn : ∀ {α : ℝ}, 0 ≤ α → α ≤ δ → ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ u (t : ℂ) - u (Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)) :=
    fun {α} hα0 hαδ t ht ↦ by
      obtain ⟨_, harg⟩ := norm_and_arg_polar ht (θ := α)
        (by linarith [Real.pi_pos]) (hαδ.trans hδπ.le)
      rw [mul_comm (t : ℂ)] at harg
      have he_mem : Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ) ∈ sector (-δ) δ :=
        mem_sector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _)
          (Complex.ofReal_ne_zero.mpr ht.ne'), by rw [harg]; linarith, by rw [harg]; exact hαδ⟩
      have hnorm : ‖Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)‖ = t := by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hwp_t := (isWeaklyPositiveOnSector_iff.mp hwp) _ he_mem
      rw [hnorm] at hwp_t; exact sub_nonneg.mpr hwp_t
  have hcp : IsCompact (symmSector δ ∩ {w : ℂ | M⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ M}) := by
    rw [symmSector_def]
    exact isCompact_sector_annulus hM_pos (by linarith) hδπ.le
  have hmem_cp : ∀ {α : ℝ}, 0 ≤ α → α ≤ δ → ∀ t ∈ Set.Ioc (1 / M) M,
      Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ) ∈
        symmSector δ ∩ {w : ℂ | M⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ M} := fun {α} hα0 hαδ t ht ↦ by
    have ht_pos : 0 < t := (one_div_pos.mpr hM_pos).trans ht.1
    obtain ⟨hnorm, harg⟩ := norm_and_arg_polar ht_pos (θ := α)
      (by linarith [Real.pi_pos]) (hαδ.trans hδπ.le)
    rw [mul_comm (t : ℂ)] at hnorm harg
    refine ⟨mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr ht_pos.ne'), by rw [harg, abs_of_nonneg hα0]; exact hαδ⟩,
      ?_, ?_⟩ <;> rw [hnorm]
    · rw [← one_div]; exact ht.1.le
    · exact ht.2
  have hmem_t_cp : ∀ t ∈ Set.Ioc (1 / M) M,
      (t : ℂ) ∈ symmSector δ ∩ {w : ℂ | M⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ M} := fun t ht ↦ by
    simpa using hmem_cp le_rfl hδ0.le t ht
  have hstep_n : ∀ {ρ : ℝ}, ρ ∈ Set.Icc (Real.exp (-δ)) (Real.exp δ) → ∀ n : ℕ,
      c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) * truncatedMellin u M (τ n) s ≤
        phiGamma u (η * τ n)
          ((ρ : ℂ) * Complex.exp (Complex.I * (((τ n - η * τ n) / 2 : ℝ) : ℂ))) :=
    fun {ρ} hρ n ↦ by
      obtain ⟨hτ_lo, hτ_hi⟩ := hτ_bounds n
      have hτn_pos : 0 < τ n := (half_pos hδ0).trans hτ_lo
      have hτn_pi : τ n < Real.pi := hτ_hi.trans hδπ
      have hρ_pos : 0 < ρ := (Real.exp_pos (-δ)).trans_le hρ.1
      have hsec_sub : sector 0 (τ n) ⊆ symmSector δ := by
        rw [symmSector_def]; exact sector_subset_sector (by linarith) hτ_hi.le
      have hint := lem_IntFormForDiff hτn_pos hτn_pi (mul_pos hη0 hτn_pos) (by nlinarith)
        (hharm.mono hsec_sub) (hgrowth.mono (by linarith) hτ_hi.le) hρ_pos
      set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (((τ n - η * τ n) / 2 : ℝ) : ℂ))
      have hz_mem_int : z ∈ interior (sector 0 (τ n / 2)) := by
        rw [interior_sector_zero_eq (by linarith)]
        obtain ⟨_, harg⟩ := norm_and_arg_polar hρ_pos (θ := (τ n - η * τ n) / 2)
          (by nlinarith [Real.pi_pos]) (by nlinarith)
        exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (Complex.exp_ne_zero _),
          by rw [harg]; nlinarith, by rw [harg]; nlinarith⟩
      have hker_nn := (sectorKernels_nonneg_and_integrable (half_pos hτn_pos)
        (by linarith) hz_mem_int).1
      have hIoc_sub : Set.Ioc (1 / M) M ⊆ Set.Ioi (0 : ℝ) :=
        fun t ht ↦ lt_of_lt_of_le (one_div_pos.mpr hM_pos) ht.1.le
      have hint_Ioc_bound : IntegrableOn (fun t : ℝ ↦
          c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) *
            ((u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
              t ^ (-(s + 1)))) (Set.Ioc (1 / M) M) volume := by
        have ht_mem_Icc : ∀ t ∈ Set.Icc (1 / M) M, (t : ℂ) ∈ symmSector δ := fun t ht ↦
          mem_symmSector_iff.mpr ⟨Complex.ofReal_ne_zero.mpr
            ((one_div_pos.mpr hM_pos).trans_le ht.1).ne',
            by rw [Complex.arg_ofReal_of_nonneg ((one_div_pos.mpr hM_pos).trans_le ht.1).le,
              abs_zero]; exact hδ0.le⟩
        have hcont_on : ContinuousOn (fun t : ℝ ↦
            (u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
              t ^ (-(s + 1))) (Set.Icc (1 / M) M) :=
          (((hharm.continuousOn.comp Complex.continuous_ofReal.continuousOn ht_mem_Icc).sub
            (hharm.continuousOn.comp
              (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun t ht ↦ by
                have ht_pos : 0 < t := (one_div_pos.mpr hM_pos).trans_le ht.1
                obtain ⟨_, harg⟩ := norm_and_arg_polar ht_pos (θ := τ n)
                  (by linarith [Real.pi_pos]) hτn_pi.le
                rw [mul_comm (t : ℂ)] at harg
                change Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ) ∈ symmSector δ
                exact mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _)
                  (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
                  by rw [harg, abs_of_pos hτn_pos]; exact hτ_hi.le⟩)).mul
            (continuousOn_id.rpow_const fun t ht ↦
              Or.inl ((one_div_pos.mpr hM_pos).trans_le ht.1).ne'))
        exact (hcont_on.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _
      have hker_pt : ∀ t ∈ Set.Ioc (1 / M) M,
          c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) *
            ((u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
              t ^ (-(s + 1))) ≤
          (u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
            poissonSectorKernel z (τ n / 2) t := fun t ht ↦ by
        have ht_pos : 0 < t := (one_div_pos.mpr hM_pos).trans ht.1
        have hδτ : δ * (2 * Real.pi / τ n) ≤ 4 * Real.pi := by
          have hdiv : δ / τ n ≤ 2 := (div_le_iff₀ hτn_pos).mpr (by linarith)
          calc δ * (2 * Real.pi / τ n) = (δ / τ n) * (2 * Real.pi) := by ring
            _ ≤ 2 * (2 * Real.pi) := mul_le_mul_of_nonneg_right hdiv (by positivity)
            _ = 4 * Real.pi := by ring
        have hratio := hker hM hτn_pos hτn_pi hs0 hs1 (by rw [← one_div]; exact ht.1.le)
          ht.2 hδτ hρ.1 hρ.2
        have ht_pow_pos : 0 < t ^ (1 + s) := Real.rpow_pos_of_pos ht_pos (1 + s)
        have hker_ge : c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) * t ^ (-(s + 1)) ≤
            poissonSectorKernel z (τ n / 2) t := by
          have hrat' : c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) ≤
              t ^ (1 + s) * poissonSectorKernel z (τ n / 2) t := hratio
          rw [add_comm s 1, Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, div_le_iff₀ ht_pow_pos]
          linarith [hrat', mul_comm (poissonSectorKernel z (τ n / 2) t) (t ^ (1 + s))]
        have hdiff_nn := hu_diff_nn hτn_pos.le hτ_hi.le t (hIoc_sub ht)
        calc c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) *
              ((u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
                t ^ (-(s + 1)))
            = (u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
                (c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) * t ^ (-(s + 1))) := by ring
          _ ≤ (u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
                poissonSectorKernel z (τ n / 2) t :=
              mul_le_mul_of_nonneg_left hker_ge hdiff_nn
      calc c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) * truncatedMellin u M (τ n) s
          = ∫ t in Set.Ioc (1 / M) M,
              c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) *
                ((u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
                  t ^ (-(s + 1))) := by rw [truncatedMellin_def, MeasureTheory.integral_const_mul]
        _ ≤ ∫ t in Set.Ioc (1 / M) M,
              (u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
                poissonSectorKernel z (τ n / 2) t :=
            MeasureTheory.setIntegral_mono_on hint_Ioc_bound (hint.1.mono_set hIoc_sub)
              measurableSet_Ioc hker_pt
        _ ≤ ∫ t in Set.Ioi (0 : ℝ),
              (u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) *
                poissonSectorKernel z (τ n / 2) t :=
            MeasureTheory.setIntegral_mono_set hint.1 ((ae_restrict_iff' measurableSet_Ioi).mpr <|
              Filter.Eventually.of_forall fun t ht ↦
                mul_nonneg (hu_diff_nn hτn_pos.le hτ_hi.le t ht) (hker_nn t ht).1)
              hIoc_sub.eventuallySubset
        _ = phiGamma u (η * τ n) z := hint.2.symm
  have hmellin_tend :
      Tendsto (fun n : ℕ ↦ truncatedMellin u M (τ n) s) atTop
        (𝓝 (truncatedMellin u M δ s)) := by
    obtain ⟨B_u, hB_u⟩ := (hcp.image_of_continuousOn
      (hharm.continuousOn.mono Set.inter_subset_left)).isBounded.exists_norm_le
    let fn : ℕ → ℝ → ℝ := fun n t ↦
      (u (t : ℂ) - u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))) * t ^ (-(s + 1))
    set maj : ℝ := 2 * max 0 B_u * M ^ (s + 1)
    have hfn_meas : ∀ n : ℕ,
        AEStronglyMeasurable (fn n) (volume.restrict (Set.Ioc (1 / M) M)) := fun n ↦ by
      have hτn_pos : 0 < τ n := (half_pos hδ0).trans (hτ_bounds n).1
      exact (((hharm.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
          (hmem_t_cp t ht).1).sub
        (hharm.continuousOn.comp
          (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun t ht ↦ by
            change Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ) ∈ symmSector δ
            exact (hmem_cp hτn_pos.le (hτ_bounds n).2.le t ht).1)).mul
        (continuousOn_id.rpow_const fun t ht ↦
          Or.inl ((one_div_pos.mpr hM_pos).trans ht.1).ne')).aestronglyMeasurable
          measurableSet_Ioc
    have hfn_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioc (1 / M) M)),
        ‖fn n t‖ ≤ maj := by
      intro n
      refine (ae_restrict_iff' measurableSet_Ioc).mpr <| Filter.Eventually.of_forall fun t ht ↦ ?_
      have hτn_pos : 0 < τ n := (half_pos hδ0).trans (hτ_bounds n).1
      have ht_pos : 0 < t := (one_div_pos.mpr hM_pos).trans ht.1
      have h1 : |u (t : ℂ)| ≤ max 0 B_u := by
        have hb := hB_u _ ⟨_, hmem_t_cp t ht, rfl⟩
        rw [Real.norm_eq_abs] at hb
        exact le_max_of_le_right hb
      have h2 : |u (Complex.exp (Complex.I * (τ n : ℂ)) * (t : ℂ))| ≤ max 0 B_u := by
        have hb := hB_u _ ⟨_, hmem_cp hτn_pos.le (hτ_bounds n).2.le t ht, rfl⟩
        rw [Real.norm_eq_abs] at hb
        exact le_max_of_le_right hb
      have h3 : t ^ (-(s + 1)) ≤ M ^ (s + 1) := by
        calc t ^ (-(s + 1)) ≤ (M⁻¹) ^ (-(s + 1)) := Real.rpow_le_rpow_of_nonpos
              (inv_pos.mpr hM_pos) (by rw [← one_div]; exact ht.1.le) (by linarith)
          _ = M ^ (s + 1) := by
              rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, neg_neg]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith)) h3
        (Real.rpow_nonneg ht_pos.le _) (by positivity)
    have hfn_tend : ∀ᵐ t ∂(volume.restrict (Set.Ioc (1 / M) M)),
        Tendsto (fun n ↦ fn n t) atTop (𝓝 ((u (t : ℂ) -
          u (Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ))) * t ^ (-(s + 1)))) :=
      (ae_restrict_iff' measurableSet_Ioc).mpr <| Filter.Eventually.of_forall fun t ht ↦ by
        have hcu : ContinuousAt u (Complex.exp (Complex.I * (δ : ℂ)) * (t : ℂ)) :=
          (hharm _ (hmem_cp hδ0.le le_rfl t ht).1).1.continuousAt
        have hce : Continuous (fun α : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)) := by
          fun_prop
        exact (tendsto_const_nhds.sub
          ((hcu.tendsto.comp hce.continuousAt.tendsto).comp hτ_tend)).mul tendsto_const_nhds
    simpa only [truncatedMellin_def, fn] using tendsto_integral_of_dominated_convergence
      (fun _ ↦ maj) hfn_meas (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hfn_bound hfn_tend
  have hρ_bound : ∀ ρ ∈ Set.Icc (Real.exp (-δ)) (Real.exp δ),
      c₂ * truncatedMellin u M δ s / (δ * M ^ (2 * Real.pi / δ + s)) ≤
        phiGamma u (η * δ)
          ((ρ : ℂ) * Complex.exp (Complex.I * (((δ - η * δ) / 2 : ℝ) : ℂ))) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := (Real.exp_pos (-δ)).trans_le hρ.1
    have htend_lhs : Tendsto (fun n : ℕ ↦
          c₂ * (τ n)⁻¹ * M ^ (-(2 * Real.pi / τ n + s)) * truncatedMellin u M (τ n) s) atTop
        (𝓝 (c₂ * truncatedMellin u M δ s / (δ * M ^ (2 * Real.pi / δ + s)))) := by
      have h2 : Tendsto (fun n : ℕ ↦ M ^ (-(2 * Real.pi / τ n + s))) atTop
          (𝓝 (M ^ (-(2 * Real.pi / δ + s)))) :=
        tendsto_const_nhds.rpow ((tendsto_const_nhds.div hτ_tend hδ0.ne').add
          tendsto_const_nhds).neg (Or.inl hM_pos.ne')
      have hlim_eq : c₂ * δ⁻¹ * M ^ (-(2 * Real.pi / δ + s)) * truncatedMellin u M δ s =
          c₂ * truncatedMellin u M δ s / (δ * M ^ (2 * Real.pi / δ + s)) := by
        rw [Real.rpow_neg hM_pos.le]; ring
      rw [← hlim_eq]
      exact ((tendsto_const_nhds.mul (hτ_tend.inv₀ hδ0.ne')).mul h2).mul hmellin_tend
    let zfn : ℝ → ℂ := fun α ↦ (ρ : ℂ) * Complex.exp (Complex.I * (((α - η * α) / 2 : ℝ) : ℂ))
    have hz_mem : zfn δ ∈ symmSector δ := by
      obtain ⟨_, harg⟩ := norm_and_arg_polar hρ_pos (θ := (δ - η * δ) / 2)
        (by nlinarith [Real.pi_pos]) (by nlinarith)
      exact mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
        (Complex.exp_ne_zero _), by rw [harg, abs_of_pos (by nlinarith)]; nlinarith⟩
    have hrot_mem : Complex.exp (Complex.I * ((η * δ : ℝ) : ℂ)) * zfn δ ∈ symmSector δ := by
      have heq : Complex.exp (Complex.I * ((η * δ : ℝ) : ℂ)) * zfn δ =
          (ρ : ℂ) * Complex.exp (Complex.I * (((δ + η * δ) / 2 : ℝ) : ℂ)) := by
        dsimp only [zfn]; rw [mul_comm (ρ : ℂ) _, ← mul_assoc, ← Complex.exp_add,
          mul_comm (ρ : ℂ) _]; congr 2; push_cast; ring
      rw [heq]
      obtain ⟨_, harg⟩ := norm_and_arg_polar hρ_pos (θ := (δ + η * δ) / 2)
        (by nlinarith [Real.pi_pos]) (by nlinarith)
      exact mem_symmSector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
        (Complex.exp_ne_zero _), by rw [harg, abs_of_pos (by nlinarith)]; nlinarith⟩
    have htend_rhs : Tendsto (fun n : ℕ ↦ phiGamma u (η * τ n) (zfn (τ n)))
        atTop (𝓝 (phiGamma u (η * δ) (zfn δ))) := by
      simp only [phiGamma_def]
      have hz_cont : Continuous zfn := by dsimp only [zfn]; fun_prop
      have hrot_cont : Continuous
          (fun α : ℝ ↦ Complex.exp (Complex.I * ((η * α : ℝ) : ℂ)) * zfn α) := by fun_prop
      have hz_at : ContinuousAt (fun α : ℝ ↦ u (zfn α)) δ :=
        ContinuousAt.comp (g := u) (f := zfn) (hharm _ hz_mem).1.continuousAt
          (hz_cont.continuousAt (x := δ))
      have hrot_at : ContinuousAt
          (fun α : ℝ ↦ u (Complex.exp (Complex.I * ((η * α : ℝ) : ℂ)) * zfn α)) δ :=
        ContinuousAt.comp (g := u)
          (f := fun α : ℝ ↦ Complex.exp (Complex.I * ((η * α : ℝ) : ℂ)) * zfn α)
          (hharm _ hrot_mem).1.continuousAt (hrot_cont.continuousAt (x := δ))
      exact (hz_at.tendsto.sub hrot_at.tendsto).comp hτ_tend
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (Filter.Eventually.of_forall fun n ↦ hstep_n hρ n)
  exact (le_of_eq (by ring)).trans (hcmp hδ0 hδπ hwp hsym hharm hgrowth hρ_bound)

end Papers.arxiv_2102_07699

end

end
