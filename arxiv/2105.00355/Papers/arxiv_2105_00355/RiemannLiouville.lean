module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Right-Sided Riemann–Liouville Fractional Derivative and Laplace–Gamma Identities

This module formalizes the time-fractional analytic core of Nelson Faustino,
*On fractional semidiscrete Dirac operators of Lévy-Leblond type* (`arXiv:2105.00355v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.gelfandShilov`: Gel'fand–Shilov kernel $g_\nu(p)$.
* `Papers.arxiv_2105_00355.integral_cexp_neg_mul_cpow`, `integral_gelfandShilov_cexp`,
  `tendsto_integral_gelfandShilov_cexp_nhdsLT`: complex Eulerian Laplace–Gamma identity on the open
  right half-plane, Gel'fand–Shilov Laplace transform, and regularization limit as $\beta \to k^-$.
* `Papers.arxiv_2105_00355.rpow_eq_integral_gelfandShilov_exp_sub_one`: Bochner scalar integral
  representation of $\mu^\sigma$ ($0 < \sigma < 1$, $0 \le \mu$) against $g_{-\sigma}$.
* `Papers.arxiv_2105_00355.riemannLiouvilleRight`: right-sided Riemann–Liouville fractional
  derivative $\mathbb{D}_t^\beta$ on vector-valued functions $\mathbb{R} \to E$.
* `Papers.arxiv_2105_00355.riemannLiouvilleRight_cexp_symbol`,
  `riemannLiouvilleRight_cexp_symbol_smul`: exact eigenfunction action of $\mathbb{D}_t^{1/\alpha}$
  on fractional heat-wave Fourier modes $s \mapsto \exp(-s e^{i\theta} \mu^\alpha)$.

## Source correspondence

* Section 1.2, eqs. `RiemannLiouville`, `GelfandShilov`, `LaplaceId`
  (`LevyLeblond_Preprint.tex:196-222`): `riemannLiouvilleRight`, `gelfandShilov`,
  `integral_cexp_neg_mul_cpow`, `integral_gelfandShilov_cexp`,
  `tendsto_integral_gelfandShilov_cexp_nhdsLT`.
* Section 3.2 (`LevyLeblond_Preprint.tex:539-541`): `rpow_eq_integral_gelfandShilov_exp_sub_one`.
* Section 4.2, eq. `dkExp` and eigenfunction calculation (`LevyLeblond_Preprint.tex:799-830`):
  `neg_iteratedDeriv_cexp`, `riemannLiouvilleRight_cexp`, `riemannLiouvilleRight_cexp_symbol`,
  `riemannLiouvilleRight_cexp_symbol_smul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00355

open Filter MeasureTheory Set
open scoped Topology

/-! ### Gel'fand–Shilov Kernel -/

/-- The Gel'fand–Shilov kernel vanishing on `(-∞, 0]` and equal to `p ^ (ν - 1) / Γ(ν)` on
`(0, ∞)`. -/
noncomputable def gelfandShilov (ν p : ℝ) : ℝ :=
  if 0 < p then p ^ (ν - 1) / Real.Gamma ν else 0

/-- Unfolding equation for `gelfandShilov`. -/
theorem gelfandShilov_def (ν p : ℝ) :
    gelfandShilov ν p = if 0 < p then p ^ (ν - 1) / Real.Gamma ν else 0 := by
  rfl

/-- Evaluation of `gelfandShilov` on `(0, ∞)`. -/
@[simp, grind =]
theorem gelfandShilov_of_pos {ν p : ℝ} (hp : 0 < p) :
    gelfandShilov ν p = p ^ (ν - 1) / Real.Gamma ν := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- Evaluation of `gelfandShilov` on `(-∞, 0]`. -/
@[simp, grind =]
theorem gelfandShilov_of_nonpos {ν p : ℝ} (hp : p ≤ 0) :
    gelfandShilov ν p = 0 := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)

/-- For `0 < ν`, the Gel'fand–Shilov kernel is nonnegative everywhere on `ℝ`. -/
theorem gelfandShilov_nonneg {ν : ℝ} (hν : 0 < ν) (p : ℝ) :
    0 ≤ gelfandShilov ν p := by
  by_cases hp : 0 < p
  · rw [gelfandShilov_of_pos hp]
    exact div_nonneg (Real.rpow_nonneg hp.le _) (Real.Gamma_pos_of_pos hν).le
  · rw [gelfandShilov_of_nonpos (not_lt.mp hp)]

/-- For `0 < ν` and `0 < p`, the Gel'fand–Shilov kernel is strictly positive. -/
theorem gelfandShilov_pos {ν p : ℝ} (hν : 0 < ν) (hp : 0 < p) :
    0 < gelfandShilov ν p := by
  rw [gelfandShilov_of_pos hp]
  exact div_pos (Real.rpow_pos_of_pos hp _) (Real.Gamma_pos_of_pos hν)

/-- Continuity of `gelfandShilov ν` on `(0, ∞)`. -/
theorem continuousOn_gelfandShilov (ν : ℝ) :
    ContinuousOn (gelfandShilov ν) (Ioi 0) := by
  refine ContinuousOn.congr ?_ fun p (hp : 0 < p) ↦ gelfandShilov_of_pos hp
  intro p (hp : 0 < p)
  exact ((Real.continuousAt_rpow_const p (ν - 1) (Or.inl hp.ne')).div_const _).continuousWithinAt

/-- Measurability of `gelfandShilov ν` on `ℝ`. -/
@[fun_prop]
theorem measurable_gelfandShilov (ν : ℝ) :
    Measurable (gelfandShilov ν) := by
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-! ### Eulerian Laplace–Gamma Integral Identity and Regularization Limit -/

private lemma continuousOn_cexp_neg_mul_cpow (ν z : ℂ) :
    ContinuousOn (fun p : ℝ ↦ Complex.exp (-(p : ℂ) * z) * (p : ℂ) ^ (ν - 1)) (Ioi 0) := by
  intro p (hp : 0 < p)
  have h1 : ContinuousAt (fun q : ℝ ↦ Complex.exp (-(q : ℂ) * z)) p :=
    (Continuous.continuousAt (by fun_prop))
  have h2 : ContinuousAt (fun q : ℝ ↦ (q : ℂ) ^ (ν - 1)) p :=
    Complex.continuousAt_ofReal_cpow_const p (ν - 1) (Or.inr hp.ne')
  exact (h1.mul h2).continuousWithinAt

private lemma norm_cexp_neg_mul_cpow_eq {ν z : ℂ} {p : ℝ} (hp : 0 < p) :
    ‖Complex.exp (-(p : ℂ) * z) * (p : ℂ) ^ (ν - 1)‖ =
      p ^ (ν.re - 1) * Real.exp (-(z.re * p)) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  have hre : (-(p : ℂ) * z).re = -(z.re * p) := by
    simp [Complex.mul_re, mul_comm]
  have hνre : (ν - 1).re = ν.re - 1 := by simp
  rw [hre, hνre, mul_comm]

/-- Integrability of `p ↦ exp (-p z) * p ^ (ν - 1)` on `(0, ∞)` for `0 < re ν` and `0 < re z`. -/
theorem integrableOn_cexp_neg_mul_cpow {ν z : ℂ} (hν : 0 < ν.re) (hz : 0 < z.re) :
    IntegrableOn (fun p : ℝ ↦ Complex.exp (-(p : ℂ) * z) * (p : ℂ) ^ (ν - 1)) (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hν hz).mono'
    ((continuousOn_cexp_neg_mul_cpow ν z).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
  exact (norm_cexp_neg_mul_cpow_eq hp).le

private lemma differentiableOn_laplaceGamma {ν : ℂ} (hν : 0 < ν.re) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ p : ℝ in Ioi 0, Complex.exp (-(p : ℂ) * z) * (p : ℂ) ^ (ν - 1))
      {z : ℂ | 0 < z.re} := by
  intro z₀ (hz₀ : 0 < z₀.re)
  let r₀ : ℝ := z₀.re / 2
  have hr₀ : 0 < r₀ := half_pos hz₀
  let F : ℂ → ℝ → ℂ := fun z p ↦ Complex.exp (-(p : ℂ) * z) * (p : ℂ) ^ (ν - 1)
  let F' : ℂ → ℝ → ℂ := fun z p ↦ (Complex.exp (-(p : ℂ) * z) * -(p : ℂ)) * (p : ℂ) ^ (ν - 1)
  let bound : ℝ → ℝ := fun p ↦ p ^ ((ν.re + 1) - 1) * Real.exp (-(r₀ * p))
  have hs : Metric.ball z₀ r₀ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr₀
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    .of_forall fun z ↦ (continuousOn_cexp_neg_mul_cpow ν z).aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F z₀) (volume.restrict (Ioi 0)) :=
    integrableOn_cexp_neg_mul_cpow hν hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun p : ℝ ↦ -(p : ℂ)) (Ioi 0) := by fun_prop
    refine (((continuousOn_cexp_neg_mul_cpow ν z₀).mul hcont).aestronglyMeasurable
      measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p _
    simp only [F', Pi.mul_def]
    ring
  have h_bound : ∀ᵐ p ∂volume.restrict (Ioi 0), ∀ z ∈ Metric.ball z₀ r₀, ‖F' z p‖ ≤ bound p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p) z hz
    have hz_re : r₀ ≤ z.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hsub : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have habs := (abs_lt.mp (lt_of_le_of_lt hsub hz)).1
      linarith [show r₀ = z₀.re / 2 from rfl]
    have hnorm : ‖F' z p‖ = p ^ ((ν.re + 1) - 1) * Real.exp (-(z.re * p)) := by
      have heq : F' z p = -(p : ℂ) * (Complex.exp (-(p : ℂ) * z) * (p : ℂ) ^ (ν - 1)) := by
        dsimp only [F']; ring
      rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
        norm_cexp_neg_mul_cpow_eq hp, ← mul_assoc]
      nth_rw 1 [← Real.rpow_one p]
      rw [← Real.rpow_add hp]
      congr 2
      ring
    rw [hnorm]
    dsimp only [bound]
    gcongr
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr₀
  have h_diff : ∀ᵐ p ∂volume.restrict (Ioi 0),
      ∀ z ∈ Metric.ball z₀ r₀, HasDerivAt (F · p) (F' z p) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p _ z _
    have hd1 : HasDerivAt (fun w : ℂ ↦ -(p : ℂ) * w) (-(p : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (-(p : ℂ))
    exact (hd1.cexp.mul_const ((p : ℂ) ^ (ν - 1)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff).2.differentiableAt.differentiableWithinAt

private lemma differentiableOn_gamma_mul_cpow (ν : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma ν * z ^ (-ν)) {z : ℂ | 0 < z.re} := by
  intro z (hz : 0 < z.re)
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (-ν)) z :=
    ((hasFDerivAt_id z).cpow (hasFDerivAt_const (-ν) z) hslit).differentiableAt
  exact (hd.const_mul (Complex.Gamma ν)).differentiableWithinAt

/-- Complex Eulerian Laplace–Gamma integral identity on the open right half-plane: for
`0 < re ν` and `0 < re z`, `∫₀^∞ exp(-p z) p^(ν - 1) dp = Γ(ν) z^(-ν)`. -/
theorem integral_cexp_neg_mul_cpow {ν z : ℂ} (hν : 0 < ν.re) (hz : 0 < z.re) :
    (∫ p : ℝ in Ioi 0, Complex.exp (-(p : ℂ) * z) * (p : ℂ) ^ (ν - 1)) =
      Complex.Gamma ν * z ^ (-ν) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ p : ℝ in Ioi 0, Complex.exp (-(p : ℂ) * w) * (p : ℂ) ^ (ν - 1)) U :=
    (differentiableOn_laplaceGamma hν).analyticOnNhd hU_open
  have hG_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.Gamma ν * w ^ (-ν)) U :=
    (differentiableOn_gamma_mul_cpow ν).analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hreal : ∀ r : ℝ, 0 < r →
      (∫ p : ℝ in Ioi 0, Complex.exp (-(p : ℂ) * (r : ℂ)) * (p : ℂ) ^ (ν - 1)) =
        Complex.Gamma ν * (r : ℂ) ^ (-ν) := by
    intro r hr
    have hcongr : (∫ p : ℝ in Ioi 0, Complex.exp (-(p : ℂ) * (r : ℂ)) * (p : ℂ) ^ (ν - 1)) =
        ∫ p : ℝ in Ioi 0, (p : ℂ) ^ (ν - 1) * Complex.exp (-((r : ℂ) * (p : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
      ring_nf
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi hν hr, mul_comm]
    congr 1
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr
    have hrinv_ne : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrinv_pos.ne'
    rw [one_div, ← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero hrinv_ne,
      Complex.cpow_def_of_ne_zero hr_ne, ← Complex.ofReal_log hrinv_pos.le,
      ← Complex.ofReal_log hr.le, Real.log_inv]
    push_cast
    ring_nf
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      (∫ p : ℝ in Ioi 0, Complex.exp (-(p : ℂ) * w) * (p : ℂ) ^ (ν - 1)) =
        Complex.Gamma ν * w ^ (-ν) := by
    let u : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hu_tendsto : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add h0
        have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
        rw [Complex.ofReal_one] at h2
        exact h2
      · rw [mem_compl_singleton_iff]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hne : (1 : ℝ) + 1 / ((n : ℝ) + 1) ≠ 1 := by linarith
        exact fun h ↦ hne (Complex.ofReal_injective (by simpa [u] using h))
    rw [Filter.Frequently]
    intro hev
    obtain ⟨n, hn⟩ := (hu_tendsto.eventually hev).exists
    exact hn (hreal (1 + 1 / ((n : ℝ) + 1)) (by positivity))
  exact hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_conv.isPreconnected h1_mem hfreq hz

/-- Integrability of the Gel'fand–Shilov Laplace integrand on `(0, ∞)` for `0 < ν` and
`0 < re z`. -/
theorem integrableOn_gelfandShilov_cexp {ν : ℝ} {z : ℂ} (hν : 0 < ν) (hz : 0 < z.re) :
    IntegrableOn (fun p : ℝ ↦ (gelfandShilov ν p : ℂ) * Complex.exp (-(p : ℂ) * z)) (Ioi 0) := by
  have hν' : 0 < (ν : ℂ).re := by simpa using hν
  refine IntegrableOn.congr_fun
    ((integrableOn_cexp_neg_mul_cpow hν' hz).const_mul (Complex.Gamma (ν : ℂ))⁻¹)
    (fun p (hp : 0 < p) ↦ ?_) measurableSet_Ioi
  rw [gelfandShilov_of_pos hp, Complex.ofReal_div, Complex.ofReal_cpow hp.le,
    ← Complex.Gamma_ofReal]
  push_cast
  ring

/-- Laplace transform of the Gel'fand–Shilov kernel: for `0 < ν` and `0 < re z`,
`∫₀^∞ g_ν(p) exp(-p z) dp = z^(-ν)`. -/
theorem integral_gelfandShilov_cexp {ν : ℝ} {z : ℂ} (hν : 0 < ν) (hz : 0 < z.re) :
    (∫ p : ℝ in Ioi 0, (gelfandShilov ν p : ℂ) * Complex.exp (-(p : ℂ) * z)) =
      z ^ (-(ν : ℂ)) := by
  have hν' : 0 < (ν : ℂ).re := by simpa using hν
  have hΓ_ne : Complex.Gamma (ν : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hν).ne'
  have hcongr :
      (∫ p : ℝ in Ioi 0, (gelfandShilov ν p : ℂ) * Complex.exp (-(p : ℂ) * z)) =
        ∫ p : ℝ in Ioi 0,
          (Complex.Gamma (ν : ℂ))⁻¹ * (Complex.exp (-(p : ℂ) * z) * (p : ℂ) ^ ((ν : ℂ) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun p (hp : 0 < p) ↦ ?_
    rw [gelfandShilov_of_pos hp, Complex.ofReal_div, Complex.ofReal_cpow hp.le,
      ← Complex.Gamma_ofReal]
    push_cast
    ring
  rw [hcongr, integral_const_mul, integral_cexp_neg_mul_cpow hν' hz, ← mul_assoc,
    inv_mul_cancel₀ hΓ_ne, one_mul]

/-- Distributional Laplace regularization limit as `β → k⁻`: for any `k : ℕ` and `z : ℂ` with
`0 < re z`, `∫₀^∞ g_{k - β}(p) exp(-p z) dp → 1` as `β → k⁻`. -/
theorem tendsto_integral_gelfandShilov_cexp_nhdsLT (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto
      (fun β : ℝ ↦
        ∫ p : ℝ in Ioi 0, (gelfandShilov ((k : ℝ) - β) p : ℂ) * Complex.exp (-(p : ℂ) * z))
      (𝓝[<] (k : ℝ)) (𝓝 1) := by
  have hz_ne : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hcont : Continuous fun β : ℝ ↦ z ^ (-(((k : ℝ) - β : ℝ) : ℂ)) := by
    have hexp : Continuous fun β : ℝ ↦ -(((k : ℝ) - β : ℝ) : ℂ) := by fun_prop
    exact Continuous.const_cpow hexp (Or.inl hz_ne)
  have hlim : Tendsto (fun β : ℝ ↦ z ^ (-(((k : ℝ) - β : ℝ) : ℂ))) (𝓝[<] (k : ℝ)) (𝓝 1) := by
    have h0 : z ^ (-(((k : ℝ) - (k : ℝ) : ℝ) : ℂ)) = 1 := by simp
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : β < (k : ℝ))
  exact (integral_gelfandShilov_cexp (sub_pos.mpr hβ) hz).symm

/-! ### Bochner Fractional Power Integral Representation -/

/-- Integrability of the Bochner fractional-power integrand `s ↦ g_{-σ}(s) (exp(-s μ) - 1)` on
`(0, ∞)` for `0 < σ < 1` and `0 ≤ μ`. -/
theorem integrableOn_gelfandShilov_neg_exp_sub_one {σ μ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hμ : 0 ≤ μ) :
    IntegrableOn (fun s ↦ gelfandShilov (-σ) s * (Real.exp (-s * μ) - 1)) (Ioi 0) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · refine integrableOn_zero.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    simp
  · have hbase := TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow (p := 1) hσ0 hσ1
    have hscaled : IntegrableOn
        (fun s : ℝ ↦ (μ * s) ^ (-(σ + 1)) * (1 - Real.exp (-(μ * s) ^ (1 : ℝ)))) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ x ^ (-(σ + 1)) * (1 - Real.exp (-x ^ (1 : ℝ)))) 0 hμ_pos).mpr
          (by simpa using hbase)
    refine IntegrableOn.congr_fun
      (hscaled.const_mul (-(μ ^ (σ + 1) / Real.Gamma (-σ))))
      (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    rw [gelfandShilov_of_pos hs, Real.rpow_one, Real.mul_rpow hμ_pos.le hs.le]
    have hpow : μ ^ (σ + 1) * μ ^ (-(σ + 1)) = 1 := by
      rw [← Real.rpow_add hμ_pos, add_neg_cancel, Real.rpow_zero]
    have hexp : s ^ (-σ - 1) = s ^ (-(σ + 1)) := by congr 1; ring
    rw [hexp]
    calc
      -(μ ^ (σ + 1) / Real.Gamma (-σ)) *
          ((μ ^ (-(σ + 1)) * s ^ (-(σ + 1))) * (1 - Real.exp (-(μ * s)))) =
        (μ ^ (σ + 1) * μ ^ (-(σ + 1))) *
          ((s ^ (-(σ + 1)) / Real.Gamma (-σ)) * (Real.exp (-(μ * s)) - 1)) := by ring
      _ = s ^ (-(σ + 1)) / Real.Gamma (-σ) * (Real.exp (-s * μ) - 1) := by
        rw [hpow, one_mul]
        ring_nf

/-- Bochner scalar integral identity: for `0 < σ < 1` and `0 ≤ μ`,
`μ ^ σ = ∫₀^∞ g_{-σ}(s) (exp(-s μ) - 1) ds`. -/
theorem rpow_eq_integral_gelfandShilov_exp_sub_one {σ μ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hμ : 0 ≤ μ) :
    μ ^ σ = ∫ s in Ioi 0, gelfandShilov (-σ) s * (Real.exp (-s * μ) - 1) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [Real.zero_rpow hσ0.ne']
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
    simp
  · have hcongr :
        (∫ s in Ioi 0, gelfandShilov (-σ) s * (Real.exp (-s * μ) - 1)) =
          ∫ s in Ioi 0,
            -(Real.Gamma (-σ))⁻¹ * (s ^ (-(σ + 1)) * (1 - Real.exp (-(μ * s) ^ (1 : ℝ)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [gelfandShilov_of_pos hs, Real.rpow_one]
      have hexp : s ^ (-σ - 1) = s ^ (-(σ + 1)) := by congr 1; ring
      have hexp2 : -s * μ = -(μ * s) := by ring
      rw [hexp, hexp2]
      ring
    rw [hcongr, integral_const_mul,
      TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow hμ_pos hσ0 hσ1, div_one]
    have hΓeq : Real.Gamma (1 - σ) = (-σ) * Real.Gamma (-σ) := by
      have h := Real.Gamma_add_one (s := -σ) (by linarith)
      rwa [show -σ + 1 = 1 - σ by ring] at h
    have hΓ1_pos : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos (by linarith)
    have hΓ_ne : Real.Gamma (-σ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hΓeq
      exact hΓ1_pos.ne' hΓeq
    rw [hΓeq]
    field_simp [hΓ_ne, hσ0.ne']

/-! ### Right-Sided Riemann–Liouville Fractional Derivative -/

/-- Right-sided Riemann–Liouville fractional derivative of order `β` acting on `f : ℝ → E`,
equal to `(-1)^k f^{(k)}(t)` when `β = k ∈ ℕ` (`k = ⌈β⌉₊`) and to
`(-1)^k (d/dt)^k ∫_t^∞ g_{k - β}(s - t) f(s) ds` otherwise. -/
noncomputable def riemannLiouvilleRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (β : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  let k : ℕ := Nat.ceil β
  if (k : ℝ) = β then
    ((-1 : ℂ) ^ k) • iteratedDeriv k f t
  else
    ((-1 : ℂ) ^ k) • iteratedDeriv k
      (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((k : ℝ) - β) (s - τ) • f s) t

/-- Unfolding equation for `riemannLiouvilleRight`. -/
theorem riemannLiouvilleRight_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (β : ℝ) (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleRight β f t =
      let k : ℕ := Nat.ceil β
      if (k : ℝ) = β then
        ((-1 : ℂ) ^ k) • iteratedDeriv k f t
      else
        ((-1 : ℂ) ^ k) • iteratedDeriv k
          (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((k : ℝ) - β) (s - τ) • f s) t := by
  rfl

/-- For non-integer `β > 0`, `⌈β⌉₊` coincides with `⌊β⌋₊ + 1`. -/
theorem natCeil_eq_floor_add_one {β : ℝ} (hβ : 0 < β) (hne : ∀ k : ℕ, (k : ℝ) ≠ β) :
    Nat.ceil β = Nat.floor β + 1 := by
  rw [Nat.ceil_eq_iff (by omega : Nat.floor β + 1 ≠ 0)]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    exact lt_of_le_of_ne (Nat.floor_le hβ.le) (hne (Nat.floor β))
  · push_cast
    exact (Nat.lt_floor_add_one β).le

/-- At natural-number order `β = k`, `riemannLiouvilleRight` reduces to `(-1)^k f^{(k)}(t)`. -/
@[simp, grind =]
theorem riemannLiouvilleRight_natCast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (k : ℕ) (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleRight (k : ℝ) f t = ((-1 : ℂ) ^ k) • iteratedDeriv k f t := by
  simp [riemannLiouvilleRight]

/-- For `k - 1 < β < k` (`k : ℕ`), `riemannLiouvilleRight` takes its integro-differential form
with integer order `k`. -/
theorem riemannLiouvilleRight_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {k : ℕ} {β : ℝ} (h1 : (k : ℝ) - 1 < β) (h2 : β < (k : ℝ))
    (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleRight β f t =
      ((-1 : ℂ) ^ k) • iteratedDeriv k
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((k : ℝ) - β) (s - τ) • f s) t := by
  have hk : Nat.ceil β = k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Nat.ceil_eq_zero.mpr (by simpa using h2.le)
    · rw [Nat.ceil_eq_iff hk0]
      have hk_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk_ge, Nat.cast_one]
      exact ⟨hk1 ▸ h1, h2.le⟩
  rw [riemannLiouvilleRight_def]
  dsimp only
  rw [hk]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h h2.ne'

/-- At order `β = 0`, `riemannLiouvilleRight` is the identity operator. -/
@[simp]
theorem riemannLiouvilleRight_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleRight 0 f t = f t := by
  simpa using riemannLiouvilleRight_natCast 0 f t

/-- At order `β = 1`, `riemannLiouvilleRight` is `-deriv f`. -/
@[simp]
theorem riemannLiouvilleRight_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleRight 1 f t = -deriv f t := by
  simpa [iteratedDeriv_one] using riemannLiouvilleRight_natCast 1 f t

/-- Complex scalar homogeneity of `riemannLiouvilleRight`. -/
@[simp]
theorem riemannLiouvilleRight_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] (β : ℝ) (c : ℂ) (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleRight β (fun s ↦ c • f s) t = c • riemannLiouvilleRight β f t := by
  rw [riemannLiouvilleRight_def, riemannLiouvilleRight_def]
  dsimp only
  split_ifs with hk
  · rw [iteratedDeriv_fun_const_smul_field, smul_comm]
  · have hfun :
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • (c • f s)) =
          fun τ ↦ c • ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s := by
      ext τ
      simp_rw [smul_comm (gelfandShilov ((Nat.ceil β : ℝ) - β) (_ - τ)) c (f _)]
      exact integral_smul c _
    rw [hfun, iteratedDeriv_fun_const_smul_field, smul_comm]

/-- Additivity of `riemannLiouvilleRight` under local integrability and smoothness hypotheses. -/
theorem riemannLiouvilleRight_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {β : ℝ} {f g : ℝ → E} {t : ℝ}
    (hf_int : (Nat.ceil β : ℝ) = β → ContDiffAt ℝ (Nat.ceil β) f t)
    (hg_int : (Nat.ceil β : ℝ) = β → ContDiffAt ℝ (Nat.ceil β) g t)
    (hf_frac : (Nat.ceil β : ℝ) ≠ β →
      (∀ᶠ τ in 𝓝 t,
        IntegrableOn (fun s ↦ gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) (Ioi τ)) ∧
      ContDiffAt ℝ (Nat.ceil β)
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) t)
    (hg_frac : (Nat.ceil β : ℝ) ≠ β →
      (∀ᶠ τ in 𝓝 t,
        IntegrableOn (fun s ↦ gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • g s) (Ioi τ)) ∧
      ContDiffAt ℝ (Nat.ceil β)
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • g s) t) :
    riemannLiouvilleRight β (fun s ↦ f s + g s) t =
      riemannLiouvilleRight β f t + riemannLiouvilleRight β g t := by
  rw [riemannLiouvilleRight_def, riemannLiouvilleRight_def, riemannLiouvilleRight_def]
  dsimp only
  split_ifs with hk
  · rw [iteratedDeriv_fun_add (hf_int hk) (hg_int hk), smul_add]
  · obtain ⟨hfi, hfc⟩ := hf_frac hk
    obtain ⟨hgi, hgc⟩ := hg_frac hk
    have hev :
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • (f s + g s)) =ᶠ[𝓝 t]
          (fun τ ↦ (∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) +
            ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • g s) := by
      filter_upwards [hfi, hgi] with τ hfτ hgτ
      simp_rw [smul_add]
      exact integral_add hfτ hgτ
    rw [(hev.iteratedDeriv (Nat.ceil β)).self_of_nhds, iteratedDeriv_fun_add hfc hgc, smul_add]

/-- Commutation of a continuous `ℂ`-linear map with `riemannLiouvilleRight`. -/
theorem ContinuousLinearMap.map_riemannLiouvilleRight {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F]
    (L : E →L[ℂ] F) {β : ℝ} {f : ℝ → E} {t : ℝ}
    (h_int : (Nat.ceil β : ℝ) = β → ContDiffAt ℝ (Nat.ceil β) f t)
    (h_frac : (Nat.ceil β : ℝ) ≠ β →
      (∀ᶠ τ in 𝓝 t,
        IntegrableOn (fun s ↦ gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) (Ioi τ)) ∧
      ContDiffAt ℝ (Nat.ceil β)
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) t) :
    L (riemannLiouvilleRight β f t) = riemannLiouvilleRight β (fun s ↦ L (f s)) t := by
  rw [riemannLiouvilleRight_def, riemannLiouvilleRight_def]
  dsimp only
  let Lℝ : E →L[ℝ] F := L.restrictScalars ℝ
  split_ifs with hk
  · rw [L.map_smul]
    congr 1
    exact (Lℝ.iteratedDeriv_comp_left (h_int hk) le_rfl).symm
  · obtain ⟨hfi, hfc⟩ := h_frac hk
    have hev :
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • L (f s)) =ᶠ[𝓝 t]
          (Lℝ ∘ fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) := by
      filter_upwards [hfi] with τ hfτ
      have hcomm := Lℝ.integral_comp_comm hfτ
      simpa [Lℝ, Function.comp_def] using hcomm
    rw [L.map_smul, (hev.iteratedDeriv (Nat.ceil β)).self_of_nhds,
      Lℝ.iteratedDeriv_comp_left hfc le_rfl]
    rfl

/-- Action of `riemannLiouvilleRight` on a scalar profile `φ : ℝ → ℂ` multiplying a fixed vector
`v : E`. -/
theorem riemannLiouvilleRight_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {β : ℝ} {φ : ℝ → ℂ} {t : ℝ} (v : E)
    (h_int : (Nat.ceil β : ℝ) = β → ContDiffAt ℝ (Nat.ceil β) φ t)
    (h_frac : (Nat.ceil β : ℝ) ≠ β →
      ContDiffAt ℝ (Nat.ceil β)
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • φ s) t) :
    riemannLiouvilleRight β (fun s ↦ φ s • v) t = riemannLiouvilleRight β φ t • v := by
  rw [riemannLiouvilleRight_def, riemannLiouvilleRight_def]
  dsimp only
  let L : ℂ →L[ℝ] E := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  split_ifs with hk
  · have hcomp : (fun s ↦ φ s • v) = L ∘ φ := rfl
    rw [hcomp, L.iteratedDeriv_comp_left (h_int hk) le_rfl]
    simp [L, smul_smul]
  · have hfun :
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • (φ s • v)) =
          L ∘ fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • φ s := by
      ext τ
      simp only [Function.comp_apply, L, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      simp_rw [← smul_assoc]
      exact integral_smul_const _ v
    rw [hfun, L.iteratedDeriv_comp_left (h_frac hk) le_rfl]
    simp [L, smul_smul]

/-! ### Exponential Eigenfunction Identity -/

private lemma iteratedDeriv_cexp_const_mul_real (k : ℕ) (c : ℂ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) t =
      c ^ k * Complex.exp (c * (t : ℂ)) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) =
      fun s : ℝ ↦ c ^ k * Complex.exp (c * (s : ℂ)) from funext ih]
    have hd1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
      Complex.ofRealCLM.hasDerivAt.const_mul c
    rw [(hd1.cexp.const_mul (c ^ k)).deriv]
    ring

/-- Higher-order signed time derivative of a complex exponential mode:
`(-1)^k (d/dt)^k [exp(-t z)] = z^k exp(-t z)`. -/
theorem neg_iteratedDeriv_cexp (k : ℕ) (z : ℂ) (t : ℝ) :
    ((-1 : ℂ) ^ k) * iteratedDeriv k (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * z)) t =
      z ^ k * Complex.exp (-(t : ℂ) * z) := by
  have hfun : (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * z)) =
      fun s : ℝ ↦ Complex.exp ((-z) * (s : ℂ)) := by ext s; ring_nf
  rw [hfun, iteratedDeriv_cexp_const_mul_real, show (-z) * (t : ℂ) = -(t : ℂ) * z by ring,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]

private lemma setIntegral_Ioi_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (τ : ℝ) :
    (∫ s in Ioi τ, g s) = ∫ p in Ioi (0 : ℝ), g (p + τ) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun s ↦ (Ioi τ).indicator g s) τ]
  congr 1 with p
  by_cases hp : 0 < p
  · simp [Set.indicator_of_mem, hp, show τ < p + τ by linarith]
  · simp [Set.indicator_of_notMem, hp, show ¬ τ < p + τ by linarith]

private lemma gelfandShilov_conv_cexp {ν : ℝ} {z : ℂ} (hν : 0 < ν) (hz : 0 < z.re) :
    (fun τ : ℝ ↦ ∫ s in Ioi τ, gelfandShilov ν (s - τ) • Complex.exp (-(s : ℂ) * z)) =
      fun τ : ℝ ↦ z ^ (-(ν : ℂ)) * Complex.exp (-(τ : ℂ) * z) := by
  ext τ
  rw [setIntegral_Ioi_shift]
  have hcongr :
      (∫ p in Ioi (0 : ℝ), gelfandShilov ν (p + τ - τ) • Complex.exp (-((p + τ : ℝ) : ℂ) * z)) =
        ∫ p in Ioi (0 : ℝ),
          ((gelfandShilov ν p : ℂ) * Complex.exp (-(p : ℂ) * z)) * Complex.exp (-(τ : ℂ) * z) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
    rw [add_sub_cancel_right, Complex.real_smul, Complex.ofReal_add,
      show -((p : ℂ) + (τ : ℂ)) * z = -(p : ℂ) * z + -(τ : ℂ) * z by ring,
      Complex.exp_add, mul_assoc]
  rw [hcongr, integral_mul_const, integral_gelfandShilov_cexp hν hz]

/-- Eigenfunction identity for `riemannLiouvilleRight` on `s ↦ exp(-s z)` for any `β : ℝ` and
`0 < re z`. -/
theorem riemannLiouvilleRight_cexp (β : ℝ) {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    riemannLiouvilleRight β (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * z)) t =
      z ^ (β : ℂ) * Complex.exp (-(t : ℂ) * z) := by
  rw [riemannLiouvilleRight_def]
  dsimp only
  split_ifs with hk
  · have hk' : (β : ℂ) = ((Nat.ceil β : ℕ) : ℂ) := by exact_mod_cast hk.symm
    rw [smul_eq_mul, neg_iteratedDeriv_cexp, hk', Complex.cpow_natCast]
  · have hν : 0 < (Nat.ceil β : ℝ) - β :=
      sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil β) (Ne.symm hk))
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
    rw [gelfandShilov_conv_cexp hν hz]
    have hsmul :
        iteratedDeriv (Nat.ceil β)
          (fun τ : ℝ ↦ z ^ (-(((Nat.ceil β : ℝ) - β : ℝ) : ℂ)) * Complex.exp (-(τ : ℂ) * z)) t =
          z ^ (-(((Nat.ceil β : ℝ) - β : ℝ) : ℂ)) *
            iteratedDeriv (Nat.ceil β) (fun τ : ℝ ↦ Complex.exp (-(τ : ℂ) * z)) t := by
      simpa only [smul_eq_mul] using
        iteratedDeriv_fun_const_smul_field (x := t) (n := Nat.ceil β)
          (z ^ (-(((Nat.ceil β : ℝ) - β : ℝ) : ℂ)))
          (fun τ : ℝ ↦ Complex.exp (-(τ : ℂ) * z))
    rw [hsmul, smul_eq_mul]
    calc
      (-1 : ℂ) ^ Nat.ceil β *
          (z ^ (-(((Nat.ceil β : ℝ) - β : ℝ) : ℂ)) *
            iteratedDeriv (Nat.ceil β) (fun τ : ℝ ↦ Complex.exp (-(τ : ℂ) * z)) t) =
        (z ^ (-(((Nat.ceil β : ℝ) - β : ℝ) : ℂ)) * z ^ ((Nat.ceil β : ℕ) : ℂ)) *
          Complex.exp (-(t : ℂ) * z) := by
        rw [mul_left_comm ((-1 : ℂ) ^ Nat.ceil β), neg_iteratedDeriv_cexp, Complex.cpow_natCast]
        ring
      _ = z ^ (β : ℂ) * Complex.exp (-(t : ℂ) * z) := by
        rw [← Complex.cpow_add _ _ hz_ne]
        congr 2; push_cast; ring

/-- Integer-order eigenfunction identity for `riemannLiouvilleRight` on fractional Fourier modes,
valid for all `0 ≤ μ` (including `μ = 0`) and all `θ : ℝ` when `α⁻¹ = k` (`1 ≤ k`). -/
theorem riemannLiouvilleRight_cexp_symbol_of_natCast {k : ℕ} {α θ μ : ℝ} (hk : 1 ≤ k)
    (hαk : (k : ℝ) = α⁻¹) (hμ : 0 ≤ μ) (t : ℝ) :
    riemannLiouvilleRight α⁻¹
      (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ))) t =
      Complex.exp (Complex.I * (θ / α)) * (μ : ℂ) *
        Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hαk_mul : α * (k : ℝ) = 1 := by rw [← inv_inv α, ← hαk, inv_mul_cancel₀ hk_pos.ne']
  rw [← hαk, riemannLiouvilleRight_natCast]
  have hfun :
      (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ))) =
        fun s : ℝ ↦ Complex.exp (-(s : ℂ) * (Complex.exp (Complex.I * θ) * (μ ^ α : ℝ))) := by
    ext s; ring_nf
  rw [hfun, smul_eq_mul, neg_iteratedDeriv_cexp]
  have hpow :
      (Complex.exp (Complex.I * θ) * ((μ ^ α : ℝ) : ℂ)) ^ k =
        Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)) * (μ : ℂ) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hμ, hαk_mul, Real.rpow_one]
    congr 2; rw [div_eq_mul_inv, ← hαk]; push_cast; ring
  rw [hpow, Complex.ofReal_div,
    show -(t : ℂ) * (Complex.exp (Complex.I * θ) * (μ ^ α : ℝ)) =
      -(t : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ) by ring]

/-- Fractional heat-wave Fourier-mode eigenfunction identity: for `0 < α ≤ 1`,
`|θ| ≤ α π / 2`, and `0 < μ`, applying `𝔻_t^{1/α}` to `s ↦ exp(-s e^{iθ} μ^α)` yields
`e^{iθ/α} μ exp(-t e^{iθ} μ^α)`. -/
theorem riemannLiouvilleRight_cexp_symbol {α θ μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hθ : |θ| ≤ α * Real.pi / 2) (hμ : 0 < μ) (t : ℝ) :
    riemannLiouvilleRight α⁻¹
      (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ))) t =
      Complex.exp (Complex.I * (θ / α)) * (μ : ℂ) *
        Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ)) := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · exact riemannLiouvilleRight_cexp_symbol_of_natCast (k := 1) le_rfl (by norm_num) hμ.le t
  · let z : ℂ := Complex.exp (Complex.I * θ) * ((μ ^ α : ℝ) : ℂ)
    have hθ_lt : |θ| < Real.pi / 2 := by
      have hpi : 0 < Real.pi / 2 := by positivity
      calc
        |θ| ≤ α * Real.pi / 2 := hθ
        _ = α * (Real.pi / 2) := by ring
        _ < 1 * (Real.pi / 2) := mul_lt_mul_of_pos_right hα_lt hpi
        _ = Real.pi / 2 := one_mul _
    have hθ_Ioo : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp hθ_lt
    have hμα_pos : 0 < μ ^ α := Real.rpow_pos_of_pos hμ α
    have hz_re : 0 < z.re := by
      have hre : z.re = Real.cos θ * μ ^ α := by
        dsimp only [z]
        rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      rw [hre]
      exact mul_pos (Real.cos_pos_of_mem_Ioo hθ_Ioo) hμα_pos
    have hfun :
        (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ))) =
          fun s : ℝ ↦ Complex.exp (-(s : ℂ) * z) := by ext s; dsimp only [z]; ring_nf
    rw [hfun, riemannLiouvilleRight_cexp α⁻¹ hz_re t]
    have hz_pow : z ^ ((α⁻¹ : ℝ) : ℂ) = Complex.exp (Complex.I * (θ / α)) * (μ : ℂ) := by
      let w : ℂ := (Real.log (μ ^ α) : ℂ) + Complex.I * (θ : ℂ)
      have hz_exp : z = Complex.exp w := by
        dsimp only [z, w]
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hμα_pos, mul_comm]
      have hw_im : w.im = θ := by simp [w]
      rw [hz_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w),
        Complex.log_exp (by linarith [hθ_Ioo.1, Real.pi_pos])
          (by linarith [hθ_Ioo.2, Real.pi_pos])]
      have hw_mul : w * ((α⁻¹ : ℝ) : ℂ) =
          (Real.log μ : ℂ) + Complex.I * ((θ / α : ℝ) : ℂ) := by
        dsimp only [w]
        rw [Real.log_rpow hμ]
        have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
        push_cast; rw [div_eq_mul_inv]
        calc
          ((α : ℂ) * (Real.log μ : ℂ) + Complex.I * (θ : ℂ)) * (α : ℂ)⁻¹ =
            (Real.log μ : ℂ) * ((α : ℂ) * (α : ℂ)⁻¹) +
              Complex.I * ((θ : ℂ) * (α : ℂ)⁻¹) := by ring
          _ = (Real.log μ : ℂ) + Complex.I * ((θ : ℂ) * (α : ℂ)⁻¹) := by
            rw [mul_inv_cancel₀ hαc, mul_one]
      rw [hw_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hμ, Complex.ofReal_div,
        mul_comm]
    rw [hz_pow, show -(t : ℂ) * z = -(t : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ) by
      dsimp only [z]; ring]

private lemma contDiff_cexp_neg_mul (c w : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ c * Complex.exp (-(s : ℂ) * w)) :=
  contDiff_const.mul ((Complex.ofRealCLM.contDiff.neg.mul contDiff_const).cexp)

/-- Vector-valued fractional heat-wave Fourier-mode eigenfunction identity on a complete complex
normed space `E`: for `0 < α ≤ 1`, `|θ| ≤ α π / 2`, `0 < μ`, and `v : E`, applying `𝔻_t^{1/α}` to
`s ↦ exp(-s e^{iθ} μ^α) • v` yields `(e^{iθ/α} μ exp(-t e^{iθ} μ^α)) • v`. -/
theorem riemannLiouvilleRight_cexp_symbol_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {α θ μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hθ : |θ| ≤ α * Real.pi / 2) (hμ : 0 < μ)
    (v : E) (t : ℝ) :
    riemannLiouvilleRight α⁻¹
      (fun s : ℝ ↦
        Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ)) • v) t =
      (Complex.exp (Complex.I * (θ / α)) * (μ : ℂ) *
        Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ))) • v := by
  let z : ℂ := Complex.exp (Complex.I * θ) * ((μ ^ α : ℝ) : ℂ)
  rw [riemannLiouvilleRight_smul_const v, riemannLiouvilleRight_cexp_symbol hα0 hα1 hθ hμ t]
  · intro _
    have hc : ContDiff ℝ (Nat.ceil α⁻¹) (fun s : ℝ ↦ (1 : ℂ) * Complex.exp (-(s : ℂ) * z)) :=
      contDiff_cexp_neg_mul 1 z
    simpa only [one_mul, z, mul_assoc] using hc.contDiffAt
  · intro hk
    have hα_lt : α < 1 := lt_of_le_of_ne hα1 fun h1 ↦ by subst h1; norm_num at hk
    have hθ_lt : |θ| < Real.pi / 2 := by
      have hpi : 0 < Real.pi / 2 := by positivity
      calc
        |θ| ≤ α * Real.pi / 2 := hθ
        _ < 1 * (Real.pi / 2) := by linarith [mul_lt_mul_of_pos_right hα_lt hpi]
        _ = Real.pi / 2 := one_mul _
    have hz_re : 0 < z.re := by
      have hre : z.re = Real.cos θ * μ ^ α := by
        dsimp only [z]
        rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      rw [hre]
      exact mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ_lt)) (Real.rpow_pos_of_pos hμ α)
    have hν : 0 < (Nat.ceil α⁻¹ : ℝ) - α⁻¹ :=
      sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil α⁻¹) (Ne.symm hk))
    have hfun :
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil α⁻¹ : ℝ) - α⁻¹) (s - τ) •
          Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (μ ^ α : ℝ))) =
          fun τ : ℝ ↦
            z ^ (-(((Nat.ceil α⁻¹ : ℝ) - α⁻¹ : ℝ) : ℂ)) * Complex.exp (-(τ : ℂ) * z) := by
      simpa only [z, mul_assoc] using gelfandShilov_conv_cexp hν hz_re
    rw [hfun]
    exact (contDiff_cexp_neg_mul _ z).contDiffAt

end Papers.arxiv_2105_00355
