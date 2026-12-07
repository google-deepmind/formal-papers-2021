module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uyen Le, Dmitry E. Pelinovsky, "Green's
   function for the fractional KdV equation on the periodic domain via Mittag-Leffler's
   function", arXiv:2101.02269 (v2), https://arxiv.org/abs/2101.02269, DOI:
   https://doi.org/10.1515/fca-2021-0063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2101_02269.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Appendix C Base: Integral Decomposition and Repeated Integration by Parts

Formalizes the real-variable core of Appendix C (`GreenFunction.tex` L923–996) of Uyen Le and
Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the periodic domain via
Mittag-Leffler's function* (`arXiv:2101.02269v2`), under standard Lean axioms:

- `appendixCParamA` $a = c^{1/\alpha}\cos(\pi/\alpha)$, `appendixCParamB`
  $b = c^{1/\alpha}\sin(\pi/\alpha)$ (`GreenFunction.tex` Eq. C.3 `\label{ab-c}`), and
  `appendixCParams_subcritical_bounds` ($a \in (0, 1)$, $b > 0$ for $c \in (0, c_\alpha)$ and
  $b \to +\infty$ as $c \to +\infty$ for $\alpha > 2$);
- `appendixCIntegral` $I(a, b)$, `appendixCIntegralOne` $I_1(a, b)$, and `appendixCIntegralTwo`
  $I_2(a, b)$ (`GreenFunction.tex` Eqs. C.2, C.4);
- `sech_half_sq_eq_four_mul_exp_div` and `appendix_c_leading_integral_bridge` (`GreenFunction.tex`
  Eq. C.1 `\label{G-3}`): exact algebraic bridge linking Eq. (5.2) to Eqs. (C.1)–(C.2);
- `sech_half_sq_le_four_exp_neg` and `integrable_and_tendsto_sech_sq_poly`: exponential domination
  and integrability/decay criteria for $\mathrm{sech}^2(t/2)$ polynomial-hyperbolic integrands;
- `appendix_c_integral_split_and_asymptotic`, `appendix_c_I2_uniform_bound`, and
  `appendix_c_I2_asymptotic_mul_a`: absolute integrability on $(0, \infty)$, exact split
  $I(a, b) = I_1(a, b) + I_2(a, b)$ (Eq. C.4), and fourfold integration-by-parts asymptotic
  $I_2(a, b) = -a / b^2 + O(a / b^4)$ (with uniform constant for $|a| \le 1/2$, $b \ge 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

/-- Leading-order asymptotic scale parameter $a = c^{1/\alpha}\cos(\pi/\alpha)$
(`GreenFunction.tex` Eq. C.3 `\label{ab-c}`). -/
def appendixCParamA (c α : ℝ) : ℝ :=
  c ^ (1 / α) * Real.cos (Real.pi / α)

/-- Unfolding formula for `appendixCParamA`. -/
theorem appendixCParamA_def (c α : ℝ) :
    appendixCParamA c α = c ^ (1 / α) * Real.cos (Real.pi / α) :=
  (rfl)

/-- Leading-order oscillation parameter $b = c^{1/\alpha}\sin(\pi/\alpha)$
(`GreenFunction.tex` Eq. C.3 `\label{ab-c}`). -/
def appendixCParamB (c α : ℝ) : ℝ :=
  c ^ (1 / α) * Real.sin (Real.pi / α)

/-- Unfolding formula for `appendixCParamB`. -/
theorem appendixCParamB_def (c α : ℝ) :
    appendixCParamB c α = c ^ (1 / α) * Real.sin (Real.pi / α) :=
  (rfl)

/-- **Parameter regime in Appendix C (`GreenFunction.tex` Eq. C.3, L945–946)**: for $\alpha > 2$ and
subcritical wave speed $c \in (0, c_\alpha)$, $a = c^{1/\alpha}\cos(\pi/\alpha) \in (0, 1)$ and
$b = c^{1/\alpha}\sin(\pi/\alpha) > 0$, with $b \to +\infty$ as $c \to +\infty$. -/
theorem appendixCParams_subcritical_bounds {α : ℝ} (hα : 2 < α) :
    (∀ c ∈ Set.Ioo 0 (criticalSpeed α),
      0 < appendixCParamA c α ∧ appendixCParamA c α < 1 ∧ 0 < appendixCParamB c α) ∧
    Tendsto (fun c : ℝ ↦ appendixCParamB c α) atTop atTop := by
  have hα0 : 0 < α := by linarith
  have hpi_div_pos : 0 < Real.pi / α := div_pos Real.pi_pos hα0
  have hpi_div_lt_half : Real.pi / α < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hα0 two_pos]; nlinarith [Real.pi_pos]
  have hpi_div_lt_pi : Real.pi / α < Real.pi := by linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (Real.pi / α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi_div_lt_half⟩
  have hsin_pos : 0 < Real.sin (Real.pi / α) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_div_pos hpi_div_lt_pi
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · have hc_rpow_pos : 0 < c ^ (1 / α) := Real.rpow_pos_of_pos hc.1 _
    refine ⟨mul_pos hc_rpow_pos hcos_pos, ?_, mul_pos hc_rpow_pos hsin_pos⟩
    have hlt : c ^ (1 / α) < (criticalSpeed α) ^ (1 / α) :=
      Real.rpow_lt_rpow hc.1.le hc.2 (one_div_pos.mpr hα0)
    have hcrit : (criticalSpeed α) ^ (1 / α) = (Real.cos (Real.pi / α))⁻¹ := by
      rw [criticalSpeed_def, ← Real.rpow_mul hcos_pos.le, neg_mul,
        mul_one_div_cancel hα0.ne', Real.rpow_neg_one]
    rw [appendixCParamA_def]
    rw [hcrit] at hlt
    exact (mul_lt_mul_of_pos_right hlt hcos_pos).trans_eq (inv_mul_cancel₀ hcos_pos.ne')
  · simpa [appendixCParamB_def] using
      Filter.Tendsto.atTop_mul_const hsin_pos (tendsto_rpow_atTop (one_div_pos.mpr hα0))

/-- Oscillatory sech-squared integral $I(a, b) = \int_0^\infty \mathrm{sech}^2(t/2)
\mathrm{e}^{at} \cos(bt)\,\mathrm{d}t$ (`GreenFunction.tex` Eq. C.2 `\label{int-a-b}`). -/
def appendixCIntegral (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.exp (a * t) * Real.cos (b * t)

/-- Unfolding formula for `appendixCIntegral`. -/
theorem appendixCIntegral_def (a b : ℝ) :
    appendixCIntegral a b =
      ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.exp (a * t) * Real.cos (b * t) :=
  (rfl)

/-- Even-part integral $I_1(a, b) = \int_0^\infty \mathrm{sech}^2(t/2)\cosh(at)\cos(bt)\,
\mathrm{d}t$ (`GreenFunction.tex` Eq. C.4 `\label{int-split}`). -/
def appendixCIntegralOne (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t)

/-- Unfolding formula for `appendixCIntegralOne`. -/
theorem appendixCIntegralOne_def (a b : ℝ) :
    appendixCIntegralOne a b =
      ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t) :=
  (rfl)

/-- Odd-part integral $I_2(a, b) = \int_0^\infty \mathrm{sech}^2(t/2)\sinh(at)\cos(bt)\,
\mathrm{d}t$ (`GreenFunction.tex` Eq. C.4 `\label{int-split}`). -/
def appendixCIntegralTwo (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.cos (b * t)

/-- Unfolding formula for `appendixCIntegralTwo`. -/
theorem appendixCIntegralTwo_def (a b : ℝ) :
    appendixCIntegralTwo a b =
      ∫ t in Set.Ioi (0 : ℝ), Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.cos (b * t) :=
  (rfl)

/-- Algebraic bridge $\mathrm{sech}^2(t / 2) = \frac{4 \mathrm{e}^t}{(1 + \mathrm{e}^t)^2}$
connecting Eq. (5.2) to Eqs. (C.1)–(C.2). -/
theorem sech_half_sq_eq_four_mul_exp_div (t : ℝ) :
    Real.sech (t / 2) ^ 2 = 4 * Real.exp t / (1 + Real.exp t) ^ 2 := by
  rw [Real.sech_def, Real.cosh_eq, Real.exp_neg, inv_pow]
  have he2 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.rpow_two, ← Real.exp_mul]; congr 1; ring
  rw [he2]
  have hu : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hd1 : (Real.exp (t / 2) + (Real.exp (t / 2))⁻¹) / 2 ≠ 0 := by positivity
  have hd2 : (1 + Real.exp (t / 2) ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hu, hd1, hd2]
  ring

/-- **Leading-order integral bridge (`GreenFunction.tex` Eq. C.1 `\label{G-3}`)**: substituting
$\frac{\mathrm{e}^t}{(1 + \mathrm{e}^t)^2} = \frac{1}{4}\mathrm{sech}^2(t/2)$ into the leading
Mittag-Leffler integral representation yields $\frac{1}{2\pi\alpha c} I(a, b)$. -/
theorem appendix_c_leading_integral_bridge {α c : ℝ} (hα : 2 < α)
    (hc : c ∈ Set.Ioo 0 (criticalSpeed α)) :
    let a := appendixCParamA c α
    let b := appendixCParamB c α
    (1 / (Real.pi * c)) *
      ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp t / (1 + Real.exp t) ^ 2) * ((2 / α) * Real.exp (a * t) * Real.cos (b * t)) =
      (1 / (2 * Real.pi * α * c)) * appendixCIntegral a b := by
  dsimp only
  set a := appendixCParamA c α
  set b := appendixCParamB c α
  have hα0 : α ≠ 0 := by linarith
  have hc0 : c ≠ 0 := hc.1.ne'
  have hpt : ∀ t : ℝ,
      (Real.exp t / (1 + Real.exp t) ^ 2) * ((2 / α) * Real.exp (a * t) * Real.cos (b * t)) =
        (1 / (2 * α)) * (Real.sech (t / 2) ^ 2 * Real.exp (a * t) * Real.cos (b * t)) := by
    intro t
    rw [sech_half_sq_eq_four_mul_exp_div]
    have hd : (1 + Real.exp t) ^ 2 ≠ 0 := by positivity
    field_simp [hα0, hd]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpt t, integral_const_mul,
    appendixCIntegral_def, ← mul_assoc]
  have hcoeff : (1 / (Real.pi * c)) * (1 / (2 * α)) = 1 / (2 * Real.pi * α * c) := by
    field_simp [Real.pi_ne_zero, hα0, hc0]
  rw [hcoeff]

/-- Pointwise exponential upper bound $\mathrm{sech}^2(t / 2) \le 4\mathrm{e}^{-t}$. -/
lemma sech_half_sq_le_four_exp_neg (t : ℝ) :
    Real.sech (t / 2) ^ 2 ≤ 4 * Real.exp (-t) := by
  rw [Real.sech_def, inv_pow, Real.cosh_eq]
  have hge : Real.exp (t / 2) / 2 ≤ (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 := by
    linarith [Real.exp_pos (-(t / 2))]
  have hsq : (Real.exp (t / 2) / 2) ^ 2 ≤ ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  have hinv := inv_anti₀ (by positivity) hsq
  refine hinv.trans_eq ?_
  have he2 : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [← Real.rpow_two, ← Real.exp_mul]; congr 1; ring
  rw [div_pow, he2, Real.exp_neg]
  field_simp [(Real.exp_pos t).ne']
  ring

private lemma hasDerivAt_sech_half_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sech (u / 2) ^ 2)
      (-(Real.sech (t / 2) ^ 2 * Real.tanh (t / 2))) t := by
  have hhalf : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hch_ne : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsech : HasDerivAt (fun u : ℝ ↦ Real.sech (u / 2))
      (-(Real.sinh (t / 2) * (1 / 2)) / Real.cosh (t / 2) ^ 2) t := by
    simp_rw [Real.sech_def]
    exact hhalf.cosh.inv hch_ne
  refine (hsech.pow 2).congr_deriv ?_
  rw [Real.sech_def, Real.tanh_eq_sinh_div_cosh]
  set c := Real.cosh (t / 2)
  set s := Real.sinh (t / 2)
  norm_num
  field_simp [hch_ne]

private lemma hasDerivAt_tanh_half (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.tanh (u / 2)) ((1 - Real.tanh (t / 2) ^ 2) / 2) t := by
  have hhalf : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hch_ne : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have htanh0 : HasDerivAt (fun u : ℝ ↦ Real.tanh (u / 2))
      ((Real.cosh (t / 2) * (1 / 2) * Real.cosh (t / 2) -
        Real.sinh (t / 2) * (Real.sinh (t / 2) * (1 / 2))) /
        Real.cosh (t / 2) ^ 2) t := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact hhalf.sinh.div hhalf.cosh hch_ne
  refine htanh0.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  set c := Real.cosh (t / 2)
  set s := Real.sinh (t / 2)
  field_simp [hch_ne]

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u),
    div_le_one (Real.cosh_pos u), abs_le, Real.sinh_eq, Real.cosh_eq]
  exact ⟨by linarith [Real.exp_pos u], by linarith [Real.exp_pos (-u)]⟩

private lemma poly_step_deriv (a : ℝ) (P P' Q Q' : ℝ → ℝ)
    (hP : ∀ x : ℝ, HasDerivAt P (P' x) x) (hQ : ∀ x : ℝ, HasDerivAt Q (Q' x) x) (t : ℝ) :
    let τ := Real.tanh (t / 2)
    HasDerivAt
      (fun u : ℝ ↦ Real.sech (u / 2) ^ 2 *
        (P (Real.tanh (u / 2)) * Real.sinh (a * u) +
          Q (Real.tanh (u / 2)) * Real.cosh (a * u)))
      (Real.sech (t / 2) ^ 2 *
        ((P' τ * ((1 - τ ^ 2) / 2) - τ * P τ + a * Q τ) * Real.sinh (a * t) +
          (Q' τ * ((1 - τ ^ 2) / 2) - τ * Q τ + a * P τ) * Real.cosh (a * t))) t := by
  have hd_s2 := hasDerivAt_sech_half_sq t
  have hd_τ := hasDerivAt_tanh_half t
  have hau : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hd_P := (hP (Real.tanh (t / 2))).comp t hd_τ
  have hd_Q := (hQ (Real.tanh (t / 2))).comp t hd_τ
  have hd_inner := (hd_P.mul hau.sinh).add (hd_Q.mul hau.cosh)
  refine (hd_s2.mul hd_inner).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  ring

/-- Integrability on $(0, \infty)$ and vanishing at $+\infty$ for $\mathrm{sech}^2(t/2)$ multiplied
by continuous functions of $\tanh(t/2)$ times $\sinh(at)$ and $\cosh(at)$ when $|a| < 1$. -/
lemma integrable_and_tendsto_sech_sq_poly {a : ℝ} (ha : |a| < 1) (P Q : ℝ → ℝ)
    (hP : Continuous P) (hQ : Continuous Q) :
    let φ : ℝ → ℝ := fun t ↦ Real.sech (t / 2) ^ 2 *
      (P (Real.tanh (t / 2)) * Real.sinh (a * t) + Q (Real.tanh (t / 2)) * Real.cosh (a * t))
    IntegrableOn φ (Set.Ioi 0) ∧ Tendsto φ atTop (𝓝 0) := by
  obtain ⟨MP, hMP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.image
    (continuous_abs.comp hP)).bddAbove
  obtain ⟨MQ, hMQ⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.image
    (continuous_abs.comp hQ)).bddAbove
  set K := max 1 (4 * (max 0 MP + max 0 MQ))
  have hδ_neg : |a| - 1 < 0 := sub_neg.mpr ha
  let φ : ℝ → ℝ := fun t ↦ Real.sech (t / 2) ^ 2 *
    (P (Real.tanh (t / 2)) * Real.sinh (a * t) + Q (Real.tanh (t / 2)) * Real.cosh (a * t))
  have hbd : ∀ t : ℝ, 0 ≤ t → ‖φ t‖ ≤ K * Real.exp ((|a| - 1) * t) := by
    intro t ht
    have hτ_mem : Real.tanh (t / 2) ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_tanh_le_one _)
    have hP_le : |P (Real.tanh (t / 2))| ≤ max 0 MP :=
      (hMP ⟨_, hτ_mem, rfl⟩).trans (le_max_right _ _)
    have hQ_le : |Q (Real.tanh (t / 2))| ≤ max 0 MQ :=
      (hMQ ⟨_, hτ_mem, rfl⟩).trans (le_max_right _ _)
    have h_abs : |a * t| = |a| * t := by rw [abs_mul, abs_of_nonneg ht]
    have he1 : Real.exp (a * t) ≤ Real.exp (|a| * t) := h_abs ▸ Real.exp_le_exp.mpr (le_abs_self _)
    have he2 : Real.exp (-(a * t)) ≤ Real.exp (|a| * t) :=
      h_abs ▸ Real.exp_le_exp.mpr (neg_le_abs _)
    have hsh_le : |Real.sinh (a * t)| ≤ Real.exp (|a| * t) := by
      rw [Real.sinh_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ two_pos, abs_le]
      exact ⟨by linarith [Real.exp_pos (a * t)], by linarith [Real.exp_pos (-(a * t))]⟩
    have hch_le : |Real.cosh (a * t)| ≤ Real.exp (|a| * t) := by
      rw [Real.cosh_eq, abs_of_pos (by positivity)]; linarith
    dsimp only [φ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hinner : |P (Real.tanh (t / 2)) * Real.sinh (a * t) +
        Q (Real.tanh (t / 2)) * Real.cosh (a * t)| ≤
        (max 0 MP + max 0 MQ) * Real.exp (|a| * t) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_mul hP_le hsh_le (abs_nonneg _) (le_max_left 0 MP),
        mul_le_mul hQ_le hch_le (abs_nonneg _) (le_max_left 0 MQ)]
    calc Real.sech (t / 2) ^ 2 * |P (Real.tanh (t / 2)) * Real.sinh (a * t) +
          Q (Real.tanh (t / 2)) * Real.cosh (a * t)|
        ≤ (4 * Real.exp (-t)) * ((max 0 MP + max 0 MQ) * Real.exp (|a| * t)) :=
          mul_le_mul (sech_half_sq_le_four_exp_neg t) hinner (abs_nonneg _) (by positivity)
      _ = (4 * (max 0 MP + max 0 MQ)) * Real.exp ((|a| - 1) * t) := by
          rw [show (4 * Real.exp (-t)) * ((max 0 MP + max 0 MQ) * Real.exp (|a| * t)) =
            4 * (max 0 MP + max 0 MQ) * (Real.exp (-t) * Real.exp (|a| * t)) by ring,
            ← Real.exp_add, show -t + |a| * t = (|a| - 1) * t by ring]
      _ ≤ K * Real.exp ((|a| - 1) * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hcont_φ : Continuous φ := by
    dsimp only [φ]
    have hcont_s : Continuous Real.sech := by
      rw [show Real.sech = fun u ↦ (Real.cosh u)⁻¹ from funext Real.sech_def]
      exact Continuous.inv₀ Real.continuous_cosh fun u ↦ (Real.cosh_pos u).ne'
    have hcont_τ : Continuous Real.tanh := by
      rw [show Real.tanh = fun u ↦ Real.sinh u / Real.cosh u from
        funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun u ↦ (Real.cosh_pos u).ne'
    fun_prop
  refine ⟨?_, ?_⟩
  · refine ((integrableOn_exp_mul_Ioi hδ_neg 0).const_mul K).mono'
      hcont_φ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbd t (mem_Ioi.mp ht).le
  · refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp ((|a| - 1) * t)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact hbd t ht
    · have h0 := (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg hδ_neg Filter.tendsto_id)).const_mul K
      rw [mul_zero] at h0
      exact h0.congr fun _ ↦ rfl

private lemma integrableOn_mul_cos {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) (b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ f t * Real.cos (b * t)) (Set.Ioi 0) := by
  refine hf.norm.mono'
    (hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma integral_Ioi_ibp_cos {f f' : ℝ → ℝ} (hdf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf : IntegrableOn f (Set.Ioi 0)) (hf' : IntegrableOn f' (Set.Ioi 0))
    (hflim : Tendsto f atTop (𝓝 0)) {b : ℝ} (hb : 0 < b) :
    (∫ t in Set.Ioi (0 : ℝ), f t * Real.cos (b * t)) =
      -(1 / b) * ∫ t in Set.Ioi (0 : ℝ), f' t * Real.sin (b * t) := by
  have hcont_f : Continuous f := Differentiable.continuous fun t ↦ (hdf t).differentiableAt
  let B : ℝ → ℝ := fun t ↦ f t * Real.sin (b * t) / b
  have hB_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt B ((1 / b) * (f' t * Real.sin (b * t)) + f t * Real.cos (b * t)) t := by
    intro t _
    have hbt : HasDerivAt (fun u : ℝ ↦ b * u) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    refine (((hdf t).mul hbt.sin).div_const b).congr_deriv ?_
    field_simp [hb.ne']
  have hint_cos : IntegrableOn (fun t : ℝ ↦ f t * Real.cos (b * t)) (Set.Ioi 0) :=
    integrableOn_mul_cos hf b
  have hint_sin : IntegrableOn (fun t : ℝ ↦ f' t * Real.sin (b * t)) (Set.Ioi 0) := by
    refine hf'.norm.mono'
      (hf'.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |f t| / b) ?_ ?_
    · exact Eventually.of_forall fun t ↦ by
        dsimp only [B]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hb]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hb.le
    · simpa using (hflim.abs.div_const b)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by dsimp only [B]; fun_prop))
    hB_deriv ((hint_sin.const_mul (1 / b)).add hint_cos) hB_lim
  rw [integral_add (hint_sin.const_mul (1 / b)) hint_cos, integral_const_mul] at hftc
  dsimp only [B] at hftc
  rw [mul_zero, Real.sin_zero, mul_zero, zero_div, sub_zero] at hftc
  linarith

private lemma integral_Ioi_ibp_sin {f f' : ℝ → ℝ} (hdf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf : IntegrableOn f (Set.Ioi 0)) (hf' : IntegrableOn f' (Set.Ioi 0))
    (hflim : Tendsto f atTop (𝓝 0)) {b : ℝ} (hb : 0 < b) :
    (∫ t in Set.Ioi (0 : ℝ), f t * Real.sin (b * t)) =
      f 0 / b + (1 / b) * ∫ t in Set.Ioi (0 : ℝ), f' t * Real.cos (b * t) := by
  have hcont_f : Continuous f := Differentiable.continuous fun t ↦ (hdf t).differentiableAt
  let B : ℝ → ℝ := fun t ↦ -(f t * Real.cos (b * t)) / b
  have hB_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt B (-(1 / b) * (f' t * Real.cos (b * t)) + f t * Real.sin (b * t)) t := by
    intro t _
    have hbt : HasDerivAt (fun u : ℝ ↦ b * u) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    refine ((((hdf t).mul hbt.cos).neg).div_const b).congr_deriv ?_
    field_simp [hb.ne']; ring
  have hint_sin : IntegrableOn (fun t : ℝ ↦ f t * Real.sin (b * t)) (Set.Ioi 0) := by
    refine hf.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hint_cos : IntegrableOn (fun t : ℝ ↦ f' t * Real.cos (b * t)) (Set.Ioi 0) :=
    integrableOn_mul_cos hf' b
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |f t| / b) ?_ ?_
    · exact Eventually.of_forall fun t ↦ by
        dsimp only [B]
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos hb]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hb.le
    · simpa using (hflim.abs.div_const b)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by dsimp only [B]; fun_prop))
    hB_deriv ((hint_cos.const_mul (-(1 / b))).add hint_sin) hB_lim
  rw [integral_add (hint_cos.const_mul (-(1 / b))) hint_sin, integral_const_mul] at hftc
  dsimp only [B] at hftc
  rw [mul_zero, Real.cos_zero, mul_one, zero_sub, neg_div, neg_neg] at hftc
  linarith

private def polyP4 (a : ℝ) : ℝ → ℝ := fun τ ↦
  1 - 3 * a ^ 2 + a ^ 4 + (-15 / 2 + 9 * a ^ 2) * τ ^ 2 + (15 / 2) * τ ^ 4

private def polyQ4 (a : ℝ) : ℝ → ℝ := fun τ ↦
  a * ((8 - 4 * a ^ 2) * τ - 12 * τ ^ 3)

private def phi4 (a t : ℝ) : ℝ :=
  Real.sech (t / 2) ^ 2 *
    (polyP4 a (Real.tanh (t / 2)) * Real.sinh (a * t) +
      polyQ4 a (Real.tanh (t / 2)) * Real.cosh (a * t))

private lemma appendix_c_I2_ibp_exact {a : ℝ} (ha : |a| < 1) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (phi4 a) (Set.Ioi 0) ∧
    appendixCIntegralTwo a b - (-a / b ^ 2) =
      (a * (-3 / 2 + a ^ 2) + ∫ t in Set.Ioi (0 : ℝ), phi4 a t * Real.cos (b * t)) *
        (1 / b ^ 4) := by
  let P₀ : ℝ → ℝ := fun _ ↦ 1
  let Q₀ : ℝ → ℝ := fun _ ↦ 0
  let P₁ : ℝ → ℝ := fun τ ↦ -τ
  let Q₁ : ℝ → ℝ := fun _ ↦ a
  let P₂ : ℝ → ℝ := fun τ ↦ -1 / 2 + a ^ 2 + (3 / 2) * τ ^ 2
  let Q₂ : ℝ → ℝ := fun τ ↦ -2 * a * τ
  let P₃ : ℝ → ℝ := fun τ ↦ (2 - 3 * a ^ 2) * τ - 3 * τ ^ 3
  let Q₃ : ℝ → ℝ := fun τ ↦ (-3 / 2) * a + a ^ 3 + (9 / 2) * a * τ ^ 2
  let mkPhi : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun P Q t ↦
    Real.sech (t / 2) ^ 2 *
      (P (Real.tanh (t / 2)) * Real.sinh (a * t) + Q (Real.tanh (t / 2)) * Real.cosh (a * t))
  let φ₀ := mkPhi P₀ Q₀
  let φ₁ := mkPhi P₁ Q₁
  let φ₂ := mkPhi P₂ Q₂
  let φ₃ := mkPhi P₃ Q₃
  have hd01 : ∀ t : ℝ, HasDerivAt φ₀ (φ₁ t) t := fun t ↦ by
    refine (poly_step_deriv a P₀ (fun _ ↦ 0) Q₀ (fun _ ↦ 0)
      (fun x ↦ hasDerivAt_const x 1) (fun x ↦ hasDerivAt_const x 0) t).congr_deriv ?_
    dsimp only [φ₁, mkPhi, P₀, Q₀, P₁, Q₁]; ring
  have hd12 : ∀ t : ℝ, HasDerivAt φ₁ (φ₂ t) t := fun t ↦ by
    refine (poly_step_deriv a P₁ (fun _ ↦ -1) Q₁ (fun _ ↦ 0)
      (fun x ↦ (hasDerivAt_id x).neg) (fun x ↦ hasDerivAt_const x a) t).congr_deriv ?_
    dsimp only [φ₂, mkPhi, P₁, Q₁, P₂, Q₂]; ring
  have hd23 : ∀ t : ℝ, HasDerivAt φ₂ (φ₃ t) t := fun t ↦ by
    have hP₂' : ∀ x : ℝ, HasDerivAt P₂ (3 * x) x := fun x ↦ by
      dsimp only [P₂]
      refine ((hasDerivAt_const x (-1 / 2 + a ^ 2)).add
        ((hasDerivAt_pow 2 x).const_mul (3 / 2))).congr_deriv (by ring)
    have hQ₂' : ∀ x : ℝ, HasDerivAt Q₂ (-2 * a) x := fun x ↦ by
      dsimp only [Q₂]; simpa using (hasDerivAt_id x).const_mul (-2 * a)
    refine (poly_step_deriv a P₂ (fun x ↦ 3 * x) Q₂ (fun _ ↦ -2 * a) hP₂' hQ₂' t).congr_deriv ?_
    dsimp only [φ₃, mkPhi, P₂, Q₂, P₃, Q₃]; ring
  have hd34 : ∀ t : ℝ, HasDerivAt φ₃ (phi4 a t) t := fun t ↦ by
    have hP₃' : ∀ x : ℝ, HasDerivAt P₃ ((2 - 3 * a ^ 2) - 9 * x ^ 2) x := fun x ↦ by
      dsimp only [P₃]
      refine (((hasDerivAt_id x).const_mul (2 - 3 * a ^ 2)).sub
        ((hasDerivAt_pow 3 x).const_mul 3)).congr_deriv (by ring)
    have hQ₃' : ∀ x : ℝ, HasDerivAt Q₃ (9 * a * x) x := fun x ↦ by
      dsimp only [Q₃]
      refine ((hasDerivAt_const x ((-3 / 2) * a + a ^ 3)).add
        ((hasDerivAt_pow 2 x).const_mul ((9 / 2) * a))).congr_deriv (by ring)
    refine (poly_step_deriv a P₃ _ Q₃ _ hP₃' hQ₃' t).congr_deriv ?_
    dsimp only [phi4, polyP4, polyQ4, P₃, Q₃]; ring
  obtain ⟨hint0, hlim0⟩ := integrable_and_tendsto_sech_sq_poly ha P₀ Q₀ (by fun_prop) (by fun_prop)
  obtain ⟨hint1, hlim1⟩ := integrable_and_tendsto_sech_sq_poly ha P₁ Q₁ (by fun_prop) (by fun_prop)
  obtain ⟨hint2, hlim2⟩ := integrable_and_tendsto_sech_sq_poly ha P₂ Q₂ (by fun_prop) (by fun_prop)
  obtain ⟨hint3, hlim3⟩ := integrable_and_tendsto_sech_sq_poly ha P₃ Q₃ (by fun_prop) (by fun_prop)
  obtain ⟨hint4, _⟩ := integrable_and_tendsto_sech_sq_poly ha (polyP4 a) (polyQ4 a)
    (by unfold polyP4; fun_prop) (by unfold polyQ4; fun_prop)
  have hφ₁_zero : φ₁ 0 = a := by
    dsimp only [φ₁, mkPhi, P₁, Q₁]; simp [Real.sech_def, Real.tanh_eq_sinh_div_cosh]
  have hφ₃_zero : φ₃ 0 = a * (-3 / 2 + a ^ 2) := by
    dsimp only [φ₃, mkPhi, P₃, Q₃]; simp [Real.sech_def, Real.tanh_eq_sinh_div_cosh]; ring
  have hI2_eq_φ₀ : appendixCIntegralTwo a b = ∫ t in Set.Ioi (0 : ℝ), φ₀ t * Real.cos (b * t) := by
    rw [appendixCIntegralTwo_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [φ₀, mkPhi, P₀, Q₀]; ring
  have hs1 := integral_Ioi_ibp_cos hd01 hint0 hint1 hlim0 hb
  have hs2 := integral_Ioi_ibp_sin hd12 hint1 hint2 hlim1 hb
  have hs3 := integral_Ioi_ibp_cos hd23 hint2 hint3 hlim2 hb
  have hs4 := integral_Ioi_ibp_sin hd34 hint3 hint4 hlim3 hb
  rw [hφ₁_zero] at hs2; rw [hφ₃_zero] at hs4
  refine ⟨hint4, ?_⟩
  rw [hI2_eq_φ₀, hs1, hs2, hs3, hs4]
  generalize (∫ t in Set.Ioi (0 : ℝ), phi4 a t * Real.cos (b * t)) = J
  field_simp [hb.ne']; ring

/-- **Appendix C rigorous integral decomposition and $I_2$ asymptotic (`GreenFunction.tex` Eqs.
C.2, C.4, and L965–967)**: for every $a \in (-1, 1)$ and $b \in \mathbb{R}$, the integrals
$I(a, b)$, $I_1(a, b)$, and $I_2(a, b)$ converge absolutely on $(0, \infty)$ with
$I(a, b) = I_1(a, b) + I_2(a, b)$, and as $b \to +\infty$,
$$I_2(a, b) = -\frac{a}{b^2} + O\left(\frac{1}{b^4}\right).$$ -/
theorem appendix_c_integral_split_and_asymptotic {a : ℝ} (ha : |a| < 1) :
    (∀ b : ℝ,
      IntegrableOn
        (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.exp (a * t) * Real.cos (b * t)) (Set.Ioi 0) ∧
      IntegrableOn
        (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t)) (Set.Ioi 0) ∧
      IntegrableOn
        (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.cos (b * t)) (Set.Ioi 0) ∧
      appendixCIntegral a b = appendixCIntegralOne a b + appendixCIntegralTwo a b) ∧
    (fun b : ℝ ↦ appendixCIntegralTwo a b - (-a / b ^ 2))
      =O[Filter.atTop] (fun b : ℝ ↦ 1 / b ^ 4) := by
  have hsplit_all : ∀ b : ℝ,
      IntegrableOn
        (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.exp (a * t) * Real.cos (b * t)) (Set.Ioi 0) ∧
      IntegrableOn
        (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t)) (Set.Ioi 0) ∧
      IntegrableOn
        (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.cos (b * t)) (Set.Ioi 0) ∧
      appendixCIntegral a b = appendixCIntegralOne a b + appendixCIntegralTwo a b := by
    intro b
    have hI1_dom : IntegrableOn (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.cosh (a * t))
        (Set.Ioi 0) :=
      (integrable_and_tendsto_sech_sq_poly ha (fun _ ↦ 0) (fun _ ↦ 1) continuous_const
        continuous_const).1.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi
    have hI2_dom : IntegrableOn (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.sinh (a * t))
        (Set.Ioi 0) :=
      (integrable_and_tendsto_sech_sq_poly ha (fun _ ↦ 1) (fun _ ↦ 0) continuous_const
        continuous_const).1.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi
    have hI1 := integrableOn_mul_cos hI1_dom b
    have hI2 := integrableOn_mul_cos hI2_dom b
    have hpt : ∀ t : ℝ,
        Real.sech (t / 2) ^ 2 * Real.exp (a * t) * Real.cos (b * t) =
          Real.sech (t / 2) ^ 2 * Real.cosh (a * t) * Real.cos (b * t) +
            Real.sech (t / 2) ^ 2 * Real.sinh (a * t) * Real.cos (b * t) := by
      intro t; rw [← Real.cosh_add_sinh]; ring
    have hI : IntegrableOn
        (fun t : ℝ ↦ Real.sech (t / 2) ^ 2 * Real.exp (a * t) * Real.cos (b * t)) (Set.Ioi 0) :=
      (hI1.add hI2).congr_fun (fun t _ ↦ (hpt t).symm) measurableSet_Ioi
    refine ⟨hI, hI1, hI2, ?_⟩
    rw [appendixCIntegral_def, appendixCIntegralOne_def, appendixCIntegralTwo_def,
      ← integral_add hI1 hI2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpt t
  refine ⟨hsplit_all, ?_⟩
  have hint4 : IntegrableOn (phi4 a) (Set.Ioi 0) := (appendix_c_I2_ibp_exact ha zero_lt_one).1
  set M₄ := |a * (-3 / 2 + a ^ 2)| + ∫ t in Set.Ioi (0 : ℝ), ‖phi4 a t‖
  rw [Asymptotics.isBigO_iff]
  refine ⟨M₄, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with b hb1
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hexact := (appendix_c_I2_ibp_exact ha hb_pos).2
  have hb4_pos : (0 : ℝ) < 1 / b ^ 4 := by positivity
  rw [hexact, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hb4_pos]
  refine mul_le_mul_of_nonneg_right ?_ hb4_pos.le
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrableOn_mul_cos hint4 b).norm hint4.norm measurableSet_Ioi fun t _ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma abs_sinh_le_abs_mul_exp (x : ℝ) : |Real.sinh x| ≤ |x| * Real.exp |x| := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.exp u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hu_pos
        Real.continuous_sinh.continuousOn fun s _ ↦ Real.hasDerivAt_sinh s
      rw [Real.sinh_zero, sub_zero, sub_zero] at hslope
      have hcosh : Real.cosh c ≤ Real.exp u := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr hc.2.le,
          Real.exp_le_exp.mpr (by linarith [hc.1, hu_pos] : -c ≤ u)]
      exact ((div_le_iff₀ hu_pos).mp (hslope.symm.trans_le hcosh)).trans_eq (mul_comm _ _)
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx), abs_of_nonneg hx]; exact hnonneg x hx
  · rw [abs_of_neg (Real.sinh_neg_iff.mpr hx), abs_of_neg hx, ← Real.sinh_neg]
    exact hnonneg (-x) (by linarith)

/-- **Uniform $|a|$-weighted $I_2$ asymptotic (`GreenFunction.tex` L967)**: there exists an
absolute constant $C > 0$ such that $|I_2(a, b) + a / b^2| \le C |a| / b^4$ for all $|a| \le 1/2$
and $b \ge 1$. -/
theorem appendix_c_I2_uniform_bound :
    ∃ C > 0, ∀ a : ℝ, |a| ≤ 1 / 2 → ∀ b : ℝ, 1 ≤ b →
      |appendixCIntegralTwo a b - (-a / b ^ 2)| ≤ C * |a| / b ^ 4 := by
  let dom : ℝ → ℝ := fun t ↦ 560 * Real.exp (-(1 / 4 : ℝ) * t)
  have hdom_int : IntegrableOn dom (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 0).const_mul 560
  set I₀ : ℝ := ∫ t in Set.Ioi (0 : ℝ), dom t
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by dsimp only [dom]; positivity
  refine ⟨2 + I₀, by linarith, fun a ha b hb ↦ ?_⟩
  have ha_lt : |a| < 1 := by linarith
  obtain ⟨hint4, hexact⟩ := appendix_c_I2_ibp_exact ha_lt (by linarith)
  have ha_sq : a ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg a) ha_lt.le
  have ha_fourth : a ^ 4 ≤ 1 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; exact pow_le_one₀ (sq_nonneg a) ha_sq
  have hbd_phi4 : ∀ t : ℝ, 0 ≤ t → ‖phi4 a t‖ ≤ |a| * dom t := by
    intro t ht
    set τ := Real.tanh (t / 2)
    have hτ : |τ| ≤ 1 := abs_tanh_le_one _
    have hτ2 : τ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg τ) hτ
    have hτ3 : |τ ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg τ) hτ
    have hτ4 : τ ^ 4 ≤ 1 := by
      rw [show τ ^ 4 = (τ ^ 2) ^ 2 by ring]; exact pow_le_one₀ (sq_nonneg τ) hτ2
    have hP4 : |polyP4 a τ| ≤ 29 := by
      have ha4_nn : (0 : ℝ) ≤ a ^ 4 := by positivity
      have hA : |1 - 3 * a ^ 2 + a ^ 4| ≤ 5 :=
        abs_le.mpr ⟨by linarith [sq_nonneg a, ha_sq, ha4_nn], by linarith [sq_nonneg a, ha_fourth]⟩
      have hB : |-15 / 2 + 9 * a ^ 2| ≤ 33 / 2 :=
        abs_le.mpr ⟨by linarith [sq_nonneg a], by linarith [ha_sq]⟩
      have hBτ : |(-15 / 2 + 9 * a ^ 2) * τ ^ 2| ≤ 33 / 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
        exact (mul_le_mul hB hτ2 (sq_nonneg τ) (by norm_num)).trans_eq (mul_one _)
      have hC : |(15 / 2) * τ ^ 4| ≤ 15 / 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith [hτ4]
      dsimp only [polyP4]
      linarith [hA, hBτ, hC, abs_add_le (1 - 3 * a ^ 2 + a ^ 4) ((-15 / 2 + 9 * a ^ 2) * τ ^ 2),
        abs_add_le (1 - 3 * a ^ 2 + a ^ 4 + (-15 / 2 + 9 * a ^ 2) * τ ^ 2) ((15 / 2) * τ ^ 4)]
    have hQ4 : |polyQ4 a τ| ≤ 24 * |a| := by
      dsimp only [polyQ4]; rw [abs_mul, mul_comm (24 : ℝ) |a|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
      have hc : |8 - 4 * a ^ 2| ≤ 12 :=
        abs_le.mpr ⟨by linarith [sq_nonneg a, ha_sq], by linarith [sq_nonneg a]⟩
      have h1 : |(8 - 4 * a ^ 2) * τ| ≤ 12 := by
        rw [abs_mul]; exact (mul_le_mul hc hτ (abs_nonneg τ) (by norm_num)).trans_eq (mul_one _)
      have h2 : |12 * τ ^ 3| ≤ 12 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]; linarith
      linarith [h1, h2, abs_sub ((8 - 4 * a ^ 2) * τ) (12 * τ ^ 3)]
    have h_at : |a * t| ≤ t / 2 := by
      rw [abs_mul, abs_of_nonneg ht]; linarith [mul_le_mul_of_nonneg_right ha ht]
    have hsh : |Real.sinh (a * t)| ≤ |a| * t * Real.exp (t / 2) := by
      calc |Real.sinh (a * t)| ≤ |a * t| * Real.exp |a * t| := abs_sinh_le_abs_mul_exp (a * t)
        _ = |a| * t * Real.exp |a * t| := by rw [abs_mul, abs_of_nonneg ht]
        _ ≤ |a| * t * Real.exp (t / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_at) (by positivity)
    have hch : |Real.cosh (a * t)| ≤ Real.exp (t / 2) := by
      rw [Real.cosh_eq, abs_of_pos (by positivity)]
      linarith [Real.exp_le_exp.mpr ((le_abs_self _).trans h_at),
        Real.exp_le_exp.mpr ((neg_le_abs _).trans h_at)]
    have hpoly : 29 * t + 24 ≤ 140 * Real.exp (t / 4) := by
      linarith [Real.one_le_exp (by linarith : 0 ≤ t / 4), Real.add_one_le_exp (t / 4)]
    have hinner : |polyP4 a τ * Real.sinh (a * t) + polyQ4 a τ * Real.cosh (a * t)| ≤
        |a| * (140 * Real.exp (t / 4) * Real.exp (t / 2)) := by
      have h1 := mul_le_mul hP4 hsh (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul hQ4 hch (abs_nonneg _) (by positivity)
      have htri : |polyP4 a τ * Real.sinh (a * t) + polyQ4 a τ * Real.cosh (a * t)| ≤
          |polyP4 a τ| * |Real.sinh (a * t)| + |polyQ4 a τ| * |Real.cosh (a * t)| := by
        simpa [abs_mul] using abs_add_le (polyP4 a τ * Real.sinh (a * t))
          (polyQ4 a τ * Real.cosh (a * t))
      have hstep : |polyP4 a τ * Real.sinh (a * t) + polyQ4 a τ * Real.cosh (a * t)| ≤
          |a| * ((29 * t + 24) * Real.exp (t / 2)) := by linarith [htri, h1, h2]
      exact hstep.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (abs_nonneg a))
    dsimp only [phi4]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc Real.sech (t / 2) ^ 2 * |polyP4 a τ * Real.sinh (a * t) + polyQ4 a τ * Real.cosh (a * t)|
        ≤ (4 * Real.exp (-t)) * (|a| * (140 * Real.exp (t / 4) * Real.exp (t / 2))) :=
          mul_le_mul (sech_half_sq_le_four_exp_neg t) hinner (abs_nonneg _) (by positivity)
      _ = |a| * dom t := by
          dsimp only [dom]
          rw [show 4 * Real.exp (-t) * (|a| * (140 * Real.exp (t / 4) * Real.exp (t / 2))) =
            |a| * (560 * (Real.exp (-t) * (Real.exp (t / 4) * Real.exp (t / 2)))) by ring,
            ← Real.exp_add, ← Real.exp_add, show -t + (t / 4 + t / 2) = -(1 / 4 : ℝ) * t by ring]
  have hphi3_bd : |a * (-3 / 2 + a ^ 2)| ≤ 2 * |a| := by
    rw [abs_mul, mul_comm 2 |a|]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [sq_nonneg a], by linarith [sq_nonneg a]⟩) (abs_nonneg a)
  have hint_bd : |∫ t in Set.Ioi (0 : ℝ), phi4 a t * Real.cos (b * t)| ≤ I₀ * |a| := by
    have h1 : |∫ t in Set.Ioi (0 : ℝ), phi4 a t * Real.cos (b * t)| ≤
        ∫ t in Set.Ioi (0 : ℝ), |a| * dom t := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (integrableOn_mul_cos hint4 b).norm (hdom_int.const_mul |a|) measurableSet_Ioi
        fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (by simpa [Real.norm_eq_abs] using hbd_phi4 t (mem_Ioi.mp ht).le)
    rwa [integral_const_mul, mul_comm |a| I₀] at h1
  have hb4_pos : 0 < b ^ 4 := by positivity
  rw [hexact, abs_mul, abs_of_pos (one_div_pos.mpr hb4_pos)]
  have hcomb : |a * (-3 / 2 + a ^ 2) + ∫ t in Set.Ioi (0 : ℝ), phi4 a t * Real.cos (b * t)| ≤
      (2 + I₀) * |a| := by
    linarith [abs_add_le (a * (-3 / 2 + a ^ 2))
      (∫ t in Set.Ioi (0 : ℝ), phi4 a t * Real.cos (b * t)), hphi3_bd, hint_bd]
  exact (mul_le_mul_of_nonneg_right hcomb (by positivity)).trans_eq (by ring)

/-- **Refined $I_2$ asymptotic with $a$-factor (`GreenFunction.tex` L967)**: for every
$a \in (-1, 1)$, $I_2(a, b) - (-a / b^2) = O(a / b^4)$ as $b \to +\infty$, holding identically
at $a = 0$ as well. -/
theorem appendix_c_I2_asymptotic_mul_a {a : ℝ} (ha : |a| < 1) :
    (fun b : ℝ ↦ appendixCIntegralTwo a b - (-a / b ^ 2))
      =O[Filter.atTop] (fun b : ℝ ↦ a / b ^ 4) := by
  by_cases ha0 : a = 0
  · subst ha0
    refine Asymptotics.IsBigO.of_bound 0 (Eventually.of_forall fun b ↦ ?_)
    simp [appendixCIntegralTwo_def]
  · obtain ⟨C, hC⟩ := (appendix_c_integral_split_and_asymptotic ha).2.bound
    refine Asymptotics.IsBigO.of_bound (C * |a|⁻¹) ?_
    filter_upwards [hC] with b hb
    have hnorm : ‖1 / b ^ 4‖ = |a|⁻¹ * ‖a / b ^ 4‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_one]
      field_simp [ha0]
    rw [hnorm] at hb
    linarith

end Papers.arxiv_2101_02269
