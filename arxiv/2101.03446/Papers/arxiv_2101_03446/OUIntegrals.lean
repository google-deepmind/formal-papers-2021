module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.BrownianBridges
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.Probability.Distributions.UniformSphere
import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Ornstein–Uhlenbeck Stochastic Integrals, Joint Laws, and Midpoint Bisection (Appendix E)

Formalizes the physical Brownian motion stochastic integrals from `appen:integrals` (`L2398–2468`)
and Section 4 (`thm:generate_int`, `cor:generate_int`, `thm:combine_int`, and randomized midpoint
bisection):

* Pathwise OU stochastic integrals `ouWienerInt` (`∫_s^t e^{-γ(t-τ)} dW_τ` by integration by parts)
  and `ouDoubleInt` (`∫_s^t ∫_s^τ e^{-γ(τ-r)} dW_r dτ`).
* Exact integration-by-parts / Fubini identity `ouDoubleInt_eq_intervalIntegral` and Duhamel
  identity `ouDuhamel_eq_integral`.
* Neighboring-interval combining laws (`thm:combine_int`): `ouWienerInt_combine` and
  `ouDoubleInt_combine`.
* Exact joint Gaussian law (`thm:generate_int`) and independent orthogonal decomposition
  (`cor:generate_int`).
* Randomized midpoint bisection (`rademacherLaw`, `randomizedMidpointBisection_isUniform`,
  `randomizedMidpoint_ouIntegrals_step4`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped InnerProductSpace ENNReal NNReal Real Topology MatrixOrder

namespace Papers.arxiv_2101_03446

section PathwiseOUIntegrals

/-- Pathwise stochastic integral `∫_s^t e^{-γ(t - τ)} dW_τ` defined via integration by parts for
any continuous path `W : ℝ → E`:
`(W t - W s) - γ • ∫ τ in s..t, exp (-γ * (t - τ)) • (W τ - W s)`. -/
noncomputable def ouWienerInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (γ s t : ℝ) : E :=
  (W t - W s) - γ • ∫ τ in s..t, Real.exp (-γ * (t - τ)) • (W τ - W s)

/-- Pathwise iterated OU integral `∫_s^t ∫_s^τ e^{-γ(τ - r)} dW_r dτ`. -/
noncomputable def ouDoubleInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (γ s t : ℝ) : E :=
  ∫ τ in s..t, ouWienerInt W γ s τ

lemma ouWienerInt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (γ s t : ℝ) :
    ouWienerInt W γ s t =
      (W t - W s) - γ • ∫ τ in s..t, Real.exp (-γ * (t - τ)) • (W τ - W s) :=
  rfl

lemma ouDoubleInt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (γ s t : ℝ) :
    ouDoubleInt W γ s t = ∫ τ in s..t, ouWienerInt W γ s τ :=
  rfl

@[simp]
lemma ouWienerInt_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (γ s : ℝ) :
    ouWienerInt W γ s s = 0 := by
  simp [ouWienerInt]

@[simp]
lemma ouDoubleInt_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E) (γ s : ℝ) :
    ouDoubleInt W γ s s = 0 := by
  simp [ouDoubleInt]

/-- Continuity of `t ↦ ∫ τ in s..t, exp (-γ * (t - τ)) • (W τ - W s)` and `t ↦ ouWienerInt W γ s t`
for any continuous path `W`. -/
lemma continuous_ouWienerInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} (hW : Continuous W) (γ s : ℝ) :
    Continuous (fun t ↦ ouWienerInt W γ s t) := by
  have hc_base : Continuous (fun τ ↦ Real.exp (γ * τ) • (W τ - W s)) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (γ * τ)).smul (hW.sub continuous_const)
  have hc_int : Continuous (fun t ↦ ∫ τ in s..t, Real.exp (γ * τ) • (W τ - W s)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hc_base.intervalIntegrable s t)
        (hc_base.stronglyMeasurableAtFilter _ _) hc_base.continuousAt).continuousAt
  have heq : (fun t ↦ ouWienerInt W γ s t) = fun t ↦
      (W t - W s) - (γ * Real.exp (-γ * t)) • ∫ τ in s..t, Real.exp (γ * τ) • (W τ - W s) := by
    ext t
    rw [ouWienerInt]
    congr 1
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [smul_smul, smul_smul, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  rw [heq]
  exact (hW.sub continuous_const).sub
    (((continuous_const.mul (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-γ * t)))).smul
      hc_int)

/-- **Fubini / integration-by-parts identity (`L2425`)**: for every continuous path `W` and
`γ, s, t : ℝ`, `∫_s^t ∫_s^τ e^{-γ(τ - r)} dW_r dτ = ∫_s^t e^{-γ(t - r)} (W_r - W_s) dr`. -/
theorem ouDoubleInt_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} (hW : Continuous W) (γ s t : ℝ) :
    ouDoubleInt W γ s t = ∫ r in s..t, Real.exp (-γ * (t - r)) • (W r - W s) := by
  have hc_base : Continuous (fun r ↦ Real.exp (γ * r) • (W r - W s)) :=
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (γ * r)).smul (hW.sub continuous_const)
  let G : ℝ → E := fun τ ↦ ouDoubleInt W γ s τ
  let F : ℝ → E := fun τ ↦
    Real.exp (-γ * τ) • ∫ r in s..τ, Real.exp (γ * r) • (W r - W s)
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G (ouWienerInt W γ s τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_ouWienerInt hW γ s).intervalIntegrable s τ)
      ((continuous_ouWienerInt hW γ s).stronglyMeasurableAtFilter _ _)
      (continuous_ouWienerInt hW γ s).continuousAt
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (ouWienerInt W γ s τ) τ := fun τ ↦ by
    have hI : HasDerivAt (fun x ↦ ∫ r in s..x, Real.exp (γ * r) • (W r - W s))
        (Real.exp (γ * τ) • (W τ - W s)) τ :=
      intervalIntegral.integral_hasDerivAt_right (hc_base.intervalIntegrable s τ)
        (hc_base.stronglyMeasurableAtFilter _ _) hc_base.continuousAt
    have hexp : HasDerivAt (fun x ↦ Real.exp (-γ * x)) (-γ * Real.exp (-γ * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-γ)).exp
    have hprod := hexp.smul hI
    have hrw1 : Real.exp (-γ * τ) • (Real.exp (γ * τ) • (W τ - W s)) +
        (-γ * Real.exp (-γ * τ)) • ∫ r in s..τ, Real.exp (γ * r) • (W r - W s) =
        ouWienerInt W γ s τ := by
      rw [smul_smul, ← Real.exp_add, show -γ * τ + γ * τ = 0 by ring, Real.exp_zero, one_smul,
        ouWienerInt]
      simp only [sub_eq_add_neg, ← neg_smul]
      congr 1
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [smul_smul, smul_smul, mul_assoc, ← Real.exp_add]
      congr 3
      ring
    rwa [hrw1] at hprod
  have hdiff : ∀ τ : ℝ, HasDerivAt (fun x ↦ G x - F x) 0 τ := fun τ ↦ by
    simpa [Pi.sub_def] using (hG_deriv τ).sub (hF_deriv τ)
  have hdiff_cont : Continuous (fun x ↦ G x - F x) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hdiff τ).continuousAt
  have hconst_min : ∀ x ∈ Icc (min s t) (max s t), G x - F x = G (min s t) - F (min s t) :=
    fun x hx ↦ constant_of_has_deriv_right_zero (a := min s t) (b := max s t)
      hdiff_cont.continuousOn (fun τ _ ↦ (hdiff τ).hasDerivWithinAt) x hx
  have hconst : G t - F t = G s - F s :=
    (hconst_min t ⟨min_le_right _ _, le_max_right _ _⟩).trans
      (hconst_min s ⟨min_le_left _ _, le_max_left _ _⟩).symm
  have hs0 : G s - F s = 0 := by simp [G, F]
  have hGF : G t = F t := sub_eq_zero.mp (hconst.trans hs0)
  change G t = _
  rw [hGF]
  dsimp only [F]
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [smul_smul, ← Real.exp_add]
  congr 2
  ring

lemma continuous_ouDoubleInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} (hW : Continuous W) (γ s : ℝ) :
    Continuous (fun t ↦ ouDoubleInt W γ s t) := by
  have hc := continuous_ouWienerInt hW γ s
  exact continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt

/-- Duhamel / variation-of-constants integral identity for `ouWienerInt`:
`V t = e^{-γ(t-s)} v₀ + σ • ouWienerInt W γ s t` satisfies
`V t = v₀ - γ • ∫ τ in s..t, V τ + σ • (W t - W s)`. -/
theorem ouDuhamel_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} (hW : Continuous W) (γ σ s t : ℝ) (v₀ : E) :
    let V : ℝ → E := fun τ ↦ Real.exp (-γ * (τ - s)) • v₀ + σ • ouWienerInt W γ s τ
    V t = v₀ - γ • (∫ τ in s..t, V τ) + σ • (W t - W s) := by
  intro V
  have hc1 : Continuous (fun τ ↦ Real.exp (-γ * (τ - s)) • v₀) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-γ * (τ - s))).smul continuous_const
  have hc2 : Continuous (fun τ ↦ σ • ouWienerInt W γ s τ) :=
    continuous_const.smul (continuous_ouWienerInt hW γ s)
  have hint : ∫ τ in s..t, V τ =
      (∫ τ in s..t, Real.exp (-γ * (τ - s)) • v₀) + σ • ouDoubleInt W γ s t := by
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable s t) (hc2.intervalIntegrable s t),
      intervalIntegral.integral_smul]
    rfl
  have hexp_int : γ • ∫ τ in s..t, Real.exp (-γ * (τ - s)) • v₀ =
      (1 - Real.exp (-γ * (t - s))) • v₀ := by
    rw [intervalIntegral.integral_smul_const, smul_smul]
    congr 1
    by_cases hγ : γ = 0
    · subst hγ; simp
    · have hd : ∀ τ ∈ uIcc s t,
          HasDerivAt (fun x ↦ -(Real.exp (-γ * (x - s))) / γ) (Real.exp (-γ * (τ - s))) τ :=
        fun τ _ ↦ by
          have hl : HasDerivAt (fun x ↦ -γ * (x - s)) (-γ) τ := by
            simpa using ((hasDerivAt_id τ).sub_const s).const_mul (-γ)
          convert (hl.exp.neg).div_const γ using 1
          field_simp [hγ]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) s t)]
      field_simp [hγ]
      simp [sub_self, mul_zero, Real.exp_zero]
      ring
  rw [hint, smul_add, hexp_int, smul_comm γ σ, ouDoubleInt_eq_intervalIntegral hW γ s t]
  dsimp only [V]
  rw [ouWienerInt, smul_sub, sub_smul, one_smul]
  abel

private lemma intervalIntegral_exp_sub (γ u t : ℝ) :
    γ * ∫ r in u..t, Real.exp (-γ * (t - r)) = 1 - Real.exp (-γ * (t - u)) := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  · have hd : ∀ r ∈ uIcc u t,
        HasDerivAt (fun x ↦ Real.exp (-γ * (t - x)) / γ) (Real.exp (-γ * (t - r))) r :=
      fun r _ ↦ by
        have hl : HasDerivAt (fun x ↦ -γ * (t - x)) γ r := by
          simpa using (((hasDerivAt_id r).const_sub t).const_mul (-γ)).congr_deriv (by ring)
        convert (hl.exp).div_const γ using 1
        field_simp [hγ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) u t)]
    field_simp [hγ]
    simp [sub_self, mul_zero, Real.exp_zero]

/-- **Combining OU Wiener integrals on neighboring intervals (`thm:combine_int`, part 1)**: for
a continuous path `W` and `s, u, t, γ : ℝ`,
`∫_s^t e^{-γ(t-r)} dW_r = e^{-γ(t-u)} ∫_s^u e^{-γ(u-r)} dW_r + ∫_u^t e^{-γ(t-r)} dW_r`. -/
theorem ouWienerInt_combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} (hW : Continuous W) (γ s u t : ℝ) :
    ouWienerInt W γ s t =
      Real.exp (-γ * (t - u)) • ouWienerInt W γ s u + ouWienerInt W γ u t := by
  have hc : ∀ a : ℝ, Continuous (fun r ↦ Real.exp (-γ * (t - r)) • (W r - W a)) := fun a ↦
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-γ * (t - r))).smul (hW.sub continuous_const)
  have hsplit : ∫ r in s..t, Real.exp (-γ * (t - r)) • (W r - W s) =
      (∫ r in s..u, Real.exp (-γ * (t - r)) • (W r - W s)) +
        ∫ r in u..t, Real.exp (-γ * (t - r)) • (W r - W s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hc s).intervalIntegrable s u) ((hc s).intervalIntegrable u t)).symm
  have hl : ∫ r in s..u, Real.exp (-γ * (t - r)) • (W r - W s) =
      Real.exp (-γ * (t - u)) • ∫ r in s..u, Real.exp (-γ * (u - r)) • (W r - W s) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hr : ∫ r in u..t, Real.exp (-γ * (t - r)) • (W r - W s) =
      (∫ r in u..t, Real.exp (-γ * (t - r)) • (W r - W u)) +
        (∫ r in u..t, Real.exp (-γ * (t - r))) • (W u - W s) := by
    have hpt : (fun r ↦ Real.exp (-γ * (t - r)) • (W r - W s)) =
        fun r ↦ Real.exp (-γ * (t - r)) • (W r - W u) +
          Real.exp (-γ * (t - r)) • (W u - W s) := by
      ext r; rw [← smul_add]; congr 1; abel
    rw [hpt, intervalIntegral.integral_add ((hc u).intervalIntegrable u t)
      ((by fun_prop : Continuous fun r ↦ Real.exp (-γ * (t - r)) • (W u - W s)).intervalIntegrable
        u t),
      intervalIntegral.integral_smul_const]
  have hint_exp : γ • ((∫ r in u..t, Real.exp (-γ * (t - r))) • (W u - W s)) =
      (1 - Real.exp (-γ * (t - u))) • (W u - W s) := by
    rw [smul_smul, intervalIntegral_exp_sub]
  rw [ouWienerInt, hsplit, hl, hr, ouWienerInt, ouWienerInt, smul_add, smul_add, hint_exp]
  simp only [smul_sub, sub_smul, one_smul, smul_smul,
    mul_comm γ (Real.exp (-γ * (t - u)))]
  abel

/-- **Combining double OU integrals on neighboring intervals (`thm:combine_int`, part 2)**: for
a continuous path `W`, `γ ≠ 0`, and `s, u, t : ℝ`,
`ouDoubleInt W γ s t = ouDoubleInt W γ s u + ouDoubleInt W γ u t +
((1 - e^{-γ(t-u)})/γ) • ouWienerInt W γ s u`. -/
theorem ouDoubleInt_combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} (hW : Continuous W) {γ : ℝ} (hγ : γ ≠ 0) (s u t : ℝ) :
    ouDoubleInt W γ s t =
      ouDoubleInt W γ s u + ouDoubleInt W γ u t +
        ((1 - Real.exp (-γ * (t - u))) / γ) • ouWienerInt W γ s u := by
  rw [ouDoubleInt_eq_intervalIntegral hW γ s t, ouDoubleInt_eq_intervalIntegral hW γ s u,
    ouDoubleInt_eq_intervalIntegral hW γ u t]
  have hc : ∀ a : ℝ, Continuous (fun r ↦ Real.exp (-γ * (t - r)) • (W r - W a)) := fun a ↦
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-γ * (t - r))).smul (hW.sub continuous_const)
  have hsplit : ∫ r in s..t, Real.exp (-γ * (t - r)) • (W r - W s) =
      (∫ r in s..u, Real.exp (-γ * (t - r)) • (W r - W s)) +
        ∫ r in u..t, Real.exp (-γ * (t - r)) • (W r - W s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hc s).intervalIntegrable s u) ((hc s).intervalIntegrable u t)).symm
  have hl : ∫ r in s..u, Real.exp (-γ * (t - r)) • (W r - W s) =
      Real.exp (-γ * (t - u)) • ∫ r in s..u, Real.exp (-γ * (u - r)) • (W r - W s) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  have hr : ∫ r in u..t, Real.exp (-γ * (t - r)) • (W r - W s) =
      (∫ r in u..t, Real.exp (-γ * (t - r)) • (W r - W u)) +
        (∫ r in u..t, Real.exp (-γ * (t - r))) • (W u - W s) := by
    have hpt : (fun r ↦ Real.exp (-γ * (t - r)) • (W r - W s)) =
        fun r ↦ Real.exp (-γ * (t - r)) • (W r - W u) +
          Real.exp (-γ * (t - r)) • (W u - W s) := by
      ext r; rw [← smul_add]; congr 1; abel
    rw [hpt, intervalIntegral.integral_add ((hc u).intervalIntegrable u t)
      ((by fun_prop : Continuous fun r ↦ Real.exp (-γ * (t - r)) • (W u - W s)).intervalIntegrable
        u t),
      intervalIntegral.integral_smul_const]
  have hint_exp : ∫ r in u..t, Real.exp (-γ * (t - r)) = (1 - Real.exp (-γ * (t - u))) / γ := by
    rw [← intervalIntegral_exp_sub γ u t]
    field_simp [hγ]
  rw [hsplit, hl, hr, hint_exp, ouWienerInt]
  simp only [smul_sub, smul_smul]
  rw [show ((1 - Real.exp (-γ * (t - u))) / γ) * γ = 1 - Real.exp (-γ * (t - u)) by
    field_simp [hγ], sub_smul, one_smul]
  abel

end PathwiseOUIntegrals

section OUJointGaussian

/-- Variance `(1 - exp (-2 * γ * h)) / (2 * γ)` of `∫_s^t e^{-γ(t-τ)} dW_τ` (`thm:generate_int`). -/
noncomputable def ouCov11 (γ h : ℝ) : ℝ :=
  (1 - Real.exp (-2 * γ * h)) / (2 * γ)

/-- Covariance `(1 - exp (-γ * h)) ^ 2 / (2 * γ ^ 2)` between single and double OU integrals
(`thm:generate_int`). -/
noncomputable def ouCov12 (γ h : ℝ) : ℝ :=
  (1 - Real.exp (-γ * h)) ^ 2 / (2 * γ ^ 2)

/-- Variance `(4 e^{-γh} - e^{-2γh} + 2γh - 3) / (2γ^3)` of `∫_s^t ∫_s^τ e^{-γ(τ-r)} dW_r dτ`
(`thm:generate_int`). -/
noncomputable def ouCov22 (γ h : ℝ) : ℝ :=
  (4 * Real.exp (-γ * h) - Real.exp (-2 * γ * h) + 2 * γ * h - 3) / (2 * γ ^ 3)

/-- Regression coefficient `(1 - e^{-γh}) / (γ (1 + e^{-γh}))` in `cor:generate_int`. -/
noncomputable def ouResidualCoeff (γ h : ℝ) : ℝ :=
  (1 - Real.exp (-γ * h)) / (γ * (1 + Real.exp (-γ * h)))

/-- Variance of the independent residual `X_{s,t}` in `cor:generate_int`. -/
noncomputable def ouResidualVar (γ h : ℝ) : ℝ :=
  ouCov22 γ h - (1 - Real.exp (-γ * h)) ^ 3 / (2 * γ ^ 3 * (1 + Real.exp (-γ * h)))

/-- `2 × 2` scalar covariance matrix in `thm:generate_int`. -/
noncomputable def ouCovMatrix (γ h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![ouCov11 γ h, ouCov12 γ h], ![ouCov12 γ h, ouCov22 γ h]]

/-- Block Kronecker covariance matrix `ouCovMatrix γ h ⊗ I_d` on `Fin 2 × Fin d`. -/
noncomputable def ouBlockCovMatrix (d : ℕ) (γ h : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  fun p q ↦ if p.2 = q.2 then ouCovMatrix γ h p.1 q.1 else 0

private noncomputable def riemannWeightSeqOU (ψ : ℝ → ℝ) (s t : ℝ) (N : ℕ) (g : ℝ≥0 → ℝ) : ℝ :=
  ((t - s) / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1),
    ψ (s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))) *
      g (s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))).toNNReal

private noncomputable def pathIntFunctionalOU (ψ : ℝ → ℝ) (s t : ℝ) (g : ℝ≥0 → ℝ) : ℝ :=
  EReal.toReal (Filter.limsup (fun N : ℕ ↦ ((riemannWeightSeqOU ψ s t N g : ℝ) : EReal)) atTop)

private lemma measurable_pathIntFunctionalOU (ψ : ℝ → ℝ) (s t : ℝ) :
    Measurable (pathIntFunctionalOU ψ s t) := by
  refine measurable_ereal_toReal.comp (Measurable.limsup fun N ↦ ?_)
  refine measurable_coe_real_ereal.comp ?_
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
  exact measurable_const.mul (measurable_pi_apply _)

private lemma pathIntFunctionalOU_eq_integral {ψ g₀ : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hψ : ContinuousOn ψ (Icc s t)) (hg₀ : ContinuousOn g₀ (Icc s t)) (g : ℝ≥0 → ℝ)
    (hg : ∀ r ∈ Icc s t, g r.toNNReal = g₀ r) :
    pathIntFunctionalOU ψ s t g = ∫ r in s..t, ψ r * g₀ r := by
  have hcont : ContinuousOn (fun r ↦ ψ r * g r.toNNReal) (Icc s t) := by
    refine (hψ.mul hg₀).congr fun r hr ↦ ?_
    change ψ r * g r.toNNReal = ψ r * g₀ r
    rw [hg r hr]
  have htend := tendsto_riemannSum_integral hst hcont
  have heq : (fun N : ℕ ↦ riemannWeightSeqOU ψ s t N g) = fun N : ℕ ↦
      ((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
        (fun r ↦ ψ r * g r.toNNReal) (s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))) := by
    ext N; simp [riemannWeightSeqOU, smul_eq_mul]
  have hlim_ereal : Tendsto (fun N : ℕ ↦ ((riemannWeightSeqOU ψ s t N g : ℝ) : EReal)) atTop
      (𝓝 ((∫ r in s..t, ψ r * g r.toNNReal : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id |>.tendsto _).comp (heq ▸ htend)
  have hint_eq : ∫ r in s..t, ψ r * g r.toNNReal = ∫ r in s..t, ψ r * g₀ r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hst.le] at hr
    rw [hg r hr]
  rw [pathIntFunctionalOU, hlim_ereal.limsup_eq, EReal.toReal_coe, hint_eq]

private lemma lp_coeFn_finsetSum_smulOU {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

private lemma intervalIntegral_smul_toL2_ae_eqOU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {h : ℝ≥0} (hh : 0 < h) :
    ⇑(∫ u in (0 : ℝ)..(h : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal) =ᵐ[P]
      fun ω ↦ ∫ u in (0 : ℝ)..(h : ℝ), ψ u * B u.toNNReal ω := by
  have hh_pos : (0 : ℝ) < h := NNReal.coe_pos.mpr hh
  let w (n : ℕ) : ℝ := (h : ℝ) / ((n : ℝ) + 1)
  let pt (n k : ℕ) : ℝ := 0 + (k : ℝ) * ((h : ℝ) / ((n : ℝ) + 1))
  have hlim_L2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) atTop
      (𝓝 (∫ u in (0 : ℝ)..(h : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal)) := by
    have hcont_L2 : Continuous fun u : ℝ ↦ ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal :=
      hψ.smul hB.toIsPreBrownianReal.continuous_toL2_toNNReal
    have ht := tendsto_riemannSum_integral hh_pos hcont_L2.continuousOn
    simpa only [w, pt, sub_zero, Finset.smul_sum, smul_smul] using ht
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hcoe_n (n : ℕ) : ⇑(∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), w n * (ψ (pt n k) * B (pt n k).toNNReal ω) := by
    filter_upwards [lp_coeFn_finsetSum_smulOU (Finset.range (n + 1)) (fun k ↦ w n * ψ (pt n k))
      (fun k ↦ hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal),
      ae_all_iff.mpr fun k ↦ hB.toIsPreBrownianReal.coeFn_toL2 (pt n k).toNNReal] with ω hs hk
    rw [hs]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k, mul_assoc]
  filter_upwards [hB.cont, hns_ae, ae_all_iff.mpr hcoe_n] with ω hcont hω_L2 hω_coe
  have hcont_ω : ContinuousOn (fun u : ℝ ↦ ψ u * B u.toNNReal ω) (Icc 0 (h : ℝ)) :=
    (hψ.mul (hcont.comp continuous_real_toNNReal)).continuousOn
  have hpath := (tendsto_riemannSum_integral hh_pos hcont_ω).comp hns_mono.tendsto_atTop
  have hpath_eq : (fun j : ℕ ↦ (((h : ℝ) - 0) / ((ns j : ℝ) + 1)) •
      ∑ k ∈ Finset.range (ns j + 1),
        ψ (0 + (k : ℝ) * (((h : ℝ) - 0) / ((ns j : ℝ) + 1))) *
          B (0 + (k : ℝ) * (((h : ℝ) - 0) / ((ns j : ℝ) + 1))).toNNReal ω) =
      fun j : ℕ ↦ ∑ k ∈ Finset.range (ns j + 1),
        w (ns j) * (ψ (pt (ns j) k) * B (pt (ns j) k).toNNReal ω) := by
    ext j; simp [w, pt, smul_eq_mul, Finset.mul_sum]
  change Tendsto (fun j ↦ (((h : ℝ) - 0) / ((ns j : ℝ) + 1)) • _) atTop _ at hpath
  rw [hpath_eq] at hpath
  exact tendsto_nhds_unique (by simpa only [w, pt, hω_coe] using hω_L2) hpath

private lemma integral_timeMeasure_eq_intervalIntegralOU (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun u hu ↦ mem_Ici.mpr hu.1.le
  have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := fun h ↦
      hint (by rw [IntegrableOn, ← hmap]
               exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom, integral_undef hint]

private noncomputable def ouKernel1 (γ : ℝ) (h' : ℝ≥0) : Lp ℝ 2 (timeMeasure h') :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure h'
    (by fun_prop : Continuous fun u : ℝ≥0 ↦ Real.exp (-γ * ((h' : ℝ) - u)))).toLp _

private noncomputable def ouKernel2 (γ : ℝ) (h' : ℝ≥0) : Lp ℝ 2 (timeMeasure h') :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure h'
    (by fun_prop : Continuous fun u : ℝ≥0 ↦ (1 - Real.exp (-γ * ((h' : ℝ) - u))) / γ)).toLp _

private lemma coeFn_ouKernel1 (γ : ℝ) (h' : ℝ≥0) :
    ⇑(ouKernel1 γ h') =ᵐ[timeMeasure h'] fun u : ℝ≥0 ↦ Real.exp (-γ * ((h' : ℝ) - u)) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure h'
    (by fun_prop : Continuous fun u : ℝ≥0 ↦ Real.exp (-γ * ((h' : ℝ) - u)))).coeFn_toLp

private lemma coeFn_ouKernel2 (γ : ℝ) (h' : ℝ≥0) :
    ⇑(ouKernel2 γ h') =ᵐ[timeMeasure h']
      fun u : ℝ≥0 ↦ (1 - Real.exp (-γ * ((h' : ℝ) - u))) / γ :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure h'
    (by fun_prop : Continuous fun u : ℝ≥0 ↦ (1 - Real.exp (-γ * ((h' : ℝ) - u))) / γ)).coeFn_toLp

private lemma ou_kernels_inner {γ : ℝ} (hγ : γ ≠ 0) {h' : ℝ≥0} (_hh : 0 < h') :
    let h : ℝ := (h' : ℝ)
    let k1 : Lp ℝ 2 (timeMeasure h') := ouKernel1 γ h'
    let k2 : Lp ℝ 2 (timeMeasure h') := ouKernel2 γ h'
    ⟪k1, k1⟫_ℝ = ouCov11 γ h ∧
    ⟪k1, k2⟫_ℝ = ouCov12 γ h ∧
    ⟪k2, k2⟫_ℝ = ouCov22 γ h := by
  intro h k1 k2
  have hk1 : ⇑k1 =ᵐ[timeMeasure h'] fun u : ℝ≥0 ↦ Real.exp (-γ * (h - u)) :=
    coeFn_ouKernel1 γ h'
  have hk2 : ⇑k2 =ᵐ[timeMeasure h'] fun u : ℝ≥0 ↦ (1 - Real.exp (-γ * (h - u))) / γ :=
    coeFn_ouKernel2 γ h'
  have hI1 : ∀ a : ℝ, a ≠ 0 →
      ∫ u in (0 : ℝ)..h, Real.exp (a * (h - u)) = (Real.exp (a * h) - 1) / a := by
    intro a ha
    have hd : ∀ u ∈ uIcc (0 : ℝ) h,
        HasDerivAt (fun x ↦ -(Real.exp (a * (h - x))) / a) (Real.exp (a * (h - u))) u :=
      fun u _ ↦ by
        have hl : HasDerivAt (fun x ↦ a * (h - x)) (-a) u := by
          simpa using (((hasDerivAt_id u).const_sub h).const_mul a).congr_deriv (by ring)
        convert (hl.exp.neg).div_const a using 1
        field_simp [ha]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 h)]
    simp only [sub_zero, sub_self, mul_zero, Real.exp_zero]
    ring
  have h11_int := hI1 (-2 * γ) (by simp [hγ])
  have h1_int := hI1 (-γ) (neg_ne_zero.mpr hγ)
  refine ⟨?_, ?_, ?_⟩
  · have hae : (fun u ↦ ⟪k1 u, k1 u⟫_ℝ) =ᵐ[timeMeasure h']
        fun u : ℝ≥0 ↦ Real.exp (-2 * γ * (h - u)) := by
      filter_upwards [hk1] with u hu
      rw [RCLike.inner_apply, conj_trivial, hu, ← Real.exp_add]
      congr 1; ring
    rw [L2.inner_def, integral_congr_ae hae,
      integral_timeMeasure_eq_intervalIntegralOU h' (fun u ↦ Real.exp (-2 * γ * (h - u))),
      h11_int, ouCov11]
    field_simp [hγ]; ring
  · have hae : (fun u ↦ ⟪k1 u, k2 u⟫_ℝ) =ᵐ[timeMeasure h']
        fun u : ℝ≥0 ↦ (Real.exp (-γ * (h - u)) - Real.exp (-2 * γ * (h - u))) / γ := by
      filter_upwards [hk1, hk2] with u hu1 hu2
      rw [RCLike.inner_apply, conj_trivial, hu1, hu2]
      have hexp : Real.exp (-γ * (h - u)) * Real.exp (-γ * (h - u)) =
          Real.exp (-2 * γ * (h - u)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (1 / γ) * (-hexp)
    rw [L2.inner_def, integral_congr_ae hae,
      integral_timeMeasure_eq_intervalIntegralOU h'
        (fun u ↦ (Real.exp (-γ * (h - u)) - Real.exp (-2 * γ * (h - u))) / γ),
      intervalIntegral.integral_div,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 h)
        (Continuous.intervalIntegrable (by fun_prop) 0 h),
      h1_int, h11_int, ouCov12]
    have hsq : Real.exp (-2 * γ * h) = Real.exp (-γ * h) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]; field_simp [hγ]; ring
  · have hae : (fun u ↦ ⟪k2 u, k2 u⟫_ℝ) =ᵐ[timeMeasure h']
        fun u : ℝ≥0 ↦
          (1 - 2 * Real.exp (-γ * (h - u)) + Real.exp (-2 * γ * (h - u))) / γ ^ 2 := by
      filter_upwards [hk2] with u hu
      rw [RCLike.inner_apply, conj_trivial, hu]
      have hexp : Real.exp (-γ * (h - u)) ^ 2 = Real.exp (-2 * γ * (h - u)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linear_combination (1 / γ ^ 2) * hexp
    have hic : IntervalIntegrable (fun u ↦ 1 - 2 * Real.exp (-γ * (h - u))) volume 0 h :=
      (Continuous.intervalIntegrable (by fun_prop) 0 h)
    rw [L2.inner_def, integral_congr_ae hae,
      integral_timeMeasure_eq_intervalIntegralOU h'
        (fun u ↦ (1 - 2 * Real.exp (-γ * (h - u)) + Real.exp (-2 * γ * (h - u))) / γ ^ 2),
      intervalIntegral.integral_div,
      intervalIntegral.integral_add hic (Continuous.intervalIntegrable (by fun_prop) 0 h),
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 h),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      h1_int, h11_int, ouCov22]
    rw [sub_zero, smul_eq_mul, mul_one]
    field_simp [hγ]; ring

private lemma ou_shifted_coord_eq_wienerIntegral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    {γ : ℝ} (hγ : γ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (i : Fin d) :
    let h' : ℝ≥0 := ⟨t - s, sub_nonneg.2 hst.le⟩
    let s' : ℝ≥0 := ⟨s, hs⟩
    let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i
    let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i).shift s'
    let k1 : Lp ℝ 2 (timeMeasure h') := ouKernel1 γ h'
    let k2 : Lp ℝ 2 (timeMeasure h') := ouKernel2 γ h'
    (⇑(hB.wienerIntegralL2 h' k1) =ᵐ[P] fun ω ↦ ouWienerInt (fun r ↦ W r ω) γ s t i) ∧
    (⇑(hB.wienerIntegralL2 h' k2) =ᵐ[P] fun ω ↦ ouDoubleInt (fun r ↦ W r ω) γ s t i) := by
  intro h' s' B hB k1 k2
  have hh_pos : 0 < h' := by exact_mod_cast sub_pos.2 hst
  have hBrown : IsBrownianReal B P := ⟨hB, .of_forall fun ω ↦ by
    have hc : Continuous (fun u : ℝ≥0 ↦ W ((s' + u : ℝ≥0) : ℝ) ω) :=
      (hW.continuous_path ω).comp
        (continuous_const.add NNReal.continuous_coe : Continuous fun u : ℝ≥0 ↦ s + (u : ℝ))
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hc).sub continuous_const⟩
  have hB_end : ∀ ω, B h' ω = W t ω i - W s ω i := fun ω ↦ by
    have ht' : ((s' + h' : ℝ≥0) : ℝ) = t := by change s + (t - s) = t; ring
    have hs' : (s' : ℝ) = s := rfl
    simp only [B, ht', hs']
  have hk1_ae : ⇑k1 =ᵐ[timeMeasure h'] fun u : ℝ≥0 ↦ Real.exp (-γ * ((h' : ℝ) - u)) :=
    coeFn_ouKernel1 γ h'
  have hk2_ae : ⇑k2 =ᵐ[timeMeasure h'] fun u : ℝ≥0 ↦ (1 - Real.exp (-γ * ((h' : ℝ) - u))) / γ :=
    coeFn_ouKernel2 γ h'
  have hI_coord : ∀ ω,
      ∫ u in (0 : ℝ)..(h' : ℝ), Real.exp (-γ * ((h' : ℝ) - u)) * B u.toNNReal ω =
        ∫ r in s..t, Real.exp (-γ * (t - r)) * (W r ω i - W s ω i) := fun ω ↦ by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun r ↦ Real.exp (-γ * (t - r)) * (W r ω i - W s ω i)) s (a := 0) (b := t - s)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hs_coe : (s' : ℝ) = s := rfl
    have hh_coe : (h' : ℝ) = t - s := rfl
    rw [hh_coe, uIcc_of_le (sub_nonneg.2 hst.le)] at hu
    have hu_eq : ((s' + u.toNNReal : ℝ≥0) : ℝ) = s + u := by
      rw [NNReal.coe_add, hs_coe, Real.coe_toNNReal u hu.1]
    simp only [B, hu_eq, hs_coe, hh_coe]
    congr 2; ring
  have h1_coord : ∀ ω,
      ouWienerInt (fun r ↦ W r ω) γ s t i = (W t ω i - W s ω i) -
        γ * ∫ r in s..t, Real.exp (-γ * (t - r)) * (W r ω i - W s ω i) := fun ω ↦ by
    let proj : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : Continuous fun r ↦ Real.exp (-γ * (t - r)) • (W r ω - W s ω) :=
      (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-γ * (t - r))).smul
        ((hW.continuous_path ω).sub continuous_const)
    have hcomm := proj.intervalIntegral_comp_comm (hc.intervalIntegrable s t (μ := volume))
    change proj (ouWienerInt (fun r ↦ W r ω) γ s t) = _
    rw [ouWienerInt, map_sub, map_smul, smul_eq_mul, ← hcomm]
    simp [proj]
  have h2_coord : ∀ ω,
      ouDoubleInt (fun r ↦ W r ω) γ s t i =
        ∫ r in s..t, Real.exp (-γ * (t - r)) * (W r ω i - W s ω i) := fun ω ↦ by
    let proj : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : Continuous fun r ↦ Real.exp (-γ * (t - r)) • (W r ω - W s ω) :=
      (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-γ * (t - r))).smul
        ((hW.continuous_path ω).sub continuous_const)
    have hcomm := proj.intervalIntegral_comp_comm (hc.intervalIntegrable s t (μ := volume))
    change proj (ouDoubleInt (fun r ↦ W r ω) γ s t) = _
    rw [ouDoubleInt_eq_intervalIntegral (hW.continuous_path ω) γ s t, ← hcomm]
    simp [proj]
  refine ⟨?_, ?_⟩
  · let φ1 : ℝ → ℝ := fun u ↦ Real.exp (-γ * ((h' : ℝ) - u))
    have hφ1 : ContDiff ℝ 1 φ1 := by dsimp [φ1]; fun_prop
    have hibp := hB.wienerIntegralL2_contDiff_eq_sub_intervalIntegral h' hφ1 hk1_ae
    have hderiv1 : deriv φ1 = fun u ↦ γ * Real.exp (-γ * ((h' : ℝ) - u)) := by
      ext u
      have hl : HasDerivAt (fun x ↦ -γ * ((h' : ℝ) - x)) γ u := by
        simpa using (((hasDerivAt_id u).const_sub (h' : ℝ)).const_mul (-γ)).congr_deriv (by ring)
      exact (by simpa [φ1, mul_comm] using hl.exp :
        HasDerivAt φ1 (γ * Real.exp (-γ * ((h' : ℝ) - u))) u).deriv
    have hint_smul : (∫ u in (0 : ℝ)..(h' : ℝ), deriv φ1 u • hB.toL2 u.toNNReal) =
        γ • ∫ u in (0 : ℝ)..(h' : ℝ), Real.exp (-γ * ((h' : ℝ) - u)) • hB.toL2 u.toNNReal := by
      rw [hderiv1, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun u _ ↦ (smul_smul _ _ _).symm
    rw [hibp, hint_smul]
    let I_L2 := ∫ u in (0 : ℝ)..(h' : ℝ), Real.exp (-γ * ((h' : ℝ) - u)) • hB.toL2 u.toNNReal
    have hphi_end : φ1 (h' : ℝ) = 1 := by simp [φ1]
    filter_upwards [Lp.coeFn_sub (φ1 (h' : ℝ) • hB.toL2 h') (γ • I_L2),
      Lp.coeFn_smul (φ1 (h' : ℝ)) (hB.toL2 h'), Lp.coeFn_smul γ I_L2, hB.coeFn_toL2 h',
      intervalIntegral_smul_toL2_ae_eqOU hBrown
        (ψ := fun u ↦ Real.exp (-γ * ((h' : ℝ) - u))) (by fun_prop) hh_pos] with
      ω hs h1 h2 hBω hIω
    rw [hs, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hBω, hB_end ω, hphi_end, one_mul, hIω, hI_coord ω, h1_coord ω]
  · let φ2 : ℝ → ℝ := fun u ↦ (1 - Real.exp (-γ * ((h' : ℝ) - u))) / γ
    have hφ2 : ContDiff ℝ 1 φ2 := by dsimp [φ2]; fun_prop
    have hibp := hB.wienerIntegralL2_contDiff_eq_sub_intervalIntegral h' hφ2 hk2_ae
    have hderiv2 : deriv φ2 = fun u ↦ -Real.exp (-γ * ((h' : ℝ) - u)) := by
      ext u
      have hl : HasDerivAt (fun x ↦ -γ * ((h' : ℝ) - x)) γ u := by
        simpa using (((hasDerivAt_id u).const_sub (h' : ℝ)).const_mul (-γ)).congr_deriv (by ring)
      have hd : HasDerivAt φ2 (-Real.exp (-γ * ((h' : ℝ) - u))) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub hl.exp).div_const γ).congr_deriv
          (by field_simp [hγ]; ring)
      exact hd.deriv
    have hint_smul : (∫ u in (0 : ℝ)..(h' : ℝ), deriv φ2 u • hB.toL2 u.toNNReal) =
        (-1 : ℝ) •
          ∫ u in (0 : ℝ)..(h' : ℝ), Real.exp (-γ * ((h' : ℝ) - u)) • hB.toL2 u.toNNReal := by
      rw [hderiv2, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [smul_smul]; simp
    have hphi_end : φ2 (h' : ℝ) = 0 := by simp [φ2]
    rw [hibp, hphi_end, zero_smul, zero_sub, hint_smul]
    let I_L2 := ∫ u in (0 : ℝ)..(h' : ℝ), Real.exp (-γ * ((h' : ℝ) - u)) • hB.toL2 u.toNNReal
    filter_upwards [Lp.coeFn_neg ((-1 : ℝ) • I_L2), Lp.coeFn_smul (-1 : ℝ) I_L2,
      intervalIntegral_smul_toL2_ae_eqOU hBrown
        (ψ := fun u ↦ Real.exp (-γ * ((h' : ℝ) - u))) (by fun_prop) hh_pos] with
      ω hneg hsm hIω
    rw [hneg, Pi.neg_apply, hsm, Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_neg,
      hIω, hI_coord ω, h2_coord ω]

private lemma ou_coord_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    {γ : ℝ} (hγ : γ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    let t' : ℝ≥0 := ⟨t, hs.trans hst.le⟩
    let s' : ℝ≥0 := ⟨s, hs⟩
    let Φ : (ℝ≥0 → ℝ) → (Fin 2 → ℝ) := fun g ↦ ![
      (g t' - g s') - γ * (pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t g -
        ((1 - Real.exp (-γ * (t - s))) / γ) * g s'),
      pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t g -
        ((1 - Real.exp (-γ * (t - s))) / γ) * g s']
    Measurable Φ ∧ ∀ (i : Fin d) ω,
      Φ (fun r : ℝ≥0 ↦ W r ω i) 0 = ouWienerInt (fun r ↦ W r ω) γ s t i ∧
      Φ (fun r : ℝ≥0 ↦ W r ω i) 1 = ouDoubleInt (fun r ↦ W r ω) γ s t i := by
  intro t' s' Φ
  have hc_int : Measurable (fun g : ℝ≥0 → ℝ ↦
      pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t g -
        ((1 - Real.exp (-γ * (t - s))) / γ) * g s') :=
    (measurable_pathIntFunctionalOU _ s t).sub (measurable_const.mul (measurable_pi_apply s'))
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun k ↦ by
    fin_cases k
    · exact ((measurable_pi_apply t').sub (measurable_pi_apply s')).sub
        (measurable_const.mul hc_int)
    · exact hc_int
  refine ⟨hΦ_meas, fun i ω ↦ ?_⟩
  have hcomp_eq : (fun r : ℝ ↦ W r ω i) = (fun x : Euc d ↦ x i) ∘ (fun r ↦ W r ω) := rfl
  have hint_eval : pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t
      (fun r : ℝ≥0 ↦ W r ω i) =
      ∫ r in s..t, Real.exp (-γ * (t - r)) * W r ω i := by
    refine pathIntFunctionalOU_eq_integral hst (by fun_prop)
      (by rw [hcomp_eq]; exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (hW.continuous_path ω)).continuousOn)
      (fun r : ℝ≥0 ↦ W r ω i) fun r hr ↦ ?_
    change W (r.toNNReal : ℝ) ω i = W r ω i
    rw [Real.coe_toNNReal r (hs.trans hr.1)]
  have hiW : IntervalIntegrable (fun r ↦ Real.exp (-γ * (t - r)) * W r ω i) volume s t :=
    ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-γ * (t - r))).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (hW.continuous_path ω))).intervalIntegrable s t
  have hiWs : IntervalIntegrable (fun r ↦ Real.exp (-γ * (t - r)) * W s ω i) volume s t :=
    (by fun_prop : Continuous fun r : ℝ ↦
      Real.exp (-γ * (t - r)) * W s ω i).intervalIntegrable s t
  have hsub_int :
      ∫ r in s..t, Real.exp (-γ * (t - r)) * (W r ω i - W s ω i) =
        pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t (fun r : ℝ≥0 ↦ W r ω i) -
          ((1 - Real.exp (-γ * (t - s))) / γ) * W s ω i := by
    have hpt : (fun r ↦ Real.exp (-γ * (t - r)) * (W r ω i - W s ω i)) =
        fun r ↦ Real.exp (-γ * (t - r)) * W r ω i - Real.exp (-γ * (t - r)) * W s ω i := by
      ext r; ring
    have hexp := intervalIntegral_exp_sub γ s t
    have hint_exp : ∫ r in s..t, Real.exp (-γ * (t - r)) = (1 - Real.exp (-γ * (t - s))) / γ := by
      rw [← intervalIntegral_exp_sub γ s t]
      field_simp [hγ]
    rw [hpt, intervalIntegral.integral_sub hiW hiWs, hint_eval, intervalIntegral.integral_mul_const,
      hint_exp]
  let proj : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc : Continuous fun r ↦ Real.exp (-γ * (t - r)) • (W r ω - W s ω) :=
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-γ * (t - r))).smul
      ((hW.continuous_path ω).sub continuous_const)
  have hcomm := proj.intervalIntegral_comp_comm (hc.intervalIntegrable s t (μ := volume))
  have h1 : ouWienerInt (fun r ↦ W r ω) γ s t i = (W t ω i - W s ω i) -
      γ * ∫ r in s..t, Real.exp (-γ * (t - r)) * (W r ω i - W s ω i) := by
    change proj (ouWienerInt (fun r ↦ W r ω) γ s t) = _
    rw [ouWienerInt, map_sub, map_smul, smul_eq_mul, ← hcomm]
    simp [proj]
  have h2 : ouDoubleInt (fun r ↦ W r ω) γ s t i =
      ∫ r in s..t, Real.exp (-γ * (t - r)) * (W r ω i - W s ω i) := by
    change proj (ouDoubleInt (fun r ↦ W r ω) γ s t) = _
    rw [ouDoubleInt_eq_intervalIntegral (hW.continuous_path ω) γ s t, ← hcomm]
    simp [proj]
  refine ⟨?_, ?_⟩
  · change (W t ω i - W s ω i) -
        γ * (pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t (fun r : ℝ≥0 ↦ W r ω i) -
          ((1 - Real.exp (-γ * (t - s))) / γ) * W s ω i) = _
    rw [← hsub_int, h1]
  · change pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t (fun r : ℝ≥0 ↦ W r ω i) -
        ((1 - Real.exp (-γ * (t - s))) / γ) * W s ω i = _
    rw [← hsub_int, h2]

private lemma ouResidualVar_eq {γ h : ℝ} (hγ : γ ≠ 0) :
    ouResidualVar γ h =
      ouCov22 γ h - 2 * ouResidualCoeff γ h * ouCov12 γ h +
        ouResidualCoeff γ h ^ 2 * ouCov11 γ h := by
  have h1p : 1 + Real.exp (-γ * h) ≠ 0 := by positivity
  have hexp2 : Real.exp (-2 * γ * h) = Real.exp (-γ * h) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  dsimp only [ouResidualVar, ouResidualCoeff, ouCov11, ouCov12, ouCov22]
  rw [hexp2]
  field_simp [hγ, h1p]
  ring

private lemma ouCov11_nonneg {γ h : ℝ} (hγ : γ ≠ 0) (hh : 0 ≤ h) : 0 ≤ ouCov11 γ h := by
  rcases lt_or_gt_of_ne hγ with hlt | hgt
  · have : 1 ≤ Real.exp (-2 * γ * h) := Real.one_le_exp (by nlinarith)
    dsimp [ouCov11]
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · have : Real.exp (-2 * γ * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp [ouCov11]
    exact div_nonneg (by linarith) (by linarith)

private lemma ouResidualVar_nonneg {γ h : ℝ} (hγ : γ ≠ 0) (hh : 0 ≤ h) : 0 ≤ ouResidualVar γ h := by
  rcases eq_or_lt_of_le hh with rfl | hlt
  · simp [ouResidualVar, ouCov22]; norm_num
  · let h' : ℝ≥0 := ⟨h, hh⟩
    have hh' : 0 < h' := by exact_mod_cast hlt
    let k1 : Lp ℝ 2 (timeMeasure h') := ouKernel1 γ h'
    let k2 : Lp ℝ 2 (timeMeasure h') := ouKernel2 γ h'
    obtain ⟨h11, h12, h22⟩ := ou_kernels_inner hγ hh'
    have hh_coe : (h' : ℝ) = h := rfl
    change ⟪k1, k1⟫_ℝ = ouCov11 γ ↑h' at h11
    change ⟪k1, k2⟫_ℝ = ouCov12 γ ↑h' at h12
    change ⟪k2, k2⟫_ℝ = ouCov22 γ ↑h' at h22
    rw [hh_coe] at h11 h12 h22
    have hnorm : 0 ≤ ‖k2 - ouResidualCoeff γ h • k1‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hnorm
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_comm k1 k2, h11, h12, h22] at hnorm
    rw [@ouResidualVar_eq γ h hγ]
    linarith

/-- **Orthogonal decomposition of the double OU integral (`cor:generate_int`)**: for
`0 ≤ s ≤ t` (`h = t - s`) and `γ ≠ 0`,
`ouDoubleInt W γ s t = ouResidualCoeff γ h • ouWienerInt W γ s t + X_{s,t}` where
`ouWienerInt` and `X_{s,t}` are independent centered isotropic Gaussians with variances
`ouCov11 γ h` and `ouResidualVar γ h`. -/
theorem ouDoubleInt_decomposition_and_indep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    {γ : ℝ} (hγ : γ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let h := t - s
    let I1 : Ω → Euc d := fun ω ↦ ouWienerInt (fun r ↦ W r ω) γ s t
    let I2 : Ω → Euc d := fun ω ↦ ouDoubleInt (fun r ↦ W r ω) γ s t
    let X : Ω → Euc d := fun ω ↦ I2 ω - ouResidualCoeff γ h • I1 ω
    (∀ ω, I2 ω = ouResidualCoeff γ h • I1 ω + X ω) ∧
      HasLaw I1 (multivariateGaussian 0 (ouCov11 γ h • (1 : Matrix (Fin d) (Fin d) ℝ))) P ∧
      HasLaw X (multivariateGaussian 0 (ouResidualVar γ h • (1 : Matrix (Fin d) (Fin d) ℝ))) P ∧
      IndepFun I1 X P := by
  intro h I1 I2 X
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have heq_sum : ∀ ω, I2 ω = ouResidualCoeff γ h • I1 ω + X ω := fun ω ↦ by
    dsimp only [X]; abel
  rcases eq_or_lt_of_le hst with rfl | hlt
  · have hzero : ouCov11 γ (s - s) = 0 ∧ ouResidualVar γ (s - s) = 0 := by
      simp [ouCov11, ouResidualVar, ouCov22]; norm_num
    have hI1_zero : I1 = fun _ ↦ 0 := by ext ω; simp [I1]
    have hX_zero : X = fun _ ↦ 0 := by ext ω; simp [X, I1, I2]
    dsimp only [h]
    simp only [hzero.1, hzero.2, zero_smul, TauCeti.Probability.multivariateGaussian_zero_right]
    have hDir : HasLaw (fun _ : Ω ↦ (0 : Euc d)) (Measure.dirac 0) P :=
      ⟨aemeasurable_const, by simp⟩
    refine ⟨heq_sum, hI1_zero ▸ hDir, hX_zero ▸ hDir, ?_⟩
    rw [hI1_zero, hX_zero]
    exact indepFun_const_left (0 : Euc d) (fun _ ↦ (0 : Euc d))
  · obtain ⟨_, hΦ_eq⟩ := ou_coord_measurable hW hγ hs hlt
    let h' : ℝ≥0 := ⟨t - s, sub_nonneg.2 hlt.le⟩
    let s' : ℝ≥0 := ⟨s, hs⟩
    let t' : ℝ≥0 := ⟨t, hs.trans hlt.le⟩
    have hh_pos : 0 < h' := by exact_mod_cast sub_pos.2 hlt
    let c : ℝ := ouResidualCoeff γ h
    let Ψ : (ℝ≥0 → ℝ) → (Fin 2 → ℝ) := fun g ↦ ![
      (g t' - g s') - γ * (pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t g -
        ((1 - Real.exp (-γ * (t - s))) / γ) * g s'),
      (pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t g -
        ((1 - Real.exp (-γ * (t - s))) / γ) * g s') -
        c * ((g t' - g s') - γ * (pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t g -
          ((1 - Real.exp (-γ * (t - s))) / γ) * g s'))]
    have hΨ_meas : Measurable Ψ := by
      have hc_int_m : Measurable (fun g : ℝ≥0 → ℝ ↦
          pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t g -
            ((1 - Real.exp (-γ * (t - s))) / γ) * g s') :=
        (measurable_pathIntFunctionalOU _ s t).sub (measurable_const.mul (measurable_pi_apply s'))
      have hm0 : Measurable (fun g : ℝ≥0 → ℝ ↦ (g t' - g s') -
          γ * (pathIntFunctionalOU (fun r ↦ Real.exp (-γ * (t - r))) s t g -
            ((1 - Real.exp (-γ * (t - s))) / γ) * g s')) :=
        ((measurable_pi_apply t').sub (measurable_pi_apply s')).sub
          (measurable_const.mul hc_int_m)
      refine Measurable.of_eval fun k ↦ ?_
      fin_cases k
      · exact hm0
      · exact hc_int_m.sub (measurable_const.mul hm0)
    let Y : Fin d → Ω → (Fin 2 → ℝ) := fun i ω ↦ Ψ (fun r : ℝ≥0 ↦ W r ω i)
    have hY_indep : iIndepFun Y P := hW.coord_indep.comp (fun _ ↦ Ψ) (fun _ ↦ hΨ_meas)
    have hΨ_eval : ∀ (i : Fin d) ω, Y i ω 0 = I1 ω i ∧ Y i ω 1 = X ω i := fun i ω ↦ by
      obtain ⟨q0, q1⟩ := hΦ_eq i ω
      refine ⟨q0, ?_⟩
      change _ = I2 ω i - c * I1 ω i
      rw [← q0, ← q1]
      rfl
    have hY_gauss : ∀ i : Fin d, HasGaussianLaw (Y i) P := fun i ↦ by
      let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i
      let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i).shift s'
      let k1 : Lp ℝ 2 (timeMeasure h') := ouKernel1 γ h'
      let k2 : Lp ℝ 2 (timeMeasure h') := ouKernel2 γ h'
      obtain ⟨he1, he2⟩ := ou_shifted_coord_eq_wienerIntegral hW hγ hs hlt i
      have hmY : Measurable (Y i) := hΨ_meas.comp (.of_eval fun r : ℝ≥0 ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval r))
      refine ⟨hmY.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
      let a0 : ℝ := L (Pi.single 0 1)
      let a1 : ℝ := L (Pi.single 1 1)
      have hL_eq : ∀ x : Fin 2 → ℝ, L x = a0 * x 0 + a1 * x 1 := fun x ↦ by
        have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
          ext k; fin_cases k <;> simp
        conv_lhs => rw [hx, map_add, map_smul, map_smul]
        simp [a0, a1, mul_comm]
      let fcomb : Lp ℝ 2 (timeMeasure h') := (a0 - a1 * c) • k1 + a1 • k2
      refine ⟨0, ‖fcomb‖₊ ^ 2, ?_⟩
      have hae_L : L ∘ Y i =ᵐ[P] hB.wienerIntegralL2 h' fcomb := by
        have hlin : hB.wienerIntegralL2 h' fcomb =
            (a0 - a1 * c) • hB.wienerIntegralL2 h' k1 + a1 • hB.wienerIntegralL2 h' k2 := by
          simp [fcomb, map_add, map_smul]
        rw [hlin]
        filter_upwards [he1, he2,
          Lp.coeFn_add ((a0 - a1 * c) • hB.wienerIntegralL2 h' k1)
            (a1 • hB.wienerIntegralL2 h' k2),
          Lp.coeFn_smul (a0 - a1 * c) (hB.wienerIntegralL2 h' k1),
          Lp.coeFn_smul a1 (hB.wienerIntegralL2 h' k2)] with ω h1 h2 ha hs1 hs2
        obtain ⟨q0, q1⟩ := hΨ_eval i ω
        simp only [Function.comp_apply, hL_eq]
        rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          h1, h2, q0, q1]
        change a0 * I1 ω i + a1 * (I2 ω i - c * I1 ω i) = _
        ring
      rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
          hmY.aemeasurable,
        Measure.map_congr hae_L, (hB.hasLaw_wienerIntegralL2 h' fcomb).map_eq]
    have hJoint : HasGaussianLaw (fun ω (i : Fin d) ↦ Y i ω) P :=
      hY_indep.hasGaussianLaw hY_gauss
    let transEquiv : (Fin d → Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → Fin d → ℝ) :=
      { toFun := fun f k i ↦ f i k
        invFun := fun g i k ↦ g k i
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
          (continuous_apply _).comp (continuous_apply _)
        continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
          (continuous_apply _).comp (continuous_apply _) }
    have hJointT : HasGaussianLaw (fun ω (k : Fin 2) (i : Fin d) ↦ Y i ω k) P :=
      hJoint.map_equiv transEquiv
    have hcov_zero : ∀ k₁ k₂ : Fin 2, k₁ ≠ k₂ → ∀ i₁ i₂ : Fin d,
        cov[fun ω ↦ Y i₁ ω k₁, fun ω ↦ Y i₂ ω k₂; P] = 0 := fun k₁ k₂ hk i₁ i₂ ↦ by
      by_cases hi : i₁ = i₂
      · subst hi
        let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i₁ - W (s' : ℝ) ω i₁
        let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i₁).shift s'
        let k1 : Lp ℝ 2 (timeMeasure h') := ouKernel1 γ h'
        let k2 : Lp ℝ 2 (timeMeasure h') := ouKernel2 γ h'
        obtain ⟨he1, he2⟩ := ou_shifted_coord_eq_wienerIntegral hW hγ hs hlt i₁
        obtain ⟨h11, h12, _⟩ := ou_kernels_inner hγ hh_pos
        have hk0 : (fun ω ↦ Y i₁ ω 0) =ᵐ[P] ⇑(hB.wienerIntegralL2 h' k1) := by
          filter_upwards [he1] with ω h1
          exact (hΨ_eval i₁ ω).1.trans h1.symm
        have hk1 : (fun ω ↦ Y i₁ ω 1) =ᵐ[P] ⇑(hB.wienerIntegralL2 h' (k2 - c • k1)) := by
          have hlin : hB.wienerIntegralL2 h' (k2 - c • k1) =
              hB.wienerIntegralL2 h' k2 - c • hB.wienerIntegralL2 h' k1 := by
            simp [map_sub, map_smul]
          rw [hlin]
          filter_upwards [he1, he2,
            Lp.coeFn_sub (hB.wienerIntegralL2 h' k2) (c • hB.wienerIntegralL2 h' k1),
            Lp.coeFn_smul c (hB.wienerIntegralL2 h' k1)] with ω h1 h2 hsub hsm
          obtain ⟨q0, q1⟩ := hΨ_eval i₁ ω
          rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2, q1]
          rfl
        have horth : ⟪k1, k2 - c • k1⟫_ℝ = 0 := by
          rw [inner_sub_right, inner_smul_right, h12, h11]
          have h1p : 1 + Real.exp (-γ * h) ≠ 0 := by positivity
          have hexp2 : Real.exp (-2 * γ * h) = Real.exp (-γ * h) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have hh_coe : (h' : ℝ) = h := rfl
          rw [hh_coe]
          dsimp only [c, ouResidualCoeff, ouCov11, ouCov12]
          rw [hexp2]
          field_simp [hγ, h1p]; ring
        fin_cases k₁ <;> fin_cases k₂ <;> try exact absurd rfl hk
        · change cov[fun ω ↦ Y i₁ ω 0, fun ω ↦ Y i₁ ω 1; P] = 0
          rw [TauCeti.covariance_congr_ae hk0 hk1, hB.covariance_wienerIntegralL2, horth]
        · change cov[fun ω ↦ Y i₁ ω 1, fun ω ↦ Y i₁ ω 0; P] = 0
          rw [TauCeti.covariance_congr_ae hk1 hk0, hB.covariance_wienerIntegralL2,
            real_inner_comm, horth]
      · exact ((hY_indep.indepFun hi).comp (measurable_pi_apply k₁)
          (measurable_pi_apply k₂)).covariance_eq_zero ((hY_gauss i₁).eval k₁).memLp_two
            ((hY_gauss i₂).eval k₂).memLp_two
    have hind_k : iIndepFun (fun (k : Fin 2) ω (i : Fin d) ↦ Y i ω k) P :=
      hJointT.iIndepFun_of_covariance_eval hcov_zero
    have hind_vec : IndepFun I1 X P := by
      have h12 := (hind_k.indepFun (i := 0) (j := 1) (by decide)).comp
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
      refine h12.congr (ae_of_all P fun ω ↦ ?_) (ae_of_all P fun ω ↦ ?_)
      · ext i; exact (hΨ_eval i ω).1
      · ext i; exact (hΨ_eval i ω).2
    have hmY_eval : ∀ i : Fin d, Measurable (Y i) := fun i ↦
      hΨ_meas.comp (.of_eval fun r : ℝ≥0 ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval r))
    have hI1_law : HasLaw I1
        (multivariateGaussian 0 (ouCov11 γ h • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
      let v1 : ℝ≥0 := ⟨ouCov11 γ h, ouCov11_nonneg hγ (sub_nonneg.2 hlt.le)⟩
      have hv1 : (v1 : ℝ) = ouCov11 γ h := rfl
      rw [← hv1]
      refine hasLaw_multivariateGaussian_of_coord_iIndep (fun i ↦ ?_) ?_ (fun i ↦ ?_)
      · have heq : (fun ω ↦ I1 ω i) = fun ω ↦ Y i ω 0 := funext fun ω ↦ (hΨ_eval i ω).1.symm
        rw [heq]; exact (measurable_pi_apply 0).comp (hmY_eval i)
      · have heq : (fun (i : Fin d) ω ↦ I1 ω i) = fun i ω ↦ Y i ω 0 :=
          funext₂ fun i ω ↦ (hΨ_eval i ω).1.symm
        rw [heq]; exact hY_indep.comp (fun _ f ↦ f 0) (fun _ ↦ measurable_pi_apply 0)
      · let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i
        let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i).shift s'
        let k1 : Lp ℝ 2 (timeMeasure h') := ouKernel1 γ h'
        obtain ⟨he1, _⟩ := ou_shifted_coord_eq_wienerIntegral hW hγ hs hlt i
        obtain ⟨h11, _, _⟩ := ou_kernels_inner hγ hh_pos
        have hv_eq : ‖k1‖₊ ^ 2 = v1 := by
          ext; rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq, h11]; rfl
        rw [← hv_eq]
        exact (hB.hasLaw_wienerIntegralL2 h' k1).congr he1.symm
    have hX_law : HasLaw X
        (multivariateGaussian 0 (ouResidualVar γ h • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
      let vX : ℝ≥0 := ⟨ouResidualVar γ h, ouResidualVar_nonneg hγ (sub_nonneg.2 hlt.le)⟩
      have hvX : (vX : ℝ) = ouResidualVar γ h := rfl
      rw [← hvX]
      refine hasLaw_multivariateGaussian_of_coord_iIndep (fun i ↦ ?_) ?_ (fun i ↦ ?_)
      · have heq : (fun ω ↦ X ω i) = fun ω ↦ Y i ω 1 := funext fun ω ↦ (hΨ_eval i ω).2.symm
        rw [heq]; exact (measurable_pi_apply 1).comp (hmY_eval i)
      · have heq : (fun (i : Fin d) ω ↦ X ω i) = fun i ω ↦ Y i ω 1 :=
          funext₂ fun i ω ↦ (hΨ_eval i ω).2.symm
        rw [heq]; exact hY_indep.comp (fun _ f ↦ f 1) (fun _ ↦ measurable_pi_apply 1)
      · let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i
        let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i).shift s'
        let k1 : Lp ℝ 2 (timeMeasure h') := ouKernel1 γ h'
        let k2 : Lp ℝ 2 (timeMeasure h') := ouKernel2 γ h'
        obtain ⟨he1, he2⟩ := ou_shifted_coord_eq_wienerIntegral hW hγ hs hlt i
        obtain ⟨h11, h12, h22⟩ := ou_kernels_inner hγ hh_pos
        have hae_X : ⇑(hB.wienerIntegralL2 h' (k2 - c • k1)) =ᵐ[P] fun ω ↦ X ω i := by
          have hlin : hB.wienerIntegralL2 h' (k2 - c • k1) =
              hB.wienerIntegralL2 h' k2 - c • hB.wienerIntegralL2 h' k1 := by
            simp [map_sub, map_smul]
          rw [hlin]
          filter_upwards [he1, he2,
            Lp.coeFn_sub (hB.wienerIntegralL2 h' k2) (c • hB.wienerIntegralL2 h' k1),
            Lp.coeFn_smul c (hB.wienerIntegralL2 h' k1)] with ω h1 h2 hsub hsm
          rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2]
          rfl
        have hv_eq : ‖k2 - c • k1‖₊ ^ 2 = vX := by
          ext
          have hh_coe : (h' : ℝ) = h := rfl
          change ⟪k1, k1⟫_ℝ = ouCov11 γ ↑h' at h11
          change ⟪k1, k2⟫_ℝ = ouCov12 γ ↑h' at h12
          change ⟪k2, k2⟫_ℝ = ouCov22 γ ↑h' at h22
          rw [hh_coe] at h11 h12 h22
          rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            starRingEnd_apply, star_trivial, real_inner_comm k1 k2, h11, h12, h22]
          have hvX_coe : (vX : ℝ) = ouResidualVar γ h := rfl
          rw [hvX_coe]
          dsimp only [c]
          rw [@ouResidualVar_eq γ h hγ]
          ring
        rw [← hv_eq]
        exact (hB.hasLaw_wienerIntegralL2 h' (k2 - c • k1)).congr hae_X.symm
    exact ⟨heq_sum, hI1_law, hX_law, hind_vec⟩

private lemma ouBlockCovMatrix_quadratic {d : ℕ} {γ h : ℝ} (hγ : γ ≠ 0)
    (t : Fin 2 × Fin d → ℝ) :
    let t0 : Euc d := WithLp.toLp 2 (fun i ↦ t (0, i))
    let t1 : Euc d := WithLp.toLp 2 (fun i ↦ t (1, i))
    dotProduct t ((ouBlockCovMatrix d γ h).mulVec t) =
      ouCov11 γ h * ‖t0 + ouResidualCoeff γ h • t1‖ ^ 2 +
        ouResidualVar γ h * ‖t1‖ ^ 2 := by
  intro t0 t1
  have h1p : 1 + Real.exp (-γ * h) ≠ 0 := by positivity
  have hexp2 : Real.exp (-2 * γ * h) = Real.exp (-γ * h) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h11_c : ouCov11 γ h * ouResidualCoeff γ h = ouCov12 γ h := by
    dsimp [ouCov11, ouResidualCoeff, ouCov12]
    rw [hexp2]; field_simp [hγ, h1p]; ring
  have h22_c : ouCov11 γ h * ouResidualCoeff γ h ^ 2 + ouResidualVar γ h = ouCov22 γ h := by
    rw [@ouResidualVar_eq γ h hγ]
    have h11_c' : ouCov11 γ h * ouResidualCoeff γ h ^ 2 = ouResidualCoeff γ h * ouCov12 γ h := by
      linear_combination ouResidualCoeff γ h * h11_c
    linarith
  have hn0 : ‖t0‖ ^ 2 = ∑ i : Fin d, t (0, i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [t0]
  have hn1 : ‖t1‖ ^ 2 = ∑ i : Fin d, t (1, i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [t1]
  have hi01 : ⟪t0, t1⟫_ℝ = ∑ i : Fin d, t (0, i) * t (1, i) := by
    rw [PiLp.inner_apply]; simp [t0, t1, mul_comm]
  have hnorm_sum : ‖t0 + ouResidualCoeff γ h • t1‖ ^ 2 =
      ‖t0‖ ^ 2 + 2 * ouResidualCoeff γ h * ⟪t0, t1⟫_ℝ +
        ouResidualCoeff γ h ^ 2 * ‖t1‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]
    ring
  rw [hnorm_sum]
  have hquad_lhs : dotProduct t ((ouBlockCovMatrix d γ h).mulVec t) =
      ouCov11 γ h * (∑ i : Fin d, t (0, i) ^ 2) +
        2 * ouCov12 γ h * (∑ i : Fin d, t (0, i) * t (1, i)) +
        ouCov22 γ h * (∑ i : Fin d, t (1, i) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      ouBlockCovMatrix, ouCovMatrix, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ ↦ (by ring :
      t (0, i) * (ouCov11 γ h * t (0, i) + ouCov12 γ h * t (1, i)) =
        ouCov11 γ h * t (0, i) ^ 2 + ouCov12 γ h * (t (0, i) * t (1, i)))]
    rw [Finset.sum_congr rfl fun i _ ↦ (by ring :
      t (1, i) * (ouCov12 γ h * t (0, i) + ouCov22 γ h * t (1, i)) =
        ouCov12 γ h * (t (0, i) * t (1, i)) + ouCov22 γ h * t (1, i) ^ 2)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    ring
  rw [hquad_lhs, hn0, hn1, hi01]
  linear_combination -2 * (∑ i : Fin d, t (0, i) * t (1, i)) * h11_c -
    (∑ i : Fin d, t (1, i) ^ 2) * h22_c

/-- **Joint Gaussian law of physical Brownian OU integrals (`thm:generate_int`)**: for a
standard `d`-dimensional Brownian motion `W`, `γ ≠ 0`, and `0 ≤ s ≤ t` (`h = t - s`), the
stacked vector `(∫_s^t e^{-γ(t-τ)} dW_τ, ∫_s^t ∫_s^τ e^{-γ(τ-r)} dW_r dτ)` has multivariate
normal distribution `multivariateGaussian 0 (ouBlockCovMatrix d γ h)`. -/
theorem ouIntegrals_joint_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    {γ : ℝ} (hγ : γ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin d ↦
        if p.1 = 0 then ouWienerInt (fun r ↦ W r ω) γ s t p.2
        else ouDoubleInt (fun r ↦ W r ω) γ s t p.2))
      (multivariateGaussian 0 (ouBlockCovMatrix d γ (t - s))) P := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ (Fin 2 × Fin d) := fun ω ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin d ↦
    if p.1 = 0 then ouWienerInt (fun r ↦ W r ω) γ s t p.2
    else ouDoubleInt (fun r ↦ W r ω) γ s t p.2)
  obtain ⟨heq_sum, hI1, hX, hInd⟩ := ouDoubleInt_decomposition_and_indep hW hγ hs hst
  let I1 : Ω → Euc d := fun ω ↦ ouWienerInt (fun r ↦ W r ω) γ s t
  let I2 : Ω → Euc d := fun ω ↦ ouDoubleInt (fun r ↦ W r ω) γ s t
  let X : Ω → Euc d := fun ω ↦ I2 ω - ouResidualCoeff γ (t - s) • I1 ω
  have hI2_am : AEMeasurable I2 P := by
    have heq : I2 = fun ω ↦ ouResidualCoeff γ (t - s) • I1 ω + X ω := funext heq_sum
    rw [heq]
    exact (hI1.aemeasurable.const_smul (ouResidualCoeff γ (t - s))).add hX.aemeasurable
  have hZ_am : AEMeasurable Z P := by
    refine Measurable.comp_aemeasurable
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin d ↦ ℝ)).measurable
      (aemeasurable_pi_iff.mpr fun p ↦ ?_)
    rcases p with ⟨k, i⟩
    fin_cases k
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp_aemeasurable
        hI1.aemeasurable
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp_aemeasurable hI2_am
  have hS_psd : (ouBlockCovMatrix d γ (t - s)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext p q
      rcases p with ⟨k₁, i₁⟩
      rcases q with ⟨k₂, i₂⟩
      simp only [Matrix.conjTranspose_apply, star_trivial, ouBlockCovMatrix, ouCovMatrix]
      by_cases hq : i₂ = i₁
      · simp only [hq, ↓reduceIte]
        fin_cases k₁ <;> fin_cases k₂ <;> rfl
      · have hne : i₁ ≠ i₂ := fun h ↦ hq h.symm
        simp only [hq, hne, ↓reduceIte]
    · simp only [star_trivial]
      rw [ouBlockCovMatrix_quadratic hγ x]
      exact add_nonneg (mul_nonneg (ouCov11_nonneg hγ (sub_nonneg.2 hst)) (sq_nonneg _))
        (mul_nonneg (ouResidualVar_nonneg hγ (sub_nonneg.2 hst)) (sq_nonneg _))
  refine ⟨hZ_am, Measure.ext_of_charFun (funext fun tvec ↦ ?_)⟩
  rw [charFun_apply, integral_map hZ_am (by fun_prop), charFun_multivariateGaussian hS_psd tvec,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  let t0 : Euc d := WithLp.toLp 2 (fun i ↦ tvec (0, i))
  let t1 : Euc d := WithLp.toLp 2 (fun i ↦ tvec (1, i))
  let c : ℝ := ouResidualCoeff γ (t - s)
  have hinner_split : ∀ ω,
      ⟪Z ω, tvec⟫_ℝ = ⟪I1 ω, t0 + c • t1⟫_ℝ + ⟪X ω, t1⟫_ℝ := fun ω ↦ by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hs0 : (∑ i : Fin d, ⟪Z ω (0, i), tvec (0, i)⟫_ℝ) = ⟪I1 ω, t0⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Z, I1, t0]
    have hs1 : (∑ i : Fin d, ⟪Z ω (1, i), tvec (1, i)⟫_ℝ) = ⟪I2 ω, t1⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Z, I2, t1]
    have hI2_eq := heq_sum ω
    change I2 ω = c • I1 ω + X ω at hI2_eq
    rw [hs0, hs1, hI2_eq, inner_add_left, inner_smul_left, inner_add_right, inner_smul_right,
      starRingEnd_apply, star_trivial]
    ring
  have hid : (fun ω ↦ Complex.exp (⟪Z ω, tvec⟫_ℝ * Complex.I)) =
      fun ω ↦ Complex.exp (⟪I1 ω, t0 + c • t1⟫_ℝ * Complex.I) *
        Complex.exp (⟪X ω, t1⟫_ℝ * Complex.I) := by
    ext ω
    rw [hinner_split ω, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hi1 : Integrable (fun x : Euc d ↦ Complex.exp (⟪x, t0 + c • t1⟫_ℝ * Complex.I))
      (P.map I1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hiX : Integrable (fun y : Euc d ↦ Complex.exp (⟪y, t1⟫_ℝ * Complex.I)) (P.map X) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hcf_mul := hInd.integral_fun_comp_mul_comp hI1.aemeasurable hX.aemeasurable hi1.1 hiX.1
  dsimp only [I1, X] at hcf_mul ⊢
  rw [hid, hcf_mul]
  have hcf1 : ∫ ω, Complex.exp (⟪I1 ω, t0 + c • t1⟫_ℝ * Complex.I) ∂P =
      charFun (multivariateGaussian 0 (ouCov11 γ (t - s) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (t0 + c • t1) := by
    rw [← hI1.map_eq, charFun_apply, integral_map hI1.aemeasurable (by fun_prop)]
  have hcfX : ∫ ω, Complex.exp (⟪X ω, t1⟫_ℝ * Complex.I) ∂P =
      charFun (multivariateGaussian 0 (ouResidualVar γ (t - s) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        t1 := by
    rw [← hX.map_eq, charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  have hS1 : (ouCov11 γ (t - s) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (ouCov11_nonneg hγ (sub_nonneg.2 hst))
  have hSX : (ouResidualVar γ (t - s) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (ouResidualVar_nonneg hγ (sub_nonneg.2 hst))
  have hdot : ∀ w : Euc d,
      dotProduct w.ofLp (Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ) w.ofLp) = ‖w‖ ^ 2 :=
    fun w ↦ by
      rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [dotProduct, pow_two]
  rw [hcf1, hcfX, charFun_multivariateGaussian hS1 (t0 + c • t1),
    charFun_multivariateGaussian hSX t1, ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot (t0 + c • t1),
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot t1,
    ouBlockCovMatrix_quadratic hγ tvec.ofLp]
  congr 1
  dsimp [c, t0, t1]
  push_cast
  ring

end OUJointGaussian

section RandomizedMidpointBisection

/-- Canonical symmetric Rademacher distribution `(1/2) δ_1 + (1/2) δ_{-1}` on `ℝ`. -/
noncomputable def rademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

lemma rademacherLaw_def :
    rademacherLaw = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) :=
  rfl

/-- **Randomized midpoint bisection (`appen:integrals`, `L2461–2466`)**: if `u = (s + t) / 2` is
the midpoint of `[s, t]` (`s < t`), `X ~ U[s, u]`, `Y ~ U[u, t]`, `R` has law `rademacherLaw`,
and `R` is independent of `(X, Y)` (implied by `iIndepFun ![X, Y, R] P`), then selecting
`Z = X` when `R = 1` and `Z = Y` otherwise yields `Z ~ U[s, t]`. -/
theorem randomizedMidpointBisection_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s t : ℝ} (hst : s < t) {X Y R : Ω → ℝ}
    (hX : pdf.IsUniform X (Icc s ((s + t) / 2)) P)
    (hY : pdf.IsUniform Y (Icc ((s + t) / 2) t) P)
    (hR : HasLaw R rademacherLaw P)
    (hXR : IndepFun X R P) (hYR : IndepFun Y R P) :
    pdf.IsUniform (fun ω ↦ if R ω = 1 then X ω else Y ω) (Icc s t) P := by
  let u : ℝ := (s + t) / 2
  let Z : Ω → ℝ := fun ω ↦ if R ω = 1 then X ω else Y ω
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  have hm1_set : MeasurableSet ({(1 : ℝ)} : Set ℝ) := measurableSet_singleton 1
  have hmm1_set : MeasurableSet ({(-1 : ℝ)} : Set ℝ) := measurableSet_singleton (-1)
  have hm_pair : MeasurableSet ({(1 : ℝ), (-1 : ℝ)} : Set ℝ) := hmm1_set.insert 1
  obtain ⟨R', hR'_m, hR'_ae⟩ := hR.aemeasurable
  obtain ⟨X', hX'_m, hX'_ae⟩ := hX.aemeasurable
  obtain ⟨Y', hY'_m, hY'_ae⟩ := hY.aemeasurable
  let Z' : Ω → ℝ := fun ω ↦ if R' ω = 1 then X' ω else Y' ω
  have hZ'_m : Measurable Z' := Measurable.ite (hR'_m hm1_set) hX'_m hY'_m
  have hZ'_ae : Z' =ᵐ[P] Z := by
    filter_upwards [hR'_ae, hX'_ae, hY'_ae] with ω h1 h2 h3
    simp [Z, Z', h1, h2, h3]
  have hZ_am : AEMeasurable Z P := ⟨Z', hZ'_m, hZ'_ae.symm⟩
  have hR_ae : ∀ᵐ ω ∂P, R' ω = 1 ∨ R' ω = -1 := by
    have hnull : rademacherLaw ({(1 : ℝ), (-1 : ℝ)}ᶜ) = 0 := by
      simp [rademacherLaw, Measure.dirac_apply']
    have hpre : P (R' ⁻¹' ({(1 : ℝ), (-1 : ℝ)}ᶜ)) = 0 := by
      rw [← Measure.map_apply hR'_m hm_pair.compl, ← Measure.map_congr hR'_ae, hR.map_eq, hnull]
    have hcomp : P ((R' ⁻¹' {(1 : ℝ), (-1 : ℝ)})ᶜ) = 0 := by
      simpa only [Set.preimage_compl] using hpre
    filter_upwards [ae_iff.mpr hcomp] with ω hω
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω
  have hR1 : P (R' ⁻¹' {(1 : ℝ)}) = 1 / 2 := by
    rw [← Measure.map_apply hR'_m hm1_set, ← Measure.map_congr hR'_ae, hR.map_eq]
    simp [rademacherLaw, Measure.dirac_apply', h1ne]
  have hRm1 : P (R' ⁻¹' {(-1 : ℝ)}) = 1 / 2 := by
    rw [← Measure.map_apply hR'_m hmm1_set, ← Measure.map_congr hR'_ae, hR.map_eq]
    simp [rademacherLaw, Measure.dirac_apply', h1ne.symm]
  have hXR' : IndepFun X' R' P := hXR.congr hX'_ae hR'_ae
  have hYR' : IndepFun Y' R' P := hYR.congr hY'_ae hR'_ae
  refine ⟨hZ_am, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hZ_am hA]
  have hZa_eq : P (Z ⁻¹' A) = P (Z' ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [hZ'_ae] with ω hω
    simp only [mem_preimage]
    rw [hω]
  have hXa_eq : P (X' ⁻¹' A) = P (X ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [hX'_ae] with ω hω
    simp only [mem_preimage]
    rw [hω]
  have hYa_eq : P (Y' ⁻¹' A) = P (Y ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [hY'_ae] with ω hω
    simp only [mem_preimage]
    rw [hω]
  have hsplit : P (Z' ⁻¹' A) = P (Z' ⁻¹' A ∩ R' ⁻¹' {1}) + P (Z' ⁻¹' A ∩ R' ⁻¹' {-1}) := by
    have h1 : P (Z' ⁻¹' A) = P (Z' ⁻¹' A ∩ (R' ⁻¹' {1} ∪ R' ⁻¹' {-1})) := by
      refine measure_congr ?_
      filter_upwards [hR_ae] with ω hω
      simp only [mem_inter_iff, mem_union, mem_preimage, mem_singleton_iff]
      exact ⟨fun hZ ↦ ⟨hZ, hω⟩, fun h ↦ h.1⟩
    have hdisj : Disjoint (Z' ⁻¹' A ∩ R' ⁻¹' {1}) (Z' ⁻¹' A ∩ R' ⁻¹' {-1}) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ h1ne (h1.2.symm.trans h2.2)
    rw [h1, Set.inter_union_distrib_left,
      measure_union₀ ((hZ'_m hA).inter (hR'_m hmm1_set)).nullMeasurableSet hdisj.aedisjoint]
  have heq1 : Z' ⁻¹' A ∩ R' ⁻¹' {1} = X' ⁻¹' A ∩ R' ⁻¹' {1} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Z']
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by simpa [h2] using h1, h2⟩
  have heq2 : Z' ⁻¹' A ∩ R' ⁻¹' {-1} = Y' ⁻¹' A ∩ R' ⁻¹' {-1} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Z']
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by simpa [h2, h1ne.symm] using h1, h2⟩
  have hXind : P (X' ⁻¹' A ∩ R' ⁻¹' {1}) = P (X' ⁻¹' A) * P (R' ⁻¹' {1}) :=
    hXR'.measure_inter_preimage_eq_mul A {1} hA hm1_set
  have hYind : P (Y' ⁻¹' A ∩ R' ⁻¹' {-1}) = P (Y' ⁻¹' A) * P (R' ⁻¹' {-1}) :=
    hYR'.measure_inter_preimage_eq_mul A {-1} hA hmm1_set
  rw [hZa_eq, hsplit, heq1, heq2, hXind, hYind, hXa_eq, hYa_eq, hR1, hRm1,
    hX.measure_preimage hA, hY.measure_preimage hA]
  have hsu : s < u := by dsimp [u]; linarith
  have hut : u < t := by dsimp [u]; linarith
  have hv_su : volume (Icc s u) = ENNReal.ofReal ((t - s) / 2) := by
    rw [Real.volume_Icc]; congr 1; dsimp [u]; ring
  have hv_ut : volume (Icc u t) = ENNReal.ofReal ((t - s) / 2) := by
    rw [Real.volume_Icc]; congr 1; dsimp [u]; ring
  have hv_st : volume (Icc s t) = ENNReal.ofReal (t - s) := Real.volume_Icc
  have h_pos : (0 : ℝ) < t - s := sub_pos.mpr hst
  have h_ne2 : ENNReal.ofReal (t - s) ≠ 0 := ENNReal.ofReal_pos.mpr h_pos |>.ne'
  have hv_half : ENNReal.ofReal ((t - s) / 2) = ENNReal.ofReal (t - s) * (1 / 2) := by
    have hhalf_coe : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf_coe, ← ENNReal.ofReal_mul h_pos.le]
    congr 1; ring
  have hUnion : volume (Icc s t ∩ A) = volume (Icc s u ∩ A) + volume (Icc u t ∩ A) := by
    have hIcc : Icc s t = Icc s u ∪ Icc u t := (Icc_union_Icc_eq_Icc hsu.le hut.le).symm
    have hdisj_ae : AEDisjoint volume (Icc s u ∩ A) (Icc u t ∩ A) := by
      rw [AEDisjoint]
      have hsub : (Icc s u ∩ A) ∩ (Icc u t ∩ A) ⊆ {u} := fun x hx ↦ by
        simp only [mem_inter_iff, mem_Icc, mem_singleton_iff] at hx ⊢
        linarith [hx.1.1.2, hx.2.1.1]
      exact measure_mono_null hsub Real.volume_singleton
    rw [hIcc, Set.union_inter_distrib_right,
      measure_union₀ (measurableSet_Icc.inter hA).nullMeasurableSet hdisj_ae]
  rw [hv_su, hv_ut, ProbabilityTheory.cond_apply measurableSet_Icc, hv_st, hUnion, mul_add]
  have h_inv : (ENNReal.ofReal ((t - s) / 2))⁻¹ * (1 / 2 : ℝ≥0∞) =
      (ENNReal.ofReal (t - s))⁻¹ := by
    rw [hv_half, ENNReal.mul_inv (Or.inl h_ne2) (Or.inr (by norm_num)),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have h_inv' : (ENNReal.ofReal ((t - s) / 2))⁻¹ * (2⁻¹ * 1 : ℝ≥0∞) =
      (ENNReal.ofReal (t - s))⁻¹ := by
    simpa [one_div] using h_inv
  dsimp only [u]
  simp only [ENNReal.div_eq_inv_mul]
  rw [mul_right_comm _ _ (2⁻¹ * 1 : ℝ≥0∞), h_inv', mul_right_comm _ _ (2⁻¹ * 1 : ℝ≥0∞), h_inv']

/-- **Randomized midpoint OU-integral combination (`appen:integrals`, `L2467–2468`)**: pathwise
combining identities across the bisected random intervals `([s, x], [x, u], [s, u])`,
`([u, y], [y, t], [u, t])`, and `([s, z], [z, t], [s, t])` from `thm:combine_int`. -/
theorem randomizedMidpoint_ouIntegrals_step4 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {W : ℝ → E} (hW : Continuous W) {γ : ℝ} (hγ : γ ≠ 0)
    (s u t x y z : ℝ) :
    (ouWienerInt W γ s u =
        Real.exp (-γ * (u - x)) • ouWienerInt W γ s x + ouWienerInt W γ x u ∧
      ouDoubleInt W γ s u =
        ouDoubleInt W γ s x + ouDoubleInt W γ x u +
          ((1 - Real.exp (-γ * (u - x))) / γ) • ouWienerInt W γ s x) ∧
    (ouWienerInt W γ u t =
        Real.exp (-γ * (t - y)) • ouWienerInt W γ u y + ouWienerInt W γ y t ∧
      ouDoubleInt W γ u t =
        ouDoubleInt W γ u y + ouDoubleInt W γ y t +
          ((1 - Real.exp (-γ * (t - y))) / γ) • ouWienerInt W γ u y) ∧
    (ouWienerInt W γ s t =
        Real.exp (-γ * (t - z)) • ouWienerInt W γ s z + ouWienerInt W γ z t ∧
      ouDoubleInt W γ s t =
        ouDoubleInt W γ s z + ouDoubleInt W γ z t +
          ((1 - Real.exp (-γ * (t - z))) / γ) • ouWienerInt W γ s z) :=
  ⟨⟨ouWienerInt_combine hW γ s x u, ouDoubleInt_combine hW hγ s x u⟩,
   ⟨ouWienerInt_combine hW γ u y t, ouDoubleInt_combine hW hγ u y t⟩,
   ⟨ouWienerInt_combine hW γ s z t, ouDoubleInt_combine hW hγ s z t⟩⟩

end RandomizedMidpointBisection

end Papers.arxiv_2101_03446
