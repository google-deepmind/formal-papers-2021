module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Panos Toulis, Anastasios
   Kyrillidis, "Convergence and Stability of the Stochastic Proximal Point Algorithm with
   Momentum", arXiv:2111.06171 (v1), https://arxiv.org/abs/2111.06171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2111_06171.ProximalPoint

import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Convergence and Stability of SPPAM

Stochastic recursion, one-step expected squared error bound, linear convergence to a neighborhood,
exponential initial-condition discounting, stability-region comparisons against SGDM, and a
concrete stochastic quadratic benchmark for the Stochastic Proximal Point Algorithm with Momentum
(SPPAM).

## Main declarations

* `Papers.arxiv_2111_06171.sppamDetStep`, `Papers.arxiv_2111_06171.sppamPair`,
  `Papers.arxiv_2111_06171.sppamIter`: exact deterministic proximal intermediate step and
  stochastic SPPAM state-pair / primal iterate sequences.
* `Papers.arxiv_2111_06171.sppamIter_onestep_bound`: one-step expected squared error recursion
  for SPPAM under strong convexity and martingale-difference noise with bounded conditional second
  moment.
* `Papers.arxiv_2111_06171.sppamTheta_lt_one_iff_maxEigenvalue_lt_one`,
  `Papers.arxiv_2111_06171.sppamIter_lin_conv`,
  `Papers.arxiv_2111_06171.sppamIter_lin_conv_const`: finite-horizon linear convergence bound to
  an `O(η² σ² / (1 - θ))` neighborhood for SPPAM initialized with `x₀ = x_{-1}`.
* `Papers.arxiv_2111_06171.sppamIter_lin_conv_of_tau_lt_half`,
  `Papers.arxiv_2111_06171.sppamTau_lt_half_of_le`: exponential discounting of initial
  conditions with rate `C = 2 * τ ∈ (0, 1)` whenever `τ < 1 / 2`, and proof that `τ < 1 / 2`
  holds on an unbounded ray `[η₀, ∞)` for every `μ > 0` and `β ∈ [0, 1)`.
* `Papers.arxiv_2111_06171.sgdmQuadraticSpectralRadius`,
  `Papers.arxiv_2111_06171.sgdmQuadraticSpectralRadius_lt_one_of_pos_lt`,
  `Papers.arxiv_2111_06171.sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico`,
  `Papers.arxiv_2111_06171.sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico_right`,
  `Papers.arxiv_2111_06171.sgdmQuadraticSpectralRadius_lt_one_of_mem_Icc`,
  `Papers.arxiv_2111_06171.sgdmQuadraticSpectralRadius_ge_one_of_le`,
  `Papers.arxiv_2111_06171.sgdmQuadraticSpectralRadius_unrepaired_counterexamples`,
  `Papers.arxiv_2111_06171.sppamTau_lt_half_of_beta_nine_tenths`,
  `Papers.arxiv_2111_06171.sppamTau_lt_half_of_beta_nine_tenths_sharp`: stability region
  comparison at `β = 9 / 10` between accelerated SGD (`0 < η λ < 19 / 14`) and SPPAM
  (`481 / 100 ≤ η μ`).
* `Papers.arxiv_2111_06171.rademacherMeasure`, `Papers.arxiv_2111_06171.coinProb`,
  `Papers.arxiv_2111_06171.benchmark_sppam_stochastic_quadratic`: concrete 2D strongly convex
  quadratic benchmark with Rademacher martingale noise verifying all convergence and stability
  hypotheses.

## Source correspondence

From `sppam-l4dc2022-final.tex` and
`supplement.tex` (`arXiv:2111.06171v5`):

* Section 4: `sppamDetStep`, `sppamPair`, `sppamIter`.
* Theorem 1:
  `sppamIter_onestep_bound`.
* Theorem 2:
  `sppamIter_lin_conv`, `sppamIter_lin_conv_const`.
* Theorem 3:
  `sppamIter_lin_conv_of_tau_lt_half`, `sppamTau_lt_half_of_le`.
* Section 4 ASGD stability comparison:
  `sgdmQuadraticSpectralRadius` and stability comparison lemmas.

## Formalization Notes

* Section 4 (`sppam-l4dc2022-final.tex`, eq. (17) `\label{eq:sgdm-spectral-rad}`): at
  `β = 9 / 10`, the text states that accelerated SGD requires `1 ≤ η λ ≤ 24 / 19` in the first
  branch, that the third branch is lower bounded by `2` for `η λ < 1 / 361`, and that combined
  convergence requires `1 / 361 ≤ η λ ≤ 24 / 19`. In fact,
  `sgdmQuadraticSpectralRadius η (9 / 10) lam < 1` holds on all of `(0, 1 / 361)`
  (`sgdmQuadraticSpectralRadius_lt_one_of_pos_lt`) and `[1, 19 / 14)`
  (`sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico_right`), as witnessed at `η λ = 1 / 722` and
  `η λ = 13 / 10` (`sgdmQuadraticSpectralRadius_unrepaired_counterexamples`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2111_06171

/-! ### Stochastic SPPAM recursion, measurability, and L² propagation -/

section SPPAMRecursion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Deterministic proximal point intermediate iterate
`x_{t+1}^+ = prox_{η f}(x_t + β (x_t - x_{t-1}))` appearing in the SPPAM decomposition. -/
def sppamDetStep (f : H → ℝ) (η β : ℝ) (xCurr xPrev : H) : H :=
  proxPoint f η (xCurr + β • (xCurr - xPrev))

/-- Defining formula for `sppamDetStep`. -/
theorem sppamDetStep_def (f : H → ℝ) (η β : ℝ) (xCurr xPrev : H) :
    sppamDetStep f η β xCurr xPrev = proxPoint f η (xCurr + β • (xCurr - xPrev)) := rfl

/-- Stochastic SPPAM state-space pair `(x_t, x_{t-1})` driven by noise process `ε`. -/
def sppamPair {Ω : Type*} (f : H → ℝ) (η β : ℝ) (ε : ℕ → Ω → H)
    (x₀ xNeg1 : Ω → H) : ℕ → Ω → H × H
  | 0 => fun ω ↦ (x₀ ω, xNeg1 ω)
  | t + 1 => fun ω ↦
      let p := sppamPair f η β ε x₀ xNeg1 t ω
      (sppamDetStep f η β p.1 p.2 - η • ε (t + 1) ω, p.1)

/-- Stochastic SPPAM primal iterate sequence `x_t`. -/
def sppamIter {Ω : Type*} (f : H → ℝ) (η β : ℝ) (ε : ℕ → Ω → H)
    (x₀ xNeg1 : Ω → H) (t : ℕ) (ω : Ω) : H :=
  (sppamPair f η β ε x₀ xNeg1 t ω).1

/-- Initial pair of `sppamPair`. -/
@[simp, grind =]
theorem sppamPair_zero {Ω : Type*} (f : H → ℝ) (η β : ℝ) (ε : ℕ → Ω → H)
    (x₀ xNeg1 : Ω → H) :
    sppamPair f η β ε x₀ xNeg1 0 = fun ω ↦ (x₀ ω, xNeg1 ω) := rfl

/-- Recursive step of `sppamPair`. -/
@[simp, grind =]
theorem sppamPair_succ {Ω : Type*} (f : H → ℝ) (η β : ℝ) (ε : ℕ → Ω → H)
    (x₀ xNeg1 : Ω → H) (t : ℕ) :
    sppamPair f η β ε x₀ xNeg1 (t + 1) = fun ω ↦
      (sppamDetStep f η β (sppamPair f η β ε x₀ xNeg1 t ω).1
          (sppamPair f η β ε x₀ xNeg1 t ω).2 - η • ε (t + 1) ω,
        (sppamPair f η β ε x₀ xNeg1 t ω).1) := rfl

/-- Initial iterate `x_0` of `sppamIter`. -/
@[simp, grind =]
theorem sppamIter_zero {Ω : Type*} (f : H → ℝ) (η β : ℝ) (ε : ℕ → Ω → H)
    (x₀ xNeg1 : Ω → H) :
    sppamIter f η β ε x₀ xNeg1 0 = x₀ := rfl

/-- First iterate `x_1` of `sppamIter`. -/
@[simp, grind =]
theorem sppamIter_one {Ω : Type*} (f : H → ℝ) (η β : ℝ) (ε : ℕ → Ω → H)
    (x₀ xNeg1 : Ω → H) :
    sppamIter f η β ε x₀ xNeg1 1 = fun ω ↦
      sppamDetStep f η β (x₀ ω) (xNeg1 ω) - η • ε 1 ω := rfl

/-- Second component of `sppamPair` at `t + 1` equals `sppamIter` at `t`. -/
theorem sppamPair_snd_succ {Ω : Type*} (f : H → ℝ) (η β : ℝ) (ε : ℕ → Ω → H)
    (x₀ xNeg1 : Ω → H) (t : ℕ) :
    (fun ω ↦ (sppamPair f η β ε x₀ xNeg1 (t + 1) ω).2) =
      sppamIter f η β ε x₀ xNeg1 t := rfl

/-- Two-step recursion `x_{t+2}` for `sppamIter`. -/
theorem sppamIter_add_two {Ω : Type*} (f : H → ℝ) (η β : ℝ) (ε : ℕ → Ω → H)
    (x₀ xNeg1 : Ω → H) (t : ℕ) (ω : Ω) :
    sppamIter f η β ε x₀ xNeg1 (t + 2) ω =
      sppamDetStep f η β (sppamIter f η β ε x₀ xNeg1 (t + 1) ω)
        (sppamIter f η β ε x₀ xNeg1 t ω) - η • ε (t + 2) ω := rfl

private lemma stronglyMeasurable_sppamDetStep [CompleteSpace H]
    {Ω : Type*} {m : MeasurableSpace Ω} {f : H → ℝ} {μ η β : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {u v : Ω → H} (hu : StronglyMeasurable[m] u) (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ sppamDetStep f η β (u ω) (v ω)) := by
  have hcont : Continuous (proxPoint f η) := continuous_proxPoint hμ hη hf hd
  exact hcont.comp_stronglyMeasurable (hu.add ((hu.sub hv).const_smul β))

private lemma stronglyMeasurable_sppamPair [CompleteSpace H]
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0)
    {f : H → ℝ} {μ η β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {ε : ℕ → Ω → H} {x₀ xNeg1 : Ω → H}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hxNeg1 : StronglyMeasurable[ℱ 0] xNeg1)
    (hε : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε (t + 1))) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ (sppamPair f η β ε x₀ xNeg1 t ω).1) ∧
      StronglyMeasurable[ℱ t] (fun ω ↦ (sppamPair f η β ε x₀ xNeg1 t ω).2) := by
  induction t with
  | zero => exact ⟨hx₀, hxNeg1⟩
  | succ t ih =>
    have hdet : StronglyMeasurable[ℱ t] (fun ω ↦
        sppamDetStep f η β (sppamPair f η β ε x₀ xNeg1 t ω).1
          (sppamPair f η β ε x₀ xNeg1 t ω).2) :=
      stronglyMeasurable_sppamDetStep hμ hη hf hd ih.1 ih.2
    have hle : ℱ t ≤ ℱ (t + 1) := ℱ.mono (Nat.le_succ t)
    exact ⟨(hdet.mono hle).sub ((hε t).const_smul η), ih.1.mono hle⟩

private lemma memLp_sppamDetStep_sub [CompleteSpace H]
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    {f : H → ℝ} {μ η β : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {u v : Ω → H} (hu_meas : AEStronglyMeasurable u P) (hv_meas : AEStronglyMeasurable v P)
    (hu_lp : MemLp (fun ω ↦ u ω - xStar) 2 P) (hv_lp : MemLp (fun ω ↦ v ω - xStar) 2 P) :
    MemLp (fun ω ↦ sppamDetStep f η β (u ω) (v ω) - xStar) 2 P := by
  set a : ℝ := 4 / (1 + η * μ) ^ 2
  set b : ℝ := 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))
  have ha : 0 ≤ a := by positivity
  have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hb : 0 ≤ b := by positivity
  have hcont : Continuous (proxPoint f η) := continuous_proxPoint hμ hη hf hd
  have hmeas : AEStronglyMeasurable (fun ω ↦ sppamDetStep f η β (u ω) (v ω) - xStar) P :=
    (hcont.comp_aestronglyMeasurable
      (hu_meas.add ((hu_meas.sub hv_meas).const_smul β))).sub aestronglyMeasurable_const
  have hdom : MemLp (fun ω ↦
      Real.sqrt a * ‖u ω - xStar‖ + Real.sqrt b * ‖v ω - xStar‖) 2 P :=
    (hu_lp.norm.const_mul (Real.sqrt a)).add (hv_lp.norm.const_mul (Real.sqrt b))
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hsq := norm_ppamDetStep_sub_sq_le hμ hη hβ hf hd hxStar (u ω) (v ω)
  rw [← sppamDetStep_def] at hsq
  have hcross : 0 ≤ 2 * (Real.sqrt a * ‖u ω - xStar‖) * (Real.sqrt b * ‖v ω - xStar‖) := by
    positivity
  have hsq2 : ‖sppamDetStep f η β (u ω) (v ω) - xStar‖ ^ 2 ≤
      (Real.sqrt a * ‖u ω - xStar‖ + Real.sqrt b * ‖v ω - xStar‖) ^ 2 := by
    calc ‖sppamDetStep f η β (u ω) (v ω) - xStar‖ ^ 2
        ≤ a * ‖u ω - xStar‖ ^ 2 + b * ‖v ω - xStar‖ ^ 2 := hsq
      _ = (Real.sqrt a * ‖u ω - xStar‖) ^ 2 + (Real.sqrt b * ‖v ω - xStar‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
      _ ≤ (Real.sqrt a * ‖u ω - xStar‖ + Real.sqrt b * ‖v ω - xStar‖) ^ 2 := by linarith
  exact le_of_sq_le_sq hsq2 (by positivity)

private lemma memLp_sppamPair_sub [CompleteSpace H]
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0) (P : Measure Ω)
    {f : H → ℝ} {μ η β : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {ε : ℕ → Ω → H} {x₀ xNeg1 : Ω → H}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hxNeg1_meas : StronglyMeasurable[ℱ 0] xNeg1)
    (hx₀_lp : MemLp (fun ω ↦ x₀ ω - xStar) 2 P)
    (hxNeg1_lp : MemLp (fun ω ↦ xNeg1 ω - xStar) 2 P)
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε (t + 1)))
    (hε_lp : ∀ t, MemLp (ε (t + 1)) 2 P) (t : ℕ) :
    MemLp (fun ω ↦ (sppamPair f η β ε x₀ xNeg1 t ω).1 - xStar) 2 P ∧
      MemLp (fun ω ↦ (sppamPair f η β ε x₀ xNeg1 t ω).2 - xStar) 2 P := by
  induction t with
  | zero => exact ⟨hx₀_lp, hxNeg1_lp⟩
  | succ t ih =>
    have hsm := stronglyMeasurable_sppamPair ℱ (β := β) hμ hη hf hd hx₀_meas hxNeg1_meas hε_meas t
    have h1 : AEStronglyMeasurable (fun ω ↦ (sppamPair f η β ε x₀ xNeg1 t ω).1) P :=
      (hsm.1.mono (ℱ.le t)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω ↦ (sppamPair f η β ε x₀ xNeg1 t ω).2) P :=
      (hsm.2.mono (ℱ.le t)).aestronglyMeasurable
    have hdet := memLp_sppamDetStep_sub hμ hη hβ hf hd hxStar h1 h2 ih.1 ih.2
    have hsub : (fun ω ↦ (sppamPair f η β ε x₀ xNeg1 (t + 1) ω).1 - xStar) =
        (fun ω ↦ sppamDetStep f η β (sppamPair f η β ε x₀ xNeg1 t ω).1
          (sppamPair f η β ε x₀ xNeg1 t ω).2 - xStar) -
          (fun ω ↦ η • ε (t + 1) ω) := by
      ext ω
      exact sub_right_comm _ _ _
    rw [hsub]
    exact ⟨hdet.sub ((hε_lp t).const_smul η), ih.1⟩

end SPPAMRecursion

/-! ### Martingale-difference orthogonality and one-step bound (Theorem 1) -/

section OneStepBound

private lemma integrable_inner_of_memLp
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Ω → H} (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ ⟪Y ω, Z ω⟫_ℝ) P := by
  have hint : Integrable (fun ω ↦ ⟪(hY.toLp Y) ω, (hZ.toLp Z) ω⟫_ℝ) P :=
    L2.integrable_inner (hY.toLp Y) (hZ.toLp Z)
  refine hint.congr ?_
  filter_upwards [hY.coeFn_toLp, hZ.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

private lemma integrable_norm_sq_of_memLp
    {Ω H : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : Ω → H} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := by
  simpa [real_inner_self_eq_norm_sq] using integrable_inner_of_memLp hY hY

private lemma integral_inner_eq_zero_of_condExp_eq_zero
    {Ω H : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {Y Z : Ω → H} (hY_meas : StronglyMeasurable[m] Y)
    (hY_lp : MemLp Y 2 P) (hZ_lp : MemLp Z 2 P)
    (hZ_ce : P[Z | m] =ᵐ[P] 0) :
    ∫ ω, ⟪Y ω, Z ω⟫_ℝ ∂P = 0 := by
  have hint : Integrable (fun ω ↦ ⟪Y ω, Z ω⟫_ℝ) P := integrable_inner_of_memLp hY_lp hZ_lp
  have hZ_int : Integrable Z P := hZ_lp.integrable one_le_two
  have hce : P[fun ω ↦ ⟪Y ω, Z ω⟫_ℝ | m] =ᵐ[P] fun ω ↦ ⟪Y ω, (P[Z | m]) ω⟫_ℝ := by
    simpa [innerSL_apply_apply ℝ] using
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
        hY_meas hint hZ_int
  have hce0 : P[fun ω ↦ ⟪Y ω, Z ω⟫_ℝ | m] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hce, hZ_ce] with ω h1 h2
    simp [h1, h2]
  rw [← integral_condExp hm, integral_congr_ae hce0, integral_zero]

private lemma integral_norm_sq_le_of_condExp_le
    {Ω H : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup H]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {σ : ℝ}
    {Z : Ω → H} (hZ_var : P[fun ω ↦ ‖Z ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
  rw [← integral_condExp hm]
  calc ∫ ω, (P[fun ω ↦ ‖Z ω‖ ^ 2 | m]) ω ∂P
      ≤ ∫ _ : Ω, σ ^ 2 ∂P :=
        integral_mono_ae integrable_condExp (integrable_const _) hZ_var
    _ = σ ^ 2 := by simp

/-- One-step expected squared error recursion for SPPAM: for `μ`-strongly convex differentiable `f`,
`0 < η`, `β ∈ [0, 1)`, and martingale-difference noise `ε_{t+1}` with conditional second moment
bounded a.e. by `σ²`, the expected squared error satisfies
`𝔼[‖x_{t+1} - x⋆‖²] ≤ (4 / (1 + η μ)²) 𝔼[‖x_t - x⋆‖²] +`
`(4 β² / ((1 + η μ)² (4 - (1 + β)²))) 𝔼[‖x_{t-1} - x⋆‖²] + η² σ²`. -/
theorem sppamIter_onestep_bound
    {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ℱ : Filtration ℕ m0) {f : H → ℝ} {μ η β σ : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {ε : ℕ → Ω → H} {x₀ xNeg1 : Ω → H}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hxNeg1_meas : StronglyMeasurable[ℱ 0] xNeg1)
    (hx₀_lp : MemLp (fun ω ↦ x₀ ω - xStar) 2 P)
    (hxNeg1_lp : MemLp (fun ω ↦ xNeg1 ω - xStar) 2 P)
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε (t + 1)))
    (hε_lp : ∀ t, MemLp (ε (t + 1)) 2 P)
    (hε_mean : ∀ t, P[ε (t + 1) | ℱ t] =ᵐ[P] 0)
    (hε_var : ∀ t, P[fun ω ↦ ‖ε (t + 1) ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (t : ℕ) :
    ∫ ω, ‖sppamIter f η β ε x₀ xNeg1 (t + 1) ω - xStar‖ ^ 2 ∂P ≤
      (4 / (1 + η * μ) ^ 2) * ∫ ω, ‖sppamIter f η β ε x₀ xNeg1 t ω - xStar‖ ^ 2 ∂P +
      (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) *
        ∫ ω, ‖(sppamPair f η β ε x₀ xNeg1 t ω).2 - xStar‖ ^ 2 ∂P +
      η ^ 2 * σ ^ 2 := by
  let x1 : Ω → H := fun ω ↦ (sppamPair f η β ε x₀ xNeg1 t ω).1
  let x2 : Ω → H := fun ω ↦ (sppamPair f η β ε x₀ xNeg1 t ω).2
  let xPlus : Ω → H := fun ω ↦ sppamDetStep f η β (x1 ω) (x2 ω)
  have hsm := stronglyMeasurable_sppamPair ℱ (β := β) hμ hη hf hd hx₀_meas hxNeg1_meas hε_meas t
  have hlp := memLp_sppamPair_sub ℱ P hμ hη hβ hf hd hxStar hx₀_meas hxNeg1_meas
    hx₀_lp hxNeg1_lp hε_meas hε_lp t
  have hxPlus_meas : StronglyMeasurable[ℱ t] (fun ω ↦ xPlus ω - xStar) :=
    (stronglyMeasurable_sppamDetStep hμ hη hf hd hsm.1 hsm.2).sub stronglyMeasurable_const
  have hxPlus_lp : MemLp (fun ω ↦ xPlus ω - xStar) 2 P :=
    memLp_sppamDetStep_sub hμ hη hβ hf hd hxStar
      (hsm.1.mono (ℱ.le t)).aestronglyMeasurable
      (hsm.2.mono (ℱ.le t)).aestronglyMeasurable hlp.1 hlp.2
  have hcross : ∫ ω, ⟪xPlus ω - xStar, ε (t + 1) ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp_eq_zero P (ℱ.le t) hxPlus_meas hxPlus_lp (hε_lp t)
      (hε_mean t)
  have hexpand : (fun ω ↦ ‖sppamIter f η β ε x₀ xNeg1 (t + 1) ω - xStar‖ ^ 2) =
      (fun ω ↦ ‖xPlus ω - xStar‖ ^ 2 - 2 * η * ⟪xPlus ω - xStar, ε (t + 1) ω⟫_ℝ +
        η ^ 2 * ‖ε (t + 1) ω‖ ^ 2) := by
    ext ω
    have hsub : sppamIter f η β ε x₀ xNeg1 (t + 1) ω - xStar =
        (xPlus ω - xStar) - η • ε (t + 1) ω := by
      simp only [sppamIter, sppamPair_succ, xPlus, x1, x2]
      abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, real_inner_smul_right]
    ring
  have hint_plus : Integrable (fun ω ↦ ‖xPlus ω - xStar‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hxPlus_lp
  have hint_in : Integrable (fun ω ↦ 2 * η * ⟪xPlus ω - xStar, ε (t + 1) ω⟫_ℝ) P :=
    (integrable_inner_of_memLp hxPlus_lp (hε_lp t)).const_mul (2 * η)
  have hint_eps : Integrable (fun ω ↦ η ^ 2 * ‖ε (t + 1) ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp (hε_lp t)).const_mul (η ^ 2)
  have hint_sub : Integrable (fun ω ↦
      ‖xPlus ω - xStar‖ ^ 2 - 2 * η * ⟪xPlus ω - xStar, ε (t + 1) ω⟫_ℝ) P :=
    hint_plus.sub hint_in
  have hsplit : ∫ ω, ‖sppamIter f η β ε x₀ xNeg1 (t + 1) ω - xStar‖ ^ 2 ∂P =
      ∫ ω, ‖xPlus ω - xStar‖ ^ 2 ∂P + η ^ 2 * ∫ ω, ‖ε (t + 1) ω‖ ^ 2 ∂P := by
    rw [hexpand, integral_add hint_sub hint_eps, integral_sub hint_plus hint_in,
      integral_const_mul, integral_const_mul, hcross, mul_zero, sub_zero]
  have hdet_pt : ∀ ω, ‖xPlus ω - xStar‖ ^ 2 ≤
      (4 / (1 + η * μ) ^ 2) * ‖x1 ω - xStar‖ ^ 2 +
      (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) * ‖x2 ω - xStar‖ ^ 2 := fun ω ↦
    norm_ppamDetStep_sub_sq_le hμ hη hβ hf hd hxStar (x1 ω) (x2 ω)
  have hint_x1 : Integrable (fun ω ↦ ‖x1 ω - xStar‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hlp.1
  have hint_x2 : Integrable (fun ω ↦ ‖x2 ω - xStar‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hlp.2
  have hdet_int : ∫ ω, ‖xPlus ω - xStar‖ ^ 2 ∂P ≤
      (4 / (1 + η * μ) ^ 2) * ∫ ω, ‖x1 ω - xStar‖ ^ 2 ∂P +
      (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) *
        ∫ ω, ‖x2 ω - xStar‖ ^ 2 ∂P := by
    have hrhs_int : Integrable (fun ω ↦
        (4 / (1 + η * μ) ^ 2) * ‖x1 ω - xStar‖ ^ 2 +
        (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) * ‖x2 ω - xStar‖ ^ 2) P :=
      (hint_x1.const_mul _).add (hint_x2.const_mul _)
    calc ∫ ω, ‖xPlus ω - xStar‖ ^ 2 ∂P
        ≤ ∫ ω, ((4 / (1 + η * μ) ^ 2) * ‖x1 ω - xStar‖ ^ 2 +
            (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) *
              ‖x2 ω - xStar‖ ^ 2) ∂P :=
          integral_mono hint_plus hrhs_int hdet_pt
      _ = (4 / (1 + η * μ) ^ 2) * ∫ ω, ‖x1 ω - xStar‖ ^ 2 ∂P +
          (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) *
            ∫ ω, ‖x2 ω - xStar‖ ^ 2 ∂P := by
          rw [integral_add (hint_x1.const_mul _) (hint_x2.const_mul _),
            integral_const_mul, integral_const_mul]
  have hvar_int : ∫ ω, ‖ε (t + 1) ω‖ ^ 2 ∂P ≤ σ ^ 2 :=
    integral_norm_sq_le_of_condExp_le P (ℱ.le t) (hε_var t)
  have heta_var : η ^ 2 * ∫ ω, ‖ε (t + 1) ω‖ ^ 2 ∂P ≤ η ^ 2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_left hvar_int (sq_nonneg η)
  have hdet_int' : ∫ ω, ‖xPlus ω - xStar‖ ^ 2 ∂P ≤
      (4 / (1 + η * μ) ^ 2) * ∫ ω, ‖sppamIter f η β ε x₀ xNeg1 t ω - xStar‖ ^ 2 ∂P +
      (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) *
        ∫ ω, ‖(sppamPair f η β ε x₀ xNeg1 t ω).2 - xStar‖ ^ 2 ∂P := hdet_int
  linarith

end OneStepBound

/-! ### Linear convergence to a neighborhood (Theorem 2) -/

section LinearConvergence

private lemma sppamMaxEigenvalue_add_minEigenvalue (η μ β : ℝ) :
    sppamMaxEigenvalue η μ β + sppamMinEigenvalue η μ β = 4 / (1 + η * μ) ^ 2 := by
  rw [sppamMaxEigenvalue_def, sppamMinEigenvalue_def]; ring

private lemma sppamMaxEigenvalue_mul_minEigenvalue {η μ β : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    sppamMaxEigenvalue η μ β * sppamMinEigenvalue η μ β =
      -(4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) := by
  rw [sppamMaxEigenvalue_def, sppamMinEigenvalue_def]
  have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hrad : 0 ≤ 4 / (1 + η * μ) ^ 4 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) := by
    positivity
  calc (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) * (2 / (1 + η * μ) ^ 2 - sppamTau η μ β)
      = (2 / (1 + η * μ) ^ 2) ^ 2 - sppamTau η μ β ^ 2 := by ring
    _ = 4 / (1 + η * μ) ^ 4 -
          (4 / (1 + η * μ) ^ 4 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) := by
        rw [sppamTau_def, Real.sq_sqrt hrad, div_pow, ← pow_mul]; norm_num
    _ = -(4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) := by ring

/-- Equivalence between `sppamTheta η μ β < 1` and `sppamMaxEigenvalue η μ β < 1`
for `0 < μ`, `0 < η`, and `β ∈ [0, 1)`. -/
theorem sppamTheta_lt_one_iff_maxEigenvalue_lt_one {η μ β : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    sppamTheta η μ β < 1 ↔ sppamMaxEigenvalue η μ β < 1 := by
  have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hrad : 0 ≤ 4 / (1 + η * μ) ^ 4 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) := by
    positivity
  have hm_le : 2 / (1 + η * μ) ^ 2 ≤ sppamTau η μ β := by
    refine Real.le_sqrt_of_sq_le ?_
    have hpow : (2 / (1 + η * μ) ^ 2) ^ 2 = 4 / (1 + η * μ) ^ 4 := by
      rw [div_pow, ← pow_mul]; norm_num
    rw [hpow, le_add_iff_nonneg_right]
    positivity
  have hσ2_nonpos : sppamMinEigenvalue η μ β ≤ 0 := by
    rw [sppamMinEigenvalue_def]; linarith
  have h1σ2_pos : 0 < 1 - sppamMinEigenvalue η μ β := by linarith
  have hprod : (1 - sppamMaxEigenvalue η μ β) * (1 - sppamMinEigenvalue η μ β) =
      1 - sppamTheta η μ β := by
    have hadd := sppamMaxEigenvalue_add_minEigenvalue η μ β
    have hmul := sppamMaxEigenvalue_mul_minEigenvalue (η := η) (μ := μ) hβ
    rw [sppamTheta_def]
    linear_combination -hadd + hmul
  constructor
  · intro hθ
    have hpos : 0 < (1 - sppamMaxEigenvalue η μ β) * (1 - sppamMinEigenvalue η μ β) := by
      linarith
    have h1σ1 : 0 < 1 - sppamMaxEigenvalue η μ β := (mul_pos_iff_of_pos_right h1σ2_pos).1 hpos
    linarith
  · intro hσ1
    have h1σ1 : 0 < 1 - sppamMaxEigenvalue η μ β := by linarith
    have hpos : 0 < (1 - sppamMaxEigenvalue η μ β) * (1 - sppamMinEigenvalue η μ β) :=
      mul_pos h1σ1 h1σ2_pos
    linarith

private lemma sppamMatrix_nonneg {η μ β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (i j : Fin 2) :
    0 ≤ sppamMatrix η μ β i j := by
  have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  fin_cases i <;> fin_cases j <;> dsimp <;> positivity

private lemma sppamMatrix_sq {η μ β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    sppamMatrix η μ β * sppamMatrix η μ β =
      (sppamMaxEigenvalue η μ β + sppamMinEigenvalue η μ β) • sppamMatrix η μ β +
        (-(sppamMaxEigenvalue η μ β * sppamMinEigenvalue η μ β)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [sppamMaxEigenvalue_add_minEigenvalue, sppamMaxEigenvalue_mul_minEigenvalue hβ, neg_neg]
  refine Matrix.ext ?_
  rw [Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      sppamMatrix_zero_zero, sppamMatrix_zero_one, sppamMatrix_one_zero, sppamMatrix_one_one] <;>
    ring

private def sppamCoeffU (η μ β : ℝ) (T : ℕ) : ℝ :=
  (sppamMaxEigenvalue η μ β ^ T - sppamMinEigenvalue η μ β ^ T) /
    (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)

private def sppamCoeffV (η μ β : ℝ) (T : ℕ) : ℝ :=
  -(sppamMaxEigenvalue η μ β * sppamMinEigenvalue η μ β) *
    ((sppamMaxEigenvalue η μ β ^ (T - 1) - sppamMinEigenvalue η μ β ^ (T - 1)) /
      (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β))

private lemma sppamMatrix_pow_eq {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    ∀ T : ℕ, 1 ≤ T →
      sppamMatrix η μ β ^ T =
        sppamCoeffU η μ β T • sppamMatrix η μ β +
          sppamCoeffV η μ β T • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hτ_pos : 0 < sppamTau η μ β := by
    have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
    have hm_pos : 0 < 2 / (1 + η * μ) ^ 2 := by positivity
    refine hm_pos.trans_le (Real.le_sqrt_of_sq_le ?_)
    have hpow : (2 / (1 + η * μ) ^ 2) ^ 2 = 4 / (1 + η * μ) ^ 4 := by
      rw [div_pow, ← pow_mul]; norm_num
    rw [hpow, le_add_iff_nonneg_right]
    positivity
  have hdiff_ne : sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β ≠ 0 := by
    rw [sppamMaxEigenvalue_def, sppamMinEigenvalue_def]; linarith
  intro T hT
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  clear hT
  induction k with
  | zero =>
    simp only [pow_one, sppamCoeffU, sppamCoeffV, Nat.sub_self, pow_zero, sub_self,
      zero_div, mul_zero, zero_smul, add_zero, div_self hdiff_ne, one_smul]
  | succ k ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, sppamMatrix_sq hβ,
      smul_add, smul_smul, smul_smul]
    have hu : sppamCoeffU η μ β (k + 1) * (sppamMaxEigenvalue η μ β + sppamMinEigenvalue η μ β) +
        sppamCoeffV η μ β (k + 1) = sppamCoeffU η μ β (k + 2) := by
      simp only [sppamCoeffU, sppamCoeffV, Nat.add_sub_cancel]
      field_simp [hdiff_ne]
      ring
    have hv : sppamCoeffU η μ β (k + 1) *
        -(sppamMaxEigenvalue η μ β * sppamMinEigenvalue η μ β) =
        sppamCoeffV η μ β (k + 2) := by
      simp only [sppamCoeffU, sppamCoeffV]
      rw [show k + 2 - 1 = k + 1 by omega]
      ring
    rw [add_right_comm, ← add_smul, hu, hv]

private lemma abs_sppamCoeffU_le {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (T : ℕ) :
    |sppamCoeffU η μ β T| ≤
      2 * sppamMaxEigenvalue η μ β ^ T /
        (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β) := by
  have hlt : |sppamMinEigenvalue η μ β| < sppamMaxEigenvalue η μ β :=
    abs_sppamMinEigenvalue_lt_maxEigenvalue hμ hη hβ
  set σ₁ := sppamMaxEigenvalue η μ β
  set σ₂ := sppamMinEigenvalue η μ β
  have hdiff_pos : 0 < σ₁ - σ₂ := by linarith [le_abs_self σ₂, hlt]
  have habs : |σ₂| ≤ σ₁ := hlt.le
  have hσ1_nn : 0 ≤ σ₁ := (abs_nonneg σ₂).trans habs
  rw [sppamCoeffU, abs_div, abs_of_pos hdiff_pos]
  refine div_le_div_of_nonneg_right ?_ hdiff_pos.le
  calc |σ₁ ^ T - σ₂ ^ T|
      ≤ |σ₁ ^ T| + |σ₂ ^ T| := abs_sub _ _
    _ = σ₁ ^ T + |σ₂| ^ T := by rw [abs_of_nonneg (pow_nonneg hσ1_nn T), abs_pow]
    _ ≤ σ₁ ^ T + σ₁ ^ T := by gcongr
    _ = 2 * σ₁ ^ T := by ring

private lemma abs_sppamCoeffV_le {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hθ : sppamTheta η μ β < 1) (T : ℕ) :
    |sppamCoeffV η μ β T| ≤
      2 * sppamMaxEigenvalue η μ β ^ T /
        (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β) := by
  have hlt : |sppamMinEigenvalue η μ β| < sppamMaxEigenvalue η μ β :=
    abs_sppamMinEigenvalue_lt_maxEigenvalue hμ hη hβ
  set σ₁ := sppamMaxEigenvalue η μ β
  set σ₂ := sppamMinEigenvalue η μ β
  have habs : |σ₂| ≤ σ₁ := hlt.le
  have hσ1_nn : 0 ≤ σ₁ := (abs_nonneg σ₂).trans habs
  have hσ1_lt : σ₁ < 1 := (sppamTheta_lt_one_iff_maxEigenvalue_lt_one hμ hη hβ).1 hθ
  have habs_le_one : |σ₂| ≤ 1 := habs.trans hσ1_lt.le
  have hdiff_pos : 0 < σ₁ - σ₂ := by linarith [le_abs_self σ₂, hlt]
  rcases T with _ | k
  · simp only [sppamCoeffV, Nat.zero_sub, pow_zero, sub_self, zero_div, mul_zero, abs_zero]
    positivity
  · simp only [sppamCoeffV, Nat.add_sub_cancel, abs_mul, abs_neg, abs_div]
    rw [abs_of_pos hdiff_pos, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hdiff_pos.le
    rw [abs_of_nonneg hσ1_nn]
    calc σ₁ * |σ₂| * |σ₁ ^ k - σ₂ ^ k|
        ≤ σ₁ * |σ₂| * (|σ₁ ^ k| + |σ₂ ^ k|) := by gcongr; exact abs_sub _ _
      _ = |σ₂| * σ₁ ^ (k + 1) + σ₁ * |σ₂| ^ (k + 1) := by
          rw [abs_of_nonneg (pow_nonneg hσ1_nn k), abs_pow]; ring
      _ ≤ 1 * σ₁ ^ (k + 1) + 1 * σ₁ ^ (k + 1) := by
          have hpow1 : |σ₂| * σ₁ ^ (k + 1) ≤ 1 * σ₁ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right habs_le_one (pow_nonneg hσ1_nn _)
          have hpow2 : σ₁ * |σ₂| ^ (k + 1) ≤ 1 * σ₁ ^ (k + 1) :=
            mul_le_mul hσ1_lt.le (pow_le_pow_left₀ (abs_nonneg _) habs _)
              (pow_nonneg (abs_nonneg _) _) zero_le_one
          linarith
      _ = 2 * σ₁ ^ (k + 1) := by ring

private lemma sppamMatrix_pow_entry_le {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hθ : sppamTheta η μ β < 1) {T : ℕ} (hT : 1 ≤ T)
    (i j : Fin 2) :
    (sppamMatrix η μ β ^ T) i j ≤
      (2 * sppamMaxEigenvalue η μ β ^ T /
        (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)) *
        (sppamMatrix η μ β + 1) i j ∧
    -(sppamMatrix η μ β ^ T) i j ≤
      (2 * sppamMaxEigenvalue η μ β ^ T /
        (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)) *
        (sppamMatrix η μ β + 1) i j := by
  set K := 2 * sppamMaxEigenvalue η μ β ^ T /
    (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)
  have hu := abs_le.1 (abs_sppamCoeffU_le hμ hη hβ T)
  have hv := abs_le.1 (abs_sppamCoeffV_le hμ hη hβ hθ T)
  have hA : 0 ≤ sppamMatrix η μ β i j := sppamMatrix_nonneg hβ i j
  have hI : 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    fin_cases i <;> fin_cases j <;> simp
  rw [sppamMatrix_pow_eq hμ hη hβ T hT]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

private def sppamInvOneSub (η μ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - sppamTheta η μ β)⁻¹ • Matrix.of ![![1, 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))],
    ![1, 1 - 4 / (1 + η * μ) ^ 2]]

private lemma sppamInvOneSub_nonneg {η μ β : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hθ : sppamTheta η μ β < 1) (i j : Fin 2) :
    0 ≤ sppamInvOneSub η μ β i j := by
  have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  have h1θ : 0 < 1 - sppamTheta η μ β := sub_pos.2 hθ
  have h1a : 0 < 1 - 4 / (1 + η * μ) ^ 2 := by
    have hb : 0 ≤ 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) := by positivity
    rw [sppamTheta_def] at hθ
    linarith
  fin_cases i <;> fin_cases j <;> dsimp [sppamInvOneSub] <;> positivity

private lemma sppamInvOneSub_zero_zero (η μ β : ℝ) :
    sppamInvOneSub η μ β 0 0 = (1 - sppamTheta η μ β)⁻¹ := by
  simp [sppamInvOneSub]

private lemma sppamInvOneSub_zero_one (η μ β : ℝ) :
    sppamInvOneSub η μ β 0 1 =
      (1 - sppamTheta η μ β)⁻¹ * (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) := by
  simp [sppamInvOneSub]

private lemma sppamInvOneSub_one_zero (η μ β : ℝ) :
    sppamInvOneSub η μ β 1 0 = (1 - sppamTheta η μ β)⁻¹ := by
  simp [sppamInvOneSub]

private lemma sppamInvOneSub_one_one (η μ β : ℝ) :
    sppamInvOneSub η μ β 1 1 = (1 - sppamTheta η μ β)⁻¹ * (1 - 4 / (1 + η * μ) ^ 2) := by
  simp [sppamInvOneSub]

private lemma sppamInvOneSub_mul_one_sub {η μ β : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hθ : sppamTheta η μ β < 1) :
    sppamInvOneSub η μ β * (1 - sppamMatrix η μ β) = 1 := by
  have h4β : (4 - (1 + β) ^ 2 : ℝ) ≠ 0 := by nlinarith [hβ.1, hβ.2]
  have h1θ : 1 - sppamTheta η μ β ≠ 0 := (sub_pos.2 hθ).ne'
  ext i j
  fin_cases i <;> fin_cases j
  · change (sppamInvOneSub η μ β * (1 - sppamMatrix η μ β)) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      sppamInvOneSub_zero_zero, sppamInvOneSub_zero_one,
      sppamMatrix_zero_zero, sppamMatrix_one_zero]
    have hid : (1 - sppamTheta η μ β)⁻¹ * (1 - 4 / (1 + η * μ) ^ 2) +
        (1 - sppamTheta η μ β)⁻¹ * (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) *
          (0 - 1) = (1 - sppamTheta η μ β)⁻¹ * (1 - sppamTheta η μ β) := by
      rw [sppamTheta_def]
      ring
    rw [hid, inv_mul_cancel₀ h1θ]
  · change (sppamInvOneSub η μ β * (1 - sppamMatrix η μ β)) 0 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      sppamInvOneSub_zero_zero, sppamInvOneSub_zero_one,
      sppamMatrix_zero_one, sppamMatrix_one_one]
    ring
  · change (sppamInvOneSub η μ β * (1 - sppamMatrix η μ β)) 1 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      sppamInvOneSub_one_zero, sppamInvOneSub_one_one,
      sppamMatrix_zero_zero, sppamMatrix_one_zero]
    ring
  · change (sppamInvOneSub η μ β * (1 - sppamMatrix η μ β)) 1 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      sppamInvOneSub_one_zero, sppamInvOneSub_one_one,
      sppamMatrix_zero_one, sppamMatrix_one_one]
    have hid : (1 - sppamTheta η μ β)⁻¹ *
          (0 - 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) +
        (1 - sppamTheta η μ β)⁻¹ * (1 - 4 / (1 + η * μ) ^ 2) * (1 - 0) =
        (1 - sppamTheta η μ β)⁻¹ * (1 - sppamTheta η μ β) := by
      rw [sppamTheta_def]
      ring
    rw [hid, inv_mul_cancel₀ h1θ]

private lemma one_sub_mul_sum_range {R : Type*} [Ring R] (M : R) (T : ℕ) :
    (1 - M) * ∑ i ∈ Finset.range T, M ^ i = 1 - M ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

private lemma sppamMatrix_sum_range_entry_le {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hθ : sppamTheta η μ β < 1) {T : ℕ} (hT : 1 ≤ T)
    (i j : Fin 2) :
    (∑ k ∈ Finset.range T, sppamMatrix η μ β ^ k) i j ≤
      ((2 * sppamMaxEigenvalue η μ β ^ T /
        (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)) •
          (sppamInvOneSub η μ β * (sppamMatrix η μ β + 1)) +
        sppamInvOneSub η μ β) i j := by
  set A := sppamMatrix η μ β
  set B := sppamInvOneSub η μ β
  set S := ∑ k ∈ Finset.range T, A ^ k
  set K := 2 * sppamMaxEigenvalue η μ β ^ T /
    (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)
  have hS : S = B - B * A ^ T := by
    calc S = (B * (1 - A)) * S := by rw [sppamInvOneSub_mul_one_sub hβ hθ, one_mul]
      _ = B * ((1 - A) * S) := Matrix.mul_assoc _ _ _
      _ = B * (1 - A ^ T) := by rw [one_sub_mul_sum_range A T]
      _ = B - B * A ^ T := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hS]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  have hB0 : 0 ≤ B i 0 := sppamInvOneSub_nonneg hβ hθ i 0
  have hB1 : 0 ≤ B i 1 := sppamInvOneSub_nonneg hβ hθ i 1
  have h0 : B i 0 * -(A ^ T) 0 j ≤ B i 0 * (K * (A 0 j + (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j)) :=
    mul_le_mul_of_nonneg_left (sppamMatrix_pow_entry_le hμ hη hβ hθ hT 0 j).2 hB0
  have h1 : B i 1 * -(A ^ T) 1 j ≤ B i 1 * (K * (A 1 j + (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j)) :=
    mul_le_mul_of_nonneg_left (sppamMatrix_pow_entry_le hμ hη hβ hθ hT 1 j).2 hB1
  linarith

private lemma sppam_two_step_vector_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ℱ : Filtration ℕ m0) {f : H → ℝ} {μ η β σ : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {ε : ℕ → Ω → H} {x₀ : Ω → H}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp (fun ω ↦ x₀ ω - xStar) 2 P)
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε (t + 1)))
    (hε_lp : ∀ t, MemLp (ε (t + 1)) 2 P)
    (hε_mean : ∀ t, P[ε (t + 1) | ℱ t] =ᵐ[P] 0)
    (hε_var : ∀ t, P[fun ω ↦ ‖ε (t + 1) ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    let d : ℕ → ℝ := fun t ↦ ∫ ω, ‖sppamIter f η β ε x₀ x₀ t ω - xStar‖ ^ 2 ∂P
    let v : ℕ → Fin 2 → ℝ := fun t ↦ match t with
      | 0 => ![d 0, d 0]
      | t + 1 => ![d (t + 1), d t]
    ∀ T : ℕ, 1 ≤ T → ∀ i : Fin 2,
      v T i ≤ (sppamMatrix η μ β ^ T *ᵥ v 0 +
        (η ^ 2 * σ ^ 2) •
          ((∑ k ∈ Finset.range T, sppamMatrix η μ β ^ k) *ᵥ (![1, 0] : Fin 2 → ℝ))) i := by
  intro d v T hT
  have hstep : ∀ t : ℕ, ∀ i : Fin 2,
      v (t + 1) i ≤ (sppamMatrix η μ β *ᵥ v t + (η ^ 2 * σ ^ 2) • (![1, 0] : Fin 2 → ℝ)) i := by
    intro t i
    have hbnd := sppamIter_onestep_bound P ℱ hμ hη hβ hf hd hxStar hx₀_meas hx₀_meas
      hx₀_lp hx₀_lp hε_meas hε_lp hε_mean hε_var t
    rcases t with _ | t
    · fin_cases i
      · simpa [v, d, sppamIter, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hbnd
      · change d 0 ≤ (sppamMatrix η μ β *ᵥ v 0 + (η ^ 2 * σ ^ 2) • (![1, 0] : Fin 2 → ℝ)) 1
        simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sppamMatrix_one_zero,
          sppamMatrix_one_one]
    · fin_cases i
      · simpa [v, d, sppamIter, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hbnd
      · change d (t + 1) ≤
          (sppamMatrix η μ β *ᵥ v (t + 1) + (η ^ 2 * σ ^ 2) • (![1, 0] : Fin 2 → ℝ)) 1
        simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sppamMatrix_one_zero,
          sppamMatrix_one_one]
  induction T, hT using Nat.le_induction with
  | base =>
    intro i
    simpa using hstep 0 i
  | succ T hT ih =>
    intro i
    have hmul_mono : (sppamMatrix η μ β *ᵥ v T) i ≤
        (sppamMatrix η μ β *ᵥ (sppamMatrix η μ β ^ T *ᵥ v 0 +
          (η ^ 2 * σ ^ 2) •
            ((∑ k ∈ Finset.range T, sppamMatrix η μ β ^ k) *ᵥ (![1, 0] : Fin 2 → ℝ)))) i := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih 0) (sppamMatrix_nonneg hβ i 0))
        (mul_le_mul_of_nonneg_left (ih 1) (sppamMatrix_nonneg hβ i 1))
    have htot := (hstep T i).trans (add_le_add hmul_mono le_rfl)
    have hvec : sppamMatrix η μ β *ᵥ (sppamMatrix η μ β ^ T *ᵥ v 0 +
          (η ^ 2 * σ ^ 2) •
            ((∑ k ∈ Finset.range T, sppamMatrix η μ β ^ k) *ᵥ (![1, 0] : Fin 2 → ℝ))) +
          (η ^ 2 * σ ^ 2) • (![1, 0] : Fin 2 → ℝ) =
        sppamMatrix η μ β ^ (T + 1) *ᵥ v 0 +
          (η ^ 2 * σ ^ 2) •
            ((∑ k ∈ Finset.range (T + 1), sppamMatrix η μ β ^ k) *ᵥ
              (![1, 0] : Fin 2 → ℝ)) := by
      have hmul1 : sppamMatrix η μ β *ᵥ (sppamMatrix η μ β ^ T *ᵥ v 0) =
          (sppamMatrix η μ β * sppamMatrix η μ β ^ T) *ᵥ v 0 := by
        rw [Matrix.mulVec_mulVec]
      have hmul2 : sppamMatrix η μ β *ᵥ
          ((∑ k ∈ Finset.range T, sppamMatrix η μ β ^ k) *ᵥ (![1, 0] : Fin 2 → ℝ)) =
          (sppamMatrix η μ β * ∑ k ∈ Finset.range T, sppamMatrix η μ β ^ k) *ᵥ
            (![1, 0] : Fin 2 → ℝ) := by
        rw [Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hmul1, ← pow_succ', hmul2, add_assoc]
      congr 1
      have hsum : (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          sppamMatrix η μ β * ∑ k ∈ Finset.range T, sppamMatrix η μ β ^ k =
          ∑ k ∈ Finset.range (T + 1), sppamMatrix η μ β ^ k := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
        simp_rw [pow_succ']
      rw [← hsum, Matrix.add_mulVec, Matrix.one_mulVec, smul_add, add_comm]
    exact htot.trans_eq (congr_fun hvec i)

/-- Finite-horizon linear convergence bound to a neighborhood for SPPAM: for `μ`-strongly convex
differentiable `f`, `0 < η`, `β ∈ [0, 1)`, `θ = sppamTheta η μ β < 1`, initialization `x₀ = x_{-1}`,
and martingale-difference noise with conditional second moment bounded by `σ²`, for every `T ≥ 1`:
`𝔼[‖x_T - x⋆‖²] ≤ (2 σ₁^T / (σ₁ - σ₂)) ((𝔼[‖x₀ - x⋆‖²] + η² σ² / (1 - θ)) (1 + θ)) +`
`η² σ² / (1 - θ)`. -/
theorem sppamIter_lin_conv
    {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ℱ : Filtration ℕ m0) {f : H → ℝ} {μ η β σ : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hθ : sppamTheta η μ β < 1)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {ε : ℕ → Ω → H} {x₀ : Ω → H}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp (fun ω ↦ x₀ ω - xStar) 2 P)
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε (t + 1)))
    (hε_lp : ∀ t, MemLp (ε (t + 1)) 2 P)
    (hε_mean : ∀ t, P[ε (t + 1) | ℱ t] =ᵐ[P] 0)
    (hε_var : ∀ t, P[fun ω ↦ ‖ε (t + 1) ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ‖sppamIter f η β ε x₀ x₀ T ω - xStar‖ ^ 2 ∂P ≤
      (2 * sppamMaxEigenvalue η μ β ^ T /
        (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)) *
        ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P + η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β)) *
          (1 + sppamTheta η μ β)) +
      η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β) := by
  have hvec := sppam_two_step_vector_le P ℱ hμ hη hβ hf hd hxStar hx₀_meas hx₀_lp
    hε_meas hε_lp hε_mean hε_var T hT 0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  clear hT
  set T := k + 1
  have hT : 1 ≤ T := Nat.succ_pos k
  set d₀ : ℝ := ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P
  have hd₀_nn : 0 ≤ d₀ := integral_nonneg fun ω ↦ sq_nonneg _
  have hησ_nn : 0 ≤ η ^ 2 * σ ^ 2 := by positivity
  set K : ℝ := 2 * sppamMaxEigenvalue η μ β ^ T /
    (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)
  set A := sppamMatrix η μ β
  set B := sppamInvOneSub η μ β
  have hpow0 := (sppamMatrix_pow_entry_le hμ hη hβ hθ hT 0 0).1
  have hpow1 := (sppamMatrix_pow_entry_le hμ hη hβ hθ hT 0 1).1
  have hsum0 := sppamMatrix_sum_range_entry_le hμ hη hβ hθ hT 0 0
  have hinit : ((A ^ T) *ᵥ ![d₀, d₀]) 0 ≤ K * ((A + 1) 0 0 + (A + 1) 0 1) * d₀ := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hle : (A ^ T) 0 0 * d₀ + (A ^ T) 0 1 * d₀ ≤
        (K * (A + 1) 0 0) * d₀ + (K * (A + 1) 0 1) * d₀ :=
      add_le_add (mul_le_mul_of_nonneg_right hpow0 hd₀_nn)
        (mul_le_mul_of_nonneg_right hpow1 hd₀_nn)
    linarith
  have hnoise : ((η ^ 2 * σ ^ 2) •
      ((∑ i ∈ Finset.range T, A ^ i) *ᵥ ![1, 0])) 0 ≤
      (η ^ 2 * σ ^ 2) * (K * (B * (A + 1)) 0 0 + B 0 0) := by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hsum0 hησ_nn
  have hA_row : (A + 1) 0 0 + (A + 1) 0 1 = 1 + sppamTheta η μ β := by
    simp only [A, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      sppamMatrix_zero_zero, sppamMatrix_zero_one, sppamTheta_def]
    ring
  have hB00 : B 0 0 = 1 / (1 - sppamTheta η μ β) := by
    simp [B, sppamInvOneSub, one_div]
  have hBA_row : (B * (A + 1)) 0 0 = (1 + sppamTheta η μ β) / (1 - sppamTheta η μ β) := by
    have h4β : (4 - (1 + β) ^ 2 : ℝ) ≠ 0 := by nlinarith [hβ.1, hβ.2]
    have h1θ : 1 - sppamTheta η μ β ≠ 0 := (sub_pos.2 hθ).ne'
    simp only [B, A, sppamInvOneSub, sppamTheta_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      sppamMatrix_zero_zero, sppamMatrix_one_zero]
    field_simp
    ring
  have hmain : ∫ ω, ‖sppamIter f η β ε x₀ x₀ T ω - xStar‖ ^ 2 ∂P ≤
      K * ((A + 1) 0 0 + (A + 1) 0 1) * d₀ +
        (η ^ 2 * σ ^ 2) * (K * (B * (A + 1)) 0 0 + B 0 0) := by
    simpa [T, d₀] using hvec.trans (add_le_add hinit hnoise)
  rw [hA_row, hB00, hBA_row] at hmain
  have hid : K * (1 + sppamTheta η μ β) * d₀ +
      (η ^ 2 * σ ^ 2) * (K * ((1 + sppamTheta η μ β) / (1 - sppamTheta η μ β)) +
        1 / (1 - sppamTheta η μ β)) =
      K * ((d₀ + η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β)) * (1 + sppamTheta η μ β)) +
        η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β) := by
    ring
  exact hmain.trans_eq hid

/-- Specialization of `sppamIter_lin_conv` to deterministic initialization `x₀ : H`. -/
theorem sppamIter_lin_conv_const
    {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ℱ : Filtration ℕ m0) {f : H → ℝ} {μ η β σ : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hθ : sppamTheta η μ β < 1)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {ε : ℕ → Ω → H} (x₀ : H)
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε (t + 1)))
    (hε_lp : ∀ t, MemLp (ε (t + 1)) 2 P)
    (hε_mean : ∀ t, P[ε (t + 1) | ℱ t] =ᵐ[P] 0)
    (hε_var : ∀ t, P[fun ω ↦ ‖ε (t + 1) ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ‖sppamIter f η β ε (fun _ ↦ x₀) (fun _ ↦ x₀) T ω - xStar‖ ^ 2 ∂P ≤
      (2 * sppamMaxEigenvalue η μ β ^ T /
        (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β)) *
        ((‖x₀ - xStar‖ ^ 2 + η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β)) *
          (1 + sppamTheta η μ β)) +
      η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β) := by
  have h := sppamIter_lin_conv P ℱ hμ hη hβ hθ hf hd hxStar
    stronglyMeasurable_const (memLp_const (x₀ - xStar))
    hε_meas hε_lp hε_mean hε_var hT
  simpa using h

end LinearConvergence

/-! ### Exponential initial-condition discount and stability comparisons (Theorem 3) -/

section StabilityAnalysis

/-- Exponential initial-condition discount for stochastic SPPAM: when `τ = sppamTau η μ β < 1 / 2`,
setting `C := 2 * τ` gives `C ∈ (0, 1)`, `sppamTheta η μ β < 1`, and for every `T ≥ 1`:
`𝔼[‖x_T - x⋆‖²] ≤ 2 C^(T - 1) ((𝔼[‖x₀ - x⋆‖²] + η² σ² / (1 - θ)) (1 + θ)) +`
`η² σ² / (1 - θ)`. -/
theorem sppamIter_lin_conv_of_tau_lt_half
    {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ℱ : Filtration ℕ m0) {f : H → ℝ} {μ η β σ : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (htau : sppamTau η μ β < 1 / 2)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {ε : ℕ → Ω → H} {x₀ : Ω → H}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp (fun ω ↦ x₀ ω - xStar) 2 P)
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε (t + 1)))
    (hε_lp : ∀ t, MemLp (ε (t + 1)) 2 P)
    (hε_mean : ∀ t, P[ε (t + 1) | ℱ t] =ᵐ[P] 0)
    (hε_var : ∀ t, P[fun ω ↦ ‖ε (t + 1) ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    let C := 2 * sppamTau η μ β
    C ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ T : ℕ, 1 ≤ T →
        ∫ ω, ‖sppamIter f η β ε x₀ x₀ T ω - xStar‖ ^ 2 ∂P ≤
          2 * C ^ (T - 1) *
            ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P + η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β)) *
              (1 + sppamTheta η μ β)) +
          η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β) := by
  intro C
  obtain ⟨hC, _, hθ, hdisc⟩ := init_discount_bound_of_tau_lt_half hμ hη hβ htau
  refine ⟨hC, fun T hT ↦ ?_⟩
  have hlin := sppamIter_lin_conv P ℱ hμ hη hβ hθ hf hd hxStar hx₀_meas hx₀_lp
    hε_meas hε_lp hε_mean hε_var hT
  have hfac_nn : 0 ≤ (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P +
      η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β)) * (1 + sppamTheta η μ β) := by
    have h1 : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have h2 : 0 ≤ η ^ 2 * σ ^ 2 / (1 - sppamTheta η μ β) :=
      div_nonneg (by positivity) (sub_pos.2 hθ).le
    have h3 : 0 ≤ 1 + sppamTheta η μ β := by
      have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
      rw [sppamTheta_def]
      positivity
    exact mul_nonneg (add_nonneg h1 h2) h3
  have hmul := mul_le_mul_of_nonneg_right (hdisc T hT).1 hfac_nn
  linarith

/-- Unbounded step-size stability ray for SPPAM: for every `μ > 0` and `β ∈ [0, 1)`, setting
`η₀ := 6 / (μ * √(4 - (1 + β)²))` guarantees `0 < η₀` and `sppamTau η μ β < 1 / 2` for all
`η ≥ η₀`. -/
theorem sppamTau_lt_half_of_le {μ β : ℝ} (hμ : 0 < μ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    let η₀ := 6 / (μ * Real.sqrt (4 - (1 + β) ^ 2))
    0 < η₀ ∧ ∀ η : ℝ, η₀ ≤ η → sppamTau η μ β < 1 / 2 := by
  intro η₀
  have h4β_pos : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  have h4β_le : 4 - (1 + β) ^ 2 ≤ 3 := by nlinarith [hβ.1, hβ.2]
  set s : ℝ := Real.sqrt (4 - (1 + β) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 h4β_pos
  have hs2 : s ^ 2 = 4 - (1 + β) ^ 2 := Real.sq_sqrt h4β_pos.le
  have hs_lt : s < 3 := by
    rw [Real.sqrt_lt' (by positivity)]
    linarith
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; positivity
  refine ⟨hη₀_pos, fun η hη ↦ ?_⟩
  have hη_pos : 0 < η := hη₀_pos.trans_le hη
  have hημ_ge : 6 ≤ η * μ * s := by
    have h1 : 6 / (μ * s) ≤ η := hη
    have h2 : 6 ≤ η * (μ * s) := (div_le_iff₀ (mul_pos hμ hs_pos)).1 h1
    linarith
  have hημ_gt2 : 2 < η * μ := by nlinarith
  have h1ημ_gt3 : 3 < 1 + η * μ := by linarith
  have hs_lt_1ημ : s < 1 + η * μ := hs_lt.trans h1ημ_gt3
  have hs2_le : s ^ 2 ≤ (1 + η * μ) ^ 2 := by nlinarith
  have h36_le : 36 ≤ (1 + η * μ) ^ 2 * s ^ 2 := by
    have h36 : 36 ≤ (η * μ * s) ^ 2 := by nlinarith
    have hsq : (η * μ * s) ^ 2 ≤ (1 + η * μ) ^ 2 * s ^ 2 := by nlinarith [sq_nonneg s]
    linarith
  rw [sppamTau_def, Real.sqrt_lt' (by positivity), ← hs2]
  have hterm1 : 4 / (1 + η * μ) ^ 4 ≤ 4 / ((1 + η * μ) ^ 2 * s ^ 2) := by
    have hpow : (1 + η * μ) ^ 4 = (1 + η * μ) ^ 2 * (1 + η * μ) ^ 2 := by ring
    rw [hpow]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hs2_le (sq_nonneg _)
  have hterm2 : 4 * β ^ 2 / ((1 + η * μ) ^ 2 * s ^ 2) ≤ 4 / ((1 + η * μ) ^ 2 * s ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [hβ.1, hβ.2]
  have hsum_lt : 8 / ((1 + η * μ) ^ 2 * s ^ 2) < (1 / 2) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hcomb : 8 / ((1 + η * μ) ^ 2 * s ^ 2) =
      4 / ((1 + η * μ) ^ 2 * s ^ 2) + 4 / ((1 + η * μ) ^ 2 * s ^ 2) := by ring
  linarith

/-- Spectral radius `ρ_λ(η, β)` of the SGDM / Nesterov-accelerated SGD quadratic transition matrix
at eigenvalue `λ`, step size `η`, and momentum parameter `β`. -/
def sgdmQuadraticSpectralRadius (η β lam : ℝ) : ℝ :=
  let Δ := (1 + β) ^ 2 * (1 - η * lam) ^ 2 - 4 * β * (1 - η * lam)
  if 0 ≤ Δ then |(1 + β) * (1 - η * lam)| / 2 + Real.sqrt Δ / 2
  else Real.sqrt (β * (1 - η * lam))

/-- Defining formula for `sgdmQuadraticSpectralRadius`. -/
theorem sgdmQuadraticSpectralRadius_def (η β lam : ℝ) :
    sgdmQuadraticSpectralRadius η β lam =
      let Δ := (1 + β) ^ 2 * (1 - η * lam) ^ 2 - 4 * β * (1 - η * lam)
      if 0 ≤ Δ then |(1 + β) * (1 - η * lam)| / 2 + Real.sqrt Δ / 2
      else Real.sqrt (β * (1 - η * lam)) := rfl

/-- Small-step real-eigenvalue regime of SGDM/ASGD at `β = 9 / 10`: when `0 < η λ` and
`η λ < 1 / 361`, `sgdmQuadraticSpectralRadius η (9 / 10) lam < 1`. -/
theorem sgdmQuadraticSpectralRadius_lt_one_of_pos_lt {η lam : ℝ}
    (hpos : 0 < η * lam) (hlt : η * lam < 1 / 361) :
    sgdmQuadraticSpectralRadius η (9 / 10) lam < 1 := by
  rw [sgdmQuadraticSpectralRadius_def]
  dsimp only
  set u := η * lam
  have hΔ : 0 ≤ (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) := by
    have hfac : (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) =
        (361 / 100 : ℝ) * (1 - u) * (1 / 361 - u) := by ring
    rw [hfac]
    nlinarith
  rw [ite_eq_left_iff.2 (fun hn ↦ absurd hΔ hn)]
  have habs : |(1 + (9 / 10 : ℝ)) * (1 - u)| = (19 / 10 : ℝ) * (1 - u) := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [habs, ← lt_sub_iff_add_lt', div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by linarith)]
  nlinarith

/-- Complex-conjugate regime of SGDM/ASGD at `β = 9 / 10`: when `1 / 361 ≤ η λ < 1`,
`sgdmQuadraticSpectralRadius η (9 / 10) lam < 1`. -/
theorem sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico {η lam : ℝ}
    (h : η * lam ∈ Set.Ico (1 / 361 : ℝ) 1) :
    sgdmQuadraticSpectralRadius η (9 / 10) lam < 1 := by
  rw [sgdmQuadraticSpectralRadius_def]
  dsimp only
  set u := η * lam
  have hu1 : 1 / 361 ≤ u := h.1
  have hu2 : u < 1 := h.2
  have hΔ : (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) ≤ 0 := by
    have hfac : (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) =
        (361 / 100 : ℝ) * (1 - u) * (1 / 361 - u) := by ring
    rw [hfac]
    nlinarith
  split_ifs with hsign
  · have hΔ0 : (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) = 0 :=
      le_antisymm hΔ hsign
    have hu_eq : u = 1 / 361 := by
      have hfac : (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) =
          (361 / 100 : ℝ) * (1 - u) * (1 / 361 - u) := by ring
      rw [hfac] at hΔ0
      nlinarith
    rw [hΔ0, Real.sqrt_zero, hu_eq]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

/-- Sharp real-eigenvalue regime of SGDM/ASGD at `β = 9 / 10`: when `1 ≤ η λ < 19 / 14`,
`sgdmQuadraticSpectralRadius η (9 / 10) lam < 1`. -/
theorem sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico_right {η lam : ℝ}
    (h : η * lam ∈ Set.Ico (1 : ℝ) (19 / 14)) :
    sgdmQuadraticSpectralRadius η (9 / 10) lam < 1 := by
  rw [sgdmQuadraticSpectralRadius_def]
  dsimp only
  set u := η * lam
  have hu1 : 1 ≤ u := h.1
  have hu2 : u < 19 / 14 := h.2
  have hΔ : 0 ≤ (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) := by
    have hfac : (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) =
        (1 - u) * ((361 / 100 : ℝ) * (1 - u) - 36 / 10) := by ring
    rw [hfac]
    nlinarith
  rw [ite_eq_left_iff.2 (fun hn ↦ absurd hΔ hn)]
  have habs : |(1 + (9 / 10 : ℝ)) * (1 - u)| = (19 / 10 : ℝ) * (u - 1) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs, ← lt_sub_iff_add_lt', div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by linarith)]
  nlinarith

/-- Real-eigenvalue regime of SGDM/ASGD on `[1, 24 / 19] ⊆ [1, 19 / 14)` at `β = 9 / 10`. -/
theorem sgdmQuadraticSpectralRadius_lt_one_of_mem_Icc {η lam : ℝ}
    (h : η * lam ∈ Set.Icc (1 : ℝ) (24 / 19)) :
    sgdmQuadraticSpectralRadius η (9 / 10) lam < 1 :=
  sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico_right ⟨h.1, h.2.trans_lt (by norm_num)⟩

/-- Sharp divergence threshold of SGDM/ASGD at `β = 9 / 10`: when `19 / 14 ≤ η λ`,
`1 ≤ sgdmQuadraticSpectralRadius η (9 / 10) lam`. -/
theorem sgdmQuadraticSpectralRadius_ge_one_of_le {η lam : ℝ}
    (h : 19 / 14 ≤ η * lam) :
    1 ≤ sgdmQuadraticSpectralRadius η (9 / 10) lam := by
  rw [sgdmQuadraticSpectralRadius_def]
  dsimp only
  set u := η * lam
  have hΔ : 0 ≤ (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) := by
    have hfac : (1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u) =
        (1 - u) * ((361 / 100 : ℝ) * (1 - u) - 36 / 10) := by ring
    rw [hfac]
    nlinarith
  rw [ite_eq_left_iff.2 (fun hn ↦ absurd hΔ hn)]
  have habs : |(1 + (9 / 10 : ℝ)) * (1 - u)| = (19 / 10 : ℝ) * (u - 1) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs]
  have hmul : 2 ≤ (19 / 10 : ℝ) * (u - 1) +
      Real.sqrt ((1 + (9 / 10 : ℝ)) ^ 2 * (1 - u) ^ 2 - 4 * (9 / 10) * (1 - u)) := by
    rw [← sub_le_iff_le_add']
    by_cases hsign : 2 - (19 / 10 : ℝ) * (u - 1) ≤ 0
    · exact hsign.trans (Real.sqrt_nonneg _)
    · push Not at hsign
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
  linarith

/-- Counterexamples showing that for accelerated SGD at `β = 9 / 10`, the stability condition
`sgdmQuadraticSpectralRadius η (9 / 10) lam < 1` strictly extends beyond `[1 / 361, 24 / 19]`: both
`η λ = 1 / 722 < 1 / 361` and `24 / 19 < η λ = 13 / 10 < 19 / 14` satisfy
`sgdmQuadraticSpectralRadius η (9 / 10) lam < 1`. -/
theorem sgdmQuadraticSpectralRadius_unrepaired_counterexamples :
    ((0 : ℝ) < 1 / 722 ∧ (1 / 722 : ℝ) < 1 / 361 ∧
      sgdmQuadraticSpectralRadius (1 / 722) (9 / 10) 1 < 1) ∧
    ((24 / 19 : ℝ) < 13 / 10 ∧
      sgdmQuadraticSpectralRadius (13 / 10) (9 / 10) 1 < 1) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · exact sgdmQuadraticSpectralRadius_lt_one_of_pos_lt (by norm_num) (by norm_num)
  · exact sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico_right ⟨by norm_num, by norm_num⟩

/-- For `β = 9 / 10`, SPPAM satisfies `sppamTau η μ (9 / 10) < 1 / 2` for every step size
`η` with `481 / 100 ≤ η * μ`. -/
theorem sppamTau_lt_half_of_beta_nine_tenths_sharp {η μ : ℝ} (h : 481 / 100 ≤ η * μ) :
    sppamTau η μ (9 / 10) < 1 / 2 := by
  rw [sppamTau_def, Real.sqrt_lt' (by norm_num)]
  set x := η * μ
  have h1x : 581 / 100 ≤ 1 + x := by linarith
  have h1x2 : (581 / 100 : ℝ) ^ 2 ≤ (1 + x) ^ 2 := by nlinarith
  have h1x4 : (581 / 100 : ℝ) ^ 4 ≤ (1 + x) ^ 4 := by nlinarith
  have ht1 : 4 / (1 + x) ^ 4 ≤ 4 / (581 / 100 : ℝ) ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1x4
  have hden : (1 + x) ^ 2 * (4 - (1 + (9 / 10 : ℝ)) ^ 2) = (1 + x) ^ 2 * (39 / 100) := by ring
  have ht2 : 4 * (9 / 10 : ℝ) ^ 2 / ((1 + x) ^ 2 * (4 - (1 + (9 / 10 : ℝ)) ^ 2)) ≤
      4 * (9 / 10 : ℝ) ^ 2 / ((581 / 100 : ℝ) ^ 2 * (39 / 100)) := by
    rw [hden]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  linarith

/-- For `β = 9 / 10`, SPPAM satisfies `sppamTau η μ (9 / 10) < 1 / 2` for every step size
`η` with `5 ≤ η * μ`. -/
theorem sppamTau_lt_half_of_beta_nine_tenths {η μ : ℝ} (h : 5 ≤ η * μ) :
    sppamTau η μ (9 / 10) < 1 / 2 :=
  sppamTau_lt_half_of_beta_nine_tenths_sharp (by linarith)

end StabilityAnalysis

/-! ### Non-degenerate 2D stochastic quadratic benchmark -/

section Benchmark

/-- Symmetric Rademacher coin-flip probability measure on `Bool`. -/
def rademacherMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.count

/-- `rademacherMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureRademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  rw [rademacherMeasure, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_bool]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Countable fair-coin product probability measure on `ℕ → Bool`. -/
def coinProb : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ ↦ rademacherMeasure)

/-- `coinProb` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureCoinProb : IsProbabilityMeasure coinProb := by
  rw [coinProb]; infer_instance

/-- Explicit non-degenerate 2D strongly convex quadratic benchmark `f(x) = (1 / 2) (x₀² + 2 x₁²)`
(`μ = 1`) with Rademacher martingale noise `ε_t(ω) = (±1) e₀` on `(ℕ → Bool, coinProb)`:
verifies all hypotheses of `sppamIter_onestep_bound`, `sppamIter_lin_conv_const`, and
`sppamIter_lin_conv_of_tau_lt_half` at `η = 5`, `β = 9 / 10`, `σ = 1`. -/
theorem benchmark_sppam_stochastic_quadratic :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)
    let ε : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ (if ω t then (1 : ℝ) else -1) • EuclideanSpace.single 0 (1 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (3 : ℝ) + EuclideanSpace.single 1 (-2 : ℝ)
    ∀ T : ℕ, 1 ≤ T →
      ∫ ω, ‖sppamIter f 5 (9 / 10) ε (fun _ ↦ x₀) (fun _ ↦ x₀) T ω‖ ^ 2 ∂coinProb ≤
        2 * (2 * sppamTau 5 1 (9 / 10)) ^ (T - 1) *
          ((‖x₀‖ ^ 2 + 25 / (1 - sppamTheta 5 1 (9 / 10))) *
            (1 + sppamTheta 5 1 (9 / 10))) +
        25 / (1 - sppamTheta 5 1 (9 / 10)) := by
  intro f ε x₀ T hT
  have hμ : (0 : ℝ) < 1 := by norm_num
  have hη : (0 : ℝ) < 5 := by norm_num
  have hβ : (9 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have htau : sppamTau 5 1 (9 / 10) < 1 / 2 :=
    sppamTau_lt_half_of_beta_nine_tenths (by norm_num)
  have hf_diff : Differentiable ℝ f := by
    intro x
    have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    exact ((h0.pow 2).add ((h1.pow 2).const_mul 2)).const_mul (1 / 2 : ℝ)
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hconv_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - (1 / 2 : ℝ) * ‖x‖ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * x 1 ^ 2 := by
      ext x
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      simp only [f]
      ring
    rw [hconv_eq]
    have hpow2 : ConvexOn ℝ Set.univ (fun r : ℝ ↦ r ^ 2) := Even.convexOn_pow (by decide : Even 2)
    exact (hpow2.comp_linearMap (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap).smul
      (by norm_num)
  have hxStar : IsMinOn f Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro x _
    have hnn : 0 ≤ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2) := by positivity
    simpa [f] using hnn
  let ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) :=
    Filtration.piLE (X := fun _ : ℕ ↦ Bool)
  have hcoord_meas : ∀ n : ℕ, Measurable[ℱ n] (fun ω : ℕ → Bool ↦ ω n) := fun n ↦
    (measurable_pi_apply (⟨n, Set.mem_Iic.2 le_rfl⟩ : Set.Iic n)).comp
      (comap_measurable (Preorder.restrictLe n))
  have hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε (t + 1)) := by
    intro t
    have hm : Measurable[ℱ (t + 1)] (fun ω : ℕ → Bool ↦ if ω (t + 1) then (1 : ℝ) else -1) :=
      Measurable.ite ((hcoord_meas (t + 1)) (measurableSet_singleton true))
        measurable_const measurable_const
    exact hm.stronglyMeasurable.smul stronglyMeasurable_const
  have hε_norm : ∀ t ω, ‖ε t ω‖ = 1 := by
    intro t ω
    rw [norm_smul, PiLp.norm_single]
    split_ifs <;> norm_num
  have hε_lp : ∀ t, MemLp (ε (t + 1)) 2 coinProb := by
    intro t
    exact MemLp.of_bound ((hε_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable (1 : ℝ)
      (Eventually.of_forall fun ω ↦ (hε_norm (t + 1) ω).le)
  have hε_var : ∀ t, coinProb[fun ω ↦ ‖ε (t + 1) ω‖ ^ 2 | ℱ t] ≤ᵐ[coinProb]
      fun _ ↦ (1 : ℝ) ^ 2 := by
    intro t
    have hsq1 : (fun ω ↦ ‖ε (t + 1) ω‖ ^ 2) = fun _ ↦ (1 : ℝ) ^ 2 := by
      ext ω; rw [hε_norm (t + 1) ω]
    rw [hsq1, condExp_const (ℱ.le t)]
  have hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance)
      (ℱ t) coinProb := by
    intro t
    have hi : iIndepFun (fun n (ω : ℕ → Bool) ↦ ω n) coinProb :=
      iIndepFun_infinitePi (P := fun _ ↦ rademacherMeasure) (X := fun _ b ↦ b)
        (fun _ ↦ measurable_id)
    have hset : Indep
        (MeasurableSpace.comap (fun (ω : ℕ → Bool) (i : ({t + 1} : Set ℕ)) ↦ ω i)
          inferInstance)
        (MeasurableSpace.comap (fun (ω : ℕ → Bool) (i : Set.Iic t) ↦ ω i) inferInstance)
        coinProb :=
      hi.indepFun_set ({t + 1} : Set ℕ) (Set.Iic t) (by simp) measurable_pi_apply
    have hcomap : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance ≤
        MeasurableSpace.comap (fun (ω : ℕ → Bool) (i : ({t + 1} : Set ℕ)) ↦ ω i)
          inferInstance := by
      intro s ⟨u, hu, hus⟩
      refine ⟨(fun g : ({t + 1} : Set ℕ) → Bool ↦
          g (⟨t + 1, Set.mem_singleton _⟩ : ({t + 1} : Set ℕ))) ⁻¹' u,
        (measurable_pi_apply (⟨t + 1, Set.mem_singleton _⟩ : ({t + 1} : Set ℕ))) hu, hus⟩
    have hpi : ℱ t ≤
        MeasurableSpace.comap (fun (ω : ℕ → Bool) (i : Set.Iic t) ↦ ω i) inferInstance :=
      le_rfl
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hset hpi) hcomap
  have hε_mean : ∀ t, coinProb[ε (t + 1) | ℱ t] =ᵐ[coinProb] 0 := by
    intro t
    have hsm_comap : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance] (ε (t + 1)) := by
      have hm : Measurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance]
          (fun ω : ℕ → Bool ↦ if ω (t + 1) then (1 : ℝ) else -1) :=
        Measurable.ite ((comap_measurable _) (measurableSet_singleton true))
          measurable_const measurable_const
      exact hm.stronglyMeasurable.smul stronglyMeasurable_const
    have hce := condExp_indep_eq (measurable_pi_apply (t + 1)).comap_le
      (ℱ.le t) hsm_comap (hindep t)
    have hint_eq : ∫ ω, ε (t + 1) ω ∂coinProb = 0 := by
      have hmp : MeasurePreserving (Function.eval (t + 1)) coinProb rademacherMeasure :=
        measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherMeasure) (t + 1)
      let g : Bool → EuclideanSpace ℝ (Fin 2) :=
        fun b ↦ (if b then (1 : ℝ) else -1) • EuclideanSpace.single 0 (1 : ℝ)
      have hm_eval : AEStronglyMeasurable g rademacherMeasure := by
        have hm : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
          Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
        exact (hm.stronglyMeasurable.smul stronglyMeasurable_const).aestronglyMeasurable
      have hm_map : AEStronglyMeasurable g (Measure.map (Function.eval (t + 1)) coinProb) :=
        hmp.map_eq.symm ▸ hm_eval
      have hmap : ∫ ω, ε (t + 1) ω ∂coinProb = ∫ b : Bool, g b ∂rademacherMeasure := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply (t + 1)).aemeasurable hm_map]
      rw [hmap, rademacherMeasure, integral_smul_measure, integral_count]
      simp [g]
    filter_upwards [hce] with ω hω
    simpa [hint_eq] using hω
  have hmain := (sppamIter_lin_conv_of_tau_lt_half coinProb ℱ hμ hη hβ htau hf_sc
    hf_diff hxStar stronglyMeasurable_const (memLp_const (x₀ - 0))
    hε_meas hε_lp hε_mean hε_var).2 T hT
  have hconst_int : ∫ _ : ℕ → Bool, ‖x₀ - 0‖ ^ 2 ∂coinProb = ‖x₀‖ ^ 2 := by
    rw [integral_const, probReal_univ, one_smul, sub_zero]
  rw [hconst_int] at hmain
  simpa only [show (5 : ℝ) ^ 2 = 25 by norm_num, one_pow, mul_one, sub_zero] using hmain

end Benchmark

end Papers.arxiv_2111_06171

end
