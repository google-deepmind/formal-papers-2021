module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Feyzmahdavian, Mikael Johansson,
   "Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic
   Guarantees", arXiv:2109.04522 (v1), https://arxiv.org/abs/2109.04522. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2109_04522.ProbTools
import TauCeti.Probability.Moments.SampleMean
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asynchronous Stochastic Gradient Descent: Iterates and Lyapunov Recurrences

Constructive iterate model (`asyncSGDIter`), measurable past-prefix factorization
(`asyncSGDFactor`), delay-adaptive step-size schedule (`delayAdaptiveStep`), automatic
measurability and `L²`/`L¹` integrability, delayed-drift variance decomposition, and one-step
Lyapunov recurrences for asynchronous stochastic gradient descent on a separable real Hilbert
space `H` across convex, strongly convex, and smooth non-convex objectives.

## Main declarations

* `Papers.arxiv_2109_04522.sq_mul_sq_add_le_one`,
  `Papers.arxiv_2109_04522.delayAdaptiveStep`:
  admissible step-size quadratic helper and delay-adaptive step-size schedule.
* `Papers.arxiv_2109_04522.HasBoundedVarianceOracle`,
  `Papers.arxiv_2109_04522.asyncSGDIter`,
  `Papers.arxiv_2109_04522.asyncSGDFactor`:
  unbiased bounded-variance stochastic gradient oracle, constructive asynchronous SGD iterates,
  and deterministic past-prefix factorization.
* `Papers.arxiv_2109_04522.measurable_asyncSGDFactor`,
  `Papers.arxiv_2109_04522.measurable_asyncSGDIter`,
  `Papers.arxiv_2109_04522.integrable_asyncSGDIter_sub_sq`,
  `Papers.arxiv_2109_04522.integrable_gradF_asyncSGDIter_sq`,
  `Papers.arxiv_2109_04522.integrable_gradF_delayed_sq`,
  `Papers.arxiv_2109_04522.integrable_gradf_delayed_sq`,
  `Papers.arxiv_2109_04522.integrable_sub_min_asyncSGDIter`:
  automatic measurability and `L²`/`L¹` integrability of iterates, gradients, and suboptimality.
* `Papers.arxiv_2109_04522.asyncSGD_delay_norm_sq_le`,
  `Papers.arxiv_2109_04522.asyncSGD_convex_recurrence`,
  `Papers.arxiv_2109_04522.asyncSGD_stronglyConvex_recurrence`,
  `Papers.arxiv_2109_04522.asyncSGD_integral_norm_sq_succ_of_step_zero`,
  `Papers.arxiv_2109_04522.asyncSGD_nonconvex_recurrence`:
  delayed-drift bound and one-step Lyapunov recurrences for convex, strongly convex, zero-step,
  and smooth non-convex asynchronous SGD.

## Source correspondence

From `PIAG1.tex` (`arXiv:2109.04522v2`, Subsection 4.2
`` and Appendix D ``):

* Algorithm 3 (``, ``):
  `Papers.arxiv_2109_04522.asyncSGDIter`, `Papers.arxiv_2109_04522.asyncSGDFactor`.
* Assumption 4.10 (``): `TauCeti.HasLipschitzGrad`.
* Assumption 4.11 (``):
  `Papers.arxiv_2109_04522.HasBoundedVarianceOracle`.
* Delay-adaptive step-size rule (``):
  `Papers.arxiv_2109_04522.delayAdaptiveStep`.
* Lemma D.1 (``): `Papers.arxiv_2109_04522.sq_mul_sq_add_le_one`.
* Appendix D.1 delayed-drift inequality (`PIAG1.tex:2767`):
  `Papers.arxiv_2109_04522.asyncSGD_delay_norm_sq_le`.
* Lemma 4.14 (``):
  `Papers.arxiv_2109_04522.asyncSGD_convex_recurrence`,
  `Papers.arxiv_2109_04522.asyncSGD_stronglyConvex_recurrence`,
  `Papers.arxiv_2109_04522.asyncSGD_integral_norm_sq_succ_of_step_zero`.
* Subsection 4.2.1 non-convex delay-adaptive recurrence (`PIAG1.tex:1463`):
  `Papers.arxiv_2109_04522.asyncSGD_nonconvex_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04522

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

/-! ### Admissible step-size bound and delay-adaptive step-size schedule -/

/-- Admissible step-size quadratic bound: if `0 ≤ α`, `0 ≤ β`, and `α * (β + 1) ≤ 1`, then
`α ^ 2 * β ^ 2 + α ≤ 1`. -/
theorem sq_mul_sq_add_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α * (β + 1) ≤ 1) :
    α ^ 2 * β ^ 2 + α ≤ 1 := by
  have h1α : 0 ≤ 1 - α := by nlinarith [mul_nonneg hα hβ]
  have hsq : (α * β) ^ 2 ≤ (1 - α) ^ 2 := by nlinarith [mul_nonneg hα hβ]
  nlinarith [mul_nonneg hα h1α]

/-- Delay-adaptive step-size rule: equals `γ` when `(τ k : ℝ) ≤ τTh`, and `0` otherwise. -/
noncomputable def delayAdaptiveStep (τ : ℕ → ℕ) (τTh γ : ℝ) (k : ℕ) : ℝ :=
  if (τ k : ℝ) ≤ τTh then γ else 0

/-- Defining formula for `delayAdaptiveStep`. -/
theorem delayAdaptiveStep_def (τ : ℕ → ℕ) (τTh γ : ℝ) (k : ℕ) :
    delayAdaptiveStep τ τTh γ k = if (τ k : ℝ) ≤ τTh then γ else 0 := rfl

/-- When `(τ k : ℝ) ≤ τTh`, `delayAdaptiveStep` returns `γ`. -/
@[simp, grind =]
theorem delayAdaptiveStep_of_le {τ : ℕ → ℕ} {τTh γ : ℝ} {k : ℕ} (hk : (τ k : ℝ) ≤ τTh) :
    delayAdaptiveStep τ τTh γ k = γ := by
  rw [delayAdaptiveStep_def, ite_eq_left_iff]; exact fun h ↦ absurd hk h

/-- When `τTh < (τ k : ℝ)`, `delayAdaptiveStep` drops the update and returns `0`. -/
@[simp, grind =]
theorem delayAdaptiveStep_of_gt {τ : ℕ → ℕ} {τTh γ : ℝ} {k : ℕ} (hk : τTh < (τ k : ℝ)) :
    delayAdaptiveStep τ τTh γ k = 0 := by
  rw [delayAdaptiveStep_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hk)

/-- Non-negativity of `delayAdaptiveStep` when `0 ≤ γ`. -/
theorem delayAdaptiveStep_nonneg {τ : ℕ → ℕ} {τTh γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ delayAdaptiveStep τ τTh γ k := by
  by_cases hk : (τ k : ℝ) ≤ τTh <;> simp [hk, not_le.mp, hγ]

/-- Upper bound `delayAdaptiveStep τ τTh γ k ≤ γ` when `0 ≤ γ`. -/
theorem delayAdaptiveStep_le {τ : ℕ → ℕ} {τTh γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    delayAdaptiveStep τ τTh γ k ≤ γ := by
  by_cases hk : (τ k : ℝ) ≤ τTh <;> simp [hk, not_le.mp, hγ]

/-! ### Bounded-variance oracle and constructive asynchronous SGD iterates -/

section Oracle

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Unbiasedness and bounded variance `σ ^ 2` for a measurable stochastic gradient oracle `gradf`
relative to `gradF` under sample distribution `D`. -/
def HasBoundedVarianceOracle (gradF : H → H) (gradf : H → Ξ → H) (D : Measure Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ Measurable (Function.uncurry gradf) ∧
    (∀ x, Integrable (gradf x) D ∧ ∫ s, gradf x s ∂D = gradF x) ∧
    (∀ x, Integrable (fun s ↦ ‖gradf x s - gradF x‖ ^ 2) D ∧
      ∫ s, ‖gradf x s - gradF x‖ ^ 2 ∂D ≤ σ ^ 2)

/-- Defining condition for `HasBoundedVarianceOracle`. -/
theorem hasBoundedVarianceOracle_def (gradF : H → H) (gradf : H → Ξ → H) (D : Measure Ξ) (σ : ℝ) :
    HasBoundedVarianceOracle gradF gradf D σ = (0 ≤ σ ∧ Measurable (Function.uncurry gradf) ∧
      (∀ x, Integrable (gradf x) D ∧ ∫ s, gradf x s ∂D = gradF x) ∧
      (∀ x, Integrable (fun s ↦ ‖gradf x s - gradF x‖ ^ 2) D ∧
        ∫ s, ‖gradf x s - gradF x‖ ^ 2 ∂D ≤ σ ^ 2)) := rfl

/-- Characterization of `HasBoundedVarianceOracle`. -/
@[simp, grind =]
theorem hasBoundedVarianceOracle_iff {gradF : H → H} {gradf : H → Ξ → H} {D : Measure Ξ} {σ : ℝ} :
    HasBoundedVarianceOracle gradF gradf D σ ↔ 0 ≤ σ ∧ Measurable (Function.uncurry gradf) ∧
      (∀ x, Integrable (gradf x) D ∧ ∫ s, gradf x s ∂D = gradF x) ∧
      (∀ x, Integrable (fun s ↦ ‖gradf x s - gradF x‖ ^ 2) D ∧
        ∫ s, ‖gradf x s - gradF x‖ ^ 2 ∂D ≤ σ ^ 2) := Iff.rfl

end Oracle

section Iterates

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {Ω Ξ : Type*}

/-- Constructive asynchronous SGD iterate sequence starting from `x₀` with gradient oracle `gradf`,
delay sequence `τ`, step-size schedule `γSeq`, and noise sequence `ξ`. -/
def asyncSGDIter (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (ξ : ℕ → Ω → Ξ) : ℕ → Ω → H
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦ asyncSGDIter gradf τ γSeq x₀ ξ k ω -
      γSeq k • gradf (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω) (ξ k ω)
termination_by k => k
decreasing_by all_goals omega

/-- Initial iterate of `asyncSGDIter`. -/
@[simp, grind =]
theorem asyncSGDIter_zero (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) : asyncSGDIter gradf τ γSeq x₀ ξ 0 ω = x₀ := by rw [asyncSGDIter]

/-- Recursive step of `asyncSGDIter`. -/
@[simp, grind =]
theorem asyncSGDIter_succ (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : asyncSGDIter gradf τ γSeq x₀ ξ (k + 1) ω =
      asyncSGDIter gradf τ γSeq x₀ ξ k ω -
        γSeq k • gradf (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω) (ξ k ω) := by rw [asyncSGDIter]

/-- When `γSeq k = 0`, the `(k + 1)`-st iterate equals the `k`-th iterate pointwise. -/
theorem asyncSGDIter_succ_of_step_zero (gradf : H → Ξ → H) (τ : ℕ → ℕ) {γSeq : ℕ → ℝ}
    (x₀ : H) (ξ : ℕ → Ω → Ξ) {k : ℕ} (hγ : γSeq k = 0) (ω : Ω) :
    asyncSGDIter gradf τ γSeq x₀ ξ (k + 1) ω = asyncSGDIter gradf τ γSeq x₀ ξ k ω := by
  rw [asyncSGDIter_succ, hγ, zero_smul, sub_zero]

/-- Deterministic past-prefix map factoring the `k`-th asynchronous SGD iterate through
`(ξ 0, ..., ξ (k - 1))`. -/
def asyncSGDFactor (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H) :
    (k : ℕ) → (Fin k → Ξ) → H
  | 0 => fun _ ↦ x₀
  | k + 1 => fun s ↦ asyncSGDFactor gradf τ γSeq x₀ k (fun j : Fin k ↦ s ⟨j.1, by omega⟩) -
      γSeq k • gradf
        (asyncSGDFactor gradf τ γSeq x₀ (k - τ k) (fun j : Fin (k - τ k) ↦ s ⟨j.1, by omega⟩))
        (s ⟨k, Nat.lt_succ_self k⟩)
termination_by k => k
decreasing_by all_goals omega

/-- Value of `asyncSGDFactor` at `k = 0`. -/
@[simp, grind =]
theorem asyncSGDFactor_zero (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (s : Fin 0 → Ξ) : asyncSGDFactor gradf τ γSeq x₀ 0 s = x₀ := by rw [asyncSGDFactor]

/-- Recursive formula for `asyncSGDFactor` at `k + 1`. -/
@[simp, grind =]
theorem asyncSGDFactor_succ (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (k : ℕ) (s : Fin (k + 1) → Ξ) : asyncSGDFactor gradf τ γSeq x₀ (k + 1) s =
      asyncSGDFactor gradf τ γSeq x₀ k (fun j : Fin k ↦ s ⟨j.1, by omega⟩) - γSeq k • gradf
        (asyncSGDFactor gradf τ γSeq x₀ (k - τ k) (fun j : Fin (k - τ k) ↦ s ⟨j.1, by omega⟩))
        (s ⟨k, Nat.lt_succ_self k⟩) := by rw [asyncSGDFactor]

/-- Pointwise factorization of `asyncSGDIter` through `asyncSGDFactor` applied to the prefix
`(ξ 0 ω, ..., ξ (k - 1) ω)`. -/
theorem asyncSGDIter_eq_asyncSGDFactor (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : asyncSGDIter gradf τ γSeq x₀ ξ k ω =
      asyncSGDFactor gradf τ γSeq x₀ k (fun j : Fin k ↦ ξ j.1 ω) := by
  induction k using Nat.strong_induction_on with
  | ind k ih => cases k with
    | zero => simp
    | succ k => rw [asyncSGDIter_succ, asyncSGDFactor_succ, ih k (Nat.lt_succ_self k),
        ih (k - τ k) (by omega)]

end Iterates

/-! ### Measurability, automatic `L²` integrability, and product-space helpers -/

section Measurability

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hg : Integrable g ν) (hf_m : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : Integrable f ν :=
  Integrable.mono' hg hf_m.stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (h0 x)]; exact hle x)

private lemma integrable_map_sq {α Ω H : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {P : Ω → α} (hP : Measurable P) {φ : α → H} (hφ : Measurable φ) {f : Ω → H}
    (heq : ∀ ω, f ω = φ (P ω)) (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) :
    Integrable (fun u : α ↦ ‖φ u‖ ^ 2) (μ.map P) :=
  (integrable_map_measure ((hφ.norm).pow_const 2).stronglyMeasurable.aestronglyMeasurable
    hP.aemeasurable).mpr (by simpa only [Function.comp_def, ← heq] using hf)

private lemma integrable_sum_norm_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {s : Finset ℕ} {v : ℕ → Ω → H} (hv_meas : ∀ m ∈ s, Measurable (v m))
    (hv_sq : ∀ m ∈ s, Integrable (fun ω ↦ ‖v m ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖∑ m ∈ s, v m ω‖ ^ 2) μ :=
  integrable_of_nonneg_le ((integrable_finsetSum s hv_sq).const_mul (s.card : ℝ))
    (((Finset.measurable_sum s hv_meas).norm).pow_const 2) (fun _ ↦ sq_nonneg _)
    (fun ω ↦ norm_sum_sq_le_card_mul_sum_norm_sq s (v · ω))

private lemma norm_sq_le_two_add_sub {H : Type*} [SeminormedAddCommGroup H] {a b : H} :
    ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a - b) b
  nlinarith [pow_le_pow_left₀ (norm_nonneg a) h 2, sq_nonneg (‖a - b‖ - ‖b‖)]

private lemma integrable_gradF_of_sub_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    [BorelSpace H] {L : ℝ} {F : H → ℝ} {gradF : H → H} {x₀ : H}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) {y : Ω → H} (hy : Measurable y)
    (hy_sq : Integrable (fun ω ↦ ‖y ω - x₀‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖gradF (y ω)‖ ^ 2) μ :=
  integrable_of_nonneg_le
    ((hy_sq.const_mul (2 * L ^ 2)).add (integrable_const (2 * ‖gradF x₀‖ ^ 2)))
    (((hsmooth.continuous_grad.measurable.comp hy).norm).pow_const 2) (fun _ ↦ sq_nonneg _)
    fun ω ↦ by
      have h1 := norm_sq_le_two_add_sub (a := gradF (y ω)) (b := gradF x₀)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hsmooth.lipschitz (y ω) x₀) 2
      rw [mul_pow] at h2
      dsimp only [Pi.add_apply]
      linarith

section MeasurableIter

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {Ω : Type*} [MeasurableSpace Ω] {Ξ : Type*} [MeasurableSpace Ξ]

/-- Measurability of the past-prefix factorization `asyncSGDFactor gradf τ γSeq x₀ k` whenever
`Function.uncurry gradf` is measurable. -/
theorem measurable_asyncSGDFactor (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (hgradf : Measurable (Function.uncurry gradf)) (k : ℕ) :
    Measurable (asyncSGDFactor gradf τ γSeq x₀ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih => cases k with
    | zero =>
      rw [show asyncSGDFactor gradf τ γSeq x₀ 0 = fun _ ↦ x₀ from
        funext (asyncSGDFactor_zero gradf τ γSeq x₀)]; exact measurable_const
    | succ k =>
      rw [show asyncSGDFactor gradf τ γSeq x₀ (k + 1) = _ from
        funext (asyncSGDFactor_succ gradf τ γSeq x₀ k)]
      have hk1 := (ih k (Nat.lt_succ_self k)).comp (measurable_pi_iff.mpr fun j : Fin k ↦
        measurable_pi_apply (X := fun _ : Fin (k + 1) ↦ Ξ) ⟨j.1, by omega⟩)
      have hk2 := (ih (k - τ k) (by omega)).comp (measurable_pi_iff.mpr fun j : Fin (k - τ k) ↦
        measurable_pi_apply (X := fun _ : Fin (k + 1) ↦ Ξ) ⟨j.1, by omega⟩)
      have hs := measurable_pi_apply (X := fun _ : Fin (k + 1) ↦ Ξ) ⟨k, Nat.lt_succ_self k⟩
      exact hk1.sub ((hgradf.comp (hk2.prodMk hs)).const_smul (γSeq k))

/-- Measurability of the `k`-th iterate `asyncSGDIter gradf τ γSeq x₀ ξ k` whenever
`Function.uncurry gradf` and each `ξ j` are measurable. -/
theorem measurable_asyncSGDIter (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    {ξ : ℕ → Ω → Ξ} (hgradf : Measurable (Function.uncurry gradf))
    (hmeas : ∀ j, Measurable (ξ j)) (k : ℕ) : Measurable (asyncSGDIter gradf τ γSeq x₀ ξ k) := by
  rw [show asyncSGDIter gradf τ γSeq x₀ ξ k =
      fun ω ↦ asyncSGDFactor gradf τ γSeq x₀ k (fun j : Fin k ↦ ξ j.1 ω) from
    funext (asyncSGDIter_eq_asyncSGDFactor gradf τ γSeq x₀ ξ k)]
  exact (measurable_asyncSGDFactor gradf τ γSeq x₀ hgradf k).comp
    (measurable_pi_iff.mpr fun j ↦ hmeas j.1)

private lemma measurable_asyncSGDFactor_restrict (gradf : H → Ξ → H) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ)
    (x₀ : H) (hgradf : Measurable (Function.uncurry gradf)) (m n : ℕ) (hmn : m ≤ n) :
    Measurable (fun u : Fin n → Ξ ↦
      asyncSGDFactor gradf τ γSeq x₀ m (fun j : Fin m ↦ u ⟨j.1, by omega⟩)) :=
  (measurable_asyncSGDFactor gradf τ γSeq x₀ hgradf m).comp (measurable_pi_iff.mpr fun j : Fin m ↦
    measurable_pi_apply (X := fun _ : Fin n ↦ Ξ) ⟨j.1, by omega⟩)

private lemma indepFun_delayed_self {μ : Measure Ω} {gradf : H → Ξ → H} {τ : ℕ → ℕ}
    {γSeq : ℕ → ℝ} {x₀ : H} {ξ : ℕ → Ω → Ξ} (hgradf : Measurable (Function.uncurry gradf))
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (k : ℕ) :
    IndepFun (fun ω ↦ asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω) (ξ k) μ := by
  let φ : (Fin k → Ξ) → H := fun s ↦
    asyncSGDFactor gradf τ γSeq x₀ (k - τ k) (fun j : Fin (k - τ k) ↦ s ⟨j.1, by omega⟩)
  rw [show (fun ω ↦ asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω) =
      fun ω ↦ φ (fun j : Fin k ↦ ξ j.1 ω) from
    funext (asyncSGDIter_eq_asyncSGDFactor gradf τ γSeq x₀ ξ (k - τ k))]
  exact indepFun_comp_past_self hind hmeas k
    (measurable_asyncSGDFactor_restrict gradf τ γSeq x₀ hgradf (k - τ k) k (Nat.sub_le k (τ k)))

end MeasurableIter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma abs_inner_le_half_sum_sq {a b : H} : |⟪a, b⟫_ℝ| ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  linarith [abs_real_inner_le_norm a b, sq_nonneg (‖a‖ - ‖b‖)]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {Ω : Type*} [MeasurableSpace Ω] {Ξ : Type*} [MeasurableSpace Ξ]

private lemma integrable_inner_of_sq_integrable {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f g : α → H} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) ν) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2) ν) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) ν :=
  Integrable.mono' ((hf.add hg).div_const 2) ((continuous_inner.measurable.comp
    (hf_meas.prodMk hg_meas)).stronglyMeasurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_inner_le_half_sum_sq)

private lemma integrable_norm_sq_diff_prod_gen {μ : Measure Ω} {D : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D] {α : Type*} [MeasurableSpace α]
    {L σ : ℝ} {F : H → ℝ} {gradF : H → H} {gradf : H → Ξ → H}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    {Z : Ω → α} (hZ : Measurable Z) {g : α → H} (hg : Measurable g) :
    Integrable (fun p : α × Ξ ↦ ‖gradf (g p.1) p.2 - gradF (g p.1)‖ ^ 2) ((μ.map Z).prod D) := by
  have hf_meas : Measurable (fun p : α × Ξ ↦ ‖gradf (g p.1) p.2 - gradF (g p.1)‖ ^ 2) :=
    (((hvar.2.1.comp ((hg.comp measurable_fst).prodMk measurable_snd)).sub
      (hsmooth.continuous_grad.measurable.comp (hg.comp measurable_fst))).norm).pow_const 2
  have hfin : ∫⁻ p : α × Ξ, ‖‖gradf (g p.1) p.2 - gradF (g p.1)‖ ^ 2‖ₑ ∂((μ.map Z).prod D) < ⊤ := by
    rw [lintegral_prod _ hf_meas.eNorm.aemeasurable]
    have hinner : ∀ a : α,
        ∫⁻ s : Ξ, ‖‖gradf (g a) s - gradF (g a)‖ ^ 2‖ₑ ∂D ≤ ENNReal.ofReal (σ ^ 2) := fun a ↦ by
      rw [show (fun s ↦ ‖‖gradf (g a) s - gradF (g a)‖ ^ 2‖ₑ) =
            fun s ↦ ENNReal.ofReal (‖gradf (g a) s - gradF (g a)‖ ^ 2) from
          funext fun s ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)],
        ← ofReal_integral_eq_lintegral_ofReal (hvar.2.2.2 (g a)).1
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hvar.2.2.2 (g a)).2
    have huniv : (μ.map Z) Set.univ = 1 := by
      rw [Measure.map_apply hZ .univ, Set.preimage_univ, measure_univ]
    exact (lintegral_mono hinner).trans_lt (by simp [huniv, ENNReal.ofReal_lt_top])
  exact ⟨hf_meas.stronglyMeasurable.aestronglyMeasurable, hfin⟩

private lemma integrable_fst_prod {D : Measure Ξ} [IsProbabilityMeasure D]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {h : α → ℝ} (hh : Integrable h ν) :
    Integrable (fun p : α × Ξ ↦ h p.1) (ν.prod D) :=
  (integrable_map_measure (by rwa [Measure.map_fst_prod, measure_univ, one_smul] :
    Integrable h ((ν.prod D).map Prod.fst)).aestronglyMeasurable measurable_fst.aemeasurable).mp
    (by rwa [Measure.map_fst_prod, measure_univ, one_smul])

private lemma integrable_delayed_grad_diff_sq {μ : Measure Ω} {D : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    {L σ : ℝ} {F : H → ℝ} {gradF : H → H} {gradf : H → Ξ → H}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    {τ : ℕ → ℕ} {γSeq : ℕ → ℝ} {x₀ : H} {ξ : ℕ → Ω → Ξ}
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (k : ℕ) :
    Integrable (fun ω ↦ ‖gradf (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω) (ξ k ω) -
      gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)‖ ^ 2) μ := by
  let X : Ω → H := fun ω ↦ asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω
  have hX := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas (k - τ k)
  have hmap : μ.map (fun ω ↦ (X ω, ξ k ω)) = (μ.map X).prod D := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hmeas k).aemeasurable).mp
      (indepFun_delayed_self hvar.2.1 hind hmeas k), hlaw k]
  have hh := hmap ▸ integrable_norm_sq_diff_prod_gen (μ := μ) hsmooth hvar hX measurable_id
  exact (integrable_map_measure hh.aestronglyMeasurable (hX.prodMk (hmeas k)).aemeasurable).mp hh

private lemma integral_delayed_grad_diff_sq_le {μ : Measure Ω} {D : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    {L σ : ℝ} {F : H → ℝ} {gradF : H → H} {gradf : H → Ξ → H}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H) {ξ : ℕ → Ω → Ξ}
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (m : ℕ) :
    let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖gradf (x (m - τ m) ω) (ξ m ω) - gradF (x (m - τ m) ω)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  intro x; let Xm : Ω → H := fun ω ↦ x (m - τ m) ω
  have hXm := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas (m - τ m)
  have hprod : Integrable (fun p : H × Ξ ↦ ‖gradf p.1 p.2 - gradF p.1‖ ^ 2)
      ((μ.map Xm).prod (μ.map (ξ m))) := by
    rw [hlaw m]; exact integrable_norm_sq_diff_prod_gen (μ := μ) hsmooth hvar hXm measurable_id
  exact integral_le_const_of_indepFun
    (indepFun_delayed_self hvar.2.1 hind hmeas (τ := τ) (γSeq := γSeq) (x₀ := x₀) m)
    hXm.aemeasurable (hmeas m).aemeasurable hprod fun u ↦ by rw [hlaw m]; exact (hvar.2.2.2 u).2

variable {μ : Measure Ω} {D : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
variable {L σ : ℝ} {F : H → ℝ} {gradF : H → H} {gradf : H → Ξ → H}
variable {τ : ℕ → ℕ} {γSeq : ℕ → ℝ} {x₀ : H} {ξ : ℕ → Ω → Ξ}

private lemma integrable_asyncSGDIter_sub_init_sq
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (k : ℕ) :
    Integrable (fun ω ↦ ‖asyncSGDIter gradf τ γSeq x₀ ξ k ω - x₀‖ ^ 2) μ := by
  let x := asyncSGDIter gradf τ γSeq x₀ ξ
  have hx_m := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas
  induction k using Nat.strong_induction_on with
  | ind k ih => cases k with
    | zero => simp only [asyncSGDIter_zero]; exact integrable_const _
    | succ k =>
      have hk_sq := ih k (Nat.lt_succ_self k)
      have hgradF_sq := integrable_gradF_of_sub_sq hsmooth (hx_m (k - τ k))
        (ih (k - τ k) (by omega))
      have hdiff_sq := integrable_delayed_grad_diff_sq hsmooth hvar hind hmeas hlaw
        (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
      have hgradf_sq : Integrable (fun ω ↦ ‖gradf (x (k - τ k) ω) (ξ k ω)‖ ^ 2) μ :=
        integrable_of_nonneg_le ((hdiff_sq.const_mul 2).add (hgradF_sq.const_mul 2))
          (((hvar.2.1.comp ((hx_m (k - τ k)).prodMk (hmeas k))).norm).pow_const 2)
          (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_sq_le_two_add_sub)
      refine integrable_of_nonneg_le
        ((hk_sq.const_mul 2).add (hgradf_sq.const_mul (2 * γSeq k ^ 2)))
        ((((hx_m (k + 1)).sub_const x₀).norm).pow_const 2) (fun _ ↦ sq_nonneg _) fun ω ↦ ?_
      have hbd := norm_add_sq_le_young (x k ω - x₀)
        (-(γSeq k • gradf (x (k - τ k) ω) (ξ k ω))) zero_lt_one
      have hstep : x k ω - x₀ + -(γSeq k • gradf (x (k - τ k) ω) (ξ k ω)) =
          x (k + 1) ω - x₀ := by dsimp only [x]; rw [asyncSGDIter_succ]; abel
      rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hbd; norm_num at hbd
      dsimp only [Pi.add_apply, x] at hbd ⊢; linarith

/-- Automatic `L²` integrability of `asyncSGDIter gradf τ γSeq x₀ ξ k - v` for any target point
`v : H`. -/
theorem integrable_asyncSGDIter_sub_sq
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    (v : H) (k : ℕ) :
    Integrable (fun ω ↦ ‖asyncSGDIter gradf τ γSeq x₀ ξ k ω - v‖ ^ 2) μ := by
  have hx0 := integrable_asyncSGDIter_sub_init_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
  have hx_m := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas k
  refine integrable_of_nonneg_le
    ((hx0.const_mul 2).add (integrable_const (2 * ‖x₀ - v‖ ^ 2)))
    (((hx_m.sub_const v).norm).pow_const 2) (fun _ ↦ sq_nonneg _) fun ω ↦ ?_
  have h := norm_sq_le_two_add_sub (a := asyncSGDIter gradf τ γSeq x₀ ξ k ω - v) (b := x₀ - v)
  rwa [show (asyncSGDIter gradf τ γSeq x₀ ξ k ω - v) - (x₀ - v) =
    asyncSGDIter gradf τ γSeq x₀ ξ k ω - x₀ by abel] at h

private lemma integrable_delayed_diff_sq
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (k : ℕ) :
    Integrable (fun ω ↦ ‖asyncSGDIter gradf τ γSeq x₀ ξ k ω -
      asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω‖ ^ 2) μ := by
  have hx_m := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas
  have hxk_sq := integrable_asyncSGDIter_sub_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) x₀ k
  have hxd_sq := integrable_asyncSGDIter_sub_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) x₀ (k - τ k)
  refine integrable_of_nonneg_le ((hxk_sq.const_mul 2).add (hxd_sq.const_mul 2))
    ((((hx_m k).sub (hx_m (k - τ k))).norm).pow_const 2) (fun _ ↦ sq_nonneg _) fun ω ↦ ?_
  have h := norm_sq_le_two_add_sub (a := asyncSGDIter gradf τ γSeq x₀ ξ k ω -
    asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)
    (b := x₀ - asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)
  rw [show (asyncSGDIter gradf τ γSeq x₀ ξ k ω - asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω) -
    (x₀ - asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω) =
    asyncSGDIter gradf τ γSeq x₀ ξ k ω - x₀ by abel, norm_sub_rev x₀] at h
  exact h

/-- Automatic `L²` integrability of `gradF (asyncSGDIter gradf τ γSeq x₀ ξ k ω)`. -/
theorem integrable_gradF_asyncSGDIter_sq
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (k : ℕ) :
    Integrable (fun ω ↦ ‖gradF (asyncSGDIter gradf τ γSeq x₀ ξ k ω)‖ ^ 2) μ :=
  integrable_gradF_of_sub_sq hsmooth
    (measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas k)
    (integrable_asyncSGDIter_sub_sq hsmooth hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) x₀ k)

/-- Automatic `L²` integrability of `gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)`. -/
theorem integrable_gradF_delayed_sq
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (k : ℕ) :
    Integrable (fun ω ↦ ‖gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)‖ ^ 2) μ :=
  integrable_gradF_asyncSGDIter_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) (k - τ k)

/-- Automatic `L²` integrability of the stochastic gradient `gradf (x (k - τ k) ω) (ξ k ω)`. -/
theorem integrable_gradf_delayed_sq
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (k : ℕ) :
    Integrable (fun ω ↦ ‖gradf (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω) (ξ k ω)‖ ^ 2) μ :=
  integrable_of_nonneg_le
    (((integrable_delayed_grad_diff_sq hsmooth hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) k).const_mul 2).add
      ((integrable_gradF_delayed_sq hsmooth hvar hind hmeas hlaw
        (τ := τ) (γSeq := γSeq) (x₀ := x₀) k).const_mul 2))
    (((hvar.2.1.comp ((measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas
      (k - τ k)).prodMk (hmeas k))).norm).pow_const 2)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_sq_le_two_add_sub)

/-- Automatic `L¹` integrability of `F (asyncSGDIter gradf τ γSeq x₀ ξ k ω) - FStar` for any
global lower bound `FStar ≤ F`. -/
theorem integrable_sub_min_asyncSGDIter {FStar : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hlow : ∀ x : H, FStar ≤ F x)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (k : ℕ) :
    Integrable (fun ω ↦ F (asyncSGDIter gradf τ γSeq x₀ ξ k ω) - FStar) μ := by
  let x := asyncSGDIter gradf τ γSeq x₀ ξ
  have hx0 := integrable_asyncSGDIter_sub_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) x₀ k
  have hx_m := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas k
  refine integrable_of_nonneg_le
    ((integrable_const (F x₀ - FStar + ‖gradF x₀‖ ^ 2 / 2)).add (hx0.const_mul ((1 + L) / 2)))
    ((hsmooth.continuous.measurable.comp hx_m).sub_const FStar)
    (fun ω ↦ sub_nonneg.mpr (hlow (x k ω))) fun ω ↦ ?_
  have hd := hsmooth.apply_le_add_inner_add_div_norm_sq x₀ (x k ω)
  have hin := (le_abs_self _).trans (abs_inner_le_half_sum_sq (a := gradF x₀) (b := x k ω - x₀))
  dsimp only [Pi.add_apply, x] at hd hin ⊢
  linarith

end Measurability

/-! ### Delayed-drift bound and one-step Lyapunov recurrences -/

section Recurrence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
variable {L σ : ℝ} {F : H → ℝ} {gradF : H → H} {gradf : H → Ξ → H} {xStar : H}
variable {ξ : ℕ → Ω → Ξ}

private lemma sum_Ico_sub_eq_sub_iter {E : Type*} [AddCommGroup E] {a b : ℕ} (hab : a ≤ b)
    (x : ℕ → E) : ∑ m ∈ Finset.Ico a b, (x (m + 1) - x m) = x b - x a := by
  induction b, hab using Nat.le_induction with
  | base => simp | succ n hle ih => rw [Finset.sum_Ico_succ_top hle, ih]; abel

private lemma integral_noise_orth (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    {i j : ℕ} (hij : i < j)
    (hNi_sq : Integrable (fun ω ↦ ‖γSeq i • (gradf (asyncSGDIter gradf τ γSeq x₀ ξ (i - τ i) ω)
      (ξ i ω) - gradF (asyncSGDIter gradf τ γSeq x₀ ξ (i - τ i) ω))‖ ^ 2) μ) :
    let x := asyncSGDIter gradf τ γSeq x₀ ξ
    let N : ℕ → Ω → H := fun m ω ↦
      γSeq m • (gradf (x (m - τ m) ω) (ξ m ω) - gradF (x (m - τ m) ω))
    ∫ ω, ⟪N i ω, N j ω⟫_ℝ ∂μ = 0 := by
  intro x N; let P : Ω → (Fin j → Ξ) := fun ω m ↦ ξ m.1 ω
  have hP : Measurable P := measurable_pi_iff.mpr fun m ↦ hmeas m.1
  let φi : (Fin j → Ξ) → H := fun u ↦ γSeq i • (gradf (asyncSGDFactor gradf τ γSeq x₀ (i - τ i)
    (fun m : Fin (i - τ i) ↦ u ⟨m.1, by omega⟩)) (u ⟨i, hij⟩) -
    gradF (asyncSGDFactor gradf τ γSeq x₀ (i - τ i) (fun m : Fin (i - τ i) ↦ u ⟨m.1, by omega⟩)))
  let φj : (Fin j → Ξ) → H := fun u ↦
    asyncSGDFactor gradf τ γSeq x₀ (j - τ j) (fun m : Fin (j - τ j) ↦ u ⟨m.1, by omega⟩)
  have hsub_i := measurable_asyncSGDFactor_restrict gradf τ γSeq x₀ hvar.2.1 (i - τ i) j (by omega)
  have hui := measurable_pi_apply (X := fun _ : Fin j ↦ Ξ) ⟨i, hij⟩
  have hφi : Measurable φi := ((hvar.2.1.comp (hsub_i.prodMk hui)).sub
    (hsmooth.continuous_grad.measurable.comp hsub_i)).const_smul (γSeq i)
  have hφj :=
    measurable_asyncSGDFactor_restrict gradf τ γSeq x₀ hvar.2.1 (j - τ j) j (Nat.sub_le _ _)
  let G : (Fin j → Ξ) → Ξ → H := fun u q ↦ γSeq j • (gradf (φj u) q - gradF (φj u))
  have hG_m := ((hvar.2.1.comp ((hφj.comp measurable_fst).prodMk measurable_snd)).sub
    (hsmooth.continuous_grad.measurable.comp (hφj.comp measurable_fst))).const_smul (γSeq j)
  have hG_int : ∀ u, Integrable (fun q ↦ G u q) (μ.map (ξ j)) := fun u ↦ by
    rw [hlaw j]; exact ((hvar.2.2.1 (φj u)).1.sub (integrable_const _)).smul (γSeq j)
  have hmean : ∀ u, ∫ q, G u q ∂(μ.map (ξ j)) = (0 : H) := fun u ↦ by
    rw [hlaw j]; dsimp only [G]
    rw [integral_smul, integral_sub (hvar.2.2.1 (φj u)).1 (integrable_const _),
      (hvar.2.2.1 (φj u)).2, integral_const, probReal_univ, one_smul, sub_self, smul_zero]
  have hint_prod : Integrable (fun p : (Fin j → Ξ) × Ξ ↦ ⟪φi p.1, G p.1 p.2⟫_ℝ)
      ((μ.map P).prod (μ.map (ξ j))) := by
    have hφi_sq := integrable_map_sq hP hφi (f := N i)
      (fun ω ↦ by simp [N, φi, P, x, asyncSGDIter_eq_asyncSGDFactor]) hNi_sq
    have hG_sq : Integrable (fun p : (Fin j → Ξ) × Ξ ↦ ‖G p.1 p.2‖ ^ 2)
        ((μ.map P).prod (μ.map (ξ j))) := by
      rw [hlaw j]; simpa [G, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
        (integrable_norm_sq_diff_prod_gen (μ := μ) hsmooth hvar hP hφj).const_mul (γSeq j ^ 2)
    refine integrable_inner_of_sq_integrable (hφi.comp measurable_fst) hG_m ?_ hG_sq
    rw [hlaw j]; exact integrable_fst_prod hφi_sq
  simpa [G, N, φi, φj, P, x, asyncSGDIter_eq_asyncSGDFactor] using
    integral_inner_of_indepFun (indepFun_past_self hind hmeas j) hP.aemeasurable
      (hmeas j).aemeasurable hint_prod hG_int hmean

/-- Delayed iterate variance-plus-drift bound: `𝔼[‖x k - x (k - τ k)‖ ^ 2]` is bounded by
`2 * τ k * ∑_{l ∈ [k - τ k, k)} γ_l ^ 2 * 𝔼[‖gradF (x (l - τ l))‖ ^ 2] + 2 * σ ^ 2 * ∑ γ_l ^ 2`. -/
theorem asyncSGD_delay_norm_sq_le
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (k : ℕ) :
    let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖x k ω - x (k - τ k) ω‖ ^ 2 ∂μ ≤ 2 * (τ k : ℝ) * (∑ l ∈ Finset.Ico (k - τ k) k,
        γSeq l ^ 2 * ∫ ω, ‖gradF (x (l - τ l) ω)‖ ^ 2 ∂μ) +
      2 * σ ^ 2 * ∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2 := by
  intro x; let s := Finset.Ico (k - τ k) k
  let M : ℕ → Ω → H := fun m ω ↦ γSeq m • gradF (x (m - τ m) ω)
  let N : ℕ → Ω → H := fun m ω ↦
    γSeq m • (gradf (x (m - τ m) ω) (ξ m ω) - gradF (x (m - τ m) ω))
  have hx_m := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas
  have hM_m : ∀ m, Measurable (M m) := fun m ↦
    (hsmooth.continuous_grad.measurable.comp (hx_m (m - τ m))).const_smul (γSeq m)
  have hN_m : ∀ m, Measurable (N m) := fun m ↦ ((hvar.2.1.comp ((hx_m (m - τ m)).prodMk
    (hmeas m))).sub (hsmooth.continuous_grad.measurable.comp (hx_m (m - τ m)))).const_smul _
  have hM_sq : ∀ m, Integrable (fun ω ↦ ‖M m ω‖ ^ 2) μ := fun m ↦ by
    simpa [M, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      (integrable_gradF_delayed_sq hsmooth hvar hind hmeas hlaw
        (τ := τ) (γSeq := γSeq) (x₀ := x₀) m).const_mul (γSeq m ^ 2)
  have hN_sq : ∀ m, Integrable (fun ω ↦ ‖N m ω‖ ^ 2) μ := fun m ↦ by
    simpa [N, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      (integrable_delayed_grad_diff_sq hsmooth hvar hind hmeas hlaw
        (τ := τ) (γSeq := γSeq) (x₀ := x₀) m).const_mul (γSeq m ^ 2)
  have hMsum_sq := integrable_sum_norm_sq (s := s) (fun m _ ↦ hM_m m) (fun m _ ↦ hM_sq m)
  have hNsum_sq := integrable_sum_norm_sq (s := s) (fun m _ ↦ hN_m m) (fun m _ ↦ hN_sq m)
  have hpt : ∀ ω, ‖x k ω - x (k - τ k) ω‖ ^ 2 ≤
      2 * ‖∑ m ∈ s, M m ω‖ ^ 2 + 2 * ‖∑ m ∈ s, N m ω‖ ^ 2 := fun ω ↦ by
    have hsplit : x k ω - x (k - τ k) ω = -(∑ m ∈ s, M m ω + ∑ m ∈ s, N m ω) := by
      rw [← sum_Ico_sub_eq_sub_iter (Nat.sub_le k (τ k)) (fun m ↦ x m ω),
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hstep : x (m + 1) ω - x m ω = -(γSeq m • gradf (x (m - τ m) ω) (ξ m ω)) := by
        dsimp only [x]; rw [asyncSGDIter_succ]; abel
      rw [hstep]; dsimp only [M, N]; rw [← smul_add, add_sub_cancel]
    rw [hsplit, norm_neg]
    have hy := norm_add_sq_le_young (∑ m ∈ s, M m ω) (∑ m ∈ s, N m ω) zero_lt_one
    norm_num at hy; linarith
  have hdel_sq := integrable_delayed_diff_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
  have hint_pt := integral_mono hdel_sq ((hMsum_sq.const_mul 2).add (hNsum_sq.const_mul 2)) hpt
  dsimp only [Pi.add_apply] at hint_pt
  rw [integral_add (hMsum_sq.const_mul 2) (hNsum_sq.const_mul 2), integral_const_mul,
    integral_const_mul] at hint_pt
  have hM_bound : ∫ ω, ‖∑ m ∈ s, M m ω‖ ^ 2 ∂μ ≤
      (τ k : ℝ) * ∑ m ∈ s, γSeq m ^ 2 * ∫ ω, ‖gradF (x (m - τ m) ω)‖ ^ 2 ∂μ := by
    have h1 := integral_mono hMsum_sq
      ((integrable_finsetSum s fun m _ ↦ hM_sq m).const_mul (s.card : ℝ))
      fun ω ↦ norm_sum_sq_le_card_mul_sum_norm_sq s (fun m ↦ M m ω)
    rw [integral_const_mul, integral_finsetSum s fun m _ ↦ hM_sq m,
      show ∑ m ∈ s, ∫ ω, ‖M m ω‖ ^ 2 ∂μ = ∑ m ∈ s, γSeq m ^ 2 *
        ∫ ω, ‖gradF (x (m - τ m) ω)‖ ^ 2 ∂μ from Finset.sum_congr rfl fun m _ ↦ by
        simp [M, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show s.card ≤ τ k by dsimp only [s]; rw [Nat.card_Ico]; omega))
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)))
  have hN_ortho := TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (X := N) (s := s) (μ := μ)
    (fun i _ j _ ↦ integrable_inner_of_sq_integrable (hN_m i) (hN_m j) (hN_sq i) (hN_sq j))
    (fun i _ j _ hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact integral_noise_orth hsmooth hvar τ γSeq x₀ hind hmeas hlaw hlt (hN_sq i)
      · simp_rw [real_inner_comm (N j _) (N i _)]
        exact integral_noise_orth hsmooth hvar τ γSeq x₀ hind hmeas hlaw hgt (hN_sq j))
  have hN_bound : ∫ ω, ‖∑ m ∈ s, N m ω‖ ^ 2 ∂μ ≤ σ ^ 2 * ∑ m ∈ s, γSeq m ^ 2 := by
    rw [hN_ortho, Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    simp_rw [show ∀ ω, ‖N m ω‖ ^ 2 = γSeq m ^ 2 * ‖gradf (x (m - τ m) ω) (ξ m ω) -
      gradF (x (m - τ m) ω)‖ ^ 2 from fun ω ↦ by
      simp [N, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_const_mul, mul_comm (σ ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (integral_delayed_grad_diff_sq_le hsmooth hvar τ γSeq x₀ hind hmeas hlaw m) (sq_nonneg _)
  dsimp only [s, x] at hint_pt hM_bound hN_bound ⊢
  linarith

private lemma integral_inner_past_gradf_eq
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    {k : ℕ} {ψ : (Fin k → Ξ) → H} (hψ : Measurable ψ)
    (hψ_sq : Integrable (fun ω ↦ ‖ψ (fun j : Fin k ↦ ξ j.1 ω)‖ ^ 2) μ) :
    let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ⟪ψ (fun j : Fin k ↦ ξ j.1 ω), gradf (x (k - τ k) ω) (ξ k ω)⟫_ℝ ∂μ =
      ∫ ω, ⟪ψ (fun j : Fin k ↦ ξ j.1 ω), gradF (x (k - τ k) ω)⟫_ℝ ∂μ ∧
    ∫ ω, ‖gradf (x (k - τ k) ω) (ξ k ω)‖ ^ 2 ∂μ ≤
      σ ^ 2 + ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ := by
  intro x
  have hgradF_sq := integrable_gradF_delayed_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
  let P : Ω → (Fin k → Ξ) := fun ω j ↦ ξ j.1 ω
  have hP : Measurable P := measurable_pi_iff.mpr fun j ↦ hmeas j.1
  have hPξ := indepFun_past_self hind hmeas k
  let φd : (Fin k → Ξ) → H := fun u ↦
    asyncSGDFactor gradf τ γSeq x₀ (k - τ k) (fun j : Fin (k - τ k) ↦ u ⟨j.1, by omega⟩)
  have hφd :=
    measurable_asyncSGDFactor_restrict gradf τ γSeq x₀ hvar.2.1 (k - τ k) k (Nat.sub_le _ _)
  let G : (Fin k → Ξ) → Ξ → H := fun u q ↦ gradf (φd u) q
  have hG_m := hvar.2.1.comp ((hφd.comp measurable_fst).prodMk measurable_snd)
  have hG_int : ∀ u, Integrable (G u) (μ.map (ξ k)) := fun u ↦ hlaw k ▸ (hvar.2.2.1 _).1
  have hG_mean : ∀ u, ∫ q, G u q ∂(μ.map (ξ k)) = gradF (φd u) := fun u ↦ hlaw k ▸ (hvar.2.2.1 _).2
  have hdiff_p : Integrable (fun p : (Fin k → Ξ) × Ξ ↦ ‖G p.1 p.2 - gradF (φd p.1)‖ ^ 2)
      ((μ.map P).prod (μ.map (ξ k))) :=
    hlaw k ▸ integrable_norm_sq_diff_prod_gen hsmooth hvar hP hφd
  have hG2_prod : Integrable (fun p : (Fin k → Ξ) × Ξ ↦ ‖G p.1 p.2‖ ^ 2)
      ((μ.map P).prod (μ.map (ξ k))) :=
    integrable_of_nonneg_le ((hdiff_p.const_mul 2).add
      ((hlaw k ▸ integrable_fst_prod (integrable_map_sq hP
        (hsmooth.continuous_grad.measurable.comp hφd) (f := fun ω ↦ gradF (x (k - τ k) ω))
        (fun ω ↦ by simp [P, x, asyncSGDIter_eq_asyncSGDFactor]) hgradF_sq) :
        Integrable (fun p : (Fin k → Ξ) × Ξ ↦ ‖gradF (φd p.1)‖ ^ 2) _).const_mul 2))
      ((hG_m.norm).pow_const 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_sq_le_two_add_sub)
  have hin_eq : ∫ ω, ⟪ψ (P ω), gradf (x (k - τ k) ω) (ξ k ω)⟫_ℝ ∂μ =
      ∫ ω, ⟪ψ (P ω), gradF (x (k - τ k) ω)⟫_ℝ ∂μ := by
    have hint_p := integrable_inner_of_sq_integrable (hψ.comp measurable_fst) hG_m
      (hlaw k ▸ integrable_fst_prod (integrable_map_sq hP hψ (f := fun ω ↦ ψ (P ω))
        (fun _ ↦ rfl) hψ_sq)) hG2_prod
    simpa [G, φd, P, x, asyncSGDIter_eq_asyncSGDFactor] using
      integral_inner_of_indepFun (f := ψ) hPξ hP.aemeasurable
        (hmeas k).aemeasurable hint_p hG_int hG_mean
  have hvar_eq : ∫ ω, ‖gradf (x (k - τ k) ω) (ξ k ω)‖ ^ 2 ∂μ =
      ∫ ω, ‖gradf (x (k - τ k) ω) (ξ k ω) - gradF (x (k - τ k) ω)‖ ^ 2 ∂μ +
        ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ := by
    simpa [G, φd, P, x, asyncSGDIter_eq_asyncSGDFactor] using
      integral_norm_sq_eq_var_add_mean_sq_of_indepFun hPξ hP.aemeasurable (hmeas k).aemeasurable
        hG_int hG_mean hG2_prod hdiff_p
  have hvb := integral_delayed_grad_diff_sq_le hsmooth hvar τ γSeq x₀ hind hmeas hlaw k
  exact ⟨hin_eq, by linarith⟩

private lemma asyncSGD_step_expectation_le
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    {k : ℕ} (hγ : 0 < γSeq k) :
    let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ -
      2 * γSeq k * ∫ ω, ⟪x k ω - xStar, gradF (x (k - τ k) ω)⟫_ℝ ∂μ +
      γSeq k ^ 2 * σ ^ 2 + γSeq k ^ 2 * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ := by
  intro x; have hx_m := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas
  have hxk_sq := integrable_asyncSGDIter_sub_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) xStar k
  have hgradf_sq := integrable_gradf_delayed_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
  have hin_gf_int := integrable_inner_of_sq_integrable ((hx_m k).sub_const xStar)
    (hvar.2.1.comp ((hx_m (k - τ k)).prodMk (hmeas k))) hxk_sq hgradf_sq
  have hint_exp : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ = ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ -
      2 * γSeq k * ∫ ω, ⟪x k ω - xStar, gradf (x (k - τ k) ω) (ξ k ω)⟫_ℝ ∂μ +
      γSeq k ^ 2 * ∫ ω, ‖gradf (x (k - τ k) ω) (ξ k ω)‖ ^ 2 ∂μ := by
    simp_rw [show ∀ ω, ‖x (k + 1) ω - xStar‖ ^ 2 = ‖x k ω - xStar‖ ^ 2 -
        2 * γSeq k * ⟪x k ω - xStar, gradf (x (k - τ k) ω) (ξ k ω)⟫_ℝ +
        γSeq k ^ 2 * ‖gradf (x (k - τ k) ω) (ξ k ω)‖ ^ 2 from fun ω ↦ by
      have hstep : x (k + 1) ω - xStar =
          (x k ω - xStar) - γSeq k • gradf (x (k - τ k) ω) (ξ k ω) := by
        dsimp only [x]; rw [asyncSGDIter_succ]; abel
      rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
        real_inner_smul_right]; ring]
    have h1 := integral_add (hxk_sq.sub (hin_gf_int.const_mul (2 * γSeq k)))
      (hgradf_sq.const_mul (γSeq k ^ 2))
    have h2 := integral_sub hxk_sq (hin_gf_int.const_mul (2 * γSeq k))
    rw [integral_const_mul] at h2; rw [integral_const_mul] at h1
    exact h1.trans (congrArg (· + _) h2)
  have hφk := (measurable_asyncSGDFactor gradf τ γSeq x₀ hvar.2.1 k).sub_const xStar
  have hcond := integral_inner_past_gradf_eq hsmooth hvar τ γSeq x₀ hind hmeas hlaw hφk
    (by simpa [x, asyncSGDIter_eq_asyncSGDFactor] using hxk_sq)
  have hin_eq : ∫ ω, ⟪x k ω - xStar, gradf (x (k - τ k) ω) (ξ k ω)⟫_ℝ ∂μ =
      ∫ ω, ⟪x k ω - xStar, gradF (x (k - τ k) ω)⟫_ℝ ∂μ := by
    simpa [x, asyncSGDIter_eq_asyncSGDFactor] using hcond.1
  rw [hint_exp, hin_eq]; nlinarith [hcond.2, sq_nonneg (γSeq k)]

/-- One-step convex Lyapunov recurrence for asynchronous SGD with positive step size
`γSeq k > 0`. -/
theorem asyncSGD_convex_recurrence (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hmin : IsMinOn F Set.univ xStar)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    {k : ℕ} (hγ : 0 < γSeq k) :
    let x := asyncSGDIter gradf τ γSeq x₀ ξ
    2 * γSeq k * (∫ ω, (F (x k ω) - F xStar) ∂μ) + (∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ) ≤
      (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
        2 * γSeq k * (τ k : ℝ) * L *
          (∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2 * ∫ ω, ‖gradF (x (l - τ l) ω)‖ ^ 2 ∂μ) -
        (1 / (γSeq k * L) - 1) * (γSeq k ^ 2 * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ) +
        (γSeq k ^ 2 + 2 * γSeq k * L * ∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2) * σ ^ 2 := by
  intro x; have hx_m := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas
  have hxk_sq := integrable_asyncSGDIter_sub_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) xStar k
  have hgradF_sq := integrable_gradF_delayed_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
  have hF_int := integrable_sub_min_asyncSGDIter hsmooth (fun y ↦ hmin (mem_univ y)) hvar hind
    hmeas hlaw (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
  have hdel_sq := integrable_delayed_diff_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
  have hin_GF_int := integrable_inner_of_sq_integrable ((hx_m k).sub_const xStar)
    (hsmooth.continuous_grad.measurable.comp (hx_m (k - τ k))) hxk_sq hgradF_sq
  have hpt_conv : ∀ ω, F (x k ω) - F xStar ≤ ⟪x k ω - xStar, gradF (x (k - τ k) ω)⟫_ℝ +
      L / 2 * ‖x k ω - x (k - τ k) ω‖ ^ 2 - 1 / (2 * L) * ‖gradF (x (k - τ k) ω)‖ ^ 2 := fun ω ↦ by
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x (k - τ k) ω) (x k ω)
    have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hconv hsmooth.hasFDerivAt
      hsmooth.apply_le_add_inner_add_div_norm_sq (x (k - τ k) ω) xStar
    rw [hsmooth.grad_eq_zero_of_isMin hmin, zero_sub, norm_neg] at hbreg
    have hin : ⟪gradF (x (k - τ k) ω), x k ω - x (k - τ k) ω⟫_ℝ -
        ⟪gradF (x (k - τ k) ω), xStar - x (k - τ k) ω⟫_ℝ =
        ⟪x k ω - xStar, gradF (x (k - τ k) ω)⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]; congr 1; abel
    linarith
  have hint_conv : ∫ ω, (F (x k ω) - F xStar) ∂μ ≤
      ∫ ω, ⟪x k ω - xStar, gradF (x (k - τ k) ω)⟫_ℝ ∂μ +
        L / 2 * ∫ ω, ‖x k ω - x (k - τ k) ω‖ ^ 2 ∂μ -
        1 / (2 * L) * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ := by
    have hadd := hin_GF_int.add (hdel_sq.const_mul (L / 2))
    have h1 := integral_sub hadd (hgradF_sq.const_mul (1 / (2 * L)))
    have h2 := integral_add hin_GF_int (hdel_sq.const_mul (L / 2)); rw [integral_const_mul] at h1 h2
    exact (integral_mono hF_int (hadd.sub (hgradF_sq.const_mul (1 / (2 * L))))
      hpt_conv).trans_eq (h1.trans (congrArg (· - _) h2))
  have hkol := asyncSGD_delay_norm_sq_le hsmooth hvar τ γSeq x₀ hind hmeas hlaw k
  have hstep3 := asyncSGD_step_expectation_le (xStar := xStar) hsmooth hvar τ γSeq x₀
    hind hmeas hlaw hγ
  dsimp only [x] at hint_conv hkol hstep3 ⊢
  have hL0 := hL.ne'; have hγ0 := hγ.ne'
  have h1 := mul_le_mul_of_nonneg_left hint_conv (by linarith : 0 ≤ 2 * γSeq k)
  have h2 := mul_le_mul_of_nonneg_left hkol (by positivity : 0 ≤ γSeq k * L)
  have hr : 2 * γSeq k *
        (∫ ω, ⟪asyncSGDIter gradf τ γSeq x₀ ξ k ω - xStar,
            gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)⟫_ℝ ∂μ +
          L / 2 * ∫ ω, ‖asyncSGDIter gradf τ γSeq x₀ ξ k ω -
            asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω‖ ^ 2 ∂μ -
          1 / (2 * L) * ∫ ω, ‖gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)‖ ^ 2 ∂μ) =
      2 * γSeq k * ∫ ω, ⟪asyncSGDIter gradf τ γSeq x₀ ξ k ω - xStar,
          gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)⟫_ℝ ∂μ +
        γSeq k * L * ∫ ω, ‖asyncSGDIter gradf τ γSeq x₀ ξ k ω -
          asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω‖ ^ 2 ∂μ -
        (γSeq k / L) * ∫ ω, ‖gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)‖ ^ 2 ∂μ := by
    field_simp
  have hdiv_I : (γSeq k / L - γSeq k ^ 2) *
        ∫ ω, ‖gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)‖ ^ 2 ∂μ =
      (1 / (γSeq k * L) - 1) *
        (γSeq k ^ 2 * ∫ ω, ‖gradF (asyncSGDIter gradf τ γSeq x₀ ξ (k - τ k) ω)‖ ^ 2 ∂μ) := by
    rw [← mul_assoc]; congr 1; field_simp
  rw [hr] at h1
  linarith

/-- One-step strongly convex Lyapunov recurrence for asynchronous SGD with positive step size
`γSeq k > 0`. -/
theorem asyncSGD_stronglyConvex_recurrence {μsc : ℝ} (hμsc : 0 < μsc) (hL : 0 < L)
    (hsc : StrongConvexOn Set.univ μsc F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F Set.univ xStar) (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (τ : ℕ → ℕ) (γSeq : ℕ → ℝ) (x₀ : H) (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j))
    (hlaw : ∀ j, μ.map (ξ j) = D) {k : ℕ} (hγ : 0 < γSeq k) :
    let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - γSeq k * μsc) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
        2 * γSeq k * (τ k : ℝ) * L *
          (∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2 * ∫ ω, ‖gradF (x (l - τ l) ω)‖ ^ 2 ∂μ) -
        (1 / (γSeq k * L) - 1) * (γSeq k ^ 2 * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ) +
        (γSeq k ^ 2 + 2 * γSeq k * L * ∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2) * σ ^ 2 := by
  intro x; have hrec := asyncSGD_convex_recurrence hL (strongConvexOn_zero.mp (hsc.mono hμsc.le))
    hsmooth hmin hvar τ γSeq x₀ hind hmeas hlaw hγ
  have hxk_sq := integrable_asyncSGDIter_sub_sq hsmooth hvar hind hmeas hlaw
    (τ := τ) (γSeq := γSeq) (x₀ := x₀) xStar k
  have hF_int := integrable_sub_min_asyncSGDIter hsmooth (fun y ↦ hmin (mem_univ y)) hvar hind
    hmeas hlaw (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
  have hint_sc : μsc / 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ ∫ ω, (F (x k ω) - F xStar) ∂μ := by
    have hm := integral_mono (hxk_sq.const_mul (μsc / 2)) hF_int fun ω ↦
      hsc.half_mul_norm_sub_sq_le_of_isMin hmin (x k ω)
    rwa [integral_const_mul] at hm
  linarith [mul_le_mul_of_nonneg_left hint_sc (by linarith : 0 ≤ 2 * γSeq k)]

/-- One-step function-value Lyapunov recurrence for smooth (possibly non-convex) asynchronous SGD
under the delay-adaptive step-size schedule `delayAdaptiveStep τ τTh γ` with global lower bound
`FStar ≤ F` and `0 < γ ≤ 1 / (2 * L * (τTh + 1))`. -/
theorem asyncSGD_nonconvex_recurrence {FStar τTh γ : ℝ} (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hlow : ∀ x : H, FStar ≤ F x)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (τ : ℕ → ℕ) (x₀ : H)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    (hτTh : 0 ≤ τTh) (hγ₀ : 0 < γ) (hγ : γ ≤ 1 / (2 * L * (τTh + 1))) (k : ℕ) :
    let γSeq := delayAdaptiveStep τ τTh γ
    let x := asyncSGDIter gradf τ γSeq x₀ ξ
    (γSeq k / 2) * ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂μ + ∫ ω, (F (x (k + 1) ω) - FStar) ∂μ ≤
      ∫ ω, (F (x k ω) - FStar) ∂μ +
        γSeq k * (τ k : ℝ) * L ^ 2 *
          (∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2 * ∫ ω, ‖gradF (x (l - τ l) ω)‖ ^ 2 ∂μ) -
        (if (τ k : ℝ) ≤ τTh then 1 / (4 * γ) else 0) *
          (γSeq k ^ 2 * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ) +
        (γSeq k ^ 2 * L + γSeq k * L ^ 2 * ∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2) * σ ^ 2 := by
  intro γSeq x
  by_cases hk : (τ k : ℝ) ≤ τTh
  · have hγk : γSeq k = γ := delayAdaptiveStep_of_le hk
    have hx_m := measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas
    have hFk_int := integrable_sub_min_asyncSGDIter hsmooth hlow hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
    have hFk1_int := integrable_sub_min_asyncSGDIter hsmooth hlow hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) (k + 1)
    have hgradFk_sq := integrable_gradF_asyncSGDIter_sq hsmooth hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
    have hgradFd_sq := integrable_gradF_delayed_sq hsmooth hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
    have hgradf_sq := integrable_gradf_delayed_sq hsmooth hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
    have hdel_sq := integrable_delayed_diff_sq hsmooth hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) k
    have hin_gf := integrable_inner_of_sq_integrable
      (hsmooth.continuous_grad.measurable.comp (hx_m k))
      (hvar.2.1.comp ((hx_m (k - τ k)).prodMk (hmeas k))) hgradFk_sq hgradf_sq
    have hpt_desc : ∀ ω, F (x (k + 1) ω) - FStar ≤
        (F (x k ω) - FStar) - γ * ⟪gradF (x k ω), gradf (x (k - τ k) ω) (ξ k ω)⟫_ℝ +
          (γ ^ 2 * L / 2) * ‖gradf (x (k - τ k) ω) (ξ k ω)‖ ^ 2 := fun ω ↦ by
      have hd := hsmooth.apply_le_add_inner_add_div_norm_sq (x k ω) (x (k + 1) ω)
      have hstep : x (k + 1) ω - x k ω = -(γ • gradf (x (k - τ k) ω) (ξ k ω)) := by
        dsimp only [x]; rw [asyncSGDIter_succ, hγk]; abel
      rw [hstep, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hγ₀.le, mul_pow] at hd; linarith
    have hint_desc : ∫ ω, (F (x (k + 1) ω) - FStar) ∂μ ≤
        ∫ ω, (F (x k ω) - FStar) ∂μ -
          γ * ∫ ω, ⟪gradF (x k ω), gradf (x (k - τ k) ω) (ξ k ω)⟫_ℝ ∂μ +
          (γ ^ 2 * L / 2) * ∫ ω, ‖gradf (x (k - τ k) ω) (ξ k ω)‖ ^ 2 ∂μ := by
      have hsub := hFk_int.sub (hin_gf.const_mul γ)
      have h1 := integral_add hsub (hgradf_sq.const_mul (γ ^ 2 * L / 2))
      have h2 := integral_sub hFk_int (hin_gf.const_mul γ); rw [integral_const_mul] at h1 h2
      exact (integral_mono hFk1_int (hsub.add (hgradf_sq.const_mul (γ ^ 2 * L / 2)))
        hpt_desc).trans_eq (h1.trans (congrArg (· + _) h2))
    have hψ := hsmooth.continuous_grad.measurable.comp
      (measurable_asyncSGDFactor gradf τ γSeq x₀ hvar.2.1 k)
    have hcond := integral_inner_past_gradf_eq hsmooth hvar τ γSeq x₀ hind hmeas hlaw hψ
      (by simpa [x, asyncSGDIter_eq_asyncSGDFactor] using hgradFk_sq)
    have hin_eq : ∫ ω, ⟪gradF (x k ω), gradf (x (k - τ k) ω) (ξ k ω)⟫_ℝ ∂μ =
        ∫ ω, ⟪gradF (x k ω), gradF (x (k - τ k) ω)⟫_ℝ ∂μ := by
      simpa [x, asyncSGDIter_eq_asyncSGDFactor] using hcond.1
    have hin_GF := integrable_inner_of_sq_integrable
      (hsmooth.continuous_grad.measurable.comp (hx_m k))
      (hsmooth.continuous_grad.measurable.comp (hx_m (k - τ k))) hgradFk_sq hgradFd_sq
    have hpt_pol : ∀ ω, -⟪gradF (x k ω), gradF (x (k - τ k) ω)⟫_ℝ ≤
        -(1 / 2) * ‖gradF (x k ω)‖ ^ 2 - (1 / 2) * ‖gradF (x (k - τ k) ω)‖ ^ 2 +
          (L ^ 2 / 2) * ‖x k ω - x (k - τ k) ω‖ ^ 2 := fun ω ↦ by
      have hpol := norm_sub_sq_real (gradF (x k ω)) (gradF (x (k - τ k) ω))
      have hlip := pow_le_pow_left₀ (norm_nonneg _)
        (hsmooth.lipschitz (x k ω) (x (k - τ k) ω)) 2
      rw [mul_pow] at hlip; linarith
    have hint_pol : -∫ ω, ⟪gradF (x k ω), gradF (x (k - τ k) ω)⟫_ℝ ∂μ ≤
        -(1 / 2) * ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂μ -
          (1 / 2) * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ +
          (L ^ 2 / 2) * ∫ ω, ‖x k ω - x (k - τ k) ω‖ ^ 2 ∂μ := by
      have hneg := (integral_neg (μ := μ) (fun ω ↦ ⟪gradF (x k ω), gradF (x (k - τ k) ω)⟫_ℝ)).symm
      have ha := (hgradFk_sq.const_mul (-(1 / 2 : ℝ))).sub (hgradFd_sq.const_mul (1 / 2 : ℝ))
      have h1 := integral_add ha (hdel_sq.const_mul (L ^ 2 / 2))
      have h2 := integral_sub (hgradFk_sq.const_mul (-(1 / 2 : ℝ)))
        (hgradFd_sq.const_mul (1 / 2 : ℝ))
      rw [integral_const_mul] at h1; rw [integral_const_mul, integral_const_mul] at h2
      exact hneg.trans_le ((integral_mono hin_GF.neg (ha.add (hdel_sq.const_mul (L ^ 2 / 2)))
        hpt_pol).trans_eq (h1.trans (congrArg (· + _) h2)))
    have hkol := asyncSGD_delay_norm_sq_le hsmooth hvar τ γSeq x₀ hind hmeas hlaw k
    have hγL_le : 2 * γ * L ≤ 1 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 2 * L * (τTh + 1))).mp hγ
      nlinarith [mul_pos hγ₀ hL]
    have hW_coeff : (1 / (4 * γ)) * (γ ^ 2 * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ) ≤
        (γ / 2 - γ ^ 2 * L / 2) * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      have hγ_ne := hγ₀.ne'
      have h1 : 1 / (4 * γ) * γ ^ 2 = γ / 4 := by field_simp
      rw [h1]; nlinarith
    simp only [hk, ↓reduceIte]
    rw [hin_eq] at hint_desc
    rw [hγk]
    have hcond_2 := hcond.2
    dsimp only [x] at hint_desc hint_pol hkol hcond_2 hW_coeff ⊢
    have hpol_γ := mul_le_mul_of_nonneg_left hint_pol hγ₀.le
    have hkol_γ := mul_le_mul_of_nonneg_left hkol (by positivity : 0 ≤ γ * L ^ 2 / 2)
    have hcond_γ := mul_le_mul_of_nonneg_left hcond_2 (by positivity : 0 ≤ γ ^ 2 * L / 2)
    have hσ_half : 0 ≤ (γ ^ 2 * L / 2) * σ ^ 2 := by positivity
    linarith
  · have hγk : γSeq k = 0 := delayAdaptiveStep_of_gt (not_le.mp hk)
    have hF_eq : ∫ ω, (F (x (k + 1) ω) - FStar) ∂μ = ∫ ω, (F (x k ω) - FStar) ∂μ := by
      congr 1; ext ω; dsimp only [x]; rw [asyncSGDIter_succ_of_step_zero gradf τ x₀ ξ hγk ω]
    simp [hk, hγk, hF_eq]

end Recurrence

/-- Zero-step equality: when `γSeq k = 0`, `𝔼[‖x (k + 1) - xStar‖ ^ 2] = 𝔼[‖x k - xStar‖ ^ 2]`. -/
theorem asyncSGD_integral_norm_sq_succ_of_step_zero {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Ξ : Type*} (gradf : H → Ξ → H) (τ : ℕ → ℕ)
    {γSeq : ℕ → ℝ} (x₀ : H) (ξ : ℕ → Ω → Ξ) (xStar : H) {k : ℕ} (hγ : γSeq k = 0) :
    ∫ ω, ‖asyncSGDIter gradf τ γSeq x₀ ξ (k + 1) ω - xStar‖ ^ 2 ∂μ =
      ∫ ω, ‖asyncSGDIter gradf τ γSeq x₀ ξ k ω - xStar‖ ^ 2 ∂μ := by
  congr 1; ext ω; rw [asyncSGDIter_succ_of_step_zero gradf τ x₀ ξ hγ ω]

end Papers.arxiv_2109_04522
