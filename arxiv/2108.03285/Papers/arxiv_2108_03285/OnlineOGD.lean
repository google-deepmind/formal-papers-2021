module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seunghyun Kim, Liam Madden, Emiliano
   Dall'Anese, "Online Stochastic Gradient Methods Under Sub-Weibull Noise and the
   Polyak-{\L}ojasiewicz Condition", arXiv:2108.03285 (v2), https://arxiv.org/abs/2108.03285,
   DOI: https://doi.org/10.1109/CDC51059.2022.9993166. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03285.SubWeibull
public import Papers.arxiv_2108_03285.OnlinePL
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Online Stochastic Gradient Descent Under Sub-Weibull Noise and the PL Condition

Formalization of Section 3 ("Online Stochastic Gradient Descent") of Kim, Madden, and Dall'Anese,
*Online Stochastic Gradient Methods Under Sub-Weibull Noise and the Polyak-Łojasiewicz Condition*
(`arXiv:2108.03285v2`).

## Main declarations

* `Papers.arxiv_2108_03285.HasSubWeibullGradNoise`: Assumption 4,
  requiring `‖e_t‖ ~ subW(θ, K_t)` for all `t ∈ ℕ`.
* `Papers.arxiv_2108_03285.IsStochasticOGD`: inexact online gradient descent iteration
  `x_{t+1} = x_t - (1 / L) • (∇ f_t(x_t) + e_t)` (Eq. (10)).
* `Papers.arxiv_2108_03285.ogd_expected_regret_le` and
  `Papers.arxiv_2108_03285.ogd_high_prob_regret_le`: Theorem 3.1 (Eqs. (11), (12)),
  bounding expected regret and high-probability regret under sub-Weibull gradient noise.
* `Papers.arxiv_2108_03285.ogd_expected_regret_envelope_le`,
  `Papers.arxiv_2108_03285.ogd_limsup_expected_regret_le`, and
  `Papers.arxiv_2108_03285.ogd_ae_limsup_regret_le`: repaired asymptotic convergence bounds
  (Corollary 3.2, Eq. (13)).
* `Papers.arxiv_2108_03285.ogd_static_high_prob_regret_le` and
  `Papers.arxiv_2108_03285.ogd_expected_regret_pointwise_variation_le`: Remarks 1 and 2
  (Eqs. (14), (15)).
* `Papers.arxiv_2108_03285.erratum_lemma4_counterexample` and
  `Papers.arxiv_2108_03285.erratum_corollary1_counterexample`: explicit counterexamples
  documenting the two source edge-case issues in Section 2.2 / Section 3.1.

## Source correspondence

* Assumption 4: `HasSubWeibullGradNoise`.
* Iteration (Eq. (10)): `IsStochasticOGD`.
* Theorem 3.1 (Eqs. (11), (12)): `ogd_expected_regret_le`, `ogd_high_prob_regret_le`,
  `ogd_high_prob_regret_le_of_theta_le`.
* Corollary 3.2 (Eq. (13)): `ogd_limsup_expected_regret_le` and `ogd_ae_limsup_regret_le`.
* Remark 1 (Eq. (14)): `ogd_static_high_prob_regret_le`.
* Remark 2 (Eq. (15)): `ogd_expected_regret_pointwise_variation_le`.
* Section 3.2: `ogd_multiplicative_error_subWeibull`.

## Formalization Notes

* **Lemma 2.4 (Eq. (8))**: requires `δ ≤ 2 * exp (-(θ / 2))` so that
  the optimized moment exponent `p = (2 / θ) * log (2 * δ⁻¹)` satisfies `p ≥ 1`; see
  `erratum_lemma4_counterexample` for `X ≡ 1`, `θ = 10`, `δ = 1/2`. Inheriting this restriction
  at exponent `2 * θ`, `ogd_high_prob_regret_le` (Theorem 3.1(2)) and
  `ogd_static_high_prob_regret_le` (Remark 1) require `δ ≤ 2 * exp (-θ)` (with
  `ogd_high_prob_regret_le_of_theta_le` covering all `δ ∈ (0, 1)` when `θ ≤ log 2`).
* **Corollary 3.2 (Eq. (13))**: states
  `limsup_{t → ∞} r_t ≤ 1 / (2 * μ) * \bar{e} + L / μ * \bar{ψ}` almost surely using only the
  second-moment supremum `\bar{e} = sup_t 𝔼[‖e_t‖^2]`. For a static quadratic `f_t(x) = x^2 / 2`
  with fair Bernoulli noise `e_t ∈ {0, 1}`, `\bar{e} = 1/2` gives RHS `1/4` while
  `limsup_{t → ∞} r_t = 1/2` on an event of probability `1/2` (`erratum_corollary1_counterexample`).
  The bound holds for expected asymptotic regret (`ogd_limsup_expected_regret_le`), and almost
  surely when `‖e_t‖^2 ≤ \bar{e}` a.s. (`ogd_ae_limsup_regret_le`).
-/

public section
noncomputable section

open Filter MeasureTheory Set Real
open scoped RealInnerProductSpace ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2108_03285

section Definitions

/-- **Assumption 4**: the norm of the gradient error `‖e t ω‖` follows
a sub-Weibull distribution `subW(θ, K t)` at every time step `t ∈ ℕ`. -/
def HasSubWeibullGradNoise {H : Type*} [NormedAddCommGroup H]
    {Ω : Type*} [MeasurableSpace Ω]
    (e : ℕ → Ω → H) (μP : Measure Ω) (θ : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, IsSubWeibullMoment (fun ω ↦ ‖e t ω‖) μP θ (K t)

/-- Defining formula for `HasSubWeibullGradNoise`. -/
theorem hasSubWeibullGradNoise_def {H : Type*} [NormedAddCommGroup H]
    {Ω : Type*} [MeasurableSpace Ω]
    (e : ℕ → Ω → H) (μP : Measure Ω) (θ : ℝ) (K : ℕ → ℝ) :
    HasSubWeibullGradNoise e μP θ K =
      (∀ t : ℕ, IsSubWeibullMoment (fun ω ↦ ‖e t ω‖) μP θ (K t)) := by rfl

/-- Unfolding equivalence for `HasSubWeibullGradNoise`. -/
@[simp, grind =]
theorem hasSubWeibullGradNoise_iff {H : Type*} [NormedAddCommGroup H]
    {Ω : Type*} [MeasurableSpace Ω]
    (e : ℕ → Ω → H) (μP : Measure Ω) (θ : ℝ) (K : ℕ → ℝ) :
    HasSubWeibullGradNoise e μP θ K ↔
      ∀ t : ℕ, IsSubWeibullMoment (fun ω ↦ ‖e t ω‖) μP θ (K t) := by rfl

/-- Second-moment bound `∫ ω, ‖e t ω‖ ^ 2 ∂μP ≤ 4 ^ θ * K t ^ 2` under `HasSubWeibullGradNoise`. -/
theorem HasSubWeibullGradNoise.integral_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    {Ω : Type*} [MeasurableSpace Ω] {e : ℕ → Ω → H} {μP : Measure Ω}
    {θ : ℝ} {K : ℕ → ℝ} (he : HasSubWeibullGradNoise e μP θ K) (t : ℕ) :
    ∫ ω, ‖e t ω‖ ^ 2 ∂μP ≤ 4 ^ θ * K t ^ 2 :=
  (he t).integral_sq_le

/-- **Inexact online gradient descent** (Eq. (10)): iterates `x t ω ∈ D` evolve via
`x (t + 1) ω = x t ω - (1 / L) • (grad t (x t ω) + e t ω)`. -/
def IsStochasticOGD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} (D : Set H) (L : ℝ) (grad : ℕ → H → H) (x e : ℕ → Ω → H) : Prop :=
  (∀ t ω, x t ω ∈ D) ∧ ∀ t ω, x (t + 1) ω = x t ω - (1 / L) • (grad t (x t ω) + e t ω)

/-- Defining formula for `IsStochasticOGD`. -/
theorem isStochasticOGD_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} (D : Set H) (L : ℝ) (grad : ℕ → H → H) (x e : ℕ → Ω → H) :
    IsStochasticOGD D L grad x e =
      ((∀ t ω, x t ω ∈ D) ∧
        ∀ t ω, x (t + 1) ω = x t ω - (1 / L) • (grad t (x t ω) + e t ω)) := by rfl

/-- Unfolding equivalence for `IsStochasticOGD`. -/
@[simp, grind =]
theorem isStochasticOGD_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} (D : Set H) (L : ℝ) (grad : ℕ → H → H) (x e : ℕ → Ω → H) :
    IsStochasticOGD D L grad x e ↔
      (∀ t ω, x t ω ∈ D) ∧
        ∀ t ω, x (t + 1) ω = x t ω - (1 / L) • (grad t (x t ω) + e t ω) := by rfl

end Definitions

section ConvergenceTheorems

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have huniv : μP Set.univ = 1 := IsProbabilityMeasure.measure_univ
  simp [Set.univ_eq_empty_iff.mpr h] at huniv

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μP = ∑ i ∈ s, ∫ ω, f i ω ∂μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Theorem 3.1(1) — Expected regret bound for stochastic OGD** (Eq. (11)):
for `ζ = 1 - μ / L ≥ 0`,
`∫ ω, (f t (x t ω) - fStar t) ∂μP ≤ ζ ^ t * ∫ ω, (f 0 (x 0 ω) - fStar 0) ∂μP +
  ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) * (1 / (2 * L) * ∫ ω, ‖e (τ - 1) ω‖ ^ 2 ∂μP +
    totalVariation f D fStar τ)`. -/
theorem ogd_expected_regret_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω} [IsProbabilityMeasure μP]
    {D : Set H} {L μ θ : ℝ} {f : ℕ → H → ℝ} {grad : ℕ → H → H} {fStar : ℕ → ℝ}
    {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hbdd : ∀ t, BddAbove (pointwiseVariation f t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hogd : IsStochasticOGD D L grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (hr0 : Integrable (fun ω ↦ f 0 (x 0 ω) - fStar 0) μP)
    (hmeas : ∀ t, AEStronglyMeasurable (fun ω ↦ f t (x t ω)) μP) (t : ℕ) :
    ∫ ω, (f t (x t ω) - fStar t) ∂μP ≤
      (1 - μ / L) ^ t * ∫ ω, (f 0 (x 0 ω) - fStar 0) ∂μP +
        ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
          (1 / (2 * L) * ∫ ω, ‖e (τ - 1) ω‖ ^ 2 ∂μP + totalVariation f D fStar τ) := by
  set ζ : ℝ := 1 - μ / L
  set R : Ω → ℝ := fun ω ↦
    ζ ^ t * (f 0 (x 0 ω) - fStar 0) +
      ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
        (1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + totalVariation f D fStar τ)
  have hpoint : ∀ ω, f t (x t ω) - fStar t ≤ R ω := fun ω ↦
    ogd_regret_unravel_le hf hconv hpl hbdd hζ (fun k ↦ hogd.1 k ω) (fun k ↦ hogd.2 k ω) t
  have hterm_int : ∀ τ ∈ Finset.Icc 1 t, Integrable
      (fun ω ↦ ζ ^ (t - τ) * (1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + totalVariation f D fStar τ)) μP :=
    fun τ _ ↦
      (((he (τ - 1)).integrable_sq.const_mul (1 / (2 * L))).add (integrable_const _)).const_mul _
  have h0_int : Integrable (fun ω ↦ ζ ^ t * (f 0 (x 0 ω) - fStar 0)) μP := hr0.const_mul (ζ ^ t)
  have hsum_int : Integrable (fun ω ↦ ∑ τ ∈ Finset.Icc 1 t,
      ζ ^ (t - τ) * (1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + totalVariation f D fStar τ)) μP :=
    integrable_finset_sum' _ hterm_int
  have hR_int : Integrable R μP := h0_int.add hsum_int
  have hr_int : Integrable (fun ω ↦ f t (x t ω) - fStar t) μP := by
    refine Integrable.mono' hR_int ((hmeas t).sub aestronglyMeasurable_const)
      (ae_of_all _ fun ω ↦ ?_)
    have hpl_t := (isPolyakLojasiewiczOn_iff D μ (fStar t) (f t) (grad t)).mp (hpl t)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hpl_t.2 (x t ω) (hogd.1 t ω)).1)]
    exact hpoint ω
  have hint_le : ∫ ω, (f t (x t ω) - fStar t) ∂μP ≤ ∫ ω, R ω ∂μP :=
    integral_mono hr_int hR_int hpoint
  have hR_eval : ∫ ω, R ω ∂μP =
      ζ ^ t * ∫ ω, (f 0 (x 0 ω) - fStar 0) ∂μP +
        ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
          (1 / (2 * L) * ∫ ω, ‖e (τ - 1) ω‖ ^ 2 ∂μP + totalVariation f D fStar τ) := by
    dsimp only [R]
    rw [integral_add h0_int hsum_int, integral_const_mul, integral_finset_sum' _ hterm_int]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [integral_const_mul,
      integral_add ((he (τ - 1)).integrable_sq.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  exact hint_le.trans_eq hR_eval

/-- **Theorem 3.1(2) — High-probability regret bound for stochastic OGD** (Eq. (12)):
for `0 < K'` and `0 < δ ≤ 2 * exp (-θ)`, with probability at least `1 - δ`,
`f t (x t ω) - fStar t ≤ Real.log (2 * δ⁻¹) ^ (2 * θ) * (Real.exp 1 / θ) ^ (2 * θ) * K'`. -/
theorem ogd_high_prob_regret_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω} [IsProbabilityMeasure μP]
    {D : Set H} {L μ θ r0Bound : ℝ} {f : ℕ → H → ℝ} {grad : ℕ → H → H} {fStar : ℕ → ℝ}
    {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hbdd : ∀ t, BddAbove (pointwiseVariation f t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hogd : IsStochasticOGD D L grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (hr0 : ∀ ω, f 0 (x 0 ω) - fStar 0 ≤ r0Bound)
    (t : ℕ)
    (hK' : 0 < (1 - μ / L) ^ t * r0Bound +
      ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
        (4 ^ θ / (2 * L) * K (τ - 1) ^ 2 + totalVariation f D fStar τ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 2 * Real.exp (-θ)) :
    1 - δ ≤ μP.real {ω | f t (x t ω) - fStar t ≤
      Real.log (2 * δ⁻¹) ^ (2 * θ) * (Real.exp 1 / θ) ^ (2 * θ) *
        ((1 - μ / L) ^ t * r0Bound +
          ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
            (4 ^ θ / (2 * L) * K (τ - 1) ^ 2 + totalVariation f D fStar τ))} := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μP
  have ω0 : Ω := Classical.arbitrary Ω
  have hL : 0 < L := (hf 0).pos
  have hθ : 0 < θ := (he 0).theta_pos
  have hD_ne : D.Nonempty := ⟨x 0 ω0, hogd.1 0 ω0⟩
  set ζ : ℝ := 1 - μ / L
  set κ : ℝ := ζ ^ t * r0Bound + ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) * totalVariation f D fStar τ
  have hκ_nonneg : 0 ≤ κ := by
    have hpl_0 := (isPolyakLojasiewiczOn_iff D μ (fStar 0) (f 0) (grad 0)).mp (hpl 0)
    have hr0_nonneg : 0 ≤ r0Bound :=
      (sub_nonneg.mpr (hpl_0.2 (x 0 ω0) (hogd.1 0 ω0)).1).trans (hr0 ω0)
    refine add_nonneg (mul_nonneg (pow_nonneg hζ t) hr0_nonneg) (Finset.sum_nonneg fun τ _ ↦ ?_)
    exact mul_nonneg (pow_nonneg hζ _) (totalVariation_nonneg hD_ne (hbdd τ))
  set U : Ω → ℝ := fun ω ↦
    κ + ∑ τ ∈ Finset.Icc 1 t, (ζ ^ (t - τ) * (1 / (2 * L))) * (‖e (τ - 1) ω‖ ^ 2)
  set K_sum : ℝ :=
    ∑ τ ∈ Finset.Icc 1 t, (ζ ^ (t - τ) * (1 / (2 * L))) * (4 ^ θ * K (τ - 1) ^ 2)
  have hU_subW : IsSubWeibullMoment U μP (2 * θ) (κ + K_sum) :=
    isSubWeibullMoment_const_add_sum (mul_pos two_pos hθ) hκ_nonneg
      (fun τ ↦ (he (τ - 1)).sq)
      (fun τ ↦ mul_nonneg (pow_nonneg hζ _) (by positivity))
      (Finset.Icc 1 t)
  have hK'_eq : κ + K_sum =
      ζ ^ t * r0Bound +
        ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
          (4 ^ θ / (2 * L) * K (τ - 1) ^ 2 + totalVariation f D fStar τ) := by
    dsimp only [κ, K_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    ring
  rw [← hK'_eq] at hK' ⊢
  have hδ' : δ ≤ 2 * Real.exp (-(2 * θ / 2)) := by
    simpa [mul_div_cancel_left₀ θ two_ne_zero] using hδ
  have hprob := hU_subW.prob_abs_le hK' hδ0 hδ'
  have hexp_simpl : (2 * Real.exp 1 / (2 * θ)) ^ (2 * θ) = (Real.exp 1 / θ) ^ (2 * θ) := by
    congr 1
    field_simp
  rw [hexp_simpl] at hprob
  refine hprob.trans (measureReal_mono (ofPred_subset_ofPred.mpr fun ω hle ↦ ?_))
  have hr_unravel := ogd_regret_unravel_le hf hconv hpl hbdd hζ (fun k ↦ hogd.1 k ω)
    (fun k ↦ hogd.2 k ω) t
  have hr_le_U : f t (x t ω) - fStar t ≤ U ω := by
    have hsplit : κ + ∑ τ ∈ Finset.Icc 1 t, (ζ ^ (t - τ) * (1 / (2 * L))) * ‖e (τ - 1) ω‖ ^ 2 =
        ζ ^ t * r0Bound +
          ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
            (1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + totalVariation f D fStar τ) := by
      dsimp only [κ]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    dsimp only [U]
    rw [hsplit]
    have h0 := mul_le_mul_of_nonneg_left (hr0 ω) (pow_nonneg hζ t)
    linarith
  have hpl_t := (isPolyakLojasiewiczOn_iff D μ (fStar t) (f t) (grad t)).mp (hpl t)
  have hU_nonneg : 0 ≤ U ω :=
    (sub_nonneg.mpr (hpl_t.2 (x t ω) (hogd.1 t ω)).1).trans hr_le_U
  rw [abs_of_nonneg hU_nonneg] at hle
  exact hr_le_U.trans (hle.trans_eq (by ring))

/-- **Theorem 3.1(2) for `θ ≤ log 2` and unrestricted `δ ∈ (0, 1)`** (covering sub-Gaussian
gradient noise `θ = 1/2`): holds for every `δ ∈ (0, 1)`. -/
theorem ogd_high_prob_regret_le_of_theta_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {D : Set H} {L μ θ r0Bound : ℝ} {f : ℕ → H → ℝ}
    {grad : ℕ → H → H} {fStar : ℕ → ℝ} {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hbdd : ∀ t, BddAbove (pointwiseVariation f t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hogd : IsStochasticOGD D L grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (hθ : θ ≤ Real.log 2)
    (hr0 : ∀ ω, f 0 (x 0 ω) - fStar 0 ≤ r0Bound)
    (t : ℕ)
    (hK' : 0 < (1 - μ / L) ^ t * r0Bound +
      ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
        (4 ^ θ / (2 * L) * K (τ - 1) ^ 2 + totalVariation f D fStar τ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μP.real {ω | f t (x t ω) - fStar t ≤
      Real.log (2 * δ⁻¹) ^ (2 * θ) * (Real.exp 1 / θ) ^ (2 * θ) *
        ((1 - μ / L) ^ t * r0Bound +
          ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
            (4 ^ θ / (2 * L) * K (τ - 1) ^ 2 + totalVariation f D fStar τ))} := by
  refine ogd_high_prob_regret_le hf hconv hpl hbdd hζ hogd he hr0 t hK' hδ0 ?_
  have hexp : (2 : ℝ)⁻¹ ≤ Real.exp (-θ) := by
    calc (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos]
      _ ≤ Real.exp (-θ) := Real.exp_le_exp.mpr (neg_le_neg hθ)
  linarith

end ConvergenceTheorems

section AsymptoticAndRemarks

/-- Geometric sum `∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) = (L / μ) * (1 - (1 - μ / L) ^ t)`
for `0 < μ` and `0 < L`. -/
theorem sum_Icc_one_sub_div_pow {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (t : ℕ) :
    ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) = (L / μ) * (1 - (1 - μ / L) ^ t) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), tsub_self, pow_zero]
    have hshift : ∑ τ ∈ Finset.Icc 1 n, (1 - μ / L) ^ (n + 1 - τ) =
        (1 - μ / L) * ∑ τ ∈ Finset.Icc 1 n, (1 - μ / L) ^ (n - τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτ_le : τ ≤ n := (Finset.mem_Icc.mp hτ).2
      rw [show n + 1 - τ = (n - τ) + 1 by omega, pow_succ']
    rw [hshift, ih, pow_succ']
    field_simp [hL.ne', hμ.ne']
    ring

/-- **Finite-horizon geometric envelope for expected regret**:
when `∫ ω, ‖e t ω‖ ^ 2 ∂μP ≤ eBar` and `totalVariation f D fStar t ≤ ψBar` for all `t`,
`∫ ω, (f t (x t ω) - fStar t) ∂μP ≤ (1 - μ / L) ^ t * ∫ ω, (f 0 (x 0 ω) - fStar 0) ∂μP +
  (1 - (1 - μ / L) ^ t) * (1 / (2 * μ) * eBar + L / μ * ψBar)`. -/
theorem ogd_expected_regret_envelope_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {D : Set H} {L μ θ eBar ψBar : ℝ} {f : ℕ → H → ℝ}
    {grad : ℕ → H → H} {fStar : ℕ → ℝ} {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hbdd : ∀ t, BddAbove (pointwiseVariation f t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hogd : IsStochasticOGD D L grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (heBar : ∀ t, ∫ ω, ‖e t ω‖ ^ 2 ∂μP ≤ eBar)
    (hψBar : ∀ t, totalVariation f D fStar t ≤ ψBar)
    (hr0 : Integrable (fun ω ↦ f 0 (x 0 ω) - fStar 0) μP)
    (hmeas : ∀ t, AEStronglyMeasurable (fun ω ↦ f t (x t ω)) μP) (t : ℕ) :
    ∫ ω, (f t (x t ω) - fStar t) ∂μP ≤
      (1 - μ / L) ^ t * ∫ ω, (f 0 (x 0 ω) - fStar 0) ∂μP +
        (1 - (1 - μ / L) ^ t) * (1 / (2 * μ) * eBar + L / μ * ψBar) := by
  have hL : 0 < L := (hf 0).pos
  have hμ : 0 < μ := ((isPolyakLojasiewiczOn_iff D μ (fStar 0) (f 0) (grad 0)).mp (hpl 0)).1
  have h1 := ogd_expected_regret_le hf hconv hpl hbdd hζ hogd he hr0 hmeas t
  have hsum_le :
      ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
        (1 / (2 * L) * ∫ ω, ‖e (τ - 1) ω‖ ^ 2 ∂μP + totalVariation f D fStar τ) ≤
      (∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ)) * (1 / (2 * L) * eBar + ψBar) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hζ _)
    exact add_le_add (mul_le_mul_of_nonneg_left (heBar (τ - 1)) (by positivity)) (hψBar τ)
  rw [sum_Icc_one_sub_div_pow hL hμ t] at hsum_le
  have hcoeff : (L / μ * (1 - (1 - μ / L) ^ t)) * (1 / (2 * L) * eBar + ψBar) =
      (1 - (1 - μ / L) ^ t) * (1 / (2 * μ) * eBar + L / μ * ψBar) := by
    field_simp [hL.ne', hμ.ne']
  linarith

/-- **Corollary 3.2 (repaired in expectation)** (Eq. (13)): as `t → ∞`,
`Filter.limsup (fun t ↦ ∫ ω, (f t (x t ω) - fStar t) ∂μP) atTop ≤
  1 / (2 * μ) * eBar + L / μ * ψBar`. -/
theorem ogd_limsup_expected_regret_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {D : Set H} {L μ θ eBar ψBar : ℝ} {f : ℕ → H → ℝ}
    {grad : ℕ → H → H} {fStar : ℕ → ℝ} {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hbdd : ∀ t, BddAbove (pointwiseVariation f t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hogd : IsStochasticOGD D L grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (heBar : ∀ t, ∫ ω, ‖e t ω‖ ^ 2 ∂μP ≤ eBar)
    (hψBar : ∀ t, totalVariation f D fStar t ≤ ψBar)
    (hr0 : Integrable (fun ω ↦ f 0 (x 0 ω) - fStar 0) μP)
    (hmeas : ∀ t, AEStronglyMeasurable (fun ω ↦ f t (x t ω)) μP) :
    Filter.limsup (fun t ↦ ∫ ω, (f t (x t ω) - fStar t) ∂μP) atTop ≤
      1 / (2 * μ) * eBar + L / μ * ψBar := by
  have hL : 0 < L := (hf 0).pos
  have hμ : 0 < μ := ((isPolyakLojasiewiczOn_iff D μ (fStar 0) (f 0) (grad 0)).mp (hpl 0)).1
  set ζ : ℝ := 1 - μ / L
  have hζ_lt : ζ < 1 := by
    have hdiv : 0 < μ / L := div_pos hμ hL
    dsimp only [ζ]; linarith
  set C0 : ℝ := ∫ ω, (f 0 (x 0 ω) - fStar 0) ∂μP
  set B : ℝ := 1 / (2 * μ) * eBar + L / μ * ψBar
  set env : ℕ → ℝ := fun t ↦ ζ ^ t * C0 + (1 - ζ ^ t) * B
  have hlim : Tendsto env atTop (𝓝 B) := by
    have hpow : Tendsto (fun t : ℕ ↦ ζ ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hζ hζ_lt
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - ζ ^ t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    simpa [env] using (hpow.mul_const C0).add (h1.mul_const B)
  have hbdd_below : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ∫ ω, (f t (x t ω) - fStar t) ∂μP) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) (Eventually.of_forall fun t ↦ ?_)
    have hpl_t := (isPolyakLojasiewiczOn_iff D μ (fStar t) (f t) (grad t)).mp (hpl t)
    exact integral_nonneg fun ω ↦ sub_nonneg.mpr (hpl_t.2 (x t ω) (hogd.1 t ω)).1
  have hle_env : ∀ t, ∫ ω, (f t (x t ω) - fStar t) ∂μP ≤ env t :=
    ogd_expected_regret_envelope_le hf hconv hpl hbdd hζ hogd he heBar hψBar hr0 hmeas
  exact (limsup_le_limsup (Eventually.of_forall hle_env) hbdd_below hlim.isBoundedUnder_le).trans_eq
    hlim.limsup_eq

/-- **Corollary 3.2 (repaired almost-sure version under bounded noise)**: when `‖e t ω‖ ^ 2 ≤ eBar`
holds almost surely for all `t`, `limsup_{t → ∞} r_t(ω) ≤ 1 / (2 * μ) * eBar + L / μ * ψBar`
almost surely. -/
theorem ogd_ae_limsup_regret_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {D : Set H} {L μ eBar ψBar : ℝ} {f : ℕ → H → ℝ}
    {grad : ℕ → H → H} {fStar : ℕ → ℝ} {x e : ℕ → Ω → H}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hbdd : ∀ t, BddAbove (pointwiseVariation f t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hogd : IsStochasticOGD D L grad x e)
    (heBar : ∀ᵐ ω ∂μP, ∀ t, ‖e t ω‖ ^ 2 ≤ eBar)
    (hψBar : ∀ t, totalVariation f D fStar t ≤ ψBar) :
    ∀ᵐ ω ∂μP, Filter.limsup (fun t ↦ f t (x t ω) - fStar t) atTop ≤
      1 / (2 * μ) * eBar + L / μ * ψBar := by
  have hL : 0 < L := (hf 0).pos
  have hμ : 0 < μ := ((isPolyakLojasiewiczOn_iff D μ (fStar 0) (f 0) (grad 0)).mp (hpl 0)).1
  set ζ : ℝ := 1 - μ / L
  have hζ_lt : ζ < 1 := by
    have hdiv : 0 < μ / L := div_pos hμ hL
    dsimp only [ζ]; linarith
  set B : ℝ := 1 / (2 * μ) * eBar + L / μ * ψBar
  filter_upwards [heBar] with ω hω
  set C0 : ℝ := f 0 (x 0 ω) - fStar 0
  set env : ℕ → ℝ := fun t ↦ ζ ^ t * C0 + (1 - ζ ^ t) * B
  have hlim : Tendsto env atTop (𝓝 B) := by
    have hpow : Tendsto (fun t : ℕ ↦ ζ ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hζ hζ_lt
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - ζ ^ t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    simpa [env] using (hpow.mul_const C0).add (h1.mul_const B)
  have hbdd_below : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ f t (x t ω) - fStar t) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) (Eventually.of_forall fun t ↦ ?_)
    have hpl_t := (isPolyakLojasiewiczOn_iff D μ (fStar t) (f t) (grad t)).mp (hpl t)
    exact sub_nonneg.mpr (hpl_t.2 (x t ω) (hogd.1 t ω)).1
  have hle_env : ∀ t, f t (x t ω) - fStar t ≤ env t := by
    intro t
    have h1 := ogd_regret_unravel_le hf hconv hpl hbdd hζ (fun k ↦ hogd.1 k ω)
      (fun k ↦ hogd.2 k ω) t
    have hsum_le :
        ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
          (1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + totalVariation f D fStar τ) ≤
        (∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ)) * (1 / (2 * L) * eBar + ψBar) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hζ _)
      exact add_le_add (mul_le_mul_of_nonneg_left (hω (τ - 1)) (by positivity)) (hψBar τ)
    rw [sum_Icc_one_sub_div_pow hL hμ t] at hsum_le
    have hcoeff : (L / μ * (1 - ζ ^ t)) * (1 / (2 * L) * eBar + ψBar) = (1 - ζ ^ t) * B := by
      dsimp only [B]
      field_simp [hL.ne', hμ.ne']
    dsimp only [env, C0]
    linarith
  exact (limsup_le_limsup (Eventually.of_forall hle_env) hbdd_below hlim.isBoundedUnder_le).trans_eq
    hlim.limsup_eq

/-- **Remark 1 — High-probability regret bound for static optimization** (Eq. (14)):
when `f t = f 0` and `fStar t = fStar 0` for all `t`, the temporal
variability terms `ψ_τ` vanish identically. -/
theorem ogd_static_high_prob_regret_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {D : Set H} {L μ θ r0Bound : ℝ} {f : ℕ → H → ℝ}
    {grad : ℕ → H → H} {fStar : ℕ → ℝ} {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hstatic_f : ∀ t, f t = f 0) (hstatic_fStar : ∀ t, fStar t = fStar 0)
    (hζ : 0 ≤ 1 - μ / L)
    (hogd : IsStochasticOGD D L grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (hr0 : ∀ ω, f 0 (x 0 ω) - fStar 0 ≤ r0Bound)
    (t : ℕ)
    (hK' : 0 < (1 - μ / L) ^ t * r0Bound +
      ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) * (4 ^ θ / (2 * L) * K (τ - 1) ^ 2))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 2 * Real.exp (-θ)) :
    1 - δ ≤ μP.real {ω | f 0 (x t ω) - fStar 0 ≤
      Real.log (2 * δ⁻¹) ^ (2 * θ) * (Real.exp 1 / θ) ^ (2 * θ) *
        ((1 - μ / L) ^ t * r0Bound +
          ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) * (4 ^ θ / (2 * L) * K (τ - 1) ^ 2))} := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μP
  have hD_ne : D.Nonempty := ⟨x 0 (Classical.arbitrary Ω), hogd.1 0 _⟩
  have hbdd : ∀ k, BddAbove (pointwiseVariation f k '' D) := fun k ↦ by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    simp [pointwiseVariation_def, hstatic_f k, hstatic_f (k - 1)]
  have hψ0 : ∀ k, totalVariation f D fStar k = 0 := fun k ↦
    totalVariation_eq_zero_of_static hD_ne hstatic_f hstatic_fStar k
  have hprob := ogd_high_prob_regret_le hf hconv hpl hbdd hζ hogd he hr0 t
    (by simpa [hψ0] using hK') hδ0 hδ
  simpa [hstatic_f t, hstatic_fStar t, hψ0] using hprob

/-- **Remark 2 — Alternative expected regret bound via pointwise temporal variation** (Eq. (15)):
replaces `ψ_τ` by `∫ ω, pointwiseTotalVariation f fStar τ (x τ ω) ∂μP`. -/
theorem ogd_expected_regret_pointwise_variation_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {D : Set H} {L μ θ : ℝ} {f : ℕ → H → ℝ} {grad : ℕ → H → H}
    {fStar : ℕ → ℝ} {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hζ : 0 ≤ 1 - μ / L)
    (hogd : IsStochasticOGD D L grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (hr_int : ∀ k, Integrable (fun ω ↦ f k (x k ω) - fStar k) μP)
    (hψ_int : ∀ k, Integrable (fun ω ↦ pointwiseTotalVariation f fStar k (x k ω)) μP)
    (t : ℕ) :
    ∫ ω, (f t (x t ω) - fStar t) ∂μP ≤
      (1 - μ / L) ^ t * ∫ ω, (f 0 (x 0 ω) - fStar 0) ∂μP +
        ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
          (1 / (2 * L) * ∫ ω, ‖e (τ - 1) ω‖ ^ 2 ∂μP +
            ∫ ω, pointwiseTotalVariation f fStar τ (x τ ω) ∂μP) := by
  set ζ : ℝ := 1 - μ / L
  set R : Ω → ℝ := fun ω ↦
    ζ ^ t * (f 0 (x 0 ω) - fStar 0) +
      ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
        (1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + pointwiseTotalVariation f fStar τ (x τ ω))
  have hpoint : ∀ ω, f t (x t ω) - fStar t ≤ R ω := fun ω ↦
    linear_recurrence_unravel (r := fun k ↦ f k (x k ω) - fStar k)
      (a := fun τ ↦ 1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + pointwiseTotalVariation f fStar τ (x τ ω))
      hζ (fun k ↦ by
        have hstep := ogd_regret_step_pointwise_le hf hconv hpl (fun j ↦ hogd.1 j ω)
          (fun j ↦ hogd.2 j ω) k
        simp only [Nat.add_sub_cancel]
        dsimp only [ζ]
        exact hstep.trans_eq (add_assoc _ _ _)) t
  have hterm_int : ∀ τ ∈ Finset.Icc 1 t, Integrable
      (fun ω ↦ ζ ^ (t - τ) *
        (1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + pointwiseTotalVariation f fStar τ (x τ ω))) μP :=
    fun τ _ ↦ (((he (τ - 1)).integrable_sq.const_mul _).add (hψ_int τ)).const_mul _
  have h0_int : Integrable (fun ω ↦ ζ ^ t * (f 0 (x 0 ω) - fStar 0)) μP := (hr_int 0).const_mul _
  have hsum_int : Integrable (fun ω ↦ ∑ τ ∈ Finset.Icc 1 t,
      ζ ^ (t - τ) *
        (1 / (2 * L) * ‖e (τ - 1) ω‖ ^ 2 + pointwiseTotalVariation f fStar τ (x τ ω))) μP :=
    integrable_finset_sum' _ hterm_int
  have hR_int : Integrable R μP := h0_int.add hsum_int
  have hint_le := integral_mono (hr_int t) hR_int hpoint
  have hR_eval : ∫ ω, R ω ∂μP =
      ζ ^ t * ∫ ω, (f 0 (x 0 ω) - fStar 0) ∂μP +
        ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
          (1 / (2 * L) * ∫ ω, ‖e (τ - 1) ω‖ ^ 2 ∂μP +
            ∫ ω, pointwiseTotalVariation f fStar τ (x τ ω) ∂μP) := by
    dsimp only [R]
    rw [integral_add h0_int hsum_int, integral_const_mul, integral_finset_sum' _ hterm_int]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [integral_const_mul,
      integral_add ((he (τ - 1)).integrable_sq.const_mul _) (hψ_int τ),
      integral_const_mul]
  exact hint_le.trans_eq hR_eval

end AsymptoticAndRemarks

section ErrorModelsAndErrata

/-- **Section 3.2 multiplicative gradient error model**: if
`e t ω = ξ t ω • grad t (x t ω)` where `|ξ t ·| ~ subW(θ, K t)` and `‖grad t (x t ω)‖ ≤ G`
(`G ≥ 0`), then `‖e t ·‖ ~ subW(θ, G * K t)`. -/
theorem ogd_multiplicative_error_subWeibull {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {grad : ℕ → H → H} {x : ℕ → Ω → H} {ξ : ℕ → Ω → ℝ} {θ G : ℝ} {K : ℕ → ℝ}
    (hG : 0 ≤ G) (hgrad : ∀ t ω, ‖grad t (x t ω)‖ ≤ G)
    (hξ : ∀ t, IsSubWeibullMoment (fun ω ↦ |ξ t ω|) μP θ (K t))
    (hmeas : ∀ t, AEStronglyMeasurable (fun ω ↦ ‖ξ t ω • grad t (x t ω)‖) μP) :
    HasSubWeibullGradNoise (fun t ω ↦ ξ t ω • grad t (x t ω)) μP θ (fun t ↦ G * K t) := by
  intro t
  have hmul : IsSubWeibullMoment (fun ω ↦ G * |ξ t ω|) μP θ (G * K t) := by
    simpa [abs_of_nonneg hG] using (hξ t).const_mul G
  refine (isSubWeibullMoment_iff _ _ _ _).mpr
    ⟨hmul.theta_pos, hmul.scale_nonneg, hmeas t, fun p hp ↦ ?_⟩
  have hdom : eLpNorm (fun ω ↦ ‖ξ t ω • grad t (x t ω)‖) (ENNReal.ofReal p) μP ≤
      eLpNorm (fun ω ↦ G * |ξ t ω|) (ENNReal.ofReal p) μP := by
    refine eLpNorm_mono (hmeas t) fun ω ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (mul_nonneg hG (abs_nonneg _)),
      norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgrad t ω) (abs_nonneg _)
  exact hdom.trans (hmul.eLpNorm_le hp)

/-- **Counterexample for Lemma 2.4 (Eq. (8))**:
for deterministic `X ≡ 1`, `θ = 10`, `K = 1`, `δ = 1/2`, `X ~ subW(10, 1)` holds on a probability
space and `0 < δ < 1`, yet `1 * log(2 * δ⁻¹) ^ 10 * (2 * exp 1 / 10) ^ 10 < 1 = |X|`, so the
high-probability event has measure `0 < 1 - δ`. -/
theorem erratum_lemma4_counterexample :
    ∃ (X : Unit → ℝ) (θ K δ : ℝ),
      IsSubWeibullMoment X (Measure.dirac ()) θ K ∧
      0 < K ∧ 0 < δ ∧ δ < 1 ∧
      (Measure.dirac ()).real
        {ω | |X ω| ≤ K * Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ} < 1 - δ := by
  refine ⟨fun _ ↦ 1, 10, 1, 1 / 2, ?_, zero_lt_one, by norm_num, by norm_num, ?_⟩
  · simpa using
      isSubWeibullMoment_const (μ := Measure.dirac ()) (1 : ℝ) (by norm_num : (0 : ℝ) < 10)
  · have hlog4 : Real.log (2 * (1 / 2 : ℝ)⁻¹) = Real.log 4 := by norm_num
    have hexp1_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog_lt : Real.log 4 < 3 / 2 := by
      have hexp4 : (4 : ℝ) < Real.exp (3 / 2) := by
        have hsq : (Real.exp (3 / 2)) ^ (2 : ℕ) = (Real.exp 1) ^ (3 : ℕ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          norm_num
        have hpos : 0 ≤ Real.exp (3 / 2) := (Real.exp_pos _).le
        nlinarith [sq_nonneg (Real.exp 1)]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4
    have hexp1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hbase_lt : Real.log 4 * (2 * Real.exp 1 / 10) < 1 := by
      have hpos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    have hpow_lt : 1 * Real.log (2 * (1 / 2 : ℝ)⁻¹) ^ (10 : ℝ) *
        (2 * Real.exp 1 / 10) ^ (10 : ℝ) < 1 := by
      rw [hlog4, one_mul, ← Real.mul_rpow (Real.log_nonneg (by norm_num)) (by positivity)]
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_lt_one₀ (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) hbase_lt
        (by norm_num)
    have hempty : {ω : Unit | |(1 : ℝ)| ≤ 1 * Real.log (2 * (1 / 2 : ℝ)⁻¹) ^ (10 : ℝ) *
        (2 * Real.exp 1 / 10) ^ (10 : ℝ)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, abs_one, mem_empty_iff_false, iff_false, not_le]
      exact hpow_lt
    rw [hempty, measureReal_empty]
    norm_num

/-- **Counterexample for Corollary 3.2 (Eq. (13))**:
on `Bool` with fair probability measure `(1/2) • dirac true + (1/2) • dirac false`, for the static
quadratic `f_t(x) = x ^ 2 / 2` on `ℝ` (`L = 1`, `μ = 1`, `x_0 = 0`, `e_t(true) = 1`,
`e_t(false) = 0`), all hypotheses of Theorem 3.1 hold with `sup_t ∫ ω, ‖e_t ω‖ ^ 2 ∂μP = 1/2` and
`supTotalVariation = 0`, so the claimed asymptotic bound is `1/4`, yet on `{true}` (which has
probability `1/2 > 0`) we have `r_t(true) = 1/2` for all `t ≥ 1`, refuting almost-sure
convergence `limsup_{t → ∞} r_t ≤ 1/4` a.s. -/
theorem erratum_corollary1_counterexample :
    ∃ (μP : Measure Bool) (_ : IsProbabilityMeasure μP)
      (f : ℕ → ℝ → ℝ) (grad : ℕ → ℝ → ℝ) (fStar : ℕ → ℝ)
      (x e : ℕ → Bool → ℝ) (K : ℕ → ℝ),
      (∀ t, HasSmoothGradOn Set.univ 1 (f t) (grad t)) ∧
      (∀ t, IsPolyakLojasiewiczOn Set.univ 1 (fStar t) (f t) (grad t)) ∧
      IsStochasticOGD Set.univ 1 grad x e ∧
      HasSubWeibullGradNoise e μP 1 K ∧
      (∀ t, ∫ ω, ‖e t ω‖ ^ 2 ∂μP ≤ 1 / 2) ∧
      supTotalVariation f Set.univ fStar = 0 ∧
      0 < μP.real {ω | 1 / (2 * (1 : ℝ)) * (1 / 2) + 1 / 1 * 0 <
        Filter.limsup (fun t ↦ f t (x t ω) - fStar t) atTop} := by
  let μP : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure μP := by
    refine ⟨?_⟩
    simp [μP, ENNReal.inv_two_add_inv_two]
  let f : ℕ → ℝ → ℝ := fun _ z ↦ z ^ 2 / 2
  let grad : ℕ → ℝ → ℝ := fun _ z ↦ z
  let fStar : ℕ → ℝ := fun _ ↦ 0
  let e : ℕ → Bool → ℝ := fun _ ω ↦ if ω then 1 else 0
  let x : ℕ → Bool → ℝ := fun t ω ↦ if t = 0 then 0 else if ω then -1 else 0
  let K : ℕ → ℝ := fun _ ↦ 1
  refine ⟨μP, hprob, f, grad, fStar, x, e, K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simpa [f, grad] using hasSmoothGradOn_half_norm_sq_sub (Set.univ : Set ℝ) (0 : ℝ)
  · intro t
    simpa [f, grad, fStar] using isPolyakLojasiewiczOn_half_norm_sq_sub (Set.univ : Set ℝ) (0 : ℝ)
  · refine ⟨fun _ _ ↦ trivial, fun t ω ↦ ?_⟩
    cases ω <;> cases t <;> simp [x, grad, e]
  · intro t
    have hdom : IsSubWeibullMoment (fun _ : Bool ↦ (1 : ℝ)) μP 1 1 := by
      simpa using isSubWeibullMoment_const (μ := μP) (1 : ℝ) zero_lt_one
    have haesm : AEStronglyMeasurable (fun ω ↦ ‖e t ω‖) μP :=
      (measurable_of_countable _).aestronglyMeasurable
    refine (isSubWeibullMoment_iff _ _ _ _).mpr ⟨zero_lt_one, zero_le_one, haesm, fun p hp ↦ ?_⟩
    refine (eLpNorm_mono haesm fun ω ↦ ?_).trans (hdom.eLpNorm_le hp)
    cases ω <;> simp [e]
  · intro t
    have hint : ∫ ω, ‖e t ω‖ ^ 2 ∂μP = 1 / 2 := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [μP, e, Measure.real]
    linarith
  · have h0 : ∀ t, totalVariation f Set.univ fStar t = 0 := fun t ↦
      totalVariation_eq_zero_of_static Set.univ_nonempty (fun _ ↦ rfl) (fun _ ↦ rfl) t
    have hrng : Set.range (totalVariation f Set.univ fStar) = {0} := by
      ext v
      simp only [Set.mem_range, h0, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [supTotalVariation_def, hrng, csSup_singleton]
  · have htrue_mem : true ∈ {ω : Bool | 1 / (2 * (1 : ℝ)) * (1 / 2) + 1 / 1 * 0 <
        Filter.limsup (fun t ↦ f t (x t ω) - fStar t) atTop} := by
      simp only [mem_ofPred_eq]
      have hev : ∀ᶠ t : ℕ in atTop, f t (x t true) - fStar t = 1 / 2 := by
        refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
        have ht0 : t ≠ 0 := by omega
        simp [f, x, fStar, ht0]
      rw [limsup_congr hev, limsup_const]
      norm_num
    have hsub : ({true} : Set Bool) ⊆ {ω : Bool | 1 / (2 * (1 : ℝ)) * (1 / 2) + 1 / 1 * 0 <
        Filter.limsup (fun t ↦ f t (x t ω) - fStar t) atTop} :=
      Set.singleton_subset_iff.mpr htrue_mem
    have hmeas_true : μP.real {true} = 1 / 2 := by
      simp [μP, Measure.real]
    have hle := measureReal_mono (μ := μP) hsub
    linarith

end ErrorModelsAndErrata

end Papers.arxiv_2108_03285

end
