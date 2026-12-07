module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification and testing in a stochastic block model with two unequal communities",
   arXiv:2105.08478 (v2), https://arxiv.org/abs/2105.08478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2105_08478.BayesianModel
public import Papers.arxiv_2105_08478.HierarchicalPriors

import Papers.arxiv_2105_08478.PriorRatioBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beta-Bernoulli Prior and Unified Square-Root Prior-Ratio Bounds

Completes `IsPosPrior` instances for hierarchical priors, formalizes the Beta-Bernoulli
hierarchical prior on $\Theta_n$ along with its mixture integral formula,
normalization, uniform-`r` (`α = β = 1`) specialization, repaired `(2 e)^n` ratio bound,
closed-form `n = 2` ratio identity, and sharpness counterexamples (`0 < α, β < 1` and
`n < α + β - 2`), and introduces the unified square-root prior-ratio bound
`HasPriorSqrtRatioBound` instantiated across all prior families (`arXiv:2105.08478v2`) under
standard Lean axioms.

## Main declarations

- **Positivity completions**: `isPosPrior_hierarchicalPrior`, `isPosPrior_bernoulliPrior`,
  `isPosPrior_uniformSizePrior`.
- **Beta-Bernoulli hierarchical prior**: `betaPrior`, `betaPrior_def`,
  `betaStratumWeight`, `betaStratumWeight_def`, `betaPrior_eq_hierarchicalPrior`,
  `betaPrior_eq_integral`, `betaStratumWeight_eq_integral`, `sum_betaPrior`, `betaPrior_pos`,
  `isPosPrior_betaPrior`, `betaPrior_one_one`, `betaPrior_ratio_le`, `betaPrior_ratio_le_exp`,
  `eventually_betaPrior_ratio_le`, `betaPrior_two_symm_ratio`,
  `betaPrior_ratio_counterexample_of_lt_one`, `betaPrior_ratio_counterexample_of_gt_n`.
- **Unified square-root prior-ratio bound**: `HasPriorSqrtRatioBound`,
  `hasPriorSqrtRatioBound_def`, `hasPriorSqrtRatioBound_iff`,
  `hasPriorSqrtRatioBound_of_ratio_le`, `hasPriorSqrtRatioBound_mono`,
  `hasPriorSqrtRatioBound_bernoulliPrior_half`, `hasPriorSqrtRatioBound_bernoulliPrior`,
  `hasPriorSqrtRatioBound_bernoulliPrior_of_le_exp`, `hasPriorSqrtRatioBound_betaPrior`,
  `eventually_hasPriorSqrtRatioBound_betaPrior`, `hasPriorSqrtRatioBound_uniformSizePrior`.

## Source correspondence

- `withmorepriors.tex`, Section 3, Sections 4–6 (unified square-root prior-ratio hypothesis),
  and Appendix C.6, `arXiv:2105.08478v2`.

## Formalization Notes

- Beta-ratio parameter domain in Lemma D.6 (`withmorepriors.tex:2777-2792`,
  `arXiv:2105.08478v2`): the `(2 e)^n` ratio bound is stated for `α, β > 0` and
  `n ≥ α + β - 2`, whereas it fails for `0 < α, β < 1`
  (`betaPrior_ratio_counterexample_of_lt_one`, `n = 2`, `α = β = 1 / 100`) and requires
  `1 ≤ α, β` alongside `α + β - 2 ≤ n` (`betaPrior_ratio_le`). The `n ≥ α + β - 2` threshold is
  also indispensable when `1 ≤ α, β` (`betaPrior_ratio_counterexample_of_gt_n`, `n = 2`,
  `α = 100`, `β = 1`).
-/

public section

namespace Papers.arxiv_2105_08478

/-! ### `IsPosPrior` Completions for Hierarchical Priors -/

/-- A hierarchical prior with strictly positive class-size weights summing to `1` on
`{0, ..., ⌊n / 2⌋}` is a strictly positive prior on $\Theta_n$. -/
theorem isPosPrior_hierarchicalPrior {n : ℕ} {w : ℕ → ℝ} (hw_pos : ∀ m ≤ n / 2, 0 < w m)
    (hw_sum : ∑ m ∈ Finset.range (n / 2 + 1), w m = 1) :
    IsPosPrior (hierarchicalPrior n w) :=
  isPosPrior_iff.mpr ⟨fun θ ↦ hierarchicalPrior_pos hw_pos θ,
    (sum_hierarchicalPrior n w).trans hw_sum⟩

/-- For `1 ≤ n` and `r ∈ (0, 1)`, `bernoulliPrior n r` is a strictly positive prior on
$\Theta_n$. -/
theorem isPosPrior_bernoulliPrior {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    IsPosPrior (bernoulliPrior n r) :=
  isPosPrior_iff.mpr ⟨fun θ ↦ bernoulliPrior_pos hr θ, sum_bernoulliPrior hn r⟩

/-- `uniformSizePrior n` is a strictly positive prior on $\Theta_n$. -/
theorem isPosPrior_uniformSizePrior (n : ℕ) : IsPosPrior (uniformSizePrior n) :=
  isPosPrior_iff.mpr ⟨uniformSizePrior_pos n, sum_uniformSizePrior n⟩

/-! ### Section 3: Beta-Bernoulli Hierarchical Prior -/

/-- Beta-Bernoulli hierarchical prior on $\Theta_n$ with hyperparameters `α, β > 0`. -/
noncomputable def betaPrior (n : ℕ) (α β : ℝ) (θ : ParamSpace n) : ℝ :=
  (ProbabilityTheory.beta (classOneSize θ.1 + α) ((n - classOneSize θ.1 : ℕ) + β) +
      ProbabilityTheory.beta ((n - classOneSize θ.1 : ℕ) + α) (classOneSize θ.1 + β)) /
    ProbabilityTheory.beta α β

/-- Defining formula for `betaPrior`. -/
theorem betaPrior_def (n : ℕ) (α β : ℝ) (θ : ParamSpace n) :
    betaPrior n α β θ =
      (ProbabilityTheory.beta (classOneSize θ.1 + α) ((n - classOneSize θ.1 : ℕ) + β) +
          ProbabilityTheory.beta ((n - classOneSize θ.1 : ℕ) + α) (classOneSize θ.1 + β)) /
        ProbabilityTheory.beta α β := by rfl

/-- Class-size weight induced by mixing the folded Bernoulli(`r`) prior against `Beta(α, β)`. -/
noncomputable def betaStratumWeight (n : ℕ) (α β : ℝ) (m : ℕ) : ℝ :=
  (paramStratum n m).card *
    ((ProbabilityTheory.beta (m + α) ((n - m : ℕ) + β) +
        ProbabilityTheory.beta ((n - m : ℕ) + α) (m + β)) /
      ProbabilityTheory.beta α β)

/-- Defining formula for `betaStratumWeight`. -/
theorem betaStratumWeight_def (n : ℕ) (α β : ℝ) (m : ℕ) :
    betaStratumWeight n α β m =
      (paramStratum n m).card *
        ((ProbabilityTheory.beta (m + α) ((n - m : ℕ) + β) +
            ProbabilityTheory.beta ((n - m : ℕ) + α) (m + β)) /
          ProbabilityTheory.beta α β) := by rfl

/-- The Beta-Bernoulli prior coincides with the hierarchical prior having weights
`betaStratumWeight n α β`. -/
theorem betaPrior_eq_hierarchicalPrior (n : ℕ) (α β : ℝ) (θ : ParamSpace n) :
    betaPrior n α β θ = hierarchicalPrior n (betaStratumWeight n α β) θ := by
  rw [betaPrior_def, hierarchicalPrior_def, betaStratumWeight_def]
  have hcard : ((paramStratum n (classOneSize θ.1)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_paramStratum_pos (classOneSize_le_half θ)).ne'
  field_simp

private lemma complex_ofReal_betaIntegrand {x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : 0 ≤ 1 - t) :
    RCLike.re ((t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((y : ℂ) - 1)) =
      t ^ (x - 1) * (1 - t) ^ (y - 1) := by
  simp_rw [RCLike.re_to_complex, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow ht1,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma beta_intervalIntegrable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1))
      MeasureTheory.volume 0 1 := by
  have hconv := Complex.betaIntegral_convergent (u := (x : ℂ)) (v := (y : ℂ))
    (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hconv ⊢
  refine hconv.re.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  exact complex_ofReal_betaIntegrand ht.1.le (sub_nonneg.mpr ht.2)

private lemma beta_eq_intervalIntegral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ProbabilityTheory.beta x y = ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal x y hx hy, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    ← RCLike.re_to_complex, ← integral_re]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact complex_ofReal_betaIntegrand ht.1.le (sub_nonneg.mpr ht.2)
  · have hconv := Complex.betaIntegral_convergent (u := (x : ℂ)) (v := (y : ℂ))
      (by simpa) (by simpa)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hconv

private lemma intervalIntegrable_pow_mul_betaPDFReal (k l : ℕ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    IntervalIntegrable
      (fun r : ℝ ↦ r ^ k * (1 - r) ^ l * ProbabilityTheory.betaPDFReal α β r)
      MeasureTheory.volume 0 1 := by
  have hx : 0 < (k : ℝ) + α := by positivity
  have hy : 0 < (l : ℝ) + β := by positivity
  have hint : IntervalIntegrable
      (fun r : ℝ ↦
        (1 / ProbabilityTheory.beta α β) *
          (r ^ ((k : ℝ) + α - 1) * (1 - r) ^ ((l : ℝ) + β - 1)))
      MeasureTheory.volume 0 1 :=
    (beta_intervalIntegrable hx hy).const_mul (1 / ProbabilityTheory.beta α β)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint ⊢
  refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have hr0 : 0 < r := hr.1
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  rw [ProbabilityTheory.betaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr.1, hr.2⟩ h]
  calc
    (1 / ProbabilityTheory.beta α β) * (r ^ ((k : ℝ) + α - 1) * (1 - r) ^ ((l : ℝ) + β - 1))
        = (1 / ProbabilityTheory.beta α β) *
            ((r ^ (k : ℝ) * r ^ (α - 1)) * ((1 - r) ^ (l : ℝ) * (1 - r) ^ (β - 1))) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr1]
      congr 2 <;> ring_nf
    _ = r ^ k * (1 - r) ^ l *
          ((1 / ProbabilityTheory.beta α β) * r ^ (α - 1) * (1 - r) ^ (β - 1)) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      ring

private lemma integral_pow_mul_betaPDFReal (k l : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ r in (0 : ℝ)..1, r ^ k * (1 - r) ^ l * ProbabilityTheory.betaPDFReal α β r =
      ProbabilityTheory.beta (k + α) (l + β) / ProbabilityTheory.beta α β := by
  have hx : 0 < (k : ℝ) + α := by positivity
  have hy : 0 < (l : ℝ) + β := by positivity
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr :
      ∫ r in Set.Ioo (0 : ℝ) 1, r ^ k * (1 - r) ^ l * ProbabilityTheory.betaPDFReal α β r =
        ∫ r in Set.Ioo (0 : ℝ) 1,
          (1 / ProbabilityTheory.beta α β) *
            (r ^ ((k : ℝ) + α - 1) * (1 - r) ^ ((l : ℝ) + β - 1)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
    rw [ProbabilityTheory.betaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr.1, hr.2⟩ h]
    calc
      r ^ k * (1 - r) ^ l *
          ((1 / ProbabilityTheory.beta α β) * r ^ (α - 1) * (1 - r) ^ (β - 1))
          = (1 / ProbabilityTheory.beta α β) *
              ((r ^ (k : ℝ) * r ^ (α - 1)) * ((1 - r) ^ (l : ℝ) * (1 - r) ^ (β - 1))) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]
        ring
      _ = (1 / ProbabilityTheory.beta α β) *
            (r ^ ((k : ℝ) + α - 1) * (1 - r) ^ ((l : ℝ) + β - 1)) := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr1]
        congr 2 <;> ring_nf
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, ← beta_eq_intervalIntegral hx hy]
  ring

private lemma integral_folded_pow_mul_betaPDFReal (n m : ℕ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    ∫ r in (0 : ℝ)..1,
      (r ^ m * (1 - r) ^ (n - m) + r ^ (n - m) * (1 - r) ^ m) *
        ProbabilityTheory.betaPDFReal α β r =
      (ProbabilityTheory.beta (m + α) ((n - m : ℕ) + β) +
        ProbabilityTheory.beta ((n - m : ℕ) + α) (m + β)) /
        ProbabilityTheory.beta α β := by
  have h_eq :
      (fun r : ℝ ↦
          (r ^ m * (1 - r) ^ (n - m) + r ^ (n - m) * (1 - r) ^ m) *
            ProbabilityTheory.betaPDFReal α β r) =
        fun r : ℝ ↦
          r ^ m * (1 - r) ^ (n - m) * ProbabilityTheory.betaPDFReal α β r +
            r ^ (n - m) * (1 - r) ^ m * ProbabilityTheory.betaPDFReal α β r := by
    ext r; ring
  rw [h_eq, intervalIntegral.integral_add
    (intervalIntegrable_pow_mul_betaPDFReal m (n - m) hα hβ)
    (intervalIntegrable_pow_mul_betaPDFReal (n - m) m hα hβ),
    integral_pow_mul_betaPDFReal m (n - m) hα hβ,
    integral_pow_mul_betaPDFReal (n - m) m hα hβ, add_div]

/-- Mixture integral representation: for `α, β > 0`, `betaPrior n α β θ` equals the integral of
`bernoulliPrior n r θ` against the `Beta(α, β)` density on `[0, 1]`. -/
theorem betaPrior_eq_integral {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : ParamSpace n) :
    betaPrior n α β θ =
      ∫ r in (0 : ℝ)..1, bernoulliPrior n r θ * ProbabilityTheory.betaPDFReal α β r := by
  have h_eq : (fun r : ℝ ↦ bernoulliPrior n r θ * ProbabilityTheory.betaPDFReal α β r) =
      fun r : ℝ ↦
        (r ^ classOneSize θ.1 * (1 - r) ^ (n - classOneSize θ.1) +
            r ^ (n - classOneSize θ.1) * (1 - r) ^ classOneSize θ.1) *
          ProbabilityTheory.betaPDFReal α β r := by
    ext r; rw [bernoulliPrior_def]
  rw [h_eq, integral_folded_pow_mul_betaPDFReal n (classOneSize θ.1) hα hβ, betaPrior_def]

/-- Mixture integral representation for the Beta-Bernoulli class-size weights. -/
theorem betaStratumWeight_eq_integral {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    betaStratumWeight n α β m =
      (paramStratum n m).card *
        ∫ r in (0 : ℝ)..1,
          (r ^ m * (1 - r) ^ (n - m) + r ^ (n - m) * (1 - r) ^ m) *
            ProbabilityTheory.betaPDFReal α β r := by
  rw [integral_folded_pow_mul_betaPDFReal n m hα hβ, betaStratumWeight_def]

/-- For `1 ≤ n` and `α, β > 0`, `betaPrior n α β` sums to `1` over $\Theta_n$. -/
theorem sum_betaPrior {n : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∑ θ : ParamSpace n, betaPrior n α β θ = 1 := by
  have h_eq : ∑ θ : ParamSpace n, betaPrior n α β θ =
      ∑ θ : ParamSpace n,
        ∫ r in (0 : ℝ)..1, bernoulliPrior n r θ * ProbabilityTheory.betaPDFReal α β r :=
    Finset.sum_congr rfl fun θ _ ↦ betaPrior_eq_integral hα hβ θ
  have hint : ∀ θ ∈ (Finset.univ : Finset (ParamSpace n)),
      IntervalIntegrable (fun r : ℝ ↦ bernoulliPrior n r θ * ProbabilityTheory.betaPDFReal α β r)
        MeasureTheory.volume 0 1 := fun θ _ ↦ by
    have hfun : (fun r : ℝ ↦ bernoulliPrior n r θ * ProbabilityTheory.betaPDFReal α β r) =
        fun r : ℝ ↦
          r ^ classOneSize θ.1 * (1 - r) ^ (n - classOneSize θ.1) *
              ProbabilityTheory.betaPDFReal α β r +
            r ^ (n - classOneSize θ.1) * (1 - r) ^ classOneSize θ.1 *
              ProbabilityTheory.betaPDFReal α β r := by
      ext r
      rw [bernoulliPrior_def, add_mul]
    rw [hfun]
    exact (intervalIntegrable_pow_mul_betaPDFReal (classOneSize θ.1)
      (n - classOneSize θ.1) hα hβ).add
      (intervalIntegrable_pow_mul_betaPDFReal (n - classOneSize θ.1) (classOneSize θ.1) hα hβ)
  rw [h_eq, ← intervalIntegral.integral_finsetSum hint]
  have hsum_fn :
      (fun r : ℝ ↦
        ∑ θ : ParamSpace n, bernoulliPrior n r θ * ProbabilityTheory.betaPDFReal α β r) =
      fun r : ℝ ↦ ProbabilityTheory.betaPDFReal α β r := by
    ext r
    rw [← Finset.sum_mul, sum_bernoulliPrior hn r, one_mul]
  rw [hsum_fn]
  have h00 := integral_pow_mul_betaPDFReal 0 0 hα hβ
  simp only [pow_zero, Nat.cast_zero, zero_add, one_mul] at h00
  rw [h00, div_self (ProbabilityTheory.beta_pos hα hβ).ne']

/-- For `α, β > 0`, `betaPrior n α β` is strictly positive everywhere on $\Theta_n$. -/
theorem betaPrior_pos {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ParamSpace n) :
    0 < betaPrior n α β θ := by
  rw [betaPrior_def]
  have h1 : 0 < ProbabilityTheory.beta (classOneSize θ.1 + α) ((n - classOneSize θ.1 : ℕ) + β) :=
    ProbabilityTheory.beta_pos (by positivity) (by positivity)
  have h2 : 0 < ProbabilityTheory.beta ((n - classOneSize θ.1 : ℕ) + α) (classOneSize θ.1 + β) :=
    ProbabilityTheory.beta_pos (by positivity) (by positivity)
  have h3 : 0 < ProbabilityTheory.beta α β := ProbabilityTheory.beta_pos hα hβ
  positivity

/-- For `1 ≤ n` and `α, β > 0`, `betaPrior n α β` is a strictly positive prior on $\Theta_n$. -/
theorem isPosPrior_betaPrior {n : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsPosPrior (betaPrior n α β) :=
  isPosPrior_iff.mpr ⟨fun θ ↦ betaPrior_pos hα hβ θ, sum_betaPrior hn hα hβ⟩

private lemma beta_nat_add_one {n m : ℕ} (hm : m ≤ n) :
    ProbabilityTheory.beta (m + 1) ((n - m : ℕ) + 1) =
      1 / ((n + 1 : ℝ) * (n.choose m : ℝ)) := by
  rw [ProbabilityTheory.beta]
  have hsum : (m : ℝ) + 1 + (((n - m : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hm]
    push_cast
    ring
  rw [hsum, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  have hchoose : (n.choose m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hfact : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hchoose_pos : (0 : ℝ) < n.choose m := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hfact_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [hfact, ← hchoose]
  field_simp

/-- Uniform-`r` specialization (`α = β = 1`):
`betaPrior n 1 1 θ = 2 / ((n + 1) * C(n, classOneSize θ.1))`. -/
theorem betaPrior_one_one (n : ℕ) (θ : ParamSpace n) :
    betaPrior n 1 1 θ = 2 / ((n + 1 : ℝ) * (n.choose (classOneSize θ.1) : ℝ)) := by
  set m := classOneSize θ.1
  have hm : m ≤ n := le_trans (classOneSize_le_half θ) (Nat.div_le_self n 2)
  have hbeta11 : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul,
      show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, div_one]
  have h1 : ProbabilityTheory.beta (m + 1) ((n - m : ℕ) + 1) =
      1 / ((n + 1 : ℝ) * (n.choose m : ℝ)) := beta_nat_add_one hm
  have h2 : ProbabilityTheory.beta ((n - m : ℕ) + 1) (m + 1) =
      1 / ((n + 1 : ℝ) * (n.choose m : ℝ)) := by
    have hsub := beta_nat_add_one (Nat.sub_le n m)
    rw [Nat.sub_sub_self hm, Nat.choose_symm hm] at hsub
    exact hsub
  rw [betaPrior_def, hbeta11, div_one, h1, h2]
  ring

/-- Repaired Beta-Bernoulli prior-ratio bound: for `1 ≤ α`, `1 ≤ β`, and `α + β - 2 ≤ n`,
`betaPrior n α β η / betaPrior n α β θ ≤ (2 * exp 1) ^ n`. -/
theorem betaPrior_ratio_le {n : ℕ} {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hn : α + β - 2 ≤ n)
    (θ η : ParamSpace n) :
    betaPrior n α β η / betaPrior n α β θ ≤ (2 * Real.exp 1) ^ n := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  rw [betaPrior_def, betaPrior_def,
    div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos hα0 hβ0).ne']
  exact betaFoldedRatio_le_two_mul_exp_pow (classOneSize_le_half η) (classOneSize_le_half θ)
    hα hβ hn

private lemma two_mul_exp_one_pow_eq (n : ℕ) :
    (2 * Real.exp 1) ^ n = Real.exp ((2 + 2 * Real.log 2) * n / 2) := by
  have h2e : 2 * Real.exp 1 = Real.exp (1 + Real.log 2) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2e, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Exponential form of `betaPrior_ratio_le` with growth constant `g = 2 + 2 * log 2`. -/
theorem betaPrior_ratio_le_exp {n : ℕ} {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hn : α + β - 2 ≤ n)
    (θ η : ParamSpace n) :
    betaPrior n α β η / betaPrior n α β θ ≤ 2 * Real.exp ((2 + 2 * Real.log 2) * n / 2) := by
  have hexp_pos : 0 < Real.exp ((2 + 2 * Real.log 2) * n / 2) := Real.exp_pos _
  exact (betaPrior_ratio_le hα hβ hn θ η).trans (by rw [two_mul_exp_one_pow_eq n]; linarith)

/-- Asymptotic Beta-Bernoulli prior-ratio bound: for all `α > 0` and `β > 0`,
`betaPrior n α β η / betaPrior n α β θ ≤ (2 * exp 1) ^ n` eventually as `n → ∞`. -/
theorem eventually_betaPrior_ratio_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ θ η : ParamSpace n,
      betaPrior n α β η / betaPrior n α β θ ≤ (2 * Real.exp 1) ^ n := by
  filter_upwards [eventually_betaFoldedRatio_le_two_mul_exp_pow hα hβ] with n hn θ η
  rw [betaPrior_def, betaPrior_def,
    div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos hα hβ).ne']
  exact hn (classOneSize η.1) (classOneSize θ.1)
    (classOneSize_le_half η) (classOneSize_le_half θ)

/-- Closed-form `n = 2` symmetric Beta-Bernoulli prior ratio:
`betaPrior 2 a a (zeroParam 2) / betaPrior 2 a a paramTwoOne = (a + 1) / a` for `0 < a`. -/
theorem betaPrior_two_symm_ratio {a : ℝ} (ha : 0 < a) :
    betaPrior 2 a a (zeroParam 2) / betaPrior 2 a a paramTwoOne = (a + 1) / a := by
  rw [betaPrior_def, betaPrior_def,
    div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos ha ha).ne',
    classOneSize_zeroParam, classOneSize_paramTwoOne]
  simpa using betaFoldedRatio_two_symm ha

/-- Counterexample showing that the `(2 e)^n` Beta-Bernoulli prior-ratio bound fails when
`0 < α, β < 1` even under `α + β - 2 ≤ n` (`n = 2`, `α = β = 1 / 100`). -/
theorem betaPrior_ratio_counterexample_of_lt_one :
    ∃ (n : ℕ) (θ η : ParamSpace n) (α β : ℝ),
      1 ≤ n ∧ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ α + β - 2 ≤ n ∧
      (2 * Real.exp 1) ^ n < betaPrior n α β η / betaPrior n α β θ := by
  obtain ⟨n, m₁, m₂, α, β, hn2, hm₁, hm₂, hα0, hα1, hβ0, hβ1, hαβ, hlt⟩ :=
    betaFoldedRatio_counterexample_of_lt_one
  obtain ⟨η, hη⟩ := Finset.card_pos.mp (card_paramStratum_pos hm₁)
  obtain ⟨θ, hθ⟩ := Finset.card_pos.mp (card_paramStratum_pos hm₂)
  refine ⟨n, θ, η, α, β, by omega, hα0, hα1, hβ0, hβ1, hαβ, ?_⟩
  rw [betaPrior_def, betaPrior_def,
    div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos hα0 hβ0).ne',
    mem_paramStratum.mp hη, mem_paramStratum.mp hθ]
  exact hlt

/-- Counterexample showing that the `(2 e)^n` Beta-Bernoulli prior-ratio bound fails when
`1 ≤ α, β` and `n < α + β - 2` (`n = 2`, `α = 100`, `β = 1`). -/
theorem betaPrior_ratio_counterexample_of_gt_n :
    ∃ (n : ℕ) (θ η : ParamSpace n) (α β : ℝ),
      1 ≤ n ∧ 1 ≤ α ∧ 1 ≤ β ∧ (n : ℝ) < α + β - 2 ∧
      (2 * Real.exp 1) ^ n < betaPrior n α β η / betaPrior n α β θ := by
  obtain ⟨n, m₁, m₂, α, β, hn2, hm₁, hm₂, hα, hβ, hgt, hlt⟩ :=
    betaFoldedRatio_counterexample_of_gt_n
  obtain ⟨η, hη⟩ := Finset.card_pos.mp (card_paramStratum_pos hm₁)
  obtain ⟨θ, hθ⟩ := Finset.card_pos.mp (card_paramStratum_pos hm₂)
  refine ⟨n, θ, η, α, β, by omega, hα, hβ, hgt, ?_⟩
  rw [betaPrior_def, betaPrior_def,
    div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos (by linarith) (by linarith)).ne',
    mem_paramStratum.mp hη, mem_paramStratum.mp hθ]
  exact hlt

/-! ### Section 5: Unified Square-Root Prior-Ratio Bound -/

/-- Unified square-root prior-ratio bound with growth constant `g`:
`√(π η / π θ) ≤ √2 * exp (g * n / 4)` for all `θ, η ∈ Θ_n`. -/
def HasPriorSqrtRatioBound (n : ℕ) (π : ParamSpace n → ℝ) (g : ℝ) : Prop :=
  ∀ θ η : ParamSpace n, Real.sqrt (π η / π θ) ≤ Real.sqrt 2 * Real.exp (g * n / 4)

/-- Unfolding characterization of `HasPriorSqrtRatioBound`. -/
theorem hasPriorSqrtRatioBound_def (n : ℕ) (π : ParamSpace n → ℝ) (g : ℝ) :
    HasPriorSqrtRatioBound n π g ↔
      ∀ θ η : ParamSpace n, Real.sqrt (π η / π θ) ≤ Real.sqrt 2 * Real.exp (g * n / 4) :=
  Iff.rfl

/-- Implicit-argument characterization of `HasPriorSqrtRatioBound`. -/
theorem hasPriorSqrtRatioBound_iff {n : ℕ} {π : ParamSpace n → ℝ} {g : ℝ} :
    HasPriorSqrtRatioBound n π g ↔
      ∀ θ η : ParamSpace n, Real.sqrt (π η / π θ) ≤ Real.sqrt 2 * Real.exp (g * n / 4) :=
  Iff.rfl

/-- Converting a pointwise prior-ratio bound `π η / π θ ≤ 2 * exp (g * n / 2)` into
`HasPriorSqrtRatioBound n π g`. -/
theorem hasPriorSqrtRatioBound_of_ratio_le {n : ℕ} {π : ParamSpace n → ℝ} {g : ℝ}
    (h : ∀ θ η : ParamSpace n, π η / π θ ≤ 2 * Real.exp (g * n / 2)) :
    HasPriorSqrtRatioBound n π g := by
  rw [hasPriorSqrtRatioBound_iff]
  intro θ η
  have hsqrt := Real.sqrt_le_sqrt (h θ η)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hsqrt
  have hexp_sqrt : Real.sqrt (Real.exp (g * n / 2)) = Real.exp (g * n / 4) := by
    have hsq : Real.exp (g * n / 2) = (Real.exp (g * n / 4)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rwa [hexp_sqrt] at hsqrt

/-- Monotonicity of `HasPriorSqrtRatioBound` in the growth constant `g`. -/
theorem hasPriorSqrtRatioBound_mono {n : ℕ} {π : ParamSpace n → ℝ} {g₁ g₂ : ℝ} (h : g₁ ≤ g₂)
    (hbound : HasPriorSqrtRatioBound n π g₁) :
    HasPriorSqrtRatioBound n π g₂ := by
  rw [hasPriorSqrtRatioBound_iff] at hbound ⊢
  intro θ η
  refine (hbound θ η).trans ?_
  gcongr

/-- Unified square-root ratio bound for the uniform prior `bernoulliPrior n (1 / 2)`
(`g = 0`). -/
theorem hasPriorSqrtRatioBound_bernoulliPrior_half (n : ℕ) :
    HasPriorSqrtRatioBound n (bernoulliPrior n (1 / 2)) 0 := by
  rw [hasPriorSqrtRatioBound_iff]
  intro θ η
  rw [sqrt_bernoulliPrior_half_ratio, zero_mul, zero_div, Real.exp_zero, mul_one]
  exact Real.le_sqrt_of_sq_le (by norm_num)

/-- Unified square-root ratio bound for the folded Bernoulli(`r`) prior when
`log (max (r / (1 - r)) ((1 - r) / r)) ≤ g`. -/
theorem hasPriorSqrtRatioBound_bernoulliPrior {n : ℕ} {r g : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    HasPriorSqrtRatioBound n (bernoulliPrior n r) g :=
  hasPriorSqrtRatioBound_of_ratio_le (fun θ η ↦ bernoulliPrior_ratio_le hr hg θ η)

/-- Unified square-root ratio bound for the folded Bernoulli(`r`) prior when
`max (r / (1 - r)) ((1 - r) / r) ≤ exp g`. -/
theorem hasPriorSqrtRatioBound_bernoulliPrior_of_le_exp {n : ℕ} {r g : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hg : max (r / (1 - r)) ((1 - r) / r) ≤ Real.exp g) :
    HasPriorSqrtRatioBound n (bernoulliPrior n r) g :=
  hasPriorSqrtRatioBound_of_ratio_le (fun θ η ↦ bernoulliPrior_ratio_le_of_le_exp hr hg θ η)

/-- Unified square-root ratio bound for the Beta-Bernoulli prior (`g = 2 + 2 * log 2`) under
`1 ≤ α`, `1 ≤ β`, and `α + β - 2 ≤ n`. -/
theorem hasPriorSqrtRatioBound_betaPrior {n : ℕ} {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hn : α + β - 2 ≤ n) :
    HasPriorSqrtRatioBound n (betaPrior n α β) (2 + 2 * Real.log 2) :=
  hasPriorSqrtRatioBound_of_ratio_le (fun θ η ↦ betaPrior_ratio_le_exp hα hβ hn θ η)

/-- Asymptotic unified square-root ratio bound for the Beta-Bernoulli prior (`g = 2 + 2 * log 2`)
for all fixed `α > 0` and `β > 0`. -/
theorem eventually_hasPriorSqrtRatioBound_betaPrior {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in Filter.atTop,
      HasPriorSqrtRatioBound n (betaPrior n α β) (2 + 2 * Real.log 2) := by
  filter_upwards [eventually_betaPrior_ratio_le hα hβ] with n hn
  refine hasPriorSqrtRatioBound_of_ratio_le fun θ η ↦ (hn θ η).trans ?_
  rw [two_mul_exp_one_pow_eq n]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

/-- Unified square-root ratio bound for the uniform-on-class-size prior (`g = 1 + log 2`). -/
theorem hasPriorSqrtRatioBound_uniformSizePrior (n : ℕ) :
    HasPriorSqrtRatioBound n (uniformSizePrior n) (1 + Real.log 2) :=
  hasPriorSqrtRatioBound_of_ratio_le (fun θ η ↦ uniformSizePrior_ratio_le_exp n θ η)

end Papers.arxiv_2105_08478
