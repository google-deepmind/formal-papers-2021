module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Cohen, Amit Daniely, Yoel Drori, Tomer
   Koren, Mariano Schain, "Asynchronous Stochastic Optimization Robust to Arbitrary Delays",
   arXiv:2106.11879v1, https://arxiv.org/abs/2106.11879. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11879.AsyncSimulation
public import Papers.arxiv_2106_11879.ConvexAnalysis
public import Papers.arxiv_2106_11879.NonconvexAnalysis
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Errata Disproofs and Non-Degenerate Intended-Domain Witnesses (`arXiv:2106.11879v2`)

Concrete Lean 4 disproofs of the compiled-source discrepancies in `paper_main.tex` and
`supplementary_neurips.tex`, together with explicit non-degenerate intended-domain inhabitation
witnesses in dimension `d = 2` (`σ > 0`, skewed heterogeneous delays `0 < τ_avg < τ_max`, strictly
non-optimal initial point) jointly satisfying every hypothesis of `\cref{thm:main}` and
`\cref{thm:convex-main}`.

## Main declarations

* `Papers.arxiv_2106_11879.erratum_convex_fact_false_1d`: disproof of the misprinted
  `\cref{eq:convex-fact}` right-hand inequality `f(x) - f(x_★) ≤ ∇f(x) · (f(x) - f(x_★))` in
  `supplementary_neurips.tex:89` on a smooth convex quadratic `f(z) = z ^ 2`.
* `Papers.arxiv_2106_11879.erratum_convex_local_improvement_threshold_false`: 2D stochastic
  counterexample (`σ = 1 > 0`, `η = pickyConvexStepSize β ε σ`) showing
  `\cref{lem:convex-loacl_improvement}` (`supplementary_neurips.tex:98-118`) fails both its
  intermediate bound and `eq:convex-descent` under the misprinted threshold
  `‖x - x'‖ ≤ ε / (4 * β)`.
* `Papers.arxiv_2106_11879.erratum_convex_local_improvement_intermediate_false`: 2D stochastic
  counterexample (`σ = 1 > 0`, `η = pickyConvexStepSize β ε σ`) showing the printed intermediate
  bound (`supplementary_neurips.tex:103-108`) fails even when `x = x'` due to the omitted factor of
  `2` and `1 / β` scaling.
* `Papers.arxiv_2106_11879.erratum_improvements_tradeoff_half_factor_step`: counterexample to the
  intermediate inequality `(1 / 2) * ∑_{t ∈ G} (a_t + ...) ≥ |G| * C` used in
  `paper_main.tex:716-718` and `supplementary_neurips.tex:415-417`.
* `Papers.arxiv_2106_11879.erratum_simulateAsync_loop_incomplete`: formal witness from a
  2-worker `SimGen` schedule (`ValidSchedule 3 Q`) showing that `\cref{alg:simgalg}`
  (`supplementary_neurips.tex:502, 505, 518-530`) encounters shared read stages `r = 0`,
  non-strict `F[S] = S` at `S = 0`, and halts at `stage = 1 < 3` without the final flush.
* `Papers.arxiv_2106_11879.intended_domain_nonconvex_witness`,
  `Papers.arxiv_2106_11879.intended_domain_convex_witness`,
  `Papers.arxiv_2106_11879.intended_domain_nonconvex_main_witness`,
  `Papers.arxiv_2106_11879.intended_domain_convex_main_witness`: concrete non-degenerate 2D
  intended-domain witnesses jointly inhabiting all hypotheses of `picky_sgd_nonconvex_convergence`
  and `pickyConvex_convergence`.

## Source correspondence

* `supplementary_neurips.tex`, `` (line 89):
  `erratum_convex_fact_false_1d`.
* `supplementary_neurips.tex`, `` (lines 98–118):
  `erratum_convex_local_improvement_threshold_false`,
  `erratum_convex_local_improvement_intermediate_false`.
* `paper_main.tex:716-718` & `supplementary_neurips.tex:415-417`:
  `erratum_improvements_tradeoff_half_factor_step`.
* `supplementary_neurips.tex:502, 505, 518-530` (``):
  `erratum_simulateAsync_loop_incomplete`.
* `paper_main.tex`, `` & `supplementary_neurips.tex`, ``:
  `intended_domain_nonconvex_main_witness`, `intended_domain_convex_main_witness`.

## Formalization Notes

Documents formal counterexamples for `README.md#formalization-notes` on genuine smooth convex
objectives over `ℝ`
and `EuclideanSpace ℝ (Fin 2)` and reachable multi-worker simulation schedules.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2106_11879

section SmoothQuadraticHelpers

/-- Smoothness and convexity of `z ↦ c * z ^ 2` on `ℝ` (`2 * c`-Lipschitz gradient
`z ↦ 2 * c * z` for `0 ≤ c`). -/
private lemma hasLipschitzGrad_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad (2 * c) (fun z : ℝ ↦ c * z ^ 2) (fun z : ℝ ↦ 2 * c * z) := by
  refine ⟨by linarith, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have hd : HasDerivAt (fun w : ℝ ↦ c * w ^ 2) (2 * c * z) z := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hsq.const_mul c
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [mul_comm]
  · rw [show 2 * c * x - 2 * c * y = (2 * c) * (x - y) by ring, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by linarith), Real.norm_eq_abs]

private lemma convexOn_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ c * z ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [show a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) by ring, hab]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

private lemma isMinOn_mul_sq_zero {c : ℝ} (hc : 0 ≤ c) :
    IsMinOn (fun z : ℝ ↦ c * z ^ 2) Set.univ 0 := fun z _ ↦ by
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  exact mul_nonneg hc (sq_nonneg z)

private noncomputable def witnessFairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_witnessFairCoin : IsProbabilityMeasure witnessFairCoin where
  measure_univ := by
    simp only [witnessFairCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_witnessFairCoin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : Bool → F) :
    ∫ b, φ b ∂witnessFairCoin = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  have hint : ∀ b : Bool, Integrable φ (Measure.dirac b) := fun _ ↦ Integrable.of_finite
  rw [witnessFairCoin, integral_add_measure
      ((hint true).smul_measure (by simp)) ((hint false).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv, one_div]

private noncomputable def witnessVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma witnessVec_apply (a b : ℝ) (i : Fin 2) :
    witnessVec a b i = ![a, b] i := rfl

private lemma norm_sq_witnessVec (a b : ℝ) : ‖witnessVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, witnessVec_apply, Fin.sum_univ_two]

private lemma witnessVec_add (x₁ x₂ y₁ y₂ : ℝ) :
    witnessVec x₁ x₂ + witnessVec y₁ y₂ = witnessVec (x₁ + y₁) (x₂ + y₂) := by
  ext i; fin_cases i <;> simp [witnessVec_apply]

private lemma witnessVec_sub (x₁ x₂ y₁ y₂ : ℝ) :
    witnessVec x₁ x₂ - witnessVec y₁ y₂ = witnessVec (x₁ - y₁) (x₂ - y₂) := by
  ext i; fin_cases i <;> simp [witnessVec_apply]

private lemma witnessVec_smul (c a b : ℝ) :
    c • witnessVec a b = witnessVec (c * a) (c * b) := by
  ext i; fin_cases i <;> simp [witnessVec_apply]

private lemma hasLipschitzGrad_witnessObj :
    TauCeti.HasLipschitzGrad 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) id :=
  TauCeti.hasLipschitzGrad_half_norm_sq

private lemma convexOn_witnessObj :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le (a • x) (b • y)).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq_mono : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have h0 : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [show a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 + (1 - (a + b)) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) by ring, hab]
  simp only [smul_eq_mul]
  linarith [hsq_mono.trans hsq]

private lemma isMinOn_witnessObj_zero :
    IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) Set.univ
      (0 : EuclideanSpace ℝ (Fin 2)) := fun x _ ↦ by
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  exact div_nonneg (sq_nonneg _) (by norm_num)

private lemma hasLipschitzGrad_fifty_norm_sq :
    TauCeti.HasLipschitzGrad 100
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ 50 * ‖x‖ ^ 2)
      (fun x ↦ (100 : ℝ) • x) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 50 * ‖x‖ ^ 2) =
      fun x ↦ 100 * (‖x‖ ^ 2 / 2) := by
    ext x; ring
  rw [heq]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul 100).congr_fderiv ?_
    ext v; simp
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]

private lemma convexOn_fifty_norm_sq :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 50 * ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 50 * ‖x‖ ^ 2) =
      (100 : ℝ) • (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) := by
    ext x; simp; ring
  rw [heq]
  exact convexOn_witnessObj.smul (by norm_num)

private lemma isMinOn_fifty_norm_sq_zero :
    IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ 50 * ‖x‖ ^ 2) Set.univ
      (0 : EuclideanSpace ℝ (Fin 2)) := fun x _ ↦ by
  change 50 * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 50 * ‖x‖ ^ 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  positivity

end SmoothQuadraticHelpers

section ErrataCounterexamples

/-- Counterexample to the misprinted smooth convex inequality
`f(x) - f(x_★) ≤ ∇f(x) · (f(x) - f(x_★))`: even in dimension `d = 1` where the scalar product is
well-typed, on the `2`-smooth convex quadratic `f(z) = z ^ 2` with unique minimizer `x_★ = 0`, at
`x = 1 / 4` we have `f(x) - f(x_★) = 1 / 16 > 1 / 32 = ∇f(x) · (f(x) - f(x_★))`. -/
theorem erratum_convex_fact_false_1d :
    ∃ (f : ℝ → ℝ) (gradf : ℝ → ℝ) (β x xStar : ℝ),
      0 < β ∧ TauCeti.HasLipschitzGrad β f gradf ∧ ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      ‖gradf x‖ ^ 2 / (2 * β) ≤ f x - f xStar ∧
      f x - f xStar > ⟪gradf x, f x - f xStar⟫ := by
  refine ⟨fun z ↦ z ^ 2, fun z ↦ 2 * z, 2, 1 / 4, 0, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hasLipschitzGrad_mul_sq (c := 1) zero_le_one
  · simpa using convexOn_mul_sq (c := 1) zero_le_one
  · simpa using isMinOn_mul_sq_zero (c := 1) zero_le_one
  · norm_num
  · simp; norm_num

/-- 2D stochastic counterexample showing that under the linear staleness threshold
`‖x - x'‖ ≤ ε / (4 * β)` (instead of `√(ε / (8 * β))`), both the intermediate inequality and the
main suboptimality descent bound fail on `EuclideanSpace ℝ (Fin 2)` with positive noise variance
`σ = 1 > 0` and exact step size `η = pickyConvexStepSize β ε σ`. -/
theorem erratum_convex_local_improvement_threshold_false :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (β ε σ η : ℝ) (x x' xStar : EuclideanSpace ℝ (Fin 2))
      (N : Bool → EuclideanSpace ℝ (Fin 2)) (P : Measure Bool),
      IsProbabilityMeasure P ∧ 0 < β ∧ 0 < ε ∧ 0 < σ ∧
      TauCeti.HasLipschitzGrad β f gradf ∧ ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      η = pickyConvexStepSize β ε σ ∧
      η = min (1 / (16 * β)) (ε / (8 * σ ^ 2)) ∧
      ‖x - x'‖ ≤ ε / (4 * β) ∧
      f x' - f xStar > ε ∧
      (∫ b, N b ∂P) = 0 ∧ (∫ b, ‖N b‖ ^ 2 ∂P) ≤ σ ^ 2 ∧
      ((∫ b, ‖x - η • (gradf x' + N b) - xStar‖ ^ 2 ∂P) - ‖x - xStar‖ ^ 2 >
        -(η / 2) * ‖gradf x'‖ ^ 2 + (η ^ 2 / 2) * (σ ^ 2 + ‖gradf x'‖ ^ 2)) ∧
      ((∫ b, ‖x - η • (gradf x' + N b) - xStar‖ ^ 2 ∂P) - ‖x - xStar‖ ^ 2 >
        -(η / 4) * (f x' - f xStar)) := by
  let N : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ if b then witnessVec 1 0 else witnessVec (-1) 0
  refine ⟨fun v ↦ ‖v‖ ^ 2 / 2, id, 1, 100, 1, 1 / 16,
    witnessVec (-10) 0, witnessVec 15 0, 0, N, witnessFairCoin,
    isProbabilityMeasure_witnessFairCoin, by norm_num, by norm_num, by norm_num,
    hasLipschitzGrad_witnessObj, convexOn_witnessObj, isMinOn_witnessObj_zero,
    ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pickyConvexStepSize_of_le (by norm_num)]; norm_num
  · rw [witnessVec_sub]
    have hsq : ‖witnessVec (-10 - 15) (0 - 0)‖ ^ 2 = 25 ^ 2 := by
      rw [norm_sq_witnessVec]; norm_num
    exact (le_of_sq_le_sq hsq.le (by norm_num)).trans (by norm_num)
  · simp only [norm_sq_witnessVec, norm_zero]; norm_num
  · rw [integral_witnessFairCoin]
    ext i; fin_cases i <;> simp [N, witnessVec_apply]
  · rw [integral_witnessFairCoin]
    simp [N, norm_sq_witnessVec]
    norm_num
  · rw [integral_witnessFairCoin]
    simp [N, witnessVec_smul, witnessVec_add, witnessVec_sub, norm_sq_witnessVec]
    norm_num
  · rw [integral_witnessFairCoin]
    simp [N, witnessVec_smul, witnessVec_add, witnessVec_sub, norm_sq_witnessVec]
    norm_num

/-- 2D stochastic counterexample showing that even at zero staleness `x = x'` (satisfying both
`‖x - x'‖ ≤ ε / (4 * β)` and `‖x - x'‖ ≤ √(ε / (8 * β))`) with positive noise variance `σ = 1 > 0`
and exact step size `η = pickyConvexStepSize β ε σ = min (1 / (16 * β)) (ε / (8 * σ ^ 2))`, the
omission of the factor `2` and `1 / β` scaling falsifies the intermediate quadratic inequality
`E‖x - η(∇f(x') + N) - x_★‖^2 - ‖x - x_★‖^2 ≤ -(η / 2)‖∇f(x')‖^2 + (η^2 / 2)(σ^2 + ‖∇f(x')‖^2)`. -/
theorem erratum_convex_local_improvement_intermediate_false :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (β ε σ η : ℝ) (x x' xStar : EuclideanSpace ℝ (Fin 2))
      (N : Bool → EuclideanSpace ℝ (Fin 2)) (P : Measure Bool),
      IsProbabilityMeasure P ∧ 0 < β ∧ 0 < ε ∧ 0 < σ ∧
      TauCeti.HasLipschitzGrad β f gradf ∧ ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      η = pickyConvexStepSize β ε σ ∧
      η = min (1 / (16 * β)) (ε / (8 * σ ^ 2)) ∧
      ‖x - x'‖ ≤ ε / (4 * β) ∧ ‖x - x'‖ ≤ Real.sqrt (ε / (8 * β)) ∧
      f x' - f xStar > ε ∧
      (∫ b, N b ∂P) = 0 ∧ (∫ b, ‖N b‖ ^ 2 ∂P) ≤ σ ^ 2 ∧
      (∫ b, ‖x - η • (gradf x' + N b) - xStar‖ ^ 2 ∂P) - ‖x - xStar‖ ^ 2 >
        -(η / 2) * ‖gradf x'‖ ^ 2 + (η ^ 2 / 2) * (σ ^ 2 + ‖gradf x'‖ ^ 2) := by
  let N : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ if b then witnessVec 1 0 else witnessVec (-1) 0
  refine ⟨fun v ↦ 50 * ‖v‖ ^ 2, fun v ↦ (100 : ℝ) • v, 100, 1, 1, 1 / 1600,
    witnessVec 1 0, witnessVec 1 0, 0, N, witnessFairCoin,
    isProbabilityMeasure_witnessFairCoin, by norm_num, by norm_num, by norm_num,
    hasLipschitzGrad_fifty_norm_sq, convexOn_fifty_norm_sq, isMinOn_fifty_norm_sq_zero,
    ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pickyConvexStepSize_of_le (by norm_num)]; norm_num
  · simp
  · simp [Real.sqrt_nonneg]
  · simp only [norm_sq_witnessVec, norm_zero]; norm_num
  · rw [integral_witnessFairCoin]
    ext i; fin_cases i <;> simp [N, witnessVec_apply]
  · rw [integral_witnessFairCoin]
    simp [N, norm_sq_witnessVec]
    norm_num
  · rw [integral_witnessFairCoin]
    simp [N, witnessVec_smul, witnessVec_add, witnessVec_sub, norm_sq_witnessVec]
    norm_num

/-- Counterexample to the intermediate inequality `(1 / 2) * ∑_{t ∈ G} b_t ≥ |G| * C` under causal
delays `∀ t, d t ≤ t` when each `b_t ≥ C > 0` on a nonempty index set `G`: for `T = 2`, causal
delays `d = [0, 1]` (`τ = 1 / 2`), `C = 1`, and `a = [1, 0]`, we have `G = {0, 1}` and every
`t ∈ G` satisfies `a_t + (1 / (2 * τ)) * ∑_{i=t-d_t}^{t-1} a_i = 1 ≥ 1`, yet
`(1 / 2) * ∑_{t ∈ G} (...) = 1 < 2 = |G| * 1`. -/
theorem erratum_improvements_tradeoff_half_factor_step :
    ∃ (T : ℕ) (d : ℕ → ℕ) (τ C : ℝ) (a : ℕ → ℝ),
      0 < T ∧ 0 < τ ∧ 0 < C ∧ (∀ t, d t ≤ t) ∧ (∀ t, 0 ≤ a t) ∧
      (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ ∧
      let G := (Finset.range T).filter (fun t ↦ (d t : ℝ) ≤ 2 * τ)
      (∀ t ∈ G, C ≤ a t + (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, a i) ∧
      (1 / 2 : ℝ) * ∑ t ∈ G, (a t + (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, a i) <
        (G.card : ℝ) * C := by
  refine ⟨2, fun t ↦ if t = 1 then 1 else 0, 1 / 2, 1, fun t ↦ if t = 0 then 1 else 0,
    by decide, by norm_num, by norm_num,
    fun t ↦ by dsimp only; split_ifs with h <;> omega,
    fun t ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · simp
  · intro t ht
    have ht_lt : t < 2 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    interval_cases t <;> simp
  · have hG : (Finset.range 2).filter
        (fun t : ℕ ↦ ((if t = 1 then 1 else 0 : ℕ) : ℝ) ≤ 2 * (1 / 2 : ℝ)) = Finset.range 2 := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro ht
      interval_cases t <;> norm_num
    rw [hG]
    simp [Finset.sum_range_succ]
    norm_num

/-- Reachable 2-worker schedule witness `Q = [(0, 0), (0, 2), (1, 1)]` of horizon `T = 3` where:
(i) two distinct pairs `(0, 0)` and `(0, 2)` share the same read stage `r = 0`,
(ii) during the catch-up phase at `(r, w) = (1, 1)` (`S = 0 < 1 = r`), `F[S] = 0 = S`, and
(iii) `simLoop` halts at `stage = 1 < 3 = T`, whereas `simComplete` reaches `stage = 3` with a
strictly different final parameter state. -/
theorem erratum_simulateAsync_loop_incomplete :
    ∃ (Q : List (ℕ × ℕ)) (stGen : SimGenState 2) (stLoop stEnd : SimAsyncState ℝ ℝ),
      ValidSchedule 3 Q ∧
      Relation.ReflTransGen (SimGenStep 2) (simGenInit 2 3) stGen ∧
      stGen.tasks = 0 ∧ (∀ k : Fin 2, stGen.workers k = .idle) ∧ sortLex stGen.queue = Q ∧
      (0, 0) ∈ Q ∧ (0, 2) ∈ Q ∧
      simLoop (pickyApply 1 2 (1 / 4)) (fun (b : ℕ) (x : ℝ) ↦ (b + 1 : ℝ) + x) 0 id Q =
        some stLoop ∧
      stLoop.applyStage 0 = some 0 ∧ stLoop.stage = 1 ∧ stLoop.stage < 3 ∧
      simComplete (pickyApply 1 2 (1 / 4)) (fun (b : ℕ) (x : ℝ) ↦ (b + 1 : ℝ) + x) 0 id Q =
        some stEnd ∧
      stEnd.stage = 3 ∧ stLoop.state ≠ stEnd.state := by
  rcases witness_simGen_and_simulateAsync with
    ⟨hQ, ⟨stGen, hreach, htasks, hidle, hsort⟩, ⟨stLoop, hloop, hstLoop, happ0⟩,
      ⟨stEnd, htraj, hstEnd⟩⟩
  have hcomp : simComplete (pickyApply 1 2 (1 / 4))
      (fun (b : ℕ) (x : ℝ) ↦ (b + 1 : ℝ) + x) 0 (fun i ↦ i) [(0, 0), (0, 2), (1, 1)] =
      some stEnd := by
    have hfst := simCompleteTrajectory_fst (pickyApply 1 2 (1 / 4))
      (fun (b : ℕ) (x : ℝ) ↦ (b + 1 : ℝ) + x) (0 : ℝ) (fun i ↦ i) [(0, 0), (0, 2), (1, 1)]
    rw [htraj] at hfst; exact hfst.symm
  rcases simLoop_invariant hQ (pickyApply 1 2 (1 / 4))
      (fun (b : ℕ) (x : ℝ) ↦ (b + 1 : ℝ) + x) (0 : ℝ) (fun i ↦ i) with
    ⟨stLoop', hloop', _, hstateLoop', _⟩
  rcases simCompleteTrajectory_eq_asyncTraj hQ (pickyApply 1 2 (1 / 4))
      (fun (b : ℕ) (x : ℝ) ↦ (b + 1 : ℝ) + x) (0 : ℝ) (fun i ↦ i) with
    ⟨stE2, traj2, htraj2, _, hstE2_state, _, hacc2⟩
  have hL_eq : stLoop = stLoop' := Option.some.inj (hloop.symm.trans hloop')
  have hinj := Prod.mk.inj (Option.some.inj (htraj.symm.trans htraj2))
  have htraj_eq : stEnd.state = -23 / 16 := by
    have h3 := hacc2 3 (by decide)
    rw [← hinj.2] at h3; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h3
    rw [hinj.1, hstE2_state, ← h3]
  have hloop_state : stLoop.state = -1 / 4 := by
    have h1 := hacc2 1 (by decide)
    rw [← hinj.2] at h1; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h1
    rw [hL_eq, hstateLoop', ← hL_eq, hstLoop, ← h1]
  exact ⟨[(0, 0), (0, 2), (1, 1)], stGen, stLoop, stEnd, hQ, hreach, htasks, hidle, hsort,
    by simp, by simp, hloop, happ0, hstLoop, by omega, hcomp, hstEnd,
    by rw [hloop_state, htraj_eq]; norm_num⟩

end ErrataCounterexamples

section IntendedDomainWitnesses

private def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j with
      | zero => omega
      | succ _ => rfl
  le' _ _ _ := trivial

private def witnessDelay : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 4
  | _ => 0

private lemma witnessDelay_le (t : ℕ) : witnessDelay t ≤ t := by
  rcases t with _ | _ | _ | _ | _ | _ <;> simp [witnessDelay]

private noncomputable def witnessNoise : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, true => witnessVec 2 0
  | 0, false => witnessVec (-2) 0
  | _ + 1, _ => 0

private lemma stronglyMeasurable_top_bool {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (φ : Bool → E) :
    StronglyMeasurable[(⊤ : MeasurableSpace Bool)] φ := by
  have hmeas : @Measurable Bool E ⊤ _ φ := fun _ _ ↦ trivial
  exact hmeas.stronglyMeasurable

private lemma witnessNoise_properties :
    (∀ t, StronglyMeasurable[witnessFiltration (t + 1)] (witnessNoise t)) ∧
    (∀ t, MemLp (witnessNoise t) 2 witnessFairCoin) ∧
    (∀ t, witnessFairCoin[witnessNoise t | witnessFiltration t] =ᵐ[witnessFairCoin] 0) ∧
    (∀ t, witnessFairCoin[fun b ↦ ‖witnessNoise t b‖ ^ 2 | witnessFiltration t] ≤ᵐ[witnessFairCoin]
      fun _ ↦ (2 : ℝ) ^ 2) := by
  let : IsProbabilityMeasure witnessFairCoin := isProbabilityMeasure_witnessFairCoin
  refine ⟨fun _ ↦ stronglyMeasurable_top_bool _,
    fun _ ↦ MemLp.of_discrete, fun t ↦ ?_, fun t ↦ ?_⟩
  · cases t with
    | zero =>
      have hbot : witnessFairCoin[witnessNoise 0 | ⊥] =
          fun _ ↦ ∫ b, witnessNoise 0 b ∂witnessFairCoin :=
        condExp_bot (witnessNoise 0)
      refine ae_of_all _ fun _ ↦ ?_
      change witnessFairCoin[witnessNoise 0 | witnessFiltration 0] _ = 0
      rw [show witnessFiltration 0 = ⊥ from rfl, hbot, integral_witnessFairCoin]
      ext i
      fin_cases i <;> simp [witnessNoise, witnessVec_apply]
    | succ k =>
      have h0 : witnessNoise (k + 1) = 0 := by ext b; rfl
      rw [h0, condExp_zero]
  · cases t with
    | zero =>
      have hbot : witnessFairCoin[fun b ↦ ‖witnessNoise 0 b‖ ^ 2 | ⊥] =
          fun _ ↦ ∫ b, ‖witnessNoise 0 b‖ ^ 2 ∂witnessFairCoin :=
        condExp_bot (fun b ↦ ‖witnessNoise 0 b‖ ^ 2)
      refine ae_of_all _ fun _ ↦ ?_
      change witnessFairCoin[fun b ↦ ‖witnessNoise 0 b‖ ^ 2 | witnessFiltration 0] _ ≤ 2 ^ 2
      rw [show witnessFiltration 0 = ⊥ from rfl, hbot, integral_witnessFairCoin]
      have ht : ‖witnessNoise 0 true‖ ^ 2 = 4 := by
        rw [show witnessNoise 0 true = witnessVec 2 0 from rfl, norm_sq_witnessVec]; norm_num
      have hf' : ‖witnessNoise 0 false‖ ^ 2 = 4 := by
        rw [show witnessNoise 0 false = witnessVec (-2) 0 from rfl, norm_sq_witnessVec]; norm_num
      rw [ht, hf']
      norm_num
    | succ k =>
      have h0 : (fun b ↦ ‖witnessNoise (k + 1) b‖ ^ 2) = 0 := by ext b; simp [witnessNoise]
      rw [h0, condExp_zero]
      exact ae_of_all _ fun _ ↦ by norm_num

/-- Jointly builds `(x, g)` from an update map `step : E → E → E → E`, causal delays `d t ≤ t`,
gradient field `gradf`, and noise `N`, so that `g t ω = gradf (x (t - d t) ω) + N t ω`. -/
private noncomputable def delayedTraj {Ω E : Type*} [Add E]
    (d : ℕ → ℕ) (gradf : E → E) (step : E → E → E → E)
    (x₀ : Ω → E) (N : ℕ → Ω → E) : ℕ → Ω → E
  | 0, ω => x₀ ω
  | t + 1, ω =>
      let xt := delayedTraj d gradf step x₀ N t ω
      let x't := delayedTraj d gradf step x₀ N (t - d t) ω
      step xt x't (gradf x't + N t ω)

private lemma delayedTraj_zero {Ω E : Type*} [Add E]
    (d : ℕ → ℕ) (gradf : E → E) (step : E → E → E → E)
    (x₀ : Ω → E) (N : ℕ → Ω → E) (ω : Ω) :
    delayedTraj d gradf step x₀ N 0 ω = x₀ ω := by
  rw [delayedTraj]

private lemma delayedTraj_succ {Ω E : Type*} [Add E]
    (d : ℕ → ℕ) (gradf : E → E) (step : E → E → E → E)
    (x₀ : Ω → E) (N : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    delayedTraj d gradf step x₀ N (t + 1) ω =
      step (delayedTraj d gradf step x₀ N t ω)
        (delayedTraj d gradf step x₀ N (t - d t) ω)
        (gradf (delayedTraj d gradf step x₀ N (t - d t) ω) + N t ω) := by
  conv_lhs => rw [delayedTraj]

private noncomputable def delayedGrad {Ω E : Type*} [Add E]
    (d : ℕ → ℕ) (gradf : E → E) (step : E → E → E → E)
    (x₀ : Ω → E) (N : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  gradf (delayedTraj d gradf step x₀ N (t - d t) ω) + N t ω

private lemma delayedTraj_eq_rec {Ω E : Type*} [Add E]
    (d : ℕ → ℕ) (gradf : E → E) (step : E → E → E → E)
    (x₀ : Ω → E) (N : ℕ → Ω → E)
    (x : ℕ → Ω → E) (hx0 : ∀ ω, x 0 ω = x₀ ω)
    (hxSucc : ∀ t ω, x (t + 1) ω =
      step (x t ω) (x (t - d t) ω) (delayedGrad d gradf step x₀ N t ω))
    (t : ℕ) (ω : Ω) :
    x t ω = delayedTraj d gradf step x₀ N t ω := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [hx0 ω, delayedTraj_zero]
    | succ m =>
      rw [hxSucc m ω, delayedTraj_succ]
      unfold delayedGrad
      rw [ih m (Nat.lt_succ_self m), ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m)))]

private noncomputable def witnessNonconvexGrad (β ε η : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
  delayedGrad witnessDelay id
    (fun xt x't gt ↦ if ‖xt - x't‖ ≤ ε / (2 * β) then xt - η • gt else xt)
    (fun _ ↦ v₀) witnessNoise

private lemma isDelayedStochasticGrad_witness_nonconvex (β ε η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) :
    IsDelayedStochasticGrad witnessFairCoin witnessFiltration id witnessDelay (fun _ ↦ v₀)
      (pickyNonconvexIter witnessDelay β ε η (fun _ ↦ v₀) (witnessNonconvexGrad β ε η v₀))
      (witnessNonconvexGrad β ε η v₀) 2 := by
  let : IsProbabilityMeasure witnessFairCoin := isProbabilityMeasure_witnessFairCoin
  let step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun xt x't gt ↦ if ‖xt - x't‖ ≤ ε / (2 * β) then xt - η • gt else xt
  let x₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
  let g := witnessNonconvexGrad β ε η v₀
  have hxEq : ∀ t b, pickyNonconvexIter witnessDelay β ε η x₀ g t b =
      delayedTraj witnessDelay id step x₀ witnessNoise t b :=
    delayedTraj_eq_rec witnessDelay id step x₀ witnessNoise
      (pickyNonconvexIter witnessDelay β ε η x₀ g)
      (pickyNonconvexIter_zero witnessDelay β ε η x₀ g)
      (fun t b ↦ pickyNonconvexIter_succ witnessDelay β ε η x₀ g t b)
  have hgEq : ∀ t b, g t b =
      id (pickyNonconvexIter witnessDelay β ε η x₀ g (t - witnessDelay t) b) + witnessNoise t b :=
    fun t b ↦ by
      rw [hxEq (t - witnessDelay t) b]
      rfl
  have hxMeas : StronglyMeasurable[witnessFiltration 0] x₀ := stronglyMeasurable_const
  have hxL2 : MemLp x₀ 2 witnessFairCoin := MemLp.of_discrete
  have hgMeas : ∀ t, StronglyMeasurable[witnessFiltration (t + 1)] (g t) := fun _ ↦
    stronglyMeasurable_top_bool _
  have hgL2 : ∀ t, MemLp (g t) 2 witnessFairCoin := fun _ ↦ MemLp.of_discrete
  obtain ⟨hNmeas, hNL2, hNzero, hNvar⟩ := witnessNoise_properties
  exact isDelayedStochasticGrad_of_noise hasLipschitzGrad_witnessObj witnessDelay_le hxMeas hxL2
    (stronglyAdapted_pickyNonconvexIter witnessDelay β ε η hxMeas hgMeas)
    (memLp_pickyNonconvexIter witnessDelay β ε η hxMeas hxL2 hgMeas hgL2)
    hNmeas hNL2 hNzero hNvar hgEq

private noncomputable def witnessConvexGrad (β ε η : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
  delayedGrad witnessDelay id
    (fun xt x't gt ↦ if ‖xt - x't‖ ≤ Real.sqrt (ε / (8 * β)) then xt - η • gt else xt)
    (fun _ ↦ v₀) witnessNoise

private lemma isDelayedStochasticGrad_witness_convex (β ε η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) :
    IsDelayedStochasticGrad witnessFairCoin witnessFiltration id witnessDelay (fun _ ↦ v₀)
      (pickyConvexIter witnessDelay β ε η (fun _ ↦ v₀) (witnessConvexGrad β ε η v₀))
      (witnessConvexGrad β ε η v₀) 2 := by
  let : IsProbabilityMeasure witnessFairCoin := isProbabilityMeasure_witnessFairCoin
  let step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun xt x't gt ↦ if ‖xt - x't‖ ≤ Real.sqrt (ε / (8 * β)) then xt - η • gt else xt
  let x₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
  let g := witnessConvexGrad β ε η v₀
  have hxEq : ∀ t b, pickyConvexIter witnessDelay β ε η x₀ g t b =
      delayedTraj witnessDelay id step x₀ witnessNoise t b :=
    delayedTraj_eq_rec witnessDelay id step x₀ witnessNoise
      (pickyConvexIter witnessDelay β ε η x₀ g)
      (pickyConvexIter_zero witnessDelay β ε η x₀ g)
      (fun t b ↦ pickyConvexIter_succ witnessDelay β ε η x₀ g t b)
  have hgEq : ∀ t b, g t b =
      id (pickyConvexIter witnessDelay β ε η x₀ g (t - witnessDelay t) b) + witnessNoise t b :=
    fun t b ↦ by
      rw [hxEq (t - witnessDelay t) b]
      rfl
  have hxMeas : StronglyMeasurable[witnessFiltration 0] x₀ := stronglyMeasurable_const
  have hxL2 : MemLp x₀ 2 witnessFairCoin := MemLp.of_discrete
  have hgMeas : ∀ t, StronglyMeasurable[witnessFiltration (t + 1)] (g t) := fun _ ↦
    stronglyMeasurable_top_bool _
  have hgL2 : ∀ t, MemLp (g t) 2 witnessFairCoin := fun _ ↦ MemLp.of_discrete
  obtain ⟨hNmeas, hNL2, hNzero, hNvar⟩ := witnessNoise_properties
  exact isDelayedStochasticGrad_of_noise hasLipschitzGrad_witnessObj witnessDelay_le hxMeas hxL2
    (stronglyAdapted_pickyConvexIter witnessDelay β ε η hxMeas hgMeas)
    (memLp_pickyConvexIter witnessDelay β ε η hxMeas hxL2 hgMeas hgL2)
    hNmeas hNL2 hNzero hNvar hgEq

/-- **Joint intended-domain non-vacuity witness for non-convex Picky SGD:**
on `E = EuclideanSpace ℝ (Fin 2)` (`d = 2`), fair-coin space `Bool`, heterogeneous delays
`d = [0, 0, 2, 0, 4]` (`τ_avg = 6 / 5 < 4 = τ_max`), smoothness `β = 1`, `ε = 1 / 2 < 2 = σ`,
and `f(x) = ‖x‖ ^ 2 / 2` initialized at `x₀ = (4, 3)`, all standing hypotheses of
`IsDelayedStochasticGrad` and non-convex Picky SGD are jointly satisfied. -/
theorem intended_domain_nonconvex_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (β ε σ F τ : ℝ) (T : ℕ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (d : ℕ → ℕ) (x₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ 0 < β ∧ 0 < ε ∧ ε < σ ∧ 0 < T ∧
      TauCeti.HasLipschitzGrad β f gradf ∧ (∀ x, 0 ≤ f x) ∧ (∀ b, f (x₀ b) ≤ F) ∧
      (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ ∧
      0 < τ ∧ (∃ t < T, (d t : ℝ) > τ) ∧
      IsDelayedStochasticGrad P ℱ gradf d x₀
        (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ := by
  let β : ℝ := 1
  let ε : ℝ := 1 / 2
  let σ : ℝ := 2
  let η : ℝ := pickyNonconvexStepSize β ε σ
  let v₀ := witnessVec 4 3
  refine ⟨witnessFairCoin, witnessFiltration, β, ε, σ, 25 / 2, 6 / 5, 5,
    (fun x ↦ ‖x‖ ^ 2 / 2), id, witnessDelay, (fun _ ↦ v₀), witnessNonconvexGrad β ε η v₀,
    isProbabilityMeasure_witnessFairCoin, by norm_num, by norm_num, by norm_num, by norm_num,
    hasLipschitzGrad_witnessObj, fun _ ↦ div_nonneg (sq_nonneg _) (by norm_num),
    fun _ ↦ ?_, ?_, by norm_num, ⟨4, by norm_num, by norm_num [witnessDelay]⟩,
    isDelayedStochasticGrad_witness_nonconvex β ε η v₀⟩
  · have hnorm : ‖v₀‖ ^ 2 = 25 := by rw [norm_sq_witnessVec]; norm_num
    simp only [hnorm]; norm_num
  · simp [Finset.sum_range_succ, witnessDelay]; norm_num

/-- **Joint intended-domain non-vacuity witness for smooth convex Picky SGD:**
on `E = EuclideanSpace ℝ (Fin 2)` (`d = 2`), fair-coin space `Bool`, heterogeneous delays
`d = [0, 0, 2, 0, 4]` (`τ_avg = 6 / 5 < 4 = τ_max`), `β = 1`, `ε = 1 / 2`, `σ = 2`
(`2 * β * ε = 1 < 4 = σ ^ 2`), `f(x) = ‖x‖ ^ 2 / 2` with minimizer `x_★ = 0`, and initial
radius `‖x₀ - x_★‖ = 5 ≤ F`, all convex standing assumptions and `IsDelayedStochasticGrad` hold
simultaneously on `pickyConvexIter`. -/
theorem intended_domain_convex_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (β ε σ F τ : ℝ) (T : ℕ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2))
      (d : ℕ → ℕ) (x₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ 0 < β ∧ 0 < ε ∧ 0 ≤ σ ∧ 2 * β * ε < σ ^ 2 ∧ 0 < T ∧
      TauCeti.HasLipschitzGrad β f gradf ∧ ConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ xStar ∧
      (∀ b, ‖x₀ b - xStar‖ ≤ F) ∧
      (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ ∧
      0 < τ ∧ (∃ t < T, (d t : ℝ) > τ) ∧
      IsDelayedStochasticGrad P ℱ gradf d x₀
        (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ := by
  let β : ℝ := 1
  let ε : ℝ := 1 / 2
  let σ : ℝ := 2
  let η : ℝ := pickyConvexStepSize β ε σ
  let v₀ := witnessVec 4 3
  refine ⟨witnessFairCoin, witnessFiltration, β, ε, σ, 5, 6 / 5, 5,
    (fun x ↦ ‖x‖ ^ 2 / 2), id, 0, witnessDelay, (fun _ ↦ v₀), witnessConvexGrad β ε η v₀,
    isProbabilityMeasure_witnessFairCoin, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hasLipschitzGrad_witnessObj, convexOn_witnessObj, isMinOn_witnessObj_zero,
    fun _ ↦ ?_, ?_, by norm_num, ⟨4, by norm_num, by norm_num [witnessDelay]⟩,
    isDelayedStochasticGrad_witness_convex β ε η v₀⟩
  · have hnorm : ‖v₀‖ ^ 2 = 5 ^ 2 := by rw [norm_sq_witnessVec]; norm_num
    simp only [sub_zero]
    exact le_of_sq_le_sq hnorm.le (by norm_num)
  · simp [Finset.sum_range_succ, witnessDelay]; norm_num

private lemma sum_witnessDelay_eq_six {T : ℕ} (hT : 5 ≤ T) :
    ∑ t ∈ Finset.range T, (witnessDelay t : ℝ) = 6 := by
  rw [← Finset.sum_range_add_sum_Ico _ hT]
  have h5 : ∑ t ∈ Finset.range 5, (witnessDelay t : ℝ) = 6 := by
    simp [Finset.sum_range_succ, witnessDelay]; norm_num
  have hrest : ∑ t ∈ Finset.Ico 5 T, (witnessDelay t : ℝ) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have hge : 5 ≤ t := (Finset.mem_Ico.mp ht).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [show 5 + k = k + 5 by omega]
      exact_mod_cast (rfl : witnessDelay (k + 5) = 0)
  rw [h5, hrest, add_zero]

/-- Full main-theorem intended-domain witness for non-convex Picky SGD:
on `E = EuclideanSpace ℝ (Fin 2)` (`d = 2`), fair-coin space `Bool`, `f(x) = ‖x‖ ^ 2 / 2`
(`β = 1`), `x₀ = (2, 0)` (`‖gradf (x₀ b)‖ = 2 > 1 = ε` so the initial point is not yet
`ε`-stationary, `f(x₀ b) = 2 ≤ F`), positive variance `σ = 2 > ε`, skewed delays
`witnessDelay` (`0 < τ = 1 / 1000 < 4 = witnessDelay 4`), and `T = 6000`, every hypothesis of
`picky_sgd_nonconvex_convergence` holds simultaneously and yields success probability `≥ 1 / 2`. -/
theorem intended_domain_nonconvex_main_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (β ε σ F τ : ℝ) (T : ℕ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (d : ℕ → ℕ) (x₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ 0 < β ∧ 0 < ε ∧ ε < σ ∧ 0 < T ∧
      TauCeti.HasLipschitzGrad β f gradf ∧ (∀ x, 0 ≤ f x) ∧ (∀ b, f (x₀ b) ≤ F) ∧
      (∀ b, ε < ‖gradf (x₀ b)‖) ∧
      (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ ∧
      0 < τ ∧ (∃ t < T, (d t : ℝ) > τ) ∧
      500 * β * F * (σ ^ 2 / ε ^ 4 + (τ + 1) / ε ^ 2) ≤ (T : ℝ) ∧
      IsDelayedStochasticGrad P ℱ gradf d x₀
        (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ ∧
      (1 / 2 : ℝ) ≤ P.real {b | ∃ t < T,
        ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g t b)‖ ≤ ε} := by
  let : IsProbabilityMeasure witnessFairCoin := isProbabilityMeasure_witnessFairCoin
  let β : ℝ := 1
  let ε : ℝ := 1
  let σ : ℝ := 2
  let η : ℝ := pickyNonconvexStepSize β ε σ
  let v₀ := witnessVec 2 0
  have hmodel := isDelayedStochasticGrad_witness_nonconvex β ε η v₀
  have hnorm_sq : ‖v₀‖ ^ 2 = 2 ^ 2 := by simp [v₀, norm_sq_witnessVec]
  have hnorm_eq : ‖v₀‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm_sq
  have hF : ∀ _ : Bool, (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) v₀ ≤ 2 := fun _ ↦ by
    simp only [hnorm_sq]; norm_num
  have hsum : ∑ t ∈ Finset.range 6000, (witnessDelay t : ℝ) = (6000 : ℝ) * (1 / 1000) := by
    rw [sum_witnessDelay_eq_six (by decide)]; norm_num
  have hT_bd : 500 * β * 2 * (σ ^ 2 / ε ^ 4 + ((1 / 1000 : ℝ) + 1) / ε ^ 2) ≤ (6000 : ℝ) := by
    dsimp only [β, ε, σ]; norm_num
  have hconv := picky_sgd_nonconvex_convergence (P := witnessFairCoin) (ℱ := witnessFiltration)
    (by norm_num : 0 < β) (by norm_num : 0 < ε) (by norm_num : 0 ≤ σ)
    (by decide : 0 < 6000) hasLipschitzGrad_witnessObj
    (fun _ ↦ div_nonneg (sq_nonneg _) (by norm_num)) hF hsum hT_bd hmodel
  exact ⟨witnessFairCoin, witnessFiltration, β, ε, σ, 2, 1 / 1000, 6000, (fun x ↦ ‖x‖ ^ 2 / 2),
    id, witnessDelay, (fun _ ↦ v₀), witnessNonconvexGrad β ε η v₀,
    isProbabilityMeasure_witnessFairCoin, by norm_num, by norm_num, by norm_num, by decide,
    hasLipschitzGrad_witnessObj, fun _ ↦ div_nonneg (sq_nonneg _) (by norm_num), hF,
    fun _ ↦ by simp only [id_eq, hnorm_eq]; norm_num,
    hsum, by norm_num, ⟨4, by decide, by norm_num [witnessDelay]⟩, hT_bd, hmodel, hconv⟩

/-- Full main-theorem intended-domain witness for convex Picky SGD:
on `E = EuclideanSpace ℝ (Fin 2)` (`d = 2`), fair-coin space `Bool`, `f(x) = ‖x‖ ^ 2 / 2`
(`β = 1`, `x_★ = 0`), `x₀ = (2, 0)` (`f(x₀ b) - f(x_★) = 2 > 1 = ε` so the initial point is not
yet `ε`-optimal, `‖x₀ b - x_★‖ = 2 ≤ F`), `2 * β * ε = 2 < 4 = σ ^ 2`, skewed delays
`witnessDelay` (`0 < τ = 3 / 20000 < 4 = witnessDelay 4`), and `T = 40000`, every hypothesis of
`pickyConvex_convergence` holds simultaneously and yields success probability `≥ 1 / 2`. -/
theorem intended_domain_convex_main_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (β ε σ F τ : ℝ) (T : ℕ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2))
      (d : ℕ → ℕ) (x₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ 0 < β ∧ 0 < ε ∧ 0 ≤ σ ∧ 2 * β * ε < σ ^ 2 ∧ 0 < T ∧
      TauCeti.HasLipschitzGrad β f gradf ∧ ConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ xStar ∧
      (∀ b, ‖x₀ b - xStar‖ ≤ F) ∧ (∀ b, ε < f (x₀ b) - f xStar) ∧
      (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ ∧
      0 < τ ∧ (∃ t < T, (d t : ℝ) > τ) ∧
      1600 * F ^ 2 * (σ ^ 2 / ε ^ 2 + β * (τ + 1) / ε) ≤ (T : ℝ) ∧
      IsDelayedStochasticGrad P ℱ gradf d x₀
        (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ ∧
      (1 / 2 : ℝ) ≤ P.real {b | ∃ t < T,
        f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g t b) - f xStar ≤ ε} := by
  let : IsProbabilityMeasure witnessFairCoin := isProbabilityMeasure_witnessFairCoin
  let β : ℝ := 1
  let ε : ℝ := 1
  let σ : ℝ := 2
  let η : ℝ := pickyConvexStepSize β ε σ
  let v₀ := witnessVec 2 0
  have hmodel := isDelayedStochasticGrad_witness_convex β ε η v₀
  have hnorm_sq : ‖v₀‖ ^ 2 = 2 ^ 2 := by simp [v₀, norm_sq_witnessVec]
  have hnorm_eq : ‖v₀‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm_sq
  have hF : ∀ _ : Bool, ‖v₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := fun _ ↦ by
    simp [hnorm_eq]
  have hsum : ∑ t ∈ Finset.range 40000, (witnessDelay t : ℝ) = (40000 : ℝ) * (3 / 20000) := by
    rw [sum_witnessDelay_eq_six (by decide)]; norm_num
  have hT_bd : 1600 * (2 : ℝ) ^ 2 * (σ ^ 2 / ε ^ 2 + β * ((3 / 20000 : ℝ) + 1) / ε) ≤
      (40000 : ℝ) := by dsimp only [β, ε, σ]; norm_num
  have hconv := pickyConvex_convergence (P := witnessFairCoin) (ℱ := witnessFiltration)
    (by norm_num : 0 < β) (by norm_num : 0 < ε) (by norm_num : 0 ≤ σ)
    hasLipschitzGrad_witnessObj convexOn_witnessObj isMinOn_witnessObj_zero
    hmodel hF (by decide : 0 < 40000) (by norm_num : (0 : ℝ) ≤ 3 / 20000) hsum.le hT_bd
  exact ⟨witnessFairCoin, witnessFiltration, β, ε, σ, 2, 3 / 20000, 40000, (fun x ↦ ‖x‖ ^ 2 / 2),
    id, 0, witnessDelay, (fun _ ↦ v₀), witnessConvexGrad β ε η v₀,
    isProbabilityMeasure_witnessFairCoin, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, hasLipschitzGrad_witnessObj, convexOn_witnessObj, isMinOn_witnessObj_zero, hF,
    fun _ ↦ by simp only [hnorm_sq, norm_zero]; norm_num,
    hsum, by norm_num, ⟨4, by decide, by norm_num [witnessDelay]⟩, hT_bd, hmodel, hconv⟩

end IntendedDomainWitnesses

end Papers.arxiv_2106_11879
