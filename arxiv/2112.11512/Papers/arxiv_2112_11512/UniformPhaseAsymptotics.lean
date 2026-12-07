module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11512.AsymptoticEquivalence
public import Papers.arxiv_2112_11512.SpatialChannelLaws
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Uniform-Phase Fourier Moments, Relative Variance & $R_t \not\sim R_t^+$ ($\epsilon_t = 0$)

Formalization in Lean under standard Lean axioms of the uniform-phase-error ($\epsilon_t = 0$,
`uniformSinglePhaseMeasure`) foundation for Wang, Badiu, Chen, and Coon (`arXiv:2112.11512v2`):
exact Fourier orthogonality and fourth-moment formulas on the uniform phase product law, the
unconditional relative variance lower bound $\mathrm{Var}[H_t]/\mathbb{E}[H_t]^2 \ge 1 - 4/N$
confirming Appendix F's condition fails, $R_t > 0$ versus $R_t^+ = 0$ ($R_t \not\sim R_t^+$), and
the exact 2D Gaussian-characteristic Laplace transform identity used by `UniformPhaseGap.lean` and
`UniformPhaseRateEquivalence.lean`.

## Main declarations

* `Papers.arxiv_2112_11512.integral_exp_int_mul_uniformSinglePhaseMeasure`,
  `Papers.arxiv_2112_11512.integral_compositeGain_sq_phaseVecLaw_uniform`: exact Fourier
  orthogonality and conditional second moment of `compositeGain` over `uniformSinglePhaseMeasure`.
* `Papers.arxiv_2112_11512.appendixF_uniformPhase_relVar_twoUserLaw_ge`,
  `Papers.arxiv_2112_11512.appendixF_uniformPhase_relVar_twoUserLaw_not_tendsto_zero`,
  `Papers.arxiv_2112_11512.remark6_uniformPhase_rateT_pos`,
  `Papers.arxiv_2112_11512.remark6_uniformPhase_rateT_not_asymp_rateTLargeArray`: true
  uniform-phase separation results ($\mathrm{Var}[H_t]/\mathbb{E}[H_t]^2 \ge 1 - 4/N \not\to 0$,
  $R_t > 0$ while $R_t^+ = 0$, and $R_t \not\sim R_t^+$).
* `Papers.arxiv_2112_11512.integral_exp_neg_mul_compositeGain_phaseVecLaw_uniform`:
  exact 2D Gaussian-characteristic Laplace transform identity over uniform i.i.d. phases.

## Source correspondence

* `irs.tex`: Section IV-C Remark 6 (`\label{rem7}`, line 657) and
  Appendix F Eq. (`\label{asy_con}`, lines 1092–1108).

## Formalization Notes

* See `UniformPhaseGap.lean`, `UniformPhaseRateEquivalence.lean`, and `README.md`
  (`## Formalization Notes`) for the full Remark 6 / Appendix F erratum analysis.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Filter Set
open scoped Topology Real Matrix ComplexConjugate ComplexOrder ENNReal

namespace Papers.arxiv_2112_11512
open TauCeti.Probability
open scoped Papers.arxiv_2112_11512

/-! ### Section 1: Fourier Orthogonality & Conditional Second Moment at Uniform Phase -/

private theorem uniformSinglePhaseMeasure_eq_smul :
    uniformSinglePhaseMeasure =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Ioc (-Real.pi) Real.pi) := by
  rw [uniformSinglePhaseMeasure_def, vonMisesSinglePhaseMeasure_def,
    show (fun θ : ℝ ↦ ENNReal.ofReal (vonMisesPhaseErrorPDF 0 θ)) =
      fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹) by ext θ; simp [vonMisesPhaseErrorPDF_def],
    withDensity_const, ← restrict_Ioc_eq_restrict_Icc]

private theorem integral_uniformSinglePhaseMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ θ, f θ ∂uniformSinglePhaseMeasure = (2 * Real.pi)⁻¹ • ∫ θ in -Real.pi..Real.pi, f θ := by
  rw [uniformSinglePhaseMeasure_eq_smul,
    integral_smul_measure _ (ENNReal.ofReal ((2 * Real.pi)⁻¹)),
    ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- Exact Fourier orthogonality on `uniformSinglePhaseMeasure`:
$\int e^{i m \theta}\,d\nu_{\mathrm{unif}}(\theta) = \delta_{m,0}$ for all $m \in \mathbb{Z}$. -/
theorem integral_exp_int_mul_uniformSinglePhaseMeasure (m : ℤ) :
    ∫ θ, Complex.exp (I * ((m : ℤ) * θ : ℂ)) ∂uniformSinglePhaseMeasure =
      if m = 0 then 1 else 0 := by
  rw [integral_uniformSinglePhaseMeasure_eq]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_neg_eq_add, real_smul]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [h2pi]; ring
  · simp only [hm, ↓reduceIte]
    have hmC : I * (m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv (θ : ℝ) :
        HasDerivAt (fun x : ℝ ↦ Complex.exp (I * (m : ℂ) * (x : ℂ)) / (I * (m : ℂ)))
          (Complex.exp (I * ((m : ℤ) * θ : ℂ))) θ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ I * (m : ℂ) * (x : ℂ)) (I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (I * (m : ℂ))
      exact ((h1.cexp).div_const (I * (m : ℂ))).congr_deriv
        (by rw [mul_div_cancel_right₀ _ hmC, mul_assoc])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have heq : Complex.exp (I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, by push_cast; ring⟩
    rw [heq, sub_self, smul_zero]

private theorem integral_cos_sin_two_uniform :
    ∫ θ, Real.cos (2 * θ) ∂uniformSinglePhaseMeasure = 0 ∧
    ∫ θ, Real.sin (2 * θ) ∂uniformSinglePhaseMeasure = 0 := by
  have hc : ∫ θ, Complex.exp (I * (((2 : ℤ) : ℂ) * (θ : ℂ))) ∂uniformSinglePhaseMeasure = 0 := by
    simpa using integral_exp_int_mul_uniformSinglePhaseMeasure 2
  have hint : Integrable (fun θ : ℝ ↦ Complex.exp (I * (((2 : ℤ) : ℂ) * (θ : ℂ))))
      uniformSinglePhaseMeasure :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (.of_forall fun θ ↦ by
      rw [mul_comm I, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I])
  have hrew : (fun θ : ℝ ↦ Complex.exp (I * (((2 : ℤ) : ℂ) * (θ : ℂ)))) =
      fun θ ↦ Complex.exp (((2 * θ : ℝ) : ℂ) * I) := by
    ext θ; congr 1; push_cast; ring
  rw [hrew] at hc hint
  refine ⟨?_, ?_⟩
  · have hre := congrArg Complex.re hc
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hre
    simp only [Complex.reCLM_apply] at hre
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.zero_re] using hre
  · have him := congrArg Complex.im hc
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint] at him
    simp only [Complex.imCLM_apply] at him
    simpa only [Complex.exp_ofReal_mul_I_im, Complex.zero_im] using him

/-- Second cosine moment $\int \cos^2\theta\,d\nu_{\mathrm{unif}}(\theta) = 1/2$. -/
theorem integral_cos_sq_uniformSinglePhaseMeasure :
    ∫ θ, Real.cos θ ^ 2 ∂uniformSinglePhaseMeasure = 1 / 2 := by
  have hrew : (fun θ : ℝ ↦ Real.cos θ ^ 2) = fun θ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * θ) :=
    funext fun θ ↦ by rw [Real.cos_sq]; ring
  have hi : Integrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ)) uniformSinglePhaseMeasure :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (1 / 2)
      (.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  have h1 := integral_add (integrable_const (1 / 2 : ℝ) (μ := uniformSinglePhaseMeasure)) hi
  rw [hrew, h1, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_cos_sin_two_uniform.1, mul_zero, add_zero]

/-- Second sine moment $\int \sin^2\theta\,d\nu_{\mathrm{unif}}(\theta) = 1/2$. -/
theorem integral_sin_sq_uniformSinglePhaseMeasure :
    ∫ θ, Real.sin θ ^ 2 ∂uniformSinglePhaseMeasure = 1 / 2 := by
  have hrew : (fun θ : ℝ ↦ Real.sin θ ^ 2) = fun θ ↦ (1 : ℝ) - Real.cos θ ^ 2 :=
    funext fun θ ↦ by linarith [Real.sin_sq_add_cos_sq θ]
  have hi : Integrable (fun θ : ℝ ↦ Real.cos θ ^ 2) uniformSinglePhaseMeasure :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
      exact Real.abs_cos_le_one _)
  have h1 := integral_sub (integrable_const (1 : ℝ) (μ := uniformSinglePhaseMeasure)) hi
  rw [hrew, h1, integral_const, probReal_univ, one_smul, integral_cos_sq_uniformSinglePhaseMeasure]
  norm_num

/-- Orthogonality $\int \cos\theta \sin\theta\,d\nu_{\mathrm{unif}}(\theta) = 0$. -/
theorem integral_cos_mul_sin_uniformSinglePhaseMeasure :
    ∫ θ, Real.cos θ * Real.sin θ ∂uniformSinglePhaseMeasure = 0 := by
  have hrew : (fun θ : ℝ ↦ Real.cos θ * Real.sin θ) = fun θ ↦ (1 / 2 : ℝ) * Real.sin (2 * θ) :=
    funext fun θ ↦ by rw [Real.sin_two_mul]; ring
  rw [hrew, integral_const_mul, integral_cos_sin_two_uniform.2, mul_zero]

/-- Conditional first moment of `compositeGain` over uniform i.i.d. phases:
$\mathbb{E}_{\boldsymbol{\phi}}[H_u \mid \mathbf{u}, \mathbf{h}] = \sum_n |u_n|^2 |h_n|^2$. -/
theorem integral_compositeGain_phaseVecLaw_uniform {N : ℕ} (u h : Fin N → ℂ) :
    ∫ φ, compositeGain u h φ ∂phaseVecLaw uniformSinglePhaseMeasure N =
      ∑ n : Fin N, ‖u n‖ ^ 2 * ‖h n‖ ^ 2 := by
  let ν := phaseVecLaw uniformSinglePhaseMeasure N
  let f1 : (Fin N → ℝ) → ℝ := fun φ ↦ ∑ n : Fin N, ∑ i ∈ Finset.univ.erase n,
    ‖u n‖ * ‖h n‖ * ‖u i‖ * ‖h i‖ * (Real.cos (φ n) * Real.cos (φ i))
  let f2 : (Fin N → ℝ) → ℝ := fun φ ↦ ∑ n : Fin N, ∑ i ∈ Finset.univ.erase n,
    ‖u n‖ * ‖h n‖ * ‖u i‖ * ‖h i‖ * (Real.sin (φ n) * Real.sin (φ i))
  have hc_int (n i : Fin N) :=
    (integrable_cos_mul_cos_phaseVecLaw uniformSinglePhaseMeasure n i).const_mul
      (‖u n‖ * ‖h n‖ * ‖u i‖ * ‖h i‖)
  have hs_int (n i : Fin N) :=
    (integrable_sin_mul_sin_phaseVecLaw uniformSinglePhaseMeasure n i).const_mul
      (‖u n‖ * ‖h n‖ * ‖u i‖ * ‖h i‖)
  have hi1 : Integrable f1 ν :=
    integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun i _ ↦ hc_int n i
  have hi2 : Integrable f2 ν :=
    integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun i _ ↦ hs_int n i
  have hsplit : (fun φ ↦ compositeGain u h φ) =
      fun φ ↦ (∑ n : Fin N, ‖u n‖ ^ 2 * ‖h n‖ ^ 2) + (f1 φ + f2 φ) := by
    ext φ; rw [compositeGain_eq_diag_add_offDiag]; congr 1
    dsimp [f1, f2]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hadd1 :=
    integral_add (integrable_const (∑ n : Fin N, ‖u n‖ ^ 2 * ‖h n‖ ^ 2) (μ := ν)) (hi1.add hi2)
  have hadd2 := integral_add hi1 hi2
  dsimp only [Pi.add_apply] at hadd1 hadd2
  have hc0 : ∫ φ, f1 φ ∂ν = 0 := by
    dsimp only [f1]
    rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun i _ ↦ hc_int n i]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ hc_int n i]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_const_mul, integral_cos_mul_cos_phaseVecLaw isSymmetricPhaseMeasure_uniform
      (Finset.ne_of_mem_erase hi).symm]; ring
  have hs0 : ∫ φ, f2 φ ∂ν = 0 := by
    dsimp only [f2]
    rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun i _ ↦ hs_int n i]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ hs_int n i]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_const_mul, integral_sin_mul_sin_phaseVecLaw isSymmetricPhaseMeasure_uniform
      (Finset.ne_of_mem_erase hi).symm]; ring
  rw [hsplit, hadd1, hadd2, integral_const, probReal_univ, one_smul, hc0, hs0, add_zero, add_zero]

private def quadDeg {ι : Type*} [DecidableEq ι] (m n p q k : ι) : ℤ :=
  (if k = m then 1 else 0) - (if k = n then 1 else 0) +
    (if k = p then 1 else 0) - (if k = q then 1 else 0)

private theorem forall_quadDeg_eq_zero_iff {ι : Type*} [DecidableEq ι] (m n p q : ι) :
    (∀ k : ι, quadDeg m n p q k = 0) ↔ (m = n ∧ p = q) ∨ (m = q ∧ p = n) := by
  constructor
  · intro h
    have hm := h m; simp only [quadDeg, ↓reduceIte] at hm
    have hnq : m = n ∨ m = q := by
      by_contra hnot; push Not at hnot
      simp only [hnot.1, hnot.2, ↓reduceIte, sub_zero] at hm; omega
    rcases hnq with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have hp := h p; simp only [quadDeg, ↓reduceIte] at hp
      by_contra hne; simp only [hne, ↓reduceIte, sub_self, zero_add, sub_zero] at hp; omega
    · right; refine ⟨rfl, ?_⟩
      have hp := h p; simp only [quadDeg, ↓reduceIte] at hp
      by_contra hne; simp only [hne, ↓reduceIte] at hp; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) k <;> simp only [quadDeg] <;> omega

private theorem quadSum_eval {N : ℕ} (a : Fin N → ℝ) :
    (∑ m : Fin N, ∑ n : Fin N, ∑ p : Fin N, ∑ q : Fin N,
      ((a m * a n * a p * a q : ℝ) : ℂ) *
        (if (m = n ∧ p = q) ∨ (m = q ∧ p = n) then (1 : ℂ) else 0)) =
      ((2 * (∑ n : Fin N, (a n) ^ 2) ^ 2 - ∑ n : Fin N, (a n) ^ 4 : ℝ) : ℂ) := by
  have hind (m n p q : Fin N) :
      (if (m = n ∧ p = q) ∨ (m = q ∧ p = n) then (1 : ℂ) else 0) =
        (if n = m then 1 else 0) * (if q = p then 1 else 0) +
        (if q = m then 1 else 0) * (if n = p then 1 else 0) -
        (if n = m then 1 else 0) * (if p = m then 1 else 0) * (if q = m then 1 else 0) := by
    by_cases h1 : n = m <;> by_cases h2 : q = p <;> by_cases h3 : q = m <;>
      by_cases h4 : n = p <;> simp_all [eq_comm]
  simp_rw [hind, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ m : Fin N, ∑ n : Fin N, ∑ p : Fin N, ∑ q : Fin N,
      ((a m * a n * a p * a q : ℝ) : ℂ) *
        ((if n = m then 1 else 0) * (if q = p then 1 else 0))) =
      (((∑ n : Fin N, a n ^ 2) ^ 2 : ℝ) : ℂ) := by
    have ht (m : Fin N) : (∑ n : Fin N, ∑ p : Fin N, ∑ q : Fin N,
        ((a m * a n * a p * a q : ℝ) : ℂ) *
          ((if n = m then 1 else 0) * (if q = p then 1 else 0))) =
        ∑ p : Fin N, (((a m : ℂ) ^ 2) * ((a p : ℂ) ^ 2)) := by
      rw [Finset.sum_eq_single m (fun n _ hn ↦ by simp [hn]) (by simp)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq]) (by simp)]
      simp only [↓reduceIte, mul_one]; push_cast; ring
    simp_rw [ht]; push_cast; rw [sq, Finset.sum_mul_sum]
  have h2 : (∑ m : Fin N, ∑ n : Fin N, ∑ p : Fin N, ∑ q : Fin N,
      ((a m * a n * a p * a q : ℝ) : ℂ) *
        ((if q = m then 1 else 0) * (if n = p then 1 else 0))) =
      (((∑ n : Fin N, a n ^ 2) ^ 2 : ℝ) : ℂ) := by
    have ht (m n : Fin N) : (∑ p : Fin N, ∑ q : Fin N, ((a m * a n * a p * a q : ℝ) : ℂ) *
        ((if q = m then 1 else 0) * (if n = p then 1 else 0))) =
        ((a m : ℂ) ^ 2) * ((a n : ℂ) ^ 2) := by
      rw [Finset.sum_eq_single n (fun p _ hp ↦ by simp [hp.symm]) (by simp),
        Finset.sum_eq_single m (fun q _ hq ↦ by simp [hq]) (by simp)]
      simp only [↓reduceIte, mul_one]; push_cast; ring
    simp_rw [ht]; push_cast; rw [sq, Finset.sum_mul_sum]
  have h3 : (∑ m : Fin N, ∑ n : Fin N, ∑ p : Fin N, ∑ q : Fin N,
      ((a m * a n * a p * a q : ℝ) : ℂ) *
        ((if n = m then 1 else 0) * (if p = m then 1 else 0) * (if q = m then 1 else 0))) =
      ((∑ n : Fin N, a n ^ 4 : ℝ) : ℂ) := by
    have ht (m : Fin N) : (∑ n : Fin N, ∑ p : Fin N, ∑ q : Fin N,
        ((a m * a n * a p * a q : ℝ) : ℂ) *
          ((if n = m then 1 else 0) * (if p = m then 1 else 0) * (if q = m then 1 else 0))) =
        ((a m : ℂ) ^ 4) := by
      rw [Finset.sum_eq_single m (fun n _ hn ↦ by simp [hn]) (by simp),
        Finset.sum_eq_single m (fun p _ hp ↦ by simp [hp]) (by simp),
        Finset.sum_eq_single m (fun q _ hq ↦ by simp [hq]) (by simp)]
      simp only [↓reduceIte, mul_one]; push_cast; ring
    simp_rw [ht]; push_cast; rfl
  rw [h1, h2, h3]; push_cast; ring

/-- Exact conditional second moment over uniform i.i.d. phases:
$\mathbb{E}_{\boldsymbol{\phi}}[H_u^2 \mid \mathbf{u}, \mathbf{h}] =
2 (\sum_n |u_n|^2 |h_n|^2)^2 - \sum_n |u_n|^4 |h_n|^4$. -/
theorem integral_compositeGain_sq_phaseVecLaw_uniform {N : ℕ} (u h : Fin N → ℂ) :
    ∫ φ, (compositeGain u h φ) ^ 2 ∂phaseVecLaw uniformSinglePhaseMeasure N =
      2 * (∑ n : Fin N, (‖u n‖ * ‖h n‖) ^ 2) ^ 2 - ∑ n : Fin N, (‖u n‖ * ‖h n‖) ^ 4 := by
  let ν := phaseVecLaw uniformSinglePhaseMeasure N
  let a : Fin N → ℝ := fun n ↦ ‖u n‖ * ‖h n‖
  let e : Fin N → (Fin N → ℝ) → ℂ := fun n φ ↦ Complex.exp (I * (φ n : ℂ))
  let S : (Fin N → ℝ) → ℂ := fun φ ↦ ∑ n : Fin N, (a n : ℂ) * e n φ
  let Q (m n p q : Fin N) (φ : Fin N → ℝ) : ℂ :=
    ∏ k : Fin N, Complex.exp (I * ((quadDeg m n p q k : ℤ) * (φ k : ℂ)))
  have hprod_exp (m n p q : Fin N) (φ : Fin N → ℝ) :
      e m φ * star (e n φ) * e p φ * star (e q φ) = Q m n p q φ := by
    have hst (j : Fin N) : star (e j φ) = Complex.exp (-(I * (φ j : ℂ))) := by
      simp only [e, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]; congr 1; ring
    rw [hst n, hst q, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    dsimp only [Q, e]; rw [← Complex.exp_sum]
    congr 1; simp only [quadDeg, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one,
      Int.cast_zero, add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hcg (φ : Fin N → ℝ) : ((compositeGain u h φ ^ 2 : ℝ) : ℂ) =
      ∑ m : Fin N, ∑ n : Fin N, ∑ p : Fin N, ∑ q : Fin N,
        ((a m * a n * a p * a q : ℝ) : ℂ) * Q m n p q φ := by
    have hnorm : ((compositeGain u h φ : ℝ) : ℂ) = S φ * star (S φ) := by
      rw [compositeGain_def, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hss : S φ * star (S φ) = ∑ m : Fin N, ∑ n : Fin N,
        ((a m * a n : ℝ) : ℂ) * (e m φ * star (e n φ)) := by
      simp only [S, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
        by push_cast; ring
    rw [Complex.ofReal_pow, hnorm, sq, hss, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← hprod_exp]; push_cast; ring
  have hterm_int (m n p q : Fin N) :
      Integrable (fun φ : Fin N → ℝ ↦ ((a m * a n * a p * a q : ℝ) : ℂ) * Q m n p q φ) ν :=
    Integrable.of_bound (by dsimp [Q]; fun_prop : Continuous _).aestronglyMeasurable
      |a m * a n * a p * a q| (.of_forall fun φ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_prod,
          Finset.prod_eq_one fun k _ ↦ by
            rw [mul_comm I, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
              Complex.norm_exp_ofReal_mul_I], mul_one])
  have hterm_val (m n p q : Fin N) : ∫ φ : Fin N → ℝ, Q m n p q φ ∂ν =
      if (m = n ∧ p = q) ∨ (m = q ∧ p = n) then (1 : ℂ) else 0 := by
    dsimp only [ν, Q]; rw [phaseVecLaw_def,
      MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin N ↦ ℝ)
        (f := fun k (θ : ℝ) ↦ Complex.exp (I * ((quadDeg m n p q k : ℤ) * (θ : ℂ))))]
    simp_rw [integral_exp_int_mul_uniformSinglePhaseMeasure]
    by_cases hcond : (m = n ∧ p = q) ∨ (m = q ∧ p = n)
    · simp [hcond, (forall_quadDeg_eq_zero_iff m n p q).mpr hcond]
    · have hnot : ¬ ∀ k : Fin N, quadDeg m n p q k = 0 := by rwa [forall_quadDeg_eq_zero_iff]
      push Not at hnot; obtain ⟨k₀, hk₀⟩ := hnot; simp only [hcond, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
  have hc : ((∫ φ, (compositeGain u h φ) ^ 2 ∂ν : ℝ) : ℂ) =
      ((2 * (∑ n : Fin N, (a n) ^ 2) ^ 2 - ∑ n : Fin N, (a n) ^ 4 : ℝ) : ℂ) := by
    rw [show ((∫ φ, (compositeGain u h φ) ^ 2 ∂ν : ℝ) : ℂ) =
      ∫ φ, ((compositeGain u h φ ^ 2 : ℝ) : ℂ) ∂ν from (integral_ofReal (𝕜 := ℂ)).symm]
    simp_rw [hcg]
    have hi4 (m : Fin N) := fun n p q ↦ hterm_int m n p q
    simp_rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
        integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hi4 m n p q,
      integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun p _ ↦
        integrable_finsetSum _ fun q _ ↦ hi4 _ n p q,
      integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hi4 _ _ p q,
      integral_finsetSum _ fun q _ ↦ hi4 _ _ _ q, integral_const_mul, hterm_val]
    exact quadSum_eval a
  exact Complex.ofReal_injective hc


/-! ### Section 2: Unconditional Relative Variance Lower Bound and $R_t \not\sim R_t^+$ -/

theorem mp_singleUser_prodAssoc {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (ν_phi : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν_phi] :
    MeasurePreserving (MeasurableEquiv.prodAssoc :
        ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ≃ᵐ SingleUserSample N)
      (((properComplexGaussianMeasure 0 C).prod (properComplexGaussianMeasure 0 C)).prod ν_phi)
      (singleUserGaussianLaw C C ν_phi) :=
  measurePreserving_prodAssoc (properComplexGaussianMeasure 0 C)
    (properComplexGaussianMeasure 0 C) ν_phi

private theorem mp_twoUserGainT {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    MeasurePreserving (fun ω : TwoUserSample N ↦ (ω.2.1, (ω.1, ω.2.2.2.1)))
      ((properComplexGaussianMeasure 0 C).prod ((properComplexGaussianMeasure 0 C).prod
        ((properComplexGaussianMeasure 0 C).prod ((phaseVecLaw ν_t N).prod (phaseVecLaw ν_r N)))))
      (singleUserGaussianLaw C C (phaseVecLaw ν_t N)) := by
  let μ := properComplexGaussianMeasure 0 C
  let ν₁ := phaseVecLaw ν_t N; let ν₂ := phaseVecLaw ν_r N
  have hf : MeasurePreserving (fun p : (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      (p.1, p.2.2.1)) (μ.prod (μ.prod (ν₁.prod ν₂))) (μ.prod ν₁) :=
    (MeasurePreserving.id μ).prod ((measurePreserving_fst (μ := ν₁)).comp
      (measurePreserving_snd (μ := μ)))
  exact ((measurePreserving_prodAssoc μ μ ν₁).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ν₁)).comp
      (measurePreserving_prodAssoc μ μ ν₁).symm)).comp ((MeasurePreserving.id μ).prod hf)

private theorem integral_mp_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq] at hg ⊢; exact (integral_map hmp.measurable.aemeasurable hg).symm

theorem twoUserLaw_eq_singleUser_integral {N_h N : ℕ} {l w l_0 lam : ℝ}
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r]
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (twoUserGainT ω) ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N =
      ∫ p : SingleUserSample N, g (compositeGain p.1 p.2.1 p.2.2)
        ∂singleUserGaussianLaw (spatialCorrMatrixComplex N_h l w l_0 lam N)
          (spatialCorrMatrixComplex N_h l w l_0 lam N) (phaseVecLaw ν_t N) := by
  rw [twoUserLaw_def, fadingLaw_def]
  have hcg : Continuous (fun p : SingleUserSample N ↦ compositeGain p.1 p.2.1 p.2.2) := by
    simp_rw [compositeGain_def]; fun_prop
  have hrew : (fun ω : TwoUserSample N ↦ g (twoUserGainT ω)) =
      (fun p : SingleUserSample N ↦ g (compositeGain p.1 p.2.1 p.2.2)) ∘
        (fun ω ↦ (ω.2.1, (ω.1, ω.2.2.2.1))) := by
    ext ω; simp [twoUserGainT_apply]
  rw [hrew]
  exact integral_mp_eq (mp_twoUserGainT _ ν_t ν_r) (hg.comp hcg.measurable).aestronglyMeasurable

theorem integral_twoUserProcessPrefix_twoUser {N_h N : ℕ} {l w l_0 lam : ℝ}
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r]
    {f : TwoUserSample N → ℝ} (hf : AEStronglyMeasurable f (twoUserLaw N_h l w l_0 lam ν_t ν_r N)) :
    ∫ ω, f (twoUserProcessPrefix N ω) ∂twoUserProcessLaw N_h l w l_0 lam ν_t ν_r =
      ∫ ω, f ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N := by
  have hm : Measurable (twoUserProcessPrefix N) := by
    change Measurable (fun ω ↦ twoUserProcessPrefix N ω)
    simp_rw [twoUserProcessPrefix_apply]; fun_prop
  rw [← map_twoUserProcessPrefix_twoUserProcessLaw N_h l w l_0 lam ν_t ν_r N] at hf ⊢
  exact (integral_map hm.aemeasurable hf).symm

theorem integral_twoUserProcessPrefix_uncorr {N : ℕ} {ν_t ν_r : Measure ℝ}
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r]
    {f : TwoUserSample N → ℝ} (hf : AEStronglyMeasurable f (uncorrTwoUserLaw ν_t ν_r N)) :
    ∫ ω, f (twoUserProcessPrefix N ω) ∂uncorrTwoUserProcessLaw ν_t ν_r =
      ∫ ω, f ω ∂uncorrTwoUserLaw ν_t ν_r N := by
  have hm : Measurable (twoUserProcessPrefix N) := by
    change Measurable (fun ω ↦ twoUserProcessPrefix N ω)
    simp_rw [twoUserProcessPrefix_apply]; fun_prop
  rw [← map_twoUserProcessPrefix_uncorrTwoUserProcessLaw ν_t ν_r N] at hf ⊢
  exact (integral_map hm.aemeasurable hf).symm

private theorem integral_sq_ge_sq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) :
    (∫ ω, X ω ∂μ) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
  set m := ∫ ω, X ω ∂μ
  have h1 := integral_add (hX2.sub (hX.const_mul (2 * m))) (integrable_const (m ^ 2))
  have h2 := integral_sub hX2 (hX.const_mul (2 * m))
  have hnn : 0 ≤ ∫ ω, (X ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun ω ↦ (X ω - m) ^ 2) = fun ω ↦ (X ω ^ 2 - 2 * m * X ω) + m ^ 2 by ext; ring] at hnn
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  linarith [integral_const_mul (μ := μ) (2 * m) X,
    (by simp [Measure.real_def] : ∫ _ : Ω, m ^ 2 ∂μ = m ^ 2)]

/-- Mean of `compositeGain` on `singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N)`
equals $N$ for any PSD covariance matrix $C$ with unit diagonal. -/
theorem integral_compositeGain_singleUser_uniform {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) :
    ∫ p : SingleUserSample N, compositeGain p.1 p.2.1 p.2.2
        ∂singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N) = (N : ℝ) := by
  let μ_G := properComplexGaussianMeasure 0 C
  let ν := phaseVecLaw uniformSinglePhaseMeasure N
  have hint := integrable_compositeGain_properComplexGaussianMeasure C C ν
  have hmp := mp_singleUser_prodAssoc C ν
  rw [← hmp.integral_comp']
  have hint' : Integrable (fun q : ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ↦
      compositeGain q.1.1 q.1.2 q.2) ((μ_G.prod μ_G).prod ν) :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.prodAssoc :
        ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ≃ᵐ SingleUserSample N).measurableEmbedding).mpr
      hint
  change ∫ q : ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ),
    compositeGain q.1.1 q.1.2 q.2 ∂((μ_G.prod μ_G).prod ν) = (N : ℝ)
  rw [integral_prod _ hint']
  simp_rw [show ∀ q : (Fin N → ℂ) × (Fin N → ℂ), ∫ φ, compositeGain q.1 q.2 φ ∂ν =
      ∑ n : Fin N, ‖q.1 n‖ ^ 2 * ‖q.2 n‖ ^ 2 from
    fun q ↦ integral_compositeGain_phaseVecLaw_uniform q.1 q.2]
  have hint_sq (n : Fin N) : Integrable (fun w : Fin N → ℂ ↦ ‖w n‖ ^ 2) μ_G :=
    integrable_norm_pow_properComplexGaussianMeasure C n (by norm_num)
  rw [integral_finsetSum _ fun n _ ↦ (hint_sq n).mul_prod (hint_sq n)]
  have hterm (n : Fin N) :
      ∫ q : (Fin N → ℂ) × (Fin N → ℂ), ‖q.1 n‖ ^ 2 * ‖q.2 n‖ ^ 2 ∂(μ_G.prod μ_G) = 1 := by
    rw [integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u n‖ ^ 2)
      (g := fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2)]
    have h1 := prop1_envelope_corr_diag hC n (hdiag n)
    simp_rw [sq] at h1 ⊢; rw [h1, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Unconditional relative variance lower bound $\mathrm{Var}[H_t] / \mathbb{E}[H_t]^2 \ge 1 - 4/N$
at uniform phase errors (`uniformSinglePhaseMeasure`) for any PSD $C$ with unit diagonal
($N \ge 1$). -/
theorem relVar_compositeGain_singleUser_uniform_ge {N : ℕ} (hN : 1 ≤ N)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) :
    let μ := singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N)
    1 - 4 / (N : ℝ) ≤
      (∫ p : SingleUserSample N, (compositeGain p.1 p.2.1 p.2.2 -
          ∫ p', compositeGain p'.1 p'.2.1 p'.2.2 ∂μ) ^ 2 ∂μ) /
        (∫ p : SingleUserSample N, compositeGain p.1 p.2.1 p.2.2 ∂μ) ^ 2 := by
  intro μ
  let μ_G := properComplexGaussianMeasure 0 C
  let ν := phaseVecLaw uniformSinglePhaseMeasure N
  have hmean : ∫ p, compositeGain p.1 p.2.1 p.2.2 ∂μ = (N : ℝ) :=
    integral_compositeGain_singleUser_uniform hC hdiag
  have h1 := integrable_compositeGain_properComplexGaussianMeasure C C ν
  have h2 := integrable_compositeGain_sq_properComplexGaussianMeasure C C ν
  have hmp := mp_singleUser_prodAssoc C ν
  have h2' : Integrable (fun q : ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ↦
      (compositeGain q.1.1 q.1.2 q.2) ^ 2) ((μ_G.prod μ_G).prod ν) :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.prodAssoc :
        ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ≃ᵐ SingleUserSample N).measurableEmbedding).mpr
      h2
  have hsq_eq : ∫ p, (compositeGain p.1 p.2.1 p.2.2) ^ 2 ∂μ =
      ∫ q : (Fin N → ℂ) × (Fin N → ℂ),
        (2 * (∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2) ^ 2 - ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 4)
        ∂(μ_G.prod μ_G) := by
    rw [← hmp.integral_comp']
    change ∫ q : ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ),
      (compositeGain q.1.1 q.1.2 q.2) ^ 2 ∂((μ_G.prod μ_G).prod ν) = _
    rw [integral_prod _ h2']
    exact integral_congr_ae
      (.of_forall fun q ↦ integral_compositeGain_sq_phaseVecLaw_uniform q.1 q.2)
  have hint_a2 (n : Fin N) : Integrable (fun q : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (‖q.1 n‖ * ‖q.2 n‖) ^ 2) (μ_G.prod μ_G) := by
    have hg := integrable_norm_pow_properComplexGaussianMeasure C n (p := 2) (by norm_num)
    simpa [mul_pow] using hg.mul_prod hg
  have hint_a4 (n : Fin N) : Integrable (fun q : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (‖q.1 n‖ * ‖q.2 n‖) ^ 4) (μ_G.prod μ_G) := by
    have hg := integrable_norm_pow_properComplexGaussianMeasure C n (p := 4) (by norm_num)
    simpa [mul_pow] using hg.mul_prod hg
  have hint_sum2 : Integrable (fun q : (Fin N → ℂ) × (Fin N → ℂ) ↦
      ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2) (μ_G.prod μ_G) :=
    integrable_finsetSum _ fun n _ ↦ hint_a2 n
  have hint_sum2_sq : Integrable (fun q : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2) ^ 2) (μ_G.prod μ_G) := by
    refine ((integrable_finsetSum Finset.univ fun n _ ↦ hint_a4 n).const_mul (N : ℝ)).mono'
      (by fun_prop : Continuous (fun q : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2) ^ 2)).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun n ↦ (‖q.1 n‖ * ‖q.2 n‖) ^ 2)
    simpa [← pow_mul] using this
  have hsum2_mean : ∫ q : (Fin N → ℂ) × (Fin N → ℂ), ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2
      ∂(μ_G.prod μ_G) = (N : ℝ) := by
    rw [integral_finsetSum _ fun n _ ↦ hint_a2 n]
    have h1n (n : Fin N) : ∫ q : (Fin N → ℂ) × (Fin N → ℂ), (‖q.1 n‖ * ‖q.2 n‖) ^ 2
        ∂(μ_G.prod μ_G) = 1 := by
      simp_rw [mul_pow]
      rw [integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u n‖ ^ 2)
        (g := fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2)]
      have hd := prop1_envelope_corr_diag hC n (hdiag n)
      simp_rw [sq] at hd ⊢; rw [hd, mul_one]
    simp_rw [h1n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum2_sq_ge : (N : ℝ) ^ 2 ≤ ∫ q : (Fin N → ℂ) × (Fin N → ℂ),
      (∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2) ^ 2 ∂(μ_G.prod μ_G) := by
    rw [← hsum2_mean]; exact integral_sq_ge_sq_integral (μ_G.prod μ_G) hint_sum2 hint_sum2_sq
  have hsum4_eq : ∫ q : (Fin N → ℂ) × (Fin N → ℂ), ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 4
      ∂(μ_G.prod μ_G) = 4 * (N : ℝ) := by
    rw [integral_finsetSum _ fun n _ ↦ hint_a4 n]
    have h4n (n : Fin N) : ∫ q : (Fin N → ℂ) × (Fin N → ℂ), (‖q.1 n‖ * ‖q.2 n‖) ^ 4
        ∂(μ_G.prod μ_G) = 4 := by
      simp_rw [mul_pow]
      rw [integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u n‖ ^ 4)
        (g := fun h : Fin N → ℂ ↦ ‖h n‖ ^ 4),
        integral_norm_pow_four_properComplexGaussianMeasure hC hdiag n]; norm_num
    simp_rw [h4n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsq_ge : 2 * (N : ℝ) ^ 2 - 4 * (N : ℝ) ≤ ∫ p, (compositeGain p.1 p.2.1 p.2.2) ^ 2 ∂μ := by
    have hsub :=
      integral_sub (hint_sum2_sq.const_mul 2) (integrable_finsetSum Finset.univ fun n _ ↦ hint_a4 n)
    rw [hsq_eq, hsub, integral_const_mul, hsum4_eq]; linarith
  have hvar_eq : ∫ p, (compositeGain p.1 p.2.1 p.2.2 - (N : ℝ)) ^ 2 ∂μ =
      ∫ p, (compositeGain p.1 p.2.1 p.2.2) ^ 2 ∂μ - (N : ℝ) ^ 2 := by
    have h1' := integral_add (h2.sub (h1.const_mul (2 * (N : ℝ)))) (integrable_const ((N : ℝ) ^ 2))
    have h2'' := integral_sub h2 (h1.const_mul (2 * (N : ℝ)))
    have hrew : (fun p : SingleUserSample N ↦ (compositeGain p.1 p.2.1 p.2.2 - (N : ℝ)) ^ 2) =
        fun p ↦ ((compositeGain p.1 p.2.1 p.2.2) ^ 2 -
          2 * (N : ℝ) * compositeGain p.1 p.2.1 p.2.2) + (N : ℝ) ^ 2 := by ext p; ring
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1' h2''
    rw [hrew, h1', h2'', integral_const_mul, integral_const, probReal_univ, one_smul, hmean]; ring
  rw [hmean, hvar_eq, le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hN))]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (1 - 4 / (N : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 - 4 * (N : ℝ) := by field_simp [hN_ne]
  linarith

/-- **Appendix F**: on `twoUserLaw` with uniform phase errors
($\epsilon_t = 0$), the relative variance satisfies
$\mathrm{Var}[H_t]/\mathbb{E}[H_t]^2 \ge 1 - 4/N$ for all $N \ge 1$. -/
theorem appendixF_uniformPhase_relVar_twoUserLaw_ge (N_h : ℕ) (l w l_0 lam : ℝ)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] {N : ℕ} (hN : 1 ≤ N) :
    let μ := twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N
    1 - 4 / (N : ℝ) ≤
      (∫ ω, (twoUserGainT ω - ∫ ω', twoUserGainT ω' ∂μ) ^ 2 ∂μ) /
        (∫ ω, twoUserGainT ω ∂μ) ^ 2 := by
  intro μ
  have hmean : ∫ ω, twoUserGainT ω ∂μ = ∫ p : SingleUserSample N, compositeGain p.1 p.2.1 p.2.2
      ∂singleUserGaussianLaw (spatialCorrMatrixComplex N_h l w l_0 lam N)
        (spatialCorrMatrixComplex N_h l w l_0 lam N) (phaseVecLaw uniformSinglePhaseMeasure N) :=
    twoUserLaw_eq_singleUser_integral measurable_id
  have hvar : ∫ ω, (twoUserGainT ω - ∫ ω', twoUserGainT ω' ∂μ) ^ 2 ∂μ =
      ∫ p : SingleUserSample N, (compositeGain p.1 p.2.1 p.2.2 -
        ∫ p', compositeGain p'.1 p'.2.1 p'.2.2
          ∂singleUserGaussianLaw (spatialCorrMatrixComplex N_h l w l_0 lam N)
            (spatialCorrMatrixComplex N_h l w l_0 lam N)
            (phaseVecLaw uniformSinglePhaseMeasure N)) ^ 2
        ∂singleUserGaussianLaw (spatialCorrMatrixComplex N_h l w l_0 lam N)
          (spatialCorrMatrixComplex N_h l w l_0 lam N)
          (phaseVecLaw uniformSinglePhaseMeasure N) := by
    rw [hmean]
    exact twoUserLaw_eq_singleUser_integral (g := fun x ↦ (x - _) ^ 2) (by fun_prop)
  rw [hvar, hmean]
  exact relVar_compositeGain_singleUser_uniform_ge hN
    (posSemidef_spatialCorrMatrixComplex N_h l w l_0 lam N) fun m ↦ by simp

private theorem not_tendsto_zero_of_eventually_ge_sub_div {ι : Type*} {F : Filter ι} [F.NeBot]
    {N : ι → ℕ} (hN : Tendsto N F atTop) {f : ι → ℝ}
    (hge : ∀ᶠ k in F, 1 - 4 / (N k : ℝ) ≤ f k) : ¬ Tendsto f F (nhds 0) := by
  intro hlim
  obtain ⟨k, hk8, hkf, hklt⟩ :=
    ((hN.eventually_ge_atTop 8).and
      (hge.and (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  have : (8 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hk8
  have : 4 / (N k : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- **Appendix F**: on `twoUserLaw` at $\epsilon_t = 0$,
$\mathrm{Var}[H_t] / \mathbb{E}[H_t]^2$ does NOT converge to $0$ as $N(k) \to \infty$. -/
theorem appendixF_uniformPhase_relVar_twoUserLaw_not_tendsto_zero {ι : Type*} {F : Filter ι}
    [F.NeBot] {N_h N : ι → ℕ} {l w l_0 lam : ℝ} (hN : Tendsto N F atTop)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    ¬ Tendsto (fun k ↦
      let μ := twoUserLaw (N_h k) l w l_0 lam uniformSinglePhaseMeasure ν_r (N k)
      (∫ ω, (twoUserGainT ω - ∫ ω', twoUserGainT ω' ∂μ) ^ 2 ∂μ) /
        (∫ ω, twoUserGainT ω ∂μ) ^ 2) F (nhds 0) :=
  not_tendsto_zero_of_eventually_ge_sub_div hN
    ((hN.eventually_ge_atTop 1).mono fun k hk ↦
      appendixF_uniformPhase_relVar_twoUserLaw_ge (N_h k) l w l_0 lam ν_r hk)

/-- **Appendix F**: on `uncorrTwoUserLaw` at $\epsilon_t = 0$,
$\mathrm{Var}[H_t] / \mathbb{E}[H_t]^2$ does NOT converge to $0$ as $N(k) \to \infty$. -/
theorem appendixF_uniformPhase_relVar_uncorrTwoUserLaw_not_tendsto_zero {ι : Type*} {F : Filter ι}
    [F.NeBot] {N : ι → ℕ} (hN : Tendsto N F atTop) (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    ¬ Tendsto (fun k ↦
      let μ := uncorrTwoUserLaw uniformSinglePhaseMeasure ν_r (N k)
      (∫ ω, (twoUserGainT ω - ∫ ω', twoUserGainT ω' ∂μ) ^ 2 ∂μ) /
        (∫ ω, twoUserGainT ω ∂μ) ^ 2) F (nhds 0) := by
  simpa only [uncorrTwoUserLaw_eq_twoUserLaw] using
    appendixF_uniformPhase_relVar_twoUserLaw_not_tendsto_zero (N_h := fun _ ↦ 1) (l := 1)
      (w := 1 / 2) (l_0 := 0) (lam := 1) hN ν_r

/-- **Appendix F**: on `twoUserProcessLaw` at $\epsilon_t = 0$,
$\mathrm{Var}[H_t] / \mathbb{E}[H_t]^2$ does NOT converge to $0$ as $N(k) \to \infty$. -/
theorem appendixF_uniformPhase_relVar_twoUserProcessLaw_not_tendsto_zero {ι : Type*} {F : Filter ι}
    [F.NeBot] {N_h : ℕ} {N : ι → ℕ} {l w l_0 lam : ℝ} (hN : Tendsto N F atTop)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    ¬ Tendsto (fun k ↦
      let μ := twoUserProcessLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r
      let H := fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω)
      (∫ ω, (H ω - ∫ ω', H ω' ∂μ) ^ 2 ∂μ) / (∫ ω, H ω ∂μ) ^ 2) F (nhds 0) := by
  have heq (k : ι) :
      (let μ := twoUserProcessLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r
       let H := fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω)
       (∫ ω, (H ω - ∫ ω', H ω' ∂μ) ^ 2 ∂μ) / (∫ ω, H ω ∂μ) ^ 2) =
      (let μ := twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r (N k)
       (∫ ω, (twoUserGainT ω - ∫ ω', twoUserGainT ω' ∂μ) ^ 2 ∂μ) /
         (∫ ω, twoUserGainT ω ∂μ) ^ 2) := by
    have hc : Continuous (twoUserGainT (N := N k)) := by
      change Continuous (fun ω : TwoUserSample (N k) ↦ twoUserGainT ω)
      simp_rw [twoUserGainT_apply, compositeGain_def]; fun_prop
    have h1 := integral_twoUserProcessPrefix_twoUser hc.aestronglyMeasurable
      (N_h := N_h) (l := l) (w := w) (l_0 := l_0) (lam := lam)
      (ν_t := uniformSinglePhaseMeasure) (ν_r := ν_r)
    have h2 := integral_twoUserProcessPrefix_twoUser
      ((hc.sub continuous_const).pow 2).aestronglyMeasurable
      (f := fun ω ↦ (twoUserGainT ω - ∫ ω', twoUserGainT ω'
        ∂twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r (N k)) ^ 2)
      (N_h := N_h) (l := l) (w := w) (l_0 := l_0) (lam := lam)
      (ν_t := uniformSinglePhaseMeasure) (ν_r := ν_r)
    dsimp only; rw [h1, h2]
  simpa only [heq] using
    appendixF_uniformPhase_relVar_twoUserLaw_not_tendsto_zero (N_h := fun _ ↦ N_h) hN ν_r

/-- **Appendix F**: on `uncorrTwoUserProcessLaw` at $\epsilon_t = 0$,
$\mathrm{Var}[H_t] / \mathbb{E}[H_t]^2$ does NOT converge to $0$ as $N(k) \to \infty$. -/
theorem appendixF_uniformPhase_relVar_uncorrTwoUserProcessLaw_not_tendsto_zero {ι : Type*}
    {F : Filter ι} [F.NeBot] {N : ι → ℕ} (hN : Tendsto N F atTop)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    ¬ Tendsto (fun k ↦
      let μ := uncorrTwoUserProcessLaw uniformSinglePhaseMeasure ν_r
      let H := fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω)
      (∫ ω, (H ω - ∫ ω', H ω' ∂μ) ^ 2 ∂μ) / (∫ ω, H ω ∂μ) ^ 2) F (nhds 0) := by
  have heq (k : ι) :
      (let μ := uncorrTwoUserProcessLaw uniformSinglePhaseMeasure ν_r
       let H := fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω)
       (∫ ω, (H ω - ∫ ω', H ω' ∂μ) ^ 2 ∂μ) / (∫ ω, H ω ∂μ) ^ 2) =
      (let μ := uncorrTwoUserLaw uniformSinglePhaseMeasure ν_r (N k)
       (∫ ω, (twoUserGainT ω - ∫ ω', twoUserGainT ω' ∂μ) ^ 2 ∂μ) /
         (∫ ω, twoUserGainT ω ∂μ) ^ 2) := by
    have hc : Continuous (twoUserGainT (N := N k)) := by
      change Continuous (fun ω : TwoUserSample (N k) ↦ twoUserGainT ω)
      simp_rw [twoUserGainT_apply, compositeGain_def]; fun_prop
    have h1 := integral_twoUserProcessPrefix_uncorr hc.aestronglyMeasurable
      (ν_t := uniformSinglePhaseMeasure) (ν_r := ν_r)
    have h2 := integral_twoUserProcessPrefix_uncorr
      ((hc.sub continuous_const).pow 2).aestronglyMeasurable
      (f := fun ω ↦ (twoUserGainT ω - ∫ ω', twoUserGainT ω'
        ∂uncorrTwoUserLaw uniformSinglePhaseMeasure ν_r (N k)) ^ 2)
      (ν_t := uniformSinglePhaseMeasure) (ν_r := ν_r)
    dsimp only; rw [h1, h2]
  simpa only [heq] using appendixF_uniformPhase_relVar_uncorrTwoUserLaw_not_tendsto_zero hN ν_r

private theorem rateT_pos_of_integral_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Ω → ℝ} (hH_int : Integrable H μ)
    (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H ω) (hH_mean : 0 < ∫ ω, H ω ∂μ) {gamma_0 q_t eta_t α : ℝ}
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) :
    0 < rateT μ gamma_0 q_t eta_t α H := by
  let c := gamma_0 * q_t ^ 2 * eta_t * α ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hint_log : Integrable (fun ω ↦ Real.logb 2 (1 + c * H ω)) μ :=
    integrable_logb_one_add hc.le hH_int hH_nn
  have hlog_nn : 0 ≤ᵐ[μ] fun ω ↦ Real.logb 2 (1 + c * H ω) :=
    hH_nn.mono fun ω hω ↦ Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hc.le hω])
  rw [rateT_def]; simp_rw [postSNR_T_def]
  change 0 < ∫ ω, Real.logb 2 (1 + c * H ω) ∂μ
  refine lt_of_le_of_ne (integral_nonneg_of_ae hlog_nn) fun h0 ↦ ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hlog_nn hint_log).mp h0.symm
  have hH0 : H =ᵐ[μ] 0 := by
    filter_upwards [hH_nn, hae0] with ω hω hlog0
    dsimp only [Pi.zero_apply] at hlog0 ⊢
    have h1 : Real.log (1 + c * H ω) = 0 :=
      (div_eq_zero_iff.mp (by simpa [Real.logb] using hlog0)).resolve_right
        (Real.log_pos one_lt_two).ne'
    have h2 : 1 + c * H ω = 1 := by
      rw [← Real.exp_log (by linarith [mul_nonneg hc.le hω] : 0 < 1 + c * H ω), h1, Real.exp_zero]
    exact (mul_eq_zero.mp (by linarith : c * H ω = 0)).resolve_left hc.ne'
  have h0' : ∫ ω, H ω ∂μ = 0 := by rw [integral_congr_ae hH0]; simp
  linarith

/-- Strictly positive rate $R_t > 0$ on `twoUserLaw` at $\epsilon_t = 0$ whenever $N \ge 1$. -/
theorem remark6_uniformPhase_rateT_pos {N_h N : ℕ} (hN : 1 ≤ N)
    {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0)
    (het : 0 < eta_t) (hα : α ≠ 0) (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    0 < rateT (twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N)
      gamma_0 q_t eta_t α twoUserGainT := by
  have hmean : ∫ ω, twoUserGainT ω
      ∂twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N = (N : ℝ) := by
    rw [twoUserLaw_eq_singleUser_integral (g := fun x ↦ x) measurable_id]
    exact integral_compositeGain_singleUser_uniform
      (posSemidef_spatialCorrMatrixComplex N_h l w l_0 lam N) fun m ↦ by simp
  exact rateT_pos_of_integral_pos
    (integrable_twoUserLaw_compositeGain_sq N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N).2.1
    (.of_forall fun ω ↦ by rw [twoUserGainT_apply]; exact compositeGain_nonneg _ _ _)
    (by rw [hmean]; exact Nat.cast_pos.mpr hN) hg0 hqt het hα

private theorem not_asymp_zero_fn {ι : Type*} {F : Filter ι} [F.NeBot] (f : ι → ℝ) :
    ¬ AsymptoticallyEquivalentAlong F f (fun _ ↦ 0) := by
  intro h
  simp only [AsymptoticallyEquivalentAlong_iff, div_zero] at h
  exact one_ne_zero (tendsto_nhds_unique h tendsto_const_nhds)

/-- **Remark 6**: at $\epsilon_t = 0$, $R_t^+ = 0$ identically while $R_t > 0$, so
$R_t \not\sim R_t^+$ on `twoUserLaw`. -/
theorem remark6_uniformPhase_rateT_not_asymp_rateTLargeArray {ι : Type*} {F : Filter ι} [F.NeBot]
    {N_h N : ι → ℕ} {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (ν_r : Measure ℝ) :
    ¬ AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserLaw (N_h k) l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT)
      (fun k ↦ rateTLargeArray (N k) gamma_0 q_t eta_t α 0) := by
  simp_rw [remark6_rateTLargeArray_zero]; exact not_asymp_zero_fn _

/-- **Remark 6**: $R_t \not\sim R_t^+$ at $\epsilon_t = 0$ on
`uncorrTwoUserLaw`. -/
theorem remark6_uniformPhase_uncorrTwoUserLaw_rateT_not_asymp_rateTLargeArray {ι : Type*}
    {F : Filter ι} [F.NeBot] {N : ι → ℕ} {gamma_0 q_t eta_t α : ℝ} (ν_r : Measure ℝ) :
    ¬ AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (uncorrTwoUserLaw uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT)
      (fun k ↦ rateTLargeArray (N k) gamma_0 q_t eta_t α 0) := by
  simp_rw [remark6_rateTLargeArray_zero]; exact not_asymp_zero_fn _

/-- **Remark 6**: $R_t \not\sim R_t^+$ at $\epsilon_t = 0$ on
`twoUserProcessLaw`. -/
theorem remark6_uniformPhase_twoUserProcessLaw_rateT_not_asymp_rateTLargeArray {ι : Type*}
    {F : Filter ι} [F.NeBot] {N_h : ℕ} {N : ι → ℕ} {l w l_0 lam gamma_0 q_t eta_t α : ℝ}
    (ν_r : Measure ℝ) :
    ¬ AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserProcessLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r)
        gamma_0 q_t eta_t α (fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω)))
      (fun k ↦ rateTLargeArray (N k) gamma_0 q_t eta_t α 0) := by
  simp_rw [remark6_rateTLargeArray_zero]; exact not_asymp_zero_fn _

/-- **Remark 6**: $R_t \not\sim R_t^+$ at $\epsilon_t = 0$ on
`uncorrTwoUserProcessLaw`. -/
theorem remark6_uniformPhase_uncorrTwoUserProcessLaw_rateT_not_asymp_rateTLargeArray {ι : Type*}
    {F : Filter ι} [F.NeBot] {N : ι → ℕ} {gamma_0 q_t eta_t α : ℝ} (ν_r : Measure ℝ) :
    ¬ AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (uncorrTwoUserProcessLaw uniformSinglePhaseMeasure ν_r)
        gamma_0 q_t eta_t α (fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω)))
      (fun k ↦ rateTLargeArray (N k) gamma_0 q_t eta_t α 0) := by
  simp_rw [remark6_rateTLargeArray_zero]; exact not_asymp_zero_fn _

/-! ### Section 3: 2D Gaussian-Characteristic Laplace Identity & Persistent Additive Gap -/

/-- Exact 2D Gaussian-characteristic Laplace transform identity for `compositeGain` over
uniform i.i.d. phases ($\epsilon_t = 0$). -/
theorem integral_exp_neg_mul_compositeGain_phaseVecLaw_uniform {N : ℕ} (u h : Fin N → ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ φ, Real.exp (-s * compositeGain u h φ) ∂phaseVecLaw uniformSinglePhaseMeasure N =
      ∫ w : ℝ × ℝ, ∏ n : Fin N, ∫ θ,
        Real.cos (Real.sqrt (2 * s) * ‖u n‖ * ‖h n‖ * (w.1 * Real.cos θ + w.2 * Real.sin θ))
        ∂uniformSinglePhaseMeasure ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let ν := phaseVecLaw uniformSinglePhaseMeasure N
  let γ₁ : Measure ℝ := gaussianReal 0 1; let γ := γ₁.prod γ₁
  let r := Real.sqrt (2 * s); let a : Fin N → ℝ := fun n ↦ ‖u n‖ * ‖h n‖
  let S : (Fin N → ℝ) → ℂ := fun φ ↦ ∑ n : Fin N, (a n : ℂ) * Complex.exp (I * (φ n : ℂ))
  have hS_re (φ : Fin N → ℝ) : (S φ).re = ∑ n : Fin N, a n * Real.cos (φ n) := by
    simp only [S, Complex.re_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.re_ofReal_mul, mul_comm I, Complex.exp_ofReal_mul_I_re]
  have hS_im (φ : Fin N → ℝ) : (S φ).im = ∑ n : Fin N, a n * Real.sin (φ n) := by
    simp only [S, Complex.im_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.im_ofReal_mul, mul_comm I, Complex.exp_ofReal_mul_I_im]
  let F : (Fin N → ℝ) → ℝ × ℝ → ℂ := fun φ w ↦
    Complex.exp (((r * (S φ).re * w.1 + r * (S φ).im * w.2 : ℝ) : ℂ) * I)
  have hφ_eq (φ : Fin N → ℝ) :
      ((Real.exp (-s * compositeGain u h φ) : ℝ) : ℂ) = ∫ w : ℝ × ℝ, F φ w ∂γ := by
    have hgain : s * compositeGain u h φ = ((r * (S φ).re) ^ 2 + (r * (S φ).im) ^ 2) / 2 := by
      rw [compositeGain_def]; change s * ‖S φ‖ ^ 2 = _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        show (r * (S φ).re) ^ 2 + (r * (S φ).im) ^ 2 =
          r ^ 2 * ((S φ).re * (S φ).re + (S φ).im * (S φ).im) by ring,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]; ring
    have hcf (t : ℝ) : Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) = charFun γ₁ t := by
      simp [γ₁, charFun_gaussianReal]
    rw [Complex.ofReal_exp, neg_mul, hgain,
      show -(((r * (S φ).re) ^ 2 + (r * (S φ).im) ^ 2) / 2) =
        -((r * (S φ).re) ^ 2 / 2) + -((r * (S φ).im) ^ 2 / 2) by ring,
      Complex.ofReal_add, Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_neg,
      hcf (r * (S φ).re), hcf (r * (S φ).im), charFun_apply_real, charFun_apply_real,
      ← MeasureTheory.integral_prod_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hF_int : Integrable (Function.uncurry F) (ν.prod γ) :=
    Integrable.of_bound
      (by dsimp [Function.uncurry, F, S]; fun_prop : Continuous _).aestronglyMeasurable
      1 (.of_forall fun q ↦ by
        change ‖Complex.exp (((r * (S q.1).re * q.2.1 +
          r * (S q.1).im * q.2.2 : ℝ) : ℂ) * I)‖ ≤ 1
        rw [Complex.norm_exp_ofReal_mul_I])
  have hswap : ∫ φ, ∫ w : ℝ × ℝ, F φ w ∂γ ∂ν = ∫ w : ℝ × ℝ, ∫ φ, F φ w ∂ν ∂γ :=
    integral_integral_swap hF_int
  have hw_eval (w : ℝ × ℝ) : ∫ φ, F φ w ∂ν =
      ((∏ n : Fin N, ∫ θ, Real.cos (r * a n * (w.1 * Real.cos θ + w.2 * Real.sin θ))
        ∂uniformSinglePhaseMeasure : ℝ) : ℂ) := by
    let g_w : Fin N → ℝ → ℂ := fun n θ ↦
      Complex.exp (((r * a n * (w.1 * Real.cos θ + w.2 * Real.sin θ) : ℝ) : ℂ) * I)
    have hF_prod : (fun φ : Fin N → ℝ ↦ F φ w) = fun φ ↦ ∏ n : Fin N, g_w n (φ n) := by
      ext φ; dsimp only [F, g_w]; rw [← Complex.exp_sum]; congr 1
      rw [← Finset.sum_mul]; congr 1; rw [hS_re, hS_im]
      push_cast; simp only [Finset.mul_sum, Finset.sum_mul]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hF_prod, show ν = Measure.pi (fun _ : Fin N ↦ uniformSinglePhaseMeasure)
        from phaseVecLaw_def _ N,
      MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin N ↦ ℝ) (f := g_w)]
    have hreal (n : Fin N) : ∫ θ, g_w n θ ∂uniformSinglePhaseMeasure =
        ((∫ θ, Real.cos (r * a n * (w.1 * Real.cos θ + w.2 * Real.sin θ))
          ∂uniformSinglePhaseMeasure : ℝ) : ℂ) := by
      let ψ : ℂ → ℂ := fun z ↦
        Complex.exp (((r * a n * (w.1 * z.re + w.2 * z.im) : ℝ) : ℂ) * I)
      have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
      have hmap := map_exp_add_uniformSinglePhaseMeasure Real.pi
      have hm1 : Measurable (fun θ : ℝ ↦ Complex.exp (I * ((θ + Real.pi : ℝ) : ℂ))) := by fun_prop
      have hm2 : Measurable (fun θ : ℝ ↦ Complex.exp (I * (θ : ℂ))) := by fun_prop
      have hstar_eq : ∫ θ, (starRingEnd ℂ) (g_w n θ) ∂uniformSinglePhaseMeasure =
          ∫ θ, g_w n θ ∂uniformSinglePhaseMeasure := by
        have h1 := integral_map (μ := uniformSinglePhaseMeasure) hm1.aemeasurable
          hψ_cont.aestronglyMeasurable
        have h2 := integral_map (μ := uniformSinglePhaseMeasure) hm2.aemeasurable
          hψ_cont.aestronglyMeasurable
        rw [hmap, h2] at h1
        have hlhs : ∫ θ, (starRingEnd ℂ) (g_w n θ) ∂uniformSinglePhaseMeasure =
            ∫ x, ψ (Complex.exp (I * ((x + Real.pi : ℝ) : ℂ))) ∂uniformSinglePhaseMeasure := by
          refine integral_congr_ae (.of_forall fun θ ↦ ?_)
          dsimp [ψ, g_w]
          rw [mul_comm I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            Real.cos_add_pi, Real.sin_add_pi, ← Complex.exp_conj]
          congr 1; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
        have hrhs : ∫ x, ψ (Complex.exp (I * (x : ℂ))) ∂uniformSinglePhaseMeasure =
            ∫ θ, g_w n θ ∂uniformSinglePhaseMeasure := by
          refine integral_congr_ae (.of_forall fun θ ↦ ?_)
          dsimp [ψ, g_w]; rw [mul_comm I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        exact hlhs.trans (h1.symm.trans hrhs)
      rw [integral_conj] at hstar_eq
      have hre := (Complex.conj_eq_iff_re.mp hstar_eq).symm
      have hint_g : Integrable (g_w n) uniformSinglePhaseMeasure :=
        Integrable.of_bound (by dsimp [g_w]; fun_prop : Continuous _).aestronglyMeasurable 1
          (.of_forall fun θ ↦ by
            change ‖Complex.exp (((r * a n *
              (w.1 * Real.cos θ + w.2 * Real.sin θ) : ℝ) : ℂ) * I)‖ ≤ 1
            rw [Complex.norm_exp_ofReal_mul_I])
      rw [hre]; congr 1
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_g]
      exact integral_congr_ae (.of_forall fun θ ↦ by
        change (Complex.exp (((r * a n *
          (w.1 * Real.cos θ + w.2 * Real.sin θ) : ℝ) : ℂ) * I)).re = _
        rw [Complex.exp_ofReal_mul_I_re])
    simp_rw [hreal]; push_cast; rfl
  have hC : ((∫ φ, Real.exp (-s * compositeGain u h φ) ∂ν : ℝ) : ℂ) =
      ∫ w : ℝ × ℝ, ∫ φ, F φ w ∂ν ∂γ := by
    rw [show ((∫ φ, Real.exp (-s * compositeGain u h φ) ∂ν : ℝ) : ℂ) =
      ∫ φ, ((Real.exp (-s * compositeGain u h φ) : ℝ) : ℂ) ∂ν from
        (integral_ofReal (𝕜 := ℂ)).symm]
    simp_rw [hφ_eq]; exact hswap
  have hre := congrArg Complex.re hC
  have hint_r : Integrable (fun w : ℝ × ℝ ↦ ∫ φ, F φ w ∂ν) γ := hF_int.integral_prod_right
  rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_r] at hre
  refine hre.trans (integral_congr_ae (.of_forall fun w ↦ ?_))
  dsimp only; rw [Complex.reCLM_apply, hw_eval w, Complex.ofReal_re]
  refine Finset.prod_congr rfl fun n _ ↦ integral_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only [r, a]; ring_nf


end Papers.arxiv_2112_11512
