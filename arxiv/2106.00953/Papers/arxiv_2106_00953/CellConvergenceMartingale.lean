module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellConvergenceBridge

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure

/-!
# Predictable Cameron–Martin Girsanov and Gaussian Martingale Moments

Develops the predictable $N$-step Cameron–Martin / Girsanov theorem and uniform-in-$N$ exponential
and $L^p$ moment estimates supporting the Linear-Bridge Girsanov derivative bounds in Section 4.3
(`sec:ConvergenceDiscreteProblem`, Theorem 4.6 `thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):

1. **Predictable Cameron–Martin / Girsanov identity**: `integral_gaussianReal_shift`,
   `integral_stdGaussian2D_shift`, `IsPredictableFin`, `integrable_pi_fin_prod`, and
   `integral_stdGaussianN_girsanov`.
2. **Uniform-in-`N` predictable martingale MGF & moments**: `integral_exp_predictable_sum_le` and
   `integral_predictable_sum_abs_pow_le`.

## Main declarations

* `Papers.«arxiv-2106.00953».integral_gaussianReal_shift`,
  `Papers.«arxiv-2106.00953».integral_stdGaussian2D_shift`,
  `Papers.«arxiv-2106.00953».IsPredictableFin`,
  `Papers.«arxiv-2106.00953».integral_stdGaussianN_girsanov`
* `Papers.«arxiv-2106.00953».integral_exp_predictable_sum_le`,
  `Papers.«arxiv-2106.00953».integral_predictable_sum_abs_pow_le`

## Source correspondence

* Supporting uniform-in-$N$ probabilistic machinery for Section 4.3 (`thm:disc-to-cont`) of
  `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Predictable Cameron–Martin / Girsanov Identity on `stdGaussianN N` -/

section GaussianGirsanov

private lemma finset_prod_le_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le hs_le hs0 (ha0.trans ha_le)

/-- One-dimensional standard Gaussian Cameron–Martin / shift identity for bounded measurable
functions `f : ℝ → ℝ`. -/
theorem integral_gaussianReal_shift {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f)
    (hfb : ∀ y : ℝ, |f y| ≤ M) (b : ℝ) :
    Integrable (fun x : ℝ ↦ f (x + b) * Real.exp (-(x * b + b ^ 2 / 2))) (gaussianReal 0 1) ∧
      ∫ y : ℝ, f y ∂(gaussianReal 0 1) =
        ∫ x : ℝ, f (x + b) * Real.exp (-(x * b + b ^ 2 / 2)) ∂(gaussianReal 0 1) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0)
  have hint_g : Integrable (fun x : ℝ ↦ f (x + b) * Real.exp (-(x * b + b ^ 2 / 2)))
      (gaussianReal 0 1) := by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ f (x + b) * Real.exp (-(x * b + b ^ 2 / 2)))
        (gaussianReal 0 1) :=
      ((hf.comp (measurable_id.add_const b)).mul (by fun_prop)).aestronglyMeasurable
    have hdom : Integrable (fun x : ℝ ↦ M * Real.exp (-b * x)) (gaussianReal 0 1) :=
      (integrable_exp_mul_gaussianReal (-b)).const_mul M
    refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(x * b + b ^ 2 / 2)) ≤ Real.exp (-b * x) := by
      refine Real.exp_le_exp.mpr ?_
      linarith [sq_nonneg b]
    exact mul_le_mul (hfb _) hexp_le (Real.exp_pos _).le hM
  refine ⟨hint_g, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) * f y) b
  rw [← hshift]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hexp : -(x + b) ^ 2 / 2 = -x ^ 2 / 2 + -(x * b + b ^ 2 / 2) := by ring
  rw [hexp, Real.exp_add]
  ring

/-- Two-dimensional standard Gaussian Cameron–Martin / shift identity on `stdGaussian2D`. -/
theorem integral_stdGaussian2D_shift {f : (Fin 2 → ℝ) → ℝ} {M : ℝ} (hf : Measurable f)
    (hfb : ∀ y : Fin 2 → ℝ, |f y| ≤ M) (b : Fin 2 → ℝ) :
    Integrable (fun x : Fin 2 → ℝ ↦
        f (x + b) * Real.exp (-∑ c : Fin 2, (x c * b c + (b c) ^ 2 / 2))) stdGaussian2D ∧
      ∫ y : Fin 2 → ℝ, f y ∂stdGaussian2D =
        ∫ x : Fin 2 → ℝ, f (x + b) * Real.exp (-∑ c : Fin 2, (x c * b c + (b c) ^ 2 / 2))
          ∂stdGaussian2D := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0)
  have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      stdGaussian2D ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [stdGaussian2D_def] using measurePreserving_finTwoArrow (gaussianReal 0 1)
  have hint_g : Integrable (fun x : Fin 2 → ℝ ↦
      f (x + b) * Real.exp (-∑ c : Fin 2, (x c * b c + (b c) ^ 2 / 2))) stdGaussian2D := by
    have hprod_dom : Integrable (fun p : ℝ × ℝ ↦
        M * (Real.exp (-b 0 * p.1) * Real.exp (-b 1 * p.2)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      ((integrable_exp_mul_gaussianReal (-b 0)).mul_prod
        (integrable_exp_mul_gaussianReal (-b 1))).const_mul M
    have hdom : Integrable (fun x : Fin 2 → ℝ ↦
        M * (Real.exp (-b 0 * x 0) * Real.exp (-b 1 * x 1))) stdGaussian2D := by
      have heq : (fun x : Fin 2 → ℝ ↦ M * (Real.exp (-b 0 * x 0) * Real.exp (-b 1 * x 1))) =
          (fun p : ℝ × ℝ ↦ M * (Real.exp (-b 0 * p.1) * Real.exp (-b 1 * p.2))) ∘
            MeasurableEquiv.finTwoArrow := rfl
      rw [heq]
      exact (hmp2.integrable_comp hprod_dom.aestronglyMeasurable).mpr hprod_dom
    have hm : AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦
        f (x + b) * Real.exp (-∑ c : Fin 2, (x c * b c + (b c) ^ 2 / 2))) stdGaussian2D :=
      ((hf.comp (measurable_id.add_const b)).mul (by fun_prop)).aestronglyMeasurable
    refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
    have h0 : Real.exp (-(x 0 * b 0 + b 0 ^ 2 / 2)) ≤ Real.exp (-b 0 * x 0) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg (b 0)])
    have h1 : Real.exp (-(x 1 * b 1 + b 1 ^ 2 / 2)) ≤ Real.exp (-b 1 * x 1) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg (b 1)])
    have hprod_le : Real.exp (-(x 0 * b 0 + b 0 ^ 2 / 2)) *
        Real.exp (-(x 1 * b 1 + b 1 ^ 2 / 2)) ≤
        Real.exp (-b 0 * x 0) * Real.exp (-b 1 * x 1) :=
      mul_le_mul h0 h1 (Real.exp_pos _).le (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Fin.sum_univ_two, neg_add,
      Real.exp_add]
    exact mul_le_mul (hfb _) hprod_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hM
  refine ⟨hint_g, ?_⟩
  have hcomp_lhs : (fun z : Fin 2 → ℝ ↦ f ![(MeasurableEquiv.finTwoArrow z).1,
      (MeasurableEquiv.finTwoArrow z).2]) = f := funext fun x ↦ by
    simp only [MeasurableEquiv.finTwoArrow_apply]
    congr 1; ext c; fin_cases c <;> rfl
  have hint_lhs : Integrable (fun p : ℝ × ℝ ↦ f ![p.1, p.2])
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    .of_bound (hf.comp (measurable_pi_iff.mpr fun c ↦ by
      fin_cases c <;> [exact measurable_fst; exact measurable_snd])).aestronglyMeasurable M
      (Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hfb _)
  have h1 : ∫ y : Fin 2 → ℝ, f y ∂stdGaussian2D =
      ∫ y₁ : ℝ, (∫ y₀ : ℝ, f ![y₀, y₁] ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
    have hmp_int := hmp2.integral_comp' (g := fun p : ℝ × ℝ ↦ f ![p.1, p.2])
    rw [hcomp_lhs] at hmp_int
    rw [hmp_int, integral_prod_symm _ hint_lhs]
  have h2 : ∀ y₁ : ℝ,
      (∫ y₀ : ℝ, f ![y₀, y₁] ∂(gaussianReal 0 1)) =
        ∫ x₀ : ℝ, f ![x₀ + b 0, y₁] * Real.exp (-(x₀ * b 0 + b 0 ^ 2 / 2))
          ∂(gaussianReal 0 1) := fun y₁ ↦ by
    have hm0 : Measurable (fun y₀ : ℝ ↦ f ![y₀, y₁]) := hf.comp (measurable_pi_iff.mpr fun c ↦ by
      fin_cases c <;> [exact measurable_id; exact measurable_const])
    exact (integral_gaussianReal_shift hm0 (fun y₀ ↦ hfb _) (b 0)).2
  have h3_int : Integrable (fun p : ℝ × ℝ ↦
      f ![p.1 + b 0, p.2] * Real.exp (-(p.1 * b 0 + b 0 ^ 2 / 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        f ![p.1 + b 0, p.2] * Real.exp (-(p.1 * b 0 + b 0 ^ 2 / 2)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ f ![p.1 + b 0, p.2]) := hf.comp
        (measurable_pi_iff.mpr fun c ↦ by
          fin_cases c <;> [exact measurable_fst.add_const _; exact measurable_snd])
      exact (hm1.mul (by fun_prop)).aestronglyMeasurable
    have hdom : Integrable (fun p : ℝ × ℝ ↦ M * Real.exp (-b 0 * p.1) * (1 : ℝ))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (((integrable_exp_mul_gaussianReal (-b 0)).const_mul M).mul_prod (integrable_const 1))
    refine hdom.mono' hm (Eventually.of_forall fun p ↦ ?_)
    rw [mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hfb _) (Real.exp_le_exp.mpr (by linarith [sq_nonneg (b 0)]))
      (Real.exp_pos _).le hM
  have h3 : (∫ y₁ : ℝ, (∫ x₀ : ℝ, f ![x₀ + b 0, y₁] * Real.exp (-(x₀ * b 0 + b 0 ^ 2 / 2))
      ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)) =
      ∫ x₀ : ℝ, (∫ y₁ : ℝ, f ![x₀ + b 0, y₁] * Real.exp (-(x₀ * b 0 + b 0 ^ 2 / 2))
        ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
    rw [← integral_prod_symm _ h3_int, integral_prod _ h3_int]
  have h4 : ∀ x₀ : ℝ,
      (∫ y₁ : ℝ, f ![x₀ + b 0, y₁] * Real.exp (-(x₀ * b 0 + b 0 ^ 2 / 2)) ∂(gaussianReal 0 1)) =
        ∫ x₁ : ℝ, f ![x₀ + b 0, x₁ + b 1] * Real.exp (-(x₀ * b 0 + b 0 ^ 2 / 2)) *
          Real.exp (-(x₁ * b 1 + b 1 ^ 2 / 2)) ∂(gaussianReal 0 1) := fun x₀ ↦ by
    have hm1 : Measurable (fun y₁ : ℝ ↦
        f ![x₀ + b 0, y₁] * Real.exp (-(x₀ * b 0 + b 0 ^ 2 / 2))) :=
      (hf.comp (measurable_pi_iff.mpr fun c ↦ by
        fin_cases c <;> [exact measurable_const; exact measurable_id])).mul measurable_const
    have hbd1 : ∀ y₁ : ℝ, |f ![x₀ + b 0, y₁] * Real.exp (-(x₀ * b 0 + b 0 ^ 2 / 2))| ≤
        M * Real.exp (-(x₀ * b 0 + b 0 ^ 2 / 2)) := fun y₁ ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hfb _) (Real.exp_pos _).le
    exact (integral_gaussianReal_shift hm1 hbd1 (b 1)).2
  have h5_eq : (fun x : Fin 2 → ℝ ↦
      f ![(MeasurableEquiv.finTwoArrow x).1 + b 0, (MeasurableEquiv.finTwoArrow x).2 + b 1] *
        Real.exp (-((MeasurableEquiv.finTwoArrow x).1 * b 0 + b 0 ^ 2 / 2)) *
        Real.exp (-((MeasurableEquiv.finTwoArrow x).2 * b 1 + b 1 ^ 2 / 2))) =
      fun x : Fin 2 → ℝ ↦
        f (x + b) * Real.exp (-∑ c : Fin 2, (x c * b c + (b c) ^ 2 / 2)) := funext fun x ↦ by
    simp only [MeasurableEquiv.finTwoArrow_apply, Fin.sum_univ_two, neg_add, Real.exp_add,
      mul_assoc]
    have hx : ![x 0 + b 0, x 1 + b 1] = x + b := by ext c; fin_cases c <;> rfl
    rw [hx]
  have h5_int : Integrable (fun p : ℝ × ℝ ↦
      f ![p.1 + b 0, p.2 + b 1] * Real.exp (-(p.1 * b 0 + b 0 ^ 2 / 2)) *
        Real.exp (-(p.2 * b 1 + b 1 ^ 2 / 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [← hmp2.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding]
    change Integrable (fun x : Fin 2 → ℝ ↦
      f ![(MeasurableEquiv.finTwoArrow x).1 + b 0, (MeasurableEquiv.finTwoArrow x).2 + b 1] *
        Real.exp (-((MeasurableEquiv.finTwoArrow x).1 * b 0 + b 0 ^ 2 / 2)) *
        Real.exp (-((MeasurableEquiv.finTwoArrow x).2 * b 1 + b 1 ^ 2 / 2))) stdGaussian2D
    rw [h5_eq]
    exact hint_g
  have h5_comp := hmp2.integral_comp' (g := fun p : ℝ × ℝ ↦
    f ![p.1 + b 0, p.2 + b 1] * Real.exp (-(p.1 * b 0 + b 0 ^ 2 / 2)) *
      Real.exp (-(p.2 * b 1 + b 1 ^ 2 / 2)))
  rw [h5_eq] at h5_comp
  rw [h1]
  simp_rw [h2]
  rw [h3]
  simp_rw [h4]
  rw [← integral_prod _ h5_int, h5_comp]

/-- Predictability of a step-indexed vector map `h : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)`:
`h k ξ` depends only on the past increments `ξ i` with `i.1 < k.1`. -/
def IsPredictableFin (N : ℕ) (h : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ k : Fin N, ∀ ξ₁ ξ₂ : Fin N → Fin 2 → ℝ,
    (∀ i : Fin N, i.1 < k.1 → ξ₁ i = ξ₂ i) → h k ξ₁ = h k ξ₂

/-- Definitional unfolding of `IsPredictableFin`. -/
theorem isPredictableFin_def (N : ℕ) (h : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    IsPredictableFin N h =
      (∀ k : Fin N, ∀ ξ₁ ξ₂ : Fin N → Fin 2 → ℝ,
        (∀ i : Fin N, i.1 < k.1 → ξ₁ i = ξ₂ i) → h k ξ₁ = h k ξ₂) := by
  rfl

/-- Characterization of `IsPredictableFin`. -/
@[simp] theorem isPredictableFin_iff {N : ℕ}
    {h : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)} :
    IsPredictableFin N h ↔
      ∀ k : Fin N, ∀ ξ₁ ξ₂ : Fin N → Fin 2 → ℝ,
        (∀ i : Fin N, i.1 < k.1 → ξ₁ i = ξ₂ i) → h k ξ₁ = h k ξ₂ := by
  rfl

/-- Integrability of a finite product `∏ i : Fin N, ∏ c : Fin 2, f (η i c)` under
`stdGaussianN N` when `f : ℝ → ℝ` is integrable under `gaussianReal 0 1`. -/
theorem integrable_pi_fin_prod (N : ℕ) {f : ℝ → ℝ}
    (hfi : Integrable f (gaussianReal 0 1)) :
    Integrable (fun η : Fin N → Fin 2 → ℝ ↦ ∏ i : Fin N, ∏ c : Fin 2, f (η i c))
      (stdGaussianN N) := by
  have h2 : Integrable (fun z : Fin 2 → ℝ ↦ ∏ c : Fin 2, f (z c)) stdGaussian2D := by
    have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
        stdGaussian2D ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      simpa only [stdGaussian2D_def] using measurePreserving_finTwoArrow (gaussianReal 0 1)
    have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f p.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hfi.mul_prod hfi
    have heq : (fun p : ℝ × ℝ ↦ f p.1 * f p.2) ∘ MeasurableEquiv.finTwoArrow =
        fun z : Fin 2 → ℝ ↦ ∏ c : Fin 2, f (z c) := by
      ext z; simp [Fin.prod_univ_two]
    rw [← heq]
    exact (hmp2.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).mpr hprod
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integrable_const 1
  | succ N ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin 2 → ℝ) 0).symm
    have hmp : MeasurePreserving e
        (stdGaussian2D.prod (stdGaussianN N)) (stdGaussianN (N + 1)) := by
      simpa only [stdGaussianN_def] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ stdGaussian2D) 0).symm
    have hprod : Integrable (fun p : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ) ↦
        (∏ c : Fin 2, f (p.1 c)) * ∏ i : Fin N, ∏ c : Fin 2, f (p.2 i c))
        (stdGaussian2D.prod (stdGaussianN N)) := h2.mul_prod ih
    have he_eq : ∀ p : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ),
        (∏ i : Fin (N + 1), ∏ c : Fin 2, f (e p i c)) =
          (∏ c : Fin 2, f (p.1 c)) * ∏ i : Fin N, ∏ c : Fin 2, f (p.2 i c) := fun p ↦ by
      have hc : e p = Fin.cons p.1 p.2 := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hc, Fin.prod_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
    have hcomp : Integrable (fun p : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ) ↦
        ∏ i : Fin (N + 1), ∏ c : Fin 2, f (e p i c))
        (stdGaussian2D.prod (stdGaussianN N)) :=
      hprod.congr (ae_of_all _ fun p ↦ (he_eq p).symm)
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp

private lemma exp_girsanov_weight_le {N : ℕ} (h : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ))
    {H : ℝ} (hH : ∀ i η c, |h i η c| ≤ H) (k : ℕ) (η : Fin N → Fin 2 → ℝ) :
    Real.exp (-∑ i : Fin N, if i.1 < k then
        ∑ c : Fin 2, (η i c * h i η c + (h i η c) ^ 2 / 2) else 0) ≤
      ∏ i : Fin N, ∏ c : Fin 2, (Real.exp (H * η i c) + Real.exp (-H * η i c)) := by
  have hexp_le : ∀ i : Fin N, ∀ c : Fin 2,
      Real.exp (-(η i c * h i η c + (h i η c) ^ 2 / 2)) ≤
        Real.exp (H * η i c) + Real.exp (-H * η i c) := fun i c ↦ by
    have h1 : -(η i c * h i η c + (h i η c) ^ 2 / 2) ≤ H * |η i c| := by
      have hm : -(η i c * h i η c) ≤ |η i c| * H := by
        calc -(η i c * h i η c) ≤ |η i c * h i η c| := neg_le_abs _
          _ = |η i c| * |h i η c| := abs_mul _ _
          _ ≤ |η i c| * H := mul_le_mul_of_nonneg_left (hH i η c) (abs_nonneg _)
      linarith [sq_nonneg (h i η c)]
    have h2 : Real.exp (H * |η i c|) ≤ Real.exp (H * η i c) + Real.exp (-H * η i c) := by
      rcases le_total 0 (η i c) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hneg, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact (Real.exp_le_exp.mpr h1).trans h2
  have hexp_all : ∀ i : Fin N,
      Real.exp (-(if i.1 < k then ∑ c : Fin 2, (η i c * h i η c + (h i η c) ^ 2 / 2) else 0)) ≤
        ∏ c : Fin 2, (Real.exp (H * η i c) + Real.exp (-H * η i c)) := fun i ↦ by
    split_ifs with hi
    · have hc0 := hexp_le i 0
      have hc1 := hexp_le i 1
      simp only [Fin.sum_univ_two, Fin.prod_univ_two]
      rw [neg_add, Real.exp_add]
      exact mul_le_mul hc0 hc1 (Real.exp_pos _).le (by positivity)
    · rw [neg_zero, Real.exp_zero, Fin.prod_univ_two]
      have h0 : 1 ≤ Real.exp (H * η i 0) + Real.exp (-H * η i 0) := by
        rcases le_total 0 (H * η i 0) with hp | hn
        · linarith [Real.one_le_exp hp, (Real.exp_pos (-H * η i 0)).le]
        · have hnn : 0 ≤ -H * η i 0 := by linarith
          linarith [Real.one_le_exp hnn, (Real.exp_pos (H * η i 0)).le]
      have h1 : 1 ≤ Real.exp (H * η i 1) + Real.exp (-H * η i 1) := by
        rcases le_total 0 (H * η i 1) with hp | hn
        · linarith [Real.one_le_exp hp, (Real.exp_pos (-H * η i 1)).le]
        · have hnn : 0 ≤ -H * η i 1 := by linarith
          linarith [Real.one_le_exp hnn, (Real.exp_pos (H * η i 1)).le]
      exact one_le_mul_of_one_le_of_one_le h0 h1
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact finset_prod_le_of_nonneg Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ hexp_all i

/-- **Predictable $N$-step Cameron–Martin / Girsanov theorem on `stdGaussianN N`**:
for any bounded measurable `F : (Fin N → Fin 2 → ℝ) → ℝ` and bounded predictable measurable shift
`h : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)`,
`∫ η, F η ∂(stdGaussianN N) = ∫ ξ, F (ξ + h · ξ) * exp(-∑ (ξ·h + h²/2)) ∂(stdGaussianN N)`. -/
theorem integral_stdGaussianN_girsanov (N : ℕ) {F : (Fin N → Fin 2 → ℝ) → ℝ} {MF : ℝ}
    (hFm : Measurable F) (hFb : ∀ η, |F η| ≤ MF)
    {h : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hhm : ∀ k, Measurable (h k)) (hhp : IsPredictableFin N h)
    {H : ℝ} (hhb : ∀ k ξ c, |h k ξ c| ≤ H) :
    Integrable (fun ξ : Fin N → Fin 2 → ℝ ↦
        F (fun i ↦ ξ i + h i ξ) *
          Real.exp (-∑ i : Fin N, ∑ c : Fin 2, (ξ i c * h i ξ c + (h i ξ c) ^ 2 / 2)))
      (stdGaussianN N) ∧
      ∫ η : Fin N → Fin 2 → ℝ, F η ∂(stdGaussianN N) =
        ∫ ξ : Fin N → Fin 2 → ℝ,
          F (fun i ↦ ξ i + h i ξ) *
            Real.exp (-∑ i : Fin N, ∑ c : Fin 2, (ξ i c * h i ξ c + (h i ξ c) ^ 2 / 2))
          ∂(stdGaussianN N) := by
  cases N with
  | zero =>
    have heq : (fun ξ : Fin 0 → Fin 2 → ℝ ↦
        F (fun i ↦ ξ i + h i ξ) *
          Real.exp (-∑ i : Fin 0, ∑ c : Fin 2, (ξ i c * h i ξ c + (h i ξ c) ^ 2 / 2))) =
        fun _ ↦ F 0 := funext fun ξ ↦ by
      have hξ : ξ = 0 := Subsingleton.elim _ _
      have hsh : (fun i : Fin 0 ↦ ξ i + h i ξ) = 0 := Subsingleton.elim _ _
      simp [hsh]
    have hFeq : F = fun _ ↦ F 0 := funext fun η ↦ congrArg F (Subsingleton.elim η 0)
    rw [heq]
    refine ⟨integrable_const (F 0), ?_⟩
    rw [hFeq]
  | succ M =>
    have hMF : 0 ≤ MF := (abs_nonneg _).trans (hFb 0)
    have hdom_all : Integrable (fun ξ : Fin (M + 1) → Fin 2 → ℝ ↦
        MF * ∏ i : Fin (M + 1), ∏ c : Fin 2, (Real.exp (H * ξ i c) + Real.exp (-H * ξ i c)))
        (stdGaussianN (M + 1)) :=
      (integrable_pi_fin_prod (M + 1) (f := fun r : ℝ ↦ Real.exp (H * r) + Real.exp (-H * r))
        ((integrable_exp_mul_gaussianReal H).add
          (integrable_exp_mul_gaussianReal (-H)))).const_mul MF
    let partShift : ℕ → (Fin (M + 1) → Fin 2 → ℝ) → (Fin (M + 1) → Fin 2 → ℝ) := fun k w i ↦
      if i.1 < k then w i + h i w else w i
    let weight : ℕ → (Fin (M + 1) → Fin 2 → ℝ) → ℝ := fun k w ↦
      Real.exp (-∑ i : Fin (M + 1), if i.1 < k then
        ∑ c : Fin 2, (w i c * h i w c + (h i w c) ^ 2 / 2) else 0)
    have hps_meas : ∀ k : ℕ, Measurable (partShift k) := fun k ↦ by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      dsimp only [partShift]
      split_ifs with hi
      · exact (measurable_pi_apply i).add (hhm i)
      · exact measurable_pi_apply i
    have hwt_meas : ∀ k : ℕ, Measurable (weight k) := fun k ↦ by
      refine Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _ fun i _ ↦ ?_))
      split_ifs with hi
      · refine Finset.measurable_sum _ fun c _ ↦ ?_
        have hc1 : Measurable fun w : Fin (M + 1) → Fin 2 → ℝ ↦ w i c :=
          (measurable_pi_apply c).comp (measurable_pi_apply i)
        have hc2 : Measurable fun w : Fin (M + 1) → Fin 2 → ℝ ↦ h i w c :=
          (measurable_pi_apply c).comp (hhm i)
        exact (hc1.mul hc2).add ((hc2.pow_const 2).div_const 2)
      · exact measurable_const
    have hint_k : ∀ k : ℕ, Integrable (fun w : Fin (M + 1) → Fin 2 → ℝ ↦
        F (partShift k w) * weight k w) (stdGaussianN (M + 1)) := fun k ↦ by
      refine hdom_all.mono'
        (((hFm.comp (hps_meas k)).mul (hwt_meas k)).aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hFb _) (exp_girsanov_weight_le h hhb k w) (Real.exp_pos _).le hMF
    have hrec : ∀ k ≤ M + 1,
        ∫ η : Fin (M + 1) → Fin 2 → ℝ, F η ∂(stdGaussianN (M + 1)) =
          ∫ w : Fin (M + 1) → Fin 2 → ℝ, F (partShift k w) * weight k w
            ∂(stdGaussianN (M + 1)) := by
      intro k hk
      induction k with
      | zero =>
        have heq0 : ∀ w, F (partShift 0 w) * weight 0 w = F w := fun w ↦ by
          simp [partShift, weight]
        simp_rw [heq0]
      | succ k ih =>
        have hkN : k < M + 1 := hk
        have ihk := ih hkN.le
        rw [ihk]
        let k₀ : Fin (M + 1) := ⟨k, hkN⟩
        have hk0_val : k₀.1 = k := rfl
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Fin 2 → ℝ) k₀
        have hmp : MeasurePreserving e (stdGaussianN (M + 1))
            (stdGaussian2D.prod (stdGaussianN M)) := by
          simpa only [stdGaussianN_def] using
            measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ stdGaussian2D) k₀
        have hmp_symm := hmp.symm
        have he_upd : ∀ (z : Fin 2 → ℝ) (w' : Fin M → Fin 2 → ℝ),
            e.symm (z, w') = Function.update (e.symm (0, w')) k₀ z := fun z w' ↦ by
          ext i c
          by_cases hik : i = k₀
          · subst hik
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_ne]
        have he_upd_ne : ∀ (z : Fin 2 → ℝ) (w' : Fin M → Fin 2 → ℝ) {i : Fin (M + 1)},
            i ≠ k₀ → e.symm (z, w') i = e.symm (0, w') i := fun z w' {i} hik ↦ by
          rw [he_upd z w', Function.update_of_ne hik]
        have hpred_upd : ∀ (w' : Fin M → Fin 2 → ℝ) (z : Fin 2 → ℝ) (i : Fin (M + 1)),
            i.1 ≤ k → h i (e.symm (z, w')) = h i (e.symm (0, w')) := fun w' z i hik ↦ by
          refine hhp i _ _ fun r hri ↦ ?_
          have hrk : r ≠ k₀ := fun h ↦ by
            have : r.1 = k₀.1 := congrArg Fin.val h
            omega
          exact he_upd_ne z w' hrk
        have hwt_upd : ∀ (w' : Fin M → Fin 2 → ℝ) (z : Fin 2 → ℝ),
            weight k (e.symm (z, w')) = weight k (e.symm (0, w')) := fun w' z ↦ by
          dsimp only [weight]
          congr 2
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hlt
          · have hik : i ≠ k₀ := fun h ↦ by
              have : i.1 = k₀.1 := congrArg Fin.val h; omega
            rw [he_upd_ne z w' hik, hpred_upd w' z i hlt.le]
          · rfl
        have hint_lhs : Integrable (fun p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ) ↦
            F (partShift k (e.symm p)) * weight k (e.symm p))
            (stdGaussian2D.prod (stdGaussianN M)) :=
          (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hint_k k)
        have hint_rhs : Integrable (fun p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ) ↦
            F (partShift (k + 1) (e.symm p)) * weight (k + 1) (e.symm p))
            (stdGaussian2D.prod (stdGaussianN M)) :=
          (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hint_k (k + 1))
        rw [← hmp_symm.integral_comp' (g := fun w ↦ F (partShift k w) * weight k w),
          integral_prod_symm _ hint_lhs]
        have hstep_inner : ∀ w' : Fin M → Fin 2 → ℝ,
            (∫ z : Fin 2 → ℝ, F (partShift k (e.symm (z, w'))) * weight k (e.symm (z, w'))
              ∂stdGaussian2D) =
              ∫ z : Fin 2 → ℝ,
                F (partShift (k + 1) (e.symm (z, w'))) * weight (k + 1) (e.symm (z, w'))
                ∂stdGaussian2D := fun w' ↦ by
          let b : Fin 2 → ℝ := h k₀ (e.symm (0, w'))
          let g₀ : (Fin 2 → ℝ) → ℝ := fun z ↦
            F (partShift k (e.symm (z, w'))) * weight k (e.symm (0, w'))
          have hg₀_m : Measurable g₀ := by
            have hm1 : Measurable (fun z : Fin 2 → ℝ ↦ e.symm (z, w')) :=
              e.symm.measurable.comp (measurable_id.prodMk measurable_const)
            exact ((hFm.comp ((hps_meas k).comp hm1)).mul measurable_const)
          have hg₀_bd : ∀ z : Fin 2 → ℝ, |g₀ z| ≤ MF * weight k (e.symm (0, w')) := fun z ↦ by
            dsimp only [g₀]
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hFb _) (Real.exp_pos _).le
          have hsh := (integral_stdGaussian2D_shift hg₀_m hg₀_bd b).2
          have hlhs_eq : (fun z : Fin 2 → ℝ ↦
              F (partShift k (e.symm (z, w'))) * weight k (e.symm (z, w'))) = g₀ := by
            ext z; simp only [g₀, hwt_upd w' z]
          have hrhs_eq : (fun z : Fin 2 → ℝ ↦
              g₀ (z + b) * Real.exp (-∑ c : Fin 2, (z c * b c + (b c) ^ 2 / 2))) =
              fun z ↦ F (partShift (k + 1) (e.symm (z, w'))) *
                weight (k + 1) (e.symm (z, w')) := by
            ext z
            have hps_eq : partShift k (e.symm (z + b, w')) =
                partShift (k + 1) (e.symm (z, w')) := by
              ext i c
              by_cases hik : i = k₀
              · subst hik
                have hbz : b = h k₀ (e.symm (z, w')) := (hpred_upd w' z k₀ le_rfl).symm
                have he_k0 : ∀ z' : Fin 2 → ℝ, e.symm (z', w') k₀ = z' := fun z' ↦ by
                  rw [he_upd z' w', Function.update_self]
                simp [partShift, k₀, he_k0, hbz]
              · have hne_val : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
                have hne_lt : (i.1 < k + 1) ↔ (i.1 < k) := by omega
                simp only [partShift, hne_lt]
                split_ifs with h1
                · rw [he_upd_ne (z + b) w' hik, he_upd_ne z w' hik,
                    hpred_upd w' (z + b) i h1.le, hpred_upd w' z i h1.le]
                · rw [he_upd_ne (z + b) w' hik, he_upd_ne z w' hik]
            have hwt_eq : weight k (e.symm (0, w')) *
                Real.exp (-∑ c : Fin 2, (z c * b c + (b c) ^ 2 / 2)) =
                weight (k + 1) (e.symm (z, w')) := by
              rw [← hwt_upd w' z]
              dsimp only [weight]
              rw [← Real.exp_add, ← neg_add]
              congr 2
              have heach : ∀ i : Fin (M + 1),
                  (if i.1 < k + 1 then
                    ∑ c : Fin 2, (e.symm (z, w') i c * h i (e.symm (z, w')) c +
                      (h i (e.symm (z, w')) c) ^ 2 / 2) else 0) =
                  (if i.1 < k then
                    ∑ c : Fin 2, (e.symm (z, w') i c * h i (e.symm (z, w')) c +
                      (h i (e.symm (z, w')) c) ^ 2 / 2) else 0) +
                  (if i = k₀ then ∑ c : Fin 2, (z c * b c + (b c) ^ 2 / 2) else 0) :=
                fun i ↦ by
                  by_cases hik : i = k₀
                  · subst hik
                    have hbz : b = h k₀ (e.symm (z, w')) := (hpred_upd w' z k₀ le_rfl).symm
                    simp [hk0_val, he_upd z w', hbz]
                  · have hne_val : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
                    have hiff : (i.1 < k + 1) ↔ (i.1 < k) := by omega
                    simp [hik, hiff]
              have hsplit : (∑ i : Fin (M + 1), if i.1 < k + 1 then
                  ∑ c : Fin 2, (e.symm (z, w') i c * h i (e.symm (z, w')) c +
                    (h i (e.symm (z, w')) c) ^ 2 / 2) else 0) =
                  (∑ i : Fin (M + 1), if i.1 < k then
                    ∑ c : Fin 2, (e.symm (z, w') i c * h i (e.symm (z, w')) c +
                      (h i (e.symm (z, w')) c) ^ 2 / 2) else 0) +
                  ∑ c : Fin 2, (z c * b c + (b c) ^ 2 / 2) := by
                rw [Finset.sum_congr rfl fun i _ ↦ heach i, Finset.sum_add_distrib,
                  Finset.sum_ite_eq' Finset.univ k₀
                    (fun _ ↦ ∑ c : Fin 2, (z c * b c + (b c) ^ 2 / 2))]
                simp only [Finset.mem_univ, ↓reduceIte]
              exact hsplit.symm
            dsimp only [g₀]
            rw [hps_eq, mul_assoc, hwt_eq]
          rw [hlhs_eq, hsh, hrhs_eq]
        simp_rw [hstep_inner]
        rw [← integral_prod_symm _ hint_rhs,
          hmp_symm.integral_comp' (g := fun w ↦ F (partShift (k + 1) w) * weight (k + 1) w)]
    have hfinal := hrec (M + 1) le_rfl
    have heq_ps : partShift (M + 1) = fun w i ↦ w i + h i w := by
      ext w i c; simp [partShift, i.isLt]
    have heq_wt : weight (M + 1) = fun w ↦
        Real.exp (-∑ i : Fin (M + 1), ∑ c : Fin 2, (w i c * h i w c + (h i w c) ^ 2 / 2)) := by
      ext w
      have hlt : ∀ x : Fin (M + 1), x.1 < M + 1 := fun x ↦ x.isLt
      simp [weight, hlt]
    have hint_final := hint_k (M + 1)
    rw [heq_ps, heq_wt] at hint_final hfinal
    exact ⟨hint_final, hfinal⟩

end GaussianGirsanov

/-! ### 2. Uniform-in-`N` Predictable Martingale Exponential & Moment Bounds -/

section PredictableMartingaleMoments

/-- **Uniform-in-`N` predictable Gaussian martingale MGF bound**: for any measurable predictable
vector process `u : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)` bounded componentwise by `B`,
`∫ ξ, exp (∑ i c, u i ξ c * ξ i c) ∂(stdGaussianN N) ≤ exp (N * B^2)`. -/
theorem integral_exp_predictable_sum_le (N : ℕ)
    {u : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hum : ∀ i, Measurable (u i)) (hup : IsPredictableFin N u)
    (B : ℝ) (hub : ∀ i ξ c, |u i ξ c| ≤ B) :
    Integrable (fun ξ : Fin N → Fin 2 → ℝ ↦
        Real.exp (∑ i : Fin N, ∑ c : Fin 2, u i ξ c * ξ i c)) (stdGaussianN N) ∧
      ∫ ξ : Fin N → Fin 2 → ℝ, Real.exp (∑ i : Fin N, ∑ c : Fin 2, u i ξ c * ξ i c)
          ∂(stdGaussianN N) ≤
        Real.exp ((N : ℝ) * B ^ 2) := by
  let Em : ℕ → (Fin N → Fin 2 → ℝ) → ℝ := fun m ξ ↦
    Real.exp (∑ i : Fin N, if i.1 < m then ∑ c : Fin 2, u i ξ c * ξ i c else 0)
  have hEm_meas : ∀ m, Measurable (Em m) := fun m ↦ by
    refine Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
    split_ifs with hi
    · refine Finset.measurable_sum _ fun c _ ↦ ?_
      exact ((measurable_pi_apply c).comp (hum i)).mul
        ((measurable_pi_apply c).comp (measurable_pi_apply i))
    · exact measurable_const
  have hdom_all : Integrable (fun ξ : Fin N → Fin 2 → ℝ ↦
      ∏ i : Fin N, ∏ c : Fin 2, (Real.exp (B * ξ i c) + Real.exp (-B * ξ i c)))
      (stdGaussianN N) :=
    integrable_pi_fin_prod N (f := fun r : ℝ ↦ Real.exp (B * r) + Real.exp (-B * r))
      ((integrable_exp_mul_gaussianReal B).add (integrable_exp_mul_gaussianReal (-B)))
  have hEm_int : ∀ m, Integrable (Em m) (stdGaussianN N) := fun m ↦ by
    refine hdom_all.mono' (hEm_meas m).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_sum]
    refine finset_prod_le_of_nonneg Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
    split_ifs with hi
    · simp only [Fin.sum_univ_two, Real.exp_add, Fin.prod_univ_two]
      have hc0 : Real.exp (u i ξ 0 * ξ i 0) ≤
          Real.exp (B * ξ i 0) + Real.exp (-B * ξ i 0) := by
        have hm0 : |u i ξ 0 * ξ i 0| ≤ B * |ξ i 0| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hub i ξ 0) (abs_nonneg _)
        have hle : u i ξ 0 * ξ i 0 ≤ B * |ξ i 0| := (le_abs_self _).trans hm0
        rcases le_total 0 (ξ i 0) with hp | hn
        · rw [abs_of_nonneg hp] at hle
          exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        · rw [abs_of_nonpos hn, mul_neg, ← neg_mul] at hle
          exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      have hc1 : Real.exp (u i ξ 1 * ξ i 1) ≤
          Real.exp (B * ξ i 1) + Real.exp (-B * ξ i 1) := by
        have hm1 : |u i ξ 1 * ξ i 1| ≤ B * |ξ i 1| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hub i ξ 1) (abs_nonneg _)
        have hle : u i ξ 1 * ξ i 1 ≤ B * |ξ i 1| := (le_abs_self _).trans hm1
        rcases le_total 0 (ξ i 1) with hp | hn
        · rw [abs_of_nonneg hp] at hle
          exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        · rw [abs_of_nonpos hn, mul_neg, ← neg_mul] at hle
          exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      exact mul_le_mul hc0 hc1 (Real.exp_pos _).le (by positivity)
    · rw [Real.exp_zero, Fin.prod_univ_two]
      have h0 : 1 ≤ Real.exp (B * ξ i 0) + Real.exp (-B * ξ i 0) := by
        rcases le_total 0 (B * ξ i 0) with hp | hn
        · linarith [Real.one_le_exp hp, (Real.exp_pos (-B * ξ i 0)).le]
        · linarith [Real.one_le_exp (by linarith : 0 ≤ -B * ξ i 0), (Real.exp_pos (B * ξ i 0)).le]
      have h1 : 1 ≤ Real.exp (B * ξ i 1) + Real.exp (-B * ξ i 1) := by
        rcases le_total 0 (B * ξ i 1) with hp | hn
        · linarith [Real.one_le_exp hp, (Real.exp_pos (-B * ξ i 1)).le]
        · linarith [Real.one_le_exp (by linarith : 0 ≤ -B * ξ i 1), (Real.exp_pos (B * ξ i 1)).le]
      exact one_le_mul_of_one_le_of_one_le h0 h1
  have hrec : ∀ m ≤ N, ∫ ξ : Fin N → Fin 2 → ℝ, Em m ξ ∂(stdGaussianN N) ≤
      Real.exp ((m : ℝ) * B ^ 2) := fun m hm ↦ by
    induction m with
    | zero =>
      have h0 : ∀ ξ, Em 0 ξ = 1 := fun ξ ↦ by simp [Em]
      simp_rw [h0, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        mul_one, Nat.cast_zero, zero_mul, Real.exp_zero, le_rfl]
    | succ m ih =>
      have hmN : m < N := hm
      have ihm := ih hmN.le
      cases N with
      | zero => exact absurd hmN (Nat.not_lt_zero m)
      | succ M =>
        let m₀ : Fin (M + 1) := ⟨m, hmN⟩
        have hm0_val : m₀.1 = m := rfl
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Fin 2 → ℝ) m₀
        have hmp : MeasurePreserving e (stdGaussianN (M + 1))
            (stdGaussian2D.prod (stdGaussianN M)) := by
          simpa only [stdGaussianN_def] using
            measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ stdGaussian2D) m₀
        have hmp_symm := hmp.symm
        have he_upd : ∀ (z : Fin 2 → ℝ) (w' : Fin M → Fin 2 → ℝ),
            e.symm (z, w') = Function.update (e.symm (0, w')) m₀ z := fun z w' ↦ by
          ext i c
          by_cases him : i = m₀
          · subst him; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq him
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_ne]
        have he_upd_ne : ∀ (z : Fin 2 → ℝ) (w' : Fin M → Fin 2 → ℝ) {i : Fin (M + 1)},
            i ≠ m₀ → e.symm (z, w') i = e.symm (0, w') i := fun z w' {i} him ↦ by
          rw [he_upd z w', Function.update_of_ne him]
        have hpred : ∀ (w' : Fin M → Fin 2 → ℝ) (z : Fin 2 → ℝ) (i : Fin (M + 1)),
            i.1 ≤ m → u i (e.symm (z, w')) = u i (e.symm (0, w')) := fun w' z i him ↦ by
          refine hup i _ _ fun r hri ↦ ?_
          have hrm : r ≠ m₀ := fun h ↦ by have : r.1 = m₀.1 := congrArg Fin.val h; omega
          exact he_upd_ne z w' hrm
        have hEm_split : ∀ (z : Fin 2 → ℝ) (w' : Fin M → Fin 2 → ℝ),
            Em (m + 1) (e.symm (z, w')) = Em m (e.symm (0, w')) *
              Real.exp (u m₀ (e.symm (0, w')) 0 * z 0 + u m₀ (e.symm (0, w')) 1 * z 1) :=
          fun z w' ↦ by
            have heach : ∀ i : Fin (M + 1),
                (if i.1 < m + 1 then
                  ∑ c : Fin 2, u i (e.symm (z, w')) c * e.symm (z, w') i c else 0) =
                (if i.1 < m then
                  ∑ c : Fin 2, u i (e.symm (0, w')) c * e.symm (0, w') i c else 0) +
                (if i = m₀ then
                  u m₀ (e.symm (0, w')) 0 * z 0 + u m₀ (e.symm (0, w')) 1 * z 1 else 0) :=
              fun i ↦ by
                by_cases him : i = m₀
                · subst him
                  have he_k0 : e.symm (z, w') m₀ = z := by
                    rw [he_upd z w', Function.update_self]
                  simp [hm0_val, hpred w' z m₀ le_rfl, he_k0, Fin.sum_univ_two]
                · have hne_val : i.1 ≠ m := fun h ↦ him (Fin.ext h)
                  have hiff : (i.1 < m + 1) ↔ (i.1 < m) := by omega
                  simp only [him, ↓reduceIte, add_zero, hiff]
                  split_ifs with hlt
                  · rw [he_upd_ne z w' him, hpred w' z i hlt.le]
                  · rfl
            have hsum : (∑ i : Fin (M + 1), if i.1 < m + 1 then
                  ∑ c : Fin 2, u i (e.symm (z, w')) c * e.symm (z, w') i c else 0) =
                (∑ i : Fin (M + 1), if i.1 < m then
                  ∑ c : Fin 2, u i (e.symm (0, w')) c * e.symm (0, w') i c else 0) +
                (u m₀ (e.symm (0, w')) 0 * z 0 + u m₀ (e.symm (0, w')) 1 * z 1) := by
              simp only [heach, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
            dsimp only [Em]
            rw [hsum, Real.exp_add]
        have h2d_mgf : ∀ a : Fin 2 → ℝ, |a 0| ≤ B → |a 1| ≤ B →
            (∫ z : Fin 2 → ℝ, Real.exp (a 0 * z 0 + a 1 * z 1) ∂stdGaussian2D) ≤
              Real.exp (B ^ 2) := fun a ha0 ha1 ↦ by
          have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
              stdGaussian2D ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
            simpa only [stdGaussian2D_def] using
              measurePreserving_finTwoArrow (gaussianReal 0 1)
          have heq : (fun z : Fin 2 → ℝ ↦
              Real.exp (a 0 * (MeasurableEquiv.finTwoArrow z).1) *
                Real.exp (a 1 * (MeasurableEquiv.finTwoArrow z).2)) =
              fun z : Fin 2 → ℝ ↦ Real.exp (a 0 * z 0 + a 1 * z 1) := by
            ext z; simp [← Real.exp_add]
          rw [← heq, hmp2.integral_comp' (g := fun p : ℝ × ℝ ↦
            Real.exp (a 0 * p.1) * Real.exp (a 1 * p.2)),
            integral_prod_mul (f := fun x : ℝ ↦ Real.exp (a 0 * x))
              (g := fun y : ℝ ↦ Real.exp (a 1 * y))]
          have hm0 : ∫ x : ℝ, Real.exp (a 0 * x) ∂(gaussianReal 0 1) = Real.exp (a 0 ^ 2 / 2) := by
            simpa [ProbabilityTheory.mgf] using
              congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) (a 0)
          have hm1 : ∫ x : ℝ, Real.exp (a 1 * x) ∂(gaussianReal 0 1) = Real.exp (a 1 ^ 2 / 2) := by
            simpa [ProbabilityTheory.mgf] using
              congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) (a 1)
          rw [hm0, hm1, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hs0 : a 0 ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp ha0]
          have hs1 : a 1 ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp ha1]
          linarith
        have hint_lhs : Integrable (fun p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ) ↦
            Em (m + 1) (e.symm p)) (stdGaussian2D.prod (stdGaussianN M)) :=
          (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hEm_int (m + 1))
        have hint_em0 : Integrable (fun w' : Fin M → Fin 2 → ℝ ↦ Em m (e.symm (0, w')))
            (stdGaussianN M) := by
          have hint_m : Integrable (fun p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ) ↦
              Em m (e.symm p)) (stdGaussian2D.prod (stdGaussianN M)) :=
            (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hEm_int m)
          have heq_m : ∀ (z : Fin 2 → ℝ) (w' : Fin M → Fin 2 → ℝ),
              Em m (e.symm (z, w')) = Em m (e.symm (0, w')) := fun z w' ↦ by
            dsimp only [Em]; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hlt
            · have him : i ≠ m₀ := fun h ↦ by have : i.1 = m₀.1 := congrArg Fin.val h; omega
              rw [he_upd_ne z w' him, hpred w' z i hlt.le]
            · rfl
          have heq_const : (fun p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ) ↦ Em m (e.symm p)) =
              fun p ↦ Em m (e.symm (0, p.2)) := funext fun p ↦ heq_m p.1 p.2
          rw [heq_const] at hint_m
          simpa [integral_const] using hint_m.integral_prod_right
        have hih_eq : ∫ w' : Fin M → Fin 2 → ℝ, Em m (e.symm (0, w')) ∂(stdGaussianN M) =
            ∫ ξ : Fin (M + 1) → Fin 2 → ℝ, Em m ξ ∂(stdGaussianN (M + 1)) := by
          have heq_m : ∀ p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ),
              Em m (e.symm (0, p.2)) = Em m (e.symm p) := fun p ↦ by
            dsimp only [Em]; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hlt
            · have him : i ≠ m₀ := fun h ↦ by have : i.1 = m₀.1 := congrArg Fin.val h; omega
              rw [he_upd_ne p.1 p.2 him, hpred p.2 p.1 i hlt.le]
            · rfl
          calc ∫ w' : Fin M → Fin 2 → ℝ, Em m (e.symm (0, w')) ∂(stdGaussianN M)
              = ∫ p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ), Em m (e.symm (0, p.2))
                  ∂(stdGaussian2D.prod (stdGaussianN M)) := by
                rw [integral_prod_symm _ (hint_em0.comp_snd (μ := stdGaussian2D))]
                simp [integral_const]
            _ = ∫ p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ), Em m (e.symm p)
                  ∂(stdGaussian2D.prod (stdGaussianN M)) := by
                simp_rw [heq_m]
            _ = ∫ ξ : Fin (M + 1) → Fin 2 → ℝ, Em m ξ ∂(stdGaussianN (M + 1)) :=
                hmp_symm.integral_comp' (g := Em m)
        calc ∫ ξ : Fin (M + 1) → Fin 2 → ℝ, Em (m + 1) ξ ∂(stdGaussianN (M + 1))
            = ∫ w' : Fin M → Fin 2 → ℝ, (∫ z : Fin 2 → ℝ,
                Em m (e.symm (0, w')) *
                  Real.exp (u m₀ (e.symm (0, w')) 0 * z 0 + u m₀ (e.symm (0, w')) 1 * z 1)
                ∂stdGaussian2D) ∂(stdGaussianN M) := by
              rw [← hmp_symm.integral_comp' (g := Em (m + 1)), integral_prod_symm _ hint_lhs]
              refine integral_congr_ae (Eventually.of_forall fun w' ↦ ?_)
              simp_rw [hEm_split _ w']
          _ = ∫ w' : Fin M → Fin 2 → ℝ, Em m (e.symm (0, w')) *
                (∫ z : Fin 2 → ℝ,
                  Real.exp (u m₀ (e.symm (0, w')) 0 * z 0 + u m₀ (e.symm (0, w')) 1 * z 1)
                  ∂stdGaussian2D) ∂(stdGaussianN M) := by
              refine integral_congr_ae (Eventually.of_forall fun w' ↦ integral_const_mul _ _)
          _ ≤ ∫ w' : Fin M → Fin 2 → ℝ, Em m (e.symm (0, w')) * Real.exp (B ^ 2)
                ∂(stdGaussianN M) := by
              have hleft_int : Integrable (fun w' : Fin M → Fin 2 → ℝ ↦
                  Em m (e.symm (0, w')) * (∫ z : Fin 2 → ℝ,
                    Real.exp (u m₀ (e.symm (0, w')) 0 * z 0 + u m₀ (e.symm (0, w')) 1 * z 1)
                    ∂stdGaussian2D)) (stdGaussianN M) := by
                have hint_s : Integrable (fun p : (Fin 2 → ℝ) × (Fin M → Fin 2 → ℝ) ↦
                    Em m (e.symm (0, p.2)) *
                      Real.exp (u m₀ (e.symm (0, p.2)) 0 * p.1 0 +
                        u m₀ (e.symm (0, p.2)) 1 * p.1 1))
                    (stdGaussian2D.prod (stdGaussianN M)) := by
                  simpa only [← hEm_split] using hint_lhs
                simpa only [integral_const_mul] using hint_s.integral_prod_right
              refine integral_mono hleft_int (hint_em0.mul_const _) fun w' ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (h2d_mgf _ (hub m₀ _ 0) (hub m₀ _ 1)) (Real.exp_pos _).le
          _ = (∫ w' : Fin M → Fin 2 → ℝ, Em m (e.symm (0, w')) ∂(stdGaussianN M)) *
                Real.exp (B ^ 2) := integral_mul_const _ _
          _ ≤ Real.exp ((m : ℝ) * B ^ 2) * Real.exp (B ^ 2) := by
              rw [hih_eq]
              exact mul_le_mul_of_nonneg_right ihm (Real.exp_pos _).le
          _ = Real.exp (((m + 1 : ℕ) : ℝ) * B ^ 2) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
  have heq_N : Em N = fun ξ ↦ Real.exp (∑ i : Fin N, ∑ c : Fin 2, u i ξ c * ξ i c) := by
    ext ξ
    have hlt : ∀ x : Fin N, x.1 < N := fun x ↦ x.isLt
    simp [Em, hlt]
  have hint_N := hEm_int N
  have hrec_N := hrec N le_rfl
  rw [heq_N] at hint_N hrec_N
  exact ⟨hint_N, hrec_N⟩

/-- **Uniform-in-`N` predictable Gaussian martingale $L^p$ moment bound**: if `|u i ξ c| ≤ M / √N`
(`0 < N`), then for every `p : ℕ`,
`∫ ξ, |∑ i c, u i ξ c * ξ i c|^p ∂(stdGaussianN N) ≤ 2 * p! * exp (M^2)`. -/
theorem integral_predictable_sum_abs_pow_le {N : ℕ} (hN : 0 < N)
    {u : Fin N → (Fin N → Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hum : ∀ i, Measurable (u i)) (hup : IsPredictableFin N u)
    {M : ℝ} (hub : ∀ i ξ c, |u i ξ c| ≤ M / Real.sqrt (N : ℝ)) (p : ℕ) :
    Integrable (fun ξ : Fin N → Fin 2 → ℝ ↦
        |∑ i : Fin N, ∑ c : Fin 2, u i ξ c * ξ i c| ^ p) (stdGaussianN N) ∧
      ∫ ξ : Fin N → Fin 2 → ℝ, |∑ i : Fin N, ∑ c : Fin 2, u i ξ c * ξ i c| ^ p
          ∂(stdGaussianN N) ≤
        2 * (p.factorial : ℝ) * Real.exp (M ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set B : ℝ := M / Real.sqrt (N : ℝ)
  have hNB2 : (N : ℝ) * B ^ 2 = M ^ 2 := by
    dsimp only [B]
    rw [div_pow, Real.sq_sqrt hNpos.le]
    field_simp [hNpos.ne']
  have hpos := integral_exp_predictable_sum_le N hum hup B hub
  have hneg_up : IsPredictableFin N (fun i ξ c ↦ -u i ξ c) := fun k ξ₁ ξ₂ h ↦ by
    ext c; simp [hup k ξ₁ ξ₂ h]
  have hneg_um : ∀ i, Measurable (fun ξ c ↦ -u i ξ c) := fun i ↦ (hum i).neg
  have hneg_ub : ∀ i ξ c, |-u i ξ c| ≤ B := fun i ξ c ↦ by simpa [abs_neg] using hub i ξ c
  have hneg := integral_exp_predictable_sum_le N hneg_um hneg_up B hneg_ub
  let S : (Fin N → Fin 2 → ℝ) → ℝ := fun ξ ↦ ∑ i : Fin N, ∑ c : Fin 2, u i ξ c * ξ i c
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun c _ ↦
      ((measurable_pi_apply c).comp (hum i)).mul ((measurable_pi_apply c).comp
        (measurable_pi_apply i))
  have hneg_eq : (fun ξ ↦ Real.exp (∑ i : Fin N, ∑ c : Fin 2, (-u i ξ c) * ξ i c)) =
      fun ξ ↦ Real.exp (-S ξ) := funext fun ξ ↦ by
    simp only [S, neg_mul, ← Finset.sum_neg_distrib]
  rw [hneg_eq] at hneg
  have hpt : ∀ ξ : Fin N → Fin 2 → ℝ,
      |S ξ| ^ p ≤ (p.factorial : ℝ) * (Real.exp (S ξ) + Real.exp (-S ξ)) := fun ξ ↦ by
    have hpow := Real.pow_div_factorial_le_exp |S ξ| (abs_nonneg _) p
    have hfact_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have h1 : |S ξ| ^ p ≤ (p.factorial : ℝ) * Real.exp |S ξ| :=
      (div_le_iff₀ hfact_pos).mp hpow |>.trans_eq (mul_comm _ _)
    have h2 : Real.exp |S ξ| ≤ Real.exp (S ξ) + Real.exp (-S ξ) := by
      rcases le_total 0 (S ξ) with hp | hn
      · rw [abs_of_nonneg hp]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hn]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hfact_pos.le)
  have hdom : Integrable (fun ξ ↦ (p.factorial : ℝ) * (Real.exp (S ξ) + Real.exp (-S ξ)))
      (stdGaussianN N) := (hpos.1.add hneg.1).const_mul _
  have hint_abs : Integrable (fun ξ ↦ |S ξ| ^ p) (stdGaussianN N) :=
    hdom.mono' ((continuous_abs.measurable.comp hS_meas).pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]
        exact hpt ξ)
  refine ⟨hint_abs, ?_⟩
  have hmono := integral_mono hint_abs hdom hpt
  rw [integral_const_mul, integral_add hpos.1 hneg.1] at hmono
  calc ∫ ξ, |S ξ| ^ p ∂(stdGaussianN N)
      ≤ (p.factorial : ℝ) * (∫ ξ, Real.exp (S ξ) ∂(stdGaussianN N) +
          ∫ ξ, Real.exp (-S ξ) ∂(stdGaussianN N)) := hmono
    _ ≤ (p.factorial : ℝ) * (Real.exp ((N : ℝ) * B ^ 2) + Real.exp ((N : ℝ) * B ^ 2)) := by
        gcongr
        · exact hpos.2
        · exact hneg.2
    _ = 2 * (p.factorial : ℝ) * Real.exp (M ^ 2) := by
        rw [hNB2]; ring

end PredictableMartingaleMoments

end Papers.arxiv_2106_00953
