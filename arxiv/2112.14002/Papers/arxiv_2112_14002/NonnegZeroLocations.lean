/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, "Optimal Polynomial
   Approximants in $L^p$", arXiv:2112.14002v3, https://arxiv.org/abs/2112.14002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14002.Defs
public import Papers.arxiv_2112_14002.L2Theory
public import Papers.arxiv_2112_14002.Orthogonality
public import Papers.arxiv_2112_14002.ZeroLocations

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Optimal Polynomial Approximants in $L^p$: Nonnegative Functions and Shanks Conjecture

This module formalizes Proposition 5.5, Example 5.6, and Section 7
(Conjecture 7.1) of Raymond Centner's paper *Optimal Polynomial Approximants in $L^p$*
(`arXiv:2112.14002v3`) under standard Lean axioms:

- **Proposition 5.5 (`opa_one_zeroFree_closedBall_of_nonneg`)**: For $2 \le p < \infty$ and
  nonnegative real-valued $f \in L^p(\mathbb{T}) \setminus \{0\}$, $q_{1,p}[f, 1]$ is zero-free
  in $\overline{\mathbb{D}}$.
- **Example 5.6 (`exampleAbsOneSubSq`, `example_abs_one_sub_sq_zeroFree`,
  `example_abs_one_sub_sq_opaTwo`)**: For $f(z) = |1 - z|^2$ on $\mathbb{T}$, $q_{1,2}[f, 1]$ is
  zero-free in $\overline{\mathbb{D}}$ and equals $\frac{1}{10} z + \frac{2}{5}$.
- **Conjecture 7.1 (`ShanksLpConjecture`, `shanksLpConjecture_def`,
  `shanksLpConjecture_iff_degree_one`)**: The $H^p$ Shanks conjecture that $q_{n,p}[f, 1]$ is
  zero-free in $\overline{\mathbb{D}}$ whenever $1 < p < \infty$, $f \in H^p(\mathbb{D})$ with
  $f(0) \neq 0$, and $n \in \mathbb{N}$, together with its equivalence to the $n = 1$ case.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial InnerProductSpace

namespace Papers.arxiv_2112_14002

/-! ### Circle Measure and Polynomial Root Helpers -/

private lemma nullSingletonClass_circleMeasure : NullSingletonClass circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol : circleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
    change PolydiscHardyCore.unitCircleMeasure = _
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
  refine ⟨fun θ ↦ ?_⟩
  rw [hvol, ← (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq,
    Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton θ)]
  have hsub : (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {θ} ∩ Set.Ioc (0 : ℝ) (0 + 1)).Subsingleton := by
    intro x ⟨hx, hx0, hx1⟩ y ⟨hy, hy0, hy1⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    have hxy : ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ)) := hx.trans hy.symm
    rw [QuotientAddGroup.eq] at hxy
    obtain ⟨k, hk⟩ := hxy
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk_lt : (k : ℝ) < 1 := by linarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk0 : k = 0 := by
      have h1 : k < 1 := Int.cast_lt.mp (by simpa using hk_lt)
      have h2 : (-1 : ℤ) < k := Int.cast_lt.mp (by simpa using hk_gt)
      omega
    subst hk0
    simp only [Int.cast_zero] at hk
    linarith
  have hzero : volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {θ} ∩ Set.Ioc (0 : ℝ) (0 + 1)) = 0 :=
    hsub.finite.measure_zero volume
  rwa [Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton θ))]

private lemma circleZ_injective : Function.Injective circleZ := by
  intro θ₁ θ₂ h
  induction θ₁ using QuotientAddGroup.induction_on with | H x₁ =>
  induction θ₂ using QuotientAddGroup.induction_on with | H x₂ =>
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (x₁ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (x₂ : ℂ)) := by
    simpa [PolydiscHardyCore.circleChar_coe_real] using h
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨k, hk⟩ := h1
  have hdiff : ((x₁ - x₂ : ℝ) : ℂ) = (k : ℂ) := by
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2pi
    calc
      (2 * Real.pi * Complex.I : ℂ) * ((x₁ - x₂ : ℝ) : ℂ)
          = 2 * Real.pi * Complex.I * (x₁ : ℂ) - 2 * Real.pi * Complex.I * (x₂ : ℂ) := by
            push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [hk]; ring
      _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
  have hreal : x₁ - x₂ = (k : ℝ) := Complex.ofReal_injective (by simpa using hdiff)
  rw [QuotientAddGroup.eq]
  change -x₁ + x₂ ∈ AddSubgroup.zmultiples (1 : ℝ)
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  linarith

private lemma measure_poly_roots_circleZ_eq_zero {q : ℂ[X]} (hq : q ≠ 0) :
    circleMeasure {θ : AddCircle (1 : ℝ) | q.eval (circleZ θ) = 0} = 0 := by
  have : NullSingletonClass circleMeasure := nullSingletonClass_circleMeasure
  have hfin : {θ : AddCircle (1 : ℝ) | q.eval (circleZ θ) = 0}.Finite := by
    have hsub : {θ : AddCircle (1 : ℝ) | q.eval (circleZ θ) = 0} ⊆
        circleZ ⁻¹' (q.roots.toFinset : Set ℂ) := by
      intro θ hθ
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hq, Polynomial.IsRoot.def]
      exact hθ
    exact ((q.roots.toFinset.finite_toSet).preimage circleZ_injective.injOn).subset hsub
  exact hfin.measure_zero circleMeasure

/-! ### Proposition 5.5 (Zero-Freeness for Nonnegative $L^p$ Functions) -/

private lemma norm_integral_star_circleZ_mul_lt {w : AddCircle (1 : ℝ) → ℝ}
    (hw_int : Integrable w circleMeasure) (hw_nn : ∀ᵐ θ ∂circleMeasure, 0 ≤ w θ)
    (hw_pos : 0 < ∫ θ, w θ ∂circleMeasure) :
    ‖∫ θ, star (circleZ θ) * (w θ : ℂ) ∂circleMeasure‖ < ∫ θ, w θ ∂circleMeasure := by
  set I : ℂ := ∫ θ, star (circleZ θ) * (w θ : ℂ) ∂circleMeasure
  have hle : ‖I‖ ≤ ∫ θ, w θ ∂circleMeasure := by
    calc
      ‖I‖ ≤ ∫ θ, ‖star (circleZ θ) * (w θ : ℂ)‖ ∂circleMeasure :=
        norm_integral_le_integral_norm _
      _ = ∫ θ, w θ ∂circleMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hw_nn] with θ hθ
        rw [norm_mul, norm_star, PolydiscHardyCore.norm_circleChar, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hθ]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hI_pos : 0 < ‖I‖ := by linarith
  have hI_ne : I ≠ 0 := norm_pos_iff.mp hI_pos
  set u : ℂ := star I / (‖I‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hI_pos.le,
      div_self hI_pos.ne']
  have huI : (u * I).re = ‖I‖ := by
    have hmul : u * I = (‖I‖ : ℂ) := by
      simp only [u, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
      have hneC : (‖I‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI_pos.ne'
      field_simp [hneC]
    rw [hmul, Complex.ofReal_re]
  have hint_prod : Integrable (fun θ ↦ star (circleZ θ) * (w θ : ℂ)) circleMeasure := by
    refine hw_int.mono' ((continuous_star.comp
        PolydiscHardyCore.continuous_circleChar).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_int.aestronglyMeasurable)) ?_
    filter_upwards [hw_nn] with θ hθ
    rw [norm_mul, norm_star, PolydiscHardyCore.norm_circleChar, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hθ]
  have hint_u : Integrable (fun θ ↦ (u * star (circleZ θ)).re * w θ) circleMeasure := by
    refine hw_int.mono' ((Complex.continuous_re.comp (continuous_const.mul
        (continuous_star.comp PolydiscHardyCore.continuous_circleChar))).aestronglyMeasurable.mul
        hw_int.aestronglyMeasurable) ?_
    filter_upwards [hw_nn] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ]
    have hre_le : |(u * star (circleZ θ)).re| ≤ 1 := by
      calc |(u * star (circleZ θ)).re| ≤ ‖u * star (circleZ θ)‖ := Complex.abs_re_le_norm _
        _ = 1 := by rw [norm_mul, hu_norm, norm_star, PolydiscHardyCore.norm_circleChar, mul_one]
    nlinarith
  have hre_int : ∫ θ, (u * star (circleZ θ)).re * w θ ∂circleMeasure = ‖I‖ := by
    have h1 : (u * I).re = ∫ θ, (u * (star (circleZ θ) * (w θ : ℂ))).re ∂circleMeasure := by
      rw [← integral_const_mul, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (hint_prod.const_mul u)]
      rfl
    rw [← huI, h1]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    simp [← mul_assoc, Complex.mul_re]
  have hdiff_zero : ∫ θ, (1 - (u * star (circleZ θ)).re) * w θ ∂circleMeasure = 0 := by
    have heq_fn : (fun θ ↦ (1 - (u * star (circleZ θ)).re) * w θ) =
        fun θ ↦ w θ - (u * star (circleZ θ)).re * w θ := funext fun _ ↦ by ring
    rw [heq_fn, integral_sub hw_int hint_u, hre_int, heq, sub_self]
  have hdiff_nn : ∀ᵐ θ ∂circleMeasure, 0 ≤ (1 - (u * star (circleZ θ)).re) * w θ := by
    filter_upwards [hw_nn] with θ hθ
    have hre_le : (u * star (circleZ θ)).re ≤ 1 := by
      calc (u * star (circleZ θ)).re ≤ ‖u * star (circleZ θ)‖ := Complex.re_le_norm _
        _ = 1 := by rw [norm_mul, hu_norm, norm_star, PolydiscHardyCore.norm_circleChar, mul_one]
    exact mul_nonneg (by linarith) hθ
  have hdiff_int : Integrable (fun θ ↦ (1 - (u * star (circleZ θ)).re) * w θ) circleMeasure := by
    have heq_fn : (fun θ ↦ (1 - (u * star (circleZ θ)).re) * w θ) =
        fun θ ↦ w θ - (u * star (circleZ θ)).re * w θ := funext fun _ ↦ by ring
    rw [heq_fn]
    exact hw_int.sub hint_u
  have hae_zero : ∀ᵐ θ ∂circleMeasure, (1 - (u * star (circleZ θ)).re) * w θ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
  have hsing_null : ∀ᵐ θ ∂circleMeasure, circleZ θ ≠ u := by
    have : NullSingletonClass circleMeasure := nullSingletonClass_circleMeasure
    have hsub : {θ : AddCircle (1 : ℝ) | circleZ θ = u}.Subsingleton := fun θ₁ h₁ θ₂ h₂ ↦
      circleZ_injective (h₁.trans h₂.symm)
    rw [ae_iff]
    simpa using hsub.finite.measure_zero circleMeasure
  have hw_ae_zero : ∀ᵐ θ ∂circleMeasure, w θ = 0 := by
    filter_upwards [hae_zero, hsing_null] with θ hprod hne
    rcases mul_eq_zero.mp hprod with hre | hw0
    · exfalso
      have hre1 : (u * star (circleZ θ)).re = 1 := by linarith
      have hnorm1 : ‖u * star (circleZ θ)‖ = 1 := by
        rw [norm_mul, hu_norm, norm_star, PolydiscHardyCore.norm_circleChar, mul_one]
      have him0 : (u * star (circleZ θ)).im = 0 := by
        have hsq := Complex.normSq_eq_norm_sq (u * star (circleZ θ))
        rw [Complex.normSq_apply, hre1, hnorm1] at hsq
        nlinarith
      have hprod1 : u * star (circleZ θ) = 1 := Complex.ext hre1 him0
      have hzz : star (circleZ θ) * circleZ θ = 1 := by
        rw [Complex.star_def, Complex.conj_mul', PolydiscHardyCore.norm_circleChar]
        simp
      have heq_u : circleZ θ = u := by
        calc circleZ θ = 1 * circleZ θ := (one_mul _).symm
          _ = (u * star (circleZ θ)) * circleZ θ := by rw [hprod1]
          _ = u * (star (circleZ θ) * circleZ θ) := mul_assoc _ _ _
          _ = u := by rw [hzz, mul_one]
      exact hne heq_u
    · exact hw0
  have hint0 : ∫ θ, w θ ∂circleMeasure = 0 := by
    rw [integral_congr_ae hw_ae_zero, integral_zero]
  linarith

/-- **Proposition 5.5**: Let $2 \le p < \infty$ and let
$f \in L^p(\mathbb{T}) \setminus \{0\}$ be real-valued and nonnegative almost everywhere.
Then $q_{1,p}[f, 1]$ is zero-free in $\overline{\mathbb{D}}$. -/
theorem opa_one_zeroFree_closedBall_of_nonneg {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0)
    (hf_nonneg : ∀ᵐ θ ∂circleMeasure, (f θ).im = 0 ∧ 0 ≤ (f θ).re) :
    ZeroFreeOn (Metric.closedBall (0 : ℂ) 1)
      (opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top 1 f
        (constOneLp (ENNReal.ofReal p)) hf) := by
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let Q := opa p' (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top 1 f (constOneLp p') hf
  let g : LpCircle 2 := opaWeight p hp2 1 f hf
  let fg : LpCircle 2 := opaWeightMul p hp2 1 f hf
  by_cases hfg : fg = 0
  · -- Case 1: $fg = 0$ in $L^2(\mathbb{T})$.
    have hfg_zero_ae : ∀ᵐ θ ∂circleMeasure, f θ * g θ = 0 := by
      filter_upwards [opaWeightMul_ae_eq hp2 1 f hf,
        (show (fg : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] 0 by
          rw [hfg]; exact Lp.coeFn_zero ℂ 2 circleMeasure)] with θ h1 h2
      rw [← h1, h2]
      rfl
    rcases eq_or_lt_of_le hp2 with rfl | hp_gt
    · exfalso
      apply hf
      apply Lp.ext
      filter_upwards [hfg_zero_ae, opaWeight_ae_eq (le_refl (2 : ℝ)) 1 f hf,
        Lp.coeFn_zero ℂ (ENNReal.ofReal 2) circleMeasure] with θ hmul hg2 hz
      rw [hg2, sub_self, zero_div, Complex.ofReal_zero, Complex.cpow_zero, mul_one] at hmul
      rw [hmul, hz]
      rfl
    · have hQ_mem : Q ∈ polySubspace 1 :=
        opa_mem_polySubspace (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top 1 f
          (constOneLp p') hf
      set a₀ := Q.coeff 0
      set a₁ := Q.coeff 1
      have hQ_eval : ∀ z : ℂ, Q.eval z = a₀ + a₁ * z := fun z ↦ by
        have hlt : Q.natDegree < 2 := Nat.lt_succ_of_le (mem_polySubspace_iff_natDegree.mp hQ_mem)
        have hsum : Q = ∑ k ∈ Finset.range 2, Polynomial.C (Q.coeff k) * Polynomial.X ^ k := by
          simpa only [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' Q 2 hlt
        conv_lhs => rw [hsum]
        simp [Finset.sum_range_succ, a₀, a₁]
      have hae_case : ∀ᵐ θ ∂circleMeasure,
          f θ = 0 ∨ Q.eval (circleZ θ) * f θ = 1 := by
        filter_upwards [hfg_zero_ae, norm_sq_opaWeight_ae_eq hp2 1 f hf,
          Lp.coeFn_sub (polyMulLp p' f Q) (constOneLp p'), polyMulLp_ae_eq p' f Q,
          constOneLp_ae_eq p'] with θ hmul hgnorm hsub hQf h1
        rcases mul_eq_zero.mp hmul with hf0 | hg0
        · exact Or.inl hf0
        · right
          rw [hg0, norm_zero, zero_pow two_ne_zero] at hgnorm
          have hF0 : ((polyMulLp p' f Q - constOneLp p' : LpCircle p') :
              AddCircle (1 : ℝ) → ℂ) θ = 0 := by
            by_contra hne
            exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) (p - 2)).ne' hgnorm.symm
          rw [hsub, Pi.sub_apply, hQf, h1] at hF0
          exact sub_eq_zero.mp hF0
      have ha1 : a₁ = 0 := by
        by_contra ha1_ne
        let R : ℂ[X] := Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C (a₀ - star a₀) * Polynomial.X - Polynomial.C (star a₁)
        have hR_ne : R ≠ 0 := by
          intro hR0
          suffices hc2 : a₁ = 0 from ha1_ne hc2
          simpa [R] using congrArg (fun q : ℂ[X] ↦ q.coeff 2) hR0
        have hR_ae : ∀ᵐ θ ∂circleMeasure, R.eval (circleZ θ) ≠ 0 :=
          ae_iff.mpr (by simpa using measure_poly_roots_circleZ_eq_zero hR_ne)
        apply hf
        apply Lp.ext
        filter_upwards [hae_case, hf_nonneg, hR_ae, Lp.coeFn_zero ℂ p' circleMeasure]
          with θ hcase ⟨hfim, _⟩ hRne hz
        rw [hz]
        rcases hcase with hf0 | hQf1
        · exact hf0
        · exfalso
          have hfre_ne : (f θ).re ≠ 0 := by
            intro hre0
            have hf0 : f θ = 0 := Complex.ext hre0 hfim
            rw [hf0, mul_zero] at hQf1
            exact zero_ne_one hQf1
          have hfC : f θ = ((f θ).re : ℂ) := Complex.ext rfl hfim
          have hQreal : Q.eval (circleZ θ) = (((f θ).re)⁻¹ : ℂ) := by
            rw [hfC] at hQf1
            have hneC : ((f θ).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfre_ne
            exact eq_inv_of_mul_eq_one_left hQf1
          have hQstar : Q.eval (circleZ θ) = star (Q.eval (circleZ θ)) := by
            rw [hQreal, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have hzz : circleZ θ * star (circleZ θ) = 1 := by
            rw [Complex.star_def, Complex.mul_conj', PolydiscHardyCore.norm_circleChar]
            simp
          apply hRne
          simp only [R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          have hlin : a₀ + a₁ * circleZ θ = star a₀ + star a₁ * star (circleZ θ) := by
            simpa [hQ_eval, star_add, star_mul'] using hQstar
          have hmulz := congrArg (· * circleZ θ) hlin
          have h1 : a₁ * circleZ θ ^ 2 + (a₀ - star a₀) * circleZ θ - star a₁ =
              (a₀ + a₁ * circleZ θ) * circleZ θ -
                (star a₀ + star a₁ * star (circleZ θ)) * circleZ θ := by
            calc
              a₁ * circleZ θ ^ 2 + (a₀ - star a₀) * circleZ θ - star a₁
                  = a₁ * circleZ θ ^ 2 + (a₀ - star a₀) * circleZ θ -
                      star a₁ * (circleZ θ * star (circleZ θ)) := by rw [hzz, mul_one]
              _ = (a₀ + a₁ * circleZ θ) * circleZ θ -
                    (star a₀ + star a₁ * star (circleZ θ)) * circleZ θ := by ring
          rw [h1, hmulz, sub_self]
      have ha0 : a₀ ≠ 0 := by
        intro ha0_eq
        apply hf
        apply Lp.ext
        filter_upwards [hae_case, Lp.coeFn_zero ℂ p' circleMeasure] with θ hcase hz
        rw [hz]
        rcases hcase with hf0 | hQf1
        · exact hf0
        · rw [hQ_eval, ha0_eq, ha1, zero_mul, add_zero, zero_mul] at hQf1
          exact absurd hQf1 zero_ne_one
      rw [zeroFreeOn_iff]
      intro z _
      rw [hQ_eval, ha1, zero_mul, add_zero]
      exact ha0
  · -- Case 2: $fg \neq 0$ in $L^2(\mathbb{T})$.
    have hQ_eq : Q = opaTwo 1 fg g hfg := opa_eq_opaTwo_weightMul hp2 1 f hf hfg
    change ZeroFreeOn (Metric.closedBall (0 : ℂ) 1) Q
    rw [hQ_eq, opaTwo_one_zeroFree_closedBall_iff fg g hfg]
    let w : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (f θ).re * ‖g θ‖ ^ 2
    have hinner_eq : (fun θ ↦ star (fg θ) * g θ) =ᵐ[circleMeasure] fun θ ↦ (w θ : ℂ) := by
      filter_upwards [opaWeightMul_ae_eq hp2 1 f hf, hf_nonneg] with θ hfgθ ⟨hfim, _⟩
      have hfC : f θ = ((f θ).re : ℂ) := Complex.ext rfl hfim
      have hstarf : star (f θ) = ((f θ).re : ℂ) := by
        rw [hfC, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re]
      have hgg : star (g θ) * g θ = ((‖g θ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hfgθ, star_mul', hstarf, mul_assoc, hgg, ← Complex.ofReal_mul]
    have hint_fg_g : Integrable (fun θ ↦ star (fg θ) * g θ) circleMeasure := by
      have h := L2.integrable_inner (𝕜 := ℂ) fg g
      simpa only [RCLike.inner_apply, Complex.star_def, mul_comm] using h
    have hw_int : Integrable w circleMeasure := by
      have h1 : Integrable (fun θ ↦ (w θ : ℂ)) circleMeasure := hint_fg_g.congr hinner_eq
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.integrable_comp h1
    have hw_nn : ∀ᵐ θ ∂circleMeasure, 0 ≤ w θ := by
      filter_upwards [hf_nonneg] with θ ⟨_, hfre⟩
      exact mul_nonneg hfre (sq_nonneg _)
    have hw_pos : 0 < ∫ θ, w θ ∂circleMeasure := by
      have hnn : 0 ≤ ∫ θ, w θ ∂circleMeasure := integral_nonneg_of_ae hw_nn
      refine lt_of_le_of_ne hnn fun heq ↦ hfg ?_
      have hw0 := (integral_eq_zero_iff_of_nonneg_ae hw_nn hw_int).mp heq.symm
      apply Lp.ext
      filter_upwards [opaWeightMul_ae_eq hp2 1 f hf, hf_nonneg, hw0,
        Lp.coeFn_zero ℂ 2 circleMeasure] with θ hfgθ ⟨hfim, _⟩ hwθ hz
      rw [hfgθ, hz]
      rcases mul_eq_zero.mp hwθ with hre0 | hgn0
      · have hf0 : f θ = 0 := Complex.ext hre0 hfim
        rw [hf0, zero_mul]
        rfl
      · have hg0 : g θ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hgn0)
        rw [hg0, mul_zero]
        rfl
    have hinner0 : ‖inner ℂ fg g‖ = ∫ θ, w θ ∂circleMeasure := by
      have hval : inner ℂ fg g = ((∫ θ, w θ ∂circleMeasure : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have h1 : ∫ θ, inner ℂ (fg θ) (g θ) ∂circleMeasure =
            ∫ θ, (w θ : ℂ) ∂circleMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hinner_eq] with θ hθ
          rw [RCLike.inner_apply, ← Complex.star_def, mul_comm, hθ]
        rw [h1]
        exact integral_ofReal
      rw [hval, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    have hinner1 : inner ℂ (polyMulLp 2 fg Polynomial.X) g =
        ∫ θ, star (circleZ θ) * (w θ : ℂ) ∂circleMeasure := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [polyMulLp_ae_eq 2 fg Polynomial.X, hinner_eq] with θ hX hwθ
      rw [RCLike.inner_apply, ← Complex.star_def, hX, Polynomial.eval_X, star_mul', ← hwθ]
      ring
    rw [hinner0, hinner1]
    exact norm_integral_star_circleZ_mul_lt hw_int hw_nn hw_pos

/-! ### Example 5.6 ($f(z) = |1 - z|^2$ in $L^2(\mathbb{T})$) -/

private lemma continuous_abs_one_sub_sq :
    Continuous fun θ : AddCircle (1 : ℝ) ↦ ((‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp
    (((continuous_const.sub PolydiscHardyCore.continuous_circleChar).norm).pow 2)

/-- The function $f(z) = |1 - z|^2$ on $\mathbb{T}$ as an element of $L^2(\mathbb{T})$. -/
noncomputable def exampleAbsOneSubSq : LpCircle 2 :=
  ContinuousMap.toLp 2 circleMeasure ℂ
    ⟨fun θ ↦ ((‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ), continuous_abs_one_sub_sq⟩

/-- Almost-everywhere evaluation of `exampleAbsOneSubSq`. -/
theorem exampleAbsOneSubSq_ae_eq :
    (exampleAbsOneSubSq : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
      fun θ ↦ ((‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ) :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := circleMeasure) (𝕜 := ℂ) _

private lemma exampleAbsOneSubSq_mul_X :
    polyMulLp 2 exampleAbsOneSubSq Polynomial.X =
      polyToLp 2 (-Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X - 1) := by
  apply Lp.ext
  filter_upwards [polyMulLp_ae_eq 2 exampleAbsOneSubSq Polynomial.X,
    exampleAbsOneSubSq_ae_eq,
    polyToLp_ae_eq 2 (-Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X - 1)]
    with θ hmul hf hp
  rw [hmul, hf, hp]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  set z : ℂ := circleZ θ
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', PolydiscHardyCore.norm_circleChar]
    simp
  have hsq : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = 2 - z - star z := by
    have h1 : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = (1 - z) * star (1 - z) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [h1, star_sub, star_one]
    calc (1 - z) * (1 - star z) = 1 - z - star z + z * star z := by ring
      _ = 2 - z - star z := by rw [hzz]; ring
  rw [hsq]
  calc z * (2 - z - star z) = -z ^ 2 + 2 * z - z * star z := by ring
    _ = -z ^ 2 + 2 * z - 1 := by rw [hzz]

/-- The function $f(z) = |1 - z|^2$ is nonzero in $L^2(\mathbb{T})$. -/
theorem exampleAbsOneSubSq_ne_zero : exampleAbsOneSubSq ≠ 0 := by
  intro h0
  have hmul : polyMulLp 2 exampleAbsOneSubSq Polynomial.X = 0 := by
    rw [h0]
    have hsm := polyMulLp_smul_left 2 (0 : ℂ) (0 : LpCircle 2) Polynomial.X
    simpa using hsm
  have hpoly : polyMulLp 2 (constOneLp 2) (-Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X - 1) =
      polyMulLp 2 (constOneLp 2) 0 := by
    rw [polyMulLp_constOneLp, ← exampleAbsOneSubSq_mul_X, hmul, map_zero]
  have h1ne : constOneLp (2 : ℝ≥0∞) ≠ 0 := by
    intro h10
    have hn1 := norm_constOneLp (2 : ℝ≥0∞)
    rw [h10, norm_zero] at hn1
    norm_num at hn1
  have hq0 : (-Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X - 1 : ℂ[X]) = 0 :=
    polyMulLp_injective h1ne hpoly
  have hev := congrArg (Polynomial.eval (0 : ℂ)) hq0
  simp at hev

/-- **Example 5.6 (Zero-freeness)**: For $f(z) = |1 - z|^2$ on $\mathbb{T}$, the degree-$1$
$L^2$-OPA $q_{1,2}[f, 1]$ is zero-free in $\overline{\mathbb{D}}$ by Proposition 5.5. -/
theorem example_abs_one_sub_sq_zeroFree :
    ZeroFreeOn (Metric.closedBall (0 : ℂ) 1)
      (opaTwo 1 exampleAbsOneSubSq (constOneLp 2) exampleAbsOneSubSq_ne_zero) := by
  have hfact : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have h2eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have htr_zero : ∀ (p₁ p₂ : ℝ≥0∞) (hp : p₁ = p₂) (x : LpCircle p₁),
      (hp ▸ x : LpCircle p₂) = 0 → x = 0 := by
    intro p₁ p₂ hp x hx
    subst hp
    exact hx
  have hne' : (h2eq ▸ exampleAbsOneSubSq : LpCircle (ENNReal.ofReal 2)) ≠ 0 :=
    fun h ↦ exampleAbsOneSubSq_ne_zero (htr_zero 2 (ENNReal.ofReal 2) h2eq.symm _ h)
  have hopa_eq : opaTwo 1 exampleAbsOneSubSq (constOneLp 2) exampleAbsOneSubSq_ne_zero =
      opa (ENNReal.ofReal 2) (one_lt_ofReal_of_two_le (le_refl 2)) ENNReal.ofReal_ne_top 1
        (h2eq ▸ exampleAbsOneSubSq) (constOneLp (ENNReal.ofReal 2)) hne' := by
    have heq_fn : ∀ (p₁ p₂ : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ = p₂)
        (h1 : 1 < p₁) (h1' : 1 < p₂) (ht : p₁ ≠ ∞) (ht' : p₂ ≠ ∞)
        (f : LpCircle p₁) (hf : f ≠ 0),
        opa p₁ h1 ht 1 f (constOneLp p₁) hf =
          opa p₂ h1' ht' 1 (hp ▸ f) (constOneLp p₂) (by subst hp; exact hf) := by
      intro p₁ p₂ _ _ hp
      subst hp
      intro _ _ _ _ _ _
      rfl
    exact heq_fn 2 (ENNReal.ofReal 2) h2eq.symm one_lt_two_ennreal
      (one_lt_ofReal_of_two_le (le_refl 2)) ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
      exampleAbsOneSubSq exampleAbsOneSubSq_ne_zero
  rw [hopa_eq]
  refine opa_one_zeroFree_closedBall_of_nonneg (le_refl 2) (h2eq ▸ exampleAbsOneSubSq) hne' ?_
  have hae : ((h2eq ▸ exampleAbsOneSubSq : LpCircle (ENNReal.ofReal 2)) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] fun θ ↦ ((‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ) := by
    have htr : ∀ (p₁ p₂ : ℝ≥0∞) (hp : p₁ = p₂) (f : LpCircle p₁),
        ((hp ▸ f : LpCircle p₂) : AddCircle (1 : ℝ) → ℂ) = (f : AddCircle (1 : ℝ) → ℂ) := by
      intro p₁ p₂ hp f
      subst hp
      rfl
    rw [htr 2 (ENNReal.ofReal 2) h2eq.symm exampleAbsOneSubSq]
    exact exampleAbsOneSubSq_ae_eq
  filter_upwards [hae] with θ hθ
  rw [hθ]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact sq_nonneg _⟩

private lemma inner_polyMulLp_X_eq (u v : LpCircle 2) :
    inner ℂ (polyMulLp 2 u Polynomial.X) (polyMulLp 2 v Polynomial.X) = inner ℂ u v := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [polyMulLp_ae_eq 2 u Polynomial.X, polyMulLp_ae_eq 2 v Polynomial.X] with θ hu hv
  rw [RCLike.inner_apply, RCLike.inner_apply, hu, hv, Polynomial.eval_X, map_mul]
  have hzz : circleZ θ * (starRingEnd ℂ) (circleZ θ) = 1 := by
    rw [Complex.mul_conj', PolydiscHardyCore.norm_circleChar]
    simp
  calc circleZ θ * v θ * ((starRingEnd ℂ) (circleZ θ) * (starRingEnd ℂ) (u θ))
      = (circleZ θ * (starRingEnd ℂ) (circleZ θ)) * (v θ * (starRingEnd ℂ) (u θ)) := by ring
    _ = v θ * (starRingEnd ℂ) (u θ) := by rw [hzz, one_mul]

/-- **Example 5.6 (Explicit Formula)**: For $f(z) = |1 - z|^2$ on $\mathbb{T}$, the degree-$1$
$L^2$-OPA is $q_{1,2}[f, 1](z) = \frac{1}{10} z + \frac{2}{5}$. -/
theorem example_abs_one_sub_sq_opaTwo :
    opaTwo 1 exampleAbsOneSubSq (constOneLp 2) exampleAbsOneSubSq_ne_zero =
      Polynomial.C (1 / 10 : ℂ) * Polynomial.X + Polynomial.C (2 / 5 : ℂ) := by
  let Q : ℂ[X] := Polynomial.C (1 / 10 : ℂ) * Polynomial.X + Polynomial.C (2 / 5 : ℂ)
  let p_f : ℂ[X] := -Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X - 1
  have hQ_mem : Q ∈ polySubspace 1 := by
    rw [mem_polySubspace_iff_natDegree]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hXf : polyMulLp 2 exampleAbsOneSubSq Polynomial.X = polyToLp 2 p_f :=
    exampleAbsOneSubSq_mul_X
  have hX2f : polyMulLp 2 (polyMulLp 2 exampleAbsOneSubSq Polynomial.X) Polynomial.X =
      polyToLp 2 (Polynomial.X * p_f) := by
    rw [hXf, polyToLp_mul]
  have hX1 : polyMulLp 2 (constOneLp 2) Polynomial.X = polyToLp 2 Polynomial.X := by
    rw [polyMulLp_constOneLp]
  have hp_deg : p_f.natDegree ≤ 3 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hXp_eq : Polynomial.X * p_f =
      -Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.X := by
    simp only [p_f]
    ring
  have hXp_deg : (Polynomial.X * p_f).natDegree ≤ 3 := by
    rw [hXp_eq]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hX_deg : (Polynomial.X : ℂ[X]).natDegree ≤ 3 := by simp
  have h1_deg : (1 : ℂ[X]).natDegree ≤ 3 := by simp
  have hsum_le : ∀ {p₁ p₂ : ℂ[X]}, p₁.natDegree ≤ 3 → p₂.natDegree ≤ 3 →
      inner ℂ (polyToLp 2 p₁) (polyToLp 2 p₂) =
        ∑ k ∈ Finset.range 4, star (p₁.coeff k) * p₂.coeff k := by
    intro p₁ p₂ h₁ h₂
    rw [inner_polyToLp_eq_sum_coeff]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (max_le h₁ h₂))) ?_
    intro k _ hk_not
    have hgt : max p₁.natDegree p₂.natDegree < k := by
      rw [Finset.mem_range] at hk_not; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hgt),
      star_zero, zero_mul]
  have h00 : opaGramMatrix 1 exampleAbsOneSubSq 0 0 = 6 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, pow_zero, polyMulLp_one]
    rw [← inner_polyMulLp_X_eq, hXf, hsum_le hp_deg hp_deg]
    simp [Finset.sum_range_succ, p_f, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Complex.conj_ofNat]
    norm_num
  have h01 : opaGramMatrix 1 exampleAbsOneSubSq 0 1 = -4 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, polyMulLp_one]
    rw [← inner_polyMulLp_X_eq, hX2f, hXf, hsum_le hp_deg hXp_deg, hXp_eq]
    simp [Finset.sum_range_succ, p_f, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Complex.conj_ofNat]
    norm_num
  have h10 : opaGramMatrix 1 exampleAbsOneSubSq 1 0 = -4 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, polyMulLp_one]
    rw [← inner_polyMulLp_X_eq, hX2f, hXf, hsum_le hXp_deg hp_deg, hXp_eq]
    simp [Finset.sum_range_succ, p_f, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Complex.conj_ofNat]
    norm_num
  have h11 : opaGramMatrix 1 exampleAbsOneSubSq 1 1 = 6 := by
    simp only [opaGramMatrix_apply, Fin.val_one, pow_one]
    rw [hXf, hsum_le hp_deg hp_deg]
    simp [Finset.sum_range_succ, p_f, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Complex.conj_ofNat]
    norm_num
  have hy0 : opaRhsVec 1 exampleAbsOneSubSq (constOneLp 2) 0 = 2 := by
    simp only [opaRhsVec_apply, Fin.val_zero, pow_zero, polyMulLp_one]
    rw [← inner_polyMulLp_X_eq, hXf, hX1, hsum_le hp_deg hX_deg]
    simp [p_f, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Complex.conj_ofNat]
  have hy1 : opaRhsVec 1 exampleAbsOneSubSq (constOneLp 2) 1 = -1 := by
    simp only [opaRhsVec_apply, Fin.val_one, pow_one, constOneLp_def]
    rw [hXf, hsum_le hp_deg h1_deg]
    simp [p_f, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  symm
  refine eq_opaTwo_of_gram_mulVec 1 exampleAbsOneSubSq (constOneLp 2)
    exampleAbsOneSubSq_ne_zero hQ_mem ?_
  have hQ0 : Q.coeff 0 = 2 / 5 := by simp [Q]
  have hQ1 : Q.coeff 1 = 1 / 10 := by simp [Q]
  ext k
  fin_cases k
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change opaGramMatrix 1 exampleAbsOneSubSq 0 0 * Q.coeff 0 +
        opaGramMatrix 1 exampleAbsOneSubSq 0 1 * Q.coeff 1 =
      opaRhsVec 1 exampleAbsOneSubSq (constOneLp 2) 0
    rw [h00, h01, hy0, hQ0, hQ1]
    norm_num
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change opaGramMatrix 1 exampleAbsOneSubSq 1 0 * Q.coeff 0 +
        opaGramMatrix 1 exampleAbsOneSubSq 1 1 * Q.coeff 1 =
      opaRhsVec 1 exampleAbsOneSubSq (constOneLp 2) 1
    rw [h10, h11, hy1, hQ0, hQ1]
    norm_num

/-! ### Section 7: Conjecture 7.1 ($H^p$ Shanks Conjecture) -/

/-- **Conjecture 7.1 (`\label{shanksconj}`)**: For every $1 < p < \infty$, every
$f \in H^p(\mathbb{D})$ with $f(0) \neq 0$, and every $n \in \mathbb{N}$, the $n$-th
optimal polynomial approximant $q_{n,p}[f, 1]$ is zero-free in $\overline{\mathbb{D}}$. -/
def ShanksLpConjecture : Prop :=
  ∀ (p : ℝ) [Fact (1 ≤ p)] (hp1 : 1 < p) (f : Complex.DiskHardySpace p) (hf0 : f 0 ≠ 0)
    (n : ℕ),
    ZeroFreeOn (Metric.closedBall (0 : ℂ) 1)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0))

/-- Definitional characterization of `ShanksLpConjecture`. -/
theorem shanksLpConjecture_def :
    ShanksLpConjecture ↔
      ∀ (p : ℝ) [Fact (1 ≤ p)] (hp1 : 1 < p) (f : Complex.DiskHardySpace p) (hf0 : f 0 ≠ 0)
        (n : ℕ),
        ZeroFreeOn (Metric.closedBall (0 : ℂ) 1)
          (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
            (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
            (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) :=
  Iff.rfl

/-- By Propositions 5.2 and 5.4, Conjecture 7.1 holds for all degrees $n \in \mathbb{N}$ if and
only if it holds for degree $n = 1$. -/
theorem shanksLpConjecture_iff_degree_one :
    ShanksLpConjecture ↔
      ∀ (p : ℝ) [Fact (1 ≤ p)] (hp1 : 1 < p) (f : Complex.DiskHardySpace p) (hf0 : f 0 ≠ 0),
        ZeroFreeOn (Metric.closedBall (0 : ℂ) 1)
          (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
            (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
            (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) := by
  constructor
  · intro h p _ hp1 f hf0
    exact h p hp1 f hf0 1
  · intro h1 p _ hp1 f hf0 n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hf : f ≠ 0 := fun h ↦ hf0 (by rw [h, Complex.DiskHardySpace.zero_apply])
      set Q := opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)
      have hQ_mem : Q ∈ polySubspace 0 :=
        opa_mem_polySubspace (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
          (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
          (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)
      have hQ_eq : Q = Polynomial.C (Q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero
          (Nat.eq_zero_of_le_zero (mem_polySubspace_iff_natDegree.mp hQ_mem))
      have hc_ne : Q.coeff 0 ≠ 0 := by
        intro hc0
        have hQ0 : Q = 0 := by rw [hQ_eq, hc0, map_zero]
        exact hf0 ((opa_eq_zero_iff_eval_zero_eq_zero hp1 0 f hf).mp hQ0)
      rw [zeroFreeOn_iff]
      intro z _
      rw [hQ_eq, Polynomial.eval_C]
      exact hc_ne
    · rw [zeroFreeOn_iff]
      intro z hz hroot
      have hmem : ‖z‖ ∈ opaZeroModuli p hp1 n :=
        (mem_opaZeroModuli_iff p hp1 n ‖z‖).mpr ⟨z, f, hf0, rfl, hroot⟩
      obtain ⟨z₁, f₁, hf₁0, hnorm_eq, hroot₁⟩ :=
        (mem_opaZeroModuli_iff p hp1 1 ‖z‖).mp (opaZeroModuli_subset_one hp1 hn hmem)
      have hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        linarith
      exact (zeroFreeOn_iff _ _).mp (h1 p hp1 f₁ hf₁0) z₁ hz₁ hroot₁

end Papers.arxiv_2112_14002
