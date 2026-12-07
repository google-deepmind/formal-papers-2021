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

public import Papers.arxiv_2112_14002.Computations
public import Papers.arxiv_2112_14002.Defs
public import Papers.arxiv_2112_14002.L2Theory
public import Papers.arxiv_2112_14002.Orthogonality

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic

/-!
# Optimal Polynomial Approximants in $L^p$: Example 6.4 ($f(z) = 1 - z$, $n = 1$)

This module formalizes Part (i) and the general-$p$ structural theory of Example 6.4
(`\label{ex6.6}`, `main.tex:914-968`) of Raymond Centner's paper *Optimal Polynomial
Approximants in $L^p$* (`arXiv:2112.14002v3`) under standard Lean axioms (the $p = 4$ nonlinear
cubic system and exact rational interval brackets for even $p \in \{4, 6, 8, 10, 20, 30\}$ are
formalized in `Papers.«arxiv-2112.14002».ExampleComputationsEven`):

- **Part (i) (`example_one_sub_X_deg_one_two`)**: exact closed-form formula
  $q_{1,2}[1 - z, 1](z) = \frac{1}{3} z + \frac{2}{3}$ with unique zero $z_0 = -2$.
- **Symmetry & Structural Identity (`example_one_sub_X_deg_one_real_and_sum_eq_one`)**: for
  every real $1 < p < \infty$, the unique degree-$1$ OPA $q_{1,p}[1 - z, 1](z) = a_1 z + a_0$
  has real coefficients satisfying $a_0 + a_1 = 1$.
- **Bounds & Zero-Freeness (`example_one_sub_X_deg_one_bounds_and_zeroFree`)**: for every real
  $1 < p < \infty$, $a_1 \in (0, 1/2)$, $a_0 = 1 - a_1 \in (1/2, 1)$, and $q_{1,p}[1 - z, 1]$ is
  zero-free in $\overline{\mathbb{D}}$ with unique zero $z_0 = -a_0 / a_1 < -1$ (proved directly
  via the variational characterization without requiring numerical root-finding approximations).
- **Even-$p$ Brackets (in `ExampleComputationsEven`)**: exact $p = 4$ Theorem 6.3 auxiliary
  polynomial (`example_one_sub_X_deg_one_four_poly`) and coupled cubic system
  (`example_one_sub_X_deg_one_four_system`), univariate reduction (`evenOpaPoly`), and verified
  11-decimal brackets (`example_one_sub_X_deg_one_parts_ii_to_v_approx`,
  `example_one_sub_X_deg_one_parts_vi_vii_erratum`), including:
  $p = 4$: $a_1 \in (0.37343884190, 0.37343884191)$, $a_0 \in (0.62656115809, 0.62656115810)$;
  $p = 20$: $a_1 \in (0.45075888196, 0.45075888197)$, $a_0 \in (0.54924111803, 0.54924111804)$;
  $p = 30$: $a_1 \in (0.46310542040, 0.46310542041)$, $a_0 \in (0.53689457959, 0.53689457960)$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial

namespace Papers.arxiv_2112_14002

theorem mem_polySubspace_one_of_coeffs (a₀ a₁ : ℂ) :
    Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ ∈ polySubspace 1 := by
  rw [mem_polySubspace_iff_natDegree]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))

private lemma one_sub_X_natDegree_le_one : (1 - Polynomial.X : ℂ[X]).natDegree ≤ 1 := by
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))

theorem one_sub_X_ne_zero : (1 - Polynomial.X : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval (0 : ℂ)) h
  simp at this

theorem polyToLp_one_sub_X_ne_zero (p : ℝ) [Fact (1 ≤ p)] :
    polyToLp (ENNReal.ofReal p) (1 - Polynomial.X) ≠ 0 :=
  polyToLp_ne_zero_of_ne_zero_lp one_sub_X_ne_zero

theorem poly_deg_one_eq {Q : ℂ[X]} (hQ : Q ∈ polySubspace 1) :
    Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
  have hle : Q.natDegree ≤ 1 := mem_polySubspace_iff_natDegree.mp hQ
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have hgt : Q.natDegree < n + 2 := lt_of_le_of_lt hle (by omega)
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-! ### Part (i): $p = 2$ Exact Formula and Zero Location -/

/-- **Example 6.4(i)**: For $f(z) = 1 - z$ and $p = 2$,
$q_{1,2}[f, 1](z) = \frac{1}{3} z + \frac{2}{3}$ and its unique zero is $z_0 = -2 \notin
\overline{\mathbb{D}}$. -/
theorem example_one_sub_X_deg_one_two :
    let _ : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
    let Q := opa (ENNReal.ofReal 2) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
      (polyToLp (ENNReal.ofReal 2) (1 - Polynomial.X)) (constOneLp (ENNReal.ofReal 2))
      (polyToLp_one_sub_X_ne_zero 2)
    Q = Polynomial.C (1 / 3 : ℂ) * Polynomial.X + Polynomial.C (2 / 3 : ℂ) ∧
      Q.eval (-2 : ℂ) = 0 ∧
      ZeroFreeOn (Metric.closedBall (0 : ℂ) 1) Q := by
  let _ : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hQ_eq : opa (ENNReal.ofReal 2) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
      (polyToLp (ENNReal.ofReal 2) (1 - Polynomial.X)) (constOneLp (ENNReal.ofReal 2))
      (polyToLp_one_sub_X_ne_zero 2) =
      Polynomial.C (1 / 3 : ℂ) * Polynomial.X + Polynomial.C (2 / 3 : ℂ) := by
    have heq_fn : ∀ (p₁ p₂ : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ = p₂)
        (h1 : 1 < p₁) (h1' : 1 < p₂) (ht : p₁ ≠ ∞) (ht' : p₂ ≠ ∞)
        (hf₁ : polyToLp p₁ (1 - Polynomial.X) ≠ 0)
        (hf₂ : polyToLp p₂ (1 - Polynomial.X) ≠ 0),
        opa p₁ h1 ht 1 (polyToLp p₁ (1 - Polynomial.X)) (constOneLp p₁) hf₁ =
          opa p₂ h1' ht' 1 (polyToLp p₂ (1 - Polynomial.X)) (constOneLp p₂) hf₂ := by
      intro p₁ p₂ _ _ hp
      subst hp
      intro _ _ _ _ _ _
      rfl
    rw [heq_fn (ENNReal.ofReal 2) 2 h2 (one_lt_ofReal (by norm_num)) one_lt_two_ennreal
      ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top (polyToLp_one_sub_X_ne_zero 2)
      (polyToLp_ne_zero_of_ne_zero_lp one_sub_X_ne_zero)]
    exact example_opaTwo_one_sub_X (polyToLp_ne_zero_of_ne_zero_lp one_sub_X_ne_zero)
  refine ⟨hQ_eq, ?_, ?_⟩
  · rw [hQ_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  · rw [hQ_eq, zeroFreeOn_iff]
    intro z hz hroot
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      at hroot
    have hz_eq : z = -2 := by
      apply mul_left_cancel₀ (show (1 / 3 : ℂ) ≠ 0 by norm_num)
      linear_combination hroot
    rw [mem_closedBall_zero_iff, hz_eq] at hz
    norm_num at hz

/-! ### Exact Symmetry $a_0 + a_1 = 1$ and Zero Location for All $1 < p < \infty$ -/

/-- For $f(z) = 1 - z$ and any real $1 < p < \infty$, the coefficients $(a_0, a_1)$ of
$q_{1,p}[f, 1](z) = a_1 z + a_0$ are real and satisfy the exact sum identity $a_0 + a_1 = 1$. -/
theorem example_one_sub_X_deg_one_real_and_sum_eq_one {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    let p' : ℝ≥0∞ := ENNReal.ofReal p
    let Q := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero p)
    (Q.coeff 0).im = 0 ∧ (Q.coeff 1).im = 0 ∧ Q.coeff 0 + Q.coeff 1 = 1 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let Q := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
    (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero p)
  have hQ_mem : Q ∈ polySubspace 1 :=
    opa_mem_polySubspace (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero p)
  have hreal_fourier : ∀ k : ℤ,
      (fourierCoeff (T := 1) ((polyToLp p' (1 - Polynomial.X) : LpCircle p') :
        AddCircle (1 : ℝ) → ℂ) k).im = 0 := by
    intro k
    have hfc_eq : fourierCoeff (T := 1) ((polyToLp p' (1 - Polynomial.X) : LpCircle p') :
        AddCircle (1 : ℝ) → ℂ) k =
        fourierCoeff (T := 1) (fun θ : AddCircle (1 : ℝ) ↦ 1 - circleZ θ) k := by
      rw [fourierCoeff, fourierCoeff, ← circleMeasure_eq_haar]
      refine integral_congr_ae ?_
      filter_upwards [polyToLp_ae_eq p' (1 - Polynomial.X)] with θ hθ
      simp only [hθ, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [hfc_eq]
    have hfun : (fun θ : AddCircle (1 : ℝ) ↦ 1 - circleZ θ) =
        fun θ ↦ fourier (T := 1) 0 θ - fourier (T := 1) 1 θ := by
      funext θ
      simp [PolydiscHardyCore.circleChar_def]
    rw [hfun, fourierCoeff, ← circleMeasure_eq_haar]
    have hint0 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ fourier (T := 1) (-k) θ •
        fourier (T := 1) 0 θ) circleMeasure :=
      ((fourier (T := 1) (-k)).continuous.smul (fourier (T :=
        1) 0).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ fourier (T := 1) (-k) θ •
        fourier (T := 1) 1 θ) circleMeasure :=
      ((fourier (T := 1) (-k)).continuous.smul (fourier (T :=
        1) 1).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : ∫ θ, fourier (T := 1) (-k) θ • (fourier (T := 1) 0 θ - fourier (T := 1) 1 θ)
        ∂circleMeasure =
        fourierCoeff (T := 1) (fourier (T := 1) 0) k -
        fourierCoeff (T := 1) (fourier (T := 1) 1) k := by
      simp_rw [smul_sub]
      rw [integral_sub hint0 hint1, circleMeasure_eq_haar]
      rfl
    rw [hsplit]
    have hbasis : ∀ m : ℤ, fourierCoeff (T := 1) (fourier (T := 1) m) k =
        if m = k then 1 else 0 := by
      intro m
      rw [fourierCoeff, ← circleMeasure_eq_haar]
      have hprod : (fun θ : AddCircle (1 : ℝ) ↦ fourier (T := 1) (-k) θ • fourier (T := 1) m θ) =
          fun θ ↦ (circleZ θ) ^ (m - k) := by
        funext θ
        rw [smul_eq_mul, ← PolydiscHardyCore.circleChar_zpow, ← PolydiscHardyCore.circleChar_zpow,
          ← zpow_add₀ (PolydiscHardyCore.circleChar_ne_zero θ)]
        ring_nf
      rw [hprod, integral_circleZ_zpow]
      by_cases hmk : m = k
      · subst hmk; simp
      · have hne : m - k ≠ 0 := sub_ne_zero.mpr hmk
        simp [hmk, hne]
    rw [hbasis 0, hbasis 1]
    split_ifs <;> simp
  have him0 : (Q.coeff 0).im = 0 :=
    opa_coeff_im_eq_zero_of_fourierCoeff_real hp1 1 (polyToLp p' (1 - Polynomial.X))
      (polyToLp_one_sub_X_ne_zero p) hreal_fourier 0
  have him1 : (Q.coeff 1).im = 0 :=
    opa_coeff_im_eq_zero_of_fourierCoeff_real hp1 1 (polyToLp p' (1 - Polynomial.X))
      (polyToLp_one_sub_X_ne_zero p) hreal_fourier 1
  -- Reflect $Q^*(z) = z \overline{Q(1/\bar{z})} = (1 - \bar{a}_0) z + (1 - \bar{a}_1) \in
  -- \mathcal{P}_1$:
  -- on $\mathbb{T}$, $|(1 - z Q^*(z))(1 - z) - 1| = |(Q(\bar{z})(1 - \bar{z}) - 1)|$.
  let Q_refl : ℂ[X] := Polynomial.C (1 - Q.coeff 0) * Polynomial.X + Polynomial.C (1 - Q.coeff 1)
  have hQ_refl_mem : Q_refl ∈ polySubspace 1 := mem_polySubspace_one_of_coeffs _ _
  have hnorm_refl :
      ‖polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q_refl - constOneLp p'‖ =
        ‖polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q - constOneLp p'‖ := by
    have hQ_eq := poly_deg_one_eq hQ_mem
    let u := polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q_refl - constOneLp p'
    let v := polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q - constOneLp p'
    have hv_ae : ∀ᵐ θ ∂circleMeasure,
        (v : AddCircle (1 : ℝ) → ℂ) θ = Q.eval (circleZ θ) * (1 - circleZ θ) - 1 := by
      filter_upwards [Lp.coeFn_sub (polyMulLp p' (polyToLp p' (1 -
        Polynomial.X)) Q) (constOneLp p'),
        polyMulLp_ae_eq p' (polyToLp p' (1 - Polynomial.X)) Q,
        polyToLp_ae_eq p' (1 - Polynomial.X), constOneLp_ae_eq p'] with θ hsub hmul hf h1
      rw [hsub, Pi.sub_apply, hmul, hf, h1]
      simp
    have hnorm_ae : ∀ᵐ θ ∂circleMeasure,
        ‖(u : AddCircle (1 : ℝ) → ℂ) θ‖ = ‖(v : AddCircle (1 : ℝ) → ℂ) θ‖ := by
      filter_upwards [Lp.coeFn_sub (polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q_refl)
          (constOneLp p'),
        polyMulLp_ae_eq p' (polyToLp p' (1 - Polynomial.X)) Q_refl,
        polyToLp_ae_eq p' (1 - Polynomial.X), constOneLp_ae_eq p', hv_ae]
        with θ hsub hmul hf h1 hvθ
      rw [hsub, Pi.sub_apply, hmul, hf, h1, hvθ]
      set z : ℂ := circleZ θ
      have hzz : z * star z = 1 := circleZ_mul_star θ
      have ha0_star : star (Q.coeff 0) = Q.coeff 0 := Complex.conj_eq_iff_im.mpr him0
      have ha1_star : star (Q.coeff 1) = Q.coeff 1 := Complex.conj_eq_iff_im.mpr him1
      have hstar_v : star (Q.eval z * (1 - z) - 1) =
          (Q.coeff 1 * star z + Q.coeff 0) * (1 - star z) - 1 := by
        conv_lhs => rw [hQ_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          star_sub, star_mul, star_add, star_one, ha0_star, ha1_star]
        ring
      have hu_eq : Q_refl.eval z * (1 - Polynomial.X : ℂ[X]).eval z - 1 =
          z ^ 2 * ((Q.coeff 1 * star z + Q.coeff 0) * (1 - star z) - 1) := by
        simp only [Q_refl, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        have h1 : (Q.coeff 1 * star z + Q.coeff 0) * (1 - star z) - 1 =
            Q.coeff 1 * star z - Q.coeff 1 * star z ^ 2 + Q.coeff 0 - Q.coeff 0 * star z - 1 := by
          ring
        have h2 : z ^ 2 * (Q.coeff 1 * star z - Q.coeff 1 * star z ^ 2 + Q.coeff 0 -
            Q.coeff 0 * star z - 1) =
            (z * star z) * z * Q.coeff 1 - (z * star z) ^ 2 * Q.coeff 1 + z ^ 2 * Q.coeff 0 -
              (z * star z) * z * Q.coeff 0 - z ^ 2 := by
          ring
        rw [h1, h2, hzz]
        ring
      change ‖Q_refl.eval z * (1 - Polynomial.X : ℂ[X]).eval z - 1‖ = _
      rw [hu_eq, ← hstar_v, norm_mul, norm_pow, PolydiscHardyCore.norm_circleChar,
        one_pow, one_mul, norm_star]
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v) hnorm_ae
  have hQ_refl_isOPA :
      IsOPA p' 1 (polyToLp p' (1 - Polynomial.X)) (constOneLp p') Q_refl := by
    rw [isOPA_iff_forall_le]
    refine ⟨hQ_refl_mem, fun q hq ↦ ?_⟩
    rw [hnorm_refl]
    exact opa_norm_le (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero p) hq
  have hQ_eq_refl : Q_refl = Q :=
    (eq_opa_iff (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero p)).mpr
      hQ_refl_isOPA
  have hc0 : (1 - Q.coeff 1 : ℂ) = Q.coeff 0 := by
    have h := congrArg (fun r : ℂ[X] ↦ r.coeff 0) hQ_eq_refl
    simpa [Q_refl] using h
  refine ⟨him0, him1, ?_⟩
  linear_combination -hc0

/-- For $f(z) = 1 - z$ and every real $1 < p < \infty$, the degree-$1$ OPA
$q_{1,p}[f, 1](z) = a_1 z + a_0$ has real coefficients $0 < a_1 < 1/2 < a_0 = 1 - a_1 < 1$, so its
unique root $z_0 = -a_0 / a_1 < -1$ always lies strictly outside $\overline{\mathbb{D}}$. -/
theorem example_one_sub_X_deg_one_bounds_and_zeroFree {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    let p' : ℝ≥0∞ := ENNReal.ofReal p
    let Q := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero p)
    0 < (Q.coeff 1).re ∧ (Q.coeff 1).re < 1 / 2 ∧
      1 / 2 < (Q.coeff 0).re ∧ (Q.coeff 0).re < 1 ∧
      ZeroFreeOn (Metric.closedBall (0 : ℂ) 1) Q := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let Q := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
    (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero p)
  have hQ_mem : Q ∈ polySubspace 1 :=
    opa_mem_polySubspace (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero p)
  obtain ⟨him0, him1, hsum1⟩ := example_one_sub_X_deg_one_real_and_sum_eq_one hp1
  set a₀ : ℝ := (Q.coeff 0).re
  set a₁ : ℝ := (Q.coeff 1).re
  have ha0C : Q.coeff 0 = (a₀ : ℂ) := Complex.ext rfl him0
  have ha1C : Q.coeff 1 = (a₁ : ℂ) := Complex.ext rfl him1
  have hsumR : a₀ + a₁ = 1 := by
    have h := congrArg Complex.re hsum1
    rw [Complex.add_re, Complex.one_re] at h
    exact h
  have ha1_ne : a₁ ≠ 0 := by
    intro ha1_0
    have ha0_1 : a₀ = 1 := by linarith
    have hQ1 : Q = 1 := by
      rw [poly_deg_one_eq hQ_mem, ha0C, ha1C, ha1_0, ha0_1]
      simp
    have horth := (eq_opa_iff_integral_eq_zero hp1 1 (polyToLp p' (1 - Polynomial.X))
      (constOneLp p') (polyToLp_one_sub_X_ne_zero p) hQ_mem).mpr rfl 0 (by norm_num)
    rw [hQ1, polyMulLp_one] at horth
    have hint_eq :
        ∫ θ, ((‖((polyToLp p' (1 - Polynomial.X) - constOneLp p' : LpCircle p') :
            AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
          complexSgn (((polyToLp p' (1 - Polynomial.X) - constOneLp p' : LpCircle p') :
            AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ 0) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) ∂circleMeasure =
        ∫ θ, ((‖-circleZ θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (-circleZ θ) *
          star (1 - circleZ θ) ∂circleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (polyToLp p' (1 - Polynomial.X)) (constOneLp p'),
        polyToLp_ae_eq p' (1 - Polynomial.X), constOneLp_ae_eq p'] with θ hsub hf h1
      rw [hsub, Pi.sub_apply, hf, h1]
      simp [sub_eq_add_neg]
    have hval : ∫ θ, ((‖-circleZ θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (-circleZ θ) *
        star (1 - circleZ θ) ∂circleMeasure = 1 := by
      have hintegrand : (fun θ : AddCircle (1 : ℝ) ↦
          ((‖-circleZ θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (-circleZ θ) *
            star (1 - circleZ θ)) =
          fun θ ↦ -circleZ θ + 1 := by
        funext θ
        have hnz : (-circleZ θ : ℂ) ≠ 0 := neg_ne_zero.mpr (PolydiscHardyCore.circleChar_ne_zero θ)
        have hnorm1 : ‖-circleZ θ‖ = 1 := by
          rw [norm_neg, PolydiscHardyCore.norm_circleChar]
        rw [complexSgn_of_ne_zero hnz, hnorm1, Real.one_rpow]
        have hzz : circleZ θ * star (circleZ θ) = 1 := circleZ_mul_star θ
        simp only [Complex.ofReal_one, div_one, one_mul, star_sub, star_one]
        calc -circleZ θ * (1 - star (circleZ θ))
            = -circleZ θ + circleZ θ * star (circleZ θ) := by ring
          _ = -circleZ θ + 1 := by rw [hzz]
      rw [hintegrand]
      have hint_z : Integrable (fun θ : AddCircle (1 : ℝ) ↦ -circleZ θ) circleMeasure :=
        PolydiscHardyCore.continuous_circleChar.neg.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint_z (integrable_const (1 : ℂ)), integral_neg,
        show (∫ θ, circleZ θ ∂circleMeasure) = ∫ θ, (circleZ θ) ^ (1 : ℤ) ∂circleMeasure by
          simp,
        integral_circleZ_zpow 1]
      simp
    have horth' :
        ∫ θ, ((‖((polyToLp p' (1 - Polynomial.X) - constOneLp p' : LpCircle p') :
            AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
          complexSgn (((polyToLp p' (1 - Polynomial.X) - constOneLp p' : LpCircle p') :
            AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ 0) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) ∂circleMeasure = 0 := by
      have horth0' :
          ∫ θ, ((‖((polyToLp p' (1 - Polynomial.X) : AddCircle (1 : ℝ) → ℂ) -
              (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ‖ ^ (p - 1) : ℝ) : ℂ) *
            complexSgn (((polyToLp p' (1 - Polynomial.X) : AddCircle (1 : ℝ) → ℂ) -
              (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ) *
            star (circleZ θ ^ 0) *
            star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) ∂circleMeasure = 0 := by
        simpa only [p'] using horth
      rw [← horth0']
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (polyToLp p' (1 - Polynomial.X)) (constOneLp p')] with θ hsub
      rw [hsub]
    rw [hint_eq, hval] at horth'
    norm_num at horth'
  have hQ_eq : Q = Polynomial.C (a₁ : ℂ) * Polynomial.X + Polynomial.C (a₀ : ℂ) := by
    rw [poly_deg_one_eq hQ_mem, ha0C, ha1C]
  have hp0 : 0 < p - 1 := by linarith
  let F : LpCircle p' := polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q - constOneLp p'
  have hint_orth : ∀ k : ℕ,
      Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
        complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
        star (circleZ θ ^ k) *
        star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ)) circleMeasure := by
    intro k
    let Gcont : AddCircle (1 : ℝ) → ℂ := fun θ ↦
      ((‖Q.eval (circleZ θ) * (1 - circleZ θ) - 1‖ ^ (p - 1) : ℝ) : ℂ) *
      complexSgn (Q.eval (circleZ θ) * (1 - circleZ θ) - 1) *
      star (circleZ θ ^ k) * star (1 - circleZ θ)
    have hae_G : (fun θ : AddCircle (1 : ℝ) ↦
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
        complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
        star (circleZ θ ^ k) *
        star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ)) =ᵐ[circleMeasure] Gcont := by
      filter_upwards [Lp.coeFn_sub (polyMulLp p' (polyToLp p' (1 -
        Polynomial.X)) Q) (constOneLp p'),
        polyMulLp_ae_eq p' (polyToLp p' (1 - Polynomial.X)) Q,
        polyToLp_ae_eq p' (1 - Polynomial.X), constOneLp_ae_eq p'] with θ hsub hmul hf h1
      have hFθ : (F : AddCircle (1 : ℝ) → ℂ) θ = Q.eval (circleZ θ) * (1 - circleZ θ) - 1 := by
        dsimp only [F]
        rw [hsub, Pi.sub_apply, hmul, hf, h1]
        simp
      have hfθ : (polyToLp p' (1 - Polynomial.X) : LpCircle p') θ = 1 - circleZ θ := by
        rw [hf]
        simp
      rw [hFθ, hfθ]
    refine Integrable.congr ?_ hae_G.symm
    have hcont_sgn_mul : Continuous fun w : ℂ ↦
        ((‖w‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn w := by
      rw [continuous_iff_continuousAt]
      intro w₀
      by_cases hw₀ : w₀ = 0
      · subst hw₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min 1 (ε ^ (1 / (p - 1))), lt_min zero_lt_one (Real.rpow_pos_of_pos hε _),
          fun w hw ↦ ?_⟩
        rw [dist_zero_right] at hw
        simp only [norm_zero, Real.zero_rpow hp0.ne', Complex.ofReal_zero, complexSgn_zero,
          mul_zero, dist_zero_right]
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
        by_cases hw0 : w = 0
        · simp [hw0, hε]
        · rw [norm_complexSgn_of_ne_zero hw0, mul_one]
          have hw_lt : ‖w‖ < ε ^ (1 / (p - 1)) := lt_of_lt_of_le hw (min_le_right _ _)
          calc ‖w‖ ^ (p - 1)
              < (ε ^ (1 / (p - 1))) ^ (p - 1) :=
                Real.rpow_lt_rpow (norm_nonneg w) hw_lt hp0
            _ = ε := by
                rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      · have hne_nhds : ∀ᶠ w in 𝓝 w₀, w ≠ 0 := continuousAt_id.eventually_ne hw₀
        have hcont_pow : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (p - 2)) w₀ :=
          ContinuousAt.rpow_const continuousAt_id.norm (Or.inl (norm_pos_iff.mpr hw₀).ne')
        refine ContinuousAt.congr_of_eventuallyEq
          (f := fun w : ℂ ↦ ((‖w‖ ^ (p - 2) : ℝ) : ℂ) * w)
          (g := fun w : ℂ ↦ ((‖w‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn w) ?_
          (hne_nhds.mono fun w _ ↦ ?_)
        · exact (Complex.continuous_ofReal.continuousAt.comp hcont_pow).mul continuousAt_id
        · exact norm_rpow_mul_complexSgn (p := p) w
    have hcont_G : Continuous Gcont := by
      have hQ_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
          Q.eval (circleZ θ) * (1 - circleZ θ) - 1 :=
        ((Q.continuous.comp PolydiscHardyCore.continuous_circleChar).mul
          (continuous_const.sub PolydiscHardyCore.continuous_circleChar)).sub continuous_const
      exact (((hcont_sgn_mul.comp hQ_cont).mul
        (continuous_star.comp (PolydiscHardyCore.continuous_circleChar.pow k))).mul
        (continuous_star.comp (continuous_const.sub PolydiscHardyCore.continuous_circleChar)))
    exact hcont_G.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae_integrand :
      (fun θ : AddCircle (1 : ℝ) ↦
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
          complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ 0) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) -
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
          complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ 1) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ)) =ᵐ[circleMeasure]
      fun θ : AddCircle (1 : ℝ) ↦
        (((1 - 2 * a₁ * (1 - (circleZ θ).re) : ℝ) : ℂ) *
          ((‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) : ℝ) : ℂ) *
          ((‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [Lp.coeFn_sub (polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q)
        (constOneLp p'),
      polyMulLp_ae_eq p' (polyToLp p' (1 - Polynomial.X)) Q,
      polyToLp_ae_eq p' (1 - Polynomial.X), constOneLp_ae_eq p'] with θ hsub hmul hf h1
    have hFθ : (F : AddCircle (1 : ℝ) → ℂ) θ = Q.eval (circleZ θ) * (1 - circleZ θ) - 1 := by
      dsimp only [F]
      rw [hsub, Pi.sub_apply, hmul, hf, h1]
      simp
    have hfθ : (polyToLp p' (1 - Polynomial.X) : LpCircle p') θ = 1 - circleZ θ := by
      rw [hf]
      simp
    rw [hFθ, hfθ, norm_rpow_mul_complexSgn]
    set z : ℂ := circleZ θ
    have hzz : z * star z = 1 := circleZ_mul_star θ
    have hre : ((z.re : ℝ) : ℂ) = (z + star z) / 2 := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast
      ring
    set tR : ℝ := 1 - 2 * a₁ * (1 - z.re)
    have htC : (tR : ℂ) = 1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2) := by
      simp only [tR]
      push_cast
      rw [hre]
    have hQF : Q.eval z * (1 - z) - 1 = -z * (tR : ℂ) := by
      rw [hQ_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have ha0_eq : (a₀ : ℂ) = 1 - (a₁ : ℂ) := by
        change ((Q.coeff 0).re : ℂ) = 1 - ((Q.coeff 1).re : ℂ)
        rw [← ha0C, ← ha1C]
        linear_combination hsum1
      calc
        ((a₁ : ℂ) * z + (a₀ : ℂ)) * (1 - z) - 1
            = ((a₁ : ℂ) * z + (1 - (a₁ : ℂ))) * (1 - z) - 1 := by rw [ha0_eq]
        _ = -z * (1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2)) -
              (a₁ : ℂ) * (1 - z * star z) := by ring
        _ = -z * (1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2)) := by
              rw [hzz, sub_self, mul_zero, sub_zero]
        _ = -z * (tR : ℂ) := by rw [htC]
    have hnormF : ‖Q.eval z * (1 - z) - 1‖ = ‖tR‖ := by
      rw [hQF, norm_mul, norm_neg, PolydiscHardyCore.norm_circleChar, one_mul, Complex.norm_real]
    have hsq1z : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = 2 - z - star z := by
      have h1' : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = (1 - z) * star (1 - z) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1', star_sub, star_one]
      calc (1 - z) * (1 - star z) = 1 - z - star z + z * star z := by ring
        _ = 2 - z - star z := by rw [hzz]; ring
    have hdiff_star :
        -z * ((star (z ^ 0) - star (z ^ 1)) * star (1 - z)) = 2 - z - star z := by
      simp only [pow_zero, pow_one, star_one, star_sub]
      calc
        -z * ((1 - star z) * (1 - star z))
            = -(z - z * star z) * (1 - star z) := by ring
        _ = -(z - 1) * (1 - star z) := by rw [hzz]
        _ = -z + (z * star z) + 1 - star z := by ring
        _ = 2 - z - star z := by rw [hzz]; ring
    rw [hnormF, hQF, hsq1z]
    calc
      ((‖tR‖ ^ (p - 2) : ℝ) : ℂ) * (-z * (tR : ℂ)) * star (z ^ 0) * star (1 - z) -
          ((‖tR‖ ^ (p - 2) : ℝ) : ℂ) * (-z * (tR : ℂ)) * star (z ^ 1) * star (1 - z)
          = ((‖tR‖ ^ (p - 2) : ℝ) : ℂ) * (tR : ℂ) *
              (-z * ((star (z ^ 0) - star (z ^ 1)) * star (1 - z))) := by ring
      _ = ((‖tR‖ ^ (p - 2) : ℝ) : ℂ) * (tR : ℂ) * (2 - z - star z) := by rw [hdiff_star]
      _ = (tR : ℂ) * ((‖tR‖ ^ (p - 2) : ℝ) : ℂ) * (2 - z - star z) := by ring
  have horth_F : ∀ k ≤ 1,
      ∫ θ : AddCircle (1 : ℝ),
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
          complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ k) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) ∂circleMeasure = 0 := by
    intro k hk
    have horth := (eq_opa_iff_integral_eq_zero hp1 1 (polyToLp p' (1 - Polynomial.X))
      (constOneLp p') (polyToLp_one_sub_X_ne_zero p) hQ_mem).mpr rfl k hk
    have horth' :
        ∫ θ, ((‖((polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q : AddCircle (1 : ℝ) → ℂ) -
            (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ‖ ^ (p - 1) : ℝ) : ℂ) *
          complexSgn (((polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q :
            AddCircle (1 : ℝ) → ℂ) - (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ) *
          star (circleZ θ ^ k) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) ∂circleMeasure = 0 := by
      simpa only [p'] using horth
    rw [← horth']
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q)
      (constOneLp p')] with θ hsub
    dsimp only [F]
    rw [hsub]
  have hdiff_zero :
      ∫ θ : AddCircle (1 : ℝ),
        (((1 - 2 * a₁ * (1 - (circleZ θ).re) : ℝ) : ℂ) *
          ((‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) : ℝ) : ℂ) *
          ((‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ)) ∂circleMeasure = 0 := by
    have hsub_orth :
        ∫ θ : AddCircle (1 : ℝ),
          (((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
            complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
            star (circleZ θ ^ 0) *
            star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) -
          ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
            complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
            star (circleZ θ ^ 1) *
            star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ)) ∂circleMeasure = 0 := by
      rw [integral_sub (hint_orth 0) (hint_orth 1), horth_F 0 (by norm_num),
        horth_F 1 (by norm_num), sub_self]
    exact (integral_congr_ae hae_integrand).symm.trans hsub_orth
  have hint_real : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      (1 - 2 * a₁ * (1 - (circleZ θ).re)) *
        ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) *
        ‖1 - circleZ θ‖ ^ 2) circleMeasure := by
    have hfC_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        (((1 - 2 * a₁ * (1 - (circleZ θ).re)) *
          ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) *
          ‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ)) circleMeasure := by
      refine (Integrable.sub (hint_orth 0) (hint_orth 1)).congr ?_
      filter_upwards [hae_integrand] with θ hθ
      simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hθ
    exact Complex.reCLM.integrable_comp hfC_int
  have hreal_zero :
      ∫ θ : AddCircle (1 : ℝ),
        (1 - 2 * a₁ * (1 - (circleZ θ).re)) *
          ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) *
          ‖1 - circleZ θ‖ ^ 2 ∂circleMeasure = 0 := by
    have hfun :
        (fun θ : AddCircle (1 : ℝ) ↦
          (((1 - 2 * a₁ * (1 - (circleZ θ).re) : ℝ) : ℂ) *
            ((‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) : ℝ) : ℂ) *
            ((‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ))) =
        fun θ : AddCircle (1 : ℝ) ↦
          (((1 - 2 * a₁ * (1 - (circleZ θ).re)) *
            ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) *
            ‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ) := by
      ext θ
      push_cast
      rfl
    rw [hfun] at hdiff_zero
    have hint_eq := integral_ofReal (𝕜 := ℂ) (μ := circleMeasure)
      (f := fun θ : AddCircle (1 : ℝ) ↦
        (1 - 2 * a₁ * (1 - (circleZ θ).re)) *
          ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) *
          ‖1 - circleZ θ‖ ^ 2)
    exact Complex.ofReal_eq_zero.mp (hint_eq.symm.trans hdiff_zero)
  have h1z_pos : ∀ᵐ θ : AddCircle (1 : ℝ) ∂circleMeasure, 0 < ‖1 - circleZ θ‖ ^ 2 := by
    have hnull0 : circleMeasure ({(0 : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) = 0 := by
      have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
          (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) circleMeasure := by
        rw [circleMeasure_eq_volume]
        exact AddCircle.measurePreserving_mk 1 0
      rw [← hmp.map_eq, Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton 0),
        Measure.restrict_apply' measurableSet_Ioc]
      have hsub : (((↑) : ℝ →
        AddCircle (1 : ℝ)) ⁻¹' {0} ∩ Set.Ioc (0 : ℝ) (0 + 1)).Subsingleton := by
        intro x ⟨hx, hx0, hx1⟩ y ⟨hy, hy0, hy1⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
        rw [QuotientAddGroup.eq_zero_iff] at hx hy
        obtain ⟨kx, hkx⟩ := hx
        obtain ⟨ky, hky⟩ := hy
        simp only [zsmul_eq_mul, mul_one] at hkx hky
        have hkx_eq : kx = 1 := by
          by_contra hne
          rcases lt_trichotomy kx 1 with hlt | hne' | hgt
          · have hle0 : (kx : ℝ) ≤ 0 := by exact_mod_cast (by omega : kx ≤ 0)
            linarith
          · exact hne hne'
          · have hge2 : (2 : ℝ) ≤ (kx : ℝ) := by exact_mod_cast (by omega : 2 ≤ kx)
            linarith
        have hky_eq : ky = 1 := by
          by_contra hne
          rcases lt_trichotomy ky 1 with hlt | hne' | hgt
          · have hle0 : (ky : ℝ) ≤ 0 := by exact_mod_cast (by omega : ky ≤ 0)
            linarith
          · exact hne hne'
          · have hge2 : (2 : ℝ) ≤ (ky : ℝ) := by exact_mod_cast (by omega : 2 ≤ ky)
            linarith
        subst hkx_eq hky_eq
        linarith
      exact hsub.finite.measure_zero volume
    have hae_ne0 : ∀ᵐ θ : AddCircle (1 : ℝ) ∂circleMeasure, θ ≠ 0 := by
      rw [ae_iff]
      simpa using hnull0
    filter_upwards [hae_ne0] with θ hθ0
    have hne1 : 1 - circleZ θ ≠ 0 := by
      rw [sub_ne_zero]
      intro h1
      apply hθ0
      induction θ using QuotientAddGroup.induction_on with | H x =>
      have h1' : PolydiscHardyCore.circleChar (x : AddCircle (1 : ℝ)) = 1 := h1.symm
      rw [PolydiscHardyCore.circleChar_coe_real, Complex.exp_eq_one_iff] at h1'
      obtain ⟨k, hk⟩ := h1'
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hxC : (x : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc
          2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
              = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
      have hxR : x = (k : ℝ) := Complex.ofReal_injective (by simpa using hxC)
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨k, by simp [hxR]⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hne1)
  have hu_nn : ∀ θ : AddCircle (1 : ℝ), 0 ≤ 1 - (circleZ θ).re := fun θ ↦ by
    have hre : (circleZ θ).re ≤ 1 := by
      calc (circleZ θ).re ≤ ‖circleZ θ‖ := Complex.re_le_norm _
        _ = 1 := PolydiscHardyCore.norm_circleChar θ
    linarith
  have hsq1z_eq : ∀ θ : AddCircle (1 : ℝ), ‖1 - circleZ θ‖ ^ 2 = 2 * (1 - (circleZ θ).re) :=
    fun θ ↦ by
      have h1 := Complex.normSq_eq_norm_sq (1 - circleZ θ)
      have h2 := Complex.normSq_eq_norm_sq (circleZ θ)
      rw [PolydiscHardyCore.norm_circleChar, one_pow, Complex.normSq_apply] at h2
      rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        zero_sub] at h1
      nlinarith
  have hu_pos : ∀ᵐ θ : AddCircle (1 : ℝ) ∂circleMeasure, 0 < 1 - (circleZ θ).re := by
    filter_upwards [h1z_pos] with θ hθ
    rw [hsq1z_eq θ] at hθ
    linarith
  have ha1_pos : 0 < a₁ := by
    by_contra hle
    push Not at hle
    have hnn : ∀ᵐ θ ∂circleMeasure,
        0 ≤ (1 - 2 * a₁ * (1 - (circleZ θ).re)) *
          ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) *
          ‖1 - circleZ θ‖ ^ 2 := by
      filter_upwards [hu_pos] with θ hu
      have ht : 1 ≤ 1 - 2 * a₁ * (1 - (circleZ θ).re) := by nlinarith
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_real).mp hreal_zero
    have hcontra : ∀ᵐ _ : AddCircle (1 : ℝ) ∂circleMeasure, False := by
      filter_upwards [hae0, hu_pos, h1z_pos] with θ h0 hu h1z
      have ht : 1 ≤ 1 - 2 * a₁ * (1 - (circleZ θ).re) := by nlinarith
      have hnorm : ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ = 1 - 2 * a₁ * (1 - (circleZ θ).re) :=
        Real.norm_of_nonneg (by linarith)
      have hpos_val : 0 < (1 - 2 * a₁ * (1 - (circleZ θ).re)) *
          ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) * ‖1 - circleZ θ‖ ^ 2 := by
        rw [hnorm]
        exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)) h1z
      change (1 - 2 * a₁ * (1 - (circleZ θ).re)) *
          ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) * ‖1 - circleZ θ‖ ^ 2 = 0 at h0
      linarith
    rw [ae_iff] at hcontra
    simp at hcontra
  have ha1_lt_half : a₁ < 1 / 2 := by
    by_contra hge
    push Not at hge
    let phi : ℝ → ℝ := fun x ↦ x * |x| ^ (p - 2)
    have hphi_mono : Monotone phi := by
      have hphi_pos : ∀ z : ℝ, 0 < z → phi z = z ^ (p - 1) := fun z hz ↦ by
        simp only [phi, abs_of_pos hz]
        calc z * z ^ (p - 2) = z ^ (1 : ℝ) * z ^ (p - 2) := by rw [Real.rpow_one]
          _ = z ^ (p - 1) := by rw [← Real.rpow_add hz]; ring_nf
      have hphi_neg : ∀ z : ℝ, z < 0 → phi z = -((-z) ^ (p - 1)) := fun z hz ↦ by
        simp only [phi, abs_of_neg hz]
        have hpos : 0 < -z := by linarith
        calc z * (-z) ^ (p - 2)
            = -((-z) * (-z) ^ (p - 2)) := by ring
          _ = -((-z) ^ (1 : ℝ) * (-z) ^ (p - 2)) := by rw [Real.rpow_one]
          _ = -((-z) ^ (p - 1)) := by rw [← Real.rpow_add hpos]; ring_nf
      have hphi_0 : phi 0 = 0 := by simp [phi]
      have hphi_nonneg_of_nonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ phi z := fun z hz ↦
        mul_nonneg hz (Real.rpow_nonneg (abs_nonneg z) _)
      have hphi_nonpos_of_nonpos : ∀ z : ℝ, z ≤ 0 → phi z ≤ 0 := fun z hz ↦
        mul_nonpos_of_nonpos_of_nonneg hz (Real.rpow_nonneg (abs_nonneg z) _)
      intro x y hxy
      rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [hphi_neg x hx, hphi_neg y hy, neg_le_neg_iff]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
      · rw [hphi_0]
        exact hphi_nonpos_of_nonpos x hx.le
      · exact (hphi_nonpos_of_nonpos x hx.le).trans (hphi_nonneg_of_nonneg y hy.le)
      · rw [hphi_0]; linarith
      · rw [hphi_0]
      · rw [hphi_0]; exact hphi_nonneg_of_nonneg y hy.le
      · linarith
      · linarith
      · rw [hphi_pos x hx, hphi_pos y hy]
        exact Real.rpow_le_rpow hx.le hxy hp0.le
    let Ghalf : AddCircle (1 : ℝ) → ℝ := fun θ ↦ phi (circleZ θ).re * ‖1 - circleZ θ‖ ^ 2
    have hGhalf_cont : Continuous Ghalf := by
      have hphi_cont : Continuous phi := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x = 0
        · subst hx
          rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨ε ^ (1 / (p - 1)), Real.rpow_pos_of_pos hε _, fun y hy ↦ ?_⟩
          rw [dist_zero_right] at hy
          rw [show phi 0 = 0 by simp [phi], dist_zero_right]
          simp only [phi, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
          by_cases hy0 : y = 0
          · simp [hy0, hε]
          · have hpos : 0 < |y| := abs_pos.mpr hy0
            calc |y| * |y| ^ (p - 2)
                = |y| ^ (1 : ℝ) * |y| ^ (p - 2) := by rw [Real.rpow_one]
              _ = |y| ^ (p - 1) := by rw [← Real.rpow_add hpos]; ring_nf
              _ < (ε ^ (1 / (p - 1))) ^ (p - 1) :=
                  Real.rpow_lt_rpow (abs_nonneg y) (by simpa [Real.norm_eq_abs] using hy) hp0
              _ = ε := by
                  rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
        · have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := continuousAt_id.eventually_ne hx
          refine ContinuousAt.congr_of_eventuallyEq (f := fun y : ℝ ↦ y * |y| ^ (p - 2))
            ?_ (hne.mono fun y _ ↦ rfl)
          exact continuousAt_id.mul
            (ContinuousAt.rpow_const continuousAt_id.abs (Or.inl (abs_pos.mpr hx).ne'))
      exact (hphi_cont.comp
        (Complex.continuous_re.comp PolydiscHardyCore.continuous_circleChar)).mul
        (((continuous_const.sub PolydiscHardyCore.continuous_circleChar).norm).pow 2)
    have hGhalf_int : Integrable Ghalf circleMeasure :=
      hGhalf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle_pt : ∀ θ : AddCircle (1 : ℝ),
        (1 - 2 * a₁ * (1 - (circleZ θ).re)) *
          ‖1 - 2 * a₁ * (1 - (circleZ θ).re)‖ ^ (p - 2) *
          ‖1 - circleZ θ‖ ^ 2 ≤ Ghalf θ := fun θ ↦ by
      have harg_le : 1 - 2 * a₁ * (1 - (circleZ θ).re) ≤ (circleZ θ).re := by
        have h1 : 2 * a₁ * (1 - (circleZ θ).re) ≥ 1 * (1 - (circleZ θ).re) :=
          mul_le_mul_of_nonneg_right (by linarith) (hu_nn θ)
        linarith
      have hm := hphi_mono harg_le
      simp only [phi, Real.norm_eq_abs, Ghalf] at hm ⊢
      exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    have hint_le : 0 ≤ ∫ θ, Ghalf θ ∂circleMeasure := by
      have hle := integral_mono hint_real hGhalf_int hle_pt
      linarith
    have hGhalf_eq : Ghalf = fun θ ↦
        2 * phi (circleZ θ).re - 2 * |(circleZ θ).re| ^ p := by
      funext θ
      have hsq := hsq1z_eq θ
      set x : ℝ := (circleZ θ).re
      have hxp : phi x * x = |x| ^ p := by
        by_cases hx0 : x = 0
        · simp [phi, hx0, Real.zero_rpow (by linarith : p ≠ 0)]
        · have hpos : 0 < |x| := abs_pos.mpr hx0
          calc phi x * x
              = x ^ 2 * |x| ^ (p - 2) := by simp only [phi]; ring
            _ = |x| ^ (2 : ℝ) * |x| ^ (p - 2) := by
                  rw [← sq_abs, ← Real.rpow_natCast, Nat.cast_ofNat]
            _ = |x| ^ p := by rw [← Real.rpow_add hpos]; ring_nf
      simp only [Ghalf, hsq]
      calc phi x * (2 * (1 - x))
          = 2 * phi x - 2 * (phi x * x) := by ring
        _ = 2 * phi x - 2 * |x| ^ p := by rw [hxp]
    have hmp_half : MeasurePreserving
        (fun θ : AddCircle (1 : ℝ) ↦ θ + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
        circleMeasure circleMeasure := by
      rw [circleMeasure_eq_haar]
      exact MeasureTheory.measurePreserving_add_right
        (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) _
    have hpow_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        |(circleZ θ).re| ^ p) circleMeasure := by
      have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦ |(circleZ θ).re| ^ p :=
        (continuous_abs.comp
          (Complex.continuous_re.comp PolydiscHardyCore.continuous_circleChar)).rpow_const
          (fun _ ↦ Or.inr (by linarith))
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hphi_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦ phi (circleZ θ).re) circleMeasure := by
      have h2phi : (fun θ : AddCircle (1 : ℝ) ↦ phi (circleZ θ).re) =
          fun θ ↦ (1 / 2 : ℝ) * (Ghalf θ + 2 * |(circleZ θ).re| ^ p) := by
        funext θ
        have hg : Ghalf θ = 2 * phi (circleZ θ).re - 2 * |(circleZ θ).re| ^ p :=
          congrFun hGhalf_eq θ
        rw [hg]
        ring
      rw [h2phi]
      exact (hGhalf_int.add (hpow_int.const_mul 2)).const_mul (1 / 2)
    have hphi_zero : ∫ θ, phi (circleZ θ).re ∂circleMeasure = 0 := by
      have hshift : ∀ θ : AddCircle (1 : ℝ),
          circleZ (θ + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = -circleZ θ := by
        intro θ
        induction θ using QuotientAddGroup.induction_on with | H x =>
        rw [← QuotientAddGroup.mk_add]
        change PolydiscHardyCore.circleChar ((x + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) =
          -PolydiscHardyCore.circleChar ((x : ℝ) : AddCircle (1 : ℝ))
        rw [PolydiscHardyCore.circleChar_coe_real, PolydiscHardyCore.circleChar_coe_real]
        have hexp : (2 * (Real.pi : ℂ) * Complex.I * ((x + 1 / 2 : ℝ) : ℂ)) =
            2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) + (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      have hodd_half : ∀ θ : AddCircle (1 : ℝ),
          phi (circleZ (θ + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))).re = -phi (circleZ θ).re := by
        intro θ
        rw [hshift θ, Complex.neg_re]
        simp only [phi, abs_neg]
        ring
      have hneg : ∫ θ, phi (circleZ θ).re ∂circleMeasure =
          -(∫ θ, phi (circleZ θ).re ∂circleMeasure) := by
        calc
          ∫ θ, phi (circleZ θ).re ∂circleMeasure
              = ∫ θ, phi (circleZ (θ + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))).re ∂circleMeasure :=
                (hmp_half.integral_comp' (g := fun θ ↦ phi (circleZ θ).re)
                  (f := MeasurableEquiv.addRight _)).symm
          _ = ∫ θ, -phi (circleZ θ).re ∂circleMeasure :=
                integral_congr_ae (Eventually.of_forall hodd_half)
          _ = -(∫ θ, phi (circleZ θ).re ∂circleMeasure) := integral_neg _
      exact CharZero.eq_neg_self_iff.mp hneg
    have hGhalf_val : ∫ θ, Ghalf θ ∂circleMeasure =
        -2 * ∫ θ, |(circleZ θ).re| ^ p ∂circleMeasure := by
      rw [hGhalf_eq, integral_sub (hphi_int.const_mul 2) (hpow_int.const_mul 2),
        integral_const_mul, integral_const_mul, hphi_zero]
      ring
    have hpow_pos : 0 < ∫ θ, |(circleZ θ).re| ^ p ∂circleMeasure := by
      have hcont_re : Continuous fun θ : AddCircle (1 : ℝ) ↦ (circleZ θ).re :=
        Complex.continuous_re.comp PolydiscHardyCore.continuous_circleChar
      let U : Set (AddCircle (1 : ℝ)) := {θ | 1 / 2 < (circleZ θ).re}
      have hU_open : IsOpen U := isOpen_lt continuous_const hcont_re
      have h0_mem : (0 : AddCircle (1 : ℝ)) ∈ U := by
        simp only [U, Set.mem_ofPred_eq]
        change (1 / 2 : ℝ) < (PolydiscHardyCore.circleChar (0 : AddCircle (1 : ℝ))).re
        have h0c : PolydiscHardyCore.circleChar (0 : AddCircle (1 : ℝ)) = 1 :=
          PolydiscHardyCore.circleChar_zero
        rw [h0c, Complex.one_re]
        norm_num
      have hU_pos : 0 < circleMeasure U := by
        have hvol : circleMeasure = (volume : Measure (AddCircle (1 : ℝ))) :=
          circleMeasure_eq_volume
        rw [hvol]
        exact hU_open.measure_pos volume ⟨0, h0_mem⟩
      have hle_ind : ∀ θ : AddCircle (1 : ℝ),
          U.indicator (fun _ ↦ ((1 / 2 : ℝ) ^ p)) θ ≤ |(circleZ θ).re| ^ p := by
        intro θ
        by_cases hθ : θ ∈ U
        · rw [Set.indicator_of_mem hθ]
          have h12 : (1 / 2 : ℝ) ≤ |(circleZ θ).re| := le_trans (le_of_lt hθ) (le_abs_self _)
          exact Real.rpow_le_rpow (by norm_num) h12 (by linarith)
        · rw [Set.indicator_of_notMem hθ]
          exact Real.rpow_nonneg (abs_nonneg _) _
      have hint_ind : Integrable (U.indicator (fun _ ↦ ((1 / 2 : ℝ) ^ p))) circleMeasure :=
        (integrable_const _).indicator hU_open.measurableSet
      have hmono := integral_mono hint_ind hpow_int hle_ind
      rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul] at hmono
      have hpos_rhs : 0 < circleMeasure.real U * (1 / 2 : ℝ) ^ p :=
        mul_pos (ENNReal.toReal_pos hU_pos.ne' (measure_ne_top circleMeasure U))
          (Real.rpow_pos_of_pos (by norm_num) p)
      linarith
    linarith
  refine ⟨ha1_pos, ha1_lt_half, by linarith, by linarith, ?_⟩
  rw [zeroFreeOn_iff]
  intro z hz hroot
  change Q.eval z = 0 at hroot
  rw [hQ_eq] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hroot
  have hz_eq : z = -((a₀ : ℂ) / (a₁ : ℂ)) := by
    have ha1C_ne : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha1_pos.ne'
    apply mul_left_cancel₀ ha1C_ne
    calc (a₁ : ℂ) * z = -(a₀ : ℂ) := eq_neg_of_add_eq_zero_left hroot
      _ = (a₁ : ℂ) * -((a₀ : ℂ) / (a₁ : ℂ)) := by field_simp [ha1C_ne]
  have hnorm_gt : 1 < ‖z‖ := by
    rw [hz_eq, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ha1_pos.le,
      one_lt_div ha1_pos]
    linarith
  rw [mem_closedBall_zero_iff] at hz
  linarith

end Papers.arxiv_2112_14002
