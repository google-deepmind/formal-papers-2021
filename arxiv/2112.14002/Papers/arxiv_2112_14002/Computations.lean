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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2112_14002.Defs
public import Papers.arxiv_2112_14002.L2Theory
public import Papers.arxiv_2112_14002.Orthogonality

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Optimal Polynomial Approximants in $L^p$: Computation of Coefficients

This module formalizes Examples 6.1, Proposition 6.2, and Theorem 6.3 from Section 6 of Raymond
Centner's paper *Optimal Polynomial Approximants in $L^p$* (`arXiv:2112.14002v3`) under
standard Lean axioms (Example 6.4 is formalized in `Papers.«arxiv-2112.14002».ExampleComputations`
and `Papers.«arxiv-2112.14002».ExampleComputationsEven`):

- **Example 6.1** (`example_opa_zero_one_sub_X`, `example_opa_zero_one_sub_X_nat`):
  for $f(z) = 1 - z$, $q_{0,p}[f, 1] \equiv 1/2$ for all real $1 < p < \infty$ (and in particular
  for all integers $p > 1$).
- **Proposition 6.2** (`opa_coeff_im_eq_zero_of_fourierCoeff_real`): if $1 < p < \infty$,
  $f \in L^p(\mathbb{T}) \setminus \{0\}$, and all Fourier coefficients of $f$ are real, then all
  coefficients of $q_{n,p}[f, 1]$ are real.
- **Theorem 6.3** (`conjReversePoly`, `eq_opa_iff_iteratedDeriv_poly_eq_zero`): for even $p \ge 2$
  and a polynomial $f$ of degree at most $N$, $Q \in \mathcal{P}_n$ equals $q_{n,p}[f, 1]$ if and
  only if the $k$-th derivative at $0$ of
  $P(z) = z^N G(z)^{p/2} R(z)^{(p-2)/2} \overline{f(1/\bar{z})}$ vanishes for all
  $\frac{p}{2}(n + N) - n \le k \le \frac{p}{2}(n + N)$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial

namespace Papers.arxiv_2112_14002

/-! ### Measure, Character, and Polynomial Integration Helpers -/

/-- `circleMeasure` coincides with the normalized Haar measure on `AddCircle (1 : ℝ)`. -/
theorem circleMeasure_eq_haar :
    circleMeasure = @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ :=
  PolydiscHardyCore.unitCircleMeasure_def

/-- `circleMeasure` coincides with the volume measure on `AddCircle (1 : ℝ)`. -/
theorem circleMeasure_eq_volume :
    circleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [circleMeasure_eq_haar]
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

/-- `circleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [circleMeasure_eq_haar]
  infer_instance

private lemma measurePreserving_neg_circleMeasure :
    MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ -θ) circleMeasure circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [circleMeasure_eq_haar]
  exact Measure.measurePreserving_neg (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)

private lemma integral_neg_circleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : AddCircle (1 : ℝ) → E) :
    ∫ θ, g (-θ) ∂circleMeasure = ∫ θ, g θ ∂circleMeasure :=
  measurePreserving_neg_circleMeasure.integral_comp' (g := g) (f := MeasurableEquiv.neg _)

/-- On the unit circle, `circleZ θ * star (circleZ θ) = 1`. -/
theorem circleZ_mul_star (θ : AddCircle (1 : ℝ)) :
    circleZ θ * star (circleZ θ) = 1 := by
  rw [← PolydiscHardyCore.circleChar_inv, mul_inv_cancel₀ (PolydiscHardyCore.circleChar_ne_zero θ)]

/-- The integral of integer powers of `circleZ` over `circleMeasure` selects `r = 0`. -/
theorem integral_circleZ_zpow (r : ℤ) :
    ∫ θ, (circleZ θ) ^ r ∂circleMeasure = if r = 0 then 1 else 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h1 : ∫ θ, (circleZ θ) ^ r ∂circleMeasure =
      fourierCoeff (T := 1) (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) (-r) := by
    rw [circleMeasure_eq_haar, fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [neg_neg, smul_eq_mul, mul_one, PolydiscHardyCore.circleChar_zpow]
  rw [h1, fourierCoeff_const]
  by_cases hr : r = 0
  · subst hr; simp
  · simp [hr]

/-- Integrating a polynomial against `star (circleZ θ ^ m)` over `circleMeasure` extracts its
`m`-th coefficient. -/
theorem integral_poly_eval_mul_star_circleZ_pow (P : ℂ[X]) (m : ℕ) :
    ∫ θ, P.eval (circleZ θ) * star (circleZ θ ^ m) ∂circleMeasure = P.coeff m := by
  set M := max P.natDegree m
  have hP : P =
      ∑ j ∈ Finset.range (M + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    have hlt : P.natDegree < M + 1 := Nat.lt_succ_of_le (le_max_left _ _)
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P (M + 1) hlt
  have hfn : (fun θ : AddCircle (1 : ℝ) ↦ P.eval (circleZ θ) * star (circleZ θ ^ m)) =
      fun θ ↦ ∑ j ∈ Finset.range (M + 1), P.coeff j * (circleZ θ) ^ ((j : ℤ) - m) := by
    funext θ
    conv_lhs => rw [hP]
    rw [show Polynomial.eval (circleZ θ) = Polynomial.evalRingHom (circleZ θ) from rfl,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Polynomial.eval (circleZ θ) (Polynomial.C (P.coeff j) * Polynomial.X ^ j) *
      star (circleZ θ ^ m) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc,
      star_pow, ← PolydiscHardyCore.circleChar_inv, inv_pow,
      zpow_sub₀ (PolydiscHardyCore.circleChar_ne_zero θ), zpow_natCast, zpow_natCast,
      div_eq_mul_inv]
  have hint : ∀ j ∈ Finset.range (M + 1),
      Integrable (fun θ : AddCircle (1 : ℝ) ↦ P.coeff j * (circleZ θ) ^ ((j : ℤ) - m))
        circleMeasure := by
    intro j _
    have : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
    have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦ (circleZ θ) ^ ((j : ℤ) - m) := by
      have : (fun θ : AddCircle (1 : ℝ) ↦ (circleZ θ) ^ ((j : ℤ) - m)) =
          fun θ ↦ fourier (T := 1) ((j : ℤ) - m) θ :=
        funext fun θ ↦ PolydiscHardyCore.circleChar_zpow ((j : ℤ) - m) θ
      rw [this]
      exact (fourier (T := 1) ((j : ℤ) - m)).continuous
    exact (continuous_const.mul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hfn, integral_finsetSum _ hint]
  rw [Finset.sum_eq_single m]
  · rw [integral_const_mul, sub_self, integral_circleZ_zpow]
    simp
  · intro j _ hjm
    have hsub : (j : ℤ) - m ≠ 0 := by omega
    rw [integral_const_mul, integral_circleZ_zpow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hsub), mul_zero]
  · intro hm_not
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))) hm_not

/-- A nonzero complex polynomial embeds to a nonzero element of `LpCircle p` for all $1 \le p$. -/
theorem polyToLp_ne_zero_of_ne_zero_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℂ[X]} (hq : q ≠ 0) :
    polyToLp p q ≠ 0 := by
  have h1 : constOneLp p ≠ 0 := by
    intro h0
    have hn := norm_constOneLp p
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  intro hzero
  rw [← polyMulLp_constOneLp p q] at hzero
  exact hq (polyMulLp_injective h1 (by simpa using hzero))

/-! ### Example 6.1: Degree-0 OPA for $f(z) = 1 - z$ -/

/-- **Example 6.1 (general real $p$)**: For $f(z) = 1 - z$ and every real $1 < p < \infty$, the
degree-$0$ optimal polynomial approximant is $q_{0,p}[f, 1] \equiv \frac{1}{2}$. -/
theorem example_opa_zero_one_sub_X {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hf : polyToLp (ENNReal.ofReal p) (1 - Polynomial.X) ≠ 0) :
    opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
      (polyToLp (ENNReal.ofReal p) (1 - Polynomial.X))
      (constOneLp (ENNReal.ofReal p)) hf = Polynomial.C (1 / 2 : ℂ) := by
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let f : ℂ[X] := 1 - Polynomial.X
  let Q : ℂ[X] := Polynomial.C (1 / 2 : ℂ)
  symm
  refine (eq_opa_iff_integral_eq_zero hp1 0 (polyToLp p' f) (constOneLp p') hf
    (C_mem_polySubspace 0 _)).mp ?_
  intro k hk
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  let H : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    ((‖(1 / 2 : ℂ) * (1 - circleZ θ) - 1‖ ^ (p - 2) : ℝ) : ℂ) *
      ((1 / 2 : ℂ) * (1 - circleZ θ) - 1) * star (1 - circleZ θ)
  have hcongr : ∫ θ, ((‖((polyMulLp p' (polyToLp p' f) Q : AddCircle (1 : ℝ) → ℂ) -
        (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ‖ ^ (p - 1) : ℝ) : ℂ) *
      complexSgn (((polyMulLp p' (polyToLp p' f) Q : AddCircle (1 : ℝ) → ℂ) -
        (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ) *
      star (circleZ θ ^ 0) *
      star ((polyToLp p' f : AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure =
      ∫ θ, H θ ∂circleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [polyMulLp_ae_eq p' (polyToLp p' f) Q, polyToLp_ae_eq p' f,
      constOneLp_ae_eq p'] with θ hmul hfθ h1
    rw [Pi.sub_apply, hmul, hfθ, h1, pow_zero, star_one, mul_one,
      norm_rpow_mul_complexSgn]
    simp [H, Q, f]
  rw [hcongr]
  have hodd : ∀ θ : AddCircle (1 : ℝ), H (-θ) = -H θ := by
    intro θ
    set z : ℂ := circleZ θ
    have hz : circleZ (-θ) = star z := PolydiscHardyCore.circleChar_neg θ
    have hnorm : ‖(1 / 2 : ℂ) * (1 - star z) - 1‖ = ‖(1 / 2 : ℂ) * (1 - z) - 1‖ := by
      have hs : star ((1 / 2 : ℂ) * (1 - z) - 1) = (1 / 2 : ℂ) * (1 - star z) - 1 := by
        simp [star_sub, star_mul, mul_comm]
      rw [← hs, norm_star]
    have hprod : ((1 / 2 : ℂ) * (1 - star z) - 1) * star (1 - star z) =
        -(((1 / 2 : ℂ) * (1 - z) - 1) * star (1 - z)) := by
      have hmulz : z * star z = 1 := circleZ_mul_star θ
      have h1 : star (1 - star z) = 1 - z := by simp
      have h2 : star (1 - z) = 1 - star z := by simp
      rw [h1, h2]
      calc
        ((1 / 2 : ℂ) * (1 - star z) - 1) * (1 - z)
            = (1 / 2 : ℂ) * (star z * z - 1 + z - star z) := by ring
        _ = (1 / 2 : ℂ) * (1 - 1 + z - star z) := by rw [mul_comm (star z) z, hmulz]
        _ = -(1 / 2 : ℂ) * (1 - 1 - z + star z) := by ring
        _ = -(1 / 2 : ℂ) * (z * star z - 1 - z + star z) := by rw [hmulz]
        _ = -(((1 / 2 : ℂ) * (1 - z) - 1) * (1 - star z)) := by ring
    change ((‖(1 / 2 : ℂ) * (1 - circleZ (-θ)) - 1‖ ^ (p - 2) : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * (1 - circleZ (-θ)) - 1) * star (1 - circleZ (-θ)) = _
    rw [hz, hnorm, mul_assoc, hprod, mul_neg, ← mul_assoc]
  have hneg : ∫ θ, H θ ∂circleMeasure = -(∫ θ, H θ ∂circleMeasure) := by
    calc
      ∫ θ, H θ ∂circleMeasure = ∫ θ, H (-θ) ∂circleMeasure :=
        (integral_neg_circleMeasure H).symm
      _ = ∫ θ, -H θ ∂circleMeasure :=
        integral_congr_ae (Eventually.of_forall hodd)
      _ = -(∫ θ, H θ ∂circleMeasure) := integral_neg H
  exact CharZero.eq_neg_self_iff.mp hneg

/-- **Example 6.1 (integer $p > 1$)**: For $f(z) = 1 - z$ and every integer $p > 1$,
$q_{0,p}[f, 1] \equiv \frac{1}{2}$. -/
theorem example_opa_zero_one_sub_X_nat (p : ℕ) [Fact (1 ≤ (p : ℝ))] (hp1 : 1 < p)
    (hf : polyToLp (ENNReal.ofReal (p : ℝ)) (1 - Polynomial.X) ≠ 0) :
    opa (ENNReal.ofReal (p : ℝ)) (one_lt_ofReal (by exact_mod_cast hp1)) ENNReal.ofReal_ne_top 0
      (polyToLp (ENNReal.ofReal (p : ℝ)) (1 - Polynomial.X))
      (constOneLp (ENNReal.ofReal (p : ℝ))) hf = Polynomial.C (1 / 2 : ℂ) :=
  example_opa_zero_one_sub_X (by exact_mod_cast hp1) hf

/-! ### Proposition 6.2: Real Fourier Coefficients Imply Real OPA Coefficients -/

private lemma fourierCoeff_star_comp_neg {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Integrable f circleMeasure) (k : ℤ) :
    fourierCoeff (T := 1) (fun θ ↦ star (f (-θ))) k = star (fourierCoeff (T := 1) f k) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeff, fourierCoeff, ← circleMeasure_eq_haar]
  have h1 : ∫ θ, fourier (T := 1) (-k) θ • star (f (-θ)) ∂circleMeasure =
      ∫ θ, star (fourier (T := 1) k θ • f (-θ)) ∂circleMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, star_mul, ← PolydiscHardyCore.circleChar_zpow,
      ← PolydiscHardyCore.circleChar_zpow, zpow_neg, ← inv_zpow, PolydiscHardyCore.circleChar_inv,
      star_zpow₀, mul_comm]
  have hint_prod : Integrable (fun θ ↦ fourier (T := 1) k θ • f (-θ)) circleMeasure := by
    have hf_neg : Integrable (fun θ ↦ f (-θ)) circleMeasure :=
      measurePreserving_neg_circleMeasure.integrable_comp_of_integrable hf
    refine hf_neg.norm.mono' ?_ (Eventually.of_forall fun θ ↦ ?_)
    · exact ((fourier (T := 1) k).continuous.aestronglyMeasurable).smul
        hf_neg.aestronglyMeasurable
    · rw [norm_smul, ← PolydiscHardyCore.circleChar_zpow, norm_zpow,
        PolydiscHardyCore.norm_circleChar, one_zpow, one_mul]
  rw [h1, show (fun θ ↦ star (fourier (T := 1) k θ • f (-θ))) =
      fun θ ↦ Complex.conjCLE.toContinuousLinearMap (fourier (T := 1) k θ • f (-θ)) from rfl,
    ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint_prod]
  change star (∫ θ, fourier (T := 1) k θ • f (-θ) ∂circleMeasure) = _
  congr 1
  rw [← integral_neg_circleMeasure (fun θ ↦ fourier (T := 1) k θ • f (-θ))]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [neg_neg, smul_eq_mul, smul_eq_mul, ← PolydiscHardyCore.circleChar_zpow,
    ← PolydiscHardyCore.circleChar_zpow, PolydiscHardyCore.circleChar_neg,
    ← PolydiscHardyCore.circleChar_inv, inv_zpow, zpow_neg]

private lemma poly_map_star_eval_circleZ (q : ℂ[X]) (θ : AddCircle (1 : ℝ)) :
    (q.map (starRingEnd ℂ)).eval (circleZ θ) = star (q.eval (circleZ (-θ))) := by
  have hz : circleZ θ = star (circleZ (-θ)) := by
    rw [show circleZ (-θ) = star (circleZ θ) from PolydiscHardyCore.circleChar_neg θ, star_star]
  rw [hz, Polynomial.eval_map]
  change q.eval₂ (starRingEnd ℂ) (starRingEnd ℂ (circleZ (-θ))) =
    starRingEnd ℂ (q.eval (circleZ (-θ)))
  exact (Polynomial.hom_eval₂ q (RingHom.id ℂ) (starRingEnd ℂ) (circleZ (-θ))).symm

/-- **Proposition 6.2**: Let $1 < p < \infty$, $f \in L^p(\mathbb{T}) \setminus \{0\}$, and
$n \in \mathbb{N}$. If all Fourier coefficients of $f$ are real, then all coefficients of
$q_{n,p}[f, 1]$ are real. -/
theorem opa_coeff_im_eq_zero_of_fourierCoeff_real {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (n : ℕ) (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0)
    (hreal : ∀ k : ℤ, (fourierCoeff (T := 1) (f : AddCircle (1 : ℝ) → ℂ) k).im = 0) :
    ∀ k : ℕ,
      ((opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f
        (constOneLp (ENNReal.ofReal p)) hf).coeff k).im = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let fFn : AddCircle (1 : ℝ) → ℂ := (f : AddCircle (1 : ℝ) → ℂ)
  have hf_int : Integrable fFn circleMeasure :=
    (Lp.memLp f).integrable Fact.out
  have hf_neg_int : Integrable (fun θ ↦ star (fFn (-θ))) circleMeasure := by
    have hcomp : Integrable (fun θ ↦ fFn (-θ)) circleMeasure :=
      measurePreserving_neg_circleMeasure.integrable_comp_of_integrable hf_int
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hcomp
  have hf_symm : (fun θ ↦ star (fFn (-θ))) =ᵐ[circleMeasure] fFn := by
    have hf_int' := hf_int
    rw [circleMeasure_eq_haar] at hf_int hf_neg_int ⊢
    refine MeasureTheory.Integrable.ae_eq_of_forall_fourierCoeff_eq hf_neg_int hf_int fun k ↦ ?_
    rw [fourierCoeff_star_comp_neg hf_int']
    exact Complex.conj_eq_iff_im.mpr (hreal k)
  let Q : ℂ[X] := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f (constOneLp p') hf
  let Qconj : ℂ[X] := Q.map (starRingEnd ℂ)
  have hQ_mem : Q ∈ polySubspace n :=
    opa_mem_polySubspace (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f (constOneLp p') hf
  have hQconj_mem : Qconj ∈ polySubspace n := by
    rw [mem_polySubspace_iff_natDegree] at hQ_mem ⊢
    exact Polynomial.natDegree_map_le.trans hQ_mem
  let u : LpCircle p' := polyMulLp p' f Qconj - constOneLp p'
  let v : LpCircle p' := polyMulLp p' f Q - constOneLp p'
  have hnorm_eq : ‖u‖ = ‖v‖ := by
    have hv_ae : ∀ᵐ θ ∂circleMeasure,
        (v : AddCircle (1 : ℝ) → ℂ) θ = Q.eval (circleZ θ) * fFn θ - 1 := by
      filter_upwards [Lp.coeFn_sub (polyMulLp p' f Q) (constOneLp p'),
        polyMulLp_ae_eq p' f Q, constOneLp_ae_eq p'] with θ hsub hmul h1
      rw [hsub, Pi.sub_apply, hmul, h1]
    have hv_neg_ae : ∀ᵐ θ ∂circleMeasure,
        (v : AddCircle (1 : ℝ) → ℂ) (-θ) = Q.eval (circleZ (-θ)) * fFn (-θ) - 1 :=
      measurePreserving_neg_circleMeasure.quasiMeasurePreserving.ae
        (p := fun θ ↦ (v : AddCircle (1 : ℝ) → ℂ) θ = Q.eval (circleZ θ) * fFn θ - 1) hv_ae
    have hnorm_ae : ∀ᵐ θ ∂circleMeasure,
        ‖(u : AddCircle (1 : ℝ) → ℂ) θ‖ = ‖(v : AddCircle (1 : ℝ) → ℂ) (-θ)‖ := by
      filter_upwards [Lp.coeFn_sub (polyMulLp p' f Qconj) (constOneLp p'),
        polyMulLp_ae_eq p' f Qconj, constOneLp_ae_eq p', hf_symm, hv_neg_ae]
        with θ hsub hmul h1 hfs hvneg
      rw [hsub, Pi.sub_apply, hmul, h1]
      change ‖Qconj.eval (circleZ θ) * fFn θ - 1‖ = _
      rw [← hfs, poly_map_star_eval_circleZ, hvneg]
      have hst : star (Q.eval (circleZ (-θ)) * fFn (-θ) - 1) =
          star (Q.eval (circleZ (-θ))) * star (fFn (-θ)) - 1 := by
        simp [star_sub, star_mul, mul_comm]
      rw [← hst, norm_star]
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have hcomp_meas : AEStronglyMeasurable (fun θ ↦ (v : AddCircle (1 : ℝ) → ℂ) (-θ))
        circleMeasure :=
      (Lp.aestronglyMeasurable v).comp_measurePreserving measurePreserving_neg_circleMeasure
    calc
      eLpNorm (u : AddCircle (1 : ℝ) → ℂ) p' circleMeasure
          = eLpNorm (fun θ ↦ (v : AddCircle (1 : ℝ) → ℂ) (-θ)) p' circleMeasure :=
            eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable u) hcomp_meas hnorm_ae
      _ = eLpNorm (v : AddCircle (1 : ℝ) → ℂ) p' circleMeasure :=
            eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable v)
              measurePreserving_neg_circleMeasure
  have hQconj_isOPA : IsOPA p' n f (constOneLp p') Qconj := by
    rw [isOPA_iff_forall_le]
    refine ⟨hQconj_mem, fun q hq ↦ ?_⟩
    change ‖u‖ ≤ _
    rw [hnorm_eq]
    exact opa_norm_le (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f (constOneLp p') hf hq
  have hQeq : Qconj = Q :=
    (eq_opa_iff (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f (constOneLp p') hf).mpr hQconj_isOPA
  intro k
  have hck : star (Q.coeff k) = Q.coeff k := by
    have := congrArg (fun r : ℂ[X] ↦ r.coeff k) hQeq
    simpa [Qconj, Polynomial.coeff_map] using this
  exact Complex.conj_eq_iff_im.mp hck

/-! ### Theorem 6.3: Derivative Characterization for Polynomial $f$ and Even $p$ -/

/-- The degree-$d$ conjugate-reciprocal polynomial
$h^*(z) := z^d \overline{h(1/\bar{z})} = \sum_{j=0}^d \overline{h_j} z^{d - j}$. -/
noncomputable def conjReversePoly (d : ℕ) (h : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (star (h.coeff j)) * Polynomial.X ^ (d - j)

/-- Definitional formula for `conjReversePoly`. -/
theorem conjReversePoly_def (d : ℕ) (h : ℂ[X]) :
    conjReversePoly d h =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C (star (h.coeff j)) * Polynomial.X ^ (d - j) := by
  simp only [conjReversePoly]

/-- On the unit circle $\mathbb{T}$, if $\deg h \le d$, then
`conjReversePoly d h` evaluates to $z^d \overline{h(z)}$. -/
theorem conjReversePoly_eval_circleZ {d : ℕ} {h : ℂ[X]} (hd : h.natDegree ≤ d)
    (θ : AddCircle (1 : ℝ)) :
    (conjReversePoly d h).eval (circleZ θ) = (circleZ θ) ^ d * star (h.eval (circleZ θ)) := by
  have hh : h =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C (h.coeff j) * Polynomial.X ^ j := by
    have hlt : h.natDegree < d + 1 := Nat.lt_succ_of_le hd
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' h (d + 1) hlt
  rw [conjReversePoly_def,
    show Polynomial.eval (circleZ θ) = Polynomial.evalRingHom (circleZ θ) from rfl, map_sum]
  conv_rhs =>
    rw [hh, map_sum, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change Polynomial.eval (circleZ θ) (Polynomial.C (star (h.coeff j)) * Polynomial.X ^ (d - j)) =
    circleZ θ ^ d * star (Polynomial.eval (circleZ θ) (Polynomial.C (h.coeff j) * Polynomial.X ^ j))
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    star_mul, star_pow]
  have hpow : circleZ θ ^ d * star (circleZ θ) ^ j = circleZ θ ^ (d - j) := by
    conv_lhs => rw [show d = (d - j) + j by omega]
    rw [pow_add, mul_assoc, ← mul_pow, circleZ_mul_star, one_pow, mul_one]
  calc
    star (h.coeff j) * circleZ θ ^ (d - j)
        = star (h.coeff j) * (circleZ θ ^ d * star (circleZ θ) ^ j) := by rw [hpow]
    _ = circleZ θ ^ d * (star (circleZ θ) ^ j * star (h.coeff j)) := by ring

/-- **Theorem 6.3**: Let $n, N \in \mathbb{N}$, $Q \in \mathcal{P}_n$, $f \in \mathcal{P}_N$
nonzero, and $p \ge 2$ an even integer. With $G = Q f - 1$, $R = \mathrm{conjReversePoly}(n+N, G)$,
and $P = G^{p/2} R^{p/2 - 1} \mathrm{conjReversePoly}(N, f)$, the derivatives
$P^{(k)}(0)$ vanish for all $\frac{p}{2}(n+N) - n \le k \le \frac{p}{2}(n+N)$ if and only if
$Q = q_{n,p}[f, 1]$. -/
theorem eq_opa_iff_iteratedDeriv_poly_eq_zero (n N : ℕ) {Q f : ℂ[X]}
    (hQ : Q ∈ polySubspace n) (hf_deg : f.natDegree ≤ N)
    (p : ℕ) [Fact (1 ≤ (p : ℝ))] (hp2 : 2 ≤ p) (hpeven : Even p)
    (hf_lp : polyToLp (ENNReal.ofReal (p : ℝ)) f ≠ 0) :
    let G : ℂ[X] := Q * f - 1
    let R : ℂ[X] := conjReversePoly (n + N) G
    let P : ℂ[X] := G ^ (p / 2) * R ^ (p / 2 - 1) * conjReversePoly N f
    (∀ k, (p / 2) * (n + N) - n ≤ k → k ≤ (p / 2) * (n + N) →
      iteratedDeriv k (fun z : ℂ ↦ P.eval z) 0 = 0) ↔
      Q = opa (ENNReal.ofReal (p : ℝ))
        (one_lt_ofReal (by exact_mod_cast (by omega : 1 < p)))
        ENNReal.ofReal_ne_top n (polyToLp (ENNReal.ofReal (p : ℝ)) f)
        (constOneLp (ENNReal.ofReal (p : ℝ))) hf_lp := by
  intro G R P
  let p' : ℝ≥0∞ := ENNReal.ofReal (p : ℝ)
  have hp1R : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  rw [← eq_opa_iff_integral_eq_zero hp1R n (polyToLp p' f) (constOneLp p') hf_lp hQ]
  obtain ⟨m, hm_eq⟩ := hpeven
  have hm_div : p / 2 = m := by omega
  have hm1 : 1 ≤ m := by omega
  have hG_deg : G.natDegree ≤ n + N := by
    have hQ_deg : Q.natDegree ≤ n := mem_polySubspace_iff_natDegree.mp hQ
    have hQf : (Q * f).natDegree ≤ n + N :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add hQ_deg hf_deg)
    exact (Polynomial.natDegree_sub_le (Q * f) 1).trans (max_le hQf (by simp))
  have hexp_eq : (m - 1) * (n + N) + N = m * (n + N) - n := by
    have h1 : m * (n + N) = (m - 1) * (n + N) + (n + N) := by
      cases m with
      | zero => omega
      | succ m' => simp [Nat.add_mul]
    omega
  have hint_eq : ∀ k : ℕ,
      ∫ θ, ((‖((polyMulLp p' (polyToLp p' f) Q : AddCircle (1 : ℝ) → ℂ) -
          (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ‖ ^ ((p : ℝ) - 1) : ℝ) : ℂ) *
        complexSgn (((polyMulLp p' (polyToLp p' f) Q : AddCircle (1 : ℝ) → ℂ) -
          (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ) *
        star (circleZ θ ^ k) *
        star ((polyToLp p' f : AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure =
      P.coeff (k + ((p / 2) * (n + N) - n)) := by
    intro k
    rw [← integral_poly_eval_mul_star_circleZ_pow P (k + ((p / 2) * (n + N) - n))]
    refine integral_congr_ae ?_
    filter_upwards [polyMulLp_ae_eq p' (polyToLp p' f) Q, polyToLp_ae_eq p' f,
      constOneLp_ae_eq p'] with θ hmul hfθ h1
    rw [Pi.sub_apply, hmul, hfθ, h1, norm_rpow_mul_complexSgn]
    have hG_eval : Q.eval (circleZ θ) * f.eval (circleZ θ) - 1 = G.eval (circleZ θ) := by
      simp [G]
    rw [hG_eval]
    set g : ℂ := G.eval (circleZ θ)
    set z : ℂ := circleZ θ
    have hnorm_pow : ((‖g‖ ^ ((p : ℝ) - 2) : ℝ) : ℂ) = (g * star g) ^ (m - 1) := by
      have hp_sub : (p : ℝ) - 2 = ((2 * (m - 1) : ℕ) : ℝ) := by
        have : p - 2 = 2 * (m - 1) := by omega
        rw [← this, Nat.cast_sub hp2, Nat.cast_ofNat]
      rw [hp_sub, Real.rpow_natCast, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow,
        ← Complex.mul_conj', ← Complex.star_def]
    have hP_eval : P.eval z =
        z ^ ((m - 1) * (n + N) + N) * (g ^ m * star g ^ (m - 1) * star (f.eval z)) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, hm_div]
      rw [conjReversePoly_eval_circleZ hG_deg θ, conjReversePoly_eval_circleZ hf_deg θ]
      change g ^ m * (z ^ (n + N) * star g) ^ (m - 1) * (z ^ N * star (f.eval z)) = _
      rw [mul_pow, ← pow_mul, mul_comm (n + N) (m - 1), pow_add]
      ring
    have hz_cancel : z ^ ((m - 1) * (n + N) + N) * star (z ^ ((m - 1) * (n + N) + N)) = 1 := by
      rw [star_pow, ← mul_pow, circleZ_mul_star, one_pow]
    rw [hnorm_pow, hP_eval, hm_div, ← hexp_eq, pow_add z k, star_mul]
    have hpow_g : (g * star g) ^ (m - 1) * g = g ^ m * star g ^ (m - 1) := by
      have hgm : g ^ (m - 1) * g = g ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [mul_pow, ← hgm]
      ring
    calc
      (g * star g) ^ (m - 1) * g * star (z ^ k) * star (f.eval z)
          = (g ^ m * star g ^ (m - 1) * star (f.eval z)) * star (z ^ k) := by
            rw [hpow_g]; ring
      _ = (g ^ m * star g ^ (m - 1) * star (f.eval z)) * star (z ^ k) *
            (z ^ ((m - 1) * (n + N) + N) * star (z ^ ((m - 1) * (n + N) + N))) := by
            rw [hz_cancel, mul_one]
      _ = z ^ ((m - 1) * (n + N) + N) * (g ^ m * star g ^ (m - 1) * star (f.eval z)) *
            (star (z ^ ((m - 1) * (n + N) + N)) * star (z ^ k)) := by ring
  have hderiv_iff : ∀ j : ℕ,
      iteratedDeriv j (fun z : ℂ ↦ P.eval z) 0 = 0 ↔ P.coeff j = 0 := by
    intro j
    rw [Polynomial.iteratedDeriv_eval_zero]
    exact mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  constructor
  · intro h k hk
    rw [hint_eq k]
    have hlo : (p / 2) * (n + N) - n ≤ k + ((p / 2) * (n + N) - n) := Nat.le_add_left _ _
    have hhi : k + ((p / 2) * (n + N) - n) ≤ (p / 2) * (n + N) := by
      have : n ≤ (p / 2) * (n + N) := by
        rw [hm_div]
        exact le_trans (Nat.le_add_right n N) (Nat.le_mul_of_pos_left (n + N) hm1)
      omega
    exact (hderiv_iff _).mp (h _ hlo hhi)
  · intro h j hj_lo hj_hi
    rw [hderiv_iff]
    set k := j - ((p / 2) * (n + N) - n)
    have hk_le : k ≤ n := by omega
    have hj_eq : k + ((p / 2) * (n + N) - n) = j := Nat.sub_add_cancel hj_lo
    rw [← hj_eq, ← hint_eq k]
    exact h k hk_le

end Papers.arxiv_2112_14002
