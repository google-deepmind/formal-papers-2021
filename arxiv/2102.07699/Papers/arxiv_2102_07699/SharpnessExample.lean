module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07699.Defs
public import Papers.arxiv_2102_07699.PotentialAndCumulants
public import Papers.arxiv_2102_07699.SharpnessAndCorollaries
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Section 1.3 Scaled Bernoulli Sharpness Family and Joint Non-Vacuity

This module formalizes the scaled Bernoulli sharpness family from Section 1.3 of Michelen and
Sahasrabudhe (`arXiv:2102.07699`, *Discrete Analysis* 2022:13) and proves joint non-vacuity of the
main theorems on the intended domain under standard Lean axioms:

$$X = k \sum_{j=1}^m X_j, \qquad X_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bernoulli}(p),
  \qquad p = (1 + R^k)^{-1}, \qquad \delta = \pi / k, \qquad n = k m.$$

## Main declarations

* `Papers.arxiv_2102_07699.bernoulliBoolMeasure`,
  `Papers.arxiv_2102_07699.bernoulliBoolMeasure_def`,
  `Papers.arxiv_2102_07699.sharpnessMeasure`,
  `Papers.arxiv_2102_07699.sharpnessMeasure_def`,
  `Papers.arxiv_2102_07699.sharpnessCoord`,
  `Papers.arxiv_2102_07699.sharpnessCoord_def`,
  `Papers.arxiv_2102_07699.sharpnessRV`,
  `Papers.arxiv_2102_07699.sharpnessRV_def`, and
  `Papers.arxiv_2102_07699.sharpnessRV_le` — the scaled Bernoulli sharpness random variable on
  the product probability space `Fin m → Bool`.
* `Papers.arxiv_2102_07699.sharpness_prob_zero`,
  `Papers.arxiv_2102_07699.sharpness_prob_top`, and
  `Papers.arxiv_2102_07699.sharpness_pgf_eq_pow` — endpoint probabilities and exact PGF
  factorization $f_X(z) = (p z^k + 1 - p)^m$.
* `Papers.arxiv_2102_07699.sharpness_roots_mem` — exact modulus $\|\zeta\| = R$ and angular
  bound $|\arg(\zeta)| \geq \pi / k$ for all complex roots of $f_X$.
* `Papers.arxiv_2102_07699.sharpness_variance_bounds` — exact variance and two-sided
  $\Theta(\delta^{-1} R^{-\pi/\delta} n)$ bounds.
* `Papers.arxiv_2102_07699.sharpness_max_prob_bounds` — two-sided
  $\Theta(\delta^{-1/2} R^{\pi/(2\delta)} n^{-1/2})$ bounds on $\max_y \mathbb{P}(X = y)$
  when $(n / k) R^{-k} \geq 1$.
* `Papers.arxiv_2102_07699.sharpness_satisfies_main_theorems` — joint non-vacuity witness for
  `thm_Var_lower_bound`, `cor_Gauss_flux`, and `cor_LwO`.

## Source correspondence

Formalizes the sharpness construction and displays in Section 1.3 of Michelen and Sahasrabudhe,
*Anti-concentration of random variables from zero-free regions*, `arXiv:2102.07699`
(*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Real Topology

namespace Papers.arxiv_2102_07699

/-- Bernoulli probability measure on `Bool` assigning mass $p$ to `true` and $1 - p$ to
`false`. -/
def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Unfolding identity for `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (p : ℝ) :
    bernoulliBoolMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := by
  rfl

private lemma isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) where
  measure_univ := by
    simp only [bernoulliBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Product probability measure on `Fin m → Bool` modeling $m$ i.i.d. $\mathrm{Bernoulli}(p)$
trials. -/
def sharpnessMeasure (m : ℕ) (p : ℝ) : Measure (Fin m → Bool) :=
  Measure.pi (fun _ : Fin m ↦ bernoulliBoolMeasure p)

/-- Unfolding identity for `sharpnessMeasure`. -/
theorem sharpnessMeasure_def (m : ℕ) (p : ℝ) :
    sharpnessMeasure m p = Measure.pi (fun _ : Fin m ↦ bernoulliBoolMeasure p) := by
  rfl

/-- The $j$-th Bernoulli indicator $X_j(\omega) \in \{0, 1\}$. -/
def sharpnessCoord {m : ℕ} (j : Fin m) (ω : Fin m → Bool) : ℕ :=
  if ω j then 1 else 0

/-- Unfolding identity for `sharpnessCoord`. -/
theorem sharpnessCoord_def {m : ℕ} (j : Fin m) (ω : Fin m → Bool) :
    sharpnessCoord j ω = if ω j then 1 else 0 := by
  rfl

/-- The scaled Bernoulli sum $X = k \sum_{j=1}^m X_j$ from the sharpness construction. -/
def sharpnessRV (k m : ℕ) (ω : Fin m → Bool) : ℕ :=
  k * ∑ j : Fin m, sharpnessCoord j ω

/-- Unfolding identity for `sharpnessRV`. -/
theorem sharpnessRV_def (k m : ℕ) (ω : Fin m → Bool) :
    sharpnessRV k m ω = k * ∑ j : Fin m, sharpnessCoord j ω := by
  rfl

private lemma bernoulliBoolMeasure_real_true {p : ℝ} (hp0 : 0 ≤ p) :
    (bernoulliBoolMeasure p).real {true} = p := by
  simp [Measure.real, bernoulliBoolMeasure, ENNReal.toReal_ofReal hp0]

private lemma bernoulliBoolMeasure_real_false {p : ℝ} (hp1 : p ≤ 1) :
    (bernoulliBoolMeasure p).real {false} = 1 - p := by
  simp [Measure.real, bernoulliBoolMeasure, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma integral_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂(bernoulliBoolMeasure p) = p * f true + (1 - p) * f false := by
  have hprob := isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul,
    smul_eq_mul, bernoulliBoolMeasure_real_true hp0, bernoulliBoolMeasure_real_false hp1]

private lemma integral_finset_sum_pi {m : ℕ} {μ : Measure (Fin m → Bool)}
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (f : ι → (Fin m → Bool) → ℝ) :
    (∫ ω : Fin m → Bool, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω : Fin m → Bool, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add Integrable.of_finite Integrable.of_finite, ih]

/-- Every realization of `sharpnessRV k m` lies in $\{0, \ldots, k m\}$. -/
theorem sharpnessRV_le (k m : ℕ) (ω : Fin m → Bool) :
    sharpnessRV k m ω ≤ k * m := by
  simp only [sharpnessRV]
  refine Nat.mul_le_mul_left k ?_
  calc ∑ j : Fin m, sharpnessCoord j ω ≤ ∑ _ : Fin m, 1 :=
        Finset.sum_le_sum fun j _ ↦ by simp only [sharpnessCoord]; split_ifs <;> omega
    _ = m := by simp

/-- Endpoint probability $\mathbb{P}(X = 0) = (1 - p)^m$ for `sharpnessRV`. -/
theorem sharpness_prob_zero {k m : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sharpnessMeasure m p).real {ω : Fin m → Bool | sharpnessRV k m ω = 0} = (1 - p) ^ m := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have hset_eq : {ω : Fin m → Bool | sharpnessRV k m ω = 0} =
      Set.pi Set.univ (fun _ : Fin m ↦ ({false} : Set Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, sharpnessRV, Nat.mul_eq_zero, show k ≠ 0 by omega, false_or,
      Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, sharpnessCoord,
      ite_eq_right_iff, one_ne_zero, imp_false, Bool.not_eq_true, Set.mem_univ_pi,
      Set.mem_singleton_iff]
  rw [hset_eq, sharpnessMeasure, Measure.real, MeasureTheory.Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  congr 1; exact bernoulliBoolMeasure_real_false hp1

/-- Endpoint probability $\mathbb{P}(X = k m) = p^m$ for `sharpnessRV`. -/
theorem sharpness_prob_top {k m : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sharpnessMeasure m p).real {ω : Fin m → Bool | sharpnessRV k m ω = k * m} = p ^ m := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have hset_eq : {ω : Fin m → Bool | sharpnessRV k m ω = k * m} =
      Set.pi Set.univ (fun _ : Fin m ↦ ({true} : Set Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, sharpnessRV, Nat.mul_right_inj (show k ≠ 0 by omega),
      Set.mem_univ_pi, Set.mem_singleton_iff]
    constructor
    · intro hsum j; by_contra hfalse
      have hfalse' : ω j = false := Bool.eq_false_iff.mpr hfalse
      have hlt : ∑ i : Fin m, sharpnessCoord i ω < ∑ _ : Fin m, 1 :=
        Finset.sum_lt_sum (fun i _ ↦ by simp only [sharpnessCoord]; split_ifs <;> omega)
          ⟨j, Finset.mem_univ j, by simp [sharpnessCoord, hfalse']⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hlt
      linarith
    · intro hall; simp [sharpnessCoord, hall]
  rw [hset_eq, sharpnessMeasure, Measure.real, MeasureTheory.Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  congr 1; exact bernoulliBoolMeasure_real_true hp0

/-- Exact probability generating polynomial factorization $f_X(z) = (p z^k + (1 - p))^m$ for the
scaled Bernoulli sharpness random variable. -/
theorem sharpness_pgf_eq_pow (k m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℂ) :
    Polynomial.eval z
        ((pgfPoly (sharpnessRV k m) (sharpnessMeasure m p) (k * m)).map (algebraMap ℝ ℂ)) =
      ((p : ℂ) * z ^ k + (1 - (p : ℂ))) ^ m := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have : IsProbabilityMeasure (sharpnessMeasure m p) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  set Q : ℝ[X] := (Polynomial.C p * Polynomial.X ^ k + Polynomial.C (1 - p)) ^ m
  have heval_real : ∀ t : ℝ,
      Polynomial.eval t (pgfPoly (sharpnessRV k m) (sharpnessMeasure m p) (k * m)) =
        Polynomial.eval t Q := fun t ↦ by
    rw [eval_pgfPoly_real_eq_pgf Measurable.of_discrete
      (Filter.Eventually.of_forall (sharpnessRV_le k m)) t, TauCeti.Probability.pgf_def]
    have hprod_fn : (fun ω : Fin m → Bool ↦ t ^ sharpnessRV k m ω) =
        fun ω : Fin m → Bool ↦ ∏ j : Fin m, t ^ (k * if ω j then 1 else 0) := by
      ext ω; simp only [sharpnessRV, sharpnessCoord, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    rw [hprod_fn, sharpnessMeasure, MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : Fin m) (b : Bool) ↦ t ^ (k * if b then 1 else 0))]
    simp only [integral_bernoulliBoolMeasure hp0 hp1, ↓reduceIte, Bool.false_eq_true, mul_one,
      mul_zero, pow_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Q,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  rw [Polynomial.funext heval_real]; simp [Q]

private lemma inv_one_add_pow_nonneg_le_one {R : ℝ} (hR1 : 1 ≤ R) (k : ℕ) :
    0 ≤ (1 + R ^ k)⁻¹ ∧ (1 + R ^ k)⁻¹ ≤ 1 := by
  have hRk : 1 ≤ R ^ k := one_le_pow₀ hR1
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

/-- All roots $\zeta$ of $f_X(z) = (p z^k + (1 - p))^m$ with $p = (1 + R^k)^{-1}$, $R \geq 1$,
$k \geq 3$, and $m \geq 1$ satisfy $|\arg(\zeta)| \geq \pi / k$ and $\|\zeta\| = R$. -/
theorem sharpness_roots_mem {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) {R : ℝ} (hR1 : 1 ≤ R) :
    let p : ℝ := (1 + R ^ k)⁻¹
    ∀ (ζ : ℂ),
      Polynomial.eval ζ
          ((pgfPoly (sharpnessRV k m) (sharpnessMeasure m p) (k * m)).map
            (algebraMap ℝ ℂ)) = 0 →
        Real.pi / (k : ℝ) ≤ |Complex.arg ζ| ∧ ‖ζ‖ = R := by
  intro p ζ hζ
  obtain ⟨hp0, hp1⟩ := inv_one_add_pow_nonneg_le_one hR1 k
  rw [sharpness_pgf_eq_pow k m hp0 hp1 ζ] at hζ
  have hlin : (p : ℂ) * ζ ^ k + (1 - (p : ℂ)) = 0 :=
    (pow_eq_zero_iff (show m ≠ 0 by omega)).mp hζ
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have h1pR_pos : 0 < 1 + R ^ k := by positivity
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr h1pR_pos).ne'
  have h1mp : 1 - p = R ^ k * p := by simp only [p]; field_simp [h1pR_pos.ne']; ring
  have hζ_pow : ζ ^ k = -((R ^ k : ℝ) : ℂ) := by
    have h1 : (p : ℂ) * ζ ^ k = -(1 - (p : ℂ)) := eq_neg_of_add_eq_zero_left hlin
    rw [show (1 - (p : ℂ)) = ((R ^ k : ℝ) : ℂ) * (p : ℂ) by exact_mod_cast h1mp] at h1
    exact mul_left_cancel₀ hp_ne (by linear_combination h1)
  have hnorm_eq : ‖ζ‖ = R := by
    have hnorm_pow : ‖ζ‖ ^ k = R ^ k := by
      rw [← norm_pow, hζ_pow, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hR_pos.le _)]
    exact (pow_left_inj₀ (norm_nonneg ζ) hR_pos.le (by omega)).mp hnorm_pow
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_eq]; exact hR_pos.ne')
  refine ⟨?_, hnorm_eq⟩
  by_contra hlt_arg
  push Not at hlt_arg
  have hpolar : ∀ j : ℕ, ∃ r : ℝ, 0 < r ∧
      ζ ^ j = (r : ℂ) * Complex.exp (Complex.I * (((j : ℝ) * Complex.arg ζ : ℝ) : ℂ)) := by
    intro j; induction j with
    | zero => refine ⟨1, zero_lt_one, by simp⟩
    | succ j ih =>
        obtain ⟨r, hr_pos, hr_eq⟩ := ih
        refine ⟨r * ‖ζ‖, mul_pos hr_pos (norm_pos_iff.mpr hζ_ne), ?_⟩
        have hζ_polar : (‖ζ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ := by
          simpa [mul_comm] using Complex.norm_mul_exp_arg_mul_I ζ
        calc ζ ^ (j + 1) = ζ ^ j * ζ := pow_succ ζ j
          _ = ((r : ℂ) * Complex.exp (Complex.I * (((j : ℝ) * Complex.arg ζ : ℝ) : ℂ))) *
                ((‖ζ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ))) := by
              rw [hr_eq, hζ_polar]
          _ = ((r * ‖ζ‖ : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((((j + 1 : ℕ) : ℝ) * Complex.arg ζ : ℝ) : ℂ)) := by
              simp only [Complex.ofReal_mul, Nat.cast_succ, add_mul, one_mul,
                Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  obtain ⟨rk, hrk_pos, hrk_eq⟩ := hpolar k
  have him_zero : (ζ ^ k).im = 0 := by rw [hζ_pow, Complex.neg_im, Complex.ofReal_im, neg_zero]
  rw [hrk_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    show Complex.I * (((k : ℝ) * Complex.arg ζ : ℝ) : ℂ) =
      (((k : ℝ) * Complex.arg ζ : ℝ) : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I_im] at him_zero
  have hsin_zero := (mul_eq_zero.mp him_zero).resolve_left hrk_pos.ne'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_lt_pi : |(k : ℝ) * Complex.arg ζ| < Real.pi := by
    rw [abs_mul, abs_of_pos hk_pos]
    calc (k : ℝ) * |Complex.arg ζ| < (k : ℝ) * (Real.pi / (k : ℝ)) :=
          mul_lt_mul_of_pos_left hlt_arg hk_pos
      _ = Real.pi := mul_div_cancel₀ _ hk_pos.ne'
  have hprod_zero : (k : ℝ) * Complex.arg ζ = 0 := by
    rcases lt_trichotomy ((k : ℝ) * Complex.arg ζ) 0 with hneg | hzero | hpos
    · have hsin_pos : 0 < Real.sin (-((k : ℝ) * Complex.arg ζ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_lt.mp hprod_lt_pi])
      rw [Real.sin_neg] at hsin_pos; linarith
    · exact hzero
    · have hsin_pos : 0 < Real.sin ((k : ℝ) * Complex.arg ζ) :=
        Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp hprod_lt_pi).2
      linarith
  have hre_pos : 0 < (ζ ^ k).re := by rw [hrk_eq, hprod_zero]; simpa using hrk_pos
  have hre_neg : (ζ ^ k).re < 0 := by
    rw [hζ_pow, Complex.neg_re, Complex.ofReal_re]; linarith [pow_pos hR_pos k]
  linarith

/-- Exact variance and two-sided $\Theta(\delta^{-1} R^{-\pi/\delta} n)$ bounds for the scaled
Bernoulli sharpness random variable $X = k \sum_{j=1}^m X_j$ with $p = (1 + R^k)^{-1}$,
$\delta = \pi / k$, and $n = k m$. -/
theorem sharpness_variance_bounds {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) {R : ℝ} (hR1 : 1 ≤ R) :
    let p : ℝ := (1 + R ^ k)⁻¹
    let δ : ℝ := Real.pi / (k : ℝ)
    let n : ℕ := k * m
    ProbabilityTheory.variance (fun ω : Fin m → Bool ↦ (sharpnessRV k m ω : ℝ))
        (sharpnessMeasure m p) = (k : ℝ) ^ 2 * (m : ℝ) * (p * (1 - p)) ∧
    (Real.pi / 4) * δ⁻¹ * R ^ (-(Real.pi / δ)) * (n : ℝ) ≤
      ProbabilityTheory.variance (fun ω : Fin m → Bool ↦ (sharpnessRV k m ω : ℝ))
        (sharpnessMeasure m p) ∧
    ProbabilityTheory.variance (fun ω : Fin m → Bool ↦ (sharpnessRV k m ω : ℝ))
        (sharpnessMeasure m p) ≤
      Real.pi * δ⁻¹ * R ^ (-(Real.pi / δ)) * (n : ℝ) := by
  intro p δ n
  obtain ⟨hp0, hp1⟩ := inv_one_add_pow_nonneg_le_one hR1 k
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have : IsProbabilityMeasure (sharpnessMeasure m p) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  set μ : Measure (Fin m → Bool) := sharpnessMeasure m p
  set Y : (Fin m → Bool) → ℝ := fun ω ↦ (sharpnessRV k m ω : ℝ)
  have hY_mem : MeasureTheory.MemLp Y 2 μ :=
    MeasureTheory.MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable ((k * m : ℕ) : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (sharpnessRV_le k m ω))
  have hmean_coord : ∀ j : Fin m,
      (∫ ω : Fin m → Bool, (sharpnessCoord j ω : ℝ) ∂μ) = p := fun j ↦ by
    have hprod_id : (fun ω : Fin m → Bool ↦ (sharpnessCoord j ω : ℝ)) = fun ω : Fin m → Bool ↦
        ∏ i : Fin m, if i = j then (if ω i then (1 : ℝ) else 0) else 1 := by
      ext ω; rw [Finset.prod_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte, sharpnessCoord]
      split_ifs <;> simp
    rw [hprod_id, show μ = Measure.pi (fun _ : Fin m ↦ bernoulliBoolMeasure p) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod
        (fun (i : Fin m) (b : Bool) ↦ if i = j then (if b then (1 : ℝ) else 0) else 1)]
    have hfactor : ∀ i : Fin m,
        (∫ b : Bool, (if i = j then (if b then (1 : ℝ) else 0) else 1)
          ∂(bernoulliBoolMeasure p)) = if i = j then p else 1 := fun i ↦ by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; rw [integral_bernoulliBoolMeasure hp0 hp1]
        simp only [↓reduceIte, Bool.false_eq_true]; ring
      · simp only [hij, ↓reduceIte, MeasureTheory.integral_const, smul_eq_mul, mul_one,
          Measure.real, measure_univ, ENNReal.toReal_one]
    simp [hfactor]
  have hmean_Y : (∫ ω : Fin m → Bool, Y ω ∂μ) = (k : ℝ) * (m : ℝ) * p := by
    have hY_sum : Y = fun ω : Fin m → Bool ↦ ∑ j : Fin m, (k : ℝ) * (sharpnessCoord j ω : ℝ) := by
      ext ω; simp [Y, sharpnessRV, Finset.mul_sum]
    rw [hY_sum, integral_finset_sum_pi Finset.univ]
    simp only [MeasureTheory.integral_const_mul, hmean_coord, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsecond_coord : ∀ (i j : Fin m),
      (∫ ω : Fin m → Bool, (sharpnessCoord i ω : ℝ) * (sharpnessCoord j ω : ℝ) ∂μ) =
        if i = j then p else p ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hsq_id : (fun ω : Fin m → Bool ↦
          (sharpnessCoord i ω : ℝ) * (sharpnessCoord i ω : ℝ)) =
            fun ω : Fin m → Bool ↦ (sharpnessCoord i ω : ℝ) := by
        ext ω; simp only [sharpnessCoord]; split_ifs <;> norm_num
      rw [hsq_id, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hmean_coord i]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
      have hprod_id : (fun ω : Fin m → Bool ↦
          (sharpnessCoord i ω : ℝ) * (sharpnessCoord j ω : ℝ)) = fun ω : Fin m → Bool ↦
            ∏ l : Fin m, if l = i ∨ l = j then (if ω l then (1 : ℝ) else 0) else 1 := by
        ext ω
        calc (sharpnessCoord i ω : ℝ) * (sharpnessCoord j ω : ℝ)
            = ∏ l ∈ ({i, j} : Finset (Fin m)), (sharpnessCoord l ω : ℝ) := by
                rw [Finset.prod_pair hij]
          _ = ∏ l ∈ Finset.univ, if l ∈ ({i, j} : Finset (Fin m))
                then (sharpnessCoord l ω : ℝ) else 1 := by
              rw [← Finset.prod_subset (Finset.subset_univ _)
                (fun l _ hl ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (hl h)))]
              exact Finset.prod_congr rfl fun l hl ↦
                (ite_eq_left_iff.mpr (fun h ↦ False.elim (h hl))).symm
          _ = ∏ l : Fin m, if l = i ∨ l = j then (if ω l then (1 : ℝ) else 0) else 1 := by
              refine Finset.prod_congr rfl fun l _ ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, sharpnessCoord]
              split_ifs <;> simp
      rw [hprod_id, show μ = Measure.pi (fun _ : Fin m ↦ bernoulliBoolMeasure p) from rfl,
        MeasureTheory.integral_fintype_prod_eq_prod (fun (l : Fin m) (b : Bool) ↦
          if l = i ∨ l = j then (if b then (1 : ℝ) else 0) else 1)]
      have hfactor : ∀ l : Fin m,
          (∫ b : Bool, (if l = i ∨ l = j then (if b then (1 : ℝ) else 0) else 1)
            ∂(bernoulliBoolMeasure p)) = if l = i ∨ l = j then p else 1 := fun l ↦ by
        by_cases hmem : l = i ∨ l = j
        · simp only [hmem, ↓reduceIte]; rw [integral_bernoulliBoolMeasure hp0 hp1]
          simp only [↓reduceIte, Bool.false_eq_true]; ring
        · simp only [hmem, ↓reduceIte, MeasureTheory.integral_const, smul_eq_mul, mul_one,
            Measure.real, measure_univ, ENNReal.toReal_one]
      simp only [hfactor]
      have hpair : (∏ l : Fin m, if l = i ∨ l = j then p else 1) =
          ∏ _l ∈ ({i, j} : Finset (Fin m)), p := by
        rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin m)))
          (fun l _ hl ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim
            (hl (by simpa [Finset.mem_insert, Finset.mem_singleton] using h))))]
        exact Finset.prod_congr rfl fun l hl ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim
          (h (by simpa [Finset.mem_insert, Finset.mem_singleton] using hl)))
      rw [hpair, Finset.prod_pair hij, sq]
  have hsecond_Y : (∫ ω : Fin m → Bool, Y ω ^ 2 ∂μ) =
      (k : ℝ) ^ 2 * ((m : ℝ) * p + (m : ℝ) * ((m : ℝ) - 1) * p ^ 2) := by
    have hY_sq_sum : (fun ω : Fin m → Bool ↦ Y ω ^ 2) = fun ω : Fin m → Bool ↦
        ∑ i : Fin m, ∑ j : Fin m,
          (k : ℝ) ^ 2 * ((sharpnessCoord i ω : ℝ) * (sharpnessCoord j ω : ℝ)) := by
      ext ω
      simp only [Y, sharpnessRV, Nat.cast_mul, Nat.cast_sum, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hY_sq_sum, integral_finset_sum_pi Finset.univ]
    have hinner : ∀ i : Fin m, (∫ ω : Fin m → Bool, ∑ j : Fin m,
        (k : ℝ) ^ 2 * ((sharpnessCoord i ω : ℝ) * (sharpnessCoord j ω : ℝ)) ∂μ) =
          (k : ℝ) ^ 2 * (p + ((m : ℝ) - 1) * p ^ 2) := fun i ↦ by
      rw [integral_finset_sum_pi Finset.univ]
      simp only [MeasureTheory.integral_const_mul, hsecond_coord, ← Finset.mul_sum]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ if i = j then p else p ^ 2)
        (Finset.mem_univ i), ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      have herase : (∑ j ∈ Finset.univ.erase i, if i = j then p else p ^ 2) =
          ∑ _ ∈ Finset.univ.erase i, p ^ 2 := Finset.sum_congr rfl fun j hj ↦
        ite_eq_right_iff.mpr (fun h ↦ False.elim (Ne.symm (Finset.ne_of_mem_erase hj) h))
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hvar_eq : ProbabilityTheory.variance Y μ = (k : ℝ) ^ 2 * (m : ℝ) * (p * (1 - p)) := by
    rw [ProbabilityTheory.variance_eq_sub hY_mem]; simp only [Pi.pow_apply]
    rw [hsecond_Y, hmean_Y]; ring
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRk_ge_one : 1 ≤ R ^ k := one_le_pow₀ hR1
  have h1pR_pos : 0 < 1 + R ^ k := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_over_δ : Real.pi / δ = (k : ℝ) := by
    simp only [δ]; field_simp [Real.pi_pos.ne', hk_pos.ne']
  have hR_pow_inv : R ^ (-(Real.pi / δ)) = (R ^ k)⁻¹ := by
    rw [hpi_over_δ, ← Real.rpow_natCast R k, Real.rpow_neg hR_pos.le]
  have hp_prod_eq : p * (1 - p) = R ^ k / (1 + R ^ k) ^ 2 := by
    simp only [p]; field_simp [h1pR_pos.ne']; ring
  have hRk_ne : R ^ k ≠ 0 := by positivity
  have hp_prod_lo : (1 / 4 : ℝ) * (R ^ k)⁻¹ ≤ p * (1 - p) := by
    rw [hp_prod_eq, div_eq_mul_inv]
    calc (1 / 4 : ℝ) * (R ^ k)⁻¹ = R ^ k * ((2 * R ^ k) ^ 2)⁻¹ := by field_simp [hRk_ne]; ring
      _ ≤ R ^ k * ((1 + R ^ k) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2))
          (by positivity)
  have hp_prod_hi : p * (1 - p) ≤ (R ^ k)⁻¹ := by
    rw [hp_prod_eq, div_eq_mul_inv]
    calc R ^ k * ((1 + R ^ k) ^ 2)⁻¹ ≤ R ^ k * ((R ^ k) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2))
          (by positivity)
      _ = (R ^ k)⁻¹ := by field_simp [hRk_ne]
  have hpref_eq :
      Real.pi * δ⁻¹ * R ^ (-(Real.pi / δ)) * (n : ℝ) = (k : ℝ) ^ 2 * (m : ℝ) * (R ^ k)⁻¹ := by
    rw [show δ⁻¹ = (k : ℝ) / Real.pi by simp only [δ, inv_div], hR_pow_inv]
    simp only [n, Nat.cast_mul]; field_simp [Real.pi_pos.ne']
  refine ⟨hvar_eq, ?_, ?_⟩
  · calc (Real.pi / 4) * δ⁻¹ * R ^ (-(Real.pi / δ)) * (n : ℝ)
        = (1 / 4 : ℝ) * (Real.pi * δ⁻¹ * R ^ (-(Real.pi / δ)) * (n : ℝ)) := by ring
      _ = (k : ℝ) ^ 2 * (m : ℝ) * ((1 / 4 : ℝ) * (R ^ k)⁻¹) := by rw [hpref_eq]; ring
      _ ≤ ProbabilityTheory.variance Y μ := by
          rw [hvar_eq]; exact mul_le_mul_of_nonneg_left hp_prod_lo (by positivity)
  · calc ProbabilityTheory.variance Y μ = (k : ℝ) ^ 2 * (m : ℝ) * (p * (1 - p)) := hvar_eq
      _ ≤ (k : ℝ) ^ 2 * (m : ℝ) * (R ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_left hp_prod_hi (by positivity)
      _ = Real.pi * δ⁻¹ * R ^ (-(Real.pi / δ)) * (n : ℝ) := hpref_eq.symm

private def binomProb (m : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  (Nat.choose m r : ℝ) * p ^ r * (1 - p) ^ (m - r)

private lemma binomProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m r : ℕ) :
    0 ≤ binomProb m p r :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma sum_binomProb (m : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (m + 1), binomProb m p r = 1 := by
  have hbin := add_pow p (1 - p) m
  rw [add_sub_cancel, one_pow] at hbin
  calc ∑ r ∈ Finset.range (m + 1), binomProb m p r
      = ∑ r ∈ Finset.range (m + 1), p ^ r * (1 - p) ^ (m - r) * (Nat.choose m r : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ by dsimp only [binomProb]; ring
    _ = 1 := hbin.symm

private lemma succ_mul_binomProb {m r : ℕ} (hr : r < m) (p : ℝ) :
    ((r : ℝ) + 1) * (1 - p) * binomProb m p (r + 1) =
      ((m : ℝ) - (r : ℝ)) * p * binomProb m p r := by
  have hchoose_real : (Nat.choose m (r + 1) : ℝ) * ((r : ℝ) + 1) =
      (Nat.choose m r : ℝ) * ((m : ℝ) - (r : ℝ)) := by
    have hr_le : r ≤ m := hr.le
    exact_mod_cast Nat.choose_succ_right_eq m r
  have hexp : m - r = (m - (r + 1)) + 1 := by omega
  dsimp only [binomProb]
  rw [pow_succ p r, hexp, pow_succ (1 - p) (m - (r + 1))]
  calc ((r : ℝ) + 1) * (1 - p) * ((Nat.choose m (r + 1) : ℝ) * (p ^ r * p) *
        (1 - p) ^ (m - (r + 1)))
      = ((Nat.choose m (r + 1) : ℝ) * ((r : ℝ) + 1)) * p ^ r * p *
          ((1 - p) ^ (m - (r + 1)) * (1 - p)) := by ring
    _ = ((Nat.choose m r : ℝ) * ((m : ℝ) - (r : ℝ))) * p ^ r * p *
          ((1 - p) ^ (m - (r + 1)) * (1 - p)) := by rw [hchoose_real]
    _ = ((m : ℝ) - (r : ℝ)) * p *
          ((Nat.choose m r : ℝ) * p ^ r * ((1 - p) ^ (m - (r + 1)) * (1 - p))) := by ring

private lemma sharpnessMeasure_sum_eq_binomProb {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ℕ) :
    (sharpnessMeasure m p).real {ω : Fin m → Bool | ∑ j : Fin m, sharpnessCoord j ω = r} =
      binomProb m p r := by
  classical
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have : IsProbabilityMeasure (sharpnessMeasure m p) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let supp : (Fin m → Bool) → Finset (Fin m) := fun ω ↦ Finset.univ.filter fun j ↦ ω j = true
  have hsum_eq : ∀ ω : Fin m → Bool, ∑ j : Fin m, sharpnessCoord j ω = (supp ω).card := fun ω ↦ by
    simp only [sharpnessCoord, supp, Finset.sum_boole]
    exact congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun j _ ↦ by
      cases ω j <;> simp))
  let A : Finset (Fin m → Bool) := Finset.univ.filter fun ω ↦ (supp ω).card = r
  have hset_eq : {ω : Fin m → Bool | ∑ j : Fin m, sharpnessCoord j ω = r} = (A : Set _) := by
    ext ω; simp [A, hsum_eq ω]
  have hsingle : ∀ ω ∈ A,
      (sharpnessMeasure m p).real ({ω} : Set (Fin m → Bool)) = p ^ r * (1 - p) ^ (m - r) :=
    fun ω hω ↦ by
      have hcard : (supp ω).card = r := (Finset.mem_filter.mp hω).2
      have hpi : ({ω} : Set (Fin m → Bool)) = Set.pi Set.univ fun j ↦ ({ω j} : Set Bool) := by
        ext η; simp [funext_iff]
      rw [hpi, sharpnessMeasure, Measure.real, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
      have hfac : ∀ j : Fin m, ((bernoulliBoolMeasure p) {ω j}).toReal =
          if ω j = true then p else 1 - p := fun j ↦ by
        cases h : ω j
        · exact bernoulliBoolMeasure_real_false hp1
        · exact bernoulliBoolMeasure_real_true hp0
      simp_rw [hfac, Finset.prod_ite, Finset.prod_const]
      have hneg_card : (Finset.univ.filter fun j : Fin m ↦ ¬ ω j = true).card = m - r := by
        have hcomp : (Finset.univ.filter fun j : Fin m ↦ ¬ ω j = true) = Finset.univ \ supp ω := by
          ext j; simp [supp]
        rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hcard]
      rw [show (Finset.univ.filter fun j : Fin m ↦ ω j = true) = supp ω from rfl, hcard, hneg_card]
  have hmeas_sum : (sharpnessMeasure m p).real (A : Set (Fin m → Bool)) =
      ∑ ω ∈ A, (sharpnessMeasure m p).real ({ω} : Set (Fin m → Bool)) := by
    have hunion : (A : Set (Fin m → Bool)) = ⋃ ω ∈ A, ({ω} : Set (Fin m → Bool)) := by
      ext ω; simp
    rw [hunion, Measure.real, MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x),
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _)]
    rfl
  have hcard_eq : A.card = Nat.choose m r := by
    have hbij : A.card = (Finset.powersetCard r (Finset.univ : Finset (Fin m))).card := by
      refine Finset.card_bij (fun ω _ ↦ supp ω) ?_ ?_ ?_
      · intro ω hω
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩
      · intro ω₁ _ ω₂ _ hsup
        ext j
        have hiff : j ∈ supp ω₁ ↔ j ∈ supp ω₂ := by rw [hsup]
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all
      · intro s hs
        obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
        refine ⟨fun j ↦ decide (j ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · suffices supp (fun j ↦ decide (j ∈ s)) = s by rw [this, hcard]
          ext j; simp [supp]
        · ext j; simp [supp]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hset_eq, hmeas_sum, Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul,
    hcard_eq]
  dsimp only [binomProb]; ring

private lemma binomProb_le_mode {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    {r : ℕ} (hr : r ≤ m) :
    let r₀ := Nat.floor (((m : ℝ) + 1) * p)
    binomProb m p r ≤ binomProb m p r₀ := by
  intro r₀
  have hp1 : p ≤ 1 := by linarith
  have hr₀_le_real : (r₀ : ℝ) ≤ ((m : ℝ) + 1) * p := Nat.floor_le (by positivity)
  have hlt_floor : ((m : ℝ) + 1) * p < (r₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr₀_le_m : r₀ ≤ m := by
    have : ((m : ℝ) + 1) * p ≤ (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    exact_mod_cast (by linarith : (r₀ : ℝ) ≤ (m : ℝ))
  have hmono_left : ∀ j : ℕ, j ≤ r₀ → binomProb m p j ≤ binomProb m p r₀ := by
    intro j hj
    suffices ∀ d : ℕ, d ≤ r₀ → binomProb m p (r₀ - d) ≤ binomProb m p r₀ by
      simpa [Nat.sub_sub_self hj] using this (r₀ - j) (Nat.sub_le r₀ j)
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hd
        have hk_lt : r₀ - (d + 1) < r₀ := by omega
        have hk_m : r₀ - (d + 1) < m := lt_of_lt_of_le hk_lt hr₀_le_m
        have hid := succ_mul_binomProb hk_m p
        have hk1_le : ((r₀ - (d + 1) : ℕ) : ℝ) + 1 ≤ (r₀ : ℝ) := by exact_mod_cast hk_lt
        have hmul_le : (((r₀ - (d + 1) : ℕ) : ℝ) + 1) * (1 - p) ≤
            ((m : ℝ) - ((r₀ - (d + 1) : ℕ) : ℝ)) * p := by
          nlinarith [hk1_le.trans hr₀_le_real]
        have hpos_den : 0 < (((r₀ - (d + 1) : ℕ) : ℝ) + 1) * (1 - p) := by
          have : 0 < 1 - p := by linarith
          positivity
        have hstep : binomProb m p (r₀ - (d + 1)) ≤ binomProb m p ((r₀ - (d + 1)) + 1) := by
          have hmul :
              (((r₀ - (d + 1) : ℕ) : ℝ) + 1) * (1 - p) * binomProb m p (r₀ - (d + 1)) ≤
              (((r₀ - (d + 1) : ℕ) : ℝ) + 1) * (1 - p) *
                binomProb m p ((r₀ - (d + 1)) + 1) := by
            rw [hid]
            exact mul_le_mul_of_nonneg_right hmul_le (binomProb_nonneg hp0.le hp1 m _)
          exact le_of_mul_le_mul_left hmul hpos_den
        rw [show (r₀ - (d + 1)) + 1 = r₀ - d by omega] at hstep
        exact hstep.trans (ih (by omega))
  have hmono_right : ∀ j : ℕ, r₀ ≤ j → j ≤ m → binomProb m p j ≤ binomProb m p r₀ := by
    intro j hj hj_m
    suffices ∀ d : ℕ, r₀ + d ≤ m → binomProb m p (r₀ + d) ≤ binomProb m p r₀ by
      simpa [Nat.add_sub_cancel' hj] using this (j - r₀) (by omega)
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hd
        have hk_m : r₀ + d < m := by omega
        have hid := succ_mul_binomProb hk_m p
        have hcmp : (r₀ : ℝ) + 1 ≤ ((r₀ + d : ℕ) : ℝ) + 1 := by
          have : (r₀ : ℝ) ≤ ((r₀ + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right r₀ d
          linarith
        have hmul_le : ((m : ℝ) - ((r₀ + d : ℕ) : ℝ)) * p ≤
            (((r₀ + d : ℕ) : ℝ) + 1) * (1 - p) := by
          nlinarith [hlt_floor.le.trans hcmp]
        have hpos_den : 0 < (((r₀ + d : ℕ) : ℝ) + 1) * (1 - p) := by
          have : 0 < 1 - p := by linarith
          positivity
        have hstep : binomProb m p (r₀ + d + 1) ≤ binomProb m p (r₀ + d) := by
          have hmul :
              (((r₀ + d : ℕ) : ℝ) + 1) * (1 - p) * binomProb m p (r₀ + d + 1) ≤
              (((r₀ + d : ℕ) : ℝ) + 1) * (1 - p) * binomProb m p (r₀ + d) := by
            rw [hid]
            exact mul_le_mul_of_nonneg_right hmul_le (binomProb_nonneg hp0.le hp1 m _)
          exact le_of_mul_le_mul_left hmul hpos_den
        rw [show r₀ + (d + 1) = r₀ + d + 1 by omega]
        exact hstep.trans (ih (by omega))
  rcases le_or_gt r r₀ with hle | hgt
  · exact hmono_left r hle
  · exact hmono_right r hgt.le hr

private lemma sharpness_scale_eq {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) {R : ℝ} (hR1 : 1 ≤ R) :
    let δ : ℝ := Real.pi / (k : ℝ)
    let n : ℕ := k * m
    δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt Real.pi)⁻¹ * Real.sqrt (R ^ k / (m : ℝ)) := by
  intro δ n
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRk_pos : 0 < R ^ k := pow_pos hR_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hk_pos
  have hδ_neg : δ ^ (-(1 / 2 : ℝ)) = Real.sqrt (k : ℝ) / Real.sqrt Real.pi := by
    rw [Real.rpow_neg hδ_pos.le, ← Real.sqrt_eq_rpow,
      show δ = Real.pi / (k : ℝ) from rfl, Real.sqrt_div Real.pi_pos.le, inv_div]
  have hR_half : R ^ (Real.pi / (2 * δ)) = Real.sqrt (R ^ k) := by
    have harg : Real.pi / (2 * δ) = (k : ℝ) * (1 / 2 : ℝ) := by
      simp only [δ]; field_simp [Real.pi_pos.ne', hk_pos.ne']
    rw [harg, Real.rpow_mul hR_pos.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hn_neg : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ))⁻¹ := by
    simp only [n, Nat.cast_mul]
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hk_pos.le]
  rw [hδ_neg, hR_half, hn_neg, Real.sqrt_div hRk_pos.le]
  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  field_simp [hsk, hsp, hsm]

private lemma sharpness_max_prob_lower {k m : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR1 : 1 ≤ R)
    (hmR : R ^ k ≤ (m : ℝ)) :
    let p : ℝ := (1 + R ^ k)⁻¹
    ∃ y : ℝ,
      (1 / 8 : ℝ) * Real.sqrt (R ^ k / (m : ℝ)) ≤
        (sharpnessMeasure m p).real {ω : Fin m → Bool | (sharpnessRV k m ω : ℝ) = y} := by
  intro p
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRk_ge_one : 1 ≤ R ^ k := one_le_pow₀ hR1
  have hRk_pos : 0 < R ^ k := by positivity
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hRk_pos hmR
  have hm : 1 ≤ m := Nat.one_le_cast.mp (hRk_ge_one.trans hmR)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hp0, hp1⟩ := inv_one_add_pow_nonneg_le_one hR1 k
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have : IsProbabilityMeasure (sharpnessMeasure m p) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  set μ : Measure (Fin m → Bool) := sharpnessMeasure m p
  set Y : (Fin m → Bool) → ℝ := fun ω ↦ (sharpnessRV k m ω : ℝ)
  set V₀ : ℝ := (m : ℝ) * (p * (1 - p))
  have hV_bounds := sharpness_variance_bounds hk hm hR1
  have hvar_eq : ProbabilityTheory.variance Y μ = (k : ℝ) ^ 2 * V₀ := by
    simpa only [V₀, mul_assoc] using hV_bounds.1
  have h1pR_ne : (1 + R ^ k) ≠ 0 := by linarith
  have hp_prod_eq : p * (1 - p) = R ^ k / (1 + R ^ k) ^ 2 := by
    simp only [p]; field_simp [h1pR_ne]; ring
  have hp_prod_lo : (1 / 4 : ℝ) * (R ^ k)⁻¹ ≤ p * (1 - p) := by
    rw [hp_prod_eq, div_eq_mul_inv]
    calc (1 / 4 : ℝ) * (R ^ k)⁻¹ = R ^ k * ((2 * R ^ k) ^ 2)⁻¹ := by
          field_simp [hRk_pos.ne']; ring
      _ ≤ R ^ k * ((1 + R ^ k) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2))
          hRk_pos.le
  have hp_prod_hi : p * (1 - p) ≤ (R ^ k)⁻¹ := by
    rw [hp_prod_eq, div_eq_mul_inv]
    calc R ^ k * ((1 + R ^ k) ^ 2)⁻¹ ≤ R ^ k * ((R ^ k) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2))
          hRk_pos.le
      _ = (R ^ k)⁻¹ := by field_simp [hRk_pos.ne']
  have hV₀_lo : (m : ℝ) / (4 * R ^ k) ≤ V₀ := by
    dsimp only [V₀]; rw [div_eq_mul_inv, mul_inv]
    have hmul := mul_le_mul_of_nonneg_left hp_prod_lo hm_pos_real.le
    linarith
  have hV₀_quarter : (1 / 4 : ℝ) ≤ V₀ := by
    have : (1 / 4 : ℝ) ≤ (m : ℝ) / (4 * R ^ k) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact this.trans hV₀_lo
  have hV₀_hi : V₀ ≤ (m : ℝ) / R ^ k := by
    dsimp only [V₀]; rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hp_prod_hi hm_pos_real.le
  set mean : ℝ := ∫ ω : Fin m → Bool, Y ω ∂μ
  set V : ℝ := ProbabilityTheory.variance Y μ
  have hV_pos : 0 < V := by rw [hvar_eq]; positivity
  have hsqrtV_eq : Real.sqrt V = (k : ℝ) * Real.sqrt V₀ := by
    rw [show V = (k : ℝ) ^ 2 * V₀ from hvar_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hk_pos.le]
  have hY_mem : MeasureTheory.MemLp Y 2 μ :=
    MeasureTheory.MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable ((k * m : ℕ) : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (sharpnessRV_le k m ω))
  have hint_sq : (∫ ω : Fin m → Bool, (Y ω - mean) ^ 2 ∂μ) = V := by
    simpa only [V, mean] using
      (ProbabilityTheory.variance_eq_integral hY_mem.aestronglyMeasurable.aemeasurable).symm
  let S_bad : Set (Fin m → Bool) := {ω : Fin m → Bool | 2 * Real.sqrt V < |Y ω - mean|}
  have hS_bad_meas : MeasurableSet S_bad := MeasurableSet.of_discrete
  have hbad_le : μ.real S_bad ≤ 1 / 4 := by
    have h4V_pos : 0 < 4 * V := by positivity
    have hmul_le : (4 * V) * μ.real S_bad ≤ V := calc
      (4 * V) * μ.real S_bad = ∫ _ in S_bad, 4 * V ∂μ := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in S_bad, (Y ω - mean) ^ 2 ∂μ :=
          MeasureTheory.setIntegral_mono_on Integrable.of_finite Integrable.of_finite hS_bad_meas
            fun ω hω ↦ by
              have hgt : 2 * Real.sqrt V < |Y ω - mean| := hω
              have hsq : (2 * Real.sqrt V) ^ 2 ≤ (Y ω - mean) ^ 2 := by
                nlinarith [sq_abs (Y ω - mean), Real.sqrt_nonneg V]
              linarith [show (2 * Real.sqrt V) ^ 2 = 4 * V by
                rw [mul_pow, Real.sq_sqrt hV_pos.le]; ring]
      _ ≤ ∫ ω : Fin m → Bool, (Y ω - mean) ^ 2 ∂μ :=
          MeasureTheory.setIntegral_le_integral Integrable.of_finite
            (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
      _ = V := hint_sq
    exact le_of_mul_le_mul_left (by linarith : (4 * V) * μ.real S_bad ≤ (4 * V) * (1 / 4)) h4V_pos
  let A : Finset ℕ := (Finset.range (m + 1)).filter fun r ↦
    |((k * r : ℕ) : ℝ) - mean| ≤ 2 * Real.sqrt V
  have hgood_cover : S_badᶜ ⊆ ⋃ r ∈ A, {ω : Fin m → Bool | sharpnessRV k m ω = k * r} := by
    intro ω hω
    simp only [Set.mem_compl_iff, S_bad, Set.mem_ofPred_eq, not_lt] at hω
    set r : ℕ := ∑ j : Fin m, sharpnessCoord j ω
    have hr_le : r ≤ m := by
      calc r ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun j _ ↦ by
            simp only [sharpnessCoord]; split_ifs <;> omega
        _ = m := by simp
    have hr_mem : r ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simpa [Y, sharpnessRV, r] using hω⟩
    exact Set.mem_biUnion hr_mem rfl
  have hdisj : (A : Set ℕ).PairwiseDisjoint fun r ↦
      {ω : Fin m → Bool | sharpnessRV k m ω = k * r} := fun r₁ _ r₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Nat.mul_left_cancel (by omega) (h1.symm.trans h2))
  have hsum_A : 3 / 4 ≤ ∑ r ∈ A, μ.real {ω : Fin m → Bool | sharpnessRV k m ω = k * r} := by
    have hcomp_ge : 3 / 4 ≤ μ.real S_badᶜ := by
      rw [MeasureTheory.measureReal_compl hS_bad_meas,
        show (μ.real Set.univ : ℝ) = 1 by simp [Measure.real]]
      linarith
    refine hcomp_ge.trans
      ((MeasureTheory.measureReal_mono hgood_cover (measure_ne_top μ _)).trans_eq ?_)
    rw [Measure.real, MeasureTheory.measure_biUnion_finset hdisj
      (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum_A
    linarith
  set r₀ : ℕ := A.min' hA_ne
  have hr₀_bd : |((k * r₀ : ℕ) : ℝ) - mean| ≤ 2 * Real.sqrt V :=
    (Finset.mem_filter.mp (Finset.min'_mem A hA_ne)).2
  have hA_sub : A ⊆ Finset.Icc r₀ (r₀ + Nat.floor (4 * Real.sqrt V₀)) := fun r hr ↦ by
    refine Finset.mem_Icc.mpr ⟨Finset.min'_le A r hr, ?_⟩
    have hr_bd : |((k * r : ℕ) : ℝ) - mean| ≤ 2 * Real.sqrt V := (Finset.mem_filter.mp hr).2
    have hdiff_le : ((k : ℝ) * ((r - r₀ : ℕ) : ℝ)) ≤ 4 * Real.sqrt V := by
      have hle_r : r₀ ≤ r := Finset.min'_le A r hr
      have hsub : ((k : ℝ) * ((r - r₀ : ℕ) : ℝ)) =
          (((k * r : ℕ) : ℝ) - mean) - (((k * r₀ : ℕ) : ℝ) - mean) := by
        rw [Nat.cast_sub hle_r]; push_cast; ring
      rw [hsub]
      exact (le_abs_self _).trans ((abs_sub _ _).trans (by linarith))
    have hdiff_k : ((k : ℝ) * ((r - r₀ : ℕ) : ℝ)) ≤ (k : ℝ) * (4 * Real.sqrt V₀) := by
      rw [hsqrtV_eq] at hdiff_le; linarith
    have hr_diff_le : ((r - r₀ : ℕ) : ℝ) ≤ 4 * Real.sqrt V₀ :=
      le_of_mul_le_mul_left hdiff_k hk_pos
    have hfl : r - r₀ ≤ Nat.floor (4 * Real.sqrt V₀) := Nat.le_floor hr_diff_le
    omega
  have hcard_le : (A.card : ℝ) ≤ 6 * Real.sqrt V₀ := by
    have h1 : (A.card : ℝ) ≤ ((Nat.floor (4 * Real.sqrt V₀) + 1 : ℕ) : ℝ) := by
      have h := Finset.card_le_card hA_sub
      rw [Nat.card_Icc] at h
      have h2 : r₀ + Nat.floor (4 * Real.sqrt V₀) + 1 - r₀ =
          Nat.floor (4 * Real.sqrt V₀) + 1 := by omega
      exact_mod_cast (h2 ▸ h)
    have hfl_le : (Nat.floor (4 * Real.sqrt V₀) : ℝ) ≤ 4 * Real.sqrt V₀ :=
      Nat.floor_le (by positivity)
    have h1_le_sqrt : (1 : ℝ) ≤ 2 * Real.sqrt V₀ := by
      have : (1 / 2 : ℝ) ≤ Real.sqrt V₀ :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      linarith
    push_cast at h1; linarith
  obtain ⟨r, _, hr_ge⟩ : ∃ r ∈ A,
      (3 / 4 : ℝ) / (A.card : ℝ) ≤ μ.real {ω : Fin m → Bool | sharpnessRV k m ω = k * r} := by
    by_contra hnot
    push Not at hnot
    have hsum_lt : ∑ r ∈ A, μ.real {ω : Fin m → Bool | sharpnessRV k m ω = k * r} <
        ∑ _ ∈ A, (3 / 4 : ℝ) / (A.card : ℝ) := Finset.sum_lt_sum_of_nonempty hA_ne hnot
    have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne'] at hsum_lt
    linarith
  refine ⟨((k * r : ℕ) : ℝ), ?_⟩
  rw [show {ω : Fin m → Bool | (sharpnessRV k m ω : ℝ) = ((k * r : ℕ) : ℝ)} =
      {ω : Fin m → Bool | sharpnessRV k m ω = k * r} by ext ω; exact Nat.cast_inj]
  have hV₀_pos : 0 < V₀ := by linarith
  have hsqrtV₀_pos : 0 < Real.sqrt V₀ := Real.sqrt_pos.mpr hV₀_pos
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hstep1 : (1 / 8 : ℝ) / Real.sqrt V₀ ≤ (3 / 4 : ℝ) / (A.card : ℝ) := by
    calc (1 / 8 : ℝ) / Real.sqrt V₀ = (3 / 4 : ℝ) / (6 * Real.sqrt V₀) := by ring
      _ ≤ (3 / 4 : ℝ) / (A.card : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hcard_pos hcard_le
  have hstep2 : (1 / 8 : ℝ) * Real.sqrt (R ^ k / (m : ℝ)) ≤ (1 / 8 : ℝ) / Real.sqrt V₀ := by
    rw [show Real.sqrt (R ^ k / (m : ℝ)) = (Real.sqrt ((m : ℝ) / R ^ k))⁻¹ by
      rw [← Real.sqrt_inv, inv_div], ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hsqrtV₀_pos (Real.sqrt_le_sqrt hV₀_hi)
  exact (hstep2.trans hstep1).trans hr_ge

private lemma sharpness_max_prob_upper_mode {m : ℕ} (hm : 1 ≤ m) {p Rk : ℝ}
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hRk_pos : 0 < Rk)
    (hp_prod_lo : (1 / 4 : ℝ) * Rk⁻¹ ≤ p * (1 - p)) :
    let r₀ := Nat.floor (((m : ℝ) + 1) * p)
    binomProb m p r₀ ≤ 6 * Real.sqrt (Rk / (m : ℝ)) := by
  intro r₀
  have hp1 : p ≤ 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set V₀ : ℝ := (m : ℝ) * (p * (1 - p))
  have hV₀_lo : (m : ℝ) / (4 * Rk) ≤ V₀ := by
    have hmul := mul_le_mul_of_nonneg_left hp_prod_lo hm_pos.le
    dsimp only [V₀]; rw [div_eq_mul_inv, mul_inv]; linarith
  have hr₀_le_real : (r₀ : ℝ) ≤ ((m : ℝ) + 1) * p := Nat.floor_le (by positivity)
  have hlt_floor : ((m : ℝ) + 1) * p < (r₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr₀_le_m : r₀ ≤ m := by
    have : ((m : ℝ) + 1) * p ≤ (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    exact_mod_cast (hr₀_le_real.trans this)
  by_cases hV₀_lt4 : V₀ < 4
  · have hbinom_le_one : binomProb m p r₀ ≤ 1 := by
      have hsub : ({r₀} : Finset ℕ) ⊆ Finset.range (m + 1) := by
        intro x hx; rw [Finset.mem_singleton] at hx; subst hx
        exact Finset.mem_range.mpr (by omega)
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ ↦ binomProb_nonneg hp0.le hp1 m i)
      rw [Finset.sum_singleton, sum_binomProb m p] at hsum; exact hsum
    have hm_lt : (m : ℝ) / Rk < 16 := by
      have hmul : (m : ℝ) / Rk < 4 * 4 := by
        have : ((m : ℝ) / Rk) / 4 = (m : ℝ) / (4 * Rk) := by ring
        linarith
      linarith
    have h16 : (1 / 16 : ℝ) ≤ Rk / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have h1 : (m : ℝ) < 16 * Rk := (div_lt_iff₀ hRk_pos).mp hm_lt
      linarith
    have hsqrt_gt : (1 / 4 : ℝ) ≤ Real.sqrt (Rk / (m : ℝ)) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    linarith [Real.sqrt_nonneg (Rk / (m : ℝ))]
  · push Not at hV₀_lt4
    set d : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt V₀)
    have hsqrtV₀_ge2 : 2 ≤ Real.sqrt V₀ :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hd_ge1 : 1 ≤ d := Nat.floor_pos.mpr (by linarith)
    have hd_le_real : (d : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt V₀ := Nat.floor_le (by positivity)
    have hd_le_quarter : (d : ℝ) ≤ V₀ / 4 := by
      have hsq : Real.sqrt V₀ ^ 2 = V₀ := Real.sq_sqrt (by linarith)
      nlinarith
    have h1md_nn : 0 ≤ 1 - (d : ℝ) / V₀ := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hplateau : ∀ j : ℕ, j ≤ d → r₀ + j ≤ m ∧
        (1 - (j : ℝ) * ((d : ℝ) / V₀)) * binomProb m p r₀ ≤ binomProb m p (r₀ + j) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨hr₀_le_m, by simp⟩
      | succ j ih =>
          intro hj_le
          obtain ⟨hrj_le, hih⟩ := ih (by omega)
          have h1p : 0 < 1 - p := by linarith
          have hden_gt : V₀ < (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) := by
            have hcmp1 : ((m : ℝ) + 1) * p < ((r₀ + j : ℕ) : ℝ) + 1 := by
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
            calc V₀ = (m : ℝ) * p * (1 - p) := by dsimp only [V₀]; ring
              _ < ((m : ℝ) + 1) * p * (1 - p) := by nlinarith
              _ < (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) := mul_lt_mul_of_pos_right hcmp1 h1p
          have herr_le : ((r₀ + j : ℕ) : ℝ) + 1 - ((m : ℝ) + 1) * p ≤ (d : ℝ) := by
            have hle : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj_le
            push_cast; linarith
          have hrj_lt : r₀ + j < m := by
            have hexp : ((m : ℝ) - ((r₀ + j : ℕ) : ℝ)) * p =
                (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) -
                  (((r₀ + j : ℕ) : ℝ) + 1 - ((m : ℝ) + 1) * p) := by ring
            have hnum_gt : (0 : ℝ) < ((m : ℝ) - ((r₀ + j : ℕ) : ℝ)) * p := by linarith
            have hlt_real : ((r₀ + j : ℕ) : ℝ) < (m : ℝ) := by nlinarith
            exact_mod_cast hlt_real
          refine ⟨by omega, ?_⟩
          have hid := succ_mul_binomProb hrj_lt p
          have hrat_ge : (1 - (d : ℝ) / V₀) * ((((r₀ + j : ℕ) : ℝ) + 1) * (1 - p)) ≤
              ((m : ℝ) - ((r₀ + j : ℕ) : ℝ)) * p := by
            have hmul1 : (d : ℝ) / V₀ * V₀ ≤
                (d : ℝ) / V₀ * ((((r₀ + j : ℕ) : ℝ) + 1) * (1 - p)) :=
              mul_le_mul_of_nonneg_left hden_gt.le (by positivity)
            rw [div_mul_cancel₀ _ (by linarith : V₀ ≠ 0)] at hmul1
            have hexp : ((m : ℝ) - ((r₀ + j : ℕ) : ℝ)) * p =
                (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) -
                  (((r₀ + j : ℕ) : ℝ) + 1 - ((m : ℝ) + 1) * p) := by ring
            linarith [show (1 - (d : ℝ) / V₀) * ((((r₀ + j : ℕ) : ℝ) + 1) * (1 - p)) =
              (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) -
                (d : ℝ) / V₀ * ((((r₀ + j : ℕ) : ℝ) + 1) * (1 - p)) by ring]
          have hden_pos : 0 < (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) := by positivity
          have hstep_ratio : (1 - (d : ℝ) / V₀) * binomProb m p (r₀ + j) ≤
              binomProb m p (r₀ + j + 1) := by
            have hnn := binomProb_nonneg hp0.le hp1 m (r₀ + j)
            have hmul : (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) *
                  ((1 - (d : ℝ) / V₀) * binomProb m p (r₀ + j)) ≤
                (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) * binomProb m p (r₀ + j + 1) := by
              rw [hid]
              calc (((r₀ + j : ℕ) : ℝ) + 1) * (1 - p) *
                    ((1 - (d : ℝ) / V₀) * binomProb m p (r₀ + j))
                  = ((1 - (d : ℝ) / V₀) * ((((r₀ + j : ℕ) : ℝ) + 1) * (1 - p))) *
                      binomProb m p (r₀ + j) := by ring
                _ ≤ ((m : ℝ) - ((r₀ + j : ℕ) : ℝ)) * p * binomProb m p (r₀ + j) :=
                    mul_le_mul_of_nonneg_right hrat_ge hnn
            exact le_of_mul_le_mul_left hmul hden_pos
          have hbern : (1 - ((j + 1 : ℕ) : ℝ) * ((d : ℝ) / V₀)) * binomProb m p r₀ ≤
              (1 - (d : ℝ) / V₀) * ((1 - (j : ℝ) * ((d : ℝ) / V₀)) * binomProb m p r₀) := by
            have h0 : 0 ≤ (j : ℝ) * ((d : ℝ) / V₀) ^ 2 := by positivity
            have hbr := binomProb_nonneg hp0.le hp1 m r₀
            push_cast; nlinarith
          rw [show r₀ + (j + 1) = r₀ + j + 1 by omega]
          exact hbern.trans ((mul_le_mul_of_nonneg_left hih h1md_nn).trans hstep_ratio)
    have hsum_le1 : ∑ j ∈ Finset.range (d + 1), binomProb m p (r₀ + j) ≤ 1 := by
      have hinj : (Finset.image (fun j : ℕ ↦ r₀ + j) (Finset.range (d + 1))) ⊆
          Finset.range (m + 1) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have := (hplateau j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1
        exact Finset.mem_range.mpr (by omega)
      have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hinj
        (fun i _ _ ↦ binomProb_nonneg hp0.le hp1 m i)
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h), sum_binomProb m p] at hsub_sum
      exact hsub_sum
    have hsum_ge : ((d : ℝ) + 1) * (3 / 4 : ℝ) * binomProb m p r₀ ≤
        ∑ j ∈ Finset.range (d + 1), binomProb m p (r₀ + j) := by
      have hterm : ∀ j ∈ Finset.range (d + 1),
          (3 / 4 : ℝ) * binomProb m p r₀ ≤ binomProb m p (r₀ + j) := fun j hj ↦ by
        have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpl := (hplateau j hj_le).2
        have hj_real : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hj_le
        have hsq : Real.sqrt V₀ ^ 2 = V₀ := Real.sq_sqrt (by linarith)
        have hd2 : (d : ℝ) ^ 2 ≤ V₀ / 4 := by nlinarith
        have hjd_le : (j : ℝ) * ((d : ℝ) / V₀) ≤ 1 / 4 := by
          rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_right hj_real (Nat.cast_nonneg (α := ℝ) d)]
        have h34 : (3 / 4 : ℝ) * binomProb m p r₀ ≤
            (1 - (j : ℝ) * ((d : ℝ) / V₀)) * binomProb m p r₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (binomProb_nonneg hp0.le hp1 m r₀)
        exact h34.trans hpl
      calc ((d : ℝ) + 1) * (3 / 4 : ℝ) * binomProb m p r₀
          = ∑ _ ∈ Finset.range (d + 1), (3 / 4 : ℝ) * binomProb m p r₀ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ j ∈ Finset.range (d + 1), binomProb m p (r₀ + j) := Finset.sum_le_sum hterm
    have hd1_gt : (1 / 2 : ℝ) * Real.sqrt V₀ < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    have hV₀_lo_sqrt : (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / Rk) ≤ Real.sqrt V₀ := by
      have hsq : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by
        linarith [show (1 / 4 : ℝ) * ((m : ℝ) / Rk) = (m : ℝ) / (4 * Rk) by ring])
    have hcoef_ge : (3 / 16 : ℝ) * Real.sqrt ((m : ℝ) / Rk) ≤ ((d : ℝ) + 1) * (3 / 4 : ℝ) := by
      have := hd1_gt.le
      nlinarith [Real.sqrt_nonneg V₀]
    have hfin : (3 / 16 : ℝ) * Real.sqrt ((m : ℝ) / Rk) * binomProb m p r₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hcoef_ge (binomProb_nonneg hp0.le hp1 m r₀)).trans
        (hsum_ge.trans hsum_le1)
    have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) / Rk) := Real.sqrt_pos.mpr (by positivity)
    have hinv : binomProb m p r₀ ≤ (16 / 3 : ℝ) * (Real.sqrt ((m : ℝ) / Rk))⁻¹ := by
      have hmul : (3 / 16 : ℝ) * Real.sqrt ((m : ℝ) / Rk) * binomProb m p r₀ ≤
          (3 / 16 : ℝ) * Real.sqrt ((m : ℝ) / Rk) *
            ((16 / 3 : ℝ) * (Real.sqrt ((m : ℝ) / Rk))⁻¹) := by
        calc (3 / 16 : ℝ) * Real.sqrt ((m : ℝ) / Rk) * binomProb m p r₀ ≤ 1 := hfin
          _ = (3 / 16 : ℝ) * Real.sqrt ((m : ℝ) / Rk) *
                ((16 / 3 : ℝ) * (Real.sqrt ((m : ℝ) / Rk))⁻¹) := by
              field_simp [hsqrt_pos.ne']
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hswap : Real.sqrt (Rk / (m : ℝ)) = (Real.sqrt ((m : ℝ) / Rk))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hswap]
    have hinv_pos : 0 ≤ (Real.sqrt ((m : ℝ) / Rk))⁻¹ := by positivity
    linarith

/-- Two-sided $\Theta(\delta^{-1/2} R^{\pi/(2\delta)} n^{-1/2})$ bounds for the maximum point
probability $\max_y \mathbb{P}(X = y)$ of the Section 1.3 scaled Bernoulli sharpness family
$X = k \sum_{j=1}^m X_j$ whenever $(n / k) R^{-k} \geq 1$ (i.e. $R^k \leq m$). -/
theorem sharpness_max_prob_bounds {k m : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR1 : 1 ≤ R)
    (hmR : R ^ k ≤ (m : ℝ)) :
    let p : ℝ := (1 + R ^ k)⁻¹
    let δ : ℝ := Real.pi / (k : ℝ)
    let n : ℕ := k * m
    (∃ y : ℝ,
      (Real.sqrt Real.pi / 8) * δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (sharpnessMeasure m p).real {ω : Fin m → Bool | (sharpnessRV k m ω : ℝ) = y}) ∧
    (∀ y : ℝ,
      (sharpnessMeasure m p).real {ω : Fin m → Bool | (sharpnessRV k m ω : ℝ) = y} ≤
        (6 * Real.sqrt Real.pi) * δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro p δ n
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRk_ge_one : 1 ≤ R ^ k := one_le_pow₀ hR1
  have hRk_pos : 0 < R ^ k := by positivity
  have hm : 1 ≤ m := Nat.one_le_cast.mp (hRk_ge_one.trans hmR)
  have hscale := sharpness_scale_eq hk hm hR1
  dsimp only at hscale
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlo_scale :
      (Real.sqrt Real.pi / 8) * δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) = (1 / 8 : ℝ) * Real.sqrt (R ^ k / (m : ℝ)) := by
    calc (Real.sqrt Real.pi / 8) * δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (Real.sqrt Real.pi / 8) *
            (δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = (Real.sqrt Real.pi / 8) * ((Real.sqrt Real.pi)⁻¹ * Real.sqrt (R ^ k / (m : ℝ))) := by
            rw [hscale]
      _ = (1 / 8 : ℝ) * Real.sqrt (R ^ k / (m : ℝ)) := by field_simp [hsqrt_ne]
  have hhi_scale :
      (6 * Real.sqrt Real.pi) * δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) = 6 * Real.sqrt (R ^ k / (m : ℝ)) := by
    calc (6 * Real.sqrt Real.pi) * δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (6 * Real.sqrt Real.pi) *
            (δ ^ (-(1 / 2 : ℝ)) * R ^ (Real.pi / (2 * δ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = (6 * Real.sqrt Real.pi) * ((Real.sqrt Real.pi)⁻¹ * Real.sqrt (R ^ k / (m : ℝ))) := by
            rw [hscale]
      _ = 6 * Real.sqrt (R ^ k / (m : ℝ)) := by field_simp [hsqrt_ne]
  constructor
  · obtain ⟨y, hy⟩ := sharpness_max_prob_lower hk hR1 hmR
    exact ⟨y, hlo_scale.symm ▸ hy⟩
  · intro y
    rw [hhi_scale]
    have hp_pos : 0 < p := by simp only [p]; positivity
    have hp_half : p ≤ 1 / 2 := by simp only [p, one_div]; exact inv_anti₀ two_pos (by linarith)
    have hp0 : 0 ≤ p := hp_pos.le
    have hp1 : p ≤ 1 := by linarith
    have h1pR_ne : (1 + R ^ k) ≠ 0 := by linarith
    have hp_prod_lo : (1 / 4 : ℝ) * (R ^ k)⁻¹ ≤ p * (1 - p) := by
      have hp_prod_eq : p * (1 - p) = R ^ k / (1 + R ^ k) ^ 2 := by
        simp only [p]; field_simp [h1pR_ne]; ring
      rw [hp_prod_eq, div_eq_mul_inv]
      calc (1 / 4 : ℝ) * (R ^ k)⁻¹ = R ^ k * ((2 * R ^ k) ^ 2)⁻¹ := by
            field_simp [hRk_pos.ne']; ring
        _ ≤ R ^ k * ((1 + R ^ k) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2))
            hRk_pos.le
    by_cases hy : ∃ r ≤ m, y = ((k * r : ℕ) : ℝ)
    · obtain ⟨r, hr_le, rfl⟩ := hy
      have heq_set : {ω : Fin m → Bool | (sharpnessRV k m ω : ℝ) = ((k * r : ℕ) : ℝ)} =
          {ω : Fin m → Bool | ∑ j : Fin m, sharpnessCoord j ω = r} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Nat.cast_inj, sharpnessRV]
        exact ⟨fun h ↦ Nat.mul_left_cancel (by omega) h, fun h ↦ by rw [h]⟩
      rw [heq_set, sharpnessMeasure_sum_eq_binomProb hp0 hp1 r]
      exact (binomProb_le_mode hm hp_pos hp_half hr_le).trans
        (sharpness_max_prob_upper_mode hm hp_pos hp_half hRk_pos hp_prod_lo)
    · have hemp : {ω : Fin m → Bool | (sharpnessRV k m ω : ℝ) = y} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro heq
        have hle : ∑ j : Fin m, sharpnessCoord j ω ≤ m := by
          calc ∑ j : Fin m, sharpnessCoord j ω ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun j _ ↦ by
                simp only [sharpnessCoord]; split_ifs <;> omega
            _ = m := by simp
        exact hy ⟨∑ j : Fin m, sharpnessCoord j ω, hle, by rw [← heq, sharpnessRV]⟩
      rw [hemp, MeasureTheory.measureReal_empty]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- Non-vacuity witness on the intended domain: for every $m \geq 1$, the scaled Bernoulli
sharpness random variable $X = 3 \sum_{j=1}^m X_j$ with $R = 2$, $\delta = \pi / 3$, and
$p = (1 + 2^3)^{-1}$ simultaneously satisfies all hypotheses and conclusions of
`thm_Var_lower_bound`, `cor_Gauss_flux`, and `cor_LwO`. -/
theorem sharpness_satisfies_main_theorems {m : ℕ} (hm : 1 ≤ m) :
    let p : ℝ := (1 + (2 : ℝ) ^ 3)⁻¹
    let μ : Measure (Fin m → Bool) := sharpnessMeasure m p
    let X : (Fin m → Bool) → ℕ := sharpnessRV 3 m
    let δ : ℝ := Real.pi / 3
    let R : ℝ := 2
    let n : ℕ := 3 * m
    IsProbabilityMeasure μ ∧
    1 ≤ n ∧
    0 < μ.real {ω : Fin m → Bool | X ω = 0} ∧
    0 < μ.real {ω : Fin m → Bool | X ω = n} ∧
    0 < ProbabilityTheory.variance (fun ω : Fin m → Bool ↦ (X ω : ℝ)) μ ∧
    (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
      δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R) ∧
    (thm_Var_lower_bound.{0}.choose * R ^ (-(2 * Real.pi / δ)) * (n : ℝ) ≤
      ProbabilityTheory.variance (fun ω : Fin m → Bool ↦ (X ω : ℝ)) μ) ∧
    (∀ t : ℝ,
      let mean : ℝ := ∫ ω : Fin m → Bool, (X ω : ℝ) ∂μ
      let σ : ℝ := Real.sqrt (ProbabilityTheory.variance (fun ω : Fin m → Bool ↦ (X ω : ℝ)) μ)
      |μ.real {ω : Fin m → Bool | ((X ω : ℝ) - mean) / σ ≤ t} -
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)| ≤
        cor_Gauss_flux.{0}.choose * δ⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∀ y : ℝ,
      μ.real {ω : Fin m → Bool | (X ω : ℝ) = y} ≤
        cor_LwO.{0}.choose * δ⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro p μ X δ R n
  have hp0 : 0 ≤ p := by norm_num [p]
  have hp1 : p ≤ 1 := by norm_num [p]
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have hμ_prob : IsProbabilityMeasure μ := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hn1 : 1 ≤ n := by omega
  have hX_meas : Measurable X := Measurable.of_discrete
  have hsupp : ∀ᵐ ω ∂μ, X ω ≤ n := Filter.Eventually.of_forall (sharpnessRV_le 3 m)
  have hp_zero : 0 < μ.real {ω : Fin m → Bool | X ω = 0} := by
    rw [sharpness_prob_zero (k := 3) (by omega) hp0 hp1]
    exact pow_pos (by norm_num [p]) m
  have hp_top : 0 < μ.real {ω : Fin m → Bool | X ω = n} := by
    rw [sharpness_prob_top (k := 3) (by omega) hp0 hp1]
    exact pow_pos (by norm_num [p]) m
  have hvar_pos : 0 < ProbabilityTheory.variance (fun ω : Fin m → Bool ↦ (X ω : ℝ)) μ :=
    variance_pos_of_pos_endpoints hn1 hX_meas hsupp hp_zero hp_top
  have hδ0 : 0 < δ := by positivity
  have hR1 : 1 ≤ R := by norm_num [R]
  have hroots : ∀ ζ : ℂ,
      Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
      δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R := by
    intro ζ hζ
    have hmem := sharpness_roots_mem (k := 3) (m := m) (by omega) hm hR1 ζ hζ
    refine ⟨by simpa only [δ, Nat.cast_ofNat] using hmem.1, ?_, hmem.2.le⟩
    rw [hmem.2]; exact le_trans (by simpa using inv_anti₀ zero_lt_one hR1) hR1
  refine ⟨hμ_prob, hn1, hp_zero, hp_top, hvar_pos, hroots, ?_, ?_, ?_⟩
  · exact thm_Var_lower_bound.{0}.choose_spec.2 hX_meas hsupp hp_zero hp_top hδ0 hR1 hroots
  · exact cor_Gauss_flux.{0}.choose_spec.2 hn1 hX_meas hsupp hp_zero hp_top hδ0 hR1 hroots
  · exact cor_LwO.{0}.choose_spec.2 hn1 hX_meas hsupp hp_zero hp_top hδ0 hR1 hroots

end Papers.arxiv_2102_07699

end

end
