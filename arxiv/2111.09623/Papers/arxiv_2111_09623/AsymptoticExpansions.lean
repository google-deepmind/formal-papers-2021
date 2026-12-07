module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.Defs
public import Papers.arxiv_2111_09623.Coefficients
public import Papers.arxiv_2111_09623.CoefficientsPlus
public import Papers.arxiv_2111_09623.SpecialIntegrals
public import Papers.arxiv_2111_09623.BranchPointIntegrals
public import Papers.arxiv_2111_09623.BesselSums

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Full-Sector Asymptotic Expansions of the Mathieu-Exponential Series

This module formalizes in Lean with standard Lean axioms the full-sector large-$a$ Poincaré
asymptotic expansions of $S_\mu^-(a; \lambda)$ (``, Section 4) and
$S_\mu^+(a; \lambda) - J_\mu(a; \lambda)$ (``, Section 4) across the entire sector
$|\arg a| \le \pi / 2 - \delta$ ($0 < \delta < \pi / 2$) for all $\mu \in \mathbb{R}$ and
$\lambda > 0$, together with a counterexample demonstrating that $H_\mu^-(a; \lambda)$ does not
admit the Poincaré expansion (``) outside the Stokes subsector
$|\arg a| < \arctan(\pi / \lambda)$.

## Main declarations

- **Asymptotic coefficients (``, ``)**:
  `mathieuExpSeriesMinusAsympCoeff`, `mathieuExpSeriesMinusAsympCoeff_def`,
  `mathieuExpSeriesMinusAsympCoeff_zero_right`, `mathieuExpSeriesMinusAsympCoeff_succ`,
  `mathieuExpSeriesMinusAsympCoeff_zero`,
  `mathieuExpSeriesPlusAsympCoeff`, `mathieuExpSeriesPlusAsympCoeff_def`,
  `mathieuExpSeriesPlusAsympCoeff_zero_right`, `mathieuExpSeriesPlusAsympCoeff_succ`.
- **Full-sector Poincaré expansion of $S_\mu^-(a; \lambda)$ (``)**:
  `exists_norm_mathieuExpSeriesMinus_sub_sum_le`,
  `hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus`,
  `hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus_ray`.
- **Full-sector Poincaré expansion of $S_\mu^+(a; \lambda) - J_\mu(a; \lambda)$ and
  $S_\mu^+(a; \lambda)$ (``)**:
  `exists_norm_mathieuExpSeriesPlus_sub_sum_le`,
  `hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_sub_laplace`,
  `hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_sub_laplace_ray`,
  `hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus`,
  `hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_ray`.
- **Stokes-sector sharpness counterexample for $H_\mu^-(a; \lambda)$**:
  `not_hasPoincareExpansion_branchIntegralMinus_outside_stokes`.

## Source correspondence

- `main.tex` (`arXiv:2111.09623v2`):
  - Section 4 (``, lines 426–431): `mathieuExpSeriesPlusAsympCoeff`,
    `hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_sub_laplace`,
    `hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus`.
  - Section 4 (``, lines 473–474): `mathieuExpSeriesMinusAsympCoeff`,
    `mathieuExpSeriesMinusAsympCoeff_zero`,
    `hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus`,
    `hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus_ray`.

## Formalization Notes

- In Section 2.1 (``, lines 243–246) and Section 4 (lines 473–474), the
  identification of the algebraic asymptotic series of $S_\mu^-(a; \lambda)$ with
  $\frac{1}{2} a^{-2\mu} + H_\mu^-(a; \lambda)$ holds on the full sector $|\arg a| < \pi / 2$
  only for $S_\mu^-(a; \lambda)$ itself (`hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus`);
  the branch-point integral $H_\mu^-(a; \lambda)$ satisfies (``) on the Stokes
  subsector $|\arg a| < \arctan(\pi / \lambda)$
  (`hasAllOrdersPoincareExpansion_branchIntegralMinus`) and fails outside it due to exponential
  growth of $\sin(\lambda a t) / \sinh(\pi a t)$ along rays with
  $|\arg a| > \arctan(\pi / \lambda)$, as proved in
  `not_hasPoincareExpansion_branchIntegralMinus_outside_stokes`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Asymptotics
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 1. Asymptotic Coefficients of $S_\mu^-$ and $S_\mu^+ - J_\mu$ -/

/-- The $k$-th asymptotic coefficient of the full-sector expansion (``) of
$S_\mu^-(a; \lambda)$: $\frac{1}{2} + B_0(\lambda)$ for $k = 0$ and
$\frac{(\mu)_k B_k(\lambda)}{k!}$ for $k \ge 1$. -/
@[expose] def mathieuExpSeriesMinusAsympCoeff (μ lam : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 / 2 + branchMinusAsympCoeff μ lam 0 else branchMinusAsympCoeff μ lam k

/-- Definitional unfolding of `mathieuExpSeriesMinusAsympCoeff`. -/
theorem mathieuExpSeriesMinusAsympCoeff_def (μ lam : ℝ) (k : ℕ) :
    mathieuExpSeriesMinusAsympCoeff μ lam k =
      if k = 0 then 1 / 2 + branchMinusAsympCoeff μ lam 0 else branchMinusAsympCoeff μ lam k :=
  rfl

@[simp, grind =]
theorem mathieuExpSeriesMinusAsympCoeff_zero_right (μ lam : ℝ) :
    mathieuExpSeriesMinusAsympCoeff μ lam 0 = 1 / 2 + branchMinusAsympCoeff μ lam 0 := by
  simp [mathieuExpSeriesMinusAsympCoeff_def]

@[simp, grind =]
theorem mathieuExpSeriesMinusAsympCoeff_succ (μ lam : ℝ) (k : ℕ) :
    mathieuExpSeriesMinusAsympCoeff μ lam (k + 1) = branchMinusAsympCoeff μ lam (k + 1) := by
  simp [mathieuExpSeriesMinusAsympCoeff_def]

/-- Exact leading-order evaluation at $k = 0$ (`main.tex` Section 4, line 474):
$\frac{1}{2} + B_0(\lambda) = \frac{1}{2} + \frac{1}{2}\tanh\frac{\lambda}{2} =
\frac{e^\lambda}{e^\lambda + 1}$. -/
theorem mathieuExpSeriesMinusAsympCoeff_zero (μ lam : ℝ) :
    mathieuExpSeriesMinusAsympCoeff μ lam 0 = Real.exp lam / (Real.exp lam + 1) := by
  rw [mathieuExpSeriesMinusAsympCoeff_zero_right, branchMinusAsympCoeff_def, asympCoeffMinus_zero]
  simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.factorial_zero, Nat.cast_one,
    div_one]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ (two_ne_zero (α := ℝ))
      (Real.exp (lam / 2) - Real.exp (-(lam / 2)))
      (Real.exp (lam / 2) + Real.exp (-(lam / 2)))]
  have h1 : Real.exp (lam / 2) * Real.exp (-(lam / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp lam = Real.exp (lam / 2) * Real.exp (lam / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos1 : 0 < Real.exp (lam / 2) + Real.exp (-(lam / 2)) := by positivity
  have hpos2 : 0 < Real.exp lam + 1 := by positivity
  rw [eq_div_iff hpos2.ne']
  calc (1 / 2 + 1 / 2 * ((Real.exp (lam / 2) - Real.exp (-(lam / 2))) /
          (Real.exp (lam / 2) + Real.exp (-(lam / 2))))) * (Real.exp lam + 1)
      = (Real.exp (lam / 2) * (Real.exp lam + 1)) /
          (Real.exp (lam / 2) + Real.exp (-(lam / 2))) := by field_simp [hpos1.ne']; ring
    _ = (Real.exp lam * (Real.exp (lam / 2) + Real.exp (-(lam / 2)))) /
          (Real.exp (lam / 2) + Real.exp (-(lam / 2))) := by
        congr 1; rw [h2]; linear_combination -Real.exp (lam / 2) * h1
    _ = Real.exp lam := mul_div_cancel_right₀ _ hpos1.ne'

/-- The $k$-th asymptotic coefficient of $S_\mu^+(a; \lambda) - J_\mu(a; \lambda)$ (``):
$\frac{1}{2} + \hat{B}_0(\lambda)$ for $k = 0$ and
$\frac{(-1)^k (\mu)_k \hat{B}_k(\lambda)}{k!}$ for $k \ge 1$. -/
@[expose] def mathieuExpSeriesPlusAsympCoeff (μ lam : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 / 2 + branchPlusAsympCoeff μ lam 0 else branchPlusAsympCoeff μ lam k

/-- Definitional unfolding of `mathieuExpSeriesPlusAsympCoeff`. -/
theorem mathieuExpSeriesPlusAsympCoeff_def (μ lam : ℝ) (k : ℕ) :
    mathieuExpSeriesPlusAsympCoeff μ lam k =
      if k = 0 then 1 / 2 + branchPlusAsympCoeff μ lam 0 else branchPlusAsympCoeff μ lam k :=
  rfl

@[simp, grind =]
theorem mathieuExpSeriesPlusAsympCoeff_zero_right (μ lam : ℝ) :
    mathieuExpSeriesPlusAsympCoeff μ lam 0 = 1 / 2 + branchPlusAsympCoeff μ lam 0 := by
  simp [mathieuExpSeriesPlusAsympCoeff_def]

@[simp, grind =]
theorem mathieuExpSeriesPlusAsympCoeff_succ (μ lam : ℝ) (k : ℕ) :
    mathieuExpSeriesPlusAsympCoeff μ lam (k + 1) = branchPlusAsympCoeff μ lam (k + 1) := by
  simp [mathieuExpSeriesPlusAsympCoeff_def]

/-! ### 2. Uniform Sectorial Discrete Taylor Remainder Estimate -/

private lemma summable_exp_neg_mul_pow_mul_sq_add_one_pow {lam : ℝ} (hlam : 0 < lam) (N M : ℕ) :
    Summable fun n : ℕ ↦ Real.exp (-lam * (n : ℝ)) * (n : ℝ) ^ (2 * N) * ((n : ℝ) ^ 2 + 1) ^ M := by
  have hbase := (Real.summable_pow_mul_exp_neg_nat_mul (2 * N + 2 * M) hlam).mul_left ((2 : ℝ) ^ M)
  rw [← summable_nat_add_iff 1] at hbase ⊢
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpowM : (((n + 1 : ℕ) : ℝ) ^ 2 + 1) ^ M ≤ (2 : ℝ) ^ M * ((n + 1 : ℕ) : ℝ) ^ (2 * M) := by
    calc (((n + 1 : ℕ) : ℝ) ^ 2 + 1) ^ M
        ≤ (2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ M := pow_le_pow_left₀ (by positivity) (by nlinarith) M
      _ = (2 : ℝ) ^ M * ((n + 1 : ℕ) : ℝ) ^ (2 * M) := by rw [mul_pow, ← pow_mul]
  calc Real.exp (-lam * ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (2 * N) *
        (((n + 1 : ℕ) : ℝ) ^ 2 + 1) ^ M
      ≤ Real.exp (-lam * ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (2 * N) *
          ((2 : ℝ) ^ M * ((n + 1 : ℕ) : ℝ) ^ (2 * M)) := by gcongr
    _ = (2 : ℝ) ^ M * (((n + 1 : ℕ) : ℝ) ^ (2 * N + 2 * M) *
          Real.exp (-lam * ((n + 1 : ℕ) : ℝ))) := by rw [pow_add]; ring

private lemma exists_norm_weighted_mathieuExpSeries_sub_sum_le (s : ℕ → ℂ) (hs1 : ∀ n, ‖s n‖ = 1)
    (μ : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℂ},
      a ∈ Complex.closedSector (Real.pi / 2 - δ) → 1 ≤ ‖a‖ →
      ‖(∑' n : ℕ, s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) -
          ∑ k ∈ Finset.range N,
            (∑' n : ℕ, s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
              ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
                (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)) *
            a ^ (-(2 * μ : ℝ) : ℂ)‖ ≤
        C * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)) := by
  let M : ℕ := ⌈max 0 (-(μ + (N : ℝ)))⌉₊
  have hM : max 0 (-(μ + (N : ℝ))) ≤ (M : ℝ) := Nat.le_ceil _
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  let S₀ : ℝ := max 1 ((Real.sin δ) ^ (-(μ + (N : ℝ))))
  have hS₀_ge1 : 1 ≤ S₀ := le_max_left 1 _
  have hS₀_pos : 0 < S₀ := zero_lt_one.trans_le hS₀_ge1
  let K₀ : ℝ :=
    if N = 0 then S₀ else |(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) * S₀
  let I₀ : ℝ := ∑' n : ℕ, Real.exp (-lam * (n : ℝ)) * (n : ℝ) ^ (2 * N) * ((n : ℝ) ^ 2 + 1) ^ M
  have hI₀_sum := summable_exp_neg_mul_pow_mul_sq_add_one_pow hlam N M
  have hI₀_nn : 0 ≤ I₀ := tsum_nonneg fun _ ↦ by positivity
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; split_ifs <;> positivity
  refine ⟨K₀ * I₀, mul_nonneg hK₀_nn hI₀_nn, fun {a} ha_sec ha1 ↦ ?_⟩
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have ha_open : a ∈ Complex.openSector (Real.pi / 2) := closedSector_mem_openSector hδ0 ha_sec ha0
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha_open
  have hS_sum : Summable fun n : ℕ ↦
      s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) := by
    refine ((summable_mathieuExpTermPlus (μ := μ) hlam ha_open).norm).of_norm_bounded fun n ↦ ?_
    rw [mul_div_assoc, norm_mul, hs1 n, one_mul, mathieuExpTermPlus_def]
  have hterm_sum (k : ℕ) : Summable fun n : ℕ ↦
      a ^ (-(2 * μ : ℝ) : ℂ) * (s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) *
          (((n : ℂ) / a) ^ 2) ^ k)) := by
    let Ck : ℝ := ‖a ^ (-(2 * μ : ℝ) : ℂ)‖ *
      (|(ascPochhammer ℝ k).eval μ| / (k.factorial : ℝ) / ‖a‖ ^ (2 * k))
    refine ((Real.summable_pow_mul_exp_neg_nat_mul (2 * k) hlam).mul_left Ck).of_norm_bounded
      fun n ↦ ?_
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, hs1]
    rw [show (-(lam : ℂ) * (n : ℂ)).re = -lam * (n : ℝ) by simp, ← pow_mul, div_pow,
      div_eq_mul_inv ((n : ℝ) ^ (2 * k))]
    dsimp only [Ck]
    linarith [show ‖a ^ (-(2 * μ : ℝ) : ℂ)‖ *
        (Real.exp (-lam * (n : ℝ)) * (|(ascPochhammer ℝ k).eval μ| / (k.factorial : ℝ) *
          ((n : ℝ) ^ (2 * k) * (‖a‖ ^ (2 * k))⁻¹))) =
        ‖a ^ (-(2 * μ : ℝ) : ℂ)‖ *
          (|(ascPochhammer ℝ k).eval μ| / (k.factorial : ℝ) / ‖a‖ ^ (2 * k)) *
          ((n : ℝ) ^ (2 * k) * Real.exp (-lam * (n : ℝ))) by
      rw [div_eq_mul_inv (|(ascPochhammer ℝ k).eval μ| / _)]; ring]
  have hsum_sum : Summable fun n : ℕ ↦ ∑ k ∈ Finset.range N,
      a ^ (-(2 * μ : ℝ) : ℂ) * (s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) *
          (((n : ℂ) / a) ^ 2) ^ k)) := summable_sum fun k _ ↦ hterm_sum k
  have hdiff_eq :
      (∑' n : ℕ, s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) -
        ∑ k ∈ Finset.range N,
          (∑' n : ℕ, s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
            ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)) *
          a ^ (-(2 * μ : ℝ) : ℂ) =
      ∑' n : ℕ, s n * a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((1 + ((n : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
          ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
            (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k) := by
    have hswap : ∑ k ∈ Finset.range N,
          (∑' n : ℕ, s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
            ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)) *
          a ^ (-(2 * μ : ℝ) : ℂ) =
        ∑' n : ℕ, ∑ k ∈ Finset.range N,
          a ^ (-(2 * μ : ℝ) : ℂ) * (s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
            ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)) := by
      simp_rw [mul_comm _ (a ^ (-(2 * μ : ℝ) : ℂ)), ← tsum_mul_left]
      exact (Summable.tsum_finsetSum (f := fun k n ↦ a ^ (-(2 * μ : ℝ) : ℂ) *
          (s n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
            ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k))) fun k _ ↦ hterm_sum k).symm
    rw [hswap, ← hS_sum.tsum_sub hsum_sum]
    refine tsum_congr fun n ↦ ?_
    have hcast : ((n : ℂ) / a) = (((n : ℝ) : ℂ) / a) := by simp
    have hcast2 : ((n : ℂ) ^ 2 + a ^ 2) = (((n : ℝ) : ℂ) ^ 2 + a ^ 2) := by simp
    rw [mul_div_assoc (s n), div_eq_mul_inv (Complex.exp _), hcast2,
      cpow_sq_add_sq_inv_eq ha_re μ (n : ℝ), ← hcast, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hrem_bd (n : ℕ) :
      ‖s n * a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((1 + ((n : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
          ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
            (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)‖ ≤
      (K₀ * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ))) *
        (Real.exp (-lam * (n : ℝ)) * (n : ℝ) ^ (2 * N) * ((n : ℝ) ^ 2 + 1) ^ M) := by
    have hcast : ((n : ℂ) / a) = (((n : ℝ) : ℂ) / a) := by simp
    have htay := cpow_one_add_taylor μ N fun u hu ↦
      (sin_le_norm_one_add_mul_div_sq hδ0 hδ ha_sec ha0 hu (n : ℝ)).2
    rw [← hcast] at htay
    have ha_norm : ‖a ^ (-(2 * μ : ℝ) : ℂ)‖ = ‖a‖ ^ (-2 * μ) := by
      rw [← Complex.ofReal_neg, Complex.norm_cpow_real]; ring_nf
    have hexp_norm : ‖Complex.exp (-(lam : ℂ) * (n : ℂ))‖ = Real.exp (-lam * (n : ℝ)) := by
      rw [Complex.norm_exp]; simp
    have hcpow_bd : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖(1 + (u : ℂ) * ((n : ℂ) / a) ^ 2) ^ (-((μ + (N : ℝ) : ℝ) : ℂ))‖ ≤
          S₀ * ((n : ℝ) ^ 2 + 1) ^ M := by
      intro u hu
      have hlow := (sin_le_norm_one_add_mul_div_sq hδ0 hδ ha_sec ha0 hu (n : ℝ)).1
      rw [← hcast] at hlow
      have hdiv : ‖(n : ℂ) / a‖ ≤ (n : ℝ) := by
        rw [norm_div, Complex.norm_natCast]
        simpa using div_le_div_of_nonneg_left (Nat.cast_nonneg n) zero_lt_one ha1
      have hupp : ‖1 + (u : ℂ) * ((n : ℂ) / a) ^ 2‖ ≤ (n : ℝ) ^ 2 + 1 := by
        calc ‖1 + (u : ℂ) * ((n : ℂ) / a) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ)‖ * ‖(n : ℂ) / a‖ ^ 2 :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_pow])
          _ ≤ 1 + 1 * (n : ℝ) ^ 2 := by
              rw [norm_one, Complex.norm_real, Real.norm_of_nonneg hu.1]
              exact add_le_add le_rfl (mul_le_mul hu.2
                (pow_le_pow_left₀ (norm_nonneg _) hdiv 2) (by positivity) zero_le_one)
          _ = (n : ℝ) ^ 2 + 1 := by ring
      rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
      rcases le_or_gt 0 (μ + (N : ℝ)) with hge | hlt
      · exact ((Real.rpow_le_rpow_of_nonpos hsin_pos hlow (by linarith)).trans
          (le_max_right 1 _)).trans
          (le_mul_of_one_le_right hS₀_pos.le (one_le_pow₀ (by linarith [sq_nonneg (n : ℝ)])))
      · have hle1 := Real.rpow_le_rpow (norm_nonneg _) hupp (by linarith : 0 ≤ -(μ + (N : ℝ)))
        have hle2 : ((n : ℝ) ^ 2 + 1) ^ (-(μ + (N : ℝ))) ≤ ((n : ℝ) ^ 2 + 1) ^ M := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ 2 + 1) M]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (n : ℝ)])
            ((le_max_right 0 _).trans hM)
        exact (hle1.trans hle2).trans (le_mul_of_one_le_left (by positivity) hS₀_ge1)
    rw [norm_mul, norm_mul, norm_mul, hs1 n, one_mul, ha_norm, hexp_norm, htay]
    by_cases hN0 : N = 0
    · subst hN0; simp only [↓reduceIte]
      have h1 := hcpow_bd 1 ⟨zero_le_one, le_rfl⟩
      rw [Complex.ofReal_one, one_mul, Nat.cast_zero, add_zero] at h1
      dsimp only [K₀]; simp only [↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one]
      calc ‖a‖ ^ (-2 * μ) * Real.exp (-lam * (n : ℝ)) * ‖(1 + ((n : ℂ) / a) ^ 2) ^ (-(μ : ℂ))‖
          ≤ ‖a‖ ^ (-2 * μ) * Real.exp (-lam * (n : ℝ)) * (S₀ * ((n : ℝ) ^ 2 + 1) ^ M) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (S₀ * ‖a‖ ^ (-2 * μ)) * (Real.exp (-lam * (n : ℝ)) * ((n : ℝ) ^ 2 + 1) ^ M) := by ring
    · simp only [hN0, ↓reduceIte]
      have hint_bd : ‖∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (N - 1) *
            (1 + (u : ℂ) * ((n : ℂ) / a) ^ 2) ^ (-((μ + (N : ℝ) : ℝ) : ℂ))‖ ≤
          S₀ * ((n : ℝ) ^ 2 + 1) ^ M := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := S₀ * ((n : ℝ) ^ 2 + 1) ^ M) fun u hu ↦ ?_).trans (by simp)
        rw [uIoc_of_le zero_le_one] at hu
        have h1u : ‖((1 - u : ℝ) : ℂ) ^ (N - 1)‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]
          exact pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
        rw [norm_mul]
        exact (mul_le_mul h1u (hcpow_bd u ⟨hu.1.le, hu.2⟩) (norm_nonneg _) zero_le_one).trans
          (le_of_eq (one_mul _))
      have hpref_norm : ‖(-1 : ℂ) ^ N * Complex.ofReal ((ascPochhammer ℝ N).eval μ) /
            ((N - 1).factorial : ℂ)‖ =
          |(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) := by
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
      have hw_norm : ‖(((n : ℂ) / a) ^ 2) ^ N‖ = (n : ℝ) ^ (2 * N) * ‖a‖ ^ (-2 * (N : ℝ)) := by
        rw [← pow_mul, mul_comm 2 N, norm_pow, norm_div, Complex.norm_natCast, div_eq_mul_inv,
          mul_pow, inv_pow, ← Real.rpow_natCast ‖a‖, ← Real.rpow_neg (norm_nonneg a)]
        congr 2; push_cast; ring
      have hpow_comb : ‖a‖ ^ (-2 * μ) * ‖a‖ ^ (-2 * (N : ℝ)) = ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      rw [norm_mul, norm_mul, hpref_norm, hw_norm]; dsimp only [K₀]; simp only [hN0, ↓reduceIte]
      calc ‖a‖ ^ (-2 * μ) * Real.exp (-lam * (n : ℝ)) *
            (|(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) *
              ((n : ℝ) ^ (2 * N) * ‖a‖ ^ (-2 * (N : ℝ))) *
              ‖∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ (N - 1) *
                (1 + (u : ℂ) * ((n : ℂ) / a) ^ 2) ^ (-((μ + (N : ℝ) : ℝ) : ℂ))‖)
          ≤ ‖a‖ ^ (-2 * μ) * Real.exp (-lam * (n : ℝ)) *
              (|(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) *
                ((n : ℝ) ^ (2 * N) * ‖a‖ ^ (-2 * (N : ℝ))) *
                (S₀ * ((n : ℝ) ^ 2 + 1) ^ M)) := by gcongr
        _ = (|(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) * S₀ *
              ‖a‖ ^ (-2 * μ - 2 * (N : ℝ))) *
              (Real.exp (-lam * (n : ℝ)) * (n : ℝ) ^ (2 * N) * ((n : ℝ) ^ 2 + 1) ^ M) := by
            rw [← hpow_comb]; ring
  rw [hdiff_eq]
  have hrem_norm_sum : Summable fun n : ℕ ↦
      ‖s n * a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((1 + ((n : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
          ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
            (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)‖ :=
    (hI₀_sum.mul_left (K₀ * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hrem_bd
  calc ‖∑' n : ℕ, s n * a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
          ((1 + ((n : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
            ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)‖
      ≤ ∑' n : ℕ, ‖s n * a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
          ((1 + ((n : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
            ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)‖ :=
        norm_tsum_le_tsum_norm hrem_norm_sum
    _ ≤ ∑' n : ℕ, (K₀ * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ))) *
          (Real.exp (-lam * (n : ℝ)) * (n : ℝ) ^ (2 * N) * ((n : ℝ) ^ 2 + 1) ^ M) :=
        hrem_norm_sum.tsum_le_tsum hrem_bd (hI₀_sum.mul_left _)
    _ = (K₀ * I₀) * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)) := by rw [tsum_mul_left]; dsimp [I₀]; ring

/-! ### 3. Full-Sector All-Orders Poincaré Expansion of $S_\mu^-(a; \lambda)$ (``) -/

private lemma tsum_alt_moment_coeff_eq (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) {a : ℂ} (ha0 : a ≠ 0)
    (k : ℕ) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
          (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)) *
      a ^ (-(2 * μ : ℝ) : ℂ) =
    (mathieuExpSeriesMinusAsympCoeff μ lam k : ℂ) * a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
  have hterm_eq (n : ℕ) :
      (-1 : ℂ) ^ n * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
          (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k) =
      ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
          (k.factorial : ℂ) / a ^ (2 * k)) *
        ((((-1 : ℝ) ^ n * (n : ℝ) ^ (2 * k) * Real.exp (-lam * (n : ℝ)) : ℝ)) : ℂ) := by
    push_cast; rw [← pow_mul, div_pow]; ring
  simp_rw [hterm_eq]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  have hpow_a : a ^ (-(2 * μ : ℝ) : ℂ) / a ^ (2 * k) =
      a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.cpow_natCast a (2 * k), div_eq_mul_inv, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ ha0]
    congr 1; push_cast; ring
  rcases eq_or_ne k 0 with rfl | hk0
  · have hsum0 : (∑' n : ℕ, (-1 : ℝ) ^ n * (n : ℝ) ^ (2 * 0) * Real.exp (-lam * (n : ℝ))) =
        1 / 2 + 1 / 2 * Real.tanh (lam / 2) := by
      simpa using (hasSum_alt_exp_zero hlam).tsum_eq
    rw [hsum0, mathieuExpSeriesMinusAsympCoeff_zero_right, branchMinusAsympCoeff_def,
      asympCoeffMinus_zero]
    simp only [mul_zero, Nat.cast_zero, add_zero, pow_zero, ascPochhammer_zero, Polynomial.eval_one,
      Complex.ofReal_one, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [(hasSum_alt_pow_even_mul_exp_eq_asympCoeffMinus hk hlam).tsum_eq,
      mathieuExpSeriesMinusAsympCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
      branchMinusAsympCoeff_def]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) /
            a ^ (2 * k)) * ((((-1 : ℝ) ^ k * asympCoeffMinus lam k : ℝ)) : ℂ) *
          a ^ (-(2 * μ : ℝ) : ℂ)
        = (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * Complex.ofReal ((ascPochhammer ℝ k).eval μ) *
            Complex.ofReal (asympCoeffMinus lam k) / (k.factorial : ℂ)) *
            (a ^ (-(2 * μ : ℝ) : ℂ) / a ^ (2 * k)) := by push_cast; ring
      _ = (((ascPochhammer ℝ k).eval μ * asympCoeffMinus lam k /
            (k.factorial : ℝ) : ℝ) : ℂ) *
            a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
          rw [hsign, one_mul, hpow_a]; push_cast; ring

/-- Uniform sectorial all-orders error bound for $S_\mu^-(a; \lambda)$ (``). -/
theorem exists_norm_mathieuExpSeriesMinus_sub_sum_le (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℂ},
      a ∈ Complex.closedSector (Real.pi / 2 - δ) → 1 ≤ ‖a‖ →
      ‖mathieuExpSeriesMinus μ a lam -
          ∑ k ∈ Finset.range N,
            (mathieuExpSeriesMinusAsympCoeff μ lam k : ℂ) *
              a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ)‖ ≤
        C * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_weighted_mathieuExpSeries_sub_sum_le
    (fun n : ℕ ↦ (-1 : ℂ) ^ n) (fun _ ↦ by rw [norm_pow, norm_neg, norm_one, one_pow])
    μ hlam hδ0 hδ N
  refine ⟨C, hC0, fun {a} ha_sec ha1 ↦ ?_⟩
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hbd := hC ha_sec ha1
  rw [mathieuExpSeriesMinus_def]
  simp_rw [mathieuExpTermMinus_def] at hbd ⊢
  simp_rw [tsum_alt_moment_coeff_eq μ hlam ha0] at hbd
  exact hbd

/-- Full-sector all-orders Poincaré asymptotic expansion (``, Section 4) of
$S_\mu^-(a; \lambda)$ as $\|a\| \to \infty$ on $|\arg a| \le \pi / 2 - \delta$. -/
theorem hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    HasAllOrdersPoincareExpansion
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.pi / 2 - δ)))
      (fun k a ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a ↦ mathieuExpSeriesMinus μ a lam)
      (fun k ↦ (mathieuExpSeriesMinusAsympCoeff μ lam k : ℂ)) := by
  intro N
  obtain ⟨C, _, hbd⟩ := exists_norm_mathieuExpSeriesMinus_sub_sum_le μ hlam hδ0 hδ N
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [mem_inf_of_left (mem_comap.mpr ⟨Ici 1, mem_atTop 1, fun _ h ↦ h⟩),
    mem_inf_of_right (mem_principal_self _)] with a ha1 ha_sec
  have hrew : (fun k : ℕ ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) •
      (mathieuExpSeriesMinusAsympCoeff μ lam k : ℂ)) =
      fun k : ℕ ↦ (mathieuExpSeriesMinusAsympCoeff μ lam k : ℂ) *
        a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by ext k; rw [smul_eq_mul, mul_comm]
  rw [hrew, ← Complex.ofReal_neg, Complex.norm_cpow_real,
    show -(2 * μ + 2 * (N : ℝ)) = -2 * μ - 2 * (N : ℝ) by ring]
  exact hbd ha_sec ha1

private lemma tendsto_ofReal_mul_closedSector {w : ℂ} (hw : w ∈ Complex.openSector (Real.pi / 2)) :
    let δ : ℝ := (Real.pi / 2 - |w.arg|) / 2
    Tendsto (fun r : ℝ ↦ (r : ℂ) * w) atTop
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.pi / 2 - δ))) := by
  intro δ
  have hw' := Complex.mem_openSector_iff.mp hw
  have hw_closed : w ∈ Complex.closedSector (Real.pi / 2 - δ) :=
    Complex.mem_closedSector_iff.mpr (Or.inr (by dsimp [δ]; linarith))
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · have hnorm : Tendsto (fun r : ℝ ↦ ‖(r : ℂ) * w‖) atTop atTop :=
      (Tendsto.atTop_mul_const (norm_pos_iff.mpr hw'.1) tendsto_id).congr'
        ((eventually_ge_atTop 0).mono fun r hr ↦ by
          dsimp only [id]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr])
    simpa [Function.comp_def] using hnorm
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Complex.mem_closedSector_iff] at hw_closed ⊢
    rcases hw_closed with rfl | harg
    · left; simp
    · right; rwa [Complex.arg_real_mul _ hr]

/-- Ray Poincaré asymptotic expansion (``) of $r \mapsto S_\mu^-(r w; \lambda)$ as
$r \to +\infty$ along any ray $w \in \Sigma_{\pi / 2}$. -/
theorem hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus_ray (μ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {w : ℂ} (hw : w ∈ Complex.openSector (Real.pi / 2)) :
    HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ mathieuExpSeriesMinus μ ((r : ℂ) * w) lam)
      (fun k ↦ (mathieuExpSeriesMinusAsympCoeff μ lam k : ℂ)) := by
  have hw' := Complex.mem_openSector_iff.mp hw
  set δ : ℝ := (Real.pi / 2 - |w.arg|) / 2
  intro N
  exact ((hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus μ hlam
    (by linarith [hw'.2]) (by linarith [abs_nonneg w.arg]) N).comp_tendsto
      (tendsto_ofReal_mul_closedSector hw)).congr_left fun _ ↦ rfl

/-! ### 4. Full-Sector Expansion of $S_\mu^+ - J_\mu$ and $S_\mu^+$ (``) -/

private lemma tsum_plus_moment_coeff_eq (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) {a : ℂ} (ha0 : a ≠ 0)
    (k : ℕ) :
    (∑' n : ℕ, (1 : ℂ) * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
          (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k)) *
      a ^ (-(2 * μ : ℝ) : ℂ) =
    ((mathieuExpSeriesPlusAsympCoeff μ lam k : ℂ) + laplaceMathieuAsympCoeff μ lam k) *
      a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
  have hterm_eq (n : ℕ) :
      (1 : ℂ) * Complex.exp (-(lam : ℂ) * (n : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
          (k.factorial : ℂ) * (((n : ℂ) / a) ^ 2) ^ k) =
      ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
          (k.factorial : ℂ) / a ^ (2 * k)) *
        ((((n : ℝ) ^ (2 * k) * Real.exp (-lam * (n : ℝ)) : ℝ)) : ℂ) := by
    push_cast; rw [← pow_mul, div_pow]; ring
  simp_rw [hterm_eq]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  have hpow_a : a ^ (-(2 * μ : ℝ) : ℂ) / a ^ (2 * k) =
      a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.cpow_natCast a (2 * k), div_eq_mul_inv, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ ha0]
    congr 1; push_cast; ring
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rcases eq_or_ne k 0 with rfl | hk0
  · have hsum0 : (∑' n : ℕ, (n : ℝ) ^ (2 * 0) * Real.exp (-lam * (n : ℝ))) =
        1 / lam + 1 / 2 + asympCoeffPlus lam 0 := by
      simpa using (hasSum_exp_sub_integral_zero hlam).tsum_eq
    rw [hsum0, mathieuExpSeriesPlusAsympCoeff_zero_right, branchPlusAsympCoeff_def,
      laplaceMathieuAsympCoeff_def]
    simp only [mul_zero, Nat.cast_zero, add_zero, pow_zero, ascPochhammer_zero, Polynomial.eval_one,
      Complex.ofReal_one, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one, zero_add,
      pow_one, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hlam0]; ring
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [(hasSum_pow_even_mul_exp_eq_asympCoeffPlus hk hlam).tsum_eq,
      mathieuExpSeriesPlusAsympCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
      branchPlusAsympCoeff_def, laplaceMathieuAsympCoeff_def]
    have hhk_c : (k.factorial : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hlam_pow : (lam : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hlam0
    calc ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) /
            a ^ (2 * k)) *
          (((((2 * k).factorial : ℝ) / lam ^ (2 * k + 1) + asympCoeffPlus lam k : ℝ)) : ℂ) *
          a ^ (-(2 * μ : ℝ) : ℂ)
        = (((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ)) *
            (((2 * k).factorial : ℂ) / (lam : ℂ) ^ (2 * k + 1) +
              Complex.ofReal (asympCoeffPlus lam k))) *
            (a ^ (-(2 * μ : ℝ) : ℂ) / a ^ (2 * k)) := by push_cast; ring
      _ = (((((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval μ * asympCoeffPlus lam k /
              (k.factorial : ℝ) : ℝ)) : ℂ) +
            (-1 : ℂ) ^ k * (((2 * k).factorial : ℂ) *
              Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              ((k.factorial : ℂ) * (lam : ℂ) ^ (2 * k + 1)))) *
            a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
          rw [hpow_a]; congr 1; push_cast; field_simp [hhk_c, hlam_pow]; ring

/-- Uniform sectorial all-orders error bound for $S_\mu^+(a; \lambda)$ (``). -/
theorem exists_norm_mathieuExpSeriesPlus_sub_sum_le (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℂ},
      a ∈ Complex.closedSector (Real.pi / 2 - δ) → 1 ≤ ‖a‖ →
      ‖mathieuExpSeriesPlus μ a lam -
          ∑ k ∈ Finset.range N,
            ((mathieuExpSeriesPlusAsympCoeff μ lam k : ℂ) +
              laplaceMathieuAsympCoeff μ lam k) *
              a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ)‖ ≤
        C * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_weighted_mathieuExpSeries_sub_sum_le
    (fun _ : ℕ ↦ (1 : ℂ)) (fun _ ↦ norm_one) μ hlam hδ0 hδ N
  refine ⟨C, hC0, fun {a} ha_sec ha1 ↦ ?_⟩
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hbd := hC ha_sec ha1
  rw [mathieuExpSeriesPlus_def]
  simp_rw [mathieuExpTermPlus_def] at hbd ⊢
  simp_rw [tsum_plus_moment_coeff_eq μ hlam ha0] at hbd
  simpa only [one_mul] using hbd

/-- Full-sector all-orders Poincaré asymptotic expansion of $S_\mu^+(a; \lambda)$ as
$\|a\| \to \infty$ on $|\arg a| \le \pi / 2 - \delta$. -/
theorem hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    HasAllOrdersPoincareExpansion
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.pi / 2 - δ)))
      (fun k a ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a ↦ mathieuExpSeriesPlus μ a lam)
      (fun k ↦ (mathieuExpSeriesPlusAsympCoeff μ lam k : ℂ) +
        laplaceMathieuAsympCoeff μ lam k) := by
  intro N
  obtain ⟨C, _, hbd⟩ := exists_norm_mathieuExpSeriesPlus_sub_sum_le μ hlam hδ0 hδ N
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [mem_inf_of_left (mem_comap.mpr ⟨Ici 1, mem_atTop 1, fun _ h ↦ h⟩),
    mem_inf_of_right (mem_principal_self _)] with a ha1 ha_sec
  have hrew : (fun k : ℕ ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) •
      ((mathieuExpSeriesPlusAsympCoeff μ lam k : ℂ) + laplaceMathieuAsympCoeff μ lam k)) =
      fun k : ℕ ↦ ((mathieuExpSeriesPlusAsympCoeff μ lam k : ℂ) +
        laplaceMathieuAsympCoeff μ lam k) * a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
    ext k; rw [smul_eq_mul, mul_comm]
  rw [hrew, ← Complex.ofReal_neg, Complex.norm_cpow_real,
    show -(2 * μ + 2 * (N : ℝ)) = -2 * μ - 2 * (N : ℝ) by ring]
  exact hbd ha_sec ha1

/-- Ray Poincaré asymptotic expansion of $r \mapsto S_\mu^+(r w; \lambda)$ as $r \to +\infty$
along any ray $w \in \Sigma_{\pi / 2}$. -/
theorem hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_ray (μ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {w : ℂ} (hw : w ∈ Complex.openSector (Real.pi / 2)) :
    HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ mathieuExpSeriesPlus μ ((r : ℂ) * w) lam)
      (fun k ↦ (mathieuExpSeriesPlusAsympCoeff μ lam k : ℂ) +
        laplaceMathieuAsympCoeff μ lam k) := by
  have hw' := Complex.mem_openSector_iff.mp hw
  set δ : ℝ := (Real.pi / 2 - |w.arg|) / 2
  intro N
  exact ((hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus μ hlam
    (by linarith [hw'.2]) (by linarith [abs_nonneg w.arg]) N).comp_tendsto
      (tendsto_ofReal_mul_closedSector hw)).congr_left fun _ ↦ rfl

/-- Full-sector all-orders Poincaré asymptotic expansion (``, Section 4) of
$S_\mu^+(a; \lambda) - J_\mu(a; \lambda)$ as $\|a\| \to \infty$ on
$|\arg a| \le \pi / 2 - \delta$. -/
theorem hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_sub_laplace (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    HasAllOrdersPoincareExpansion
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.pi / 2 - δ)))
      (fun k a ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a ↦ mathieuExpSeriesPlus μ a lam - laplaceMathieuIntegral μ a lam)
      (fun k ↦ (mathieuExpSeriesPlusAsympCoeff μ lam k : ℂ)) :=
  fun N ↦ (((hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus μ hlam hδ0 hδ).sub
    (hasAllOrdersPoincareExpansion_laplaceMathieuIntegral μ hlam hδ0 hδ)) N).congr_coeff
      fun _ _ ↦ add_sub_cancel_right _ _

/-- Ray Poincaré asymptotic expansion (``) of
$r \mapsto S_\mu^+(r w; \lambda) - J_\mu(r w; \lambda)$ as $r \to +\infty$ along any ray
$w \in \Sigma_{\pi / 2}$. -/
theorem hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_sub_laplace_ray (μ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {w : ℂ} (hw : w ∈ Complex.openSector (Real.pi / 2)) :
    HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ mathieuExpSeriesPlus μ ((r : ℂ) * w) lam -
        laplaceMathieuIntegral μ ((r : ℂ) * w) lam)
      (fun k ↦ (mathieuExpSeriesPlusAsympCoeff μ lam k : ℂ)) :=
  fun N ↦ (((hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_ray μ hlam hw).sub
    (hasAllOrdersPoincareExpansion_laplaceMathieuIntegral_ray μ hlam hw)) N).congr_coeff
      fun _ _ ↦ add_sub_cancel_right _ _

/-! ### 5. Stokes-Sector Failure Counterexample for $H_\mu^-(a; \lambda)$ -/

private lemma exp_six_ge_hundred : (100 : ℝ) ≤ Real.exp 6 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  calc (100 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6 := by norm_num
    _ ≤ (Real.exp 1) ^ 6 := by gcongr
    _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num

private lemma sin_div_sinh_counterexample_decomp {r t₀ t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    let w : ℂ := 1 + 2000 * Complex.I
    let a : ℂ := (r : ℂ) * w
    let α : ℝ := 4000000 - Real.pi
    let β : ℝ := 2000 + 2000 * Real.pi
    let u₀ : ℂ := -Complex.exp (((β * r * t₀ : ℝ) : ℂ) * Complex.I)
    let E : ℂ := Complex.exp (-(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I))
    let A : ℂ :=
      1 - Complex.exp (((-(8000000 * r * t) : ℝ) : ℂ) + (((4000 * r * t : ℝ) : ℂ) * Complex.I))
    let B : ℂ :=
      1 - Complex.exp
        (((-(2 * Real.pi * r * t) : ℝ) : ℂ) - (((4000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I))
    Complex.I * u₀ *
        (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) =
      ((Real.exp (α * r * t) : ℝ) : ℂ) * (E * A / B) := by
  intro w a α β u₀ E A B
  have ha_open : a ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by dsimp [a, w]; simp [hr])
  have hsh_ne : Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)) ≠ 0 :=
    sinh_pi_mul_ofReal_ne_zero ha_open ht
  have hz1 : 2000 * a * (t : ℂ) * Complex.I =
      ((-(4000000 * r * t) : ℝ) : ℂ) + (((2000 * r * t : ℝ) : ℂ) * Complex.I) := by
    dsimp [a, w]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hnz1 : -(2000 * a * (t : ℂ) * Complex.I) =
      (((4000000 * r * t : ℝ) : ℂ) - (((2000 * r * t : ℝ) : ℂ) * Complex.I)) := by
    dsimp [a, w]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hz2 : (Real.pi : ℂ) * a * (t : ℂ) =
      (((Real.pi * r * t : ℝ) : ℂ) + (((2000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)) := by
    dsimp [a, w]; push_cast; ring
  have hsin_eq : Complex.I * Complex.sin (2000 * a * (t : ℂ)) =
      (Complex.exp (2000 * a * (t : ℂ) * Complex.I) -
        Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))) / 2 := by
    rw [Complex.sin]
    calc Complex.I * ((Complex.exp (-(2000 * a * (t : ℂ)) * Complex.I) -
            Complex.exp (2000 * a * (t : ℂ) * Complex.I)) * Complex.I / 2)
        = (Complex.I * Complex.I) * (Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) -
            Complex.exp (2000 * a * (t : ℂ) * Complex.I)) / 2 := by rw [neg_mul]; ring
      _ = (Complex.exp (2000 * a * (t : ℂ) * Complex.I) -
            Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))) / 2 := by
          rw [Complex.I_mul_I]; ring
  have hnum_fac :
      Complex.exp (2000 * a * (t : ℂ) * Complex.I) -
        Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) =
      -Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) * A := by
    have hexp_mul :
        Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) * A =
          Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) -
            Complex.exp (2000 * a * (t : ℂ) * Complex.I) := by
      dsimp [A]; rw [mul_sub, mul_one, ← Complex.exp_add, hnz1, hz1]
      congr 2; push_cast; ring
    rw [neg_mul, hexp_mul, neg_sub]
  have hden_fac :
      Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) -
        Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ))) =
      Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) * B := by
    have hexp_mul :
        Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) * B =
          Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) -
            Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ))) := by
      dsimp [B]; rw [mul_sub, mul_one, ← Complex.exp_add, hz2]
      congr 2; push_cast; ring
    exact hexp_mul.symm
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hmul0 : Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) * B = 0 := by rw [hB0, mul_zero]
    rw [← hden_fac] at hmul0; apply hsh_ne; rw [Complex.sinh, hmul0, zero_div]
  have hlead :
      u₀ * (-Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))) /
        Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) =
      ((Real.exp (α * r * t) : ℝ) : ℂ) * E := by
    rw [hnz1, hz2, Complex.ofReal_exp]; dsimp [u₀, E, α, β]
    rw [mul_neg, neg_mul, neg_neg, ← Complex.exp_add, div_eq_mul_inv, ← Complex.exp_neg,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc Complex.I * u₀ *
          (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))
      = u₀ * (Complex.I * Complex.sin (2000 * a * (t : ℂ))) /
          Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)) := by ring
    _ = u₀ * (-Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) * A / 2) /
          (Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) * B / 2) := by
        rw [hsin_eq, hnum_fac, Complex.sinh, hden_fac]
    _ = (u₀ * (-Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))) /
          Complex.exp ((Real.pi : ℂ) * a * (t : ℂ))) * (A / B) := by
        field_simp [Complex.exp_ne_zero _, hB_ne]
    _ = ((Real.exp (α * r * t) : ℝ) : ℂ) * (E * A / B) := by rw [hlead]; ring

private lemma re_phase_ratio_ge_quarter {r t₀ t : ℝ} (hr : 2 ≤ r) (ht : 1 / 2 ≤ t)
    (ht0_le : t₀ ≤ t) (ht_diff : (2000 + 2000 * Real.pi) * r * (t - t₀) ≤ 1) :
    let β : ℝ := 2000 + 2000 * Real.pi
    let E : ℂ := Complex.exp (-(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I))
    let A : ℂ :=
      1 - Complex.exp (((-(8000000 * r * t) : ℝ) : ℂ) + (((4000 * r * t : ℝ) : ℂ) * Complex.I))
    let B : ℂ :=
      1 - Complex.exp
        (((-(2 * Real.pi * r * t) : ℝ) : ℂ) - (((4000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I))
    (1 / 4 : ℝ) ≤ (E * A / B).re := by
  intro β E A B
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hθ_nn : 0 ≤ β * r * (t - t₀) := mul_nonneg (by positivity) (sub_nonneg.mpr ht0_le)
  have hrt : 1 ≤ r * t := by nlinarith
  have hE_re : (7 / 25 : ℝ) ≤ E.re := by
    dsimp [E]
    rw [show -(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I) =
      (((-(β * r * (t - t₀)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, Real.cos_neg]
    set θ := β * r * (t - t₀)
    have hb := Real.cos_bound (x := θ) (by rwa [abs_of_nonneg hθ_nn])
    rw [abs_of_nonneg hθ_nn] at hb
    have hsq : θ ^ 2 ≤ 1 := by nlinarith
    have h4 : θ ^ 4 ≤ 1 := by nlinarith [sq_nonneg θ]
    linarith [(abs_le.mp hb).1]
  have hE_norm : ‖E‖ = 1 := by
    dsimp [E]
    rw [show -(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I) =
      (((-(β * r * (t - t₀)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hneg6 : Real.exp (-6) ≤ 1 / 100 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [exp_six_ge_hundred])
  have hA_sub : ‖A - 1‖ ≤ 1 / 100 := by
    dsimp [A]; rw [sub_sub_cancel_left, norm_neg, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero]
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hneg6
  have hB_sub : ‖B - 1‖ ≤ 1 / 100 := by
    dsimp [B]; rw [sub_sub_cancel_left, norm_neg, Complex.norm_exp]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hneg6
  have hB_norm : 99 / 100 ≤ ‖B‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) B
    rw [norm_one] at h1
    have hrev : ‖(1 : ℂ) - B‖ = ‖B - 1‖ := norm_sub_rev 1 B
    linarith
  have hB_pos : 0 < ‖B‖ := by linarith
  have hdiff_norm : ‖E * A / B - E‖ ≤ 3 / 100 := by
    rw [show E * A / B - E = (E * (A - 1) - E * (B - 1)) / B by
      field_simp [norm_pos_iff.mp hB_pos]; ring, norm_div]
    have hnum : ‖E * (A - 1) - E * (B - 1)‖ ≤ 2 / 100 := by
      calc ‖E * (A - 1) - E * (B - 1)‖
          ≤ ‖E * (A - 1)‖ + ‖E * (B - 1)‖ := norm_sub_le _ _
        _ = 1 * ‖A - 1‖ + 1 * ‖B - 1‖ := by rw [norm_mul, norm_mul, hE_norm]
        _ ≤ 1 * (1 / 100) + 1 * (1 / 100) := by gcongr
        _ = 2 / 100 := by ring
    exact (div_le_div₀ (by norm_num) hnum (by norm_num) hB_norm).trans (by norm_num)
  have hre_diff : |(E * A / B).re - E.re| ≤ 3 / 100 := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hdiff_norm
  linarith [(abs_le.mp hre_diff).1]

private lemma norm_sin_div_sinh_counterexample_le {r t : ℝ} (hr : 2 ≤ r) (ht : 0 < t) :
    let w : ℂ := 1 + 2000 * Complex.I
    let a : ℂ := (r : ℂ) * w
    let α : ℝ := 4000000 - Real.pi
    ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ ≤
      (if 1 / 2 ≤ Real.pi * r * t then (4 : ℝ) else 4002000) * Real.exp (α * r * t) := by
  intro w a α
  have hrt : 0 < r * t := mul_pos (by linarith) ht
  have hsin_bd : ‖Complex.sin (2000 * a * (t : ℂ))‖ ≤ Real.exp (4000000 * r * t) := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : ‖Complex.exp (2000 * a * (t : ℂ) * Complex.I)‖ ≤ Real.exp (4000000 * r * t) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (2000 * a * (t : ℂ) * Complex.I).re = -(4000000 * r * t) := by
        dsimp [a, w]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [hre]; nlinarith
    have h2 : ‖Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))‖ = Real.exp (4000000 * r * t) := by
      rw [Complex.norm_exp]; congr 1
      dsimp [a, w]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    calc ‖Complex.exp (-(2000 * a * (t : ℂ)) * Complex.I) -
            Complex.exp (2000 * a * (t : ℂ) * Complex.I)‖ / 2
        ≤ (‖Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))‖ +
            ‖Complex.exp (2000 * a * (t : ℂ) * Complex.I)‖) / 2 := by
          rw [neg_mul]; gcongr; exact norm_sub_le _ _
      _ ≤ (Real.exp (4000000 * r * t) + Real.exp (4000000 * r * t)) / 2 := by rw [h2]; gcongr
      _ = Real.exp (4000000 * r * t) := by ring
  have hsinh_bd : Real.sinh (Real.pi * r * t) ≤
      ‖Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ := by
    rw [Complex.sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Real.sinh_eq]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    calc Real.exp (Real.pi * r * t) - Real.exp (-(Real.pi * r * t))
        = ‖Complex.exp ((Real.pi : ℂ) * a * (t : ℂ))‖ -
            ‖Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ)))‖ := by
          rw [Complex.norm_exp, Complex.norm_exp]; congr 2 <;>
            (dsimp [a, w]; simp [Complex.mul_re])
      _ ≤ ‖Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) -
            Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ)))‖ := norm_sub_norm_le _ _
  have hdiv_le : ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ ≤
      Real.exp (4000000 * r * t) / Real.sinh (Real.pi * r * t) := by
    rw [norm_div]
    exact div_le_div₀ (by positivity) hsin_bd
      (Real.sinh_pos_iff.mpr (by positivity [Real.pi_pos])) hsinh_bd
  split_ifs with hbig
  · have hsh_low : (1 / 4 : ℝ) * Real.exp (Real.pi * r * t) ≤ Real.sinh (Real.pi * r * t) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hneg1 : Real.exp (-(2 * (Real.pi * r * t))) ≤ 1 / 2 := by
        calc Real.exp (-(2 * (Real.pi * r * t))) ≤ Real.exp (-1) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
          _ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      rw [Real.sinh_eq]
      have hfac : Real.exp (Real.pi * r * t) - Real.exp (-(Real.pi * r * t)) =
          Real.exp (Real.pi * r * t) * (1 - Real.exp (-(2 * (Real.pi * r * t)))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac]; nlinarith [Real.exp_pos (Real.pi * r * t)]
    calc ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖
        ≤ Real.exp (4000000 * r * t) / Real.sinh (Real.pi * r * t) := hdiv_le
      _ ≤ Real.exp (4000000 * r * t) / ((1 / 4 : ℝ) * Real.exp (Real.pi * r * t)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_low
      _ = 4 * Real.exp (α * r * t) := by
          dsimp [α]
          rw [show (4000000 - Real.pi) * r * t = 4000000 * r * t + -(Real.pi * r * t) by ring,
            Real.exp_add, Real.exp_neg]
          field_simp [(Real.exp_pos _).ne']
  · rw [not_le] at hbig
    have hhw : ‖w‖ ≤ 2001 := by
      dsimp [w]
      exact (norm_add_le (1 : ℂ) (2000 * Complex.I)).trans (by simp; norm_num)
    have ha_norm : ‖a‖ ≤ 2001 * r := by
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_comm 2001 r]
      exact mul_le_mul_of_nonneg_left hhw (by linarith)
    have h2a : ‖(2000 : ℂ) * a‖ ≤ 2000 * (2001 * r) := by
      rw [norm_mul, show ‖(2000 : ℂ)‖ = 2000 by norm_num]
      gcongr
    have hcos_bd : ∀ s ∈ uIoc (0 : ℝ) 1,
        ‖Complex.cos ((s : ℂ) * (2000 * a * (t : ℂ)))‖ ≤ Real.exp (4000000 * r * t) := by
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have he1 : ‖Complex.exp ((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I)‖ ≤
          Real.exp (4000000 * r * t) := by
        rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
        have hre : ((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I).re =
            -(4000000 * r * t * s) := by dsimp [a, w]; simp [Complex.mul_re]; ring
        rw [hre]; nlinarith [hs.1, hs.2]
      have he2 : ‖Complex.exp (-((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I))‖ ≤
          Real.exp (4000000 * r * t) := by
        rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
        have hre : (-((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I)).re =
            4000000 * r * t * s := by dsimp [a, w]; simp [Complex.mul_re]; ring
        rw [hre]; nlinarith [hs.1, hs.2]
      have hsum := norm_add_le (Complex.exp ((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I))
        (Complex.exp (-((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I)))
      rw [neg_mul]
      linarith
    have hsin_lin : ‖Complex.sin (2000 * a * (t : ℂ))‖ ≤
        2000 * (2001 * r) * t * Real.exp (4000000 * r * t) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Complex.sin ((s : ℂ) * (2000 * a * (t : ℂ))))
        (f' := fun s : ℝ ↦
          (2000 * a * (t : ℂ)) * Complex.cos ((s : ℂ) * (2000 * a * (t : ℂ))))
        (a := 0) (b := 1)
        (fun s _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * (2000 * a * (t : ℂ)))
              (2000 * a * (t : ℂ)) s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (2000 * a * (t : ℂ))
          exact ((Complex.hasDerivAt_sin ((s : ℂ) * (2000 * a * (t : ℂ)))).comp s
            hlin).congr_deriv (mul_comm _ _))
        ((by fun_prop : Continuous fun s : ℝ ↦
          (2000 * a * (t : ℂ)) *
            Complex.cos ((s : ℂ) * (2000 * a * (t : ℂ)))).intervalIntegrable 0 1)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.sin_zero,
        sub_zero] at hftc
      rw [← hftc]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2000 * (2001 * r) * t * Real.exp (4000000 * r * t)) fun s hs ↦ ?_).trans
        (by simp)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hcos_s := hcos_bd s hs
      have h2at : ‖(2000 : ℂ) * a‖ * t ≤ 2000 * (2001 * r) * t :=
        mul_le_mul_of_nonneg_right h2a ht.le
      exact mul_le_mul h2at hcos_s (norm_nonneg _) (by positivity)
    have hsh_ge : Real.pi * r * t ≤ ‖Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ :=
      (Real.self_le_sinh_iff.mpr (by positivity)).trans hsinh_bd
    have h4m_le : Real.exp (4000000 * r * t) ≤ 3 * Real.exp (α * r * t) := by
      have he1 : Real.exp (Real.pi * r * t) ≤ 3 := by
        have : Real.exp (Real.pi * r * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_one_lt_d9]
      have hexp_split :
          Real.exp (4000000 * r * t) = Real.exp (Real.pi * r * t) * Real.exp (α * r * t) := by
        dsimp [α]; rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      exact mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    have hstep1 :
        ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ ≤
          (2000 * (2001 * r) * t * Real.exp (4000000 * r * t)) / (Real.pi * r * t) := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hsin_lin (by positivity) hsh_ge
    have hstep2 :
        (2000 * (2001 * r) * t * Real.exp (4000000 * r * t)) / (Real.pi * r * t) =
          (4002000 / Real.pi) * Real.exp (4000000 * r * t) := by
      have hr0 : r ≠ 0 := by linarith
      field_simp [Real.pi_ne_zero, hr0, ht.ne']; ring
    have hstep3 : (4002000 / Real.pi) * Real.exp (4000000 * r * t) ≤
        1334000 * (3 * Real.exp (α * r * t)) := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1334 : 4002000 / Real.pi ≤ 1334000 := by rw [div_le_iff₀ Real.pi_pos]; linarith
      exact mul_le_mul h1334 h4m_le (Real.exp_pos _).le (by positivity)
    linarith

private lemma norm_branchIntegralMinus_counterexample_ge {r : ℝ} (hr : 2 ≤ r) :
    let w : ℂ := 1 + 2000 * Complex.I
    let α : ℝ := 4000000 - Real.pi
    let δ : ℝ := (1 / 10000 : ℝ) / r
    (1 / 3 : ℝ) * Real.sqrt δ * Real.exp (α * r * (1 - δ)) -
        (4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) -
        8004000 * Real.exp (α * r / 2) ≤
      ‖branchIntegralMinus (1 / 2) ((r : ℂ) * w) 2000‖ := by
  intro w α δ
  let a : ℂ := (r : ℂ) * w
  let β : ℝ := 2000 + 2000 * Real.pi
  let t₀ : ℝ := 1 - δ
  let u₀ : ℂ := -Complex.exp (((β * r * t₀ : ℝ) : ℂ) * Complex.I)
  have ha_open : a ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by dsimp [a, w]; simp; linarith)
  have hα_gt : (3999996 : ℝ) < α := by dsimp [α]; linarith [Real.pi_lt_four]
  have hα_pos : 0 < α := by linarith
  have hβ_lt : β < 10000 := by dsimp [β]; linarith [Real.pi_lt_four]
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 / 10000 := by
    dsimp [δ]
    calc (1 / 10000 : ℝ) / r ≤ (1 / 10000) / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
      _ < 1 / 10000 := by norm_num
  have ht₀_gt : 1 / 2 < t₀ := by dsimp [t₀]; linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have ht₀_le1 : t₀ ≤ 1 := by dsimp [t₀]; linarith
  let f : ℝ → ℂ := fun t ↦
    (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
      (((1 - t ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hf_int : IntegrableOn f (Set.Ioo 0 1) :=
    integrableOn_branchIntegralMinus_integrand (μ := 1 / 2) 2000 (by norm_num) ha_open
  have hbranch_eq : branchIntegralMinus (1 / 2) a 2000 = ∫ t in Set.Ioo (0 : ℝ) 1, f t := by
    dsimp [f]
    rw [branchIntegralMinus_def, show ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 0 by norm_num,
      Complex.cpow_zero, one_mul]
    simp
  let g : ℝ → ℂ := fun t ↦ Complex.I * u₀ * f t
  have hg_int : IntegrableOn g (Set.Ioo 0 1) := hf_int.const_mul (Complex.I * u₀)
  have hu₀_norm : ‖Complex.I * u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hnorm_ge : ∫ t in Set.Ioo (0 : ℝ) 1, (g t).re ≤ ‖branchIntegralMinus (1 / 2) a 2000‖ := by
    rw [hbranch_eq]
    calc ∫ t in Set.Ioo (0 : ℝ) 1, (g t).re
        = (∫ t in Set.Ioo (0 : ℝ) 1, g t).re := by
            simp_rw [← Complex.reCLM_apply]
            exact Complex.reCLM.integral_comp_comm hg_int
      _ ≤ ‖∫ t in Set.Ioo (0 : ℝ) 1, g t‖ := Complex.re_le_norm _
      _ = ‖Complex.I * u₀ * ∫ t in Set.Ioo (0 : ℝ) 1, f t‖ := by rw [integral_const_mul]
      _ = ‖∫ t in Set.Ioo (0 : ℝ) 1, f t‖ := by rw [norm_mul, hu₀_norm, one_mul]
  have hg_re_int : IntegrableOn (fun t : ℝ ↦ (g t).re) (Set.Ioo 0 1) :=
    Complex.reCLM.integrable_comp hg_int
  have hsplit :
      ∫ t in Set.Ioo (0 : ℝ) 1, (g t).re =
        (∫ t in Set.Ioo (0 : ℝ) t₀, (g t).re) + ∫ t in Set.Ioo t₀ 1, (g t).re := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) t₀) (Set.Ioo t₀ 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
    have h1 := setIntegral_union hdisj measurableSet_Ioo
      (hg_re_int.mono_set (Ioo_subset_Ioo_right ht₀_le1))
      (hg_re_int.mono_set (Ioo_subset_Ioo_left ht₀_pos.le))
    have h2 : Set.Ioo (0 : ℝ) 1 \ {t₀} = Set.Ioo 0 t₀ ∪ Set.Ioo t₀ 1 := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · rintro ⟨⟨h0, h1x⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr ⟨hgt, h1x⟩
      · rintro (⟨h0, hlt⟩ | ⟨hgt, h1x⟩) <;> refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have h3 := setIntegral_sdiff (MeasurableSet.singleton t₀) hg_re_int
      (Set.singleton_subset_iff.mpr ⟨ht₀_pos, by dsimp [t₀]; linarith⟩)
    simp only [integral_singleton, Measure.real_def, measure_singleton, ENNReal.toReal_zero,
      zero_smul, sub_zero] at h3
    rw [← h1, ← h2, h3]
  have h_left :
      -(4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) - 8004000 * Real.exp (α * r / 2) ≤
        ∫ t in Set.Ioo (0 : ℝ) t₀, (g t).re := by
    have hsub : Set.Ioo (0 : ℝ) t₀ ⊆ Set.Ioo 0 1 := Ioo_subset_Ioo_right ht₀_le1
    let M₁ : ℝ := 4 / Real.sqrt δ
    let C₁ : ℝ := 8004000 * Real.exp (α * r / 2)
    have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hdom_int : IntegrableOn (fun t : ℝ ↦ M₁ * Real.exp (α * r * t) + C₁) (Set.Ioo 0 t₀) :=
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id'))).integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)))
    have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖g t‖ ≤ M₁ * Real.exp (α * r * t) + C₁ := by
      intro t ht
      have hq := norm_sin_div_sinh_counterexample_le hr ht.1
      dsimp only [g, f, M₁, C₁]
      rw [← mul_assoc, norm_mul, hu₀_norm, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, ht₀_le1]) _)]
      have heq_norm : ‖Complex.sin (2000 * ↑r * w * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ /
          (1 - t ^ 2) ^ (1 / 2 : ℝ) =
        ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ /
          (1 - t ^ 2) ^ (1 / 2 : ℝ) := by congr 4; dsimp [a]; ring
      rw [heq_norm]
      split_ifs at hq with hbig
      · have hden : Real.sqrt δ ≤ (1 - t ^ 2) ^ (1 / 2 : ℝ) := by
          have h1 : δ ≤ 1 - t ^ 2 := by
            have h1t : δ ≤ 1 - t := by dsimp [t₀] at ht ⊢; linarith [ht.2]
            nlinarith [ht.1, ht.2, ht₀_le1]
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hδ_pos.le h1 (by norm_num)
        have h1 : ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ /
              (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ (4 / Real.sqrt δ) * Real.exp (α * r * t) := by
          calc ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ /
                  (1 - t ^ 2) ^ (1 / 2 : ℝ)
              ≤ (4 * Real.exp (α * r * t)) / Real.sqrt δ :=
                div_le_div₀ (by positivity) hq (Real.sqrt_pos.mpr hδ_pos) hden
            _ = (4 / Real.sqrt δ) * Real.exp (α * r * t) := by ring
        exact h1.trans (le_add_of_nonneg_right hC₁_nn)
      · push Not at hbig
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have ht_half : t ≤ 1 / 2 := by nlinarith [ht.1, mul_pos (by linarith : (0 : ℝ) < r) ht.1]
        have hden : (1 / 2 : ℝ) ≤ (1 - t ^ 2) ^ (1 / 2 : ℝ) := by
          calc (1 / 2 : ℝ) = ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
            _ ≤ (1 - t ^ 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) (by nlinarith [ht.1]) (by norm_num)
        have hexp : Real.exp (α * r * t) ≤ Real.exp (α * r / 2) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_pos hα_pos (show 0 < r by linarith)])
        have h2 : ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ /
              (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ 8004000 * Real.exp (α * r / 2) := by
          calc ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ /
                  (1 - t ^ 2) ^ (1 / 2 : ℝ)
              ≤ (4002000 * Real.exp (α * r * t)) / (1 / 2 : ℝ) :=
                div_le_div₀ (by positivity) hq (by norm_num) hden
            _ ≤ (4002000 * Real.exp (α * r / 2)) / (1 / 2 : ℝ) := by gcongr
            _ = 8004000 * Real.exp (α * r / 2) := by ring
        exact h2.trans (le_add_of_nonneg_left (mul_nonneg hM₁_nn (Real.exp_pos _).le))
    have hint_exp_le : ∫ t in Set.Ioo (0 : ℝ) t₀, Real.exp (α * r * t) ≤
        Real.exp (α * r * (1 - δ)) / (α * r) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ Real.exp (α * r * t) / (α * r))
        (f' := fun t : ℝ ↦ Real.exp (α * r * t))
        (a := 0) (b := t₀)
        (fun t _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ α * r * x) (α * r) t := by
            simpa using (hasDerivAt_id' t).const_mul (α * r)
          refine ((hlin.exp).div_const (α * r)).congr_deriv ?_
          field_simp [hα_pos.ne', (show 0 < r by linarith).ne'])
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)
      rw [intervalIntegral.integral_of_le ht₀_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      rw [hftc]; dsimp [t₀]; linarith [show 0 ≤ Real.exp (α * r * 0) / (α * r) by positivity]
    have hnorm_le : ‖∫ t in Set.Ioo (0 : ℝ) t₀, g t‖ ≤
        (4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) +
          8004000 * Real.exp (α * r / 2) := by
      calc ‖∫ t in Set.Ioo (0 : ℝ) t₀, g t‖
          ≤ ∫ t in Set.Ioo (0 : ℝ) t₀, ‖g t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioo (0 : ℝ) t₀, (M₁ * Real.exp (α * r * t) + C₁) :=
            setIntegral_mono_on (hg_int.mono_set hsub).norm hdom_int measurableSet_Ioo hbd
        _ = M₁ * (∫ t in Set.Ioo (0 : ℝ) t₀, Real.exp (α * r * t)) +
              (∫ _ in Set.Ioo (0 : ℝ) t₀, C₁) := by
            rw [integral_add (f := fun t : ℝ ↦ M₁ * Real.exp (α * r * t)) (g := fun _ : ℝ ↦ C₁)
              ((continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id'))).integrableOn_Icc.mono_set
                  Ioo_subset_Icc_self)
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)), integral_const_mul]
        _ ≤ M₁ * (Real.exp (α * r * (1 - δ)) / (α * r)) + 1 * C₁ := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht₀_pos.le, sub_zero]
            exact add_le_add (mul_le_mul_of_nonneg_left hint_exp_le hM₁_nn)
              (mul_le_mul_of_nonneg_right ht₀_le1 hC₁_nn)
        _ = (4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) +
              8004000 * Real.exp (α * r / 2) := by
              dsimp [M₁, C₁]
              rw [div_mul_div_comm, one_mul, mul_comm (Real.sqrt δ) (α * r)]; ring
    have hre_abs : |∫ t in Set.Ioo (0 : ℝ) t₀, (g t).re| ≤
        (4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) +
          8004000 * Real.exp (α * r / 2) := by
      simp_rw [← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm (hg_int.mono_set hsub)]
      exact (Complex.abs_re_le_norm _).trans hnorm_le
    linarith [(abs_le.mp hre_abs).1]
  have h_right :
      (1 / 3 : ℝ) * Real.sqrt δ * Real.exp (α * r * (1 - δ)) ≤
        ∫ t in Set.Ioo t₀ 1, (g t).re := by
    have hsub : Set.Ioo t₀ 1 ⊆ Set.Ioo 0 1 := Ioo_subset_Ioo_left ht₀_pos.le
    let c₀ : ℝ := (1 / 6 : ℝ) * Real.exp (α * r * (1 - δ))
    have hdom_rpow : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo t₀ 1) := by
      have hi := (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 1 - t₀) (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1
      rw [sub_zero, sub_sub_cancel] at hi
      exact hi.2.mono_set Ioo_subset_Ioc_self
    have hpt_ge : ∀ t ∈ Set.Ioo t₀ 1, c₀ * (1 - t) ^ (-(1 / 2 : ℝ)) ≤ (g t).re := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht_pos, ht.2]
      have hdecomp := sin_div_sinh_counterexample_decomp (r := r) (t₀ := t₀) (by linarith) ht_pos
      have hdiff_le : β * r * (t - t₀) ≤ 1 := by
        have hsub_δ : t - t₀ ≤ δ := by dsimp [t₀] at ht ⊢; linarith [ht.2]
        have hβδ : β * r * δ ≤ 1 := by
          dsimp [δ]; rw [mul_assoc, mul_div_cancel₀ _ (by linarith : r ≠ 0)]; linarith
        nlinarith [ht.1]
      have hre_q := re_phase_ratio_ge_quarter hr (by linarith [ht.1]) ht.1.le hdiff_le
      have hg_eq : (g t).re = Real.exp (α * r * t) *
          (Complex.exp (-(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I)) *
            (1 - Complex.exp (((-(8000000 * r * t) : ℝ) : ℂ) +
              (((4000 * r * t : ℝ) : ℂ) * Complex.I))) /
            (1 - Complex.exp (((-(2 * Real.pi * r * t) : ℝ) : ℂ) -
              (((4000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)))).re /
          (1 - t ^ 2) ^ (1 / 2 : ℝ) := by
        change (Complex.I * u₀ * (Complex.sin (2000 * a * (t : ℂ)) /
          Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)) /
          (((1 - t ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ))).re = _
        have hdecomp' : Complex.I * u₀ *
            (Complex.sin (2000 * a * (t : ℂ)) /
              Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) =
          ((Real.exp (α * r * t) : ℝ) : ℂ) *
            (Complex.exp (-(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I)) *
              (1 - Complex.exp (((-(8000000 * r * t) : ℝ) : ℂ) +
                (((4000 * r * t : ℝ) : ℂ) * Complex.I))) /
              (1 - Complex.exp (((-(2 * Real.pi * r * t) : ℝ) : ℂ) -
                (((4000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)))) := hdecomp
        rw [show Complex.I * u₀ * (Complex.sin (2000 * a * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)) /
            (((1 - t ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
            ((((1 - t ^ 2) ^ (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) *
              (Complex.I * u₀ * (Complex.sin (2000 * a * (t : ℂ)) /
                Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))) by
            rw [Complex.ofReal_inv, div_eq_mul_inv]; ring,
          hdecomp', ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      have hexp_ge : Real.exp (α * r * (1 - δ)) ≤ Real.exp (α * r * t) := by
        have ht_ge : 1 - δ ≤ t := ht.1.le
        exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hα_pos (show 0 < r by linarith)])
      have hden_le : (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) := by
        calc (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ ((9 / 4 : ℝ) * (1 - t)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow h1t2_pos.le (by nlinarith [ht_pos, ht.2]) (by norm_num)
          _ = ((9 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) h1t_pos.le
          _ = (3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      have hinv_ge : (2 / 3 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) ≤ ((1 - t ^ 2) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [Real.rpow_neg h1t_pos.le]
        calc (2 / 3 : ℝ) * ((1 - t) ^ (1 / 2 : ℝ))⁻¹
            = ((3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ))⁻¹ := by ring
          _ ≤ ((1 - t ^ 2) ^ (1 / 2 : ℝ))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos h1t2_pos _) hden_le
      rw [hg_eq, div_eq_mul_inv]; dsimp [c₀]
      calc (1 / 6 : ℝ) * Real.exp (α * r * (1 - δ)) * (1 - t) ^ (-(1 / 2 : ℝ))
          = (Real.exp (α * r * (1 - δ)) * (1 / 4 : ℝ)) *
              ((2 / 3 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (Real.exp (α * r * t) * _) * ((1 - t ^ 2) ^ (1 / 2 : ℝ))⁻¹ :=
            mul_le_mul (mul_le_mul hexp_ge hre_q (by norm_num) (Real.exp_pos _).le) hinv_ge
              (by positivity) (by positivity)
    have hint_rpow : ∫ t in Set.Ioo t₀ 1, (1 - t) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt δ := by
      have hi := integral_rpow (a := (0 : ℝ)) (b := 1 - t₀) (r := -(1 / 2 : ℝ))
        (Or.inl (by norm_num))
      have hic := (intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := t₀) (b := 1)).trans (by
          simpa [Real.zero_rpow (by norm_num : (-(1 / 2 : ℝ) + 1) ≠ 0)] using hi)
      rw [intervalIntegral.integral_of_le ht₀_le1,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hic
      rw [hic, show (1 - t₀) = δ by dsimp [t₀]; ring,
        show (-2⁻¹ + 1 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]; ring
    calc (1 / 3 : ℝ) * Real.sqrt δ * Real.exp (α * r * (1 - δ))
        = c₀ * (2 * Real.sqrt δ) := by dsimp [c₀]; ring
      _ = ∫ t in Set.Ioo t₀ 1, c₀ * (1 - t) ^ (-(1 / 2 : ℝ)) := by
          rw [integral_const_mul, hint_rpow]
      _ ≤ ∫ t in Set.Ioo t₀ 1, (g t).re :=
          setIntegral_mono_on (hdom_rpow.const_mul c₀) (hg_re_int.mono_set hsub)
            measurableSet_Ioo hpt_ge
  linarith

/-- Stokes-sector failure counterexample for $H_\mu^-(a; \lambda)$ (``): for
$\mu = 1 / 2$, $\lambda = 2000$, and the ray $w = 1 + 2000 i \in \Sigma_{\pi / 2}$ with
$|\arg w| = \arctan 2000 > \arctan(\pi / 2000)$, $H_{1/2}^-(r w; 2000)$ grows exponentially as
$r \to +\infty$ and therefore does not admit the Poincaré expansion (``) outside the
Stokes sector $|\arg a| < \arctan(\pi / \lambda)$. -/
theorem not_hasPoincareExpansion_branchIntegralMinus_outside_stokes :
    let w : ℂ := 1 + 2000 * Complex.I
    w ∈ Complex.openSector (Real.pi / 2) ∧
      Real.arctan (Real.pi / 2000) < |w.arg| ∧
      ¬ HasPoincareExpansion atTop
        (fun k (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) + 2 * (k : ℝ) : ℝ) : ℂ))
        (fun r : ℝ ↦ branchIntegralMinus (1 / 2) ((r : ℂ) * w) 2000)
        (fun k ↦ (branchMinusAsympCoeff (1 / 2) 2000 k : ℂ)) 1 := by
  intro w
  have hw_open : w ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by dsimp [w]; simp)
  have hw_arg : Real.arctan (Real.pi / 2000) < |w.arg| := by
    have hw_arg_eq : w.arg = Real.arctan 2000 := by
      have htan : Real.tan w.arg = 2000 := by rw [Complex.tan_arg]; dsimp [w]; simp
      have hmem := (Complex.mem_openSector_iff.mp hw_open).2
      rw [abs_lt] at hmem; rw [← htan, Real.arctan_tan hmem.1 hmem.2]
    rw [hw_arg_eq, abs_of_pos (Real.arctan_pos.mpr (by norm_num))]
    exact Real.arctan_strictMono (by linarith [Real.pi_lt_four])
  refine ⟨hw_open, hw_arg, fun hexp ↦ ?_⟩
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff] at hexp
  obtain ⟨C, hC⟩ := hexp
  rw [eventually_atTop] at hC
  obtain ⟨R₀, hR₀⟩ := hC
  let α : ℝ := 4000000 - Real.pi
  have hα_gt : (3999996 : ℝ) < α := by dsimp [α]; linarith [Real.pi_lt_four]
  have hα_pos : 0 < α := by linarith
  let c₀ : ℂ := (branchMinusAsympCoeff (1 / 2) 2000 0 : ℂ)
  let R : ℝ := max (max R₀ 10000) (|C| + ‖c₀‖ + 1)
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left R₀ 10000).trans (le_max_left _ _)
  have hR_ge_10k : 10000 ≤ R := (le_max_right R₀ 10000).trans (le_max_left _ _)
  have hR_large : |C| + ‖c₀‖ + 1 ≤ R := le_max_right _ _
  have hbigO := hR₀ R hR_ge_R₀
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one,
    smul_eq_mul] at hbigO
  have hwn_ge1 : 1 ≤ ‖w‖ := by
    have : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have hwre : w.re = 1 := by dsimp [w]; simp
    linarith
  have hnorm_m1 : ‖((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real,
      show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hnorm_m3 : ‖((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) + 2 * (1 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real,
      show -(2 * (1 / 2 : ℝ) + 2 * (1 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
  have hbranch_upp : ‖branchIntegralMinus (1 / 2) ((R : ℂ) * w) 2000‖ ≤ |C| + ‖c₀‖ := by
    have h1 := norm_sub_norm_le (branchIntegralMinus (1 / 2) ((R : ℂ) * w) 2000)
      (((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) : ℝ) : ℂ) * c₀)
    have h2 : C * ‖((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) + 2 * (1 : ℝ) : ℝ) : ℂ)‖ ≤ |C| :=
      (mul_le_mul (le_abs_self C) hnorm_m3 (norm_nonneg _) (abs_nonneg C)).trans
        (le_of_eq (mul_one _))
    have h3 : ‖((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) : ℝ) : ℂ) * c₀‖ ≤ ‖c₀‖ := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hnorm_m1 (norm_nonneg _)).trans
        (le_of_eq (one_mul _))
    linarith
  have hbranch_low := norm_branchIntegralMinus_counterexample_ge (by linarith : 2 ≤ R)
  dsimp only at hbranch_low
  let δ : ℝ := (1 / 10000 : ℝ) / R
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
  have hRδ : R * δ = 1 / 10000 := by dsimp [δ]; field_simp [(show 0 < R by linarith).ne']
  have hsqrt_ge : 1 ≤ R * Real.sqrt δ := by
    have hsq2 : 1 ≤ (R * Real.sqrt δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_pos.le, show R ^ 2 * δ = R * (R * δ) by ring, hRδ]; linarith
    nlinarith [show 0 < R * Real.sqrt δ by positivity]
  have hlead_ge : (1 / (4 * R)) * Real.exp (α * R * (1 - δ)) ≤
      ((1 / 3 : ℝ) * Real.sqrt δ - 4 / (α * R * Real.sqrt δ)) * Real.exp (α * R * (1 - δ)) := by
    have h1 : 4 / (α * R * Real.sqrt δ) = (4 / (α * (1 / 10000))) * Real.sqrt δ := by
      rw [div_eq_iff (by positivity)]
      calc (4 : ℝ) = (4 / (α * (1 / 10000))) * (α * (R * (Real.sqrt δ * Real.sqrt δ))) := by
            rw [hsq, hRδ]; field_simp [hα_pos.ne']
        _ = (4 / (α * (1 / 10000))) * Real.sqrt δ * (α * R * Real.sqrt δ) := by ring
    have hsub_c : (1 / 4 : ℝ) ≤ (1 / 3 : ℝ) - 4 / (α * (1 / 10000)) := by
      have : 4 ≤ (1 / 12 : ℝ) * (α * (1 / 10000)) := by linarith
      have : 4 / (α * (1 / 10000)) ≤ 1 / 12 := (div_le_iff₀ (by positivity)).mpr this
      linarith
    have hcoeff : 1 / (4 * R) ≤ ((1 / 3 : ℝ) - 4 / (α * (1 / 10000))) * Real.sqrt δ := by
      rw [div_le_iff₀ (by linarith)]
      have hmul : (1 / 4 : ℝ) * 1 ≤ ((1 / 3 : ℝ) - 4 / (α * (1 / 10000))) * (R * Real.sqrt δ) :=
        mul_le_mul hsub_c hsqrt_ge zero_le_one (by linarith)
      linarith [show ((1 / 3 : ℝ) - 4 / (α * (1 / 10000))) * (R * Real.sqrt δ) =
        ((1 / 3 : ℝ) - 4 / (α * (1 / 10000))) * Real.sqrt δ * R by ring]
    rw [h1, ← sub_mul]
    exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  have hexp_gap : 8004001 * Real.exp (α * R / 2) ≤ (1 / (4 * R)) * Real.exp (α * R * (1 - δ)) := by
    have hsplit_exp : Real.exp (α * R * (1 - δ)) =
        Real.exp (α * R / 2) * Real.exp (α * R * (1 / 2 - δ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hδ_small : δ ≤ 1 / 100 := by dsimp [δ]; rw [div_le_iff₀ (by linarith)]; linarith
    have hy_ge : 1000000 * R ≤ α * R * (1 / 2 - δ) := by nlinarith
    have hbig_exp : 4 * (8004001 * R) ≤ Real.exp (α * R * (1 / 2 - δ)) := by
      have hy2 := Real.add_one_le_exp (α * R * (1 / 2 - δ) / 2)
      have hsq_exp : Real.exp (α * R * (1 / 2 - δ)) =
          Real.exp (α * R * (1 / 2 - δ) / 2) * Real.exp (α * R * (1 / 2 - δ) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsq_exp]; nlinarith
    rw [hsplit_exp, ← mul_assoc, one_div, inv_mul_eq_div, div_mul_eq_mul_div,
      le_div_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (α * R / 2)]
  have hexp_half_gt : |C| + ‖c₀‖ + 1 ≤ Real.exp (α * R / 2) := by
    have := Real.add_one_le_exp (α * R / 2); nlinarith
  linarith

end Papers.arxiv_2111_09623

end
