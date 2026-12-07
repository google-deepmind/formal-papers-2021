module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method applied to partial differential equations and analytic approximants for
   interface growth under shear", arXiv:2103.08356 (v4), https://arxiv.org/abs/2103.08356, DOI:
   https://doi.org/10.1103/PhysRevResearch.3.033113. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08356.TestCasesBlackScholes
public import Papers.arxiv_2103_08356.GeneralNonlinearity
public import Papers.arxiv_2103_08356.InterfacePeriodicFourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Counterexamples for Compiled Formula Discrepancies in `arXiv:2103.08356v4`

Provides concrete, genuine-carrier counterexamples under all standing assumptions of Berx and
Indekeu (`arXiv:2103.08356v4`) demonstrating the seven algebraic and typographical discrepancies
in compiled equations of `BLUESPDE21JulyResub.tex`:

1. **Nonlinear Black–Scholes first BLUES approximant (`eq:black_scholes_blues_approximants`,
   line 516)**: prints $4r + \sigma^2$ instead of $4r - \sigma^2$ in the $S_0\mathrm{e}^{rt}$
   numerator, failing the initial condition $u^{(1)}(s,0) = f(s)$ (`bsBluesOnePrinted_ne_ic`).
2. **Nonlinear Black–Scholes second BLUES approximant (`eq:black_scholes_blues_approximants`,
   line 518)**: prints denominator $512 r \rho^3$ instead of $512 r^3 \rho$ in the leading
   $\mathrm{e}^{rt}$ term, failing $u^{(2)}(s,0) = f(s)$ (`bsBluesTwoPrinted_ne_ic`).
3. **Nonlinear Black–Scholes first GVIM approximant (`eq:black_scholes_gvim_approximants`,
   line 476)**: prints $\mathrm{e}^{-rt}$ in place of $\mathrm{e}^{rt}$, violating the GVIM
   Green-function recurrence (`bsGvimOnePrinted_ne_recurrence`).
4. **Nonlinear Black–Scholes second GVIM approximant (`eq:black_scholes_gvim_approximants`,
   line 477)**: prints $-S_0(4r + \sigma^3)^2 / (1024 r^3 \rho)$ in place of
   $-S_0\sigma^2(4r + \sigma^2)^2 / (1024 r^3 \rho)$, omitting $\sigma^2$ and replacing
   $\sigma^2$ with $\sigma^3$ (`bsGvimTwoPrinted_ne_expected`).
5. **Odd shifted Gaussian moment (`eq:lambda`, line 596)**: prints $\sqrt{\alpha c^2 x^2} =
   |cx|\sqrt{\alpha}$ in place of $cx\sqrt{\alpha}$, giving the wrong sign for $x < 0$
   (`xiOddPrinted_ne_shiftedGaussianMoment`).
6. **Appendix B second BLUES Fourier mode $a_0(t)$ (`app:fourier`, line 911)**: prints
   $(3 + \mathrm{e}^{-2Dt})$ in place of $(1 + 3\mathrm{e}^{-2Dt})$, yielding asymptotic excess
   $9/32 = 0.28125$ instead of $25/96 \approx 0.2604$ in `eq:Delta`
   (`a0BluesPrinted_limit_ne_delta`).
7. **Appendix B second-order PT modes $a_1, a_3, b_3$ (`app:fourier`, lines 923, 939, 971)**:
   omit diffusive damping $\mathrm{e}^{-p^2 D(t-s)}$ and tend to nonzero constants instead of $0$
   (`ptPrinted_limits_ne_zero`).

## Source correspondence

- Lines 476, 477, 516, 518, 596, 813, 820, 911, 923, 939, 971, 980, 984 in
  `BLUESPDE21JulyResub.tex`.

## Formalization notes

See `Papers/arxiv_2103_08356/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2103_08356

open Filter Topology

public section

/-! ### 1. Nonlinear Black–Scholes BLUES Approximants (`eq:black_scholes_blues_approximants`) -/

/-- Printed first BLUES approximant $u^{(1)}(s,t)$ in `eq:black_scholes_blues_approximants`
(line 516) with numerator $4r + \sigma^2$ in the $S_0 \mathrm{e}^{rt}$ coefficient. -/
noncomputable def bsBluesOnePrinted (r σ ρ S0 s t : ℝ) : ℝ :=
  (s - Real.sqrt (s * S0) / ρ - S0 * (4 * r + σ ^ 2) / (16 * r * ρ)) * Real.exp (r * t) -
    (r * s - (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt (s * S0)) * Real.exp (r * t) * t -
    σ ^ 2 * S0 / (16 * r * ρ) * Real.exp (2 * r * t)

/-- Under standing assumptions ($r = 1 > 0, \sigma = 1 > 0, \rho = -2 < 0, S_0 = 4 > 0,
s = 1 > 0$), `bsBluesOnePrinted` evaluates to $11/4$ at $t = 0$, failing `blackScholesIC` ($5/2$)
and `bluesOdeIter ... 1`. -/
theorem bsBluesOnePrinted_ne_ic :
    let r : ℝ := 1
    let σ : ℝ := 1
    let ρ : ℝ := -2
    let S0 : ℝ := 4
    let s : ℝ := 1
    0 < r ∧ 0 < σ ∧ ρ < 0 ∧ 0 < S0 ∧ 0 < s ∧
      bsBluesOnePrinted r σ ρ S0 s 0 ≠ blackScholesIC ρ S0 s ∧
      bsBluesOnePrinted r σ ρ S0 s 0 ≠
        bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 1 s 0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simp only [bsBluesOnePrinted, blackScholesIC_apply, mul_zero, Real.exp_zero, mul_one]
    have hsq : Real.sqrt (1 * 4) = 2 := by
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  · rw [bluesOdeIter_blackScholes_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp only [bsBluesOnePrinted, mul_zero, Real.exp_zero, mul_one]
    have hsq : Real.sqrt (1 * 4) = 2 := by
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num

/-- Printed second BLUES approximant $u^{(2)}(s,t)$ in `eq:black_scholes_blues_approximants`
(line 518) with denominator $512 r \rho^3$ in the first constant term. -/
noncomputable def bsBluesTwoPrinted (r σ ρ S0 s t : ℝ) : ℝ :=
  (s - Real.sqrt (s * S0) / ρ -
      S0 * (4 * r - σ ^ 2) ^ 2 * (8 * r - σ ^ 2) / (512 * r * ρ ^ 3)) * Real.exp (r * t) -
    (r * s - (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt (s * S0)) * Real.exp (r * t) * t +
    (r ^ 2 * s - (4 * r - σ ^ 2) ^ 2 / (64 * ρ) * Real.sqrt (s * S0)) *
      (Real.exp (r * t) * t ^ 2 / 2) -
    S0 * ((80 * r ^ 2 * σ ^ 2 - 16 * r * σ ^ 4 + σ ^ 6) / (512 * r ^ 3 * ρ)) *
      Real.exp (2 * r * t) +
    S0 * ((48 * r ^ 2 * σ ^ 2 - 16 * r * σ ^ 4 + σ ^ 6) / (512 * r ^ 2 * ρ)) *
      Real.exp (2 * r * t) * t -
    S0 * (σ ^ 2 * (4 * r - σ ^ 2) ^ 2 / (512 * r * ρ)) *
      (Real.exp (2 * r * t) * t ^ 2 / 2)

/-- Under standing assumptions ($r = 1 > 0, \sigma = 1 > 0, \rho = -2 < 0, S_0 = 4 > 0,
s = 1 > 0$), `bsBluesTwoPrinted` fails `blackScholesIC` ($9484/4096 \ne 5/2$) and
`bluesOdeIter ... 2` at $t = 0$. -/
theorem bsBluesTwoPrinted_ne_ic :
    let r : ℝ := 1
    let σ : ℝ := 1
    let ρ : ℝ := -2
    let S0 : ℝ := 4
    let s : ℝ := 1
    0 < r ∧ 0 < σ ∧ ρ < 0 ∧ 0 < S0 ∧ 0 < s ∧
      bsBluesTwoPrinted r σ ρ S0 s 0 ≠ blackScholesIC ρ S0 s ∧
      bsBluesTwoPrinted r σ ρ S0 s 0 ≠
        bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 2 s 0 := by
  dsimp only
  have hsq : Real.sqrt (1 * 4) = 2 := by
    rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : bsBluesTwoPrinted 1 1 (-2) 4 1 0 ≠ blackScholesIC (-2) 4 1 := by
    simp only [bsBluesTwoPrinted, blackScholesIC_apply, mul_zero, Real.exp_zero, mul_one,
      zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, add_zero, hsq]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hne, ?_⟩
  rw [bluesOdeIter_blackScholes_two_at_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  exact hne

/-! ### 2. Nonlinear Black–Scholes GVIM Approximants (`eq:black_scholes_gvim_approximants`) -/

/-- Printed first GVIM approximant $u^{(1)}(s,t)$ in `eq:black_scholes_gvim_approximants`
(line 476) featuring $\mathrm{e}^{-rt}$ instead of $\mathrm{e}^{rt}$. -/
noncomputable def bsGvimOnePrinted (r σ ρ S0 s t : ℝ) : ℝ :=
  s - 1 / (8 * r * ρ) * (S0 / 2 + Real.sqrt (s * S0)) *
      (Real.exp (-r * t) * (4 * r + σ ^ 2) - σ ^ 2) -
    Real.sqrt (s * S0) / (2 * ρ)

/-- Under standing assumptions ($r = 1 > 0, \sigma = 2 > 0, \rho = -1 < 0, S_0 = 4 > 0,
s = 1 > 0, t = \log 2 > 0$), `bsGvimOnePrinted` equals $2$ instead of `blackScholesGvimOne` ($8$)
and violates the GVIM recurrence. -/
theorem bsGvimOnePrinted_ne_recurrence :
    let r : ℝ := 1
    let σ : ℝ := 2
    let ρ : ℝ := -1
    let S0 : ℝ := 4
    let s : ℝ := 1
    let t : ℝ := Real.log 2
    0 < r ∧ 0 < σ ∧ ρ < 0 ∧ 0 < S0 ∧ 0 < s ∧ 0 < t ∧
      bsGvimOnePrinted r σ ρ S0 s t ≠ blackScholesGvimOne r σ ρ S0 s t ∧
      bsGvimOnePrinted r σ ρ S0 s t ≠
        blackScholesGvimZero ρ S0 s t -
          ∫ τ in (0 : ℝ)..t,
            Real.exp (r * (t - τ)) * blackScholesPDE r σ ρ (blackScholesGvimZero ρ S0) s τ := by
  dsimp only
  have hsq : Real.sqrt (1 * 4) = 2 := by
    rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp_neg : Real.exp (-(1 : ℝ) * Real.log 2) = 1 / 2 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hexp_pos : Real.exp ((1 : ℝ) * Real.log 2) = 2 := by
    rw [one_mul, Real.exp_log (by norm_num)]
  have hne : bsGvimOnePrinted 1 2 (-1) 4 1 (Real.log 2) ≠
      blackScholesGvimOne 1 2 (-1) 4 1 (Real.log 2) := by
    simp only [bsGvimOnePrinted, blackScholesGvimOne_apply, hsq, hexp_neg, hexp_pos]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Real.log_pos (by norm_num), hne, ?_⟩
  rw [← blackScholesGvimOne_recurrence (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact hne

/-- Printed second GVIM approximant $u^{(2)}(s,t)$ in `eq:black_scholes_gvim_approximants`
(lines 477–479) featuring $(4r + \sigma^3)^2$ without the factor $\sigma^2$. -/
noncomputable def bsGvimTwoPrinted (r σ ρ S0 s t : ℝ) : ℝ :=
  s - (1 / (4 * ρ)) * (1 - σ ^ 2 / (2 * r) + σ ^ 4 / (16 * r ^ 2)) *
      (Real.sqrt (s * S0) - S0 * σ ^ 2 / (16 * r)) -
    (S0 * (4 * r + σ ^ 3) ^ 2 / (1024 * r ^ 3 * ρ)) * Real.exp (2 * r * t) -
    ((4 * r + σ ^ 2) / (64 * r ^ 2 * ρ)) *
      ((4 * r - σ ^ 2) * (S0 + Real.sqrt (s * S0)) + 8 * r * Real.sqrt (s * S0)) *
      Real.exp (r * t) +
    ((16 * r ^ 2 - σ ^ 4) / (512 * r ^ 2 * ρ)) *
      (8 * r * Real.sqrt (s * S0) - σ ^ 2 * S0) * t * Real.exp (r * t)

/-- Under standing assumptions ($r = 1 > 0, \sigma = 2 > 0, \rho = -1 < 0, S_0 = 4 > 0,
s = 1 > 0, t = \log 2 > 0$), `bsGvimTwoPrinted` fails the initial condition ($57/16 \ne 4$) and
differs from `blackScholesGvimTwo` ($29/4 \ne 9$) and the GVIM recurrence. -/
theorem bsGvimTwoPrinted_ne_expected :
    let r : ℝ := 1
    let σ : ℝ := 2
    let ρ : ℝ := -1
    let S0 : ℝ := 4
    let s : ℝ := 1
    let t : ℝ := Real.log 2
    0 < r ∧ 0 < σ ∧ ρ < 0 ∧ 0 < S0 ∧ 0 < s ∧ 0 < t ∧
      bsGvimTwoPrinted r σ ρ S0 s 0 ≠ blackScholesIC ρ S0 s ∧
      bsGvimTwoPrinted r σ ρ S0 s t ≠ blackScholesGvimTwo r σ ρ S0 s t ∧
      bsGvimTwoPrinted r σ ρ S0 s t ≠
        blackScholesGvimOne r σ ρ S0 s t -
          ∫ τ in (0 : ℝ)..t,
            Real.exp (r * (t - τ)) *
              blackScholesPDE r σ ρ (blackScholesGvimOne r σ ρ S0) s τ := by
  dsimp only
  have hsq : Real.sqrt (1 * 4) = 2 := by
    rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp1 : Real.exp (1 * Real.log 2) = 2 := by
    rw [one_mul, Real.exp_log (by norm_num)]
  have hexp2 : Real.exp (2 * 1 * Real.log 2) = 4 := by
    rw [show 2 * 1 * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  have h0 : bsGvimTwoPrinted 1 2 (-1) 4 1 0 ≠ blackScholesIC (-1) 4 1 := by
    simp only [bsGvimTwoPrinted, blackScholesIC_apply, mul_zero, Real.exp_zero, mul_one, hsq]
    norm_num
  have ht : bsGvimTwoPrinted 1 2 (-1) 4 1 (Real.log 2) ≠
      blackScholesGvimTwo 1 2 (-1) 4 1 (Real.log 2) := by
    simp only [bsGvimTwoPrinted, blackScholesGvimTwo_apply, hsq, hexp1, hexp2]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Real.log_pos (by norm_num), h0, ht, ?_⟩
  rw [← blackScholesGvimTwo_recurrence (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact ht

/-! ### 3. Odd Shifted Gaussian Moment Sign Discrepancy (`eq:lambda`, line 596) -/

/-- Printed odd-order shifted Gaussian moment formula from `eq:lambda` (line 596) replacing
$\mu \sqrt{\alpha}$ by $\sqrt{\alpha \mu^2} = |\mu|\sqrt{\alpha}$ (where $\mu = cx$). -/
noncomputable def xiOddPrinted (α μ : ℝ) (k : ℕ) : ℂ :=
  (α : ℂ) ^ ((-((2 * k + 2 : ℝ) / 2) : ℝ) : ℂ) *
    ((2 * k + 1 : ℂ) * Complex.sqrt ((α : ℂ) * (μ : ℂ) ^ 2) *
      (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) *
      Complex.kummerM (-(k : ℂ)) (3 / 2 : ℂ) (-(α : ℂ) * (μ : ℂ) ^ 2))

private lemma complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
    Complex.ofReal_re, Complex.ofReal_im, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero, sub_self,
    zero_div, Real.sqrt_zero]
  simp

/-- For all $\alpha > 0$ and $\mu < 0$, `xiOddPrinted α μ 0` gives the opposite sign to the
actual moment `shiftedGaussianMoment α μ 1`. -/
theorem xiOddPrinted_ne_shiftedGaussianMoment_of_neg {α μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    xiOddPrinted α μ 0 ≠ (shiftedGaussianMoment α μ 1 : ℂ) := by
  have hpi : 0 < Real.sqrt (Real.pi / α) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
  have hsq : Complex.sqrt ((α : ℂ) * (μ : ℂ) ^ 2) = ((Real.sqrt α * (-μ) : ℝ) : ℂ) := by
    have hcast : (α : ℂ) * (μ : ℂ) ^ 2 = ((α * μ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, complex_sqrt_ofReal_nonneg (by positivity), Real.sqrt_mul hα.le,
      Real.sqrt_sq_eq_abs, abs_of_neg hμ]
  have hlhs : xiOddPrinted α μ 0 = ((-μ * Real.sqrt (Real.pi / α) : ℝ) : ℂ) := by
    simp only [xiOddPrinted, mul_zero, zero_add, CharP.cast_eq_zero, neg_zero]
    rw [show ((-(2 / 2 : ℝ) : ℝ) : ℂ) = (-1 : ℂ) by norm_num,
      Complex.cpow_neg_one, Complex.kummerM_zero_left, hsq, Real.Gamma_one_half_eq]
    have hreal : α⁻¹ * (Real.sqrt α * (-μ) * Real.sqrt Real.pi) =
        -μ * Real.sqrt (Real.pi / α) := by
      rw [Real.sqrt_div Real.pi_pos.le]
      have hsq_α : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      field_simp [hα.ne', hsq_α]
      rw [Real.sq_sqrt hα.le]
    have hcomplex : ((α : ℂ)⁻¹ *
        ((1 : ℂ) * ((Real.sqrt α * (-μ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) * 1)) =
        ((α⁻¹ * (Real.sqrt α * (-μ) * Real.sqrt Real.pi) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcomplex, hreal]
  rw [hlhs, shiftedGaussianMoment_one hα μ]
  intro heq
  have hreal_eq := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hreal_eq
  have h1 : 0 < -μ * Real.sqrt (Real.pi / α) := mul_pos (neg_pos.mpr hμ) hpi
  have h2 : μ * Real.sqrt (Real.pi / α) < 0 := mul_neg_of_neg_of_pos hμ hpi
  linarith

/-- Under Section 4 standing parameters ($\sigma = 1 > 0, D = 1 > 0, m = 0, n = 1, t = 2 > s = 1,
x = -1 < 0$), the shift argument $\mu = c(t,s) x$ is strictly negative and `xiOddPrinted` differs
from `shiftedGaussianMoment`. -/
theorem xiOddPrinted_ne_shiftedGaussianMoment :
    let σ : ℝ := 1
    let D : ℝ := 1
    let m : ℕ := 0
    let n : ℕ := 1
    let t : ℝ := 2
    let s : ℝ := 1
    let x : ℝ := -1
    let α : ℝ := generalQuadRate σ D m n t s
    let μ : ℝ := generalShiftCoeff σ D m n t s * x
    0 < α ∧ μ < 0 ∧ xiOddPrinted α μ 0 ≠ (shiftedGaussianMoment α μ (2 * 0 + 1) : ℂ) := by
  dsimp only
  have hα : 0 < generalQuadRate 1 1 0 1 2 1 := by
    simp only [generalQuadRate_apply, generalShiftVarSq_apply, spreadVarSq_apply]
    norm_num
  have hμ : generalShiftCoeff 1 1 0 1 2 1 * (-1) < 0 := by
    simp only [generalShiftCoeff_apply, generalShiftVarSq_apply, spreadVarSq_apply]
    norm_num
  exact ⟨hα, hμ, by simpa using xiOddPrinted_ne_shiftedGaussianMoment_of_neg hα hμ⟩

/-! ### 4. Appendix B Second BLUES Fourier Coefficient $a_0(t)$ (`app:fourier`, line 911) -/

/-- Printed $a_0(t)$ in Appendix B (`app:fourier`, line 911) with factor
$(3 + \mathrm{e}^{-2Dt})$. -/
noncomputable def a0BluesPrinted (D α β t : ℝ) : ℝ :=
  -β * (1 - Real.exp (-2 * D * t)) / (2 * D) -
    β * (α ^ 2 + β ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 3 * (3 + Real.exp (-2 * D * t)) /
      (96 * D ^ 3)

/-- Under benchmark parameters ($D = 1, \alpha = 1, \beta = -1$), `a0BluesPrinted` gives
asymptotic size excess $9/32$, contradicting `tendsto_sizeExcessBluesTwo` ($25/96$) in `eq:Delta`.
-/
theorem a0BluesPrinted_limit_ne_delta :
    Tendsto (fun t ↦ a0BluesPrinted 1 1 (-1) t / 2) atTop (𝓝 ((9 : ℝ) / 32)) ∧
      Tendsto (fun t ↦ fourierComplexCoeff 0 (periodicBluesTwo 1 1 (-1)) t) atTop
        (𝓝 (((25 / 96 : ℝ) : ℂ))) ∧
      ((9 : ℝ) / 32) ≠ (25 : ℝ) / 96 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * 1 * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -2 * 1 * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 * 1 : ℝ) < 0) tendsto_id
      exact Real.tendsto_exp_atBot.comp h1
    have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * 1 * t)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hexp
    have hadd : Tendsto (fun t : ℝ ↦ 3 + Real.exp (-2 * 1 * t)) atTop (𝓝 3) := by
      simpa using tendsto_const_nhds.add hexp
    have h1 :
        Tendsto (fun t : ℝ ↦ -(-1 : ℝ) * (1 - Real.exp (-2 * 1 * t)) / (2 * 1))
          atTop (𝓝 ((-(-1 : ℝ) * 1) / (2 * 1))) :=
      (hsub.const_mul (-(-1 : ℝ))).div_const (2 * 1)
    have h2 :
        Tendsto (fun t : ℝ ↦
          (-1 : ℝ) * (1 ^ 2 + (-1 : ℝ) ^ 2) * (1 - Real.exp (-2 * 1 * t)) ^ 3 *
            (3 + Real.exp (-2 * 1 * t)) / (96 * 1 ^ 3))
          atTop (𝓝 (((-1 : ℝ) * (1 ^ 2 + (-1 : ℝ) ^ 2) * 1 ^ 3 * 3) / (96 * 1 ^ 3))) :=
      (((hsub.pow 3).const_mul ((-1 : ℝ) * (1 ^ 2 + (-1 : ℝ) ^ 2))).mul hadd).div_const
        (96 * 1 ^ 3)
    have htot := (h1.sub h2).div_const 2
    convert htot using 1
    · ext t
      simp only [a0BluesPrinted]
    · norm_num
  · convert tendsto_sizeExcessBluesTwo (by norm_num : (0 : ℝ) < 1) 1 (-1) using 3
    norm_num

/-! ### 5. Appendix B Second-Order PT Coefficients (`app:fourier`, lines 923, 939, 971) -/

/-- Printed second-order PT cosine coefficient $a_1(t)$ in Appendix B (`app:fourier`, line 923).
-/
noncomputable def a1PtPrinted (D α β t : ℝ) : ℝ :=
  α * β * (16 - 15 * Real.exp (-D * t) - 10 * Real.exp (-3 * D * t) +
    9 * Real.exp (-5 * D * t)) / (96 * D ^ 2)

/-- Printed second-order PT cosine coefficient $a_3(t)$ in Appendix B (`app:fourier`, line 939).
-/
noncomputable def a3PtPrinted (D α β t : ℝ) : ℝ :=
  7 * α * β * (2 - 5 * Real.exp (-3 * D * t) + 3 * Real.exp (-5 * D * t)) / (120 * D ^ 2)

/-- Printed second-order PT sine coefficient $b_3(t)$ in Appendix B (`app:fourier`, line 971). -/
noncomputable def b3PtPrinted (D α β t : ℝ) : ℝ :=
  (3 * α ^ 2 - 4 * β ^ 2) * (2 - 5 * Real.exp (-3 * D * t) + 3 * Real.exp (-5 * D * t)) /
    (120 * D ^ 2)

/-- Under $D = 1, \alpha = 1, \beta = -1$, the printed expressions `a1PtPrinted`, `a3PtPrinted`,
and `b3PtPrinted` approach nonzero constants ($-1/6$, $-7/60$, $-1/60$), whereas exact forced
heat evolution (`a1Pt`, `a3Pt`, `b3Pt`) decays to $0$ (refuting lines 813, 980, 984). -/
theorem ptPrinted_limits_ne_zero :
    Tendsto (fun t ↦ a1PtPrinted 1 1 (-1) t) atTop (𝓝 ((-1 : ℝ) / 6)) ∧
      Tendsto (fun t ↦ a1Pt 1 1 (-1) t) atTop (𝓝 0) ∧
      ((-1 : ℝ) / 6 ≠ 0) ∧
      Tendsto (fun t ↦ a3PtPrinted 1 1 (-1) t) atTop (𝓝 ((-7 : ℝ) / 60)) ∧
      Tendsto (fun t ↦ a3Pt 1 1 (-1) t) atTop (𝓝 0) ∧
      ((-7 : ℝ) / 60 ≠ 0) ∧
      Tendsto (fun t ↦ b3PtPrinted 1 1 (-1) t) atTop (𝓝 ((-1 : ℝ) / 60)) ∧
      Tendsto (fun t ↦ b3Pt 1 1 (-1) t) atTop (𝓝 0) ∧
      ((-1 : ℝ) / 60 ≠ 0) := by
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
    intro c hc
    have h1 : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact Real.tendsto_exp_atBot.comp h1
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-1 * t)) atTop (𝓝 0) := hexp 1 (by norm_num)
  have h3 : Tendsto (fun t : ℝ ↦ Real.exp (-3 * 1 * t)) atTop (𝓝 0) := by
    simpa using hexp 3 (by norm_num)
  have h5 : Tendsto (fun t : ℝ ↦ Real.exp (-5 * 1 * t)) atTop (𝓝 0) := by
    simpa using hexp 5 (by norm_num)
  refine ⟨?_, tendsto_a1Pt_atTop (by norm_num) 1 (-1), by norm_num,
    ?_, tendsto_a3Pt_atTop (by norm_num) 1 (-1), by norm_num,
    ?_, tendsto_b3Pt_atTop (by norm_num) 1 (-1), by norm_num⟩
  · have hnum :
        Tendsto (fun t : ℝ ↦
          16 - 15 * Real.exp (-1 * t) - 10 * Real.exp (-3 * 1 * t) + 9 * Real.exp (-5 * 1 * t))
          atTop (𝓝 (16 - 15 * 0 - 10 * 0 + 9 * 0)) :=
      ((tendsto_const_nhds.sub (h1.const_mul 15)).sub (h3.const_mul 10)).add (h5.const_mul 9)
    have hlim := (hnum.const_mul ((1 : ℝ) * (-1 : ℝ))).div_const (96 * 1 ^ 2)
    convert hlim using 1
    · ext t
      simp only [a1PtPrinted, mul_one]
    · congr 1
      norm_num
  · have hnum :
        Tendsto (fun t : ℝ ↦ 2 - 5 * Real.exp (-3 * 1 * t) + 3 * Real.exp (-5 * 1 * t))
          atTop (𝓝 (2 - 5 * 0 + 3 * 0)) :=
      (tendsto_const_nhds.sub (h3.const_mul 5)).add (h5.const_mul 3)
    have hlim := (hnum.const_mul (7 * (1 : ℝ) * (-1 : ℝ))).div_const (120 * 1 ^ 2)
    convert hlim using 1
    · ext t
      simp only [a3PtPrinted, mul_one]
    · congr 1
      norm_num
  · have hnum :
        Tendsto (fun t : ℝ ↦ 2 - 5 * Real.exp (-3 * 1 * t) + 3 * Real.exp (-5 * 1 * t))
          atTop (𝓝 (2 - 5 * 0 + 3 * 0)) :=
      (tendsto_const_nhds.sub (h3.const_mul 5)).add (h5.const_mul 3)
    have hlim :=
      (hnum.const_mul ((3 * (1 : ℝ) ^ 2 - 4 * (-1 : ℝ) ^ 2))).div_const (120 * 1 ^ 2)
    convert hlim using 1
    · ext t
      simp only [b3PtPrinted, mul_one]
    · congr 1
      norm_num

end

end Papers.arxiv_2103_08356
