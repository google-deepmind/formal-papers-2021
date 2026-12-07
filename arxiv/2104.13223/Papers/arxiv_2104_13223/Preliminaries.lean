module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarth Chavan,
   "An elementary proof of Ramanujan's identity for odd zeta values", arXiv:2104.13223v4
   (2021-04-26), https://arxiv.org/abs/2104.13223. Original paper copyright (c) 2021 Sarth Chavan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Preliminaries: Bernoulli Generating Series, Even Zeta Values, and Hyperbolic Cotangent Series

This module formalizes the preliminary identities and analytic convergence results for Sarth Chavan,
*An elementary proof of Ramanujan's identity for odd zeta values* (`arXiv:2104.13223v4`,
`2021-04-26`, `main.tex`, Section 1 lines 197–228 and Section 2
lines 236–255).

Specifically, it establishes:
1. the complex exponential generating series $\sum_{m=0}^\infty B_m \frac{z^m}{m!} =
   \frac{z}{e^z - 1}$ for $0 < \|z\| < 2\pi$;
2. real Dirichlet-series representations and positivity of $\Re\,\zeta(k)$ for integers $k \ge 2$,
   Euler's formula for $\zeta(2m)$ over $\mathbb{C}$ and $\mathbb{R}$, and nonvanishing of
   $B_{2m}$ for $m \ge 1$;
3. the Mittag-Leffler partial-fraction expansion of $\coth(\pi x)$ on its exact domain
   $\mathbb{C} \setminus i\mathbb{Z}$ together with its real specialization on
   $\mathbb{R} \setminus \{0\}$ and explicit counterexamples at $x = i \in \mathbb{C} \setminus
   \{0\}$;
4. algebraic bridges between $\coth x$ and $\frac{1}{e^{2x} - 1}$, summability of Bose–Einstein
   and hyperbolic cotangent Dirichlet series for $\alpha > 0$, and the series identity linking
   $\sum_{n=1}^\infty \frac{\coth(\alpha n)}{n^{2m+1}}$ to
   $\frac{1}{2}\zeta(2m+1) + \sum_{n=1}^\infty \frac{n^{-2m-1}}{e^{2\alpha n} - 1}$.

## Main declarations

* `Papers.arxiv_2104_13223.hasSum_bernoulli_mul_pow_div_factorial`,
  `Papers.arxiv_2104_13223.tsum_bernoulli_mul_pow_div_factorial`: exponential generating series
  of the Bernoulli numbers on $0 < \|z\| < 2\pi$.
* `Papers.arxiv_2104_13223.summable_one_div_pnat_pow`,
  `Papers.arxiv_2104_13223.hasSum_one_div_pnat_pow_riemannZeta_re`,
  `Papers.arxiv_2104_13223.tsum_one_div_pnat_pow_eq_riemannZeta_re`,
  `Papers.arxiv_2104_13223.ofReal_riemannZeta_natCast_re`,
  `Papers.arxiv_2104_13223.riemannZeta_natCast_im`,
  `Papers.arxiv_2104_13223.riemannZeta_re_pos`: real $p$-series representation, real-valuedness,
  and strict positivity of $\zeta(k)$ for $k \ge 2$.
* `Papers.arxiv_2104_13223.riemannZeta_two_mul`,
  `Papers.arxiv_2104_13223.riemannZeta_two_mul_re`,
  `Papers.arxiv_2104_13223.bernoulli_two_mul_ne_zero`: Euler's even-zeta identity over
  $\mathbb{C}$ and $\mathbb{R}$ and nonvanishing of even-index Bernoulli numbers.
* `Papers.arxiv_2104_13223.coth_pi_mul_eq_I_mul_cot`,
  `Papers.arxiv_2104_13223.summable_one_div_sq_add_pnat_sq_complex`,
  `Papers.arxiv_2104_13223.hasSum_coth_pi_mul_mittagLeffler_complex`,
  `Papers.arxiv_2104_13223.coth_pi_mul_eq_one_div_add_tsum_complex`,
  `Papers.arxiv_2104_13223.summable_one_div_sq_add_pnat_sq_real`,
  `Papers.arxiv_2104_13223.hasSum_coth_pi_mul_mittagLeffler_real`,
  `Papers.arxiv_2104_13223.coth_pi_mul_eq_one_div_add_tsum_real`: Mittag-Leffler expansion of
  $\coth(\pi x)$ on $\mathbb{C} \setminus i\mathbb{Z}$ and $\mathbb{R} \setminus \{0\}$.
* `Papers.arxiv_2104_13223.coth_pi_mul_pole_at_I`,
  `Papers.arxiv_2104_13223.coth_pi_mul_ne_mittagLeffler_at_I`: pole blow-up and failure of the
  unguarded Mittag-Leffler identity at $x = i$.
* `Papers.arxiv_2104_13223.coth_eq_one_add_two_div_exp_two_mul_sub_one`,
  `Papers.arxiv_2104_13223.one_div_exp_two_mul_sub_one_eq_half_coth_sub_half`,
  `Papers.arxiv_2104_13223.summable_pnat_zpow_div_exp_sub_one`,
  `Papers.arxiv_2104_13223.summable_one_div_pnat_pow_mul_exp_sub_one`,
  `Papers.arxiv_2104_13223.summable_coth_mul_div_pnat_pow`,
  `Papers.arxiv_2104_13223.tsum_coth_mul_div_pnat_pow_eq`: hyperbolic-exponential bridges,
  summability of Bose–Einstein and hyperbolic cotangent series, and the Berndt–Straub series
  equivalence input.

## Source correspondence

* `main.tex`, Section 1, line 201 (Bernoulli exponential generating
  function): `Papers.arxiv_2104_13223.hasSum_bernoulli_mul_pow_div_factorial`,
  `Papers.arxiv_2104_13223.tsum_bernoulli_mul_pow_div_factorial`.
* `main.tex`, Section 1, lines 220–222 and Section 4, line 313
  (equivalence between the Bose–Einstein and hyperbolic cotangent series):
  `Papers.arxiv_2104_13223.coth_eq_one_add_two_div_exp_two_mul_sub_one`,
  `Papers.arxiv_2104_13223.one_div_exp_two_mul_sub_one_eq_half_coth_sub_half`,
  `Papers.arxiv_2104_13223.summable_pnat_zpow_div_exp_sub_one`,
  `Papers.arxiv_2104_13223.summable_one_div_pnat_pow_mul_exp_sub_one`,
  `Papers.arxiv_2104_13223.summable_coth_mul_div_pnat_pow`,
  `Papers.arxiv_2104_13223.tsum_coth_mul_div_pnat_pow_eq`.
* `main.tex`, Section 2, Proposition (``, Eq.
  ``, lines 237–242): `Papers.arxiv_2104_13223.summable_one_div_pnat_pow`,
  `Papers.arxiv_2104_13223.hasSum_one_div_pnat_pow_riemannZeta_re`,
  `Papers.arxiv_2104_13223.tsum_one_div_pnat_pow_eq_riemannZeta_re`,
  `Papers.arxiv_2104_13223.ofReal_riemannZeta_natCast_re`,
  `Papers.arxiv_2104_13223.riemannZeta_natCast_im`,
  `Papers.arxiv_2104_13223.riemannZeta_re_pos`, `Papers.arxiv_2104_13223.riemannZeta_two_mul`,
  `Papers.arxiv_2104_13223.riemannZeta_two_mul_re`,
  `Papers.arxiv_2104_13223.bernoulli_two_mul_ne_zero`.
* `main.tex`, Section 2, Proposition (``, Eq.
  ``, lines 248–255): `Papers.arxiv_2104_13223.coth_pi_mul_eq_I_mul_cot`,
  `Papers.arxiv_2104_13223.summable_one_div_sq_add_pnat_sq_complex`,
  `Papers.arxiv_2104_13223.hasSum_coth_pi_mul_mittagLeffler_complex`,
  `Papers.arxiv_2104_13223.coth_pi_mul_eq_one_div_add_tsum_complex`,
  `Papers.arxiv_2104_13223.summable_one_div_sq_add_pnat_sq_real`,
  `Papers.arxiv_2104_13223.hasSum_coth_pi_mul_mittagLeffler_real`,
  `Papers.arxiv_2104_13223.coth_pi_mul_eq_one_div_add_tsum_real`,
  `Papers.arxiv_2104_13223.coth_pi_mul_pole_at_I`,
  `Papers.arxiv_2104_13223.coth_pi_mul_ne_mittagLeffler_at_I`.

## Formalization Notes

* In `arXiv:2104.13223v4` (`2021-04-26`, `main.tex`), Proposition
  `` (Eq. ``, lines 248–255) states the Mittag-Leffler identity
  $\coth(\pi x) = \frac{1}{\pi x} + \frac{2x}{\pi} \sum_{k=1}^\infty \frac{1}{x^2 + k^2}$ for all
  $x \in \mathbb{C} \setminus \{0\}$. At every nonzero imaginary integer $x = n i$ ($n \in
  \mathbb{Z} \setminus \{0\}$), however, $\sinh(\pi x) = 0$ while $\cosh(\pi x) = (-1)^n \ne 0$, so
  $\coth(\pi x)$ has a simple pole and the term $k = |n|$ has vanishing denominator $x^2 + k^2 = 0$.
  `Papers.arxiv_2104_13223.coth_pi_mul_pole_at_I` and
  `Papers.arxiv_2104_13223.coth_pi_mul_ne_mittagLeffler_at_I` verify this discrepancy at
  $x = i \in \mathbb{C} \setminus \{0\}$ (including under totalized division by zero, where the
  left-hand side evaluates to $0$ and the right-hand side evaluates to $\frac{i}{2\pi} \ne 0$). The
  expansion holds on the sharp domain $x \in \mathbb{C} \setminus i\mathbb{Z}$
  (`Papers.arxiv_2104_13223.coth_pi_mul_eq_one_div_add_tsum_complex`) and for all nonzero real
  $x$ (`Papers.arxiv_2104_13223.coth_pi_mul_eq_one_div_add_tsum_real`), which covers all points
  $x = n$ and $x = \alpha k / \pi$ used in Sections 3 and 4 of the paper.
-/

public section

namespace Papers.arxiv_2104_13223

open scoped Nat Topology

/-! ### 1. Bernoulli Exponential Generating Series -/

/-- For every nonzero complex number $z$ in the punctured disk $0 < \|z\| < 2\pi$, the exponential
generating series $\sum_{m=0}^\infty B_m \frac{z^m}{m!}$ converges to $\frac{z}{e^z - 1}$. -/
theorem hasSum_bernoulli_mul_pow_div_factorial {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun m : ℕ ↦ (bernoulli m : ℂ) * (z ^ m / (m ! : ℂ))) (z / (Complex.exp z - 1)) := by
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz
  rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 hz0, zero_mul, Complex.exp_zero, mul_one] at h
  refine h.congr_fun fun m ↦ ?_
  have heval : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli m) = (bernoulli m : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.bernoulli_eval_zero, eq_ratCast]
  rw [heval, mul_div_assoc]

/-- On the punctured disk $0 < \|z\| < 2\pi$, the `tsum` of the Bernoulli exponential generating
series equals $\frac{z}{e^z - 1}$. -/
theorem tsum_bernoulli_mul_pow_div_factorial {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    (∑' m : ℕ, (bernoulli m : ℂ) * (z ^ m / (m ! : ℂ))) = z / (Complex.exp z - 1) :=
  (hasSum_bernoulli_mul_pow_div_factorial hz0 hz).tsum_eq

/-! ### 2. Real Zeta Series and Euler's Formula for $\zeta(2m)$ -/

/-- For every integer $k \ge 2$, the positive-integer $p$-series $\sum_{n=1}^\infty \frac{1}{n^k}$
is summable in $\mathbb{R}$. -/
theorem summable_one_div_pnat_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ k) := by
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  exact summable_pnat_iff_summable_nat.mpr hnat

private lemma riemannZeta_natCast_eq_ofReal_tsum {k : ℕ} (hk : 2 ≤ k) :
    riemannZeta k = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k : ℝ) : ℂ) := by
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hc : HasSum (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ k)
      ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k : ℝ) : ℂ) := by
    refine (Complex.ofRealCLM.hasSum hnat.hasSum).congr_fun fun n ↦ ?_
    simp
  rw [zeta_nat_eq_tsum_of_gt_one (by omega), hc.tsum_eq]

/-- For every integer $k \ge 2$, the real series $\sum_{n=1}^\infty \frac{1}{n^k}$ converges to
$\Re\,\zeta(k)$. -/
theorem hasSum_one_div_pnat_pow_riemannZeta_re {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ k) (riemannZeta k).re := by
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  rw [riemannZeta_natCast_eq_ofReal_tsum hk, Complex.ofReal_re]
  rw [hasSum_pnat_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k)]
  simpa [zero_pow (by omega : k ≠ 0)] using hnat.hasSum

/-- For every integer $k \ge 2$, $\sum_{n=1}^\infty \frac{1}{n^k} = \Re\,\zeta(k)$. -/
theorem tsum_one_div_pnat_pow_eq_riemannZeta_re {k : ℕ} (hk : 2 ≤ k) :
    (∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ k) = (riemannZeta k).re :=
  (hasSum_one_div_pnat_pow_riemannZeta_re hk).tsum_eq

/-- For every integer $k \ge 2$, $\zeta(k)$ lies on the real axis, so coercing $\Re\,\zeta(k)$ back
to $\mathbb{C}$ recovers $\zeta(k)$. -/
theorem ofReal_riemannZeta_natCast_re {k : ℕ} (hk : 2 ≤ k) :
    ((riemannZeta k).re : ℂ) = riemannZeta k := by
  rw [riemannZeta_natCast_eq_ofReal_tsum hk, Complex.ofReal_re]

/-- For every integer $k \ge 2$, the imaginary part of $\zeta(k)$ vanishes. -/
theorem riemannZeta_natCast_im {k : ℕ} (hk : 2 ≤ k) :
    (riemannZeta k).im = 0 := by
  rw [riemannZeta_natCast_eq_ofReal_tsum hk, Complex.ofReal_im]

/-- For every integer $k \ge 2$, the real value $\Re\,\zeta(k)$ is strictly positive. -/
theorem riemannZeta_re_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (riemannZeta k).re := by
  rw [← tsum_one_div_pnat_pow_eq_riemannZeta_re hk]
  exact Summable.tsum_pos (summable_one_div_pnat_pow hk) (fun n ↦ by positivity) (1 : ℕ+)
    (by simp)

/-- Euler's formula for even Riemann zeta values over $\mathbb{C}$: for every integer $m \ge 1$,
$\zeta(2m) = (2\pi)^{2m} \frac{(-1)^{m-1} B_{2m}}{2 (2m)!}$. -/
theorem riemannZeta_two_mul {m : ℕ} (hm : 1 ≤ m) :
    riemannZeta (2 * m) =
      (2 * (Real.pi : ℂ)) ^ (2 * m) *
        ((-1 : ℂ) ^ (m - 1) * (bernoulli (2 * m) : ℂ) / (2 * ((2 * m)! : ℂ))) := by
  rw [riemannZeta_two_mul_nat (by omega : m ≠ 0)]
  have hsign : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (m - 1) := by
    rw [show m + 1 = m - 1 + 2 by omega, pow_add]
    norm_num
  have htwo : (2 : ℂ) ^ (2 * m) = (2 : ℂ) ^ (2 * m - 1) * 2 := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
  have hfac : ((2 * m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_pow, htwo, hsign]
  field_simp [hfac]

/-- Euler's formula for even Riemann zeta values over $\mathbb{R}$: for every integer $m \ge 1$,
$\Re\,\zeta(2m) = (2\pi)^{2m} \frac{(-1)^{m-1} B_{2m}}{2 (2m)!}$. -/
theorem riemannZeta_two_mul_re {m : ℕ} (hm : 1 ≤ m) :
    (riemannZeta (2 * m)).re =
      (2 * Real.pi) ^ (2 * m) *
        ((-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) / (2 * ((2 * m)! : ℝ))) := by
  have hc := congr_arg Complex.re (riemannZeta_two_mul hm)
  rw [hc]
  have hcast : ((2 * (Real.pi : ℂ)) ^ (2 * m) *
      ((-1 : ℂ) ^ (m - 1) * (bernoulli (2 * m) : ℂ) / (2 * ((2 * m)! : ℂ)))) =
      (((2 * Real.pi) ^ (2 * m) *
        ((-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) / (2 * ((2 * m)! : ℝ))) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Every positive even-index Bernoulli number $B_{2m}$ ($m \ge 1$) is nonzero. -/
theorem bernoulli_two_mul_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    bernoulli (2 * m) ≠ 0 := by
  intro hzero
  have hre := riemannZeta_two_mul_re hm
  rw [hzero, Rat.cast_zero, mul_zero, zero_div, mul_zero] at hre
  have hpos : 0 < (riemannZeta ((2 * m : ℕ) : ℂ)).re := riemannZeta_re_pos (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, hre] at hpos
  exact lt_irrefl 0 hpos

/-! ### 3. Mittag-Leffler Expansion for Hyperbolic Cotangent and Pole Counterexamples -/

/-- Rotation identity $\coth(\pi x) = i \cot(\pi i x)$ for all $x \in \mathbb{C}$, including at
poles under totalized division. -/
theorem coth_pi_mul_eq_I_mul_cot (x : ℂ) :
    Complex.coth (Real.pi * x) = Complex.I * Complex.cot (Real.pi * (Complex.I * x)) := by
  rw [Complex.coth_def, Complex.cot, show (Real.pi : ℂ) * (Complex.I * x) =
    ((Real.pi : ℂ) * x) * Complex.I by ring, Complex.cos_mul_I, Complex.sin_mul_I,
    mul_div_assoc', mul_comm Complex.I, mul_div_mul_right _ _ Complex.I_ne_zero]

private lemma mul_I_mem_integerComplement {x : ℂ} (hx : ∀ n : ℤ, x ≠ (n : ℂ) * Complex.I) :
    Complex.I * x ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  apply hx (-n)
  have hx_eq : x = -Complex.I * (Complex.I * x) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [hx_eq, ← hn]
  push_cast
  ring

/-- For every complex number $x \notin i\mathbb{Z}$, the partial-fraction series
$\sum_{k=1}^\infty \frac{1}{x^2 + k^2}$ is summable in $\mathbb{C}$. -/
theorem summable_one_div_sq_add_pnat_sq_complex {x : ℂ}
    (hx : ∀ n : ℤ, x ≠ (n : ℂ) * Complex.I) :
    Summable (fun k : ℕ+ ↦ (1 : ℂ) / (x ^ 2 + (k : ℂ) ^ 2)) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hIx : Complex.I * x ∈ Complex.integerComplement := mul_I_mem_integerComplement hx
  have hcot : Summable (fun n : ℕ ↦ cotTerm (Complex.I * x) n) := summable_cotTerm hIx
  have hscale : Summable (fun n : ℕ ↦ (-2 * Complex.I * x)⁻¹ * cotTerm (Complex.I * x) n) :=
    hcot.mul_left _
  rw [summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ (1 : ℂ) / (x ^ 2 + (k : ℂ) ^ 2))]
  refine hscale.congr fun n ↦ ?_
  rw [cotTerm_identity hIx n]
  have hden : (Complex.I * x + ((n : ℂ) + 1)) * (Complex.I * x - ((n : ℂ) + 1)) =
      -(x ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2) := by
    push_cast
    linear_combination x ^ 2 * Complex.I_sq
  have hcoef : -2 * Complex.I * x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hx0
  rw [hden]
  field_simp [hcoef]

/-- On the sharp domain $x \in \mathbb{C} \setminus i\mathbb{Z}$, the Mittag-Leffler series
$\sum_{k=1}^\infty \frac{2x}{\pi(x^2 + k^2)}$ converges to $\coth(\pi x) - \frac{1}{\pi x}$. -/
theorem hasSum_coth_pi_mul_mittagLeffler_complex {x : ℂ}
    (hx : ∀ n : ℤ, x ≠ (n : ℂ) * Complex.I) :
    HasSum (fun k : ℕ+ ↦ 2 * x / Real.pi * ((1 : ℂ) / (x ^ 2 + (k : ℂ) ^ 2)))
      (Complex.coth (Real.pi * x) - 1 / (Real.pi * x)) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hIx : Complex.I * x ∈ Complex.integerComplement := mul_I_mem_integerComplement hx
  have hsum_cot : HasSum (fun n : ℕ ↦ cotTerm (Complex.I * x) n)
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (Complex.I * x)) -
        1 / (Complex.I * x)) := by
    have hs := (summable_cotTerm hIx).hasSum
    rwa [← cot_series_rep' hIx] at hs
  have hmul := hsum_cot.mul_left (Complex.I / (Real.pi : ℂ))
  have hrhs : Complex.I / (Real.pi : ℂ) *
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (Complex.I * x)) -
        1 / (Complex.I * x)) =
      Complex.coth (Real.pi * x) - 1 / (Real.pi * x) := by
    rw [coth_pi_mul_eq_I_mul_cot, mul_sub]
    congr 1
    · field_simp [hpi]
    · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hpi, hI, hx0]
  rw [hrhs] at hmul
  rw [hasSum_pnat_iff_hasSum_succ
    (f := fun k : ℕ ↦ 2 * x / (Real.pi : ℂ) * ((1 : ℂ) / (x ^ 2 + (k : ℂ) ^ 2)))]
  refine hmul.congr_fun fun n ↦ ?_
  rw [cotTerm_identity hIx n]
  have hden : (Complex.I * x + ((n : ℂ) + 1)) * (Complex.I * x - ((n : ℂ) + 1)) =
      -(x ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2) := by
    push_cast
    linear_combination x ^ 2 * Complex.I_sq
  rw [hden, div_neg]
  have hnum : Complex.I * (2 * (Complex.I * x)) = -2 * x := by
    linear_combination 2 * x * Complex.I_sq
  exact (calc
    Complex.I / (Real.pi : ℂ) * (2 * (Complex.I * x) * -(1 / (x ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2)))
      = -(Complex.I * (2 * (Complex.I * x))) / (Real.pi : ℂ) *
          (1 / (x ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2)) := by ring
    _ = 2 * x / (Real.pi : ℂ) * (1 / (x ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2)) := by rw [hnum]; ring).symm

/-- Mittag-Leffler expansion of $\coth(\pi x)$ on its exact meromorphic domain
$x \in \mathbb{C} \setminus i\mathbb{Z}$:
$\coth(\pi x) = \frac{1}{\pi x} + \frac{2x}{\pi} \sum_{k=1}^\infty \frac{1}{x^2 + k^2}$. -/
theorem coth_pi_mul_eq_one_div_add_tsum_complex {x : ℂ}
    (hx : ∀ n : ℤ, x ≠ (n : ℂ) * Complex.I) :
    Complex.coth (Real.pi * x) =
      1 / (Real.pi * x) + 2 * x / Real.pi * ∑' k : ℕ+, (1 : ℂ) / (x ^ 2 + (k : ℂ) ^ 2) := by
  have htsum := (hasSum_coth_pi_mul_mittagLeffler_complex hx).tsum_eq
  rw [tsum_mul_left] at htsum
  linear_combination -htsum

/-- For every real number $x \in \mathbb{R}$, the partial-fraction series
$\sum_{k=1}^\infty \frac{1}{x^2 + k^2}$ is summable in $\mathbb{R}$. -/
theorem summable_one_div_sq_add_pnat_sq_real (x : ℝ) :
    Summable (fun k : ℕ+ ↦ (1 : ℝ) / (x ^ 2 + (k : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_one_div_pnat_pow (le_refl 2))
  have hk_pos : 0 < (k : ℝ) ^ 2 := by positivity
  exact one_div_le_one_div_of_le hk_pos (by nlinarith [sq_nonneg x])

/-- For every nonzero real number $x \ne 0$, the real Mittag-Leffler series
$\sum_{k=1}^\infty \frac{2x}{\pi(x^2 + k^2)}$ converges to $\coth(\pi x) - \frac{1}{\pi x}$. -/
theorem hasSum_coth_pi_mul_mittagLeffler_real {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun k : ℕ+ ↦ 2 * x / Real.pi * ((1 : ℝ) / (x ^ 2 + (k : ℝ) ^ 2)))
      (Real.coth (Real.pi * x) - 1 / (Real.pi * x)) := by
  have hxC : ∀ n : ℤ, (x : ℂ) ≠ (n : ℂ) * Complex.I := by
    intro n hn
    have him := congr_arg Complex.im hn
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one,
      Complex.intCast_im, Complex.I_re, mul_zero, add_zero] at him
    have hn0 : n = 0 := by exact_mod_cast him.symm
    rw [hn0, Int.cast_zero, zero_mul] at hn
    exact hx (Complex.ofReal_eq_zero.mp hn)
  have hre := Complex.reCLM.hasSum (hasSum_coth_pi_mul_mittagLeffler_complex hxC)
  have hrhs : (Complex.coth ((Real.pi : ℂ) * (x : ℂ)) - 1 / ((Real.pi : ℂ) * (x : ℂ))).re =
      Real.coth (Real.pi * x) - 1 / (Real.pi * x) := by
    rw [← Complex.ofReal_mul, Complex.coth_ofReal]
    have hcast : ((Real.coth (Real.pi * x) : ℂ) - 1 / (((Real.pi * x : ℝ) : ℂ))) =
        ((Real.coth (Real.pi * x) - 1 / (Real.pi * x) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  change HasSum (fun k : ℕ+ ↦ (2 * (x : ℂ) / (Real.pi : ℂ) *
      ((1 : ℂ) / ((x : ℂ) ^ 2 + (k : ℂ) ^ 2))).re)
    (Complex.coth ((Real.pi : ℂ) * (x : ℂ)) - 1 / ((Real.pi : ℂ) * (x : ℂ))).re at hre
  rw [hrhs] at hre
  refine hre.congr_fun fun k ↦ ?_
  have hterm : (2 * (x : ℂ) / (Real.pi : ℂ) * ((1 : ℂ) / ((x : ℂ) ^ 2 + (k : ℂ) ^ 2))) =
      ((2 * x / Real.pi * ((1 : ℝ) / (x ^ 2 + (k : ℝ) ^ 2)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hterm, Complex.ofReal_re]

/-- Real Mittag-Leffler expansion of $\coth(\pi x)$ for every nonzero real $x \ne 0$:
$\coth(\pi x) = \frac{1}{\pi x} + \frac{2x}{\pi} \sum_{k=1}^\infty \frac{1}{x^2 + k^2}$. -/
theorem coth_pi_mul_eq_one_div_add_tsum_real {x : ℝ} (hx : x ≠ 0) :
    Real.coth (Real.pi * x) =
      1 / (Real.pi * x) + 2 * x / Real.pi * ∑' k : ℕ+, (1 : ℝ) / (x ^ 2 + (k : ℝ) ^ 2) := by
  have htsum := (hasSum_coth_pi_mul_mittagLeffler_real hx).tsum_eq
  rw [tsum_mul_left] at htsum
  linarith

/-- Pole witness at $x = i \in \mathbb{C} \setminus \{0\}$: $i \ne 0$, $\sinh(\pi i) = 0$,
$\cosh(\pi i) = -1$, the $k = 1$ denominator $i^2 + 1^2$ vanishes, and
$\|\coth(\pi z)\| \to +\infty$ as $z \to i$ through $\mathbb{C} \setminus \{i\}$. -/
theorem coth_pi_mul_pole_at_I :
    Complex.I ≠ 0 ∧
      Complex.sinh (Real.pi * Complex.I) = 0 ∧
      Complex.cosh (Real.pi * Complex.I) = -1 ∧
      Complex.I ^ 2 + ((1 : ℕ+) : ℂ) ^ 2 = 0 ∧
      Filter.Tendsto (fun z : ℂ ↦ ‖Complex.coth (Real.pi * z)‖)
        (nhdsWithin Complex.I {Complex.I}ᶜ) Filter.atTop := by
  have hsinh : Complex.sinh (Real.pi * Complex.I) = 0 := by
    rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero, zero_mul]
  have hcosh : Complex.cosh (Real.pi * Complex.I) = -1 := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg,
      Complex.ofReal_one]
  refine ⟨Complex.I_ne_zero, hsinh, hcosh, by simp [Complex.I_sq], ?_⟩
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmap : Filter.Tendsto (fun z : ℂ ↦ (Real.pi : ℂ) * z)
      (𝓝[≠] Complex.I) (𝓝[≠] ((Real.pi : ℂ) * Complex.I)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_const.mul continuous_id).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz h
    exact hz (mul_left_cancel₀ hpi_ne h)
  have hmul_top : Filter.Tendsto (fun z : ℂ ↦ ‖Complex.mulCoth ((Real.pi : ℂ) * z)‖)
      (𝓝[≠] Complex.I) Filter.atTop :=
    Complex.tendsto_norm_mulCoth_pi_mul_I.comp hmap
  have hnorm_pi_I : ‖(Real.pi : ℂ) * Complex.I‖ = Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I,
      mul_one]
  have hinv_cont : Filter.Tendsto (fun z : ℂ ↦ ‖(Real.pi : ℂ) * z‖⁻¹)
      (𝓝[≠] Complex.I) (𝓝 Real.pi⁻¹) := by
    have hc : ContinuousAt (fun z : ℂ ↦ ‖(Real.pi : ℂ) * z‖⁻¹) Complex.I :=
      ((Continuous.fun_mul continuous_const continuous_id).norm.continuousAt).inv₀
        (by dsimp; rw [hnorm_pi_I]; exact Real.pi_ne_zero)
    simpa [hnorm_pi_I] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := Filter.Tendsto.pos_mul_atTop (inv_pos.mpr Real.pi_pos) hinv_cont hmul_top
  refine hprod.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds Complex.I_ne_zero)] with z hz
  have hpz_ne : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero hpi_ne hz
  have hpz_norm : ‖(Real.pi : ℂ) * z‖ ≠ 0 := norm_ne_zero_iff.mpr hpz_ne
  rw [Complex.mulCoth_of_ne_zero hpz_ne, norm_mul ((Real.pi : ℂ) * z),
    inv_mul_cancel_left₀ hpz_norm]

private lemma hasSum_one_div_add_two_sq_sub_one :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / (((m : ℝ) + 2) ^ 2 - 1)) (3 / 4 : ℝ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by
    have hm : 0 < ((m : ℝ) + 2) ^ 2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    positivity)]
  let u : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) / ((m : ℝ) + 1) + (1 / 2 : ℝ) / ((m : ℝ) + 2)
  have htel : ∀ m : ℕ, (1 : ℝ) / (((m : ℝ) + 2) ^ 2 - 1) = u m - u (m + 1) := fun m ↦ by
    dsimp only [u]
    push_cast
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
    have hsq : ((m : ℝ) + 2) ^ 2 - 1 = ((m : ℝ) + 1) * ((m : ℝ) + 1 + 2) := by ring
    rw [hsq]
    field_simp [h1, h2, h3]
    ring
  have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa only [u, add_zero] using h1.add h2
  have hsum_lim : Filter.Tendsto (fun N : ℕ ↦ u 0 - u N) Filter.atTop (𝓝 (3 / 4 : ℝ)) := by
    have hu0 : u 0 = 3 / 4 := by dsimp only [u]; norm_num
    simpa [hu0] using tendsto_const_nhds.sub hu_lim
  refine hsum_lim.congr fun N ↦ ?_
  rw [← Finset.sum_range_sub' u N]
  exact Finset.sum_congr rfl fun m _ ↦ (htel m).symm

/-- Counterexample at $x = i \in \mathbb{C} \setminus \{0\}$ showing that the unguarded
Mittag-Leffler identity fails even under totalized division by zero: $\coth(\pi i) = 0$, whereas
$\frac{1}{\pi i} + \frac{2i}{\pi} \sum_{k=1}^\infty \frac{1}{i^2 + k^2} = \frac{i}{2\pi} \ne 0$. -/
theorem coth_pi_mul_ne_mittagLeffler_at_I :
    Complex.I ≠ 0 ∧
      Complex.coth (Real.pi * Complex.I) ≠
        1 / (Real.pi * Complex.I) +
          2 * Complex.I / Real.pi * ∑' k : ℕ+, (1 : ℂ) / (Complex.I ^ 2 + (k : ℂ) ^ 2) := by
  refine ⟨Complex.I_ne_zero, ?_⟩
  have hlhs : Complex.coth (Real.pi * Complex.I) = 0 := by
    rw [Complex.coth_def, coth_pi_mul_pole_at_I.2.1, div_zero]
  have htsum : (∑' k : ℕ+, (1 : ℂ) / (Complex.I ^ 2 + (k : ℂ) ^ 2)) = (3 / 4 : ℂ) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ (1 : ℂ) / (Complex.I ^ 2 + (k : ℂ) ^ 2))]
    have hc := Complex.ofRealCLM.hasSum hasSum_one_div_add_two_sq_sub_one
    have hshift : HasSum (fun n : ℕ ↦ (1 : ℂ) / (Complex.I ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2))
        (3 / 4 : ℂ) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_pow, Complex.I_sq,
        neg_add_cancel, div_zero, sub_zero]
      refine (hc.congr_fun fun m ↦ ?_).trans_eq (by simp [Complex.ofRealCLM_apply])
      simp only [Complex.ofRealCLM_apply]
      push_cast
      ring
    exact hshift.tsum_eq
  rw [hlhs, htsum]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinvI : (1 : ℂ) / ((Real.pi : ℂ) * Complex.I) = -Complex.I / (Real.pi : ℂ) := by
    rw [div_eq_div_iff (mul_ne_zero hpi_ne Complex.I_ne_zero) hpi_ne]
    linear_combination (Real.pi : ℂ) * Complex.I_sq
  have hrhs_val :
      (1 : ℂ) / ((Real.pi : ℂ) * Complex.I) + 2 * Complex.I / (Real.pi : ℂ) * (3 / 4 : ℂ) =
        Complex.I / (2 * (Real.pi : ℂ)) := by
    rw [hinvI]
    field_simp [hpi_ne]
    ring
  rw [hrhs_val]
  exact (div_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero hpi_ne)).symm

/-! ### 4. Hyperbolic–Exponential Bridges and Bose–Einstein Series Summability -/

/-- For every nonzero real number $x \ne 0$, $\coth x = 1 + \frac{2}{e^{2x} - 1}$. -/
theorem coth_eq_one_add_two_div_exp_two_mul_sub_one {x : ℝ} (hx : x ≠ 0) :
    Real.coth x = 1 + 2 / (Real.exp (2 * x) - 1) := by
  have hexp_ne : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have h2x : 2 * x = x + x := two_mul x
  have hsub_ne : Real.exp x ^ 2 - 1 ≠ 0 := by
    rw [sq, ← Real.exp_add, ← h2x]
    exact sub_ne_zero.mpr (by simp [hx])
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, h2x, Real.exp_add, ← sq]
  field_simp [hexp_ne, hsub_ne]
  ring

/-- For every nonzero real number $x \ne 0$, $\frac{1}{e^{2x} - 1} = \frac{\coth x - 1}{2}$. -/
theorem one_div_exp_two_mul_sub_one_eq_half_coth_sub_half {x : ℝ} (hx : x ≠ 0) :
    1 / (Real.exp (2 * x) - 1) = (Real.coth x - 1) / 2 := by
  rw [coth_eq_one_add_two_div_exp_two_mul_sub_one hx]
  ring

private lemma pow_div_factorial_le_exp_sub_one {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ (k + 2) / ((k + 2)! : ℝ) ≤ Real.exp x - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  have hmid : 0 ≤ ∑ i ∈ Finset.range (k + 1), x ^ (i + 1) / ((i + 1)! : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  linarith

/-- For every $\alpha > 0$ and every integer exponent $s \in \mathbb{Z}$, the Bose–Einstein series
$\sum_{n=1}^\infty \frac{n^s}{e^{2\alpha n} - 1}$ is summable in $\mathbb{R}$. -/
theorem summable_pnat_zpow_div_exp_sub_one {α : ℝ} (hα : 0 < α) (s : ℤ) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) ^ s / (Real.exp (2 * α * (n : ℝ)) - 1)) := by
  let k : ℕ := s.toNat
  let C : ℝ := ((k + 2)! : ℝ) / (2 * α) ^ (k + 2)
  refine Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (zpow_nonneg (by positivity) s)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
    (fun n ↦ ?_)
    ((summable_one_div_pnat_pow (le_refl 2)).mul_left C)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hx_pos : 0 < 2 * α * (n : ℝ) := by positivity
  have hexp_pos : 0 < Real.exp (2 * α * (n : ℝ)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hx_pos)
  have hzpow : (n : ℝ) ^ s ≤ (n : ℝ) ^ k := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hn1 (Int.self_le_toNat s)
  have hden := pow_div_factorial_le_exp_sub_one hx_pos.le k
  have hden_pos : 0 < (2 * α * (n : ℝ)) ^ (k + 2) / ((k + 2)! : ℝ) := by positivity
  calc (n : ℝ) ^ s / (Real.exp (2 * α * (n : ℝ)) - 1)
    _ ≤ (n : ℝ) ^ k / (Real.exp (2 * α * (n : ℝ)) - 1) :=
        div_le_div_of_nonneg_right hzpow hexp_pos.le
    _ ≤ (n : ℝ) ^ k / ((2 * α * (n : ℝ)) ^ (k + 2) / ((k + 2)! : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden
    _ = C * ((1 : ℝ) / (n : ℝ) ^ 2) := by
        dsimp only [C]
        rw [mul_pow, pow_add (n : ℝ) k 2]
        field_simp [hn_pos.ne', hα.ne']

/-- For every $\alpha > 0$ and $k \in \mathbb{N}$, the series
$\sum_{n=1}^\infty \frac{1}{n^k (e^{2\alpha n} - 1)}$ is summable in $\mathbb{R}$. -/
theorem summable_one_div_pnat_pow_mul_exp_sub_one {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Summable (fun n : ℕ+ ↦ 1 / ((n : ℝ) ^ k * (Real.exp (2 * α * (n : ℝ)) - 1))) := by
  refine (summable_pnat_zpow_div_exp_sub_one hα (-(k : ℤ))).congr fun n ↦ ?_
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_div]

/-- For every $\alpha > 0$ and every integer $k \ge 2$, the hyperbolic cotangent series
$\sum_{n=1}^\infty \frac{\coth(\alpha n)}{n^k}$ is summable in $\mathbb{R}$. -/
theorem summable_coth_mul_div_pnat_pow {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ+ ↦ Real.coth (α * (n : ℝ)) / (n : ℝ) ^ k) := by
  have h1 := summable_one_div_pnat_pow hk
  have h2 := (summable_one_div_pnat_pow_mul_exp_sub_one hα k).mul_left 2
  refine (h1.add h2).congr fun n ↦ ?_
  have han : α * (n : ℝ) ≠ 0 := by positivity
  rw [coth_eq_one_add_two_div_exp_two_mul_sub_one han, show 2 * (α * (n : ℝ)) = 2 * α * (n : ℝ)
    by ring, add_div, div_div, mul_comm (Real.exp (2 * α * (n : ℝ)) - 1) ((n : ℝ) ^ k)]
  ring

/-- For every $\alpha > 0$ and every positive integer $m > 0$,
$\sum_{n=1}^\infty \frac{\coth(\alpha n)}{n^{2m+1}} = 2\left(\frac{1}{2}\Re\,\zeta(2m+1) +
\sum_{n=1}^\infty \frac{n^{-(2m+1)}}{e^{2\alpha n} - 1}\right)$. -/
theorem tsum_coth_mul_div_pnat_pow_eq {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 0 < m) :
    (∑' n : ℕ+, Real.coth (α * (n : ℝ)) / (n : ℝ) ^ (2 * m + 1)) =
      2 * (1 / 2 * (riemannZeta (2 * m + 1)).re +
        ∑' n : ℕ+, (n : ℝ) ^ (-(2 * (m : ℤ) + 1)) / (Real.exp (2 * α * (n : ℝ)) - 1)) := by
  have hs1 : Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ (2 * m + 1)) :=
    summable_one_div_pnat_pow (by omega)
  have hs2 : Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (-(2 * (m : ℤ) + 1)) / (Real.exp (2 * α * (n : ℝ)) - 1)) :=
    summable_pnat_zpow_div_exp_sub_one hα (-(2 * (m : ℤ) + 1))
  have hcongr : (∑' n : ℕ+, Real.coth (α * (n : ℝ)) / (n : ℝ) ^ (2 * m + 1)) =
      ∑' n : ℕ+, ((1 : ℝ) / (n : ℝ) ^ (2 * m + 1) +
        2 * ((n : ℝ) ^ (-(2 * (m : ℤ) + 1)) / (Real.exp (2 * α * (n : ℝ)) - 1))) := by
    refine tsum_congr fun n ↦ ?_
    have han : α * (n : ℝ) ≠ 0 := by positivity
    rw [coth_eq_one_add_two_div_exp_two_mul_sub_one han,
      show 2 * (α * (n : ℝ)) = 2 * α * (n : ℝ) by ring,
      show (-(2 * (m : ℤ) + 1)) = -(((2 * m + 1 : ℕ) : ℤ)) by push_cast; ring,
      zpow_neg, zpow_natCast]
    ring
  rw [hcongr, hs1.tsum_add (hs2.mul_left 2), tsum_mul_left,
    tsum_one_div_pnat_pow_eq_riemannZeta_re (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  ring

end Papers.arxiv_2104_13223
