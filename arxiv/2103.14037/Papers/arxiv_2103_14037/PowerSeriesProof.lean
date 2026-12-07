module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, Ramkrishna M. Dhaigude,
   "Alternative proofs of Shafer's inequality for inverse hyperbolic tangent", arXiv:2103.14037
   (v1), https://arxiv.org/abs/2103.14037, DOI: https://doi.org/10.7153/jmi-2022-16-61. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14037.Basic
import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Power Series Ratio Monotonicity Proof of Shafer's `artanh` Inequality

Formalization of the corrected power series proof from Section 1 of Yogesh J. Bagul and
Ramkrishna M. Dhaigude, *Alternative proofs of Shafer's inequality for inverse hyperbolic tangent*,
`arXiv:2103.14037v2`.

## Main declarations

- `Papers.arxiv_2103_14037.strictMonoOn_tsum_pow_div_of_strictMono`: power series quotient
  monotonicity when coefficient ratios strictly increase.
- `Papers.arxiv_2103_14037.strictAntiOn_tsum_pow_div_of_strictAnti`: power series quotient
  antitonicity when coefficient ratios strictly decrease.
- `Papers.arxiv_2103_14037.zhuNumerCoeff`, `Papers.arxiv_2103_14037.zhuDenomCoeff`,
  `Papers.arxiv_2103_14037.zhuRatioAux`: series coefficients $a_n$, $b_n$ (for the corrected
  denominator $B(t) = t^2 \sinh^2 t$), and auxiliary sequence $c_n = (3n - 1)/(2n^2 + 3n + 1)$.
- `Papers.arxiv_2103_14037.hasSum_zhuNumer`, `Papers.arxiv_2103_14037.hasSum_zhuDenom`:
  power series representations $A(t) = \sum_{n=1}^\infty a_n t^{2n+2}$ and
  $B(t) = \sum_{n=1}^\infty b_n t^{2n+2}$.
- `Papers.arxiv_2103_14037.strictAntiOn_zhuQuot_of_powerSeries`: strict decrease of $I(t)$ on
  $(0, \mathrm{artanh}(\sqrt{15}/4))$.
- `Papers.arxiv_2103_14037.tendsto_zhuQuot_nhdsGT_zero`,
  `Papers.arxiv_2103_14037.tendsto_zhuH_nhdsGT_zero`: right-hand limits $I(0^+) = 5/3$ and
  $H(0^+) = 80/3$.
- `Papers.arxiv_2103_14037.shafer_artanh_ineq_of_powerSeries`: Shafer's inequality proved via
  the corrected power series quotient monotonicity argument.

## Source correspondence

- `main.tex` (`arXiv:2103.14037v2`):
  - Lemma (``, lines 83–85): monotonicity of $A(x)/B(x)$ on $(0, R)$ from strict
    monotonicity of $\{a_n / b_n\}$.
  - Section 1, Corrected proof of Theorem (``, ``, lines 89–110):
    expansions of $A(t)$ and $B(t) = t^2 \sinh^2 t$, ratio $a_n / b_n = 1 + 2 c_n$, decrease of
    $c_n$, and deduction of the inequality on $(0, \sqrt{15}/4)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_14037

/-- If $A(x) = \sum_{n=0}^\infty a_n x^n$ and $B(x) = \sum_{n=0}^\infty b_n x^n$ converge for
$|x| < R$ with $b_n > 0$ and $n \mapsto a_n / b_n$ strictly increasing, then $A(x) / B(x)$ is
strictly increasing on $(0, R)$. -/
theorem strictMonoOn_tsum_pow_div_of_strictMono {a b : ℕ → ℝ} {R : ℝ}
    (hA : ∀ x : ℝ, |x| < R → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < R → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictMono (fun n : ℕ ↦ a n / b n)) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ioo 0 R) :=
  PaperLib.Real.strictMonoOn_tsum_pow_div_of_tendsto_sum_range hA hB hb_pos hc

/-- If $A(x) = \sum_{n=0}^\infty a_n x^n$ and $B(x) = \sum_{n=0}^\infty b_n x^n$ converge for
$|x| < R$ with $b_n > 0$ and $n \mapsto a_n / b_n$ strictly decreasing, then $A(x) / B(x)$ is
strictly decreasing on $(0, R)$. -/
theorem strictAntiOn_tsum_pow_div_of_strictAnti {a b : ℕ → ℝ} {R : ℝ}
    (hA : ∀ x : ℝ, |x| < R → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < R → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictAnti (fun n : ℕ ↦ a n / b n)) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ioo 0 R) :=
  PaperLib.Real.strictAntiOn_tsum_pow_div_of_tendsto_sum_range hA hB hb_pos hc

/-- The $n$-th numerator series coefficient
$a_n = \frac{-4 \cdot 2^{2n+2} + 3(2n+2) \cdot 2^{2n+1} + (2n+1)(2n+2) \cdot 2^{2n}}{2(2n+2)!}$
of $A(t) = \sum_{n=1}^\infty a_n t^{2n+2}$. -/
@[expose] noncomputable def zhuNumerCoeff (n : ℕ) : ℝ :=
  (-4 * (2 : ℝ) ^ (2 * n + 2) + 3 * (2 * (n : ℝ) + 2) * (2 : ℝ) ^ (2 * n + 1) +
    (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * (2 : ℝ) ^ (2 * n)) /
    (2 * ((2 * n + 2).factorial : ℝ))

theorem zhuNumerCoeff_def (n : ℕ) :
    zhuNumerCoeff n =
      (-4 * (2 : ℝ) ^ (2 * n + 2) + 3 * (2 * (n : ℝ) + 2) * (2 : ℝ) ^ (2 * n + 1) +
        (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * (2 : ℝ) ^ (2 * n)) /
        (2 * ((2 * n + 2).factorial : ℝ)) := rfl

/-- The $n$-th denominator series coefficient $b_n = \frac{2^{2n-1}}{(2n)!}$ of
$B(t) = t^2 \sinh^2 t = \sum_{n=1}^\infty b_n t^{2n+2}$. -/
@[expose] noncomputable def zhuDenomCoeff (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n - 1) / ((2 * n).factorial : ℝ)

theorem zhuDenomCoeff_def (n : ℕ) :
    zhuDenomCoeff n = (2 : ℝ) ^ (2 * n - 1) / ((2 * n).factorial : ℝ) := rfl

/-- The auxiliary rational sequence $c_n = \frac{3n - 1}{2n^2 + 3n + 1}$ governing $a_n / b_n$. -/
@[expose] noncomputable def zhuRatioAux (n : ℕ) : ℝ :=
  (3 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1)

theorem zhuRatioAux_def (n : ℕ) :
    zhuRatioAux n = (3 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) := rfl

/-- For every $n \ge 1$, $b_n > 0$. -/
theorem zhuDenomCoeff_pos (n : ℕ) : 0 < zhuDenomCoeff n := by
  rw [zhuDenomCoeff_def]
  positivity

/-- For every $n \ge 1$, $b_n = \frac{(n + 1)(2n + 1) \cdot 2^{2n}}{(2n + 2)!}$. -/
theorem zhuDenomCoeff_eq {n : ℕ} (hn : 1 ≤ n) :
    zhuDenomCoeff n =
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 : ℝ) ^ (2 * n) / ((2 * n + 2).factorial : ℝ) := by
  rw [zhuDenomCoeff_def]
  have hfac : ((2 * n + 2).factorial : ℝ) =
      (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    have h1 : (2 * n + 2).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast h1
  have hpow : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
    have hexp : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ]
    ring
  rw [hfac, hpow]
  have hne1 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hne3 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- For every $n \ge 1$, $a_n / b_n = 1 + 2 c_n$. -/
theorem zhuCoeffRatio_eq {n : ℕ} (hn : 1 ≤ n) :
    zhuNumerCoeff n / zhuDenomCoeff n = 1 + 2 * zhuRatioAux n := by
  rw [zhuNumerCoeff_def, zhuDenomCoeff_eq hn, zhuRatioAux_def]
  have hpow1 : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ (2 * n) := by rw [pow_succ]; ring
  have hpow2 : (2 : ℝ) ^ (2 * n + 2) = 4 * (2 : ℝ) ^ (2 * n) := by
    rw [show 2 * n + 2 = (2 * n) + 2 by omega, pow_add]
    norm_num
    ring
  rw [hpow1, hpow2]
  have hne1 : ((2 * n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne3 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hne4 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hne5 : 2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- For every $n \ge 1$, $c_{n+1} \le c_n$. -/
theorem zhuRatioAux_antitone_step {n : ℕ} (hn : 1 ≤ n) :
    zhuRatioAux (n + 1) ≤ zhuRatioAux n := by
  rw [zhuRatioAux_def, zhuRatioAux_def]
  push_cast
  have hd1 : 0 < 2 * ((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) + 1 := by positivity
  have hd2 : 0 < 2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  nlinarith

/-- For every $n \ge 2$, $c_{n+1} < c_n$ strictly. -/
theorem zhuRatioAux_strict_step {n : ℕ} (hn : 2 ≤ n) :
    zhuRatioAux (n + 1) < zhuRatioAux n := by
  rw [zhuRatioAux_def, zhuRatioAux_def]
  push_cast
  have hd1 : 0 < 2 * ((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) + 1 := by positivity
  have hd2 : 0 < 2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  nlinarith

/-- The shifted ratio sequence $k \mapsto a_{k+1} / b_{k+1}$ is antitone on $\mathbb{N}$. -/
theorem antitone_zhuCoeffRatio_succ :
    Antitone (fun k : ℕ ↦ zhuNumerCoeff (k + 1) / zhuDenomCoeff (k + 1)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [zhuCoeffRatio_eq (by omega), zhuCoeffRatio_eq (by omega)]
  linarith [zhuRatioAux_antitone_step (n := k + 1) (by omega)]

/-- For all $k \ge 1$, $a_{k+2} / b_{k+2} < a_{k+1} / b_{k+1}$ strictly. -/
theorem zhuCoeffRatio_succ_strict_of_pos {k : ℕ} (hk : 1 ≤ k) :
    zhuNumerCoeff (k + 2) / zhuDenomCoeff (k + 2) <
      zhuNumerCoeff (k + 1) / zhuDenomCoeff (k + 1) := by
  rw [zhuCoeffRatio_eq (by omega), zhuCoeffRatio_eq (by omega)]
  linarith [zhuRatioAux_strict_step (n := k + 1) (by omega)]

private lemma sinh_sq_eq (t : ℝ) :
    Real.sinh t ^ 2 = (Real.cosh (2 * t) - 1) / 2 := by
  rw [Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2]
  nlinarith

private lemma cosh_sq_eq (t : ℝ) :
    Real.cosh t ^ 2 = (Real.cosh (2 * t) + 1) / 2 := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2]
  nlinarith

private lemma two_mul_sinh_mul_cosh (t : ℝ) :
    2 * Real.sinh t * Real.cosh t = Real.sinh (2 * t) := by
  rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h1, h2]
  ring

private lemma zhuDenom_term_eq (k : ℕ) (t : ℝ) :
    (t ^ 2 / 2) * ((2 * t) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) =
      zhuDenomCoeff (k + 1) * t ^ (2 * (k + 1) + 2) := by
  rw [zhuDenomCoeff_def]
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hexp, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, mul_pow, pow_succ (2 : ℝ),
    show (2 * k + 1) + 1 + 2 = (2 * k + 1) + 3 by omega, pow_add]
  have hne : (((2 * k + 1) + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

/-- The corrected denominator satisfies
$B(t) = t^2 \sinh^2 t = \sum_{n=1}^\infty b_n t^{2n+2}$ for all $t \in \mathbb{R}$. -/
theorem hasSum_zhuDenom (t : ℝ) :
    HasSum (fun k : ℕ ↦ zhuDenomCoeff (k + 1) * t ^ (2 * (k + 1) + 2)) (zhuDenom t) := by
  have hcosh : HasSum (fun k : ℕ ↦ (2 * t) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
      (Real.cosh (2 * t) - 1) := by
    have h0 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
      (2 * t) ^ (2 * n) / ((2 * n).factorial : ℝ))).mpr (Real.hasSum_cosh (2 * t))
    simpa using h0
  have hmul := hcosh.mul_left (t ^ 2 / 2)
  have hval : (t ^ 2 / 2) * (Real.cosh (2 * t) - 1) = zhuDenom t := by
    rw [zhuDenom_def, sinh_sq_eq]
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  exact (zhuDenom_term_eq k t).symm

private lemma zhuNumer_combined_term_zero (t : ℝ) :
    (-2) * ((2 * t) ^ (2 * (0 + 1)) / ((2 * (0 + 1)).factorial : ℝ)) +
      (3 / 2 * t) * ((2 * t) ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ)) +
      (t ^ 2 / 2) * ((2 * t) ^ (2 * 0) / ((2 * 0).factorial : ℝ)) = -(t ^ 2 / 2) := by
  norm_num [Nat.factorial]
  ring

private lemma zhuNumer_combined_term_succ (n : ℕ) (t : ℝ) :
    (-2) * ((2 * t) ^ (2 * ((n + 1) + 1)) / ((2 * ((n + 1) + 1)).factorial : ℝ)) +
      (3 / 2 * t) * ((2 * t) ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)) +
      (t ^ 2 / 2) * ((2 * t) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) =
      zhuNumerCoeff (n + 1) * t ^ (2 * (n + 1) + 2) := by
  rw [zhuNumerCoeff_def]
  have hfac1 : ((2 * (n + 1) + 2).factorial : ℝ) =
      (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) * ((2 * (n + 1)).factorial : ℝ) := by
    have h1 : (2 * (n + 1) + 2).factorial =
        (2 * n + 4) * (2 * n + 3) * (2 * (n + 1)).factorial := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 3) + 1 by omega, Nat.factorial_succ,
        show 2 * n + 3 = (2 * (n + 1)) + 1 by omega, Nat.factorial_succ]
      ring
    exact_mod_cast h1
  have hfac2 : ((2 * (n + 1) + 1).factorial : ℝ) =
      (2 * (n : ℝ) + 3) * ((2 * (n + 1)).factorial : ℝ) := by
    have h1 : (2 * (n + 1) + 1).factorial = (2 * n + 3) * (2 * (n + 1)).factorial := by
      rw [show 2 * (n + 1) + 1 = (2 * (n + 1)) + 1 by omega, Nat.factorial_succ]
      ring
    exact_mod_cast h1
  have hpow_a : (2 : ℝ) ^ (2 * (n + 1) + 2) = 4 * (2 : ℝ) ^ (2 * (n + 1)) := by
    rw [show 2 * (n + 1) + 2 = (2 * (n + 1)) + 2 by omega, pow_add]
    norm_num
    ring
  have hpow_b : (2 : ℝ) ^ (2 * (n + 1) + 1) = 2 * (2 : ℝ) ^ (2 * (n + 1)) := by
    rw [pow_succ]
    ring
  rw [show 2 * ((n + 1) + 1) = 2 * (n + 1) + 2 by omega, mul_pow, mul_pow, mul_pow,
    hfac1, hfac2, hpow_a, hpow_b]
  have hne1 : ((2 * (n + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hne3 : 2 * (n : ℝ) + 4 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The numerator satisfies
$A(t) = -4 \sinh^2 t + 3 t \sinh t \cosh t + t^2 \cosh^2 t = \sum_{n=1}^\infty a_n t^{2n+2}$
for all $t \in \mathbb{R}$. -/
theorem hasSum_zhuNumer (t : ℝ) :
    HasSum (fun k : ℕ ↦ zhuNumerCoeff (k + 1) * t ^ (2 * (k + 1) + 2)) (zhuNumer t) := by
  have hcosh1 : HasSum (fun k : ℕ ↦ (2 * t) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
      (Real.cosh (2 * t) - 1) := by
    have h0 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
      (2 * t) ^ (2 * n) / ((2 * n).factorial : ℝ))).mpr (Real.hasSum_cosh (2 * t))
    simpa using h0
  have h1 : HasSum (fun k : ℕ ↦ (-2) * ((2 * t) ^ (2 * (k + 1)) /
      ((2 * (k + 1)).factorial : ℝ))) (-2 * (Real.cosh (2 * t) - 1)) :=
    hcosh1.mul_left (-2)
  have h2 : HasSum (fun k : ℕ ↦ (3 / 2 * t) * ((2 * t) ^ (2 * k + 1) /
      ((2 * k + 1).factorial : ℝ))) ((3 / 2 * t) * Real.sinh (2 * t)) :=
    (Real.hasSum_sinh (2 * t)).mul_left (3 / 2 * t)
  have h3 : HasSum (fun k : ℕ ↦ (t ^ 2 / 2) * ((2 * t) ^ (2 * k) /
      ((2 * k).factorial : ℝ))) ((t ^ 2 / 2) * Real.cosh (2 * t)) :=
    (Real.hasSum_cosh (2 * t)).mul_left (t ^ 2 / 2)
  have hsum := (hasSum_nat_add_iff' 1 (f := fun b : ℕ ↦
      (-2) * ((2 * t) ^ (2 * (b + 1)) / ((2 * (b + 1)).factorial : ℝ)) +
        (3 / 2 * t) * ((2 * t) ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)) +
        (t ^ 2 / 2) * ((2 * t) ^ (2 * b) / ((2 * b).factorial : ℝ)))).mpr
      ((h1.add h2).add h3)
  simp only [Finset.sum_range_one] at hsum
  have hval : -2 * (Real.cosh (2 * t) - 1) + (3 / 2 * t) * Real.sinh (2 * t) +
      (t ^ 2 / 2) * Real.cosh (2 * t) -
      ((-2) * ((2 * t) ^ (2 * (0 + 1)) / ((2 * (0 + 1)).factorial : ℝ)) +
        (3 / 2 * t) * ((2 * t) ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ)) +
        (t ^ 2 / 2) * ((2 * t) ^ (2 * 0) / ((2 * 0).factorial : ℝ))) = zhuNumer t := by
    rw [zhuNumer_combined_term_zero, zhuNumer_def, sinh_sq_eq, cosh_sq_eq,
      ← two_mul_sinh_mul_cosh]
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  simpa using (zhuNumer_combined_term_succ n t).symm

/-- Summability of the shifted numerator series $\sum_{k=0}^\infty a_{k+1} u^k$ for all
$u \in \mathbb{R}$. -/
theorem summable_zhuNumerCoeff_pow (u : ℝ) :
    Summable (fun k : ℕ ↦ zhuNumerCoeff (k + 1) * u ^ k) := by
  by_cases hu : u = 0
  · subst hu
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [Finset.notMem_singleton.mp hk]
  · have hpos_abs : 0 < |u| := abs_pos.mpr hu
    set r : ℝ := Real.sqrt |u|
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_abs
    have hr_sq : r ^ 2 = |u| := Real.sq_sqrt hpos_abs.le
    have hsum_r := (hasSum_zhuNumer r).summable
    have hmul := hsum_r.mul_left (r ^ 4)⁻¹
    have habs : Summable (fun k : ℕ ↦ |zhuNumerCoeff (k + 1) * u ^ k|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hmul.abs
      have hexp : 2 * (k + 1) + 2 = 4 + 2 * k := by omega
      simp only [hexp, pow_add, pow_mul, hr_sq, abs_mul, abs_pow,
        abs_of_pos hr_pos, abs_of_pos hpos_abs,
        abs_of_pos (inv_pos.mpr (pow_pos hr_pos 4))]
      rw [mul_left_comm (r ^ 4)⁻¹, ← mul_assoc ((r ^ 4)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero 4 hr_pos.ne'), one_mul]
    exact Summable.of_abs habs

/-- Summability of the shifted denominator series $\sum_{k=0}^\infty b_{k+1} u^k$ for all
$u \in \mathbb{R}$. -/
theorem summable_zhuDenomCoeff_pow (u : ℝ) :
    Summable (fun k : ℕ ↦ zhuDenomCoeff (k + 1) * u ^ k) := by
  by_cases hu : u = 0
  · subst hu
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [Finset.notMem_singleton.mp hk]
  · have hpos_abs : 0 < |u| := abs_pos.mpr hu
    set r : ℝ := Real.sqrt |u|
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_abs
    have hr_sq : r ^ 2 = |u| := Real.sq_sqrt hpos_abs.le
    have hsum_r := (hasSum_zhuDenom r).summable
    have hmul := hsum_r.mul_left (r ^ 4)⁻¹
    have habs : Summable (fun k : ℕ ↦ |zhuDenomCoeff (k + 1) * u ^ k|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hmul.abs
      have hexp : 2 * (k + 1) + 2 = 4 + 2 * k := by omega
      simp only [hexp, pow_add, pow_mul, hr_sq, abs_mul, abs_pow,
        abs_of_pos hr_pos, abs_of_pos hpos_abs,
        abs_of_pos (inv_pos.mpr (pow_pos hr_pos 4))]
      rw [mul_left_comm (r ^ 4)⁻¹, ← mul_assoc ((r ^ 4)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero 4 hr_pos.ne'), one_mul]
    exact Summable.of_abs habs

/-- For $t \ne 0$, $I(t)$ equals the ratio of shifted power series in $u = t^2$. -/
theorem zhuQuot_eq_tsum_div {t : ℝ} (ht : t ≠ 0) :
    zhuQuot t =
      (∑' k : ℕ, zhuNumerCoeff (k + 1) * (t ^ 2) ^ k) /
        (∑' k : ℕ, zhuDenomCoeff (k + 1) * (t ^ 2) ^ k) := by
  rw [zhuQuot_def, ← (hasSum_zhuNumer t).tsum_eq, ← (hasSum_zhuDenom t).tsum_eq]
  have hfac (d : ℕ → ℝ) :
      (∑' k : ℕ, d (k + 1) * t ^ (2 * (k + 1) + 2)) =
        t ^ 4 * ∑' k : ℕ, d (k + 1) * (t ^ 2) ^ k := by
    have hterm : (fun k : ℕ ↦ d (k + 1) * t ^ (2 * (k + 1) + 2)) =
        fun k : ℕ ↦ t ^ 4 * (d (k + 1) * (t ^ 2) ^ k) := by
      ext k
      rw [show 2 * (k + 1) + 2 = 4 + 2 * k by omega, pow_add, pow_mul]
      ring
    rw [hterm, tsum_mul_left]
  rw [hfac zhuNumerCoeff, hfac zhuDenomCoeff, mul_div_mul_left _ _ (pow_ne_zero 4 ht)]

/-- By the power series ratio monotonicity criterion, $I(t)$ is strictly decreasing on $(0, \infty)$
and hence on $(0, \mathrm{artanh}(\sqrt{15}/4))$. -/
theorem strictAntiOn_zhuQuot_of_powerSeries :
    StrictAntiOn zhuQuot (Set.Ioo 0 (Real.artanh (Real.sqrt 15 / 4))) := by
  let a' : ℕ → ℝ := fun k ↦ (5 / 3) * zhuDenomCoeff (k + 1) - zhuNumerCoeff (k + 1)
  let b' : ℕ → ℝ := fun k ↦ zhuDenomCoeff (k + 1)
  let a'' : ℕ → ℝ := fun j ↦ a' (j + 2)
  let b'' : ℕ → ℝ := fun j ↦ b' (j + 2)
  have hb'_pos : ∀ k : ℕ, 0 < b' k := fun k ↦ zhuDenomCoeff_pos (k + 1)
  have hb''_pos : ∀ j : ℕ, 0 < b'' j := fun j ↦ hb'_pos (j + 2)
  have ha'_zero : a' 0 = 0 := by
    have h0 : zhuNumerCoeff 1 / zhuDenomCoeff 1 = 5 / 3 := by
      rw [zhuCoeffRatio_eq le_rfl, zhuRatioAux_def]; norm_num
    have hmul := (div_eq_iff (hb'_pos 0).ne').mp h0
    dsimp [a', b']; linarith
  have ha'_one : a' 1 = 0 := by
    have h1 : zhuNumerCoeff 2 / zhuDenomCoeff 2 = 5 / 3 := by
      rw [zhuCoeffRatio_eq (by omega), zhuRatioAux_def]; norm_num
    have hmul := (div_eq_iff (hb'_pos 1).ne').mp h1
    dsimp [a', b']; linarith
  have ha''_pos : ∀ j : ℕ, 0 < a'' j := by
    intro j
    have hanti : zhuNumerCoeff (j + 3) / zhuDenomCoeff (j + 3) ≤
        zhuNumerCoeff 3 / zhuDenomCoeff 3 :=
      antitone_zhuCoeffRatio_succ (by omega : 2 ≤ j + 2)
    have hstrict : zhuNumerCoeff 3 / zhuDenomCoeff 3 < 5 / 3 := by
      have h1 : zhuNumerCoeff 2 / zhuDenomCoeff 2 = 5 / 3 := by
        rw [zhuCoeffRatio_eq (by omega), zhuRatioAux_def]; norm_num
      linarith [zhuCoeffRatio_succ_strict_of_pos (k := 1) le_rfl]
    have hmul := (div_lt_iff₀ (hb''_pos j)).mp (hanti.trans_lt hstrict)
    dsimp [a'', a', b'']; linarith
  have hstrict_rat : StrictMono (fun j : ℕ ↦ a'' j / b'' j) := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    have hdiv (k : ℕ) : a'' k / b'' k = 5 / 3 - zhuNumerCoeff (k + 3) / zhuDenomCoeff (k + 3) := by
      dsimp [a'', a', b'', b']
      rw [sub_div, mul_div_cancel_right₀ _ (zhuDenomCoeff_pos (k + 3)).ne']
    rw [hdiv j, hdiv (j + 1)]
    have hstep := zhuRatioAux_strict_step (n := j + 3) (by omega)
    rw [show j + 1 + 3 = (j + 3) + 1 by omega, zhuCoeffRatio_eq (by omega),
      zhuCoeffRatio_eq (by omega)]
    linarith
  have hsum_a' (u : ℝ) : Summable (fun k : ℕ ↦ a' k * u ^ k) := by
    convert ((summable_zhuDenomCoeff_pow u).mul_left (5 / 3)).sub
      (summable_zhuNumerCoeff_pow u) using 1
    ext k; dsimp [a']; ring
  have hsum_a'' (u : ℝ) : Summable (fun j : ℕ ↦ a'' j * u ^ j) := by
    have hshift := (summable_nat_add_iff 2).mpr (hsum_a' u)
    by_cases hu : u = 0
    · subst hu
      exact summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
        simp [Finset.notMem_singleton.mp hj]
    · have hmul := hshift.mul_left (u ^ 2)⁻¹
      convert hmul using 1
      ext j
      dsimp [a'']
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      rw [pow_add]
      field_simp
  have hsum_b'' (u : ℝ) : Summable (fun j : ℕ ↦ b'' j * u ^ j) := by
    have hshift := (summable_nat_add_iff 2).mpr (summable_zhuDenomCoeff_pow u)
    by_cases hu : u = 0
    · subst hu
      exact summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
        simp [Finset.notMem_singleton.mp hj]
    · have hmul := hshift.mul_left (u ^ 2)⁻¹
      convert hmul using 1
      ext j
      dsimp [b'', b']
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      rw [pow_add]
      field_simp
  let T : ℝ := (Real.artanh (Real.sqrt 15 / 4)) ^ 2 + 1
  have hmono_tail := PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono (T := T)
    (fun u _ ↦ hsum_a'' u) (fun u _ ↦ hsum_b'' u) hb''_pos hstrict_rat
  intro x hx y hy hxy
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx.1.ne'
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy.1.ne'
  have hx2_lt : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ (n := 2) hxy hx.1.le (by decide)
  have hy2_lt_T : y ^ 2 < T := by
    dsimp [T]
    linarith [pow_lt_pow_left₀ (n := 2) hy.2 hy.1.le (by decide)]
  have hx2_lt_T : x ^ 2 < T := hx2_lt.trans hy2_lt_T
  let N (u : ℝ) : ℝ := ∑' j : ℕ, a'' j * u ^ j
  let D2 (u : ℝ) : ℝ := ∑' j : ℕ, b'' j * u ^ j
  have hNx_pos : 0 < N (x ^ 2) := by
    have hle := PaperLib.Real.le_tsum_pow_of_pos (T := T) (fun u _ ↦ hsum_a'' u) ha''_pos
      ⟨hx2_pos.le, hx2_lt_T⟩
    linarith [hle.1, hle.2]
  have hNx_lt_Ny : N (x ^ 2) < N (y ^ 2) :=
    Summable.tsum_lt_tsum (i := 1)
      (fun j ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx2_pos.le hx2_lt.le j) (ha''_pos j).le)
      (by simpa using mul_lt_mul_of_pos_left hx2_lt (ha''_pos 1))
      (hsum_a'' (x ^ 2)) (hsum_a'' (y ^ 2))
  have hNy_pos : 0 < N (y ^ 2) := hNx_pos.trans hNx_lt_Ny
  have hDx_pos : 0 < D2 (x ^ 2) := by
    have hle := PaperLib.Real.le_tsum_pow_of_pos (T := T) (fun u _ ↦ hsum_b'' u) hb''_pos
      ⟨hx2_pos.le, hx2_lt_T⟩
    linarith [hle.1, hle.2]
  have hDy_pos : 0 < D2 (y ^ 2) := by
    have hle := PaperLib.Real.le_tsum_pow_of_pos (T := T) (fun u _ ↦ hsum_b'' u) hb''_pos
      ⟨hy2_pos.le, hy2_lt_T⟩
    linarith [hle.1, hle.2]
  have htail_lt : N (x ^ 2) / D2 (x ^ 2) < N (y ^ 2) / D2 (y ^ 2) :=
    hmono_tail ⟨hx2_pos, hx2_lt_T⟩ ⟨hy2_pos, hy2_lt_T⟩ hx2_lt
  have hinv_tail : D2 (y ^ 2) / N (y ^ 2) < D2 (x ^ 2) / N (x ^ 2) := by
    rw [div_lt_div_iff₀ hNy_pos hNx_pos]
    rw [div_lt_div_iff₀ hDx_pos hDy_pos] at htail_lt
    linarith
  have hrec (z : ℝ) (hz : z ≠ 0) :
      (b' 0 / (z ^ 2) ^ 2 + b' 1 / z ^ 2 + D2 (z ^ 2)) / N (z ^ 2) =
        1 / (5 / 3 - zhuQuot z) := by
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have hnum_split : (∑' k : ℕ, a' k * (z ^ 2) ^ k) = (z ^ 2) ^ 2 * N (z ^ 2) := by
      rw [(hsum_a' (z ^ 2)).tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr
        (hsum_a' (z ^ 2))).tsum_eq_zero_add]
      simp only [pow_zero, mul_one, ha'_zero, ha'_one, zero_mul, zero_add]
      have hterm : (fun j : ℕ ↦ a' (j + 1 + 1) * (z ^ 2) ^ (j + 1 + 1)) =
          fun j : ℕ ↦ (z ^ 2) ^ 2 * (a'' j * (z ^ 2) ^ j) := by
        ext j; dsimp [a'']; rw [show j + 1 + 1 = j + 2 by omega, pow_add]; ring
      rw [hterm, tsum_mul_left]
    have hden_split : (∑' k : ℕ, b' k * (z ^ 2) ^ k) =
        b' 0 + b' 1 * z ^ 2 + (z ^ 2) ^ 2 * D2 (z ^ 2) := by
      rw [(summable_zhuDenomCoeff_pow (z ^ 2)).tsum_eq_zero_add,
        ((summable_nat_add_iff 1).mpr (summable_zhuDenomCoeff_pow (z ^ 2))).tsum_eq_zero_add]
      simp only [pow_zero, mul_one]
      have hterm : (fun j : ℕ ↦ b' (j + 1 + 1) * (z ^ 2) ^ (j + 1 + 1)) =
          fun j : ℕ ↦ (z ^ 2) ^ 2 * (b'' j * (z ^ 2) ^ j) := by
        ext j; dsimp [b'']; rw [show j + 1 + 1 = j + 2 by omega, pow_add]; ring
      rw [hterm, tsum_mul_left]
      ring
    have hquot : 5 / 3 - zhuQuot z =
        (∑' k : ℕ, a' k * (z ^ 2) ^ k) / (∑' k : ℕ, b' k * (z ^ 2) ^ k) := by
      rw [zhuQuot_eq_tsum_div hz]
      have hsplit : (∑' k : ℕ, a' k * (z ^ 2) ^ k) =
          (5 / 3) * (∑' k : ℕ, b' k * (z ^ 2) ^ k) -
            (∑' k : ℕ, zhuNumerCoeff (k + 1) * (z ^ 2) ^ k) := by
        have hfun : (fun k : ℕ ↦ a' k * (z ^ 2) ^ k) =
            fun k : ℕ ↦ (5 / 3) * (b' k * (z ^ 2) ^ k) - zhuNumerCoeff (k + 1) * (z ^ 2) ^ k := by
          ext k; dsimp [a', b']; ring
        rw [hfun, Summable.tsum_sub ((summable_zhuDenomCoeff_pow (z ^ 2)).mul_left (5 / 3))
          (summable_zhuNumerCoeff_pow (z ^ 2)), tsum_mul_left]
      have hden_ne : (∑' k : ℕ, b' k * (z ^ 2) ^ k) ≠ 0 := by
        have hpos_z : 0 < ∑' k : ℕ, b' k * (z ^ 2) ^ k := by
          have hle0 := PaperLib.Real.le_tsum_pow_of_pos (T := z ^ 2 + 1)
            (fun u _ ↦ summable_zhuDenomCoeff_pow u) hb'_pos ⟨sq_nonneg z, by linarith⟩
          linarith [hle0.1, hle0.2]
        exact hpos_z.ne'
      rw [hsplit, sub_div, mul_div_cancel_right₀ _ hden_ne]
    rw [hquot, hnum_split, hden_split, one_div_div]
    field_simp
  have hprefix_lt : b' 0 / (y ^ 2) ^ 2 + b' 1 / y ^ 2 < b' 0 / (x ^ 2) ^ 2 + b' 1 / x ^ 2 := by
    have hp0 : 0 < b' 0 := hb'_pos 0
    have hp1 : 0 < b' 1 := hb'_pos 1
    have h1 : b' 0 / (y ^ 2) ^ 2 < b' 0 / (x ^ 2) ^ 2 :=
      div_lt_div_of_pos_left hp0 (pow_pos hx2_pos 2)
        (pow_lt_pow_left₀ (n := 2) hx2_lt hx2_pos.le (by decide))
    have h2 : b' 1 / y ^ 2 < b' 1 / x ^ 2 :=
      div_lt_div_of_pos_left hp1 hx2_pos hx2_lt
    linarith
  have hprefix_pos : 0 < b' 0 / (y ^ 2) ^ 2 + b' 1 / y ^ 2 := by
    have hp0 : 0 < b' 0 := hb'_pos 0
    have hp1 : 0 < b' 1 := hb'_pos 1
    positivity
  have hpref_div :
      (b' 0 / (y ^ 2) ^ 2 + b' 1 / y ^ 2) / N (y ^ 2) <
        (b' 0 / (x ^ 2) ^ 2 + b' 1 / x ^ 2) / N (x ^ 2) := by
    calc
      (b' 0 / (y ^ 2) ^ 2 + b' 1 / y ^ 2) / N (y ^ 2)
        < (b' 0 / (x ^ 2) ^ 2 + b' 1 / x ^ 2) / N (y ^ 2) :=
          div_lt_div_of_pos_right hprefix_lt hNy_pos
      _ < (b' 0 / (x ^ 2) ^ 2 + b' 1 / x ^ 2) / N (x ^ 2) :=
          div_lt_div_of_pos_left (hprefix_pos.trans hprefix_lt) hNx_pos hNx_lt_Ny
  have hsum_rec :
      (b' 0 / (y ^ 2) ^ 2 + b' 1 / y ^ 2 + D2 (y ^ 2)) / N (y ^ 2) <
        (b' 0 / (x ^ 2) ^ 2 + b' 1 / x ^ 2 + D2 (x ^ 2)) / N (x ^ 2) := by
    rw [add_div (b' 0 / (y ^ 2) ^ 2 + b' 1 / y ^ 2),
      add_div (b' 0 / (x ^ 2) ^ 2 + b' 1 / x ^ 2)]
    linarith
  rw [hrec y hy.1.ne', hrec x hx.1.ne'] at hsum_rec
  have hpos_rx : 0 < 1 / (5 / 3 - zhuQuot x) := by
    rw [← hrec x hx.1.ne']
    exact div_pos (by linarith [hprefix_pos, hprefix_lt, hDx_pos]) hNx_pos
  have hpos_ry : 0 < 1 / (5 / 3 - zhuQuot y) := by
    rw [← hrec y hy.1.ne']
    exact div_pos (by linarith [hprefix_pos, hDy_pos]) hNy_pos
  have hdiff_lt : 5 / 3 - zhuQuot x < 5 / 3 - zhuQuot y := by
    have h1 := one_div_lt_one_div_of_lt hpos_ry hsum_rec
    simpa [one_div_one_div] using h1
  linarith

private lemma continuousAt_tsum_pow_zero {c : ℕ → ℝ}
    (hc : ∀ u : ℝ, Summable (fun k : ℕ ↦ c k * u ^ k)) :
    ContinuousAt (fun u : ℝ ↦ ∑' k : ℕ, c k * u ^ k) 0 := by
  rw [Metric.continuousAt_iff]
  have hsum1 : Summable (fun k : ℕ ↦ |c (k + 1)|) := by
    have h1 := (hc 1).abs
    rw [← summable_nat_add_iff 1] at h1
    simpa using h1
  set M : ℝ := ∑' k : ℕ, |c (k + 1)|
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun _ ↦ abs_nonneg _
  intro ε hε
  refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun u hu ↦ ?_⟩
  have hu1 : |u| < 1 := by
    rw [Real.dist_eq, sub_zero] at hu
    exact hu.trans_le (min_le_left _ _)
  have hu2 : |u| < ε / (M + 1) := by
    rw [Real.dist_eq, sub_zero] at hu
    exact hu.trans_le (min_le_right _ _)
  have h0 : (∑' k : ℕ, c k * (0 : ℝ) ^ k) = c 0 := by
    rw [tsum_eq_single 0 fun k hk ↦ by simp [hk], pow_zero, mul_one]
  rw [Real.dist_eq, h0, (hc u).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  have htail : |∑' k : ℕ, c (k + 1) * u ^ (k + 1)| ≤ M * |u| := by
    have hsum_tail : Summable (fun k : ℕ ↦ c (k + 1) * u ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (hc u)
    calc
      |∑' k : ℕ, c (k + 1) * u ^ (k + 1)|
        ≤ ∑' k : ℕ, |c (k + 1) * u ^ (k + 1)| := by
          rw [← Real.norm_eq_abs]
          have hnorm_sum : Summable (fun k : ℕ ↦ ‖c (k + 1) * u ^ (k + 1)‖) := by
            simpa only [Real.norm_eq_abs] using hsum_tail.abs
          calc
            ‖∑' k : ℕ, c (k + 1) * u ^ (k + 1)‖
              ≤ ∑' k : ℕ, ‖c (k + 1) * u ^ (k + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
            _ = ∑' k : ℕ, |c (k + 1) * u ^ (k + 1)| := by
              simp only [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, |c (k + 1)| * |u| := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_tail.abs (hsum1.mul_right |u|)
        rw [abs_mul, abs_pow, pow_succ', ← mul_assoc]
        have hpow_le : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu1.le
        have hcu_nonneg : 0 ≤ |c (k + 1)| * |u| :=
          mul_nonneg (abs_nonneg (c (k + 1))) (abs_nonneg u)
        have hstep := mul_le_mul_of_nonneg_left hpow_le hcu_nonneg
        rwa [mul_one] at hstep
      _ = M * |u| := tsum_mul_right
  have hbound : M * |u| < ε := by
    have hmul : (M + 1) * |u| < ε := (lt_div_iff₀' (by linarith)).mp hu2
    rw [add_mul, one_mul] at hmul
    linarith [abs_nonneg u]
  linarith

/-- Right-hand limit $I(0^+) = 5 / 3$. -/
theorem tendsto_zhuQuot_nhdsGT_zero :
    Filter.Tendsto zhuQuot (nhdsWithin 0 (Set.Ioi 0)) (nhds (5 / 3)) := by
  have hsq_cont : ContinuousAt (fun t : ℝ ↦ t ^ 2) (0 : ℝ) :=
    (continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).continuousAt
  have hcont_num : ContinuousAt
      ((fun u : ℝ ↦ ∑' k : ℕ, zhuNumerCoeff (k + 1) * u ^ k) ∘ (fun t : ℝ ↦ t ^ 2)) (0 : ℝ) :=
    ContinuousAt.comp (f := fun t : ℝ ↦ t ^ 2)
      (g := fun u : ℝ ↦ ∑' k : ℕ, zhuNumerCoeff (k + 1) * u ^ k)
      (by simpa using continuousAt_tsum_pow_zero summable_zhuNumerCoeff_pow) hsq_cont
  have hcont_den : ContinuousAt
      ((fun u : ℝ ↦ ∑' k : ℕ, zhuDenomCoeff (k + 1) * u ^ k) ∘ (fun t : ℝ ↦ t ^ 2)) (0 : ℝ) :=
    ContinuousAt.comp (f := fun t : ℝ ↦ t ^ 2)
      (g := fun u : ℝ ↦ ∑' k : ℕ, zhuDenomCoeff (k + 1) * u ^ k)
      (by simpa using continuousAt_tsum_pow_zero summable_zhuDenomCoeff_pow) hsq_cont
  have h0_num : (∑' k : ℕ, zhuNumerCoeff (k + 1) * ((0 : ℝ) ^ 2) ^ k) = 5 / 3 := by
    rw [tsum_eq_single 0 fun k hk ↦ by simp [hk], pow_zero, mul_one, zhuNumerCoeff_def]
    norm_num [Nat.factorial]
  have h0_den : (∑' k : ℕ, zhuDenomCoeff (k + 1) * ((0 : ℝ) ^ 2) ^ k) = 1 := by
    rw [tsum_eq_single 0 fun k hk ↦ by simp [hk], pow_zero, mul_one, zhuDenomCoeff_def]
    norm_num [Nat.factorial]
  have hdiv : Filter.Tendsto
      (fun t : ℝ ↦ (∑' k : ℕ, zhuNumerCoeff (k + 1) * (t ^ 2) ^ k) /
        (∑' k : ℕ, zhuDenomCoeff (k + 1) * (t ^ 2) ^ k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((5 / 3) / 1)) := by
    rw [← h0_num, ← h0_den]
    exact (hcont_num.tendsto.mono_left nhdsWithin_le_nhds).div
      (hcont_den.tendsto.mono_left nhdsWithin_le_nhds) (by rw [h0_den]; norm_num)
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (zhuQuot_eq_tsum_div ht.ne').symm

/-- Right-hand limit $H(0^+) = 80 / 3$. -/
theorem tendsto_zhuH_nhdsGT_zero :
    Filter.Tendsto zhuH (nhdsWithin 0 (Set.Ioi 0)) (nhds (80 / 3)) := by
  have hartanh_cont : ContinuousAt Real.artanh 0 := by
    have hlog : ContinuousAt (fun x : ℝ ↦ 1 / 2 * Real.log ((1 + x) / (1 - x))) 0 := by
      refine continuousAt_const.mul (Real.continuousAt_log ?_ |>.comp ?_)
      · norm_num
      · exact (continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by norm_num)
    refine hlog.congr ?_
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (Real.artanh_eq_half_log hx).symm
  have hartanh_tendsto : Filter.Tendsto Real.artanh (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [Real.artanh_zero] using hartanh_cont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)] with x hx
      exact Real.artanh_pos ⟨hx.1, hx.2⟩
  have hcomp : Filter.Tendsto (fun x : ℝ ↦ 16 * zhuQuot (Real.artanh x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (16 * (5 / 3))) :=
    (tendsto_zhuQuot_nhdsGT_zero.comp hartanh_tendsto).const_mul 16
  norm_num at hcomp
  refine hcomp.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)] with x hx
  exact (zhuH_eq_sixteen_mul_zhuQuot_artanh hx.1 hx.2).symm

/-- **Corrected power series proof of Shafer's inequality**: for $0 < x < \sqrt{15}/4$,
$$\frac{\mathrm{artanh} x}{x} < \frac{8}{3 + \sqrt{25 - \frac{80}{3} x^2}}.$$ -/
theorem shafer_artanh_ineq_of_powerSeries {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < Real.sqrt 15 / 4) :
    Real.artanh x / x < 8 / (3 + Real.sqrt (25 - 80 / 3 * x ^ 2)) := by
  refine shafer_ineq_of_zhuQuot_lt hx0 hx1 ?_
  set t := Real.artanh x
  have ht_mem : t ∈ Set.Ioo 0 (Real.artanh (Real.sqrt 15 / 4)) :=
    artanh_mem_Ioo_of_mem_Ioo hx0 hx1
  set s := t / 2
  have hs_pos : 0 < s := half_pos ht_mem.1
  have hst : s < t := half_lt_self ht_mem.1
  have hs_mem : s ∈ Set.Ioo 0 (Real.artanh (Real.sqrt 15 / 4)) :=
    ⟨hs_pos, hst.trans ht_mem.2⟩
  have hlt_s : zhuQuot t < zhuQuot s := strictAntiOn_zhuQuot_of_powerSeries hs_mem ht_mem hst
  have hle_lim : zhuQuot s ≤ 5 / 3 := by
    refine ge_of_tendsto tendsto_zhuQuot_nhdsGT_zero ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hs_pos)] with w hw
    have hw_mem : w ∈ Set.Ioo 0 (Real.artanh (Real.sqrt 15 / 4)) :=
      ⟨hw.1, hw.2.trans hs_mem.2⟩
    exact (strictAntiOn_zhuQuot_of_powerSeries hw_mem hs_mem hw.2).le
  linarith

end Papers.arxiv_2103_14037
