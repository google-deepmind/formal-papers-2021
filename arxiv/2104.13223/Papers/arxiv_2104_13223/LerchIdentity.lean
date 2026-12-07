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

public import Papers.arxiv_2104_13223.Preliminaries

import Papers.arxiv_2104_13223.BernoulliConvolution

/-!
# Lerch's Hyperbolic Cotangent Series Identity via Iterated Partial Fractions

This module formalizes Proposition `` (Eq. ``, lines 223–228)
and its Section 3 derivation (lines 256–309) in Sarth Chavan, *An elementary proof of Ramanujan's
identity for odd zeta values* (`arXiv:2104.13223v4`, `2021-04-26`,
`main.tex`), establishing Lerch's identity
$$\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^{4m+3}} =
  2^{4m+2} \pi^{4m+3} \sum_{k=0}^{2m+2} \frac{(-1)^{k+1} B_{2k} B_{4m+4-2k}}{(2k)! (4m+4-2k)!}$$
for all $m \in \mathbb{N}$, together with its complex formulation and concrete $m = 0$ evaluations
for $\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^3}$ and
$\frac{1}{2}\zeta(3) + \sum_{n=1}^\infty \frac{1}{n^3 (e^{2\pi n} - 1)}$.

## Main declarations

* `Papers.arxiv_2104_13223.summable_inv_even_pow_mul_sq_add_sq`,
  `Papers.arxiv_2104_13223.half_tsum_pi_coth_sub_zeta_eq_double_tsum`,
  `Papers.arxiv_2104_13223.half_tsum_pi_coth_sub_zeta_eq_swapped_double_tsum`: joint summability
  of the double partial-fraction series on $\mathbb{N}^+ \times \mathbb{N}^+$, expansion of
  $\frac{1}{2}\bigl(\sum \frac{\pi\coth(\pi n)}{n^{4m+3}} - \sum \frac{1}{n^{4m+4}}\bigr)$, and
  Fubini interchange of summation.
* `Papers.arxiv_2104_13223.double_tsum_even_pow_step`,
  `Papers.arxiv_2104_13223.double_tsum_even_zeta_alternating`: single partial-fraction reduction
  step and inductive alternating even-zeta convolution identity (``).
* `Papers.arxiv_2104_13223.two_mul_double_tsum_eq_folded_even_zeta`,
  `Papers.arxiv_2104_13223.tsum_pi_mul_coth_eq_folded_even_zeta`: $(k, n)$-symmetry evaluation of
  the double series and folded even-zeta formula for
  $\sum_{n=1}^\infty \frac{\pi\coth(\pi n)}{n^{4m+3}}$.
* `Papers.arxiv_2104_13223.hasSum_coth_pi_mul_div_pow_four_mul_add_three`,
  `Papers.arxiv_2104_13223.tsum_coth_pi_mul_div_pow_four_mul_add_three`,
  `Papers.arxiv_2104_13223.tsum_coth_pi_mul_div_pow_four_mul_add_three_complex`,
  `Papers.arxiv_2104_13223.tsum_coth_pi_mul_div_cube`,
  `Papers.arxiv_2104_13223.half_riemannZeta_three_add_tsum_boseEinstein_pi`: Lerch's identity
  (`HasSum`, real `tsum`, and complex `tsum`) and its $m = 0$ evaluations $\frac{7\pi^3}{180}$ and
  $\frac{7\pi^3}{360}$.

## Source correspondence

* `main.tex`, Section 1, Proposition (``, Eq.
  ``, lines 223–228):
  `Papers.arxiv_2104_13223.hasSum_coth_pi_mul_div_pow_four_mul_add_three`,
  `Papers.arxiv_2104_13223.tsum_coth_pi_mul_div_pow_four_mul_add_three`,
  `Papers.arxiv_2104_13223.tsum_coth_pi_mul_div_pow_four_mul_add_three_complex`,
  `Papers.arxiv_2104_13223.tsum_coth_pi_mul_div_cube`,
  `Papers.arxiv_2104_13223.half_riemannZeta_three_add_tsum_boseEinstein_pi`.
* `main.tex`, Section 3, lines 257–260:
  `Papers.arxiv_2104_13223.summable_inv_even_pow_mul_sq_add_sq`,
  `Papers.arxiv_2104_13223.half_tsum_pi_coth_sub_zeta_eq_double_tsum`,
  `Papers.arxiv_2104_13223.half_tsum_pi_coth_sub_zeta_eq_swapped_double_tsum`.
* `main.tex`, Section 3, lines 262–285 (Eq. ``):
  `Papers.arxiv_2104_13223.double_tsum_even_pow_step`,
  `Papers.arxiv_2104_13223.double_tsum_even_zeta_alternating`.
* `main.tex`, Section 3, lines 287–292:
  `Papers.arxiv_2104_13223.two_mul_double_tsum_eq_folded_even_zeta`,
  `Papers.arxiv_2104_13223.tsum_pi_mul_coth_eq_folded_even_zeta`.

## Formalization Notes

* None in this module; see `Papers.arxiv_2104_13223.BernoulliConvolution` for the cancelling
  factor-of-$2$ boundary-term discrepancies in Section 3 intermediate displays `` and
  `` (lines 304–308). Proposition ``
  (`Papers.arxiv_2104_13223.tsum_coth_pi_mul_div_pow_four_mul_add_three`) holds verbatim as
  stated.
-/

public section

namespace Papers.arxiv_2104_13223

open scoped Nat Topology

/-! ### 1. Double-Series Convergence and Fubini Interchange -/

/-- Whenever $a + b \ge 1$, the positive double series
$\sum_{(n, k) \in \mathbb{N}^+ \times \mathbb{N}^+} \frac{1}{n^{2a} k^{2b} (k^2 + n^2)}$ is
summable in $\mathbb{R}$. -/
theorem summable_inv_even_pow_mul_sq_add_sq {a b : ℕ} (hab : 1 ≤ a + b) :
    Summable (fun nk : ℕ+ × ℕ+ ↦
      (1 : ℝ) / ((nk.1 : ℝ) ^ (2 * a) * (nk.2 : ℝ) ^ (2 * b) *
        ((nk.2 : ℝ) ^ 2 + (nk.1 : ℝ) ^ 2))) := by
  have h2 := summable_one_div_pnat_pow (le_refl 2)
  have hmaj : Summable (fun nk : ℕ+ × ℕ+ ↦
      ((1 : ℝ) / (nk.1 : ℝ) ^ 2) * ((1 : ℝ) / (nk.2 : ℝ) ^ 2)) :=
    h2.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nk ↦ ?_) hmaj
  have hn1 : (1 : ℝ) ≤ (nk.1 : ℝ) := Nat.one_le_cast.mpr nk.1.pos
  have hk1 : (1 : ℝ) ≤ (nk.2 : ℝ) := Nat.one_le_cast.mpr nk.2.pos
  have hprod_pos : 0 < (nk.1 : ℝ) ^ 2 * (nk.2 : ℝ) ^ 2 := by positivity
  have hle : (nk.1 : ℝ) ^ 2 * (nk.2 : ℝ) ^ 2 ≤
      (nk.1 : ℝ) ^ (2 * a) * (nk.2 : ℝ) ^ (2 * b) * ((nk.2 : ℝ) ^ 2 + (nk.1 : ℝ) ^ 2) := by
    rcases (show 1 ≤ a ∨ 1 ≤ b by omega) with ha | hb
    · have hna : (nk.1 : ℝ) ^ 2 ≤ (nk.1 : ℝ) ^ (2 * a) :=
        pow_le_pow_right₀ hn1 (by omega)
      have hkb : (1 : ℝ) ≤ (nk.2 : ℝ) ^ (2 * b) := one_le_pow₀ hk1
      have hsum : (nk.2 : ℝ) ^ 2 ≤ (nk.2 : ℝ) ^ 2 + (nk.1 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (nk.1 : ℝ)]
      calc (nk.1 : ℝ) ^ 2 * (nk.2 : ℝ) ^ 2
        _ = (nk.1 : ℝ) ^ 2 * 1 * (nk.2 : ℝ) ^ 2 := by ring
        _ ≤ (nk.1 : ℝ) ^ (2 * a) * (nk.2 : ℝ) ^ (2 * b) * ((nk.2 : ℝ) ^ 2 + (nk.1 : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul hna hkb zero_le_one (by positivity)) hsum
              (by positivity) (by positivity)
    · have hna : (1 : ℝ) ≤ (nk.1 : ℝ) ^ (2 * a) := one_le_pow₀ hn1
      have hkb : (nk.2 : ℝ) ^ 2 ≤ (nk.2 : ℝ) ^ (2 * b) :=
        pow_le_pow_right₀ hk1 (by omega)
      have hsum : (nk.1 : ℝ) ^ 2 ≤ (nk.2 : ℝ) ^ 2 + (nk.1 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (nk.2 : ℝ)]
      calc (nk.1 : ℝ) ^ 2 * (nk.2 : ℝ) ^ 2
        _ = 1 * (nk.2 : ℝ) ^ 2 * (nk.1 : ℝ) ^ 2 := by ring
        _ ≤ (nk.1 : ℝ) ^ (2 * a) * (nk.2 : ℝ) ^ (2 * b) * ((nk.2 : ℝ) ^ 2 + (nk.1 : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul hna hkb (by positivity) (by positivity)) hsum
              (by positivity) (by positivity)
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le hprod_pos hle

/-- Substituting the real Mittag-Leffler expansion of $\coth(\pi n)$ into
$\frac{1}{2}\bigl(\sum_{n=1}^\infty \frac{\pi\coth(\pi n)}{n^{4m+3}} -
\sum_{n=1}^\infty \frac{1}{n^{4m+4}}\bigr)$ yields the iterated double series
$\sum_{n=1}^\infty \sum_{k=1}^\infty \frac{1}{n^{4m+2}(k^2 + n^2)}$. -/
theorem half_tsum_pi_coth_sub_zeta_eq_double_tsum (m : ℕ) :
    1 / 2 * ((∑' n : ℕ+, Real.pi * Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) -
      ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ (4 * m + 4)) =
      ∑' n : ℕ+, ∑' k : ℕ+, (1 : ℝ) / ((n : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
  have hs1 : Summable (fun n : ℕ+ ↦
      Real.pi * Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) := by
    refine ((summable_coth_mul_div_pnat_pow Real.pi_pos (k := 4 * m + 3) (by omega)).mul_left
      Real.pi).congr fun n ↦ ?_
    rw [mul_div_assoc]
  have hs2 : Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ (4 * m + 4)) :=
    summable_one_div_pnat_pow (by omega)
  rw [← hs1.tsum_sub hs2, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [coth_pi_mul_eq_one_div_add_tsum_real hn_ne]
  set S : ℝ := ∑' k : ℕ+, (1 : ℝ) / ((n : ℝ) ^ 2 + (k : ℝ) ^ 2)
  have halg : 1 / 2 * (Real.pi * (1 / (Real.pi * (n : ℝ)) + 2 * (n : ℝ) / Real.pi * S) /
      (n : ℝ) ^ (4 * m + 3) - (1 : ℝ) / (n : ℝ) ^ (4 * m + 4)) =
      (1 : ℝ) / (n : ℝ) ^ (4 * m + 2) * S := by
    have hp3 : (n : ℝ) ^ (4 * m + 3) = (n : ℝ) ^ (4 * m + 2) * (n : ℝ) := by ring
    have hp4 : (n : ℝ) ^ (4 * m + 4) = (n : ℝ) ^ (4 * m + 2) * (n : ℝ) ^ 2 := by ring
    rw [hp3, hp4]
    field_simp [hpi_ne, hn_ne]
    ring
  rw [halg]
  dsimp only [S]
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [one_div_mul_one_div, add_comm ((n : ℝ) ^ 2) ((k : ℝ) ^ 2)]

/-- Interchanging the absolutely convergent double sum converts
$\frac{1}{2}\bigl(\sum_{n=1}^\infty \frac{\pi\coth(\pi n)}{n^{4m+3}} -
\sum_{n=1}^\infty \frac{1}{n^{4m+4}}\bigr)$ into
$\sum_{k=1}^\infty \sum_{n=1}^\infty \frac{1}{n^{4m+2}(k^2 + n^2)}$. -/
theorem half_tsum_pi_coth_sub_zeta_eq_swapped_double_tsum (m : ℕ) :
    1 / 2 * ((∑' n : ℕ+, Real.pi * Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) -
      ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ (4 * m + 4)) =
      ∑' k : ℕ+, ∑' n : ℕ+, (1 : ℝ) / ((n : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
  rw [half_tsum_pi_coth_sub_zeta_eq_double_tsum m]
  have hsum : Summable (Function.uncurry fun n k : ℕ+ ↦
      (1 : ℝ) / ((n : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    refine (summable_inv_even_pow_mul_sq_add_sq (a := 2 * m + 1) (b := 0) (by omega)).congr
      fun nk ↦ ?_
    simp only [Function.uncurry, mul_zero, pow_zero, mul_one,
      show 2 * (2 * m + 1) = 4 * m + 2 by ring]
  exact hsum.tsum_comm.symm

/-! ### 2. Partial-Fraction Recursion and Alternating Even-Zeta Identity -/

private lemma partial_fraction_even_pow_term (a b : ℕ) (k n : ℕ+) :
    (1 : ℝ) / ((n : ℝ) ^ (2 * a + 2) * (k : ℝ) ^ (2 * b) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) =
      ((1 : ℝ) / (k : ℝ) ^ (2 * b + 2)) * ((1 : ℝ) / (n : ℝ) ^ (2 * a + 2)) -
        (1 : ℝ) / ((n : ℝ) ^ (2 * a) * (k : ℝ) ^ (2 * b + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hkn_ne : (k : ℝ) ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hna : (n : ℝ) ^ (2 * a + 2) = (n : ℝ) ^ (2 * a) * (n : ℝ) ^ 2 := pow_add _ _ _
  have hkb : (k : ℝ) ^ (2 * b + 2) = (k : ℝ) ^ (2 * b) * (k : ℝ) ^ 2 := pow_add _ _ _
  rw [hna, hkb]
  field_simp [hn_ne, hk_ne, hkn_ne]
  ring

private lemma double_tsum_sq_step (b : ℕ) :
    (∑' k : ℕ+, ∑' n : ℕ+,
      (1 : ℝ) / ((n : ℝ) ^ 2 * (k : ℝ) ^ (2 * b) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
      (riemannZeta (2 * b + 2)).re * (riemannZeta 2).re -
        ∑' k : ℕ+, ∑' n : ℕ+,
          (1 : ℝ) / ((k : ℝ) ^ (2 * b + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
  have hrem_prod : Summable (fun nk : ℕ+ × ℕ+ ↦
      (1 : ℝ) / ((nk.2 : ℝ) ^ (2 * b + 2) * ((nk.2 : ℝ) ^ 2 + (nk.1 : ℝ) ^ 2))) := by
    refine (summable_inv_even_pow_mul_sq_add_sq (a := 0) (b := b + 1) (by omega)).congr fun nk ↦ ?_
    simp [show 2 * (b + 1) = 2 * b + 2 by ring]
  have hrem_swap : Summable (fun kn : ℕ+ × ℕ+ ↦
      (1 : ℝ) / ((kn.1 : ℝ) ^ (2 * b + 2) * ((kn.1 : ℝ) ^ 2 + (kn.2 : ℝ) ^ 2))) :=
    hrem_prod.prod_symm
  have hinner : ∀ k : ℕ+,
      (∑' n : ℕ+, (1 : ℝ) / ((n : ℝ) ^ 2 * (k : ℝ) ^ (2 * b) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
        ((1 : ℝ) / (k : ℝ) ^ (2 * b + 2)) * (riemannZeta 2).re -
          ∑' n : ℕ+, (1 : ℝ) / ((k : ℝ) ^ (2 * b + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := fun k ↦ by
    have hs1 : Summable (fun n : ℕ+ ↦
        ((1 : ℝ) / (k : ℝ) ^ (2 * b + 2)) * ((1 : ℝ) / (n : ℝ) ^ 2)) :=
      (summable_one_div_pnat_pow (le_refl 2)).mul_left _
    have hs2 : Summable (fun n : ℕ+ ↦
        (1 : ℝ) / ((k : ℝ) ^ (2 * b + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) :=
      hrem_swap.prod_factor k
    have hcongr : (fun n : ℕ+ ↦
        (1 : ℝ) / ((n : ℝ) ^ 2 * (k : ℝ) ^ (2 * b) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
        fun n : ℕ+ ↦ ((1 : ℝ) / (k : ℝ) ^ (2 * b + 2)) * ((1 : ℝ) / (n : ℝ) ^ 2) -
          (1 : ℝ) / ((k : ℝ) ^ (2 * b + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
      ext n
      simpa using partial_fraction_even_pow_term 0 b k n
    rw [hcongr, hs1.tsum_sub hs2, tsum_mul_left,
      tsum_one_div_pnat_pow_eq_riemannZeta_re (le_refl 2), Nat.cast_ofNat]
  simp_rw [hinner]
  have hk1 : Summable (fun k : ℕ+ ↦ ((1 : ℝ) / (k : ℝ) ^ (2 * b + 2)) * (riemannZeta 2).re) :=
    (summable_one_div_pnat_pow (by omega)).mul_right _
  have hk2 : Summable (fun k : ℕ+ ↦
      ∑' n : ℕ+, (1 : ℝ) / ((k : ℝ) ^ (2 * b + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) :=
    hrem_swap.prod
  rw [hk1.tsum_sub hk2, tsum_mul_right, tsum_one_div_pnat_pow_eq_riemannZeta_re (by omega)]
  push_cast
  rfl

/-- Single partial-fraction reduction step on the positive double series: for $a \ge 1$ and
$b \in \mathbb{N}$,
$\sum_{k=1}^\infty \sum_{n=1}^\infty \frac{1}{n^{2a+2} k^{2b} (k^2 + n^2)} =
\Re\,\zeta(2b+2)\,\Re\,\zeta(2a+2) -
\sum_{k=1}^\infty \sum_{n=1}^\infty \frac{1}{n^{2a} k^{2b+2} (k^2 + n^2)}$. -/
theorem double_tsum_even_pow_step {a b : ℕ} (ha : 1 ≤ a) :
    (∑' k : ℕ+, ∑' n : ℕ+,
      (1 : ℝ) / ((n : ℝ) ^ (2 * a + 2) * (k : ℝ) ^ (2 * b) *
        ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
      (riemannZeta (2 * b + 2)).re * (riemannZeta (2 * a + 2)).re -
        ∑' k : ℕ+, ∑' n : ℕ+,
          (1 : ℝ) / ((n : ℝ) ^ (2 * a) * (k : ℝ) ^ (2 * b + 2) *
            ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
  have hrem_swap : Summable (fun kn : ℕ+ × ℕ+ ↦
      (1 : ℝ) / ((kn.2 : ℝ) ^ (2 * a) * (kn.1 : ℝ) ^ (2 * b + 2) *
        ((kn.1 : ℝ) ^ 2 + (kn.2 : ℝ) ^ 2))) := by
    have hprod := summable_inv_even_pow_mul_sq_add_sq (a := a) (b := b + 1)
      (Nat.le_add_right_of_le ha)
    refine hprod.prod_symm.congr fun kn ↦ ?_
    simp [show 2 * (b + 1) = 2 * b + 2 by ring]
  have hinner : ∀ k : ℕ+,
      (∑' n : ℕ+, (1 : ℝ) / ((n : ℝ) ^ (2 * a + 2) * (k : ℝ) ^ (2 * b) *
        ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
        ((1 : ℝ) / (k : ℝ) ^ (2 * b + 2)) * (riemannZeta (2 * a + 2)).re -
          ∑' n : ℕ+, (1 : ℝ) / ((n : ℝ) ^ (2 * a) * (k : ℝ) ^ (2 * b + 2) *
            ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := fun k ↦ by
    have hs1 : Summable (fun n : ℕ+ ↦
        ((1 : ℝ) / (k : ℝ) ^ (2 * b + 2)) * ((1 : ℝ) / (n : ℝ) ^ (2 * a + 2))) :=
      (summable_one_div_pnat_pow (by omega)).mul_left _
    have hs2 : Summable (fun n : ℕ+ ↦
        (1 : ℝ) / ((n : ℝ) ^ (2 * a) * (k : ℝ) ^ (2 * b + 2) *
          ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) :=
      hrem_swap.prod_factor k
    rw [funext (partial_fraction_even_pow_term a b k), hs1.tsum_sub hs2, tsum_mul_left,
      tsum_one_div_pnat_pow_eq_riemannZeta_re (by omega)]
    push_cast
    rfl
  simp_rw [hinner]
  have hk1 : Summable (fun k : ℕ+ ↦
      ((1 : ℝ) / (k : ℝ) ^ (2 * b + 2)) * (riemannZeta (2 * a + 2)).re) :=
    (summable_one_div_pnat_pow (by omega)).mul_right _
  have hk2 : Summable (fun k : ℕ+ ↦
      ∑' n : ℕ+, (1 : ℝ) / ((n : ℝ) ^ (2 * a) * (k : ℝ) ^ (2 * b + 2) *
        ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) :=
    hrem_swap.prod
  rw [hk1.tsum_sub hk2, tsum_mul_right, tsum_one_div_pnat_pow_eq_riemannZeta_re (by omega)]
  push_cast
  rfl

private lemma double_tsum_even_pow_iter (N : ℕ) :
    ∀ r : ℕ, r ≤ N →
      (∑' k : ℕ+, ∑' n : ℕ+,
        (1 : ℝ) / ((n : ℝ) ^ (2 * N) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
        (∑ j ∈ Finset.range r,
          (-1 : ℝ) ^ j * (riemannZeta (2 * j + 2)).re *
            (riemannZeta (2 * (N - j : ℕ))).re) +
          (-1 : ℝ) ^ r * ∑' k : ℕ+, ∑' n : ℕ+,
            (1 : ℝ) / ((n : ℝ) ^ (2 * (N - r)) * (k : ℝ) ^ (2 * r) *
              ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))
  | 0, _ => by
      simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, mul_zero, pow_zero, mul_one,
        zero_add, one_mul]
  | r + 1, hr => by
      have ih := double_tsum_even_pow_iter N r (by omega)
      rw [ih, Finset.sum_range_succ]
      set a : ℕ := N - (r + 1)
      have hNr : N - r = a + 1 := by omega
      have hstep : (∑' k : ℕ+, ∑' n : ℕ+,
          (1 : ℝ) / ((n : ℝ) ^ (2 * (N - r)) * (k : ℝ) ^ (2 * r) *
            ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
          (riemannZeta (2 * r + 2)).re * (riemannZeta (2 * (a + 1 : ℕ))).re -
            ∑' k : ℕ+, ∑' n : ℕ+,
              (1 : ℝ) / ((n : ℝ) ^ (2 * a) * (k : ℝ) ^ (2 * (r + 1)) *
                ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
        rw [hNr, show 2 * (a + 1) = 2 * a + 2 by ring, show 2 * (r + 1) = 2 * r + 2 by ring]
        rcases eq_or_ne a 0 with ha0 | ha0
        · rw [ha0]
          simpa using double_tsum_sq_step r
        · rw [show (2 : ℂ) * ((a + 1 : ℕ) : ℂ) = 2 * (a : ℂ) + 2 by push_cast; ring]
          exact double_tsum_even_pow_step (b := r) (Nat.one_le_iff_ne_zero.mpr ha0)
      rw [hstep, hNr, pow_succ]
      ring

/-- Alternating even-zeta convolution formula obtained by iterating partial fractions $2m + 1$
times:
$\sum_{k=1}^\infty \sum_{n=1}^\infty \frac{1}{n^{4m+2}(k^2 + n^2)} =
\sum_{j=0}^{2m} (-1)^j \Re\,\zeta(2j+2)\,\Re\,\zeta(4m+2-2j) -
\sum_{k=1}^\infty \sum_{n=1}^\infty \frac{1}{k^{4m+2}(k^2 + n^2)}$. -/
theorem double_tsum_even_zeta_alternating (m : ℕ) :
    (∑' k : ℕ+, ∑' n : ℕ+, (1 : ℝ) / ((n : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
      (∑ j ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ j * (riemannZeta (2 * j + 2)).re * (riemannZeta (4 * m + 2 - 2 * j)).re) -
      ∑' k : ℕ+, ∑' n : ℕ+, (1 : ℝ) / ((k : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
  have h := double_tsum_even_pow_iter (2 * m + 1) (2 * m + 1) le_rfl
  simp only [show 2 * (2 * m + 1) = 4 * m + 2 by ring, Nat.sub_self, mul_zero, pow_zero,
    one_mul] at h
  have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [h, hsign]
  have hsum : (∑ j ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ j * (riemannZeta (2 * j + 2)).re *
        (riemannZeta (2 * ((2 * m + 1 - j : ℕ) : ℂ))).re) =
      ∑ j ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ j * (riemannZeta (2 * j + 2)).re *
          (riemannZeta (4 * m + 2 - 2 * j)).re := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hcast : (2 : ℂ) * ((2 * m + 1 - j : ℕ) : ℂ) = 4 * (m : ℂ) + 2 - 2 * (j : ℂ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
  rw [hsum]
  ring

/-! ### 3. Symmetry and Folded Even-Zeta Representation -/

/-- By $(k, n)$-symmetry of the double sum and reflection of the alternating even-zeta sum around
its middle index $j = m$,
$2 \sum_{k=1}^\infty \sum_{n=1}^\infty \frac{1}{n^{4m+2}(k^2 + n^2)} =
(-1)^m (\Re\,\zeta(2m+2))^2 + 2 \sum_{k=0}^{m-1} (-1)^k \Re\,\zeta(4m+2-2k)\,\Re\,\zeta(2k+2)$. -/
theorem two_mul_double_tsum_eq_folded_even_zeta (m : ℕ) :
    2 * (∑' k : ℕ+, ∑' n : ℕ+, (1 : ℝ) / ((n : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
      (-1 : ℝ) ^ m * (riemannZeta (2 * m + 2)).re * (riemannZeta (2 * m + 2)).re +
        2 * ∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ k * (riemannZeta (4 * m + 2 - 2 * k)).re * (riemannZeta (2 * k + 2)).re := by
  have hsymm : (∑' k : ℕ+, ∑' n : ℕ+,
      (1 : ℝ) / ((k : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
      ∑' k : ℕ+, ∑' n : ℕ+,
        (1 : ℝ) / ((n : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    have hsum : Summable (Function.uncurry fun n k : ℕ+ ↦
        (1 : ℝ) / ((n : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
      refine (summable_inv_even_pow_mul_sq_add_sq (a := 2 * m + 1) (b := 0) (by omega)).congr
        fun nk ↦ ?_
      simp only [Function.uncurry, mul_zero, pow_zero, mul_one,
        show 2 * (2 * m + 1) = 4 * m + 2 by ring]
    refine Eq.trans ?_ hsum.tsum_comm.symm
    refine tsum_congr fun n ↦ tsum_congr fun k ↦ ?_
    rw [add_comm ((n : ℝ) ^ 2) ((k : ℝ) ^ 2)]
  have halt := double_tsum_even_zeta_alternating m
  rw [hsymm] at halt
  let g : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (riemannZeta (2 * j + 2)).re * (riemannZeta (4 * m + 2 - 2 * j)).re
  have htwo : 2 * (∑' k : ℕ+, ∑' n : ℕ+,
      (1 : ℝ) / ((n : ℝ) ^ (4 * m + 2) * ((k : ℝ) ^ 2 + (n : ℝ) ^ 2))) =
      ∑ j ∈ Finset.range (2 * m + 1), g j := by
    dsimp only [g]
    linarith
  rw [htwo, show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ,
    ← Finset.sum_range_reflect (fun i ↦ g (m + 1 + i)) m]
  have hgm : g m = (-1 : ℝ) ^ m * (riemannZeta (2 * m + 2)).re * (riemannZeta (2 * m + 2)).re := by
    dsimp only [g]
    rw [show (4 : ℂ) * (m : ℂ) + 2 - 2 * (m : ℂ) = 2 * (m : ℂ) + 2 by ring]
  have hleft : (∑ k ∈ Finset.range m, g k) =
      ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * (riemannZeta (4 * m + 2 - 2 * k)).re * (riemannZeta (2 * k + 2)).re :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [g]; ring
  have hright : (∑ k ∈ Finset.range m, g (m + 1 + (m - 1 - k))) =
      ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * (riemannZeta (4 * m + 2 - 2 * k)).re * (riemannZeta (2 * k + 2)).re := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hidx : m + 1 + (m - 1 - k) = 2 * m - k := by omega
    rw [hidx]
    dsimp only [g]
    have hsign : (-1 : ℝ) ^ (2 * m - k) = (-1 : ℝ) ^ k := by
      have hprod : (-1 : ℝ) ^ (2 * m - k) * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, show 2 * m - k + k = 2 * m by omega, pow_mul]
        norm_num
      have hk_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      linear_combination hprod * (-1 : ℝ) ^ k - (-1 : ℝ) ^ (2 * m - k) * hk_sq
    have hc1 : (2 : ℂ) * ((2 * m - k : ℕ) : ℂ) + 2 = 4 * (m : ℂ) + 2 - 2 * (k : ℂ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hc2 : (4 : ℂ) * (m : ℂ) + 2 - 2 * ((2 * m - k : ℕ) : ℂ) = 2 * (k : ℂ) + 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsign, hc1, hc2]
  rw [hgm, hleft, hright]
  ring

/-- Expressing $\sum_{n=1}^\infty \frac{\pi\coth(\pi n)}{n^{4m+3}}$ in terms of folded even zeta
values:
$\sum_{n=1}^\infty \frac{\pi\coth(\pi n)}{n^{4m+3}} = \Re\,\zeta(4m+4) +
(-1)^m (\Re\,\zeta(2m+2))^2 +
2 \sum_{k=1}^m (-1)^{k-1} \Re\,\zeta(4m+4-2k)\,\Re\,\zeta(2k)$. -/
theorem tsum_pi_mul_coth_eq_folded_even_zeta (m : ℕ) :
    (∑' n : ℕ+, Real.pi * Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) =
      (riemannZeta (4 * m + 4)).re +
        (-1 : ℝ) ^ m * (riemannZeta (2 * m + 2)).re * (riemannZeta (2 * m + 2)).re +
        2 * ∑ k ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 * m + 4 - 2 * k)).re * (riemannZeta (2 * k)).re := by
  have h1 := half_tsum_pi_coth_sub_zeta_eq_swapped_double_tsum m
  have hzeta : (∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ (4 * m + 4)) = (riemannZeta (4 * m + 4)).re := by
    rw [tsum_one_div_pnat_pow_eq_riemannZeta_re (by omega)]
    push_cast
    rfl
  rw [hzeta] at h1
  have h2 := two_mul_double_tsum_eq_folded_even_zeta m
  have hshift : (∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ k * (riemannZeta (4 * m + 2 - 2 * k)).re * (riemannZeta (2 * k + 2)).re) =
      ∑ k ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 * m + 4 - 2 * k)).re * (riemannZeta (2 * k)).re := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_cancel_left]
    have hc1 : (4 : ℂ) * (m : ℂ) + 4 - 2 * ((1 + j : ℕ) : ℂ) =
        4 * (m : ℂ) + 2 - 2 * (j : ℂ) := by
      push_cast
      ring
    have hc2 : (2 : ℂ) * ((1 + j : ℕ) : ℂ) = 2 * (j : ℂ) + 2 := by
      push_cast
      ring
    rw [hc1, hc2]
  rw [hshift] at h2
  linarith

/-! ### 4. Lerch's Identity and Concrete $m = 0$ Evaluations -/

/-- `HasSum` formulation of Lerch's hyperbolic cotangent series identity: for every $m \in
\mathbb{N}$, $\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^{4m+3}}$ converges to
$2^{4m+2}\pi^{4m+3} \sum_{k=0}^{2m+2} \frac{(-1)^{k+1} B_{2k} B_{4m+4-2k}}{(2k)!(4m+4-2k)!}$. -/
theorem hasSum_coth_pi_mul_div_pow_four_mul_add_three (m : ℕ) :
    HasSum (fun n : ℕ+ ↦ Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3))
      ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 3) *
        ∑ k ∈ Finset.range (2 * m + 3),
          (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ))) := by
  have hs : Summable (fun n : ℕ+ ↦ Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) :=
    summable_coth_mul_div_pnat_pow Real.pi_pos (by omega)
  have hpi_mul : Real.pi * (∑' n : ℕ+, Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) =
      (2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4) *
        ∑ k ∈ Finset.range (2 * m + 3),
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ)) := by
    rw [← tsum_mul_left]
    have hcongr : (∑' n : ℕ+,
        Real.pi * (Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3))) =
        ∑' n : ℕ+, Real.pi * Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3) :=
      tsum_congr fun n ↦ (mul_div_assoc _ _ _).symm
    rw [hcongr, tsum_pi_mul_coth_eq_folded_even_zeta m, folded_even_zeta_succ_eq_bernoulli_conv m]
  have hsign_eq : (∑ k ∈ Finset.range (2 * m + 3),
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
        (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
        (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ))) =
      ∑ k ∈ Finset.range (2 * m + 3),
        (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) *
          (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
          (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : ℝ) ^ ((k : ℤ) - 1) = (-1 : ℝ) ^ (k + 1) := by
      rw [← zpow_natCast, show ((k + 1 : ℕ) : ℤ) = ((k : ℤ) - 1) + 2 by push_cast; ring,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      norm_num
    rw [hpow]
  rw [hsign_eq, show Real.pi ^ (4 * m + 4) = Real.pi * Real.pi ^ (4 * m + 3) by ring] at hpi_mul
  have htsum_eq : (∑' n : ℕ+, Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) =
      (2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 3) *
        ∑ k ∈ Finset.range (2 * m + 3),
          (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ)) :=
    mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  exact htsum_eq ▸ hs.hasSum

/-- Real `tsum` form of Lerch's hyperbolic cotangent series identity for every $m \in \mathbb{N}$:
$$\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^{4m+3}} =
  2^{4m+2}\pi^{4m+3} \sum_{k=0}^{2m+2} \frac{(-1)^{k+1} B_{2k} B_{4m+4-2k}}{(2k)!(4m+4-2k)!}.$$ -/
theorem tsum_coth_pi_mul_div_pow_four_mul_add_three (m : ℕ) :
    (∑' n : ℕ+, Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) =
      (2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 3) *
        ∑ k ∈ Finset.range (2 * m + 3),
          (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ)) :=
  (hasSum_coth_pi_mul_div_pow_four_mul_add_three m).tsum_eq

/-- Complex `tsum` form of Lerch's hyperbolic cotangent series identity for every $m \in
\mathbb{N}$:
$$\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^{4m+3}} =
  2^{4m+2}\pi^{4m+3} \sum_{k=0}^{2m+2} \frac{(-1)^{k+1} B_{2k} B_{4m+4-2k}}{(2k)!(4m+4-2k)!}.$$ -/
theorem tsum_coth_pi_mul_div_pow_four_mul_add_three_complex (m : ℕ) :
    (∑' n : ℕ+, Complex.coth ((Real.pi : ℂ) * (n : ℂ)) / (n : ℂ) ^ (4 * m + 3)) =
      (2 : ℂ) ^ (4 * m + 2) * (Real.pi : ℂ) ^ (4 * m + 3) *
        ∑ k ∈ Finset.range (2 * m + 3),
          (-1 : ℂ) ^ (k + 1) * (bernoulli (2 * k) : ℂ) *
            (bernoulli (4 * m + 4 - 2 * k) : ℂ) /
            (((2 * k)! : ℂ) * ((4 * m + 4 - 2 * k)! : ℂ)) := by
  have hc := Complex.ofRealCLM.hasSum (hasSum_coth_pi_mul_div_pow_four_mul_add_three m)
  have hterm : (fun n : ℕ+ ↦
      Complex.ofRealCLM (Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3))) =
      fun n : ℕ+ ↦ Complex.coth ((Real.pi : ℂ) * (n : ℂ)) / (n : ℂ) ^ (4 * m + 3) := by
    ext n
    simp only [Complex.ofRealCLM_apply]
    rw [Complex.ofReal_div, ← Complex.coth_ofReal, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hterm] at hc
  refine hc.tsum_eq.trans ?_
  simp only [Complex.ofRealCLM_apply]
  push_cast
  rfl

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

/-- Concrete $m = 0$ case of Lerch's identity:
$\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^3} = \frac{7\pi^3}{180}$. -/
theorem tsum_coth_pi_mul_div_cube :
    (∑' n : ℕ+, Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ 3) = 7 * Real.pi ^ 3 / 180 := by
  have h0 := tsum_coth_pi_mul_div_pow_four_mul_add_three 0
  simp only [mul_zero, zero_add] at h0
  rw [h0]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [bernoulli_zero, bernoulli_two, bernoulli_four, Nat.factorial]
  ring

/-- Concrete $m = 0$ Bose–Einstein companion of Lerch's identity for $\zeta(3)$:
$\frac{1}{2}\Re\,\zeta(3) + \sum_{n=1}^\infty \frac{1}{n^3 (e^{2\pi n} - 1)} =
\frac{7\pi^3}{360}$. -/
theorem half_riemannZeta_three_add_tsum_boseEinstein_pi :
    1 / 2 * (riemannZeta 3).re +
      (∑' n : ℕ+, 1 / ((n : ℝ) ^ 3 * (Real.exp (2 * Real.pi * (n : ℝ)) - 1))) =
      7 * Real.pi ^ 3 / 360 := by
  have hbridge := tsum_coth_mul_div_pnat_pow_eq Real.pi_pos Nat.one_pos
  norm_num at hbridge
  have htsum_eq : (∑' n : ℕ+,
      ((n : ℝ) ^ 3)⁻¹ / (Real.exp (2 * Real.pi * (n : ℝ)) - 1)) =
      ∑' n : ℕ+, 1 / ((n : ℝ) ^ 3 * (Real.exp (2 * Real.pi * (n : ℝ)) - 1)) := by
    refine tsum_congr fun n ↦ ?_
    rw [inv_eq_one_div, div_div]
  rw [tsum_coth_pi_mul_div_cube, htsum_eq] at hbridge
  linarith

end Papers.arxiv_2104_13223
