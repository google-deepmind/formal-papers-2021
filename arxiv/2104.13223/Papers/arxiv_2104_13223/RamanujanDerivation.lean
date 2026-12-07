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

import Papers.arxiv_2104_13223.QuasisymmetricZeta
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 4 Specialization and $\alpha \leftrightarrow \beta$ Symmetry Derivation

This module formalizes the second half of Section 4 (Eqs. ``–``, the
unnumbered index-swap display at line 363, and the reindexed odd-zeta identity at line 390, lines
336–396) of Sarth Chavan, *An elementary proof of Ramanujan's identity for odd zeta values*
(`arXiv:2104.13223v4`, `2021-04-26`, `main.tex`), establishing:
1. specialization of the quasisymmetric-zeta partial-fraction identity to $x_k = \alpha^2 k^2$ and
   $z_m = \pi^2 m^2$ (``), Euler-formula transformation into Bernoulli numbers under
   $\alpha\beta = \pi^2$ (``), and absorption of $\frac{\Re\,\zeta(2n+2)}{2\alpha^{n+1}}$
   as the $p = 0$ summand (``);
2. the repaired two-step index-swap identity preceding `` (line 363), general and
   $(\alpha, \beta) = (\pi, \pi)$ disproofs of the printed $\alpha^2 m^2$ denominator, and the
   exact $\alpha \leftrightarrow \beta$ double-series symmetry ``;
3. evaluation of the $\beta$-indexed double series (``) and deduction of the reindexed
   form of Ramanujan's odd-zeta identity.

## Main declarations

* `Papers.arxiv_2104_13223.double_tsum_alpha_pi_eq_zeta_sum_add`,
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_eq_bernoulli_sum_add`,
  `Papers.arxiv_2104_13223.boseEinstein_zeta_sub_double_tsum_eq_bernoulli_sum`: Section 4
  identities ``, ``, and `` transforming the specialized
  double series into a Bernoulli sum.
* `Papers.arxiv_2104_13223.double_tsum_alpha_pi_index_swap_repaired`,
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_ne_printed_index_swap`,
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_ne_printed_index_swap_pi`: repaired index-swap
  display (line 363) and counterexamples for all $\alpha \ne 1$ and at $(\pi, \pi), n = 1$.
* `Papers.arxiv_2104_13223.double_tsum_alpha_pi_symm_beta`,
  `Papers.arxiv_2104_13223.beta_mul_double_tsum_eq_boseEinstein_zeta_sub`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity_reindexed`: $\alpha \leftrightarrow \beta$
  double-series symmetry (``), $\beta$-series evaluation (``), and the
  reindexed form of Ramanujan's odd-zeta formula.

## Source correspondence

* `main.tex`, Section 4, Eqs. ``, ``, and
  `` (lines 336–360):
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_eq_zeta_sum_add`,
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_eq_bernoulli_sum_add`,
  `Papers.arxiv_2104_13223.boseEinstein_zeta_sub_double_tsum_eq_bernoulli_sum`.
* `main.tex`, Section 4, unnumbered index-swap display (line 363),
  Eqs. ``–``, and reindexed final identity (lines 361–396):
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_index_swap_repaired`,
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_ne_printed_index_swap`,
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_ne_printed_index_swap_pi`,
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_symm_beta`,
  `Papers.arxiv_2104_13223.beta_mul_double_tsum_eq_boseEinstein_zeta_sub`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity_reindexed`.

## Formalization Notes

* In `arXiv:2104.13223v4` (`2021-04-26`, `main.tex`), Section 4,
  line 363, the intermediate display preceding Eq. `` writes
  $k^{2n}(\alpha^2 m^2 + \beta k^2)$ in place of $k^{2n}(\alpha m^2 + \beta k^2)$ when swapping
  summation indices $k \leftrightarrow m$.
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_index_swap_repaired` establishes both equalities
  with the repaired denominator $k^{2n}(\alpha m^2 + \beta k^2)$, while
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_ne_printed_index_swap` (and its explicit
  specialization `Papers.arxiv_2104_13223.double_tsum_alpha_pi_ne_printed_index_swap_pi` at
  $\alpha = \beta = \pi$, $n = 1$) shows that the printed expression differs whenever
  $\alpha \ne 1$. The numbered identity `` (line 368,
  `Papers.arxiv_2104_13223.double_tsum_alpha_pi_symm_beta`) is unaffected and holds as stated.
-/

public section

namespace Papers.arxiv_2104_13223

open scoped Nat Topology

private lemma quasisymmetricZeta_mul_sq_eq_riemannZeta_re (c : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    quasisymmetricZeta (fun k : ℕ+ ↦ c ^ 2 * (k : ℝ) ^ 2) q =
      (riemannZeta (2 * q)).re / c ^ (2 * q) := by
  rw [quasisymmetricZeta_def]
  have hcongr : (fun k : ℕ+ ↦ 1 / (c ^ 2 * (k : ℝ) ^ 2) ^ q) =
      fun k : ℕ+ ↦ (1 / c ^ (2 * q)) * ((1 : ℝ) / (k : ℝ) ^ (2 * q)) := by
    ext k
    rw [mul_pow, ← pow_mul, ← pow_mul, one_div_mul_one_div]
  rw [hcongr, tsum_mul_left, tsum_one_div_pnat_pow_eq_riemannZeta_re (by omega)]
  push_cast
  ring

private lemma summable_inv_mul_sq {c : ℝ} (hc : c ≠ 0) :
    Summable (fun k : ℕ+ ↦ 1 / (c ^ 2 * (k : ℝ) ^ 2)) := by
  refine ((summable_one_div_pnat_pow (le_refl 2)).mul_left (1 / c ^ 2)).congr fun k ↦ ?_
  field_simp [hc]

/-- Specialization of the quasisymmetric-zeta partial-fraction identity to $x_k = \alpha^2 k^2$ and
$z_m = \pi^2 m^2$ for $\alpha > 0$ and $n \ge 1$:
$\sum_{k,m=1}^\infty \frac{1}{(\alpha^2 k^2)^n (\alpha^2 k^2 + \pi^2 m^2)} =
\sum_{p=0}^{n-1} (-1)^p \frac{\Re\,\zeta(2n - 2p)}{\alpha^{2n - 2p}}
\frac{\Re\,\zeta(2p + 2)}{\pi^{2p + 2}} + (-1)^n \sum_{k,m=1}^\infty
\frac{1}{(\pi^2 m^2)^n (\alpha^2 k^2 + \pi^2 m^2)}$. -/
theorem double_tsum_alpha_pi_eq_zeta_sum_add {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((α ^ 2 * (k : ℝ) ^ 2) ^ n * (α ^ 2 * (k : ℝ) ^ 2 + Real.pi ^ 2 * (m : ℝ) ^ 2))) =
      (∑ p ∈ Finset.range n,
        (-1 : ℝ) ^ p * ((riemannZeta (2 * n - 2 * p)).re / α ^ (2 * n - 2 * p)) *
          ((riemannZeta (2 * p + 2)).re / Real.pi ^ (2 * p + 2))) +
        (-1 : ℝ) ^ n *
          ∑' k : ℕ+, ∑' m : ℕ+,
            1 / ((Real.pi ^ 2 * (m : ℝ) ^ 2) ^ n *
              (α ^ 2 * (k : ℝ) ^ 2 + Real.pi ^ 2 * (m : ℝ) ^ 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h := double_tsum_inv_pow_mul_add_quasisymmetricZeta_of_pos hn
    (x := fun k : ℕ+ ↦ α ^ 2 * (k : ℝ) ^ 2)
    (z := fun m : ℕ+ ↦ Real.pi ^ 2 * (m : ℝ) ^ 2)
    (fun k ↦ by positivity) (fun m ↦ by positivity)
    (summable_inv_mul_sq hα.ne') (summable_inv_mul_sq hpi.ne')
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  have h1 := quasisymmetricZeta_mul_sq_eq_riemannZeta_re α (q := n - p) (by omega)
  have h2 := quasisymmetricZeta_mul_sq_eq_riemannZeta_re Real.pi (q := p + 1) (by omega)
  rw [h1, h2]
  have hsub : 2 * (n - p) = 2 * n - 2 * p := by omega
  have hadd : 2 * (p + 1) = 2 * p + 2 := by ring
  rw [hsub, hadd]
  have hcast1 : 2 * ((n - p : ℕ) : ℂ) = 2 * (n : ℂ) - 2 * (p : ℂ) := by
    rw [Nat.cast_sub (by omega)]
    ring
  have hcast2 : 2 * ((p + 1 : ℕ) : ℂ) = 2 * (p : ℂ) + 2 := by
    push_cast
    ring
  rw [hcast1, hcast2]

/-- Transformation of the even-zeta convolution sum into Bernoulli numbers via Euler's formula and
$\alpha\beta = \pi^2$ ($\alpha, \beta > 0$, $n \ge 1$):
$\sum_{k,m=1}^\infty \frac{1}{(\alpha^2 k^2)^n (\alpha^2 k^2 + \pi^2 m^2)} =
(-1)^n 2^{2n} \sum_{p=1}^n \left(\frac{\beta}{\alpha}\right)^{n + 1 - p}
\frac{(-1)^p B_{2n + 2 - 2p} B_{2p}}{(2n + 2 - 2p)! (2p)!} +
(-1)^n \sum_{k,m=1}^\infty \frac{1}{(\pi^2 m^2)^n (\alpha^2 k^2 + \pi^2 m^2)}$. -/
theorem double_tsum_alpha_pi_eq_bernoulli_sum_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((α ^ 2 * (k : ℝ) ^ 2) ^ n * (α ^ 2 * (k : ℝ) ^ 2 + Real.pi ^ 2 * (m : ℝ) ^ 2))) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
          (∑ p ∈ Finset.Icc 1 n,
            (β / α) ^ (n + 1 - p) *
              ((-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
                (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)))) +
        (-1 : ℝ) ^ n *
          ∑' k : ℕ+, ∑' m : ℕ+,
            1 / ((Real.pi ^ 2 * (m : ℝ) ^ 2) ^ n *
              (α ^ 2 * (k : ℝ) ^ 2 + Real.pi ^ 2 * (m : ℝ) ^ 2)) := by
  rw [double_tsum_alpha_pi_eq_zeta_sum_add hα hn]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hba_nonneg : 0 ≤ β / α := (div_pos hβ hα).le
  have hpi_div : (Real.pi / α) ^ 2 = Real.sqrt (β / α) ^ 2 := by
    rw [Real.sq_sqrt hba_nonneg, div_pow, ← hαβ]
    field_simp [hα.ne']
  have hbij : (∑ p ∈ Finset.Icc 1 n,
        (β / α) ^ (n + 1 - p) *
          ((-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
            (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)))) =
      ∑ q ∈ Finset.range n,
        (β / α) ^ (n - q) *
          ((-1 : ℝ) ^ (q + 1) * (bernoulli (2 * n - 2 * q) : ℝ) * (bernoulli (2 * q + 2) : ℝ) /
            (((2 * n - 2 * q)! : ℝ) * ((2 * q + 2)! : ℝ))) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add' _ 0 n 1, Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : n + 1 - (q + 1) = n - q := by omega
    have h2 : 2 * n + 2 - 2 * (q + 1) = 2 * n - 2 * q := by omega
    have h3 : 2 * (q + 1) = 2 * q + 2 := by ring
    rw [h1, h2, h3]
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_range] at hq
  have hz1 := riemannZeta_two_mul_re (m := n - q) (by omega)
  have hz2 := riemannZeta_two_mul_re (m := q + 1) (by omega)
  have hc1 : 2 * (n : ℂ) - 2 * (q : ℂ) = 2 * ((n - q : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega)]
    ring
  have hc2 : 2 * (q : ℂ) + 2 = 2 * ((q + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hc1, hc2, hz1, hz2]
  have h2nq : 2 * (n - q) = 2 * n - 2 * q := by omega
  have h2q2 : 2 * (q + 1) = 2 * q + 2 := by ring
  rw [h2nq, h2q2]
  have hsign : (-1 : ℝ) ^ q * ((-1 : ℝ) ^ (n - q - 1) * (-1 : ℝ) ^ q) =
      (-1 : ℝ) ^ n * (-1 : ℝ) ^ (q + 1) := by
    rw [← pow_add, ← pow_add, ← pow_add, show q + (n - q - 1 + q) = n + q - 1 by omega,
      show n + (q + 1) = (n + q - 1) + 2 by omega, pow_add]
    norm_num
  have hpow_two : (2 : ℝ) ^ (2 * n - 2 * q) * (2 : ℝ) ^ (2 * q + 2) =
      4 * (2 : ℝ) ^ (2 * n) := by
    rw [← pow_add, show 2 * n - 2 * q + (2 * q + 2) = 2 + 2 * n by omega, pow_add]
    norm_num
  have hpow_ratio : Real.pi ^ (2 * n - 2 * q) / α ^ (2 * n - 2 * q) =
      (β / α) ^ (n - q) := by
    rw [← div_pow, show 2 * n - 2 * q = 2 * (n - q) by omega, pow_mul, hpi_div,
      Real.sq_sqrt hba_nonneg]
  have hf1 : ((2 * n - 2 * q)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((2 * q + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hapow : α ^ (2 * n - 2 * q) ≠ 0 := pow_ne_zero _ hα.ne'
  have hpipow : Real.pi ^ (2 * q + 2) ≠ 0 := pow_ne_zero _ hpi
  rw [mul_pow 2 Real.pi, mul_pow 2 Real.pi]
  calc
    (-1 : ℝ) ^ q *
        ((2 : ℝ) ^ (2 * n - 2 * q) * Real.pi ^ (2 * n - 2 * q) *
          ((-1 : ℝ) ^ (n - q - 1) * (bernoulli (2 * n - 2 * q) : ℝ) /
            (2 * ((2 * n - 2 * q)! : ℝ))) / α ^ (2 * n - 2 * q)) *
        ((2 : ℝ) ^ (2 * q + 2) * Real.pi ^ (2 * q + 2) *
          ((-1 : ℝ) ^ q * (bernoulli (2 * q + 2) : ℝ) /
            (2 * ((2 * q + 2)! : ℝ))) / Real.pi ^ (2 * q + 2))
      = ((-1 : ℝ) ^ q * ((-1 : ℝ) ^ (n - q - 1) * (-1 : ℝ) ^ q)) *
          ((2 : ℝ) ^ (2 * n - 2 * q) * (2 : ℝ) ^ (2 * q + 2) / 4) *
          (Real.pi ^ (2 * n - 2 * q) / α ^ (2 * n - 2 * q)) *
          (Real.pi ^ (2 * q + 2) / Real.pi ^ (2 * q + 2)) *
          ((bernoulli (2 * n - 2 * q) : ℝ) * (bernoulli (2 * q + 2) : ℝ) /
            (((2 * n - 2 * q)! : ℝ) * ((2 * q + 2)! : ℝ))) := by
        field_simp [hf1, hf2, hapow, hpipow]
        ring
    _ = (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
          ((β / α) ^ (n - q) *
            ((-1 : ℝ) ^ (q + 1) * (bernoulli (2 * n - 2 * q) : ℝ) *
              (bernoulli (2 * q + 2) : ℝ) /
              (((2 * n - 2 * q)! : ℝ) * ((2 * q + 2)! : ℝ)))) := by
        rw [hsign, hpow_two, hpow_ratio, div_self hpipow]
        ring

/-- Combining the Bose–Einstein Mittag-Leffler series with the Bernoulli partial-fraction sum and
absorbing $\frac{\Re\,\zeta(2n + 2)}{2\alpha^{n+1}}$ as the $p = 0$ summand ($\alpha, \beta > 0$,
$\alpha\beta = \pi^2$, $n \ge 1$):
$\alpha^{-n}\left(\sum_{k=1}^\infty \frac{k^{-(2n+1)}}{e^{2\alpha k} - 1} +
\frac{1}{2}\Re\,\zeta(2n + 1)\right) - \alpha^{n+1}\frac{(-1)^n}{\pi^{2n}}
\sum_{k,m=1}^\infty \frac{1}{m^{2n}(\alpha^2 k^2 + m^2 \pi^2)} =
(-1)^n 2^{2n} \sum_{p=0}^n \frac{(-1)^p B_{2n + 2 - 2p} B_{2p}}{(2n + 2 - 2p)! (2p)!}
\alpha^p \beta^{n + 1 - p}$. -/
theorem boseEinstein_zeta_sub_double_tsum_eq_bernoulli_sum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    α ^ (-(n : ℤ)) *
        ((∑' k : ℕ+, (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * α * (k : ℝ)) - 1)) +
          1 / 2 * (riemannZeta (2 * n + 1)).re) -
      α ^ (n + 1) *
        ((-1 : ℝ) ^ n / Real.pi ^ (2 * n) *
          ∑' k : ℕ+, ∑' m : ℕ+,
            1 / ((m : ℝ) ^ (2 * n) * (α ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
        ∑ p ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
            (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)) *
            α ^ p * β ^ (n + 1 - p) := by
  rw [boseEinstein_zeta_eq_zeta_add_double_tsum hα hn]
  have hpull1 : (∑' k : ℕ+, ∑' m : ℕ+,
        α ^ (n + 1) /
          ((α ^ 2 * (k : ℝ) ^ 2) ^ n * (Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2))) =
      α ^ (n + 1) *
        ∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((α ^ 2 * (k : ℝ) ^ 2) ^ n * (α ^ 2 * (k : ℝ) ^ 2 + Real.pi ^ 2 * (m : ℝ) ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [add_comm (Real.pi ^ 2 * (m : ℝ) ^ 2) (α ^ 2 * (k : ℝ) ^ 2)]
    ring
  have hpull2 : (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((Real.pi ^ 2 * (m : ℝ) ^ 2) ^ n *
          (α ^ 2 * (k : ℝ) ^ 2 + Real.pi ^ 2 * (m : ℝ) ^ 2))) =
      (1 / Real.pi ^ (2 * n)) *
        ∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((m : ℝ) ^ (2 * n) * (α ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (Real.pi ^ 2) ((m : ℝ) ^ 2),
      one_div_mul_one_div]
    ring
  rw [hpull1, double_tsum_alpha_pi_eq_bernoulli_sum_add hα hβ hαβ hn, hpull2]
  have hp0 : (riemannZeta (2 * n + 2)).re / (2 * α ^ (n + 1)) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
        ((-1 : ℝ) ^ 0 * (bernoulli (2 * n + 2 - 2 * 0) : ℝ) * (bernoulli (2 * 0) : ℝ) /
          (((2 * n + 2 - 2 * 0)! : ℝ) * ((2 * 0)! : ℝ)) * α ^ 0 * β ^ (n + 1 - 0)) := by
    have hz := riemannZeta_two_mul_re (m := n + 1) (by omega)
    have hc : 2 * (n : ℂ) + 2 = 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hc, hz]
    simp only [add_tsub_cancel_right, mul_zero, tsub_zero, pow_zero, one_mul, bernoulli_zero,
      Rat.cast_one, mul_one, Nat.factorial_zero, Nat.cast_one]
    have h2n2 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h2n2, mul_pow 2 Real.pi, show Real.pi ^ (2 * n + 2) = (Real.pi ^ 2) ^ (n + 1) by
      rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring], ← hαβ, mul_pow α β,
      pow_add (2 : ℝ) (2 * n) 2]
    have hapow : α ^ (n + 1) ≠ 0 := pow_ne_zero _ hα.ne'
    have hfac : ((2 * n + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hapow, hfac]
  have hsum_split : (∑ p ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
          (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)) * α ^ p * β ^ (n + 1 - p)) =
      ((-1 : ℝ) ^ 0 * (bernoulli (2 * n + 2 - 2 * 0) : ℝ) * (bernoulli (2 * 0) : ℝ) /
          (((2 * n + 2 - 2 * 0)! : ℝ) * ((2 * 0)! : ℝ)) * α ^ 0 * β ^ (n + 1 - 0)) +
        ∑ p ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
            (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)) * α ^ p * β ^ (n + 1 - p) := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add' _ 0 n 1, Nat.Ico_zero_eq_range]
  have hscale : α ^ (n + 1) *
        ((-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
          ∑ p ∈ Finset.Icc 1 n,
            (β / α) ^ (n + 1 - p) *
              ((-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
                (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)))) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
        ∑ p ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
            (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)) * α ^ p * β ^ (n + 1 - p) := by
    rw [← mul_assoc, mul_comm (α ^ (n + 1)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_le : p ≤ n + 1 := by linarith [(Finset.mem_Icc.mp hp).2]
    have hapow : α ^ (n + 1) = α ^ p * α ^ (n + 1 - p) := by
      rw [← pow_add, Nat.add_sub_of_le hp_le]
    have hcancel : α ^ (n + 1 - p) * (β / α) ^ (n + 1 - p) = β ^ (n + 1 - p) := by
      rw [← mul_pow, mul_div_cancel₀ _ hα.ne']
    rw [hapow]
    calc α ^ p * α ^ (n + 1 - p) *
          ((β / α) ^ (n + 1 - p) *
            ((-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
              (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ))))
        = (-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
            (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)) * α ^ p *
            (α ^ (n + 1 - p) * (β / α) ^ (n + 1 - p)) := by ring
      _ = (-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
            (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)) * α ^ p * β ^ (n + 1 - p) := by
          rw [hcancel]
  rw [hsum_split]
  linear_combination hp0 + hscale

private lemma summable_double_inv_pow_linear_sq {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun km : ℕ+ × ℕ+ ↦
      1 / ((km.1 : ℝ) ^ (2 * n) * (c * (km.2 : ℝ) ^ 2 + d * (km.1 : ℝ) ^ 2))) := by
  have hsd : Summable (fun k : ℕ+ ↦ 1 / (d * (k : ℝ) ^ 2)) := by
    refine ((summable_one_div_pnat_pow (le_refl 2)).mul_left (1 / d)).congr fun k ↦ ?_
    field_simp [hd.ne']
  have hsc : Summable (fun m : ℕ+ ↦ 1 / (c * (m : ℝ) ^ 2)) := by
    refine ((summable_one_div_pnat_pow (le_refl 2)).mul_left (1 / c)).congr fun m ↦ ?_
    field_simp [hc.ne']
  have hbase := summable_double_inv_pow_mul_add_of_pos
    (x := fun k : ℕ+ ↦ d * (k : ℝ) ^ 2)
    (z := fun m : ℕ+ ↦ c * (m : ℝ) ^ 2)
    (fun k ↦ by positivity) (fun m ↦ by positivity) hsd hsc (a := n) (b := 0) (by omega)
  refine (hbase.mul_left (d ^ n)).congr fun km ↦ ?_
  have hpow : (d * (km.1 : ℝ) ^ 2) ^ n = d ^ n * (km.1 : ℝ) ^ (2 * n) := by
    rw [mul_pow, ← pow_mul]
  have hdpow : d ^ n ≠ 0 := pow_ne_zero _ hd.ne'
  have hkpow : (km.1 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hden : c * (km.2 : ℝ) ^ 2 + d * (km.1 : ℝ) ^ 2 ≠ 0 := by positivity
  rw [pow_zero, mul_one, hpow, add_comm (d * (km.1 : ℝ) ^ 2) (c * (km.2 : ℝ) ^ 2)]
  field_simp [hdpow, hkpow, hden]

private lemma double_tsum_inv_pow_linear_sq_lt {c₁ c₂ d : ℝ} (hc₁ : 0 < c₁) (hlt : c₁ < c₂)
    (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((k : ℝ) ^ (2 * n) * (c₂ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2))) <
      ∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((k : ℝ) ^ (2 * n) * (c₁ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2)) := by
  have hc₂ : 0 < c₂ := hc₁.trans hlt
  have hs₁ := summable_double_inv_pow_linear_sq hc₁ hd hn
  have hs₂ := summable_double_inv_pow_linear_sq hc₂ hd hn
  have hterm_lt : ∀ k m : ℕ+,
      1 / ((k : ℝ) ^ (2 * n) * (c₂ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2)) <
        1 / ((k : ℝ) ^ (2 * n) * (c₁ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2)) := by
    intro k m
    have hm_sq : 0 < (m : ℝ) ^ 2 := by positivity
    have hk_pow : 0 < (k : ℝ) ^ (2 * n) := by positivity
    have hden₁ : 0 < (k : ℝ) ^ (2 * n) * (c₁ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2) := by positivity
    have hden_lt : (k : ℝ) ^ (2 * n) * (c₁ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2) <
        (k : ℝ) ^ (2 * n) * (c₂ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hlt hm_sq) le_rfl)
        hk_pow
    exact one_div_lt_one_div_of_lt hden₁ hden_lt
  have hinner_lt : ∀ k : ℕ+,
      (∑' m : ℕ+, 1 / ((k : ℝ) ^ (2 * n) * (c₂ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2))) <
        ∑' m : ℕ+, 1 / ((k : ℝ) ^ (2 * n) * (c₁ * (m : ℝ) ^ 2 + d * (k : ℝ) ^ 2)) :=
    fun k ↦ Summable.tsum_lt_tsum (fun m ↦ (hterm_lt k m).le) (hterm_lt k 1)
      (hs₂.prod_factor k) (hs₁.prod_factor k)
  exact Summable.tsum_lt_tsum (fun k ↦ (hinner_lt k).le) (hinner_lt 1) hs₂.prod hs₁.prod

/-- Repaired intermediate index-swap identity under $\alpha\beta = \pi^2$ ($\alpha, \beta > 0$,
$n \ge 1$):
$\sum_{k,m=1}^\infty \frac{1}{m^{2n}(\alpha^2 k^2 + m^2 \pi^2)} =
\frac{1}{\alpha}\sum_{k,m=1}^\infty \frac{1}{m^{2n}(\alpha k^2 + \beta m^2)} =
\frac{1}{\alpha}\sum_{k,m=1}^\infty \frac{1}{k^{2n}(\alpha m^2 + \beta k^2)}$. -/
theorem double_tsum_alpha_pi_index_swap_repaired {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((m : ℝ) ^ (2 * n) * (α ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) =
      1 / α *
        (∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((m : ℝ) ^ (2 * n) * (α * (k : ℝ) ^ 2 + β * (m : ℝ) ^ 2))) ∧
    1 / α *
        (∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((m : ℝ) ^ (2 * n) * (α * (k : ℝ) ^ 2 + β * (m : ℝ) ^ 2))) =
      1 / α *
        ∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((k : ℝ) ^ (2 * n) * (α * (m : ℝ) ^ 2 + β * (k : ℝ) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hmpow : (m : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have hd : α ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2 =
        α * (α * (k : ℝ) ^ 2 + β * (m : ℝ) ^ 2) := by
      rw [← hαβ]
      ring
    have hmid : α * (k : ℝ) ^ 2 + β * (m : ℝ) ^ 2 ≠ 0 := by positivity
    rw [hd]
    field_simp [hα.ne', hmpow, hmid]
  · congr 1
    have hsum : Summable (Function.uncurry fun k m : ℕ+ ↦
        1 / ((m : ℝ) ^ (2 * n) * (α * (k : ℝ) ^ 2 + β * (m : ℝ) ^ 2))) :=
      (Equiv.prodComm ℕ+ ℕ+).summable_iff.mpr (summable_double_inv_pow_linear_sq hα hβ hn)
    exact hsum.tsum_comm.symm

/-- For any $\alpha, \beta > 0$ with $\alpha\beta = \pi^2$, $\alpha \ne 1$, and $n \ge 1$, the
double series $\sum_{k,m=1}^\infty \frac{1}{m^{2n}(\alpha^2 k^2 + m^2 \pi^2)}$ differs strictly
from $\frac{1}{\alpha}\sum_{k,m=1}^\infty \frac{1}{k^{2n}(\alpha^2 m^2 + \beta k^2)}$. -/
theorem double_tsum_alpha_pi_ne_printed_index_swap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) (hα1 : α ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((m : ℝ) ^ (2 * n) * (α ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) ≠
      1 / α *
        ∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((k : ℝ) ^ (2 * n) * (α ^ 2 * (m : ℝ) ^ 2 + β * (k : ℝ) ^ 2)) := by
  obtain ⟨h1, h2⟩ := double_tsum_alpha_pi_index_swap_repaired hα hβ hαβ hn
  rw [h1, h2]
  intro heq
  have hsum_eq :
      (∑' k : ℕ+, ∑' m : ℕ+, 1 / ((k : ℝ) ^ (2 * n) * (α * (m : ℝ) ^ 2 + β * (k : ℝ) ^ 2))) =
        ∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((k : ℝ) ^ (2 * n) * (α ^ 2 * (m : ℝ) ^ 2 + β * (k : ℝ) ^ 2)) :=
    mul_left_cancel₀ (one_div_ne_zero hα.ne') heq
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hsq_lt : α ^ 2 < α := by nlinarith
    exact (double_tsum_inv_pow_linear_sq_lt (sq_pos_of_pos hα) hsq_lt hβ hn).ne hsum_eq
  · have hlt_sq : α < α ^ 2 := by nlinarith
    exact (double_tsum_inv_pow_linear_sq_lt hα hlt_sq hβ hn).ne' hsum_eq

/-- Explicit parameter-free counterexample at $\alpha = \beta = \pi$ and $n = 1$ ($\pi > 0$,
$\pi \cdot \pi = \pi^2$, $\pi \ne 1$) witnessing that
$\sum_{k,m=1}^\infty \frac{1}{m^2(\pi^2 k^2 + m^2 \pi^2)} \ne
\frac{1}{\pi}\sum_{k,m=1}^\infty \frac{1}{k^2(\pi^2 m^2 + \pi k^2)}$. -/
theorem double_tsum_alpha_pi_ne_printed_index_swap_pi :
    0 < Real.pi ∧
      Real.pi * Real.pi = Real.pi ^ 2 ∧
      Real.pi ≠ 1 ∧
      (∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((m : ℝ) ^ 2 * (Real.pi ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) ≠
        1 / Real.pi *
          ∑' k : ℕ+, ∑' m : ℕ+,
            1 / ((k : ℝ) ^ 2 * (Real.pi ^ 2 * (m : ℝ) ^ 2 + Real.pi * (k : ℝ) ^ 2)) := by
  have hpi1 : Real.pi ≠ 1 := by linarith [Real.pi_gt_three]
  exact ⟨Real.pi_pos, (sq Real.pi).symm, hpi1,
    double_tsum_alpha_pi_ne_printed_index_swap Real.pi_pos Real.pi_pos (sq Real.pi).symm hpi1
      (n := 1) le_rfl⟩

/-- Double-series symmetry under $\alpha\beta = \pi^2$ ($\alpha, \beta > 0$, $n \ge 1$):
$\sum_{k,m=1}^\infty \frac{1}{m^{2n}(\alpha^2 k^2 + m^2 \pi^2)} =
\frac{\beta}{\alpha} \sum_{k,m=1}^\infty \frac{1}{k^{2n}(\beta^2 k^2 + m^2 \pi^2)}$. -/
theorem double_tsum_alpha_pi_symm_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((m : ℝ) ^ (2 * n) * (α ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) =
      β / α *
        ∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((k : ℝ) ^ (2 * n) * (β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2)) := by
  obtain ⟨h1, h2⟩ := double_tsum_alpha_pi_index_swap_repaired hα hβ hαβ hn
  have hscale : (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((k : ℝ) ^ (2 * n) * (α * (m : ℝ) ^ 2 + β * (k : ℝ) ^ 2))) =
      β * ∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((k : ℝ) ^ (2 * n) * (β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hkpow : (k : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have hd : β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2 =
        β * (α * (m : ℝ) ^ 2 + β * (k : ℝ) ^ 2) := by
      rw [← hαβ]
      ring
    have hmid : α * (m : ℝ) ^ 2 + β * (k : ℝ) ^ 2 ≠ 0 := by positivity
    rw [hd]
    field_simp [hβ.ne', hkpow, hmid]
  rw [h1, h2, hscale]
  ring

/-- Evaluation of the $\beta$-indexed double series in terms of the Bose–Einstein Dirichlet series
at $\beta > 0$ ($n \ge 1$):
$\beta \sum_{k,m=1}^\infty \frac{1}{k^{2n}(\beta^2 k^2 + m^2 \pi^2)} =
\sum_{k=1}^\infty \frac{k^{-(2n+1)}}{e^{2\beta k} - 1} + \frac{1}{2}\Re\,\zeta(2n + 1) -
\frac{1}{2\beta}\Re\,\zeta(2n + 2)$. -/
theorem beta_mul_double_tsum_eq_boseEinstein_zeta_sub {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    β *
        (∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((k : ℝ) ^ (2 * n) * (β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) =
      (∑' k : ℕ+, (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * β * (k : ℝ)) - 1)) +
        1 / 2 * (riemannZeta (2 * n + 1)).re -
        1 / (2 * β) * (riemannZeta (2 * n + 2)).re := by
  have hbe := congr_arg (β ^ n * ·) (boseEinstein_zeta_eq_zeta_add_double_tsum hβ hn)
  have hlhs : β ^ n * β ^ (-(n : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hβ.ne')]
  have hrhs1 : β ^ n * ((riemannZeta (2 * n + 2)).re / (2 * β ^ (n + 1))) =
      1 / (2 * β) * (riemannZeta (2 * n + 2)).re := by
    rw [pow_succ β n]
    have hbpow : β ^ n ≠ 0 := pow_ne_zero _ hβ.ne'
    field_simp [hβ.ne', hbpow]
  have hrhs2 : β ^ n *
        (∑' k : ℕ+, ∑' m : ℕ+,
          β ^ (n + 1) /
            ((β ^ 2 * (k : ℝ) ^ 2) ^ n * (Real.pi ^ 2 * (m : ℝ) ^ 2 + β ^ 2 * (k : ℝ) ^ 2))) =
      β *
        (∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((k : ℝ) ^ (2 * n) * (β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hkpow : (k : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have hbpow : β ^ n ≠ 0 := pow_ne_zero _ hβ.ne'
    have hden : β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
    have hsq : (β ^ 2 * (k : ℝ) ^ 2) ^ n = β ^ n * β ^ n * (k : ℝ) ^ (2 * n) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, two_mul, pow_add]
    have hcomm : Real.pi ^ 2 * (m : ℝ) ^ 2 + β ^ 2 * (k : ℝ) ^ 2 =
        β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2 := by ring
    rw [hsq, hcomm, pow_succ β n]
    field_simp [hbpow, hkpow, hden]
  rw [← mul_assoc, hlhs, one_mul, mul_add, hrhs1, hrhs2] at hbe
  linarith

/-- Reindexed form of Ramanujan's odd-zeta identity ($\alpha, \beta > 0$, $\alpha\beta = \pi^2$,
$n \ge 1$) summing over $p \in \{0, \dots, n + 1\}$:
$\alpha^{-n}\left(\sum_{k=1}^\infty \frac{k^{-(2n+1)}}{e^{2\alpha k} - 1} +
\frac{1}{2}\Re\,\zeta(2n + 1)\right) - (-\beta)^{-n}\left(\sum_{k=1}^\infty
\frac{k^{-(2n+1)}}{e^{2\beta k} - 1} + \frac{1}{2}\Re\,\zeta(2n + 1)\right) =
(-1)^n 2^{2n} \sum_{p=0}^{n+1} \frac{(-1)^p B_{2n + 2 - 2p} B_{2p}}{(2n + 2 - 2p)! (2p)!}
\alpha^p \beta^{n + 1 - p}$. -/
theorem ramanujan_odd_zeta_identity_reindexed {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    α ^ (-(n : ℤ)) *
        ((∑' k : ℕ+, (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * α * (k : ℝ)) - 1)) +
          1 / 2 * (riemannZeta (2 * n + 1)).re) -
      (-β) ^ (-(n : ℤ)) *
        ((∑' k : ℕ+, (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * β * (k : ℝ)) - 1)) +
          1 / 2 * (riemannZeta (2 * n + 1)).re) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
        ∑ p ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ p * (bernoulli (2 * n + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
            (((2 * n + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)) *
            α ^ p * β ^ (n + 1 - p) := by
  have hmm6 := boseEinstein_zeta_sub_double_tsum_eq_bernoulli_sum hα hβ hαβ hn
  have hsymm : (∑' k : ℕ+, ∑' m : ℕ+,
        1 / ((m : ℝ) ^ (2 * n) * (α ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) =
      1 / α *
        ((∑' k : ℕ+, (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * β * (k : ℝ)) - 1)) +
          1 / 2 * (riemannZeta (2 * n + 1)).re -
          1 / (2 * β) * (riemannZeta (2 * n + 2)).re) := by
    rw [double_tsum_alpha_pi_symm_beta hα hβ hαβ hn,
      show β / α * ∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((k : ℝ) ^ (2 * n) * (β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2)) =
        1 / α * (β * ∑' k : ℕ+, ∑' m : ℕ+,
          1 / ((k : ℝ) ^ (2 * n) * (β ^ 2 * (k : ℝ) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2))) by ring,
      beta_mul_double_tsum_eq_boseEinstein_zeta_sub hβ hn]
  rw [hsymm] at hmm6
  have hpi2n : Real.pi ^ (2 * n) = α ^ n * β ^ n := by
    rw [pow_mul, ← hαβ, mul_pow]
  have hneg_beta : α ^ (n + 1) * ((-1 : ℝ) ^ n / Real.pi ^ (2 * n) * (1 / α)) =
      (-β) ^ (-(n : ℤ)) := by
    have hsign_inv : ((-1 : ℝ) ^ n)⁻¹ = (-1 : ℝ) ^ n := by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_pow]
      norm_num
    rw [hpi2n, pow_succ α n, zpow_neg, zpow_natCast, show -β = (-1 : ℝ) * β by ring,
      mul_pow (-1 : ℝ) β n, mul_inv, hsign_inv]
    have hapow : α ^ n ≠ 0 := pow_ne_zero _ hα.ne'
    have hbpow : β ^ n ≠ 0 := pow_ne_zero _ hβ.ne'
    field_simp [hα.ne', hapow, hbpow]
  have hlast : -((-β) ^ (-(n : ℤ)) * (1 / (2 * β) * (riemannZeta (2 * n + 2)).re)) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
        ((-1 : ℝ) ^ (n + 1) * (bernoulli (2 * n + 2 - 2 * (n + 1)) : ℝ) *
          (bernoulli (2 * (n + 1)) : ℝ) /
          (((2 * n + 2 - 2 * (n + 1))! : ℝ) * ((2 * (n + 1))! : ℝ)) *
          α ^ (n + 1) * β ^ (n + 1 - (n + 1))) := by
    have hz := riemannZeta_two_mul_re (m := n + 1) (by omega)
    have hc : 2 * (n : ℂ) + 2 = 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hc, hz, ← hneg_beta, hpi2n]
    have hsub1 : 2 * n + 2 - 2 * (n + 1) = 0 := by omega
    rw [hsub1, tsub_self]
    simp only [bernoulli_zero, Rat.cast_one, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul,
      pow_zero, add_tsub_cancel_right]
    have h2n2 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [mul_pow 2 Real.pi, show Real.pi ^ (2 * (n + 1)) = (Real.pi ^ 2) ^ (n + 1) by
      rw [pow_mul], ← hαβ, mul_pow α β, h2n2, pow_add (2 : ℝ) (2 * n) 2]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hsign2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
      rw [pow_succ (-1 : ℝ) n, ← mul_assoc, hsign, one_mul]
    have hapow : α ^ n ≠ 0 := pow_ne_zero _ hα.ne'
    have hbpow : β ^ n ≠ 0 := pow_ne_zero _ hβ.ne'
    have hfac : ((2 * n + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_succ α n, pow_succ β n]
    calc -(α ^ n * α * ((-1 : ℝ) ^ n / (α ^ n * β ^ n) * (1 / α)) *
            (1 / (2 * β) *
              (((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ 2) * (α ^ n * α * (β ^ n * β)) *
                ((-1 : ℝ) ^ n * (bernoulli (2 * n + 2) : ℝ) / (2 * ((2 * n + 2)! : ℝ))))))
        = -(((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (2 : ℝ) ^ (2 * n) *
            ((bernoulli (2 * n + 2) : ℝ) / ((2 * n + 2)! : ℝ)) * (α ^ n * α)) := by
          field_simp [hα.ne', hβ.ne', hapow, hbpow, hfac]
      _ = (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
            ((-1 : ℝ) ^ (n + 1) * (bernoulli (2 * n + 2) : ℝ) / ((2 * n + 2)! : ℝ) *
              (α ^ n * α)) := by
          rw [hsign]
          linear_combination -((2 : ℝ) ^ (2 * n) *
            ((bernoulli (2 * n + 2) : ℝ) / ((2 * n + 2)! : ℝ)) * (α ^ n * α)) * hsign2
  have hmul_sub : α ^ (n + 1) *
        ((-1 : ℝ) ^ n / Real.pi ^ (2 * n) *
          (1 / α *
            ((∑' k : ℕ+, (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * β * (k : ℝ)) - 1)) +
              1 / 2 * (riemannZeta (2 * n + 1)).re -
              1 / (2 * β) * (riemannZeta (2 * n + 2)).re))) =
      (-β) ^ (-(n : ℤ)) *
        ((∑' k : ℕ+, (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * β * (k : ℝ)) - 1)) +
          1 / 2 * (riemannZeta (2 * n + 1)).re -
          1 / (2 * β) * (riemannZeta (2 * n + 2)).re) := by
    rw [← hneg_beta]
    ring
  rw [hmul_sub] at hmm6
  rw [Finset.sum_range_succ]
  linear_combination hmm6 + hlast

end Papers.arxiv_2104_13223
