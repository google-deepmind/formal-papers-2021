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

import Papers.arxiv_2104_13223.RamanujanDerivation

/-!
# Ramanujan's Identity for Odd Zeta Values and Berndt–Straub Reformulation

This module formalizes Ramanujan's formula for odd Riemann zeta values $\zeta(2m + 1)$
(``, Eq. ``, lines 197–202) and the Berndt–Straub hyperbolic cotangent
reformulation and specialization to Lerch's identity (lines 220–228) from Sarth Chavan, *An
elementary proof of Ramanujan's identity for odd zeta values* (`arXiv:2104.13223v4`, `2021-04-26`,
`main.tex`).

Specifically, it establishes:
1. Ramanujan's odd-zeta identity in $\mathbb{Z}$-power, $\mathbb{N}$-power, and $\mathbb{C}$-valued
   forms for $\alpha, \beta > 0$ with $\alpha\beta = \pi^2$ and $m > 0$;
2. the Berndt–Straub bidirectional equivalence between the Bose–Einstein odd-zeta equation and its
   hyperbolic cotangent counterpart, the unconditional $\coth$ odd-zeta identity, and the deduction
   of Lerch's $\coth(\pi n) / n^{4m+3}$ formula at $\alpha = \beta = \pi$, $m \mapsto 2m + 1$;
3. explicit non-degenerate asymmetric evaluations at $(\alpha, \beta) = (2\pi, \pi/2)$ for $m = 1$
   ($\frac{37}{720}\pi^2$) and $m = 2$ ($-\frac{1}{144}\pi^3 \ne 0$).

## Main declarations

* `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity_nat_pow`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity_complex`: Ramanujan's formula for
  $\zeta(2m + 1)$ (``, Eq. ``) in $\mathbb{Z}$-power,
  $\mathbb{N}$-power, and $\mathbb{C}$-valued forms.
* `Papers.arxiv_2104_13223.ramanujan_odd_zeta_eq_iff_coth_eq`,
  `Papers.arxiv_2104_13223.ramanujan_coth_odd_zeta_identity`,
  `Papers.arxiv_2104_13223.lerch_special_case_of_ramanujan_coth`: Berndt–Straub hyperbolic
  cotangent equivalence, unconditional $\coth$ odd-zeta identity, and deduction of Lerch's
  special case (``, Eq. ``).
* `Papers.arxiv_2104_13223.ramanujan_odd_zeta_two_pi_half_pi_one`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_two_pi_half_pi_two`: explicit non-degenerate
  asymmetric witnesses at $(\alpha, \beta) = (2\pi, \pi/2)$ for $m = 1$ ($\frac{37}{720}\pi^2$) and
  $m = 2$ ($-\frac{1}{144}\pi^3 \ne 0$).

## Source correspondence

* `main.tex`, Section 1, Theorem (``, Eq.
  ``, lines 197–202) and Section 4, line 396:
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity_nat_pow`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity_complex`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_two_pi_half_pi_one`,
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_two_pi_half_pi_two`.
* `main.tex`, Section 1, lines 220–228 (Berndt–Straub $\coth$
  reformulation and deduction of Proposition ``, Eq. ``):
  `Papers.arxiv_2104_13223.ramanujan_odd_zeta_eq_iff_coth_eq`,
  `Papers.arxiv_2104_13223.ramanujan_coth_odd_zeta_identity`,
  `Papers.arxiv_2104_13223.lerch_special_case_of_ramanujan_coth`.

## Formalization Notes

* None in this module; see `Papers.arxiv_2104_13223.RamanujanDerivation` for the exponent slip in
  the unnumbered index-swap display preceding `` (line 363). Theorem ``
  (Eq. ``, `Papers.arxiv_2104_13223.ramanujan_odd_zeta_identity`) holds verbatim as
  stated.
-/

public section

namespace Papers.arxiv_2104_13223

open scoped Nat Topology

/-- Ramanujan's formula for odd Riemann zeta values $\zeta(2m + 1)$: for positive real numbers
$\alpha, \beta > 0$ satisfying $\alpha\beta = \pi^2$ and every positive integer $m > 0$,
$\alpha^{-m}\left(\frac{1}{2}\Re\,\zeta(2m + 1) +
\sum_{n=1}^\infty \frac{n^{-(2m+1)}}{e^{2\alpha n} - 1}\right) -
(-\beta)^{-m}\left(\frac{1}{2}\Re\,\zeta(2m + 1) +
\sum_{n=1}^\infty \frac{n^{-(2m+1)}}{e^{2\beta n} - 1}\right) =
2^{2m} \sum_{k=0}^{m+1} \frac{(-1)^{k-1} B_{2k} B_{2m + 2 - 2k}}{(2k)! (2m + 2 - 2k)!}
\alpha^{m + 1 - k} \beta^k$. -/
theorem ramanujan_odd_zeta_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {m : ℕ} (hm : 0 < m) :
    α ^ (-(m : ℤ)) *
        (1 / 2 * (riemannZeta (2 * m + 1)).re +
          ∑' n : ℕ+, (n : ℝ) ^ (-(2 * (m : ℤ) + 1)) / (Real.exp (2 * α * (n : ℝ)) - 1)) -
      (-β) ^ (-(m : ℤ)) *
        (1 / 2 * (riemannZeta (2 * m + 1)).re +
          ∑' n : ℕ+, (n : ℝ) ^ (-(2 * (m : ℤ) + 1)) / (Real.exp (2 * β * (n : ℝ)) - 1)) =
      (2 : ℝ) ^ (2 * m) *
        ∑ k ∈ Finset.range (m + 2),
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
            α ^ (m + 1 - k) * β ^ k := by
  have hre := ramanujan_odd_zeta_identity_reindexed hα hβ hαβ (Nat.succ_le_of_lt hm)
  rw [add_comm (1 / 2 * (riemannZeta (2 * m + 1)).re),
    add_comm (1 / 2 * (riemannZeta (2 * m + 1)).re), hre]
  rw [← Finset.sum_range_reflect
    (fun p ↦ (-1 : ℝ) ^ p * (bernoulli (2 * m + 2 - 2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) /
      (((2 * m + 2 - 2 * p)! : ℝ) * ((2 * p)! : ℝ)) * α ^ p * β ^ (m + 1 - p)) (m + 2)]
  rw [mul_comm ((-1 : ℝ) ^ m), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsub1 : m + 2 - 1 - k = m + 1 - k := by omega
  have hsub2 : 2 * m + 2 - 2 * (m + 1 - k) = 2 * k := by omega
  have hsub3 : 2 * (m + 1 - k) = 2 * m + 2 - 2 * k := by omega
  have hsub4 : m + 1 - (m + 1 - k) = k := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 - k) = (-1 : ℝ) ^ ((k : ℤ) - 1) := by
    rw [← zpow_natCast (-1 : ℝ) m, ← zpow_natCast (-1 : ℝ) (m + 1 - k),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hexp : (m : ℤ) + ((m + 1 - k : ℕ) : ℤ) = ((k : ℤ) - 1) + 2 * ((m : ℤ) + 1 - (k : ℤ)) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hexp, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, mul_one]
  calc (-1 : ℝ) ^ m *
        ((-1 : ℝ) ^ (m + 1 - k) * (bernoulli (2 * k) : ℝ) *
          (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
          (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
          α ^ (m + 1 - k) * β ^ k)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 - k)) * (bernoulli (2 * k) : ℝ) *
          (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
          (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
          α ^ (m + 1 - k) * β ^ k := by ring
    _ = (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
          (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
          (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
          α ^ (m + 1 - k) * β ^ k := by rw [hsign]

/-- Natural-exponent form of Ramanujan's odd-zeta identity for $\alpha, \beta > 0$ with
$\alpha\beta = \pi^2$ and $m > 0$, written with $(\alpha^m)^{-1}$, $((-\beta)^m)^{-1}$, and
$\sum_{n=1}^\infty \frac{1}{n^{2m+1}(e^{2\alpha n} - 1)}$. -/
theorem ramanujan_odd_zeta_identity_nat_pow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {m : ℕ} (hm : 0 < m) :
    (α ^ m)⁻¹ *
        (1 / 2 * (riemannZeta (2 * m + 1)).re +
          ∑' n : ℕ+, 1 / ((n : ℝ) ^ (2 * m + 1) * (Real.exp (2 * α * (n : ℝ)) - 1))) -
      ((-β) ^ m)⁻¹ *
        (1 / 2 * (riemannZeta (2 * m + 1)).re +
          ∑' n : ℕ+, 1 / ((n : ℝ) ^ (2 * m + 1) * (Real.exp (2 * β * (n : ℝ)) - 1))) =
      (2 : ℝ) ^ (2 * m) *
        ∑ k ∈ Finset.range (m + 2),
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
            α ^ (m + 1 - k) * β ^ k := by
  have hmain := ramanujan_odd_zeta_identity hα hβ hαβ hm
  have hterm : ∀ γ : ℝ,
      (∑' n : ℕ+, (n : ℝ) ^ (-(2 * (m : ℤ) + 1)) / (Real.exp (2 * γ * (n : ℝ)) - 1)) =
        ∑' n : ℕ+, 1 / ((n : ℝ) ^ (2 * m + 1) * (Real.exp (2 * γ * (n : ℝ)) - 1)) := by
    intro γ
    refine tsum_congr fun n ↦ ?_
    rw [show (-(2 * (m : ℤ) + 1)) = -(((2 * m + 1 : ℕ) : ℤ)) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_eq_one_div, div_div]
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, hterm α, hterm β] at hmain
  exact hmain

/-- Complex-valued form of Ramanujan's odd-zeta identity for $\alpha, \beta > 0$ with
$\alpha\beta = \pi^2$ and $m > 0$, expressed directly in terms of $\zeta(2m + 1) \in \mathbb{C}$. -/
theorem ramanujan_odd_zeta_identity_complex {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {m : ℕ} (hm : 0 < m) :
    (α : ℂ) ^ (-(m : ℤ)) *
        (1 / 2 * riemannZeta (2 * m + 1) +
          ∑' n : ℕ+, (n : ℂ) ^ (-(2 * (m : ℤ) + 1)) / (Complex.exp (2 * α * (n : ℂ)) - 1)) -
      (-(β : ℂ)) ^ (-(m : ℤ)) *
        (1 / 2 * riemannZeta (2 * m + 1) +
          ∑' n : ℕ+, (n : ℂ) ^ (-(2 * (m : ℤ) + 1)) / (Complex.exp (2 * β * (n : ℂ)) - 1)) =
      (2 : ℂ) ^ (2 * m) *
        ∑ k ∈ Finset.range (m + 2),
          (-1 : ℂ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) *
            (bernoulli (2 * m + 2 - 2 * k) : ℂ) /
            (((2 * k)! : ℂ) * ((2 * m + 2 - 2 * k)! : ℂ)) *
            (α : ℂ) ^ (m + 1 - k) * (β : ℂ) ^ k := by
  have hc := congr_arg Complex.ofReal (ramanujan_odd_zeta_identity hα hβ hαβ hm)
  have hzeta : (((riemannZeta (2 * (m : ℂ) + 1)).re : ℝ) : ℂ) = riemannZeta (2 * (m : ℂ) + 1) := by
    have hk : 2 * (m : ℂ) + 1 = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hk, ofReal_riemannZeta_natCast_re (by omega)]
  push_cast at hc
  rw [hzeta] at hc
  exact hc

/-- Berndt–Straub equivalence: for any $\alpha, \beta > 0$ and $m > 0$ (without assuming
$\alpha\beta = \pi^2$), Ramanujan's Bose–Einstein odd-zeta equation holds if and only if its
hyperbolic cotangent counterpart holds. -/
theorem ramanujan_odd_zeta_eq_iff_coth_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) :
    (α ^ (-(m : ℤ)) *
          (1 / 2 * (riemannZeta (2 * m + 1)).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-(2 * (m : ℤ) + 1)) / (Real.exp (2 * α * (n : ℝ)) - 1)) -
        (-β) ^ (-(m : ℤ)) *
          (1 / 2 * (riemannZeta (2 * m + 1)).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-(2 * (m : ℤ) + 1)) / (Real.exp (2 * β * (n : ℝ)) - 1)) =
        (2 : ℝ) ^ (2 * m) *
          ∑ k ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
              (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
              (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
              α ^ (m + 1 - k) * β ^ k) ↔
      (α ^ (-(m : ℤ)) * (∑' n : ℕ+, Real.coth (α * (n : ℝ)) / (n : ℝ) ^ (2 * m + 1)) -
          (-β) ^ (-(m : ℤ)) * (∑' n : ℕ+, Real.coth (β * (n : ℝ)) / (n : ℝ) ^ (2 * m + 1)) =
        -(2 : ℝ) ^ (2 * m + 1) *
          ∑ k ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) *
              (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
              (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
              α ^ (m + 1 - k) * β ^ k) := by
  rw [tsum_coth_mul_div_pnat_pow_eq hα hm, tsum_coth_mul_div_pnat_pow_eq hβ hm]
  have hrhs : -(2 : ℝ) ^ (2 * m + 1) *
        (∑ k ∈ Finset.range (m + 2),
          (-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) *
            (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
            α ^ (m + 1 - k) * β ^ k) =
      2 * ((2 : ℝ) ^ (2 * m) *
        ∑ k ∈ Finset.range (m + 2),
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
            α ^ (m + 1 - k) * β ^ k) := by
    rw [pow_succ (2 : ℝ) (2 * m), show -((2 : ℝ) ^ (2 * m) * 2) = 2 * ((2 : ℝ) ^ (2 * m) * (-1))
      by ring, mul_assoc 2, mul_assoc ((2 : ℝ) ^ (2 * m)) (-1), Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign : (-1 : ℝ) ^ ((k : ℤ) - 1) = -((-1 : ℝ) ^ k) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast,
        show (-1 : ℝ) ^ (-1 : ℤ) = -1 by norm_num, mul_neg_one]
    rw [hsign]
    ring
  rw [hrhs]
  constructor <;> intro h <;> linarith

/-- Hyperbolic cotangent form of Ramanujan's odd-zeta identity for $\alpha, \beta > 0$ with
$\alpha\beta = \pi^2$ and $m > 0$:
$\alpha^{-m}\sum_{n=1}^\infty \frac{\coth(\alpha n)}{n^{2m+1}} -
(-\beta)^{-m}\sum_{n=1}^\infty \frac{\coth(\beta n)}{n^{2m+1}} =
-2^{2m+1} \sum_{k=0}^{m+1} \frac{(-1)^k B_{2k} B_{2m + 2 - 2k}}{(2k)! (2m + 2 - 2k)!}
\alpha^{m + 1 - k} \beta^k$. -/
theorem ramanujan_coth_odd_zeta_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {m : ℕ} (hm : 0 < m) :
    α ^ (-(m : ℤ)) * (∑' n : ℕ+, Real.coth (α * (n : ℝ)) / (n : ℝ) ^ (2 * m + 1)) -
        (-β) ^ (-(m : ℤ)) * (∑' n : ℕ+, Real.coth (β * (n : ℝ)) / (n : ℝ) ^ (2 * m + 1)) =
      -(2 : ℝ) ^ (2 * m + 1) *
        ∑ k ∈ Finset.range (m + 2),
          (-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) *
            (bernoulli (2 * m + 2 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((2 * m + 2 - 2 * k)! : ℝ)) *
            α ^ (m + 1 - k) * β ^ k :=
  (ramanujan_odd_zeta_eq_iff_coth_eq hα hβ hm).mp (ramanujan_odd_zeta_identity hα hβ hαβ hm)

/-- Lerch's hyperbolic cotangent series identity deduced by specializing
`ramanujan_coth_odd_zeta_identity` to $\alpha = \beta = \pi$ and odd index $2m + 1$
($m \in \mathbb{N}$):
$\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^{4m+3}} = 2^{4m+2} \pi^{4m+3}
\sum_{k=0}^{2m+2} \frac{(-1)^{k+1} B_{2k} B_{4m + 4 - 2k}}{(2k)! (4m + 4 - 2k)!}$. -/
theorem lerch_special_case_of_ramanujan_coth (m : ℕ) :
    (∑' n : ℕ+, Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3)) =
      (2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 3) *
        ∑ k ∈ Finset.range (2 * m + 3),
          (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoth := ramanujan_coth_odd_zeta_identity hpi hpi (sq Real.pi).symm
    (m := 2 * m + 1) (by omega)
  have hpow_idx : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
  have hpow_even : 2 * (2 * m + 1) + 2 = 4 * m + 4 := by omega
  have hrange : 2 * m + 1 + 2 = 2 * m + 3 := by omega
  rw [hpow_idx, hpow_even, hrange] at hcoth
  have hodd_neg : (-Real.pi) ^ (-((2 * m + 1 : ℕ) : ℤ)) =
      -(Real.pi ^ (-((2 * m + 1 : ℕ) : ℤ))) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Odd.neg_pow ⟨m, rfl⟩, inv_neg]
  rw [hodd_neg, neg_mul, sub_neg_eq_add, ← two_mul] at hcoth
  have hmul : 1 / 2 * Real.pi ^ (2 * m + 1) *
        (2 * (Real.pi ^ (-((2 * m + 1 : ℕ) : ℤ)) *
          ∑' n : ℕ+, Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3))) =
      1 / 2 * Real.pi ^ (2 * m + 1) *
        (-(2 : ℝ) ^ (4 * m + 3) *
          ∑ k ∈ Finset.range (2 * m + 3),
            (-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) *
              (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
              (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ)) *
              Real.pi ^ (2 * m + 1 + 1 - k) * Real.pi ^ k) :=
    congr_arg ((1 / 2 : ℝ) * Real.pi ^ (2 * m + 1) * ·) hcoth
  have hlhs : 1 / 2 * Real.pi ^ (2 * m + 1) *
        (2 * (Real.pi ^ (-((2 * m + 1 : ℕ) : ℤ)) *
          ∑' n : ℕ+, Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3))) =
      ∑' n : ℕ+, Real.coth (Real.pi * (n : ℝ)) / (n : ℝ) ^ (4 * m + 3) := by
    rw [zpow_neg, zpow_natCast]
    have hpipow : Real.pi ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hpi.ne'
    field_simp [hpipow]
  rw [hlhs] at hmul
  rw [hmul, ← mul_assoc (1 / 2 * Real.pi ^ (2 * m + 1)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hpipow : Real.pi ^ (2 * m + 1) * (Real.pi ^ (2 * m + 1 + 1 - k) * Real.pi ^ k) =
      Real.pi ^ (4 * m + 3) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ 2 * m + 1 + 1), ← pow_add,
      show 2 * m + 1 + (2 * m + 1 + 1) = 4 * m + 3 by omega]
  have h2pow : (2 : ℝ) ^ (4 * m + 3) = 2 * (2 : ℝ) ^ (4 * m + 2) := by
    rw [show 4 * m + 3 = (4 * m + 2) + 1 by omega, pow_succ, mul_comm]
  rw [h2pow, pow_succ (-1 : ℝ) k]
  linear_combination -(((-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) *
    (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
    (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ)) * (2 : ℝ) ^ (4 * m + 2)) * hpipow)

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have hsum := sum_bernoulli 7
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  have hc : Nat.choose 7 0 = 1 ∧ Nat.choose 7 1 = 7 ∧ Nat.choose 7 2 = 21 ∧
      Nat.choose 7 4 = 35 ∧ Nat.choose 7 6 = 7 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc.1, hc.2.1, hc.2.2.1,
    hc.2.2.2.1, hc.2.2.2.2, bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_four_eq,
    h5, mul_zero, add_zero] at hsum
  norm_num at hsum
  linarith

/-- Non-degenerate asymmetric instantiation of `ramanujan_odd_zeta_identity` at
$\alpha = 2\pi$, $\beta = \pi / 2$, and $m = 1$: $\alpha \ne \beta$, and the $\zeta(3)$
modular-type difference evaluates explicitly to $\frac{37}{720}\pi^2 \ne 0$. -/
theorem ramanujan_odd_zeta_two_pi_half_pi_one :
    2 * Real.pi ≠ Real.pi / 2 ∧
      (2 * Real.pi) ^ (-1 : ℤ) *
          (1 / 2 * (riemannZeta 3).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-3 : ℤ) / (Real.exp (4 * Real.pi * (n : ℝ)) - 1)) -
        (-(Real.pi / 2)) ^ (-1 : ℤ) *
          (1 / 2 * (riemannZeta 3).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-3 : ℤ) / (Real.exp (Real.pi * (n : ℝ)) - 1)) =
        37 / 720 * Real.pi ^ 2 ∧
      (2 * Real.pi) ^ (-1 : ℤ) *
          (1 / 2 * (riemannZeta 3).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-3 : ℤ) / (Real.exp (4 * Real.pi * (n : ℝ)) - 1)) -
        (-(Real.pi / 2)) ^ (-1 : ℤ) *
          (1 / 2 * (riemannZeta 3).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-3 : ℤ) / (Real.exp (Real.pi * (n : ℝ)) - 1)) ≠ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : 2 * Real.pi ≠ Real.pi / 2 := by linarith
  have heq : (2 * Real.pi) ^ (-1 : ℤ) *
        (1 / 2 * (riemannZeta 3).re +
          ∑' n : ℕ+, (n : ℝ) ^ (-3 : ℤ) / (Real.exp (4 * Real.pi * (n : ℝ)) - 1)) -
      (-(Real.pi / 2)) ^ (-1 : ℤ) *
        (1 / 2 * (riemannZeta 3).re +
          ∑' n : ℕ+, (n : ℝ) ^ (-3 : ℤ) / (Real.exp (Real.pi * (n : ℝ)) - 1)) =
      37 / 720 * Real.pi ^ 2 := by
    have h := ramanujan_odd_zeta_identity (α := 2 * Real.pi) (β := Real.pi / 2)
      (by positivity) (by positivity) (by ring) (m := 1) Nat.one_pos
    have hrhs : (2 : ℝ) ^ (2 * 1) *
          ∑ k ∈ Finset.range (1 + 2),
            (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
              (bernoulli (2 * 1 + 2 - 2 * k) : ℝ) /
              (((2 * k)! : ℝ) * ((2 * 1 + 2 - 2 * k)! : ℝ)) *
              (2 * Real.pi) ^ (1 + 1 - k) * (Real.pi / 2) ^ k =
        37 / 720 * Real.pi ^ 2 := by
      norm_num [Finset.sum_range_succ, bernoulli_zero, bernoulli_two, bernoulli_four_eq,
        Nat.factorial]
      ring
    rw [hrhs] at h
    push_cast at h
    rw [show (2 : ℂ) * 1 + 1 = 3 by norm_num] at h
    have h4 : ∀ n : ℕ+, 2 * (2 * Real.pi) * (n : ℝ) = 4 * Real.pi * (n : ℝ) := fun n ↦ by ring
    have h1 : ∀ n : ℕ+, 2 * (Real.pi / 2) * (n : ℝ) = Real.pi * (n : ℝ) := fun n ↦ by ring
    simp_rw [h4, h1] at h
    exact h
  refine ⟨hne, heq, ?_⟩
  rw [heq]
  positivity

/-- Non-degenerate asymmetric instantiation of `ramanujan_odd_zeta_identity` at
$\alpha = 2\pi$, $\beta = \pi / 2$, and even parameter $m = 2$ (where the symmetric specialization
$\alpha = \beta = \pi$ collapses to $0 = 0$): $\alpha \ne \beta$, and the $\zeta(5)$ modular-type
difference evaluates explicitly to $-\frac{1}{144}\pi^3 \ne 0$. -/
theorem ramanujan_odd_zeta_two_pi_half_pi_two :
    2 * Real.pi ≠ Real.pi / 2 ∧
      (2 * Real.pi) ^ (-2 : ℤ) *
          (1 / 2 * (riemannZeta 5).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-5 : ℤ) / (Real.exp (4 * Real.pi * (n : ℝ)) - 1)) -
        (-(Real.pi / 2)) ^ (-2 : ℤ) *
          (1 / 2 * (riemannZeta 5).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-5 : ℤ) / (Real.exp (Real.pi * (n : ℝ)) - 1)) =
        -1 / 144 * Real.pi ^ 3 ∧
      (2 * Real.pi) ^ (-2 : ℤ) *
          (1 / 2 * (riemannZeta 5).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-5 : ℤ) / (Real.exp (4 * Real.pi * (n : ℝ)) - 1)) -
        (-(Real.pi / 2)) ^ (-2 : ℤ) *
          (1 / 2 * (riemannZeta 5).re +
            ∑' n : ℕ+, (n : ℝ) ^ (-5 : ℤ) / (Real.exp (Real.pi * (n : ℝ)) - 1)) ≠ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : 2 * Real.pi ≠ Real.pi / 2 := by linarith
  have heq : (2 * Real.pi) ^ (-2 : ℤ) *
        (1 / 2 * (riemannZeta 5).re +
          ∑' n : ℕ+, (n : ℝ) ^ (-5 : ℤ) / (Real.exp (4 * Real.pi * (n : ℝ)) - 1)) -
      (-(Real.pi / 2)) ^ (-2 : ℤ) *
        (1 / 2 * (riemannZeta 5).re +
          ∑' n : ℕ+, (n : ℝ) ^ (-5 : ℤ) / (Real.exp (Real.pi * (n : ℝ)) - 1)) =
      -1 / 144 * Real.pi ^ 3 := by
    have h := ramanujan_odd_zeta_identity (α := 2 * Real.pi) (β := Real.pi / 2)
      (by positivity) (by positivity) (by ring) (m := 2) (by decide)
    have hrhs : (2 : ℝ) ^ (2 * 2) *
          ∑ k ∈ Finset.range (2 + 2),
            (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
              (bernoulli (2 * 2 + 2 - 2 * k) : ℝ) /
              (((2 * k)! : ℝ) * ((2 * 2 + 2 - 2 * k)! : ℝ)) *
              (2 * Real.pi) ^ (2 + 1 - k) * (Real.pi / 2) ^ k =
        -1 / 144 * Real.pi ^ 3 := by
      norm_num [Finset.sum_range_succ, bernoulli_zero, bernoulli_two, bernoulli_four_eq,
        bernoulli_six_eq, Nat.factorial]
      ring
    rw [hrhs] at h
    push_cast at h
    rw [show (2 : ℂ) * 2 + 1 = 5 by norm_num] at h
    have h4 : ∀ n : ℕ+, 2 * (2 * Real.pi) * (n : ℝ) = 4 * Real.pi * (n : ℝ) := fun n ↦ by ring
    have h1 : ∀ n : ℕ+, 2 * (Real.pi / 2) * (n : ℝ) = Real.pi * (n : ℝ) := fun n ↦ by ring
    simp_rw [h4, h1] at h
    exact h
  refine ⟨hne, heq, ?_⟩
  rw [heq]
  have hpi3 : 0 < Real.pi ^ 3 := by positivity
  linarith

end Papers.arxiv_2104_13223
