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

/-!
# Even-Index Bernoulli Convolution and Folded Even-Zeta Identities

This module formalizes Eqs. ``, ``, and `` in Section 3
(lines 293–309) of Sarth Chavan, *An elementary proof of Ramanujan's identity for odd zeta values*
(`arXiv:2104.13223v4`, `2021-04-26`, `main.tex`), establishing:
1. the symmetry folding of the even-index Bernoulli convolution
   $$\sum_{k=0}^{2m} \frac{(-1)^{k-1} B_{2k} B_{4m-2k}}{(2k)!(4m-2k)!} =
     -\frac{2 B_{4m}}{(4m)!} + \frac{(-1)^{m-1} B_{2m}^2}{(2m)!^2} +
     2 \sum_{k=1}^{m-1} \frac{(-1)^{k-1} B_{2k} B_{4m-2k}}{(2k)!(4m-2k)!}$$
   for all $m \ge 1$ (`` repaired), together with general and $m = 1$ disproofs of
   the printed boundary coefficient $-\frac{B_{4m}}{(4m)!}$;
2. the Euler-formula substitution into the folded even-zeta sum (`` repaired) and
   corresponding disproofs of the printed boundary term;
3. the exact folded even-zeta to Bernoulli-convolution identity `` (and its $m + 1$
   shifted form), where the two omitted factors of $2$ cancel.

## Main declarations

* `Papers.arxiv_2104_13223.bernoulli_even_conv_repaired_rfreq`,
  `Papers.arxiv_2104_13223.bernoulli_even_conv_ne_printed_rfreq`,
  `Papers.arxiv_2104_13223.bernoulli_even_conv_ne_printed_rfreq_one`: repaired symmetry folding
  of the even-index Bernoulli convolution (``) and disproofs of the printed
  $-\frac{B_{4m}}{(4m)!}$ boundary coefficient for all $m \ge 1$ and explicitly at $m = 1$.
* `Papers.arxiv_2104_13223.folded_even_zeta_repaired_berno2`,
  `Papers.arxiv_2104_13223.folded_even_zeta_ne_printed_berno2`,
  `Papers.arxiv_2104_13223.folded_even_zeta_ne_printed_berno2_one`: repaired Euler-formula
  substitution (``) and disproofs of the printed boundary term for all $m \ge 1$ and
  explicitly at $m = 1$.
* `Papers.arxiv_2104_13223.folded_even_zeta_eq_bernoulli_conv`,
  `Papers.arxiv_2104_13223.folded_even_zeta_succ_eq_bernoulli_conv`: exact folded even-zeta to
  Bernoulli-convolution identities (`` and its $m \mapsto m + 1$ shift).

## Source correspondence

* `main.tex`, Section 3, lines 293–309 (Eqs. ``,
  ``, ``):
  `Papers.arxiv_2104_13223.bernoulli_even_conv_repaired_rfreq`,
  `Papers.arxiv_2104_13223.bernoulli_even_conv_ne_printed_rfreq`,
  `Papers.arxiv_2104_13223.bernoulli_even_conv_ne_printed_rfreq_one`,
  `Papers.arxiv_2104_13223.folded_even_zeta_repaired_berno2`,
  `Papers.arxiv_2104_13223.folded_even_zeta_ne_printed_berno2`,
  `Papers.arxiv_2104_13223.folded_even_zeta_ne_printed_berno2_one`,
  `Papers.arxiv_2104_13223.folded_even_zeta_eq_bernoulli_conv`,
  `Papers.arxiv_2104_13223.folded_even_zeta_succ_eq_bernoulli_conv`.

## Formalization Notes

* In `arXiv:2104.13223v4` (`2021-04-26`, `main.tex`), Section 3,
  Eqs. `` (lines 304–306) and `` (line 308) both write
  $-\frac{B_{4m}}{(4m)!}$ for the boundary term where the true coefficient is
  $-\frac{2 B_{4m}}{(4m)!}$: in Eq. ``,
  $\zeta(4m) = (2\pi)^{4m} \frac{-B_{4m}}{2 (4m)!} = 2^{4m-2}\pi^{4m}
  \bigl(-\frac{2 B_{4m}}{(4m)!}\bigr)$, and in Eq. ``, the two equal endpoint
  summands $k = 0$ and $k = 2m$ each contribute $-\frac{B_{4m}}{(4m)!}$. Because $B_{4m} \ne 0$ for
  all $m \ge 1$, the printed versions of Eqs. `` and `` fail for every
  $m \ge 1$ (`Papers.arxiv_2104_13223.folded_even_zeta_ne_printed_berno2`,
  `Papers.arxiv_2104_13223.bernoulli_even_conv_ne_printed_rfreq`; at $m = 1$, $\frac{7}{720} \ne
  \frac{1}{120}$ and $\frac{7\pi^4}{180} \ne \frac{\pi^4}{30}$ in
  `Papers.arxiv_2104_13223.bernoulli_even_conv_ne_printed_rfreq_one` and
  `Papers.arxiv_2104_13223.folded_even_zeta_ne_printed_berno2_one`). Since the same missing
  factor of $2$ appears on the intermediate right-hand side of both displays, the two
  discrepancies cancel when combining them, so Eq. ``
  (`Papers.arxiv_2104_13223.folded_even_zeta_eq_bernoulli_conv`) holds verbatim as stated.
-/

public section

namespace Papers.arxiv_2104_13223

open scoped Nat

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

/-- Repaired symmetry folding of the even-index Bernoulli convolution for $m \ge 1$: splitting
$k \in \{0, \dots, 2m\}$ into the two endpoints $\{0, 2m\}$ (summing to $-\frac{2 B_{4m}}{(4m)!}$),
the midpoint $k = m$, and the reflected pairs $\{k, 2m - k\}$ ($1 \le k \le m - 1$) yields
$$\sum_{k=0}^{2m} \frac{(-1)^{k-1} B_{2k} B_{4m-2k}}{(2k)!(4m-2k)!} =
  -\frac{2 B_{4m}}{(4m)!} + \frac{(-1)^{m-1} B_{2m}^2}{(2m)!^2} +
  2 \sum_{k=1}^{m-1} \frac{(-1)^{k-1} B_{2k} B_{4m-2k}}{(2k)!(4m-2k)!}.$$ -/
theorem bernoulli_even_conv_repaired_rfreq {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
        (bernoulli (4 * m - 2 * k) : ℝ) /
        (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) =
      -2 * (bernoulli (4 * m) : ℝ) / ((4 * m)! : ℝ) +
        (-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) /
          (((2 * m)! : ℝ) * ((2 * m)! : ℝ)) +
        2 * ∑ k ∈ Finset.Icc 1 (m - 1),
          (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ)) := by
  let F : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) * (bernoulli (4 * m - 2 * k) : ℝ) /
      (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))
  have hsymm : ∀ k : ℕ, k ≤ 2 * m → F (2 * m - k) = F k := fun k hk ↦ by
    dsimp only [F]
    have h1 : 2 * (2 * m - k) = 4 * m - 2 * k := by omega
    have h2 : 4 * m - 2 * (2 * m - k) = 2 * k := by omega
    have hsign : (-1 : ℝ) ^ (((2 * m - k : ℕ) : ℤ) - 1) = (-1 : ℝ) ^ ((k : ℤ) - 1) := by
      have hexp : (((2 * m - k : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 2 * ((m : ℤ) - (k : ℤ)) := by
        rw [Nat.cast_sub hk]
        push_cast
        ring
      rw [hexp, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
      norm_num
    rw [h2, h1, hsign]
    ring
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  change (∑ k ∈ Finset.range (2 * (d + 1) + 1), F k) = _
  rw [show 2 * (d + 1) + 1 = (2 * d + 2) + 1 by ring, Finset.sum_range_succ,
    show 2 * d + 2 = (2 * d + 1) + 1 by ring, Finset.sum_range_succ',
    show 2 * d + 1 = (d + 1) + d by ring, Finset.sum_range_add, Finset.sum_range_succ,
    ← Finset.sum_range_reflect (fun i ↦ F (d + 1 + i + 1)) d]
  have hF0 : F 0 = -(bernoulli (4 * (d + 1)) : ℝ) / ((4 * (d + 1))! : ℝ) := by
    dsimp only [F]
    norm_num [bernoulli_zero]
  have hFtop : F (d + 1 + d + 1) = F 0 := by
    have h := hsymm 0 (by omega)
    simpa [show 2 * (d + 1) = d + 1 + d + 1 by ring] using h
  have hFmid : F (d + 1) =
      (-1 : ℝ) ^ d * (bernoulli (2 * (d + 1)) : ℝ) * (bernoulli (2 * (d + 1)) : ℝ) /
        (((2 * (d + 1))! : ℝ) * ((2 * (d + 1))! : ℝ)) := by
    dsimp only [F]
    rw [show 4 * (d + 1) - 2 * (d + 1) = 2 * (d + 1) by omega]
    have hpow : (-1 : ℝ) ^ (((d + 1 : ℕ) : ℤ) - 1) = (-1 : ℝ) ^ d := by
      push_cast
      rw [add_sub_cancel_right, zpow_natCast]
    rw [hpow]
  have hrefl : (∑ j ∈ Finset.range d, F (d + 1 + (d - 1 - j) + 1)) =
      ∑ j ∈ Finset.range d, F (j + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx : d + 1 + (d - 1 - j) + 1 = 2 * (d + 1) - (j + 1) := by omega
    rw [hidx, hsymm (j + 1) (by omega)]
  have hIcc : (∑ k ∈ Finset.Icc 1 d,
      (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
        (bernoulli (4 * (d + 1) - 2 * k) : ℝ) /
        (((2 * k)! : ℝ) * ((4 * (d + 1) - 2 * k)! : ℝ))) =
      ∑ j ∈ Finset.range d, F (j + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [F]
    rw [Nat.add_comm 1 j, Nat.add_sub_cancel]
    have hpow : (-1 : ℝ) ^ j = (-1 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 1) := by
      push_cast
      rw [add_sub_cancel_right, zpow_natCast]
    rw [hpow]
  rw [Nat.add_sub_cancel, hFtop, hF0, hFmid, hrefl, hIcc]
  ring

/-- For every integer $m \ge 1$, the printed boundary term $-\frac{B_{4m}}{(4m)!}$ (instead of
$-\frac{2 B_{4m}}{(4m)!}$) makes the Bernoulli folding identity false because $B_{4m} \ne 0$. -/
theorem bernoulli_even_conv_ne_printed_rfreq {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
        (bernoulli (4 * m - 2 * k) : ℝ) /
        (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) ≠
      -(bernoulli (4 * m) : ℝ) / ((4 * m)! : ℝ) +
        (-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) /
          (((2 * m)! : ℝ) * ((2 * m)! : ℝ)) +
        2 * ∑ k ∈ Finset.Icc 1 (m - 1),
          (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ)) := by
  rw [bernoulli_even_conv_repaired_rfreq hm]
  intro heq
  rw [mul_div_assoc, neg_div] at heq
  have hdiv : (bernoulli (4 * m) : ℝ) / ((4 * m)! : ℝ) = 0 := by linarith
  have hfac : ((4 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb_real : (bernoulli (4 * m) : ℝ) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hfac
  have hb_rat : bernoulli (4 * m) = 0 := Rat.cast_eq_zero.mp hb_real
  exact bernoulli_two_mul_ne_zero (m := 2 * m) (by omega)
    (by simpa [show 2 * (2 * m) = 4 * m by ring] using hb_rat)

/-- Concrete $m = 1$ evaluation of the Bernoulli convolution vs. the printed boundary formula:
the left-hand side equals $\frac{7}{720}$, the printed right-hand side equals $\frac{1}{120}$, and
$\frac{7}{720} \ne \frac{1}{120}$. -/
theorem bernoulli_even_conv_ne_printed_rfreq_one :
    (∑ k ∈ Finset.range 3,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
        (bernoulli (4 - 2 * k) : ℝ) /
        (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ))) = (7 : ℝ) / 720 ∧
    (-(bernoulli 4 : ℝ) / ((4)! : ℝ) +
      (-1 : ℝ) ^ 0 * (bernoulli 2 : ℝ) * (bernoulli 2 : ℝ) /
        (((2)! : ℝ) * ((2)! : ℝ)) +
      2 * ∑ k ∈ Finset.Icc 1 0,
        (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
          (bernoulli (4 - 2 * k) : ℝ) /
          (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ))) = (1 : ℝ) / 120 ∧
    (∑ k ∈ Finset.range 3,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
        (bernoulli (4 - 2 * k) : ℝ) /
        (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ))) ≠
    (-(bernoulli 4 : ℝ) / ((4)! : ℝ) +
      (-1 : ℝ) ^ 0 * (bernoulli 2 : ℝ) * (bernoulli 2 : ℝ) /
        (((2)! : ℝ) * ((2)! : ℝ)) +
      2 * ∑ k ∈ Finset.Icc 1 0,
        (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
          (bernoulli (4 - 2 * k) : ℝ) /
          (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ))) := by
  have hlhs : (∑ k ∈ Finset.range 3,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
        (bernoulli (4 - 2 * k) : ℝ) /
        (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ))) = (7 : ℝ) / 720 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [bernoulli_zero, bernoulli_two, bernoulli_four, Nat.factorial]
  have hrhs : (-(bernoulli 4 : ℝ) / ((4)! : ℝ) +
      (-1 : ℝ) ^ 0 * (bernoulli 2 : ℝ) * (bernoulli 2 : ℝ) /
        (((2)! : ℝ) * ((2)! : ℝ)) +
      2 * ∑ k ∈ Finset.Icc 1 0,
        (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
          (bernoulli (4 - 2 * k) : ℝ) /
          (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ))) = (1 : ℝ) / 120 := by
    simp only [Finset.Icc_eq_empty (by decide : ¬(1 ≤ 0)), Finset.sum_empty, mul_zero, add_zero]
    norm_num [bernoulli_two, bernoulli_four, Nat.factorial]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Repaired Euler-formula substitution into the folded even-zeta sum for $m \ge 1$:
$$\Re\,\zeta(4m) + (-1)^{m-1} (\Re\,\zeta(2m))^2 +
  2 \sum_{k=1}^{m-1} (-1)^{k-1} \Re\,\zeta(4m-2k)\,\Re\,\zeta(2k)$$
equals
$$2^{4m-2}\pi^{4m}\left(-\frac{2 B_{4m}}{(4m)!} + \frac{(-1)^{m-1} B_{2m}^2}{(2m)!^2} +
  2 \sum_{k=1}^{m-1} \frac{(-1)^{k-1} B_{2k} B_{4m-2k}}{(2k)!(4m-2k)!}\right).$$ -/
theorem folded_even_zeta_repaired_berno2 {m : ℕ} (hm : 1 ≤ m) :
    (riemannZeta (4 * m)).re +
      (-1 : ℝ) ^ (m - 1) * (riemannZeta (2 * m)).re * (riemannZeta (2 * m)).re +
      2 * (∑ k ∈ Finset.Icc 1 (m - 1),
        (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 * m - 2 * k)).re *
          (riemannZeta (2 * k)).re) =
      (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
        (-2 * (bernoulli (4 * m) : ℝ) / ((4 * m)! : ℝ) +
          (-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) /
            (((2 * m)! : ℝ) * ((2 * m)! : ℝ)) +
          2 * ∑ k ∈ Finset.Icc 1 (m - 1),
            (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
              (bernoulli (4 * m - 2 * k) : ℝ) /
              (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) := by
  have hpow2 : (2 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (4 * m - 2) * 4 := by
    conv_lhs => rw [show 4 * m = (4 * m - 2) + 2 by omega, pow_add]
    norm_num
  have ht1 : (riemannZeta (4 * m)).re =
      (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
        (-2 * (bernoulli (4 * m) : ℝ) / ((4 * m)! : ℝ)) := by
    have hz := riemannZeta_two_mul_re (m := 2 * m) (by omega)
    have hc : (4 : ℂ) * (m : ℂ) = 2 * ((2 * m : ℕ) : ℂ) := by push_cast; ring
    have hsign : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
      rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hc, hz, show 2 * (2 * m) = 4 * m by ring, mul_pow, hpow2, hsign]
    ring
  have ht2 : (-1 : ℝ) ^ (m - 1) * (riemannZeta (2 * m)).re * (riemannZeta (2 * m)).re =
      (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
        ((-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) /
          (((2 * m)! : ℝ) * ((2 * m)! : ℝ))) := by
    rw [riemannZeta_two_mul_re hm]
    have hsign : (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hpi_sq : (2 * Real.pi) ^ (2 * m) * (2 * Real.pi) ^ (2 * m) =
        (2 : ℝ) ^ (4 * m - 2) * 4 * Real.pi ^ (4 * m) := by
      rw [← pow_add, show 2 * m + 2 * m = 4 * m by ring, mul_pow, hpow2]
    calc (-1 : ℝ) ^ (m - 1) *
          ((2 * Real.pi) ^ (2 * m) *
            ((-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) / (2 * ((2 * m)! : ℝ)))) *
          ((2 * Real.pi) ^ (2 * m) *
            ((-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) / (2 * ((2 * m)! : ℝ))))
      _ = ((2 * Real.pi) ^ (2 * m) * (2 * Real.pi) ^ (2 * m)) *
            ((-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m - 1)) * (-1 : ℝ) ^ (m - 1) *
            (bernoulli (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) /
            (4 * (((2 * m)! : ℝ) * ((2 * m)! : ℝ))) := by ring
      _ = (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
            ((-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) /
              (((2 * m)! : ℝ) * ((2 * m)! : ℝ))) := by rw [hpi_sq, hsign]; ring
  have ht3 : 2 * (∑ k ∈ Finset.Icc 1 (m - 1),
      (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 * m - 2 * k)).re * (riemannZeta (2 * k)).re) =
      (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
        (2 * ∑ k ∈ Finset.Icc 1 (m - 1),
          (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) * (bernoulli (4 * m - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) := by
    rw [show (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
      (2 * ∑ k ∈ Finset.Icc 1 (m - 1),
        (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) * (bernoulli (4 * m - 2 * k) : ℝ) /
          (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) =
      2 * ∑ k ∈ Finset.Icc 1 (m - 1),
        (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
          ((-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) * (bernoulli (4 * m - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) by
      rw [← Finset.mul_sum]; ring]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hc : (4 : ℂ) * (m : ℂ) - 2 * (k : ℂ) = 2 * ((2 * m - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hc, riemannZeta_two_mul_re (m := 2 * m - k) (by omega), riemannZeta_two_mul_re hk.1]
    have h2mk : 2 * (2 * m - k) = 4 * m - 2 * k := by omega
    rw [h2mk]
    have hsign_sq : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hsign_symm : (-1 : ℝ) ^ (2 * m - k - 1) = (-1 : ℝ) ^ (k - 1) := by
      have hprod : (-1 : ℝ) ^ (2 * m - k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
        rw [← pow_add, show 2 * m - k - 1 + (k - 1) = 2 * (m - 1) by omega, pow_mul]
        norm_num
      linear_combination hprod * (-1 : ℝ) ^ (k - 1) - (-1 : ℝ) ^ (2 * m - k - 1) * hsign_sq
    have hpi_prod : (2 * Real.pi) ^ (4 * m - 2 * k) * (2 * Real.pi) ^ (2 * k) =
        (2 : ℝ) ^ (4 * m - 2) * 4 * Real.pi ^ (4 * m) := by
      rw [← pow_add, show 4 * m - 2 * k + 2 * k = 4 * m by omega, mul_pow, hpow2]
    calc (-1 : ℝ) ^ (k - 1) *
          ((2 * Real.pi) ^ (4 * m - 2 * k) *
            ((-1 : ℝ) ^ (2 * m - k - 1) * (bernoulli (4 * m - 2 * k) : ℝ) /
              (2 * ((4 * m - 2 * k)! : ℝ)))) *
          ((2 * Real.pi) ^ (2 * k) *
            ((-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) / (2 * ((2 * k)! : ℝ))))
      _ = ((2 * Real.pi) ^ (4 * m - 2 * k) * (2 * Real.pi) ^ (2 * k)) *
            ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1)) * (-1 : ℝ) ^ (2 * m - k - 1) *
            (bernoulli (2 * k) : ℝ) * (bernoulli (4 * m - 2 * k) : ℝ) /
            (4 * (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) := by ring
      _ = (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
            ((-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) * (bernoulli (4 * m - 2 * k) : ℝ) /
              (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) := by
            rw [hpi_prod, hsign_sq, hsign_symm]; ring
  rw [ht1, ht2, ht3]
  ring

/-- For every integer $m \ge 1$, the printed right-hand side of the Euler-substituted folded zeta
identity (with $-\frac{B_{4m}}{(4m)!}$ instead of $-\frac{2 B_{4m}}{(4m)!}$) disagrees with the
left-hand side. -/
theorem folded_even_zeta_ne_printed_berno2 {m : ℕ} (hm : 1 ≤ m) :
    (riemannZeta (4 * m)).re +
      (-1 : ℝ) ^ (m - 1) * (riemannZeta (2 * m)).re * (riemannZeta (2 * m)).re +
      2 * (∑ k ∈ Finset.Icc 1 (m - 1),
        (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 * m - 2 * k)).re *
          (riemannZeta (2 * k)).re) ≠
      (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
        (-(bernoulli (4 * m) : ℝ) / ((4 * m)! : ℝ) +
          (-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) /
            (((2 * m)! : ℝ) * ((2 * m)! : ℝ)) +
          2 * ∑ k ∈ Finset.Icc 1 (m - 1),
            (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
              (bernoulli (4 * m - 2 * k) : ℝ) /
              (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ))) := by
  rw [folded_even_zeta_repaired_berno2 hm]
  intro heq
  have hpre_ne : (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) ≠ 0 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  have hinner := mul_left_cancel₀ hpre_ne heq
  rw [mul_div_assoc, neg_div] at hinner
  have hdiv : (bernoulli (4 * m) : ℝ) / ((4 * m)! : ℝ) = 0 := by linarith
  have hfac : ((4 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb_real : (bernoulli (4 * m) : ℝ) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hfac
  have hb_rat : bernoulli (4 * m) = 0 := Rat.cast_eq_zero.mp hb_real
  exact bernoulli_two_mul_ne_zero (m := 2 * m) (by omega)
    (by simpa [show 2 * (2 * m) = 4 * m by ring] using hb_rat)

/-- Concrete $m = 1$ evaluation of the folded even-zeta sum vs. the printed Euler-substituted
formula: the left-hand side equals $\frac{7\pi^4}{180}$, the printed right-hand side equals
$\frac{\pi^4}{30}$, and $\frac{7\pi^4}{180} \ne \frac{\pi^4}{30}$. -/
theorem folded_even_zeta_ne_printed_berno2_one :
    ((riemannZeta 4).re + (-1 : ℝ) ^ 0 * (riemannZeta 2).re * (riemannZeta 2).re +
      2 * ∑ k ∈ Finset.Icc (1 : ℕ) 0,
        (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 - 2 * k)).re * (riemannZeta (2 * k)).re) =
      7 * Real.pi ^ 4 / 180 ∧
    ((2 : ℝ) ^ 2 * Real.pi ^ 4 *
      (-(bernoulli 4 : ℝ) / ((4)! : ℝ) +
        (-1 : ℝ) ^ 0 * (bernoulli 2 : ℝ) * (bernoulli 2 : ℝ) /
          (((2)! : ℝ) * ((2)! : ℝ)) +
        2 * ∑ k ∈ Finset.Icc 1 0,
          (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ)))) =
      Real.pi ^ 4 / 30 ∧
    ((riemannZeta 4).re + (-1 : ℝ) ^ 0 * (riemannZeta 2).re * (riemannZeta 2).re +
      2 * ∑ k ∈ Finset.Icc (1 : ℕ) 0,
        (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 - 2 * k)).re * (riemannZeta (2 * k)).re) ≠
    ((2 : ℝ) ^ 2 * Real.pi ^ 4 *
      (-(bernoulli 4 : ℝ) / ((4)! : ℝ) +
        (-1 : ℝ) ^ 0 * (bernoulli 2 : ℝ) * (bernoulli 2 : ℝ) /
          (((2)! : ℝ) * ((2)! : ℝ)) +
        2 * ∑ k ∈ Finset.Icc 1 0,
          (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ)))) := by
  have hz2 : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two, show ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) by
      push_cast; rfl, Complex.ofReal_re]
  have hz4 : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
    rw [riemannZeta_four, show ((Real.pi : ℂ) ^ 4 / 90) = (((Real.pi ^ 4 / 90 : ℝ) : ℂ)) by
      push_cast; rfl, Complex.ofReal_re]
  have hlhs : ((riemannZeta 4).re + (-1 : ℝ) ^ 0 * (riemannZeta 2).re * (riemannZeta 2).re +
      2 * ∑ k ∈ Finset.Icc (1 : ℕ) 0,
        (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 - 2 * k)).re * (riemannZeta (2 * k)).re) =
      7 * Real.pi ^ 4 / 180 := by
    simp only [Finset.Icc_eq_empty (by decide : ¬((1 : ℕ) ≤ 0)), Finset.sum_empty, mul_zero,
      add_zero, hz2, hz4]
    ring
  have hrhs : ((2 : ℝ) ^ 2 * Real.pi ^ 4 *
      (-(bernoulli 4 : ℝ) / ((4)! : ℝ) +
        (-1 : ℝ) ^ 0 * (bernoulli 2 : ℝ) * (bernoulli 2 : ℝ) /
          (((2)! : ℝ) * ((2)! : ℝ)) +
        2 * ∑ k ∈ Finset.Icc 1 0,
          (-1 : ℝ) ^ (k - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 - 2 * k)! : ℝ)))) =
      Real.pi ^ 4 / 30 := by
    rw [bernoulli_even_conv_ne_printed_rfreq_one.2.1]
    ring
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  have hpi4_pos : 0 < Real.pi ^ 4 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  linarith

/-- Exact folded even-zeta to Bernoulli-convolution identity for $m \ge 1$:
$$\Re\,\zeta(4m) + (-1)^{m-1} (\Re\,\zeta(2m))^2 +
  2 \sum_{k=1}^{m-1} (-1)^{k-1} \Re\,\zeta(4m-2k)\,\Re\,\zeta(2k) =
  2^{4m-2}\pi^{4m} \sum_{k=0}^{2m} \frac{(-1)^{k-1} B_{2k} B_{4m-2k}}{(2k)!(4m-2k)!}.$$ -/
theorem folded_even_zeta_eq_bernoulli_conv {m : ℕ} (hm : 1 ≤ m) :
    (riemannZeta (4 * m)).re +
      (-1 : ℝ) ^ (m - 1) * (riemannZeta (2 * m)).re * (riemannZeta (2 * m)).re +
      2 * (∑ k ∈ Finset.Icc 1 (m - 1),
        (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 * m - 2 * k)).re *
          (riemannZeta (2 * k)).re) =
      (2 : ℝ) ^ (4 * m - 2) * Real.pi ^ (4 * m) *
        ∑ k ∈ Finset.range (2 * m + 1),
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m - 2 * k)! : ℝ)) := by
  rw [folded_even_zeta_repaired_berno2 hm, bernoulli_even_conv_repaired_rfreq hm]

/-- Shifted folded even-zeta to Bernoulli-convolution identity for all $m \in \mathbb{N}$:
$$\Re\,\zeta(4m+4) + (-1)^m (\Re\,\zeta(2m+2))^2 +
  2 \sum_{k=1}^m (-1)^{k-1} \Re\,\zeta(4m+4-2k)\,\Re\,\zeta(2k) =
  2^{4m+2}\pi^{4m+4} \sum_{k=0}^{2m+2} \frac{(-1)^{k-1} B_{2k} B_{4m+4-2k}}{(2k)!(4m+4-2k)!}.$$ -/
theorem folded_even_zeta_succ_eq_bernoulli_conv (m : ℕ) :
    (riemannZeta (4 * m + 4)).re +
      (-1 : ℝ) ^ m * (riemannZeta (2 * m + 2)).re * (riemannZeta (2 * m + 2)).re +
      2 * (∑ k ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ (k - 1) * (riemannZeta (4 * m + 4 - 2 * k)).re *
          (riemannZeta (2 * k)).re) =
      (2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4) *
        ∑ k ∈ Finset.range (2 * m + 3),
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℝ) *
            (bernoulli (4 * m + 4 - 2 * k) : ℝ) /
            (((2 * k)! : ℝ) * ((4 * m + 4 - 2 * k)! : ℝ)) := by
  have h := folded_even_zeta_eq_bernoulli_conv (m := m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel, show 2 * (m + 1) + 1 = 2 * m + 3 by ring,
    show 4 * (m + 1) = 4 * m + 4 by ring] at h
  rw [show 4 * m + 4 - 2 = 4 * m + 2 by omega] at h
  have hc1 : (4 : ℂ) * ((m + 1 : ℕ) : ℂ) = 4 * (m : ℂ) + 4 := by push_cast; ring
  have hc2 : (2 : ℂ) * ((m + 1 : ℕ) : ℂ) = 2 * (m : ℂ) + 2 := by push_cast; ring
  have hc3 : ∀ k : ℕ, (4 : ℂ) * ((m + 1 : ℕ) : ℂ) - 2 * (k : ℂ) =
      4 * (m : ℂ) + 4 - 2 * (k : ℂ) := fun k ↦ by push_cast; ring
  simpa only [hc1, hc2, hc3] using h

end Papers.arxiv_2104_13223
