module

public import PaperLib.Combinatorics.Enumerative.RStirlingFirst
public import Papers.arxiv_2103_15291.Defs
public import Papers.arxiv_2103_15291.HarmonicBell

import Papers.arxiv_2103_15291.StirlingIdentities

/-!
# Shifted Poly-Cauchy Transforms, Harmonic-Bell Corollaries, and Annihilation Formulas

This module formalizes the shifted poly-Cauchy and cycle-index Bell corollaries of Section 6,
the negative-index poly-Cauchy annihilation formulas and explicit low-order recurrences of
Section 7, and the associated statement-discrepancy counterexamples and joint non-vacuity
witnesses from Takao Komatsu, *Recurrence relations of poly-Cauchy numbers by the $r$-Stirling
transform* (`main.tex`, `arXiv:2103.15291v2`).

Specifically, we establish:
1. **Section 2 specialization separation**: concrete separation at $(n, m) = (3, 1)$ contrasting
   $\genfrac{\{}{\}}{0pt}{}{3}{1} = 1$ with $\genfrac{[}{]}{0pt}{}{3}{1}_0 =
   \genfrac{[}{]}{0pt}{}{3}{1}_1 = 2$.
2. **Shifted poly-Cauchy identities and multidimensional unit-cube integrals**: expressions for
   the $r$-Stirling transforms of $c_j^{(k)}$ and $\widehat{c}_j^{(k)}$ in terms of the shifted
   poly-Cauchy numbers $c_{r, n - r + 1}^{(k)}$ and $(-1)^{n - r} \widehat{c}_{r, n - r + 1}^{(k)}$
   and as $k$-fold Lebesgue integrals over $[0, 1]^k$.
3. **Cycle-index Bell and generalized harmonic formulas**: closed expressions for
   $\sum_{j = r - 1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r \widehat{c}_j^{(k)}$,
   $\sum_{j = r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)}(-1)$, and
   $\sum_{j = r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(-1)$ for $k \ge 1$ in
   terms of $\Omega_{k - 1}$ evaluated at higher-order harmonic numbers $H_{N, m}$.
4. **Negative-index annihilation formulas and low-order recurrences**: vanishing of the
   $r$-Stirling and monotone-tuple weighted sums of $c_{n - l}^{(-k)}$ ($n \ge k + 2$, length
   $k + 1$) and $\widehat{c}_{n - l}^{(-k)}$ ($n \ge k + 1$, length $k + 2$), explicit polynomial
   recurrences at small $k$, sharpness at $n = k + 1$ for the first kind, counterexamples to the
   truncated upper limit $k$ for the second kind, and a joint non-vacuity witness at
   $(n, r, k) = (5, 3, 2)$.

## Main declarations

- `stirlingSecond_three_one_ne_rStirlingFirst_zero_one`: separation witness for the $r = 0, 1$
  Stirling specialization displays in Section 2.
- `sum_rStirlingSecond_mul_polyCauchyFirst_eq_shifted`,
  `sum_rStirlingSecond_mul_polyCauchySecond_eq_shifted`,
  `sum_rStirlingSecond_mul_polyCauchySecond_printed_counterexample`,
  `sum_rStirlingSecond_mul_polyCauchyFirst_eq_integral_unitCube`,
  `sum_rStirlingSecond_mul_polyCauchySecond_eq_integral_unitCube`: shifted poly-Cauchy identities
  and $k$-fold unit-cube Lebesgue integral bridges for the $r$-Stirling transform.
- `sum_rStirlingSecond_succ_mul_polyCauchySecond_eq_cycleBellPoly`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_eq_cycleBellPoly`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_printed_counterexample`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_eq_cycleBellPoly`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_printed_counterexample`: cycle-index Bell
  and generalized harmonic number identities for $r$-Stirling transforms at $k \ge 1$, with
  concrete counterexamples to the printed sign and index range.
- `sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero`,
  `sum_monotone_prod_mul_polyCauchyFirst_neg_eq_zero`,
  `polyCauchyFirst_neg_one_recurrence`, `polyCauchyFirst_neg_two_recurrence`,
  `polyCauchyFirst_neg_three_recurrence`,
  `sum_rStirlingSecond_mul_polyCauchyFirst_neg_one_two_ne_zero`: first-kind negative-index
  annihilation formulas, explicit recurrences for $k = 1, 2, 3$, and sharpness of $n \ge k + 2$.
- `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le`,
  `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero`,
  `sum_monotone_prod_eq_rStirlingSecond_succ`,
  `sum_monotone_prod_mul_polyCauchySecond_neg_eq_zero_of_le`,
  `sum_monotone_prod_mul_polyCauchySecond_neg_eq_zero`,
  `polyCauchySecond_zero_recurrence`, `polyCauchySecond_neg_one_recurrence`,
  `polyCauchySecond_neg_two_recurrence`,
  `sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_one`,
  `sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_zero`: second-kind
  negative-index annihilation formulas, monotone-product equivalences, explicit recurrences for
  $k = 0, 1, 2$, and counterexamples to the truncated upper limit $k$.
- `polyCauchy_annihilation_and_shifted_witness`: joint non-degenerate evaluation witness at
  $(n, r, k) = (5, 3, 2)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2103.15291v2`):

- Section 2 (lines 203–209): `stirlingSecond_three_one_ne_rStirlingFirst_zero_one` (contrasting
  with `Nat.rStirlingSecond_zero_left` and `Nat.rStirlingSecond_one_left`).
- Section 6, Corollary (``, lines 623–630) and unit-cube integral displays
  (lines 602–620): `sum_rStirlingSecond_mul_polyCauchyFirst_eq_shifted`,
  `sum_rStirlingSecond_mul_polyCauchySecond_eq_shifted`,
  `sum_rStirlingSecond_mul_polyCauchySecond_printed_counterexample`,
  `sum_rStirlingSecond_mul_polyCauchyFirst_eq_integral_unitCube`,
  `sum_rStirlingSecond_mul_polyCauchySecond_eq_integral_unitCube`.
- Section 6, Corollary (``, lines 652–663):
  `sum_rStirlingSecond_succ_mul_polyCauchySecond_eq_cycleBellPoly`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_eq_cycleBellPoly`,
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_printed_counterexample`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_eq_cycleBellPoly`,
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_printed_counterexample`.
- Section 7, Theorem (``, lines 673–704) and Remark (lines 683–692):
  `sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero`,
  `sum_monotone_prod_mul_polyCauchyFirst_neg_eq_zero`,
  `polyCauchyFirst_neg_one_recurrence`, `polyCauchyFirst_neg_two_recurrence`,
  `polyCauchyFirst_neg_three_recurrence`,
  `sum_rStirlingSecond_mul_polyCauchyFirst_neg_one_two_ne_zero`.
- Section 7, Theorem (``, lines 709–736) and Remark (lines 719–728):
  `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le`,
  `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero`,
  `sum_monotone_prod_eq_rStirlingSecond_succ`,
  `sum_monotone_prod_mul_polyCauchySecond_neg_eq_zero_of_le`,
  `sum_monotone_prod_mul_polyCauchySecond_neg_eq_zero`,
  `polyCauchySecond_zero_recurrence`, `polyCauchySecond_neg_one_recurrence`,
  `polyCauchySecond_neg_two_recurrence`,
  `sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_one`,
  `sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_zero`,
  `polyCauchy_annihilation_and_shifted_witness`.

## Formalization Notes

In `main.tex` (`arXiv:2103.15291v2`), five statement discrepancies
in Sections 2, 6, and 7 are documented and accompanied by concrete counterexamples alongside the
repaired theorems:
1. Section 2 (lines 204 and 208) writes `\sts{n}{m}=\stf{n}{m}_0` and `\sts{n}{m}=\stf{n}{m}_1`
   using `\stf` in place of `\sts`; at $(n, m) = (3, 1)$,
   $\genfrac{\{}{\}}{0pt}{}{3}{1} = 1 \ne 2 = \genfrac{[}{]}{0pt}{}{3}{1}_0 =
   \genfrac{[}{]}{0pt}{}{3}{1}_1$ (`stirlingSecond_three_one_ne_rStirlingFirst_zero_one`).
2. Section 6 (``, line 627) omits the parity factor $(-1)^{n - r}$ when rewriting
   `` (line 338, which carries $(-1)^n$) in terms of $\widehat{c}_{r, n - r + 1}^{(k)}$
   (line 617, which carries $(-1)^r$); at $(n, r, k) = (2, 1, 1)$, the left-hand side equals $1/3$
   whereas $\widehat{c}_{1, 2}^{(1)} = -1/3$
   (`sum_rStirlingSecond_mul_polyCauchySecond_printed_counterexample`, repaired in
   `sum_rStirlingSecond_mul_polyCauchySecond_eq_shifted`).
3. Section 6 (``, lines 653–661) implicitly assumes $k \ge 1$ so that $(k - 1)!$
   and $\Omega_{k - 1}$ are defined, and line 659 prints $(-1)^{n - r + \ell}$ in place of
   $(-1)^n$; at $(n, r, k) = (2, 2, 1)$, the left-hand side is $5/6$ whereas the printed right-hand
   side evaluates to $-1/6$
   (`sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_printed_counterexample`, repaired in
   `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_eq_cycleBellPoly`).
4. Section 6 (``, line 660) indexes the outer sum over $0 \le \ell \le r - 1$
   instead of $1 \le \ell \le r$; at $(n, r, k) = (1, 1, 1)$, the left-hand side is $1/2$ whereas
   the printed sum over $\ell = 0$ vanishes
   (`sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_printed_counterexample`, repaired in
   `sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_eq_cycleBellPoly`).
5. Section 7 (``, lines 712 and 734) writes upper summation limit $k$ instead of
   $k + 1$, whereas line 733 of its proof and all three specializations $k = 0, 1, 2$ in the
   following Remark (lines 719–728) include the $l = k + 1$ term and hold across $n \ge k + 1$;
   at $(k, n) = (1, 3)$ and $(k, n) = (0, 2)$, the partial sums up to $l = k$ equal $8 \ne 0$ and
   $2 \ne 0$ (`sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_one`,
   `sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_zero`, repaired in
   `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le` and
   `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2103_15291

open Finset MeasureTheory PaperLib

/-! ### Section 2 display discrepancy witness -/

/-- Concrete $(n, m) = (3, 1)$ separation witness contrasting the classical Stirling number of the
second kind $\genfrac{\{}{\}}{0pt}{}{3}{1} = 1$ with the unsigned $0$- and $1$-Stirling numbers of
the first kind $\genfrac{[}{]}{0pt}{}{3}{1}_0 = \genfrac{[}{]}{0pt}{}{3}{1}_1 = 2$. -/
theorem stirlingSecond_three_one_ne_rStirlingFirst_zero_one :
    Nat.stirlingSecond 3 1 = 1 ∧
      Nat.rStirlingFirst 0 3 1 = 2 ∧
      Nat.rStirlingFirst 1 3 1 = 2 ∧
      Nat.stirlingSecond 3 1 ≠ Nat.rStirlingFirst 0 3 1 ∧
      Nat.stirlingSecond 3 1 ≠ Nat.rStirlingFirst 1 3 1 := by
  decide

/-! ### Shifted poly-Cauchy transforms and unit-cube Lebesgue integral bridges -/

section ShiftedTransforms

/-- For $1 \le r \le n$ and any integer order $k \in \mathbb{Z}$, the $r$-Stirling transform of the
poly-Cauchy numbers of the first kind equals the shifted poly-Cauchy number
$c_{r, n - r + 1}^{(k)}$:
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)} = c_{r, n - r + 1}^{(k)}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirst_eq_shifted {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * (polyCauchyFirst k j : ℝ) =
      shiftedPolyCauchyFirst k r (n - r + 1 : ℝ) := by
  have hlhs : ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * (polyCauchyFirst k j : ℝ) =
      ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) *
        ∑ m ∈ Finset.Icc 1 j,
          (-1 : ℝ) ^ (j - m) * (j.stirlingFirst m : ℝ) * (1 / ((m : ℝ) + 1) ^ k) := by
    refine Finset.sum_congr rfl fun j hj ↦ congrArg ((Nat.rStirlingSecond r n j : ℝ) * ·) ?_
    obtain ⟨hrj, _⟩ := Finset.mem_Icc.mp hj
    rw [polyCauchyFirst_eq_sum_Icc k (hr.trans hrj), Rat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [hlhs, sum_rStirlingSecond_mul_alternating_stirlingFirst hr hrn
    (fun m ↦ 1 / ((m : ℝ) + 1) ^ k), shiftedPolyCauchyFirst_eq_sum_Icc k hr]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have harg : (((n - r + ℓ : ℕ) : ℝ) + 1) = (ℓ : ℝ) + ((n : ℝ) - (r : ℝ) + 1) := by
    rw [Nat.cast_add, Nat.cast_sub hrn]; ring
  rw [harg]; ring

/-- For $1 \le r \le n$ and any integer order $k \in \mathbb{Z}$, the $r$-Stirling transform of the
poly-Cauchy numbers of the second kind equals $(-1)^{n - r} \widehat{c}_{r, n - r + 1}^{(k)}$:
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)} =
(-1)^{n - r} \widehat{c}_{r, n - r + 1}^{(k)}$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond_eq_shifted {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (k : ℤ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * (polyCauchySecond k j : ℝ) =
      (-1 : ℝ) ^ (n - r) * shiftedPolyCauchySecond k r (n - r + 1 : ℝ) := by
  have hlhs : ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * (polyCauchySecond k j : ℝ) =
      ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) *
        ∑ m ∈ Finset.Icc 1 j,
          (-1 : ℝ) ^ j * (j.stirlingFirst m : ℝ) * (1 / ((m : ℝ) + 1) ^ k) := by
    refine Finset.sum_congr rfl fun j hj ↦ congrArg ((Nat.rStirlingSecond r n j : ℝ) * ·) ?_
    obtain ⟨hrj, _⟩ := Finset.mem_Icc.mp hj
    rw [polyCauchySecond_eq_sum_Icc k (hr.trans hrj), Rat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [hlhs, sum_rStirlingSecond_mul_neg_one_pow_stirlingFirst hr hrn
    (fun m ↦ 1 / ((m : ℝ) + 1) ^ k), shiftedPolyCauchySecond_eq_sum_Icc k hr]
  have hpow : (-1 : ℝ) ^ (n - r) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hrn]
  rw [← mul_assoc, hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have harg : (((n - r + ℓ : ℕ) : ℝ) + 1) = (ℓ : ℝ) + ((n : ℝ) - (r : ℝ) + 1) := by
    rw [Nat.cast_add, Nat.cast_sub hrn]; ring
  rw [harg]; ring

/-- Counterexample at $(n, r, k) = (2, 1, 1)$ showing that omitting the parity factor
$(-1)^{n - r}$ in the second-kind shifted poly-Cauchy identity fails: the $r$-Stirling sum equals
$\frac{1}{3}$, whereas $\widehat{c}_{1, 2}^{(1)} = -\frac{1}{3}$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond_printed_counterexample :
    ∑ j ∈ Finset.Icc 1 2, (Nat.rStirlingSecond 1 2 j : ℝ) * (polyCauchySecond 1 j : ℝ) = 1 / 3 ∧
      shiftedPolyCauchySecond 1 1 ((2 : ℕ) - (1 : ℕ) + 1 : ℝ) = -1 / 3 ∧
      ∑ j ∈ Finset.Icc 1 2, (Nat.rStirlingSecond 1 2 j : ℝ) * (polyCauchySecond 1 j : ℝ) ≠
        shiftedPolyCauchySecond 1 1 ((2 : ℕ) - (1 : ℕ) + 1 : ℝ) := by
  have harg : ((2 : ℕ) - (1 : ℕ) + 1 : ℝ) = 2 := by norm_num
  have hrhs : shiftedPolyCauchySecond 1 1 ((2 : ℕ) - (1 : ℕ) + 1 : ℝ) = -1 / 3 := by
    rw [harg]; exact integral_Icc_neg_sq_ne_shiftedPolyCauchySecond.2.1
  have hlhs : ∑ j ∈ Finset.Icc 1 2,
      (Nat.rStirlingSecond 1 2 j : ℝ) * (polyCauchySecond 1 j : ℝ) = 1 / 3 := by
    rw [sum_rStirlingSecond_mul_polyCauchySecond_eq_shifted le_rfl (by omega) 1, hrhs]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Multidimensional unit-cube Lebesgue integral representation of the $r$-Stirling transform of
`polyCauchyFirst` for $1 \le r \le n$ and $k \in \mathbb{N}$:
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)} = \int_{[0, 1]^k}
(x_1 \cdots x_k)^{n - r + 1} \prod_{s=1}^{r - 1} (x_1 \cdots x_k - s)\, \mathrm{d}x$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirst_eq_integral_unitCube {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * (polyCauchyFirst (k : ℤ) j : ℝ) =
      ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
        (∏ j : Fin k, x j) ^ (n - r + 1 : ℝ) *
          ∏ s ∈ Finset.Icc 1 (r - 1), ((∏ j : Fin k, x j) - (s : ℝ)) := by
  have hpos : 0 < (n - r + 1 : ℝ) := by
    have hle : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn; linarith
  rw [sum_rStirlingSecond_mul_polyCauchyFirst_eq_shifted hr hrn (k : ℤ),
    ← integral_unitCube_shiftedPolyCauchyFirst k hr hpos]

/-- Multidimensional unit-cube Lebesgue integral representation of the $r$-Stirling transform of
`polyCauchySecond` for $1 \le r \le n$ and $k \in \mathbb{N}$:
$\sum_{j=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)} = (-1)^n \int_{[0, 1]^k}
(x_1 \cdots x_k)^{n - r + 1} \prod_{s=1}^{r - 1} (x_1 \cdots x_k + s)\, \mathrm{d}x$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond_eq_integral_unitCube {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) * (polyCauchySecond (k : ℤ) j : ℝ) =
      (-1 : ℝ) ^ n *
        ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
          (∏ j : Fin k, x j) ^ (n - r + 1 : ℝ) *
            ∏ s ∈ Finset.Icc 1 (r - 1), ((∏ j : Fin k, x j) + (s : ℝ)) := by
  have hpos : 0 < (n - r + 1 : ℝ) := by
    have hle : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn; linarith
  have hpow : (-1 : ℝ) ^ (n - r) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hrn]
  rw [sum_rStirlingSecond_mul_polyCauchySecond_eq_shifted hr hrn (k : ℤ),
    ← integral_unitCube_shiftedPolyCauchySecond k hr hpos, ← mul_assoc, hpow]

end ShiftedTransforms

/-! ### Cycle-index Bell and higher-order harmonic number formulas -/

section CycleBellCorollaries

private lemma alternating_binomial_sum_eq_cycleBellPoly_div {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1),
        ((M.choose i : ℝ) * (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) ^ k)) =
      cycleBellPoly (k - 1) (fun m ↦ Harmonic.genHarmonic (M + 1) (m : ℝ)) /
        (((M + 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ)) := by
  rw [← alternating_sum_div_pow_eq_cycleBellPoly_div (k - 1) M, Nat.sub_add_cancel hk]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma neg_one_pow_sub_eq_mul {m i : ℕ} (him : i ≤ m) :
    (-1 : ℝ) ^ (m - i) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ i := by
  have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ (m - i) = (-1 : ℝ) ^ (m - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by
        rw [hsq, mul_one]
    _ = ((-1 : ℝ) ^ (m - i) * (-1 : ℝ) ^ i) * (-1 : ℝ) ^ i := by ring
    _ = (-1 : ℝ) ^ m * (-1 : ℝ) ^ i := by rw [← pow_add, Nat.sub_add_cancel him]

/-- For $1 \le r \le n + 1$ and $1 \le k$, the successor-shifted $r$-Stirling transform of the
poly-Cauchy numbers of the second kind is expressed in terms of cycle-index Bell polynomials at
generalized harmonic numbers:
$\sum_{j = r - 1}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1}_r \widehat{c}_j^{(k)} =
\sum_{\ell = 1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\frac{\Omega_{k - 1}(H_{n + \ell - r + 1, 1}, \dots, H_{n + \ell - r + 1, k - 1})}
{(n + \ell - r + 1)(k - 1)!}$. -/
theorem sum_rStirlingSecond_succ_mul_polyCauchySecond_eq_cycleBellPoly {n r k : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n + 1) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : ℝ) * (polyCauchySecond (k : ℤ) j : ℝ) =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) *
          (cycleBellPoly (k - 1) (fun m ↦ Harmonic.genHarmonic (n + ℓ - r + 1) (m : ℝ)) /
            (((n + ℓ - r + 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ))) := by
  have hlhs : ∑ j ∈ Finset.Icc (r - 1) n,
      (Nat.rStirlingSecond r (n + 1) (j + 1) : ℝ) * (polyCauchySecond (k : ℤ) j : ℝ) =
      ∑ j ∈ Finset.Icc (r - 1) n, (Nat.rStirlingSecond r (n + 1) (j + 1) : ℝ) *
        ∑ m ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ j * (j.stirlingFirst m : ℝ) * (1 / ((m : ℝ) + 1) ^ k) := by
    refine Finset.sum_congr rfl fun j _ ↦
      congrArg ((Nat.rStirlingSecond r (n + 1) (j + 1) : ℝ) * ·) ?_
    rw [polyCauchySecond_def, Rat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; rw [zpow_natCast]; ring
  rw [hlhs, sum_rStirlingSecond_succ_mul_neg_one_pow_stirlingFirst hr hrn
    (fun m ↦ 1 / ((m : ℝ) + 1) ^ k)]
  refine Finset.sum_congr rfl fun ℓ _ ↦
    congrArg ((-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) * ·) ?_
  exact alternating_binomial_sum_eq_cycleBellPoly_div hk (n + ℓ - r)

/-- For $1 \le r \le n$ and $1 \le k$, the $r$-Stirling transform of the poly-Cauchy polynomials
of the first kind at $q = -1$ satisfies
$\sum_{j = r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)}(-1) =
\sum_{\ell = 1}^{r} (-1)^n \genfrac{[}{]}{0pt}{}{r}{\ell}
\frac{\Omega_{k - 1}(H_{n - r + \ell + 1, 1}, \dots, H_{n - r + \ell + 1, k - 1})}
{(n - r + \ell + 1)(k - 1)!}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_eq_cycleBellPoly {n r k : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc r n,
        (Nat.rStirlingSecond r n j : ℝ) * polyCauchyFirstPoly (k : ℤ) j (-1) =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ n * (r.stirlingFirst ℓ : ℝ) *
          (cycleBellPoly (k - 1) (fun m ↦ Harmonic.genHarmonic (n - r + ℓ + 1) (m : ℝ)) /
            (((n - r + ℓ + 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ))) := by
  let f : ℕ → ℝ := fun m ↦
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) ^ k)
  have hlhs : ∑ j ∈ Finset.Icc r n,
      (Nat.rStirlingSecond r n j : ℝ) * polyCauchyFirstPoly (k : ℤ) j (-1) =
      ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) *
        ∑ m ∈ Finset.Icc 1 j, (-1 : ℝ) ^ j * (j.stirlingFirst m : ℝ) * f m := by
    refine Finset.sum_congr rfl fun j hj ↦ congrArg ((Nat.rStirlingSecond r n j : ℝ) * ·) ?_
    obtain ⟨hrj, _⟩ := Finset.mem_Icc.mp hj
    rw [polyCauchyFirstPoly_eq_sum_Icc (k : ℤ) (hr.trans hrj) (-1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨_, hmj⟩ := Finset.mem_Icc.mp hm
    have hpow_mj : (-1 : ℝ) ^ (j - m) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hmj]
    dsimp only [f]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [neg_one_pow_sub_eq_mul him, zpow_natCast]
    calc (j.stirlingFirst m : ℝ) * (-1 : ℝ) ^ (j - m) *
          ((m.choose i : ℝ) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ i) / ((i : ℝ) + 1) ^ k)
        = ((-1 : ℝ) ^ (j - m) * (-1 : ℝ) ^ m) * (j.stirlingFirst m : ℝ) *
            ((m.choose i : ℝ) * (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) ^ k)) := by ring
      _ = (-1 : ℝ) ^ j * (j.stirlingFirst m : ℝ) *
            ((m.choose i : ℝ) * (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) ^ k)) := by rw [hpow_mj]
  rw [hlhs, sum_rStirlingSecond_mul_neg_one_pow_stirlingFirst hr hrn f]
  refine Finset.sum_congr rfl fun ℓ _ ↦
    congrArg ((-1 : ℝ) ^ n * (r.stirlingFirst ℓ : ℝ) * ·) ?_
  exact alternating_binomial_sum_eq_cycleBellPoly_div hk (n - r + ℓ)

/-- Counterexample at $(n, r, k) = (2, 2, 1)$ showing that replacing $(-1)^n$ by
$(-1)^{n - r + \ell}$ in `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_eq_cycleBellPoly`
fails: the left-hand side equals $\frac{5}{6}$, whereas the sum with $(-1)^{2 - 2 + \ell}$ equals
$-\frac{1}{6}$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_printed_counterexample :
    ∑ j ∈ Finset.Icc 2 2,
        (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchyFirstPoly 1 j (-1) = 5 / 6 ∧
      (∑ ℓ ∈ Finset.Icc 1 2,
        (-1 : ℝ) ^ (2 - 2 + ℓ) * ((2 : ℕ).stirlingFirst ℓ : ℝ) *
          (cycleBellPoly (1 - 1) (fun m ↦ Harmonic.genHarmonic (2 - 2 + ℓ + 1) (m : ℝ)) /
            (((2 - 2 + ℓ + 1 : ℕ) : ℝ) * ((1 - 1).factorial : ℝ)))) = -1 / 6 ∧
      ∑ j ∈ Finset.Icc 2 2,
        (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchyFirstPoly 1 j (-1) ≠
        ∑ ℓ ∈ Finset.Icc 1 2,
          (-1 : ℝ) ^ (2 - 2 + ℓ) * ((2 : ℕ).stirlingFirst ℓ : ℝ) *
            (cycleBellPoly (1 - 1) (fun m ↦ Harmonic.genHarmonic (2 - 2 + ℓ + 1) (m : ℝ)) /
              (((2 - 2 + ℓ + 1 : ℕ) : ℝ) * ((1 - 1).factorial : ℝ))) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := Finset.eq_of_veq rfl
  have hs1 : Nat.stirlingFirst 2 1 = 1 := by decide
  have hs2 : Nat.stirlingFirst 2 2 = 1 := by decide
  have hlhs : ∑ j ∈ Finset.Icc 2 2,
      (Nat.rStirlingSecond 2 2 j : ℝ) * polyCauchyFirstPoly 1 j (-1) = 5 / 6 := by
    have h := sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_eq_cycleBellPoly
      (n := 2) (r := 2) (k := 1) (by omega) le_rfl le_rfl
    rw [Nat.cast_one] at h
    rw [h, hIcc, Finset.sum_insert (by simp), Finset.sum_singleton, hs1, hs2]
    simp only [Nat.sub_self, cycleBellPoly_zero, Nat.factorial_zero, Nat.cast_one]; norm_num
  have hrhs : (∑ ℓ ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (2 - 2 + ℓ) * ((2 : ℕ).stirlingFirst ℓ : ℝ) *
      (cycleBellPoly (1 - 1) (fun m ↦ Harmonic.genHarmonic (2 - 2 + ℓ + 1) (m : ℝ)) /
        (((2 - 2 + ℓ + 1 : ℕ) : ℝ) * ((1 - 1).factorial : ℝ)))) = -1 / 6 := by
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_singleton, hs1, hs2]
    simp only [Nat.sub_self, cycleBellPoly_zero, Nat.factorial_zero, Nat.cast_one]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- For $1 \le r \le n$ and $1 \le k$, the $r$-Stirling transform of the poly-Cauchy polynomials
of the second kind at $q = -1$ satisfies
$\sum_{j = r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(-1) =
\sum_{\ell = 1}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell}
\frac{\Omega_{k - 1}(H_{n - r + \ell + 1, 1}, \dots, H_{n - r + \ell + 1, k - 1})}
{(n - r + \ell + 1)(k - 1)!}$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_eq_cycleBellPoly {n r k : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc r n,
        (Nat.rStirlingSecond r n j : ℝ) * polyCauchySecondPoly (k : ℤ) j (-1) =
      ∑ ℓ ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) *
          (cycleBellPoly (k - 1) (fun m ↦ Harmonic.genHarmonic (n - r + ℓ + 1) (m : ℝ)) /
            (((n - r + ℓ + 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ))) := by
  let f : ℕ → ℝ := fun m ↦
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) ^ k)
  have hlhs : ∑ j ∈ Finset.Icc r n,
      (Nat.rStirlingSecond r n j : ℝ) * polyCauchySecondPoly (k : ℤ) j (-1) =
      ∑ j ∈ Finset.Icc r n, (Nat.rStirlingSecond r n j : ℝ) *
        ∑ m ∈ Finset.Icc 1 j, (-1 : ℝ) ^ (j - m) * (j.stirlingFirst m : ℝ) * f m := by
    refine Finset.sum_congr rfl fun j hj ↦ congrArg ((Nat.rStirlingSecond r n j : ℝ) * ·) ?_
    obtain ⟨hrj, _⟩ := Finset.mem_Icc.mp hj
    rw [polyCauchySecondPoly_eq_sum_Icc (k : ℤ) (hr.trans hrj) (-1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨_, hmj⟩ := Finset.mem_Icc.mp hm
    have hpow_jm : (-1 : ℝ) ^ j * (-1 : ℝ) ^ m = (-1 : ℝ) ^ (j - m) :=
      (neg_one_pow_sub_eq_mul hmj).symm
    dsimp only [f]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [neg_one_pow_sub_eq_mul him, zpow_natCast]
    calc (j.stirlingFirst m : ℝ) * (-1 : ℝ) ^ j *
          ((m.choose i : ℝ) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ i) / ((i : ℝ) + 1) ^ k)
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ m) * (j.stirlingFirst m : ℝ) *
            ((m.choose i : ℝ) * (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) ^ k)) := by ring
      _ = (-1 : ℝ) ^ (j - m) * (j.stirlingFirst m : ℝ) *
            ((m.choose i : ℝ) * (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) ^ k)) := by rw [hpow_jm]
  rw [hlhs, sum_rStirlingSecond_mul_alternating_stirlingFirst hr hrn f]
  refine Finset.sum_congr rfl fun ℓ _ ↦
    congrArg ((-1 : ℝ) ^ (r - ℓ) * (r.stirlingFirst ℓ : ℝ) * ·) ?_
  exact alternating_binomial_sum_eq_cycleBellPoly_div hk (n - r + ℓ)

/-- Counterexample at $(n, r, k) = (1, 1, 1)$ showing that summing over $0 \le \ell \le r - 1$
(`Finset.range r`) instead of $1 \le \ell \le r$ (`Finset.Icc 1 r`) in
`sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_eq_cycleBellPoly` fails: the left-hand side
equals $\frac{1}{2}$, whereas the sum over `Finset.range 1` vanishes. -/
theorem sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_printed_counterexample :
    ∑ j ∈ Finset.Icc 1 1,
        (Nat.rStirlingSecond 1 1 j : ℝ) * polyCauchySecondPoly 1 j (-1) = 1 / 2 ∧
      (∑ ℓ ∈ Finset.range 1,
        (-1 : ℝ) ^ (1 - ℓ) * ((1 : ℕ).stirlingFirst ℓ : ℝ) *
          (cycleBellPoly (1 - 1) (fun m ↦ Harmonic.genHarmonic (1 - 1 + ℓ + 1) (m : ℝ)) /
            (((1 - 1 + ℓ + 1 : ℕ) : ℝ) * ((1 - 1).factorial : ℝ)))) = 0 ∧
      ∑ j ∈ Finset.Icc 1 1,
        (Nat.rStirlingSecond 1 1 j : ℝ) * polyCauchySecondPoly 1 j (-1) ≠
        ∑ ℓ ∈ Finset.range 1,
          (-1 : ℝ) ^ (1 - ℓ) * ((1 : ℕ).stirlingFirst ℓ : ℝ) *
            (cycleBellPoly (1 - 1) (fun m ↦ Harmonic.genHarmonic (1 - 1 + ℓ + 1) (m : ℝ)) /
              (((1 - 1 + ℓ + 1 : ℕ) : ℝ) * ((1 - 1).factorial : ℝ))) := by
  have hs11 : Nat.stirlingFirst 1 1 = 1 := by decide
  have hs10 : Nat.stirlingFirst 1 0 = 0 := by decide
  have hlhs : ∑ j ∈ Finset.Icc 1 1,
      (Nat.rStirlingSecond 1 1 j : ℝ) * polyCauchySecondPoly 1 j (-1) = 1 / 2 := by
    have h := sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_eq_cycleBellPoly
      (n := 1) (r := 1) (k := 1) le_rfl le_rfl le_rfl
    rw [Nat.cast_one] at h; rw [h, Finset.Icc_self, Finset.sum_singleton, hs11]
    simp only [Nat.sub_self, cycleBellPoly_zero, Nat.factorial_zero, Nat.cast_one]; norm_num
  have hrhs : (∑ ℓ ∈ Finset.range 1, (-1 : ℝ) ^ (1 - ℓ) * ((1 : ℕ).stirlingFirst ℓ : ℝ) *
      (cycleBellPoly (1 - 1) (fun m ↦ Harmonic.genHarmonic (1 - 1 + ℓ + 1) (m : ℝ)) /
        (((1 - 1 + ℓ + 1 : ℕ) : ℝ) * ((1 - 1).factorial : ℝ)))) = 0 := by
    rw [Finset.sum_range_one, hs10]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end CycleBellCorollaries

/-! ### Subdiagonal $r$-Stirling helpers and negative-index annihilation for the first kind -/

section AnnihilationFirst

private lemma rStirlingSecond_add_two_add_one (r : ℕ) :
    Nat.rStirlingSecond r (r + 2) (r + 1) = 2 * r + 1 := by
  rw [Nat.rStirlingSecond_succ_succ (Nat.le_add_right r 1),
    Nat.rStirlingSecond_self_of_le (Nat.le_add_right r 1),
    Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_right r 1)]
  simp only [Nat.add_sub_cancel_left, pow_one]
  ring

private lemma rStirlingSecond_add_three_add_two (r : ℕ) :
    Nat.rStirlingSecond r (r + 3) (r + 2) = 3 * r + 3 := by
  rw [show r + 3 = (r + 2) + 1 by omega, show r + 2 = (r + 1) + 1 by omega,
    Nat.rStirlingSecond_succ_succ (by omega : r ≤ r + 2),
    Nat.rStirlingSecond_self_of_le (by omega : r ≤ r + 2),
    rStirlingSecond_add_two_add_one r]
  ring

private lemma rStirlingSecond_add_three_add_one (r : ℕ) :
    Nat.rStirlingSecond r (r + 3) (r + 1) = 3 * r ^ 2 + 3 * r + 1 := by
  rw [show r + 3 = (r + 2) + 1 by omega,
    Nat.rStirlingSecond_succ_succ (Nat.le_add_right r 2),
    rStirlingSecond_add_two_add_one r,
    Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_right r 2)]
  simp only [Nat.add_sub_cancel_left]
  ring

private lemma polyCauchyFirst_neg_natCast_eq_intCast (k n : ℕ) :
    polyCauchyFirst (-(k : ℤ)) n =
      ((∑ m ∈ Finset.range (n + 1),
        Nat.signedStirlingFirst n m * ((m + 1 : ℤ) ^ k) : ℤ) : ℚ) := by
  rw [polyCauchyFirst_neg_natCast]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Nat.signedStirlingFirst_def]

/-- Negative-index annihilation formula for poly-Cauchy numbers of the first kind: for all
$k, n \in \mathbb{N}$ with $k + 2 \le n$,
$\sum_{l=0}^{k} \genfrac{\{}{\}}{0pt}{}{n - 1}{n - l - 1}_{n - k - 1} c_{n - l}^{(-k)} = 0$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero {n k : ℕ} (hn : k + 2 ≤ n) :
    ∑ l ∈ Finset.range (k + 1),
      (Nat.rStirlingSecond (n - k - 1) (n - 1) (n - l - 1) : ℚ) *
        polyCauchyFirst (-(k : ℤ)) (n - l) = 0 := by
  let r := n - k - 1; let M := n - 1
  have hr : 1 ≤ r := by omega
  have hrM : r ≤ M := by omega
  have hMr : M - r = k := by omega
  have hreidx : ∑ l ∈ Finset.range (k + 1),
      (Nat.rStirlingSecond r M (n - l - 1) : ℚ) * polyCauchyFirst (-(k : ℤ)) (n - l) =
      ∑ j ∈ Finset.Icc r M,
        (Nat.rStirlingSecond r M j : ℚ) * polyCauchyFirst (-(k : ℤ)) (j + 1) := by
    refine Finset.sum_nbij' (fun l ↦ n - l - 1) (fun j ↦ n - 1 - j)
      (fun l hl ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
      (fun l hl ↦ by simp only [Finset.mem_range] at hl; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
      (fun l hl ↦ by simp only [Finset.mem_range] at hl; congr 2; omega)
  rw [hreidx]
  have hint : ∑ j ∈ Finset.Icc r M, (Nat.rStirlingSecond r M j : ℤ) *
      (∑ m ∈ Finset.range (j + 2), Nat.signedStirlingFirst (j + 1) m * ((m + 1 : ℤ) ^ k)) = 0 := by
    simp_rw [sum_signedStirlingFirst_succ_mul_add_one_pow _ k, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsk : s ≤ M - r := by have hslt := Finset.mem_range.mp hs; omega
    have hterm : ∑ j ∈ Finset.Icc r M, (Nat.rStirlingSecond r M j : ℤ) *
        ((s.factorial : ℤ) * ((k + 1).stirlingSecond (s + 1) : ℤ) *
          (Nat.signedStirlingFirst j s + if s = 0 then 0 else Nat.signedStirlingFirst j (s - 1))) =
        ((s.factorial : ℤ) * ((k + 1).stirlingSecond (s + 1) : ℤ)) *
          ((∑ j ∈ Finset.Icc r M, (Nat.rStirlingSecond r M j : ℤ) * Nat.signedStirlingFirst j s) +
            ∑ j ∈ Finset.Icc r M, (Nat.rStirlingSecond r M j : ℤ) *
              (if s = 0 then 0 else Nat.signedStirlingFirst j (s - 1))) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm, sum_rStirlingSecond_mul_signedStirlingFirst hr hrM s, ite_eq_left hsk, zero_add]
    by_cases hs0 : s = 0
    · simp [hs0]
    · simp only [ite_eq_right hs0]
      rw [sum_rStirlingSecond_mul_signedStirlingFirst hr hrM (s - 1),
        ite_eq_left (by omega : s - 1 ≤ M - r), mul_zero]
  have hcast : ∑ j ∈ Finset.Icc r M,
      (Nat.rStirlingSecond r M j : ℚ) * polyCauchyFirst (-(k : ℤ)) (j + 1) =
      ((∑ j ∈ Finset.Icc r M, (Nat.rStirlingSecond r M j : ℤ) *
        (∑ m ∈ Finset.range (j + 2),
          Nat.signedStirlingFirst (j + 1) m * ((m + 1 : ℤ) ^ k)) : ℤ) : ℚ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [polyCauchyFirst_neg_natCast_eq_intCast]; push_cast; rfl
  rw [hcast, hint, Int.cast_zero]

/-- Monotone-tuple product formulation of the negative-index annihilation identity for
`polyCauchyFirst`: for $k + 2 \le n$,
$\sum_{l=0}^{k} \bigl(\sum_{l + 1 \le i_0 \le \dots \le i_{l - 1} \le k + 1}
\prod_{t=0}^{l - 1} (n - i_t)\bigr) c_{n - l}^{(-k)} = 0$. -/
theorem sum_monotone_prod_mul_polyCauchyFirst_neg_eq_zero {n k : ℕ} (hn : k + 2 ≤ n) :
    ∑ l ∈ Finset.range (k + 1),
      ((∑ f ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc (l + 1) (k + 1)).filter Monotone,
        ∏ t : Fin l, (n - f t) : ℕ) : ℚ) * polyCauchyFirst (-(k : ℤ)) (n - l) = 0 := by
  have hcoeff : ∑ l ∈ Finset.range (k + 1),
      ((∑ f ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc (l + 1) (k + 1)).filter Monotone,
        ∏ t : Fin l, (n - f t) : ℕ) : ℚ) * polyCauchyFirst (-(k : ℤ)) (n - l) =
      ∑ l ∈ Finset.range (k + 1), (Nat.rStirlingSecond (n - k - 1) (n - 1) (n - l - 1) : ℚ) *
        polyCauchyFirst (-(k : ℤ)) (n - l) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.sum_monotone_prod_sub_eq_rStirlingSecond (by omega : l + 1 ≤ k + 1)
      (by omega : k + 1 ≤ n) l, show n - (k + 1) = n - k - 1 by omega,
      show n - (l + 1) + l = n - 1 by omega, show n - (l + 1) = n - l - 1 by omega]
  rw [hcoeff]; exact sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero hn

/-- Order-$k = 1$ negative-index recurrence for `polyCauchyFirst`: for $3 \le n$,
$c_n^{(-1)} + (n - 2) c_{n - 1}^{(-1)} = 0$. -/
theorem polyCauchyFirst_neg_one_recurrence {n : ℕ} (hn : 3 ≤ n) :
    polyCauchyFirst (-1) n + ((n : ℚ) - 2) * polyCauchyFirst (-1) (n - 1) = 0 := by
  have h := sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero (n := n) (k := 1) hn
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hr0 : Nat.rStirlingSecond (n - 1 - 1) (n - 1) (n - 0 - 1) = 1 := by
    rw [Nat.sub_zero, Nat.rStirlingSecond_self_of_le (by omega)]
  have hr1 : Nat.rStirlingSecond (n - 1 - 1) (n - 1) (n - 1 - 1) = n - 2 := by
    rw [Nat.rStirlingSecond_self_left_eq_pow (by omega), show (n - 1) - (n - 1 - 1) = 1 by omega,
      pow_one, show n - 1 - 1 = n - 2 by omega]
  rw [hr0, hr1, Nat.sub_zero] at h
  have hcast : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  simpa [hcast] using h

/-- Order-$k = 2$ negative-index recurrence for `polyCauchyFirst`: for $4 \le n$,
$c_n^{(-2)} + (2n - 5) c_{n - 1}^{(-2)} + (n - 3)^2 c_{n - 2}^{(-2)} = 0$. -/
theorem polyCauchyFirst_neg_two_recurrence {n : ℕ} (hn : 4 ≤ n) :
    polyCauchyFirst (-2) n + (2 * (n : ℚ) - 5) * polyCauchyFirst (-2) (n - 1) +
      ((n : ℚ) - 3) ^ 2 * polyCauchyFirst (-2) (n - 2) = 0 := by
  have h := sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero (n := n) (k := 2) hn
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  let r := n - 3
  have hr_eq : n - 2 - 1 = r := by omega
  have hM_eq : n - 1 = r + 2 := by omega
  have hr0 : Nat.rStirlingSecond (n - 2 - 1) (n - 1) (n - 0 - 1) = 1 := by
    rw [Nat.sub_zero, Nat.rStirlingSecond_self_of_le (by omega)]
  have hr1 : Nat.rStirlingSecond (n - 2 - 1) (n - 1) (n - 1 - 1) = 2 * r + 1 := by
    rw [hr_eq, show (n - 1) - 1 = r + 1 by omega, hM_eq]
    exact rStirlingSecond_add_two_add_one r
  have hr2 : Nat.rStirlingSecond (n - 2 - 1) (n - 1) (n - 2 - 1) = r ^ 2 := by
    rw [hr_eq, hM_eq, Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_right r 2),
      Nat.add_sub_cancel_left]
  rw [hr0, hr1, hr2, Nat.sub_zero] at h
  have hr_cast : (r : ℚ) = (n : ℚ) - 3 := by
    dsimp only [r]; rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
  have hlin : ((2 * r + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 5 := by push_cast; rw [hr_cast]; ring
  have hsq : ((r ^ 2 : ℕ) : ℚ) = ((n : ℚ) - 3) ^ 2 := by push_cast; rw [hr_cast]
  simpa [hlin, hsq] using h

/-- Order-$k = 3$ negative-index recurrence for `polyCauchyFirst`: for $5 \le n$,
$c_n^{(-3)} + (3n - 9) c_{n - 1}^{(-3)} + (3n^2 - 21n + 37) c_{n - 2}^{(-3)} +
(n - 4)^3 c_{n - 3}^{(-3)} = 0$. -/
theorem polyCauchyFirst_neg_three_recurrence {n : ℕ} (hn : 5 ≤ n) :
    polyCauchyFirst (-3) n + (3 * (n : ℚ) - 9) * polyCauchyFirst (-3) (n - 1) +
      (3 * (n : ℚ) ^ 2 - 21 * (n : ℚ) + 37) * polyCauchyFirst (-3) (n - 2) +
      ((n : ℚ) - 4) ^ 3 * polyCauchyFirst (-3) (n - 3) = 0 := by
  have h := sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero (n := n) (k := 3) hn
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  let r := n - 4
  have hr_eq : n - 3 - 1 = r := by omega
  have hM_eq : n - 1 = r + 3 := by omega
  have hr0 : Nat.rStirlingSecond (n - 3 - 1) (n - 1) (n - 0 - 1) = 1 := by
    rw [Nat.sub_zero, Nat.rStirlingSecond_self_of_le (by omega)]
  have hr1 : Nat.rStirlingSecond (n - 3 - 1) (n - 1) (n - 1 - 1) = 3 * r + 3 := by
    rw [hr_eq, show (n - 1) - 1 = r + 2 by omega, hM_eq]
    exact rStirlingSecond_add_three_add_two r
  have hr2 : Nat.rStirlingSecond (n - 3 - 1) (n - 1) (n - 2 - 1) = 3 * r ^ 2 + 3 * r + 1 := by
    rw [hr_eq, hM_eq, show n - 2 - 1 = r + 1 by omega]
    exact rStirlingSecond_add_three_add_one r
  have hr3 : Nat.rStirlingSecond (n - 3 - 1) (n - 1) (n - 3 - 1) = r ^ 3 := by
    rw [hr_eq, hM_eq, Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_right r 3),
      Nat.add_sub_cancel_left]
  rw [hr0, hr1, hr2, hr3, Nat.sub_zero] at h
  have hr_cast : (r : ℚ) = (n : ℚ) - 4 := by
    dsimp only [r]; rw [Nat.cast_sub (by omega : 4 ≤ n)]; norm_num
  have hc1 : ((3 * r + 3 : ℕ) : ℚ) = 3 * (n : ℚ) - 9 := by push_cast; rw [hr_cast]; ring
  have hc2 : ((3 * r ^ 2 + 3 * r + 1 : ℕ) : ℚ) = 3 * (n : ℚ) ^ 2 - 21 * (n : ℚ) + 37 := by
    push_cast; rw [hr_cast]; ring
  have hc3 : ((r ^ 3 : ℕ) : ℚ) = ((n : ℚ) - 4) ^ 3 := by push_cast; rw [hr_cast]
  simpa [hc1, hc2, hc3] using h

/-- Sharpness of the threshold $n \ge k + 2$ in
`sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero`: at $(k, n) = (1, 2)$ ($n = k + 1$), the
weighted sum evaluates to $1 \ne 0$. -/
theorem sum_rStirlingSecond_mul_polyCauchyFirst_neg_one_two_ne_zero :
    ∑ l ∈ Finset.range (1 + 1),
        (Nat.rStirlingSecond (2 - 1 - 1) (2 - 1) (2 - l - 1) : ℚ) *
          polyCauchyFirst (-(1 : ℤ)) (2 - l) = 1 ∧
      ∑ l ∈ Finset.range (1 + 1),
        (Nat.rStirlingSecond (2 - 1 - 1) (2 - 1) (2 - l - 1) : ℚ) *
          polyCauchyFirst (-(1 : ℤ)) (2 - l) ≠ 0 := by
  have hr0 : Nat.rStirlingSecond 0 1 1 = 1 := by decide
  have hr1 : Nat.rStirlingSecond 0 1 0 = 0 := by decide
  have hval :
      ∑ l ∈ Finset.range (1 + 1),
        (Nat.rStirlingSecond (2 - 1 - 1) (2 - 1) (2 - l - 1) : ℚ) *
          polyCauchyFirst (-(1 : ℤ)) (2 - l) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, hr0, hr1, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
    rw [polyCauchyFirst_two_right]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end AnnihilationFirst

/-! ### Negative-index annihilation for poly-Cauchy numbers of the second kind -/

section AnnihilationSecond

private lemma polyCauchySecond_neg_natCast_eq_intCast (k n : ℕ) :
    polyCauchySecond (-(k : ℤ)) n =
      ((∑ m ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ n * (n.stirlingFirst m : ℤ) * ((m + 1 : ℤ) ^ k) : ℤ) : ℚ) := by
  rw [polyCauchySecond_neg_natCast]
  push_cast
  rfl

/-- Sharp negative-index annihilation formula for poly-Cauchy numbers of the second kind: for all
$k, n \in \mathbb{N}$ with $k + 1 \le n$,
$\sum_{l=0}^{k + 1} \genfrac{\{}{\}}{0pt}{}{n + 1}{n - l + 1}_{n - k}
\widehat{c}_{n - l}^{(-k)} = 0$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le {n k : ℕ} (hn : k + 1 ≤ n) :
    ∑ l ∈ Finset.range (k + 2),
      (Nat.rStirlingSecond (n - k) (n + 1) (n - l + 1) : ℚ) *
        polyCauchySecond (-(k : ℤ)) (n - l) = 0 := by
  let r := n - k
  have hr : 1 ≤ r := by omega
  have hrn : r ≤ n + 1 := by omega
  have hreidx : ∑ l ∈ Finset.range (k + 2),
      (Nat.rStirlingSecond r (n + 1) (n - l + 1) : ℚ) * polyCauchySecond (-(k : ℤ)) (n - l) =
      ∑ j ∈ Finset.Icc (r - 1) n,
        (Nat.rStirlingSecond r (n + 1) (j + 1) : ℚ) * polyCauchySecond (-(k : ℤ)) j :=
    Finset.sum_nbij' (fun l ↦ n - l) (fun j ↦ n - j)
      (fun l hl ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
      (fun l hl ↦ by simp only [Finset.mem_range] at hl; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)
  rw [hreidx]
  have hint : ∑ j ∈ Finset.Icc (r - 1) n, (Nat.rStirlingSecond r (n + 1) (j + 1) : ℤ) *
      (∑ m ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ j * (j.stirlingFirst m : ℤ) * ((m + 1 : ℤ) ^ k)) = 0 := by
    rw [sum_rStirlingSecond_succ_mul_neg_one_pow_stirlingFirst hr hrn
      (fun m ↦ ((m + 1 : ℤ) ^ k))]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    obtain ⟨h1ℓ, _⟩ := Finset.mem_Icc.mp hℓ
    have hinner : ∑ i ∈ Finset.range (n + ℓ - r + 1),
        (((n + ℓ - r).choose i : ℤ) * (-1 : ℤ) ^ i * ((i + 1 : ℤ) ^ k)) =
        ∑ i ∈ Finset.range (n + ℓ - r + 1),
          (-1 : ℤ) ^ i * ((n + ℓ - r).choose i : ℤ) * ((i + 1 : ℤ) ^ k) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner, alternating_sum_choose_mul_add_one_pow_eq_zero (by omega), mul_zero]
  have hcast : ∑ j ∈ Finset.Icc (r - 1) n,
      (Nat.rStirlingSecond r (n + 1) (j + 1) : ℚ) * polyCauchySecond (-(k : ℤ)) j =
      ((∑ j ∈ Finset.Icc (r - 1) n, (Nat.rStirlingSecond r (n + 1) (j + 1) : ℤ) *
        (∑ m ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ j * (j.stirlingFirst m : ℤ) * ((m + 1 : ℤ) ^ k)) : ℤ) : ℚ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [polyCauchySecond_neg_natCast_eq_intCast]; push_cast; rfl
  rw [hcast, hint, Int.cast_zero]

/-- Negative-index annihilation formula for poly-Cauchy numbers of the second kind under the domain
hypothesis $k + 2 \le n$:
$\sum_{l=0}^{k + 1} \genfrac{\{}{\}}{0pt}{}{n + 1}{n - l + 1}_{n - k}
\widehat{c}_{n - l}^{(-k)} = 0$. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero {n k : ℕ} (hn : k + 2 ≤ n) :
    ∑ l ∈ Finset.range (k + 2),
      (Nat.rStirlingSecond (n - k) (n + 1) (n - l + 1) : ℚ) *
        polyCauchySecond (-(k : ℤ)) (n - l) = 0 :=
  sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le (by omega)

/-- Monotone-tuple product evaluation of the $r$-Stirling coefficients appearing in the second-kind
annihilation sum: for $k + 1 \le n$ and every $l \le k + 1$ (including $l = 0$, where `Fin 0` has
a single empty tuple with product $1 = \genfrac{\{}{\}}{0pt}{}{n + 1}{n + 1}_{n - k}$),
$\sum_{l - 1 \le i_0 \le \dots \le i_{l - 1} \le k} \prod_{t=0}^{l - 1} (n - i_t) =
\genfrac{\{}{\}}{0pt}{}{n + 1}{n - l + 1}_{n - k}$. -/
theorem sum_monotone_prod_eq_rStirlingSecond_succ {n k l : ℕ} (hn : k + 1 ≤ n) (hl : l ≤ k + 1) :
    ∑ f ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc (l - 1) k).filter Monotone,
        ∏ t : Fin l, (n - f t) =
      Nat.rStirlingSecond (n - k) (n + 1) (n - l + 1) := by
  cases l with
  | zero =>
    have huniv :
        ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 0 k).filter Monotone) = Finset.univ :=
      Finset.ext fun _ ↦ by simp [Monotone]
    rw [Nat.zero_sub, huniv, Nat.sub_zero, Nat.rStirlingSecond_self_of_le (by omega)]
    simp
  | succ l' =>
    rw [Nat.add_sub_cancel,
      Nat.sum_monotone_prod_sub_eq_rStirlingSecond (by omega : l' ≤ k) (by omega : k ≤ n) (l' + 1),
      show n - l' + (l' + 1) = n + 1 by omega,
      show n - l' = n - (l' + 1) + 1 by omega]

/-- Monotone-tuple product formulation of the sharp negative-index annihilation identity for
`polyCauchySecond`: for $k + 1 \le n$,
$\sum_{l=0}^{k + 1} \bigl(\sum_{l - 1 \le i_0 \le \dots \le i_{l - 1} \le k}
\prod_{t=0}^{l - 1} (n - i_t)\bigr) \widehat{c}_{n - l}^{(-k)} = 0$. -/
theorem sum_monotone_prod_mul_polyCauchySecond_neg_eq_zero_of_le {n k : ℕ} (hn : k + 1 ≤ n) :
    ∑ l ∈ Finset.range (k + 2),
      ((∑ f ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc (l - 1) k).filter Monotone,
        ∏ t : Fin l, (n - f t) : ℕ) : ℚ) * polyCauchySecond (-(k : ℤ)) (n - l) = 0 := by
  have hcoeff :
      ∑ l ∈ Finset.range (k + 2),
          ((∑ f ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc (l - 1) k).filter Monotone,
            ∏ t : Fin l, (n - f t) : ℕ) : ℚ) * polyCauchySecond (-(k : ℤ)) (n - l) =
        ∑ l ∈ Finset.range (k + 2),
          (Nat.rStirlingSecond (n - k) (n + 1) (n - l + 1) : ℚ) *
            polyCauchySecond (-(k : ℤ)) (n - l) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [sum_monotone_prod_eq_rStirlingSecond_succ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
  rw [hcoeff]
  exact sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le hn

/-- Monotone-tuple product formulation of the negative-index annihilation identity for
`polyCauchySecond` under $k + 2 \le n$. -/
theorem sum_monotone_prod_mul_polyCauchySecond_neg_eq_zero {n k : ℕ} (hn : k + 2 ≤ n) :
    ∑ l ∈ Finset.range (k + 2),
      ((∑ f ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc (l - 1) k).filter Monotone,
        ∏ t : Fin l, (n - f t) : ℕ) : ℚ) * polyCauchySecond (-(k : ℤ)) (n - l) = 0 :=
  sum_monotone_prod_mul_polyCauchySecond_neg_eq_zero_of_le (by omega)

/-- Order-$k = 0$ recurrence for `polyCauchySecond`: for $1 \le n$,
$\widehat{c}_n^{(0)} + n \widehat{c}_{n - 1}^{(0)} = 0$. -/
theorem polyCauchySecond_zero_recurrence {n : ℕ} (hn : 1 ≤ n) :
    polyCauchySecond 0 n + (n : ℚ) * polyCauchySecond 0 (n - 1) = 0 := by
  have h := sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le (n := n) (k := 0) hn
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hr0 : Nat.rStirlingSecond (n - 0) (n + 1) (n - 0 + 1) = 1 := by
    simp only [Nat.sub_zero, Nat.rStirlingSecond_self_of_le (Nat.le_add_right n 1)]
  have hr1 : Nat.rStirlingSecond (n - 0) (n + 1) (n - 1 + 1) = n := by
    rw [Nat.sub_zero, Nat.sub_add_cancel hn,
      Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_right n 1), Nat.add_sub_cancel_left, pow_one]
  rw [hr0, hr1, Nat.sub_zero] at h
  simpa using h

/-- Order-$k = 1$ negative-index recurrence for `polyCauchySecond`: for $2 \le n$,
$\widehat{c}_n^{(-1)} + (2n - 1) \widehat{c}_{n - 1}^{(-1)} +
(n - 1)^2 \widehat{c}_{n - 2}^{(-1)} = 0$. -/
theorem polyCauchySecond_neg_one_recurrence {n : ℕ} (hn : 2 ≤ n) :
    polyCauchySecond (-1) n + (2 * (n : ℚ) - 1) * polyCauchySecond (-1) (n - 1) +
      ((n : ℚ) - 1) ^ 2 * polyCauchySecond (-1) (n - 2) = 0 := by
  have h := sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le (n := n) (k := 1) hn
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  let r := n - 1
  have hM_eq : n + 1 = r + 2 := by omega
  have hr0 : Nat.rStirlingSecond (n - 1) (n + 1) (n - 0 + 1) = 1 := by
    rw [Nat.sub_zero, Nat.rStirlingSecond_self_of_le (by omega)]
  have hr1 : Nat.rStirlingSecond (n - 1) (n + 1) (n - 1 + 1) = 2 * r + 1 := by
    change Nat.rStirlingSecond r (n + 1) (r + 1) = 2 * r + 1
    rw [hM_eq]; exact rStirlingSecond_add_two_add_one r
  have hr2 : Nat.rStirlingSecond (n - 1) (n + 1) (n - 2 + 1) = r ^ 2 := by
    change Nat.rStirlingSecond r (n + 1) (n - 2 + 1) = r ^ 2
    rw [hM_eq, show n - 2 + 1 = r by omega,
      Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_right r 2), Nat.add_sub_cancel_left]
  rw [hr0, hr1, hr2, Nat.sub_zero] at h
  have hr_cast : (r : ℚ) = (n : ℚ) - 1 := by
    dsimp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hlin : ((2 * r + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by push_cast; rw [hr_cast]; ring
  have hsq : ((r ^ 2 : ℕ) : ℚ) = ((n : ℚ) - 1) ^ 2 := by push_cast; rw [hr_cast]
  simpa [hlin, hsq] using h

/-- Order-$k = 2$ negative-index recurrence for `polyCauchySecond`: for $3 \le n$,
$\widehat{c}_n^{(-2)} + (3n - 3) \widehat{c}_{n - 1}^{(-2)} +
(3n^2 - 9n + 7) \widehat{c}_{n - 2}^{(-2)} + (n - 2)^3 \widehat{c}_{n - 3}^{(-2)} = 0$. -/
theorem polyCauchySecond_neg_two_recurrence {n : ℕ} (hn : 3 ≤ n) :
    polyCauchySecond (-2) n + (3 * (n : ℚ) - 3) * polyCauchySecond (-2) (n - 1) +
      (3 * (n : ℚ) ^ 2 - 9 * (n : ℚ) + 7) * polyCauchySecond (-2) (n - 2) +
      ((n : ℚ) - 2) ^ 3 * polyCauchySecond (-2) (n - 3) = 0 := by
  have h := sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le (n := n) (k := 2) hn
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  let r := n - 2
  have hM_eq : n + 1 = r + 3 := by omega
  have hr0 : Nat.rStirlingSecond (n - 2) (n + 1) (n - 0 + 1) = 1 := by
    rw [Nat.sub_zero, Nat.rStirlingSecond_self_of_le (by omega)]
  have hr1 : Nat.rStirlingSecond (n - 2) (n + 1) (n - 1 + 1) = 3 * r + 3 := by
    change Nat.rStirlingSecond r (n + 1) (n - 1 + 1) = 3 * r + 3
    rw [hM_eq, show n - 1 + 1 = r + 2 by omega]; exact rStirlingSecond_add_three_add_two r
  have hr2 : Nat.rStirlingSecond (n - 2) (n + 1) (n - 2 + 1) = 3 * r ^ 2 + 3 * r + 1 := by
    change Nat.rStirlingSecond r (n + 1) (r + 1) = 3 * r ^ 2 + 3 * r + 1
    rw [hM_eq]; exact rStirlingSecond_add_three_add_one r
  have hr3 : Nat.rStirlingSecond (n - 2) (n + 1) (n - 3 + 1) = r ^ 3 := by
    change Nat.rStirlingSecond r (n + 1) (n - 3 + 1) = r ^ 3
    rw [hM_eq, show n - 3 + 1 = r by omega,
      Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_right r 3), Nat.add_sub_cancel_left]
  rw [hr0, hr1, hr2, hr3, Nat.sub_zero] at h
  have hr_cast : (r : ℚ) = (n : ℚ) - 2 := by
    dsimp only [r]; rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hc1 : ((3 * r + 3 : ℕ) : ℚ) = 3 * (n : ℚ) - 3 := by push_cast; rw [hr_cast]; ring
  have hc2 : ((3 * r ^ 2 + 3 * r + 1 : ℕ) : ℚ) = 3 * (n : ℚ) ^ 2 - 9 * (n : ℚ) + 7 := by
    push_cast; rw [hr_cast]; ring
  have hc3 : ((r ^ 3 : ℕ) : ℚ) = ((n : ℚ) - 2) ^ 3 := by push_cast; rw [hr_cast]
  simpa [hc1, hc2, hc3] using h

/-- Counterexample at $(k, n) = (1, 3)$ (satisfying $n \ge k + 2$ and $k \ge 1$) showing that
truncating the second-kind annihilation sum at $l = k$ instead of $l = k + 1$ fails: the partial
sum over $0 \le l \le 1$ equals $8 \ne 0$, the $l = 2$ term equals $-8$, and the full sum over
$0 \le l \le 2$ vanishes. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_one :
    ∑ l ∈ Finset.range (1 + 1),
        (Nat.rStirlingSecond (3 - 1) (3 + 1) (3 - l + 1) : ℚ) *
          polyCauchySecond (-1) (3 - l) = 8 ∧
      (Nat.rStirlingSecond (3 - 1) (3 + 1) (3 - 2 + 1) : ℚ) *
        polyCauchySecond (-1) (3 - 2) = -8 ∧
      ∑ l ∈ Finset.range (1 + 2),
        (Nat.rStirlingSecond (3 - 1) (3 + 1) (3 - l + 1) : ℚ) *
          polyCauchySecond (-1) (3 - l) = 0 ∧
      ∑ l ∈ Finset.range (1 + 1),
        (Nat.rStirlingSecond (3 - 1) (3 + 1) (3 - l + 1) : ℚ) *
          polyCauchySecond (-1) (3 - l) ≠ 0 := by
  have hr4 : Nat.rStirlingSecond 2 4 4 = 1 := by decide
  have hr3 : Nat.rStirlingSecond 2 4 3 = 5 := by decide
  have hr2 : Nat.rStirlingSecond 2 4 2 = 4 := by decide
  have hpart : ∑ l ∈ Finset.range (1 + 1),
      (Nat.rStirlingSecond (3 - 1) (3 + 1) (3 - l + 1) : ℚ) *
        polyCauchySecond (-1) (3 - l) = 8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd, hr4, hr3, Nat.cast_one, Nat.cast_ofNat]
    rw [polyCauchySecond_three_right, polyCauchySecond_two_right]; norm_num
  have hlast : (Nat.rStirlingSecond (3 - 1) (3 + 1) (3 - 2 + 1) : ℚ) *
      polyCauchySecond (-1) (3 - 2) = -8 := by
    simp only [Nat.reduceSub, Nat.reduceAdd, hr2, Nat.cast_ofNat]
    rw [polyCauchySecond_one_right]; norm_num
  have hfull : ∑ l ∈ Finset.range (1 + 2),
      (Nat.rStirlingSecond (3 - 1) (3 + 1) (3 - l + 1) : ℚ) *
        polyCauchySecond (-1) (3 - l) = 0 :=
    sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero (n := 3) (k := 1) le_rfl
  exact ⟨hpart, hlast, hfull, by rw [hpart]; norm_num⟩

/-- Counterexample at $(k, n) = (0, 2)$ (satisfying $n \ge k + 2$) showing that truncating the
second-kind annihilation sum at $l = k = 0$ gives $2 \ne 0$, whereas the full sum over
$0 \le l \le 1$ vanishes. -/
theorem sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_zero :
    ∑ l ∈ Finset.range (0 + 1),
        (Nat.rStirlingSecond (2 - 0) (2 + 1) (2 - l + 1) : ℚ) *
          polyCauchySecond 0 (2 - l) = 2 ∧
      ∑ l ∈ Finset.range (0 + 2),
        (Nat.rStirlingSecond (2 - 0) (2 + 1) (2 - l + 1) : ℚ) *
          polyCauchySecond 0 (2 - l) = 0 ∧
      ∑ l ∈ Finset.range (0 + 1),
        (Nat.rStirlingSecond (2 - 0) (2 + 1) (2 - l + 1) : ℚ) *
          polyCauchySecond 0 (2 - l) ≠ 0 := by
  have hr3 : Nat.rStirlingSecond 2 3 3 = 1 := by decide
  have hpart : ∑ l ∈ Finset.range (0 + 1),
      (Nat.rStirlingSecond (2 - 0) (2 + 1) (2 - l + 1) : ℚ) *
        polyCauchySecond 0 (2 - l) = 2 := by
    rw [Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceAdd, hr3, Nat.cast_one, one_mul,
      polyCauchySecond_zero_left]
    norm_num [Nat.factorial]
  have hfull : ∑ l ∈ Finset.range (0 + 2),
      (Nat.rStirlingSecond (2 - 0) (2 + 1) (2 - l + 1) : ℚ) *
        polyCauchySecond 0 (2 - l) = 0 :=
    sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero (n := 2) (k := 0) le_rfl
  exact ⟨hpart, hfull, by rw [hpart]; norm_num⟩

end AnnihilationSecond

/-! ### Joint intended-domain non-vacuity witness at `(n, r, k) = (5, 3, 2)` -/

/-- Joint intended-domain non-vacuity witness at $(n, r, k) = (5, 3, 2)$ verifying simultaneously
that every factor in the first-kind ($l = 0, 1, 2$) and second-kind ($l = 0, 1, 2, 3$)
negative-order annihilation sums is a strictly nonzero integer ($c_5^{(-2)} = -8$,
$c_4^{(-2)} = 4$, $c_3^{(-2)} = -3$; $\widehat{c}_5^{(-2)} = -1392$, $\widehat{c}_4^{(-2)} = 244$,
$\widehat{c}_3^{(-2)} = -51$, $\widehat{c}_2^{(-2)} = 13$) whose positive $r$-Stirling-weighted
combinations cancel to $0$ (`-8 + 20 - 12 = 0` and `-1392 + 2928 - 1887 + 351 = 0`), while the
shifted poly-Cauchy value $c_{3, 3}^{(2)} = \frac{59}{1800}$ and the harmonic cycle-index Bell
value $\Omega_1(H_{4, 1}, \dots) = \frac{25}{12}$ are both strictly nonzero. -/
theorem polyCauchy_annihilation_and_shifted_witness :
    polyCauchyFirst (-2) 5 = -8 ∧ polyCauchyFirst (-2) 4 = 4 ∧ polyCauchyFirst (-2) 3 = -3 ∧
      Nat.rStirlingSecond 2 4 4 = 1 ∧ Nat.rStirlingSecond 2 4 3 = 5 ∧
      Nat.rStirlingSecond 2 4 2 = 4 ∧
      ∑ l ∈ Finset.range (2 + 1),
        (Nat.rStirlingSecond (5 - 2 - 1) (5 - 1) (5 - l - 1) : ℚ) *
          polyCauchyFirst (-2) (5 - l) = 0 ∧
      polyCauchySecond (-2) 5 = -1392 ∧ polyCauchySecond (-2) 4 = 244 ∧
      polyCauchySecond (-2) 3 = -51 ∧ polyCauchySecond (-2) 2 = 13 ∧
      Nat.rStirlingSecond 3 6 6 = 1 ∧ Nat.rStirlingSecond 3 6 5 = 12 ∧
      Nat.rStirlingSecond 3 6 4 = 37 ∧ Nat.rStirlingSecond 3 6 3 = 27 ∧
      ∑ l ∈ Finset.range (2 + 2),
        (Nat.rStirlingSecond (5 - 2) (5 + 1) (5 - l + 1) : ℚ) *
          polyCauchySecond (-2) (5 - l) = 0 ∧
      shiftedPolyCauchyFirst 2 3 3 = 59 / 1800 ∧ shiftedPolyCauchyFirst 2 3 3 ≠ 0 ∧
      cycleBellPoly 1 (fun m ↦ Harmonic.genHarmonic 4 (m : ℝ)) = 25 / 12 ∧
      cycleBellPoly 1 (fun m ↦ Harmonic.genHarmonic 4 (m : ℝ)) ≠ 0 := by
  have hc1_5 : polyCauchyFirst (-2) 5 = -8 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, polyCauchyFirst_neg_natCast_eq_intCast]
    have h : (∑ m ∈ Finset.range 6, Nat.signedStirlingFirst 5 m * ((m + 1 : ℤ) ^ 2)) = -8 := by
      decide
    rw [h]; norm_num
  have hc1_4 : polyCauchyFirst (-2) 4 = 4 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, polyCauchyFirst_neg_natCast_eq_intCast]
    have h : (∑ m ∈ Finset.range 5, Nat.signedStirlingFirst 4 m * ((m + 1 : ℤ) ^ 2)) = 4 := by
      decide
    rw [h]; norm_num
  have hc1_3 : polyCauchyFirst (-2) 3 = -3 := by rw [polyCauchyFirst_three_right]; norm_num
  have hc2_5 : polyCauchySecond (-2) 5 = -1392 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, polyCauchySecond_neg_natCast_eq_intCast]
    have h : (∑ m ∈ Finset.range 6,
        (-1 : ℤ) ^ 5 * (Nat.stirlingFirst 5 m : ℤ) * ((m + 1 : ℤ) ^ 2)) = -1392 := by decide
    rw [h]; norm_num
  have hc2_4 : polyCauchySecond (-2) 4 = 244 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, polyCauchySecond_neg_natCast_eq_intCast]
    have h : (∑ m ∈ Finset.range 5,
        (-1 : ℤ) ^ 4 * (Nat.stirlingFirst 4 m : ℤ) * ((m + 1 : ℤ) ^ 2)) = 244 := by decide
    rw [h]; norm_num
  have hc2_3 : polyCauchySecond (-2) 3 = -51 := by rw [polyCauchySecond_three_right]; norm_num
  have hc2_2 : polyCauchySecond (-2) 2 = 13 := by rw [polyCauchySecond_two_right]; norm_num
  have hshift : shiftedPolyCauchyFirst 2 3 3 = 59 / 1800 := by
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := Finset.eq_of_veq rfl
    have hs31 : Nat.stirlingFirst 3 1 = 2 := by decide
    have hs32 : Nat.stirlingFirst 3 2 = 3 := by decide
    have hs33 : Nat.stirlingFirst 3 3 = 1 := by decide
    rw [shiftedPolyCauchyFirst_eq_sum_Icc 2 (by omega : 1 ≤ 3) 3, hIcc,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      hs31, hs32, hs33]; norm_num
  have hbell : cycleBellPoly 1 (fun m ↦ Harmonic.genHarmonic 4 (m : ℝ)) = 25 / 12 := by
    rw [cycleBellPoly_one, Harmonic.genHarmonic_succ, Harmonic.genHarmonic_succ,
      Harmonic.genHarmonic_succ, Harmonic.genHarmonic_succ, Harmonic.genHarmonic_zero_left]
    norm_num
  exact ⟨hc1_5, hc1_4, hc1_3, by decide, by decide, by decide,
    sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero (n := 5) (k := 2) (by omega),
    hc2_5, hc2_4, hc2_3, hc2_2, by decide, by decide, by decide, by decide,
    sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero (n := 5) (k := 2) (by omega),
    hshift, by rw [hshift]; norm_num, hbell, by rw [hbell]; norm_num⟩

end Papers.arxiv_2103_15291
