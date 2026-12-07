module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keneth Adrian Precillas Dagal, Jose Arnaldo
   Bebita Dris, "On the quantity $I(q^k) + I(n^2)$ where $q^k n^2$ is an odd perfect number --
   Part II", arXiv:2108.07697 (v2), https://arxiv.org/abs/2108.07697. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_07697.ClassicalBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deficiency Identities, GCD Formulas, and Lower Bounds for $I(n^2)$

Formalization of Section 2 and the first half of Section 3 of Dagal and Dris (`arXiv:2108.07697v2`),
covering:
* the deficiency-aliquot identity $D(q^k) D(n^2) = 2 s(q^k) s(n^2)$ and its closed form;
* the excess identity
  $3 - (I(q^k) + I(n^2)) = \frac{(q^k - 1)(q^{k+1} - 2 q^k + 1)}{q^k(q - 1)(q^{k+1} - 1)}$;
* the naive deficiency product bounds and why they do not improve $L(q)$ or $U(q)$;
* the GCD identity $\gcd(n^2, \sigma_1(n^2)) = q \sigma_1(n^2) - 2(q - 1) n^2$;
* the crucial observation
  $I(n^2) - \frac{2(q - 1)}{q} = \frac{I(n^2)}{q^{k+1}} =
  \frac{\sigma_1(n^2)}{q^k} \cdot \frac{1}{q n^2}$;
* the improved lower bounds for $I(n^2)$ (parameterized by $\rho$ and specialized to $\rho = 1$);
* rational and partial-fraction representations of $I(q^k) + I(n^2)$.

## Main declarations

- `IsOddPerfectDecomp.deficiency_mul_eq_two_mul_aliquotSum_mul`,
  `IsOddPerfectDecomp.commonValue_deficiency_aliquotSum`,
  `IsOddPerfectDecomp.three_sub_abundancySum_eq`.
- `IsOddPerfectDecomp.abundancySum_loose_bounds`,
  `IsOddPerfectDecomp.loose_bounds_weaker_than_classical`.
- `IsOddPerfectDecomp.gcd_sq_sigma_one_sq_eq`,
  `IsOddPerfectDecomp.abundancyIndex_sq_sub_eq`,
  `IsOddPerfectDecomp.abundancyIndex_sq_gt_of_lt_ratio`,
  `IsOddPerfectDecomp.abundancyIndex_sq_ge`,
  `IsOddPerfectDecomp.abundancyIndex_sq_gt`.
- `IsOddPerfectDecomp.abundancySum_eq_rat`,
  `IsOddPerfectDecomp.abundancySum_eq_partial_fraction`.

## Source correspondence

- `main.tex` (`arXiv:2108.07697v2`), Section 2 (lines 86--121) and
  Section 3 (lines 123--196): Lemma ``, Theorem ``,
  Lemma ``, Remark ``, Lemma
  ``, Corollary ``, and
  partial fraction identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07697

open Nat
open scoped ArithmeticFunction.sigma

namespace IsOddPerfectDecomp

variable {m q k n : ℕ}

/-- Integer deficiency-aliquot identity $D(q^k) D(n^2) = 2 s(q^k) s(n^2)$ for an odd perfect
decomposition $m = q^k n^2$. -/
theorem deficiency_mul_eq_two_mul_aliquotSum_mul_int (h : IsOddPerfectDecomp m q k n) :
    deficiency (q ^ k) * deficiency (n ^ 2) =
      2 * (aliquotSum (q ^ k) : ℤ) * (aliquotSum (n ^ 2) : ℤ) := by
  have hid := deficiency_mul_sub_eq (h.2.2.2.2.2.1.pow k 2)
  rw [← h.2.2.2.2.2.2, deficiency_eq_zero_of_perfect h.2.1, sub_zero] at hid
  exact hid

/-- Real deficiency-aliquot identity $D(q^k) D(n^2) = 2 s(q^k) s(n^2)$. -/
theorem deficiency_mul_eq_two_mul_aliquotSum_mul (h : IsOddPerfectDecomp m q k n) :
    (deficiency (q ^ k) : ℝ) * (deficiency (n ^ 2) : ℝ) =
      2 * (aliquotSum (q ^ k) : ℝ) * (aliquotSum (n ^ 2) : ℝ) := by
  exact_mod_cast h.deficiency_mul_eq_two_mul_aliquotSum_mul_int

/-- Closed form $(D(n^2) : \mathbb{R}) = \frac{2 n^2 (q^k - 1)}{q^{k+1} - 1}$ for $m = q^k n^2$. -/
theorem cast_deficiency_sq_eq (h : IsOddPerfectDecomp m q k n) :
    (deficiency (n ^ 2) : ℝ) =
      (2 * (n : ℝ) ^ 2 * ((q : ℝ) ^ k - 1)) / ((q : ℝ) ^ (k + 1) - 1) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqk1_gt1 : (1 : ℝ) < (q : ℝ) ^ (k + 1) := one_lt_pow₀ (by linarith) (by omega)
  have hqk1_ne : (q : ℝ) ^ (k + 1) - 1 ≠ 0 := by linarith
  have hsig_qk : (σ 1 (q ^ k) : ℝ) = ((q : ℝ) ^ (k + 1) - 1) / ((q : ℝ) - 1) := by
    have hcast : (((q - 1) * σ 1 (q ^ k) : ℕ) : ℝ) = ((q ^ (k + 1) - 1 : ℕ) : ℝ) :=
      congr_arg Nat.cast (Nat.mul_pred_sigma_one_prime_pow h.2.2.1 k)
    rw [Nat.cast_mul, Nat.cast_sub h.2.2.1.one_lt.le, Nat.cast_one,
      Nat.cast_sub (Nat.one_le_pow (k + 1) q h.2.2.1.pos), Nat.cast_pow, Nat.cast_one] at hcast
    rw [eq_div_iff hq1_ne]; linarith
  obtain ⟨h1, h2, h3, _⟩ := h.ratio_chain
  have hsqk_ne : (aliquotSum (q ^ k) : ℝ) ≠ 0 := by
    rw [cast_aliquotSum_prime_pow h.2.2.1 k]
    have hnum : (0 : ℝ) < (q : ℝ) ^ k - 1 := by
      have : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ (by linarith) (by have := h.one_le_k; omega)
      linarith
    exact (div_pos hnum (by linarith)).ne'
  have hdn2 : (deficiency (n ^ 2) : ℝ) =
      (2 * (n : ℝ) ^ 2 / (σ 1 (q ^ k) : ℝ)) * (aliquotSum (q ^ k) : ℝ) := by
    have h3' := h3.symm
    rw [div_eq_iff hsqk_ne] at h3'
    rw [h3', h2]
  rw [hdn2, hsig_qk, cast_aliquotSum_prime_pow h.2.2.1 k]
  field_simp [hq1_ne, hqk1_ne]

/-- Closed-form common value for $D(q^k) D(n^2) = 2 s(q^k) s(n^2)$:
$$D(q^k) D(n^2) = 2 s(q^k) s(n^2) =
\frac{2 n^2 (q^k - 1)(q^{k+1} - 2 q^k + 1)}{(q - 1)(q^{k+1} - 1)}.$$ -/
theorem commonValue_deficiency_aliquotSum (h : IsOddPerfectDecomp m q k n) :
    (deficiency (q ^ k) : ℝ) * (deficiency (n ^ 2) : ℝ) =
      2 * (aliquotSum (q ^ k) : ℝ) * (aliquotSum (n ^ 2) : ℝ) ∧
    2 * (aliquotSum (q ^ k) : ℝ) * (aliquotSum (n ^ 2) : ℝ) =
      (2 * (n : ℝ) ^ 2 * ((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (k + 1) - 2 * (q : ℝ) ^ k + 1)) /
        (((q : ℝ) - 1) * ((q : ℝ) ^ (k + 1) - 1)) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqk1_ne : (q : ℝ) ^ (k + 1) - 1 ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) ^ (k + 1) := one_lt_pow₀ (by linarith) (by omega)
    linarith
  refine ⟨h.deficiency_mul_eq_two_mul_aliquotSum_mul, ?_⟩
  rw [← h.deficiency_mul_eq_two_mul_aliquotSum_mul, cast_deficiency_prime_pow h.2.2.1 k,
    h.cast_deficiency_sq_eq]
  field_simp [hq1_ne, hqk1_ne]

/-- Excess formula for $I(q^k) + I(n^2)$:
$$3 - (I(q^k) + I(n^2)) =
\frac{(q^k - 1)(q^{k+1} - 2 q^k + 1)}{q^k (q - 1)(q^{k+1} - 1)}.$$ -/
theorem three_sub_abundancySum_eq (h : IsOddPerfectDecomp m q k n) :
    3 - (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) =
      (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (k + 1) - 2 * (q : ℝ) ^ k + 1)) /
        ((q : ℝ) ^ k * ((q : ℝ) - 1) * ((q : ℝ) ^ (k + 1) - 1)) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by linarith) k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := h.three_le_n; omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hn2_nat : 0 < n ^ 2 := pow_pos (by have := h.three_le_n; omega) 2
  have hs_qk : (aliquotSum (q ^ k) : ℝ) / (q : ℝ) ^ k = ((q ^ k).abundancyIndex : ℝ) - 1 := by
    simpa using cast_aliquotSum_div_eq (pow_pos h.2.2.1.pos k)
  have hs_n2 : (aliquotSum (n ^ 2) : ℝ) / (n : ℝ) ^ 2 = ((n ^ 2).abundancyIndex : ℝ) - 1 := by
    simpa using cast_aliquotSum_div_eq hn2_nat
  have hfrac : (2 * (aliquotSum (q ^ k) : ℝ) * (aliquotSum (n ^ 2) : ℝ)) /
      (2 * (q : ℝ) ^ k * (n : ℝ) ^ 2) =
      3 - (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) := by
    calc (2 * (aliquotSum (q ^ k) : ℝ) * (aliquotSum (n ^ 2) : ℝ)) /
            (2 * (q : ℝ) ^ k * (n : ℝ) ^ 2)
        = ((aliquotSum (q ^ k) : ℝ) / (q : ℝ) ^ k) *
            ((aliquotSum (n ^ 2) : ℝ) / (n : ℝ) ^ 2) := by
          field_simp [hqk_pos.ne', hn2_pos.ne']
      _ = (((q ^ k).abundancyIndex : ℝ) - 1) * (((n ^ 2).abundancyIndex : ℝ) - 1) := by
          rw [hs_qk, hs_n2]
      _ = ((q ^ k).abundancyIndex : ℝ) * ((n ^ 2).abundancyIndex : ℝ) -
            (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) + 1 := by ring
      _ = 3 - (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) := by
          rw [h.cast_abundancyIndex_mul_eq_two]; ring
  rw [← hfrac, h.commonValue_deficiency_aliquotSum.2]
  field_simp [hn_pos.ne', hn2_pos.ne', hqk_pos.ne', show (q : ℝ) - 1 ≠ 0 by linarith,
    show (q : ℝ) ^ (k + 1) - 1 ≠ 0 by
      have : (1 : ℝ) < (q : ℝ) ^ (k + 1) := one_lt_pow₀ (by linarith) (by omega)
      linarith]

/-- Bounds on $D(q^k)$:
$q^k \frac{q - 2}{q - 1} < (D(q^k) : \mathbb{R}) \le q^{k - 1} (q - 1)$. -/
theorem cast_deficiency_primePow_bounds (h : IsOddPerfectDecomp m q k n) :
    (q : ℝ) ^ k * (((q : ℝ) - 2) / ((q : ℝ) - 1)) < (deficiency (q ^ k) : ℝ) ∧
    (deficiency (q ^ k) : ℝ) ≤ (q : ℝ) ^ (k - 1) * ((q : ℝ) - 1) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by linarith) k
  have hdiv : (deficiency (q ^ k) : ℝ) = (q : ℝ) ^ k * (2 - ((q ^ k).abundancyIndex : ℝ)) := by
    have h0 := cast_deficiency_div_eq (pow_pos h.2.2.1.pos k)
    push_cast at h0
    rw [div_eq_iff hqk_pos.ne'] at h0
    linarith [mul_comm (deficiency (q ^ k) : ℝ) ((q : ℝ) ^ k)]
  obtain ⟨hlow, hhigh⟩ := h.abundancyIndex_primePow_bounds
  rw [hdiv]
  refine ⟨?_, ?_⟩
  · refine mul_lt_mul_of_pos_left ?_ hqk_pos
    have : 2 - (q : ℝ) / ((q : ℝ) - 1) = ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
      field_simp [show (q : ℝ) - 1 ≠ 0 by linarith]; ring
    linarith
  · have hk1 : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
      have : k - 1 + 1 = k := Nat.sub_add_cancel h.one_le_k
      conv_lhs => rw [← this, pow_succ]
    have hsub : 2 - ((q : ℝ) + 1) / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by
      field_simp [show (q : ℝ) ≠ 0 by linarith]; ring
    calc (q : ℝ) ^ k * (2 - ((q ^ k).abundancyIndex : ℝ))
        ≤ (q : ℝ) ^ k * (2 - ((q : ℝ) + 1) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hqk_pos.le
      _ = ((q : ℝ) ^ (k - 1) * (q : ℝ)) * (((q : ℝ) - 1) / (q : ℝ)) := by rw [hk1, hsub]
      _ = (q : ℝ) ^ (k - 1) * ((q : ℝ) - 1) := by
          field_simp [show (q : ℝ) ≠ 0 by linarith]

/-- Bounds on $D(n^2)$:
$\frac{2 n^2}{q + 1} \le (D(n^2) : \mathbb{R}) < \frac{2 n^2}{q}$. -/
theorem cast_deficiency_sq_bounds (h : IsOddPerfectDecomp m q k n) :
    (2 * (n : ℝ) ^ 2) / ((q : ℝ) + 1) ≤ (deficiency (n ^ 2) : ℝ) ∧
    (deficiency (n ^ 2) : ℝ) < (2 * (n : ℝ) ^ 2) / (q : ℝ) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (by have := h.three_le_n; omega))
  have hn2_nat : 0 < n ^ 2 := pow_pos (by have := h.three_le_n; omega) 2
  have hdiv : (deficiency (n ^ 2) : ℝ) = (n : ℝ) ^ 2 * (2 - ((n ^ 2).abundancyIndex : ℝ)) := by
    have h0 := cast_deficiency_div_eq hn2_nat
    push_cast at h0
    rw [div_eq_iff hn2_pos.ne'] at h0
    linarith [mul_comm (deficiency (n ^ 2) : ℝ) ((n : ℝ) ^ 2)]
  obtain ⟨hlow, hhigh⟩ := h.abundancyIndex_sq_bounds
  rw [hdiv]
  refine ⟨?_, ?_⟩
  · have hsub : 2 - 2 * (q : ℝ) / ((q : ℝ) + 1) = 2 / ((q : ℝ) + 1) := by
      field_simp [show (q : ℝ) + 1 ≠ 0 by linarith]; ring
    calc (2 * (n : ℝ) ^ 2) / ((q : ℝ) + 1)
        = (n : ℝ) ^ 2 * (2 / ((q : ℝ) + 1)) := by ring
      _ = (n : ℝ) ^ 2 * (2 - 2 * (q : ℝ) / ((q : ℝ) + 1)) := by rw [hsub]
      _ ≤ (n : ℝ) ^ 2 * (2 - ((n ^ 2).abundancyIndex : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hn2_pos.le
  · have hsub : 2 - 2 * ((q : ℝ) - 1) / (q : ℝ) = 2 / (q : ℝ) := by
      field_simp [show (q : ℝ) ≠ 0 by linarith]; ring
    calc (n : ℝ) ^ 2 * (2 - ((n ^ 2).abundancyIndex : ℝ))
        < (n : ℝ) ^ 2 * (2 - 2 * ((q : ℝ) - 1) / (q : ℝ)) :=
          mul_lt_mul_of_pos_left (by linarith) hn2_pos
      _ = (n : ℝ) ^ 2 * (2 / (q : ℝ)) := by rw [hsub]
      _ = (2 * (n : ℝ) ^ 2) / (q : ℝ) := by ring

/-- First-attempt bounds on $I(q^k) + I(n^2)$ obtained by multiplying the separate bounds on
$D(q^k)$ and $D(n^2)$:
$$3 - \frac{q - 1}{q^2} < (I(q^k) : \mathbb{R}) + (I(n^2) : \mathbb{R}) <
3 - \frac{q - 2}{(q - 1)(q + 1)}.$$ -/
theorem abundancySum_loose_bounds (h : IsOddPerfectDecomp m q k n) :
    3 - ((q : ℝ) - 1) / (q : ℝ) ^ 2 <
      ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ∧
    ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) <
      3 - ((q : ℝ) - 2) / (((q : ℝ) - 1) * ((q : ℝ) + 1)) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by linarith) k
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (by have := h.three_le_n; omega))
  have hn2_nat : 0 < n ^ 2 := pow_pos (by have := h.three_le_n; omega) 2
  obtain ⟨hdq_low, hdq_high⟩ := h.cast_deficiency_primePow_bounds
  obtain ⟨hdn_low, hdn_high⟩ := h.cast_deficiency_sq_bounds
  have hdq_pos : 0 < (deficiency (q ^ k) : ℝ) :=
    lt_trans (mul_pos hqk_pos (div_pos (by linarith) (by linarith))) hdq_low
  have hdn_pos : 0 < (deficiency (n ^ 2) : ℝ) :=
    lt_of_lt_of_le (div_pos (by positivity) (by linarith)) hdn_low
  have hprod_low : 2 * (q : ℝ) ^ k * (n : ℝ) ^ 2 *
      (((q : ℝ) - 2) / (((q : ℝ) - 1) * ((q : ℝ) + 1))) <
      (deficiency (q ^ k) : ℝ) * (deficiency (n ^ 2) : ℝ) := by
    have hlow_r_pos : 0 < (2 * (n : ℝ) ^ 2) / ((q : ℝ) + 1) := div_pos (by positivity) (by linarith)
    calc 2 * (q : ℝ) ^ k * (n : ℝ) ^ 2 *
            (((q : ℝ) - 2) / (((q : ℝ) - 1) * ((q : ℝ) + 1)))
        = ((q : ℝ) ^ k * (((q : ℝ) - 2) / ((q : ℝ) - 1))) *
            ((2 * (n : ℝ) ^ 2) / ((q : ℝ) + 1)) := by
          field_simp [show (q : ℝ) - 1 ≠ 0 by linarith, show (q : ℝ) + 1 ≠ 0 by linarith]
      _ < (deficiency (q ^ k) : ℝ) * ((2 * (n : ℝ) ^ 2) / ((q : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right hdq_low hlow_r_pos
      _ ≤ (deficiency (q ^ k) : ℝ) * (deficiency (n ^ 2) : ℝ) :=
          mul_le_mul_of_nonneg_left hdn_low hdq_pos.le
  have hprod_high : (deficiency (q ^ k) : ℝ) * (deficiency (n ^ 2) : ℝ) <
      2 * (q : ℝ) ^ k * (n : ℝ) ^ 2 * (((q : ℝ) - 1) / (q : ℝ) ^ 2) := by
    have hk1 : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
      have : k - 1 + 1 = k := Nat.sub_add_cancel h.one_le_k
      conv_lhs => rw [← this, pow_succ]
    have hhigh_l_pos : 0 < (q : ℝ) ^ (k - 1) * ((q : ℝ) - 1) :=
      mul_pos (pow_pos (by linarith) _) (by linarith)
    calc (deficiency (q ^ k) : ℝ) * (deficiency (n ^ 2) : ℝ)
        ≤ ((q : ℝ) ^ (k - 1) * ((q : ℝ) - 1)) * (deficiency (n ^ 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hdq_high hdn_pos.le
      _ < ((q : ℝ) ^ (k - 1) * ((q : ℝ) - 1)) * ((2 * (n : ℝ) ^ 2) / (q : ℝ)) :=
          mul_lt_mul_of_pos_left hdn_high hhigh_l_pos
      _ = 2 * ((q : ℝ) ^ (k - 1) * (q : ℝ)) * (n : ℝ) ^ 2 * (((q : ℝ) - 1) / (q : ℝ) ^ 2) := by
          field_simp [show (q : ℝ) ≠ 0 by linarith]
      _ = 2 * (q : ℝ) ^ k * (n : ℝ) ^ 2 * (((q : ℝ) - 1) / (q : ℝ) ^ 2) := by rw [← hk1]
  have hmid : ((deficiency (q ^ k) : ℝ) * (deficiency (n ^ 2) : ℝ)) /
      (2 * (q : ℝ) ^ k * (n : ℝ) ^ 2) =
      3 - (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) := by
    rw [h.deficiency_mul_eq_two_mul_aliquotSum_mul]
    have hs_qk : (aliquotSum (q ^ k) : ℝ) / (q : ℝ) ^ k = ((q ^ k).abundancyIndex : ℝ) - 1 := by
      simpa using cast_aliquotSum_div_eq (pow_pos h.2.2.1.pos k)
    have hs_n2 : (aliquotSum (n ^ 2) : ℝ) / (n : ℝ) ^ 2 = ((n ^ 2).abundancyIndex : ℝ) - 1 := by
      simpa using cast_aliquotSum_div_eq hn2_nat
    calc (2 * (aliquotSum (q ^ k) : ℝ) * (aliquotSum (n ^ 2) : ℝ)) /
            (2 * (q : ℝ) ^ k * (n : ℝ) ^ 2)
        = ((aliquotSum (q ^ k) : ℝ) / (q : ℝ) ^ k) *
            ((aliquotSum (n ^ 2) : ℝ) / (n : ℝ) ^ 2) := by
          field_simp [hqk_pos.ne', hn2_pos.ne']
      _ = 3 - (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) := by
          rw [hs_qk, hs_n2]; linear_combination h.cast_abundancyIndex_mul_eq_two
  have hden_pos : 0 < 2 * (q : ℝ) ^ k * (n : ℝ) ^ 2 := by positivity
  have hdiv_low : ((q : ℝ) - 2) / (((q : ℝ) - 1) * ((q : ℝ) + 1)) <
      3 - (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) := by
    rw [← hmid, lt_div_iff₀ hden_pos]; linarith
  have hdiv_high : 3 - (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) <
      ((q : ℝ) - 1) / (q : ℝ) ^ 2 := by
    rw [← hmid, div_lt_iff₀ hden_pos]; linarith
  exact ⟨by linarith, by linarith⟩

/-- For all $q \ge 5$, the naive deficiency bounds are strictly weaker than $L(q)$ and $U(q)$:
$$3 - \frac{q - 1}{q^2} < L(q) \quad\text{and}\quad U(q) < 3 - \frac{q - 2}{(q - 1)(q + 1)}.$$ -/
theorem loose_bounds_weaker_than_classical {q : ℝ} (hq : 5 ≤ q) :
    3 - (q - 1) / q ^ 2 < lowerBoundL q ∧
    upperBoundU q < 3 - (q - 2) / ((q - 1) * (q + 1)) := by
  rw [lowerBoundL_eq_three_sub (by linarith) (by linarith),
    upperBoundU_eq_three_sub (by linarith) (by linarith)]
  refine ⟨?_, ?_⟩
  · rw [sub_lt_sub_iff_left, div_lt_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  · rw [sub_lt_sub_iff_left, div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith

/-- Integer GCD identity for an odd perfect number $m = q^k n^2$:
$$\gcd(n^2, \sigma_1(n^2)) = q \sigma_1(n^2) - 2(q - 1) n^2.$$ -/
theorem gcd_sq_sigma_one_sq_eq (h : IsOddPerfectDecomp m q k n) :
    (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) =
      (q : ℤ) * (σ 1 (n ^ 2) : ℤ) - 2 * ((q : ℤ) - 1) * (n ^ 2 : ℤ) := by
  have hsig_n2 : (σ 1 (n ^ 2) : ℤ) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * ((q ^ k : ℕ) : ℤ) := by
    exact_mod_cast h.sigma_one_sq_eq_gcd_mul_prime_pow
  have h2n2 : (2 * (n ^ 2 : ℤ)) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (σ 1 (q ^ k) : ℤ) := by
    exact_mod_cast h.two_mul_sq_eq_gcd_mul_sigma_one_prime_pow
  have hsig_qk : ((q : ℤ) - 1) * (σ 1 (q ^ k) : ℤ) = (q : ℤ) ^ (k + 1) - 1 := by
    have hcast : (((q - 1) * σ 1 (q ^ k) : ℕ) : ℤ) = ((q ^ (k + 1) - 1 : ℕ) : ℤ) :=
      congr_arg Nat.cast (Nat.mul_pred_sigma_one_prime_pow h.2.2.1 k)
    rw [Nat.cast_mul, Nat.cast_sub h.2.2.1.one_lt.le, Nat.cast_one,
      Nat.cast_sub (Nat.one_le_pow (k + 1) q h.2.2.1.pos), Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  symm
  calc (q : ℤ) * (σ 1 (n ^ 2) : ℤ) - 2 * ((q : ℤ) - 1) * (n ^ 2 : ℤ)
      = (q : ℤ) * ((Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (q : ℤ) ^ k) -
          ((q : ℤ) - 1) * ((Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (σ 1 (q ^ k) : ℤ)) := by
        rw [hsig_n2, Nat.cast_pow, ← h2n2]; ring
    _ = (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) *
          ((q : ℤ) ^ (k + 1) - ((q : ℤ) - 1) * (σ 1 (q ^ k) : ℤ)) := by
        rw [pow_succ]; ring
    _ = (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) := by
        rw [hsig_qk]; ring

/-- Crucial identity relating $I(n^2) - \frac{2(q - 1)}{q}$ and $\frac{\sigma_1(n^2)}{q^k}$:
$$I(n^2) - \frac{2(q - 1)}{q} = \frac{I(n^2)}{q^{k+1}} =
\frac{\sigma_1(n^2)}{q^k} \cdot \frac{1}{q n^2}.$$ -/
theorem abundancyIndex_sq_sub_eq (h : IsOddPerfectDecomp m q k n) :
    ((n ^ 2).abundancyIndex : ℝ) - 2 * ((q : ℝ) - 1) / (q : ℝ) =
      ((n ^ 2).abundancyIndex : ℝ) / (q : ℝ) ^ (k + 1) ∧
    ((n ^ 2).abundancyIndex : ℝ) / (q : ℝ) ^ (k + 1) =
      ((σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) * (1 / ((q : ℝ) * (n : ℝ) ^ 2)) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hqk_ne : (q : ℝ) ^ k ≠ 0 := pow_ne_zero k hq_ne
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := h.three_le_n; omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hIn2 : ((n ^ 2).abundancyIndex : ℝ) = (σ 1 (n ^ 2) : ℝ) / (n : ℝ) ^ 2 := by
    rw [Nat.abundancyIndex_eq_sigma_one_div]; push_cast; rfl
  have hgcd_r : (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℝ) =
      (q : ℝ) * (σ 1 (n ^ 2) : ℝ) - 2 * ((q : ℝ) - 1) * (n : ℝ) ^ 2 := by
    exact_mod_cast h.gcd_sq_sigma_one_sq_eq
  obtain ⟨h1, h2, _, _⟩ := h.ratio_chain
  have hratio : (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ) = (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℝ) :=
    h1.trans h2
  refine ⟨?_, ?_⟩
  · rw [hIn2]
    have hdiv_qn2 : ((σ 1 (n ^ 2) : ℝ) / (n : ℝ) ^ 2) - 2 * ((q : ℝ) - 1) / (q : ℝ) =
        ((q : ℝ) * (σ 1 (n ^ 2) : ℝ) - 2 * ((q : ℝ) - 1) * (n : ℝ) ^ 2) /
          ((q : ℝ) * (n : ℝ) ^ 2) := by
      field_simp [hq_ne, hn_pos.ne', hn2_pos.ne']
    rw [hdiv_qn2, ← hgcd_r, ← hratio, pow_succ]
    field_simp [hq_ne, hn2_pos.ne', hqk_ne]
    ring
  · rw [hIn2, pow_succ]
    field_simp [hq_ne, hn2_pos.ne', hqk_ne]
    ring

/-- Parameterized lower bound for $I(n^2)$: for any real $\rho < \frac{\sigma_1(n^2)}{q^k}$,
$$I(n^2) > \frac{2(q - 1)}{q} + \frac{\rho}{q n^2}.$$ -/
theorem abundancyIndex_sq_gt_of_lt_ratio (h : IsOddPerfectDecomp m q k n) {ρ : ℝ}
    (hρ : ρ < (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) :
    2 * ((q : ℝ) - 1) / (q : ℝ) + ρ / ((q : ℝ) * (n : ℝ) ^ 2) <
      ((n ^ 2).abundancyIndex : ℝ) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (by have := h.three_le_n; omega))
  have hqn2_pos : 0 < (q : ℝ) * (n : ℝ) ^ 2 := by positivity
  obtain ⟨e1, e2⟩ := h.abundancyIndex_sq_sub_eq
  have hid : ((n ^ 2).abundancyIndex : ℝ) - 2 * ((q : ℝ) - 1) / (q : ℝ) =
      ((σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) / ((q : ℝ) * (n : ℝ) ^ 2) := by
    rw [e1, e2]; ring
  have hlt : ρ / ((q : ℝ) * (n : ℝ) ^ 2) <
      ((σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) / ((q : ℝ) * (n : ℝ) ^ 2) :=
    div_lt_div_of_pos_right hρ hqn2_pos
  linarith

/-- Unconditional non-strict lower bound $I(n^2) \ge \frac{2(q - 1)}{q} + \frac{1}{q n^2}$
obtained from the unconditional divisibility $q^k \mid \sigma_1(n^2)$. -/
theorem abundancyIndex_sq_ge (h : IsOddPerfectDecomp m q k n) :
    2 * ((q : ℝ) - 1) / (q : ℝ) + 1 / ((q : ℝ) * (n : ℝ) ^ 2) ≤
      ((n ^ 2).abundancyIndex : ℝ) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (by have := h.three_le_n; omega))
  have hqn2_pos : 0 < (q : ℝ) * (n : ℝ) ^ 2 := by positivity
  obtain ⟨e1, e2⟩ := h.abundancyIndex_sq_sub_eq
  have hid : ((n ^ 2).abundancyIndex : ℝ) - 2 * ((q : ℝ) - 1) / (q : ℝ) =
      ((σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) / ((q : ℝ) * (n : ℝ) ^ 2) := by
    rw [e1, e2]; ring
  have hle : 1 / ((q : ℝ) * (n : ℝ) ^ 2) ≤
      ((σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ)) / ((q : ℝ) * (n : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right h.one_le_sigma_one_sq_div_prime_pow hqn2_pos.le
  linarith

/-- Unconditional strict lower bound $I(n^2) > \frac{2(q - 1)}{q} + \frac{1}{q n^2}$
when $k = 1$. -/
theorem abundancyIndex_sq_gt_of_k_eq_one (h : IsOddPerfectDecomp m q k n) (hk : k = 1) :
    2 * ((q : ℝ) - 1) / (q : ℝ) + 1 / ((q : ℝ) * (n : ℝ) ^ 2) <
      ((n ^ 2).abundancyIndex : ℝ) := by
  refine h.abundancyIndex_sq_gt_of_lt_ratio ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr h.2.2.1.pos
  have hlt : (q : ℝ) < (σ 1 (n ^ 2) : ℝ) := by
    exact_mod_cast h.prime_lt_sigma_one_sq_of_k_eq_one hk
  rw [hk, pow_one, lt_div_iff₀ hq_pos, one_mul]
  exact hlt

/-- Strict lower bound $I(n^2) > \frac{2(q - 1)}{q} + \frac{1}{q n^2}$ (Dris 2012). -/
theorem abundancyIndex_sq_gt (h : IsOddPerfectDecomp m q k n) :
    2 * ((q : ℝ) - 1) / (q : ℝ) + 1 / ((q : ℝ) * (n : ℝ) ^ 2) <
      ((n ^ 2).abundancyIndex : ℝ) :=
  h.abundancyIndex_sq_gt_of_lt_ratio h.one_lt_sigma_one_sq_div_prime_pow

/-- Rational-function form of $I(q^k) + I(n^2)$:
$$I(q^k) + I(n^2) =
\frac{3 q^{2k+2} - 4 q^{2k+1} + 2 q^{2k} - 2 q^{k+1} + 1}{q^k (q - 1)(q^{k+1} - 1)}.$$ -/
theorem abundancySum_eq_rat (h : IsOddPerfectDecomp m q k n) :
    ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) =
      (3 * (q : ℝ) ^ (2 * k + 2) - 4 * (q : ℝ) ^ (2 * k + 1) + 2 * (q : ℝ) ^ (2 * k) -
        2 * (q : ℝ) ^ (k + 1) + 1) /
        ((q : ℝ) ^ k * ((q : ℝ) - 1) * ((q : ℝ) ^ (k + 1) - 1)) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hqk_ne : (q : ℝ) ^ k ≠ 0 := pow_ne_zero k (by linarith)
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqk1_ne : (q : ℝ) ^ (k + 1) - 1 ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) ^ (k + 1) := one_lt_pow₀ (by linarith) (by omega)
    linarith
  have h3 := h.three_sub_abundancySum_eq
  have hp1 : (q : ℝ) ^ (2 * k + 1) = (q : ℝ) ^ k * (q : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (q : ℝ) ^ (2 * k + 2) = (q : ℝ) ^ (k + 1) * (q : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hp0 : (q : ℝ) ^ (2 * k) = (q : ℝ) ^ k * (q : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hp_succ : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ k * (q : ℝ) := pow_succ (q : ℝ) k
  have hsum : ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) =
      3 - (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (k + 1) - 2 * (q : ℝ) ^ k + 1)) /
        ((q : ℝ) ^ k * ((q : ℝ) - 1) * ((q : ℝ) ^ (k + 1) - 1)) := by
    linarith
  rw [hsum]
  field_simp [hqk_ne, hq1_ne, hqk1_ne]
  rw [hp1, hp2, hp0, hp_succ]
  ring

/-- Partial-fraction form of $I(q^k) + I(n^2)$:
$$I(q^k) + I(n^2) = \frac{3q^2 - 4q + 2}{q(q - 1)} +
\frac{2(q - 1)}{q(q^{k+1} - 1)} - \frac{1}{q^k (q - 1)}.$$ -/
theorem abundancySum_eq_partial_fraction (h : IsOddPerfectDecomp m q k n) :
    ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) =
      (3 * (q : ℝ) ^ 2 - 4 * (q : ℝ) + 2) / ((q : ℝ) * ((q : ℝ) - 1)) +
        (2 * ((q : ℝ) - 1)) / ((q : ℝ) * ((q : ℝ) ^ (k + 1) - 1)) -
        1 / ((q : ℝ) ^ k * ((q : ℝ) - 1)) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hqk_ne : (q : ℝ) ^ k ≠ 0 := pow_ne_zero k hq_ne
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqk1_ne : (q : ℝ) ^ (k + 1) - 1 ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) ^ (k + 1) := one_lt_pow₀ (by linarith) (by omega)
    linarith
  have hp_succ : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ k * (q : ℝ) := pow_succ (q : ℝ) k
  have hp1 : (q : ℝ) ^ (2 * k + 1) = (q : ℝ) ^ k * (q : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (q : ℝ) ^ (2 * k + 2) = (q : ℝ) ^ (k + 1) * (q : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hp0 : (q : ℝ) ^ (2 * k) = (q : ℝ) ^ k * (q : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [h.abundancySum_eq_rat]
  field_simp [hq_ne, hqk_ne, hq1_ne, hqk1_ne]
  rw [hp1, hp2, hp0, hp_succ]
  ring

end IsOddPerfectDecomp

end Papers.arxiv_2108_07697

end
