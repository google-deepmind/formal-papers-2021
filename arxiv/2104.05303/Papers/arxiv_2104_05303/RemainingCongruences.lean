module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinchin Drema, Nipen Saikia, "Arithmetic
   Properties For $(r,s)$-Regular Partition Functions With Distinct Parts", arXiv:2104.05303 (v2),
   https://arxiv.org/abs/2104.05303. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05303.PrimeExtraction
public import Papers.arxiv_2104_05303.QuintupleAndDissections
public import Papers.arxiv_2104_05303.TwoDissectionsFiveSeven

/-!
# Congruences Modulo 2 for $(2, 7)$-, $(4, 5)$-, and $(4, 9)$-Regular Distinct Partitions

Formalization in Lean with standard axioms of the generating-function $2$-dissections, infinite
families of parity congruences, and non-vacuity / generalized pentagonal witnesses for the
$(2, 7)$-, $(4, 5)$-, and $(4, 9)$-regular partition functions into distinct parts, for Rinchin
Drema and Nipen Saikia, *"Arithmetic Properties For $(r,s)$-Regular Partition Functions With
Distinct Parts"* (`arXiv:2104.05303v2`).

## Main declarations

* `(2, 7)`-regular (Section 4): `regDistinctSeries_two_seven_mod_two`,
  `dissect_two_one_regDistinctSeries_two_seven_mod_two`, `thm5_eq_f1`, `thm5_eq_f2`,
  `thm5_eq_f1a`, `thm5_eq_f2a`, `thm5`, and `thm5_nonvacuous_witness`.
* `(4, 5)`-regular (Section 5): `regDistinctSeries_four_five_two_dissection`,
  `dissect_two_zero_regDistinctSeries_four_five`,
  `dissect_two_zero_regDistinctSeries_four_five_mod_two`, `thm7_eq_c3`, `thm7_eq_c4`, `thm7`,
  `thm8_eq_c1`, `thm8_eq_c2`, `thm8`, and `thm8_nonvacuous_witness`.
* `(4, 9)`-regular (Section 6): `regDistinctSeries_four_nine_two_dissection`,
  `dissect_two_one_regDistinctSeries_four_nine_mod_two`, `thm9_eq_i1`–`thm9_eq_i5`, `thm9`,
  `regDistinctCount_four_nine_pow_four_mod_two`, and `thm9_generalized_pentagonal_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.05303v2`, Sections 1, 4–6):

* Section 1 (`\ref{thm5}`, `\eqref{f1}`–`\eqref{f2a}`) and Section 4
  (`\eqref{s20}`–`\eqref{jk1}`): `regDistinctSeries_two_seven_mod_two`,
  `dissect_two_one_regDistinctSeries_two_seven_mod_two`, `thm5_eq_f1`, `thm5_eq_f2`,
  `thm5_eq_f1a`, `thm5_eq_f2a`, `thm5`, `thm5_nonvacuous_witness`.
* Section 1 (`\ref{thm7}`, `\eqref{c3}`–`\eqref{c4}`, and `\ref{thm8}`, `\eqref{c1}`–`\eqref{c2}`)
  and Section 5 (`\eqref{s29}`–`\eqref{s35}`): `regDistinctSeries_four_five_two_dissection`,
  `dissect_two_zero_regDistinctSeries_four_five`,
  `dissect_two_zero_regDistinctSeries_four_five_mod_two`, `thm7_eq_c3`, `thm7_eq_c4`, `thm7`,
  `thm8_eq_c1`, `thm8_eq_c2`, `thm8`, `thm8_nonvacuous_witness`.
* Section 1 (`\ref{thm9}`, `\eqref{i1}`–`\eqref{i5}`) and Section 6 (`\eqref{s36}`–`\eqref{s45}`):
  `regDistinctSeries_four_nine_two_dissection`,
  `dissect_two_one_regDistinctSeries_four_nine_mod_two`, `thm9_eq_i1`,
  `dissect_six_one_regDistinctSeries_four_nine_mod_two`,
  `dissect_six_one_regDistinctSeries_four_nine_two_dissect_mod_two`,
  `dissect_twelve_seven_regDistinctSeries_four_nine_mod_two`, `thm9_eq_i2`,
  `dissect_twentyFour_seven_regDistinctSeries_four_nine_mod_two`,
  `regDistinctCount_four_nine_twentyFour_add_seven_mod_two`,
  `regDistinctCount_four_nine_pow_four_mod_two`, `thm9_eq_i3`,
  `dissect_twelve_one_regDistinctSeries_four_nine_mod_two`, `thm9_eq_i4`, `thm9_eq_i5`, `thm9`,
  `thm9_generalized_pentagonal_witness`.

## Formalization Notes

In `arXiv:2104.05303v2`, Theorem 1.7 (`\eqref{i5}`) refers to "pentagonal number", which denotes
a generalized pentagonal number $k(3k - 1)/2$ ($k \in \mathbb{Z}$) as witnessed at $n = 2$ by
`thm9_generalized_pentagonal_witness` (see `Papers/arxiv_2104_05303/Defs.lean`).
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2104_05303

section SharedHelpers

private lemma nat_modEq_zero_of_dissect_mod_two (r s M R n : ℕ)
    (h : SeriesModEq 2 (PowerSeries.dissect M R (regDistinctSeries ℤ r s)) 0) :
    regDistinctCount r s (M * n + R) ≡ 0 [MOD 2] := by
  have hc := h.coeff n
  rw [PowerSeries.coeff_dissect, map_zero, coeff_regDistinctSeries] at hc
  exact Int.natCast_modEq_iff.mp hc

private lemma legendreSym_eleven_neg_fourteen :
    @legendreSym 11 ⟨by decide⟩ (-14 : ℤ) = -1 := by
  rw [@legendreSym.eq_neg_one_iff 11 ⟨by decide⟩]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

private lemma legendreSym_eleven_neg_five :
    @legendreSym 11 ⟨by decide⟩ (-5 : ℤ) = -1 := by
  rw [@legendreSym.eq_neg_one_iff 11 ⟨by decide⟩]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

private lemma mod_two_of_prime_gt_two {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact hodd

private lemma pow_even_mod_four_of_odd {p : ℕ} (hp : p % 2 = 1) (α : ℕ) :
    p ^ (2 * α) % 4 = 1 := by
  have hp2 : p ^ 2 % 4 = 1 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
    have h4 : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
    omega
  rw [pow_mul, Nat.pow_mod, hp2, one_pow, Nat.one_mod]

private lemma four_dvd_five_mul_pow_even_sub_one {p : ℕ} (hp : p % 2 = 1) (α : ℕ) :
    4 ∣ 5 * p ^ (2 * α) - 1 := by
  have hmod := pow_even_mod_four_of_odd hp α
  have hp1 : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ (by omega)
  omega

private lemma two_dvd_pow_sub_one_of_odd {a : ℕ} (ha : a % 2 = 1) (k : ℕ) : 2 ∣ a ^ k - 1 := by
  have hmod : a ^ k % 2 = 1 := by rw [Nat.pow_mod, ha, one_pow, Nat.one_mod]
  have ha1 : 1 ≤ a ^ k := Nat.one_le_pow _ _ (by omega)
  omega

private lemma step_shift_div_four {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (a uv c α : ℕ)
    (hc : c % 4 = 1) (hprod : a * uv = c * 6) :
    (c * p ^ (2 * α) - 1) / 4 + a * p ^ (2 * α) * (uv * ((p ^ 2 - 1) / 24)) =
      (c * p ^ (2 * (α + 1)) - 1) / 4 := by
  have hp_odd : p % 2 = 1 := mod_two_of_prime_gt_two hp (by omega)
  have hp1 : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ (by omega)
  have hp2_pos : 1 ≤ p ^ 2 := by nlinarith
  have hmod : (c * p ^ (2 * α)) % 4 = 1 := by
    rw [Nat.mul_mod, hc, pow_even_mod_four_of_odd hp_odd α]
  have h4r : 4 * ((c * p ^ (2 * α) - 1) / 4) + 1 = c * p ^ (2 * α) := by
    have h4 : 4 ∣ c * p ^ (2 * α) - 1 := by have := Nat.mul_pos (by omega : 0 < c) hp1; omega
    have := Nat.mul_div_cancel' h4; omega
  have h24q : 24 * ((p ^ 2 - 1) / 24) + 1 = p ^ 2 := by
    have := Nat.mul_div_cancel' (twentyFour_dvd_sq_sub_one hp hp5); omega
  have h4_eq :
      4 * ((c * p ^ (2 * α) - 1) / 4 + a * p ^ (2 * α) * (uv * ((p ^ 2 - 1) / 24))) + 1 =
        c * p ^ (2 * (α + 1)) := by
    calc
      4 * ((c * p ^ (2 * α) - 1) / 4 + a * p ^ (2 * α) * (uv * ((p ^ 2 - 1) / 24))) + 1
        = (4 * ((c * p ^ (2 * α) - 1) / 4) + 1) +
            4 * (a * uv) * p ^ (2 * α) * ((p ^ 2 - 1) / 24) := by ring
      _ = c * p ^ (2 * α) * (24 * ((p ^ 2 - 1) / 24) + 1) := by rw [h4r, hprod]; ring
      _ = c * p ^ (2 * (α + 1)) := by rw [h24q, Nat.mul_add, pow_add]; ring
  omega

private lemma step_shift_div_two {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (α : ℕ) :
    (p ^ (2 * α) - 1) / 2 + 2 * p ^ (2 * α) * ((1 + 5) * ((p ^ 2 - 1) / 24)) =
      (p ^ (2 * (α + 1)) - 1) / 2 := by
  have hp_odd : p % 2 = 1 := mod_two_of_prime_gt_two hp (by omega)
  have hp1 : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ (by omega)
  have hp2_pos : 1 ≤ p ^ 2 := by nlinarith
  have h2r : 2 * ((p ^ (2 * α) - 1) / 2) + 1 = p ^ (2 * α) := by
    have := Nat.mul_div_cancel' (two_dvd_pow_sub_one_of_odd hp_odd (2 * α)); omega
  have h24q : 24 * ((p ^ 2 - 1) / 24) + 1 = p ^ 2 := by
    have := Nat.mul_div_cancel' (twentyFour_dvd_sq_sub_one hp hp5); omega
  have h2_eq :
      2 * ((p ^ (2 * α) - 1) / 2 + 2 * p ^ (2 * α) * ((1 + 5) * ((p ^ 2 - 1) / 24))) + 1 =
        p ^ (2 * (α + 1)) := by
    calc
      2 * ((p ^ (2 * α) - 1) / 2 + 2 * p ^ (2 * α) * ((1 + 5) * ((p ^ 2 - 1) / 24))) + 1
        = (2 * ((p ^ (2 * α) - 1) / 2) + 1) + p ^ (2 * α) * (24 * ((p ^ 2 - 1) / 24)) := by ring
      _ = p ^ (2 * α) * (24 * ((p ^ 2 - 1) / 24) + 1) := by rw [h2r]; ring
      _ = p ^ (2 * (α + 1)) := by rw [h24q, Nat.mul_add, pow_add]
  omega

end SharedHelpers

/-! ### 1. Parity Congruences for $(2, 7)$-Regular Distinct Partitions -/

section SectionTwoSeven

/-- Modulo-$2$ generating-function congruence `A_{2, 7}(X) ≡ f_1 f_7 / f_2 (mod 2)`. -/
theorem regDistinctSeries_two_seven_mod_two :
    SeriesModEq 2 (regDistinctSeries ℤ 2 7)
      (eulerProd ℤ 1 * eulerProd ℤ 7 * Ring.inverse (eulerProd ℤ 2)) := by
  rw [regDistinctSeries_two_seven, seriesModEq_iff_map_zmod]
  have u1 := isUnit_eulerProd (ZMod 2) one_ne_zero
  have u2 := isUnit_eulerProd (ZMod 2) (NeZero.ne 2)
  have uL : IsUnit (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 14 ^ 2) :=
    (u1.mul (isUnit_eulerProd (ZMod 2) (NeZero.ne 4))).mul
      ((isUnit_eulerProd (ZMod 2) (NeZero.ne 14)).pow 2)
  simp only [map_mul, map_pow, map_eulerProd,
    map_ringInverse_of_isUnit _ ((isUnit_eulerProd ℤ one_ne_zero).mul
      (isUnit_eulerProd ℤ (NeZero.ne 4)) |>.mul ((isUnit_eulerProd ℤ (NeZero.ne 14)).pow 2)),
    map_ringInverse_of_isUnit _ (isUnit_eulerProd ℤ (NeZero.ne 2))]
  refine (uL.mul u2).mul_right_cancel ?_
  set D := eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 14 ^ 2
  calc
    eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 7 * eulerProd (ZMod 2) 28 *
        Ring.inverse D * (D * eulerProd (ZMod 2) 2)
      = eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 7 * eulerProd (ZMod 2) 28 *
          eulerProd (ZMod 2) 2 := by
        rw [mul_assoc, ← mul_assoc (Ring.inverse D), Ring.inverse_mul_cancel _ uL, one_mul]
    _ = eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 7 * eulerProd (ZMod 2) 14 ^ 2 *
          eulerProd (ZMod 2) 1 ^ 2 := by
        rw [eulerProd_zmod_two_sq 14, eulerProd_zmod_two_sq 1]
    _ = eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 7 *
          (eulerProd (ZMod 2) 2 * Ring.inverse (eulerProd (ZMod 2) 2)) *
          (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 14 ^ 2) := by
        rw [Ring.mul_inverse_cancel _ u2]; ring
    _ = eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 7 * Ring.inverse (eulerProd (ZMod 2) 2) *
          (D * eulerProd (ZMod 2) 2) := by
        dsimp only [D]; rw [eulerProd_zmod_two_sq 2]; ring

/-- Base-case $(2, 1)$-dissection congruence `dissect 2 1 (A_{2, 7}(X)) ≡ f_1 f_{14} (mod 2)`. -/
theorem dissect_two_one_regDistinctSeries_two_seven_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 2 1 (regDistinctSeries ℤ 2 7))
      (eulerProd ℤ 1 * eulerProd ℤ 14) := by
  have h1 := regDistinctSeries_two_seven_mod_two.dissect 2 1
  have hinv : Ring.inverse (eulerProd ℤ 2) =
      PowerSeries.expand 2 (NeZero.ne 2) (Ring.inverse (eulerProd ℤ 1)) := by
    rw [show eulerProd ℤ 2 = PowerSeries.expand 2 (NeZero.ne 2) (eulerProd ℤ 1) by
        rw [expand_eulerProd, Nat.mul_one],
      expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_eulerProd ℤ one_ne_zero)]
  rw [hinv, PowerSeries.dissect_mul_expand (NeZero.ne 2) (by decide : 1 < 2),
    dissect_two_one_eulerProd_one_mul_seven] at h1
  refine h1.trans ?_
  rw [seriesModEq_iff_map_zmod]
  have u1 := isUnit_eulerProd (ZMod 2) one_ne_zero
  simp only [map_neg, map_mul, map_eulerProd,
    map_ringInverse_of_isUnit _ (isUnit_eulerProd ℤ one_ne_zero)]
  refine u1.mul_right_cancel ?_
  set P := eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 14
  have hneg : -P = P := by
    ext n; simp only [map_neg]
    exact (by decide : ∀ x : ZMod 2, -x = x) _
  calc
    -(eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 14) * Ring.inverse (eulerProd (ZMod 2) 1) *
        eulerProd (ZMod 2) 1
      = -(eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 14 *
          (Ring.inverse (eulerProd (ZMod 2) 1) * eulerProd (ZMod 2) 1)) := by ring
    _ = -P := by rw [Ring.inverse_mul_cancel _ u1, mul_one, ← eulerProd_zmod_two_sq 1]
    _ = eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 14 * eulerProd (ZMod 2) 1 := by
        rw [hneg]; dsimp only [P]; ring

/-- First prime-power series congruence modulo $2$ for $a_{2, 7}(n)$. -/
theorem thm5_eq_f1 :
    ∀ {p : ℕ} [Fact p.Prime], 7 < p → legendreSym p (-14) = -1 → ∀ α : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (2 * p ^ (2 * α)) ((5 * p ^ (2 * α) - 1) / 4)
          (regDistinctSeries ℤ 2 7))
        (eulerProd ℤ 1 * eulerProd ℤ 14) := by
  intro p hp_fact hp7 hleg α
  have hp : Nat.Prime p := Fact.out
  induction α with
  | zero => simpa using dissect_two_one_regDistinctSeries_two_seven_mod_two
  | succ α ih =>
    have hstep := dissect_prime_sq_eulerProd_mul_step (p := p) (u := 1) (v := 14) (by omega)
      (by simpa using hleg) ih
    rw [show 2 * p ^ (2 * α) * p ^ 2 = 2 * p ^ (2 * (α + 1)) by
        rw [Nat.mul_assoc, ← pow_add, Nat.mul_add],
      step_shift_div_four hp (by omega) 2 (1 + 14) 5 α (by decide) (by decide)] at hstep
    exact hstep

/-- First prime-power arithmetic-progression parity vanishing for $a_{2, 7}(n)$. -/
theorem thm5_eq_f2 :
    ∀ {p : ℕ} [Fact p.Prime], 7 < p → legendreSym p (-14) = -1 →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ α n : ℕ,
        regDistinctCount 2 7
          (2 * p ^ (2 * α + 1) * (p * n + j) + (5 * p ^ (2 * α + 2) - 1) / 4) ≡ 0 [MOD 2] := by
  intro p hp_fact hp7 hleg j hj1 hjp α n
  have hp : Nat.Prime p := Fact.out
  have hstep := coeff_prime_sq_mul_add_mod_eq_zero_of_dissect (p := p) (u := 1) (v := 14)
    (by omega) (by simpa using hleg) hj1 hjp (thm5_eq_f1 hp7 hleg α) n
  have h1 : 2 * p ^ (2 * α) * p = 2 * p ^ (2 * α + 1) := by rw [Nat.mul_assoc, ← pow_succ]
  have h2 : (5 * p ^ (2 * α) - 1) / 4 + 2 * p ^ (2 * α) * ((1 + 14) * ((p ^ 2 - 1) / 24)) =
      (5 * p ^ (2 * α + 2) - 1) / 4 := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      step_shift_div_four hp (by omega) 2 (1 + 14) 5 α (by decide) (by decide)
  rw [h1, h2, coeff_regDistinctSeries] at hstep
  exact Int.natCast_modEq_iff.mp hstep

/-- Second prime-power series congruence modulo $2$ for $a_{2, 7}(n)$. -/
theorem thm5_eq_f1a :
    ∀ {p : ℕ} [Fact p.Prime], 7 < p → legendreSym p (-14) = -1 → ∀ α : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (14 * p ^ (2 * α)) ((21 * p ^ (2 * α) - 1) / 4)
          (regDistinctSeries ℤ 2 7))
        (eulerProd ℤ 2 * eulerProd ℤ 7) := by
  intro p hp_fact hp7 hleg α
  have hp : Nat.Prime p := Fact.out
  have hp_odd : p % 2 = 1 := mod_two_of_prime_gt_two hp (by omega)
  have hd := (thm5_eq_f1 hp7 hleg α).dissect 7 2
  rw [dissect_dissect] at hd
  have h2 : (5 * p ^ (2 * α) - 1) / 4 + 2 * p ^ (2 * α) * 2 = (21 * p ^ (2 * α) - 1) / 4 := by
    have hp1 : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ (by omega)
    have h4r : 4 * ((5 * p ^ (2 * α) - 1) / 4) + 1 = 5 * p ^ (2 * α) := by
      have := Nat.mul_div_cancel' (four_dvd_five_mul_pow_even_sub_one hp_odd α); omega
    omega
  have hrhs : PowerSeries.dissect 7 2 (eulerProd ℤ 1 * eulerProd ℤ 14) =
      -(eulerProd ℤ 2 * eulerProd ℤ 7) := by
    rw [show eulerProd ℤ 14 = PowerSeries.expand 7 (NeZero.ne 7) (eulerProd ℤ 2) by
        rw [expand_eulerProd],
      PowerSeries.dissect_mul_expand (NeZero.ne 7) (by decide : 2 < 7),
      dissect_seven_two_eulerProd_one]
    ring
  rw [show 2 * p ^ (2 * α) * 7 = 14 * p ^ (2 * α) by ring, h2, hrhs] at hd
  exact hd.trans (seriesModEq_two_neg_self _)

/-- Second prime-power arithmetic-progression parity vanishing for $a_{2, 7}(n)$. -/
theorem thm5_eq_f2a :
    ∀ {p : ℕ} [Fact p.Prime], 7 < p → legendreSym p (-14) = -1 →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ α n : ℕ,
        regDistinctCount 2 7
          (14 * p ^ (2 * α + 1) * (p * n + j) + (21 * p ^ (2 * α + 2) - 1) / 4) ≡ 0 [MOD 2] := by
  intro p hp_fact hp7 hleg j hj1 hjp α n
  have hp : Nat.Prime p := Fact.out
  have hstep := coeff_prime_sq_mul_add_mod_eq_zero_of_dissect (p := p) (u := 2) (v := 7)
    (by omega) (by simpa using hleg) hj1 hjp (thm5_eq_f1a hp7 hleg α) n
  have h1 : 14 * p ^ (2 * α) * p = 14 * p ^ (2 * α + 1) := by rw [Nat.mul_assoc, ← pow_succ]
  have h2 : (21 * p ^ (2 * α) - 1) / 4 + 14 * p ^ (2 * α) * ((2 + 7) * ((p ^ 2 - 1) / 24)) =
      (21 * p ^ (2 * α + 2) - 1) / 4 := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      step_shift_div_four hp (by omega) 14 (2 + 7) 21 α (by decide) (by decide)
  rw [h1, h2, coeff_regDistinctSeries] at hstep
  exact Int.natCast_modEq_iff.mp hstep

/-- Bundled parity congruences modulo $2$ for $a_{2, 7}(n)$ when $p > 7$ is prime and
$\left(\frac{-14}{p}\right) = -1$. -/
theorem thm5 :
    ∀ {p : ℕ} [Fact p.Prime], 7 < p → legendreSym p (-14) = -1 →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ α : ℕ,
        SeriesModEq 2
          (PowerSeries.dissect (2 * p ^ (2 * α)) ((5 * p ^ (2 * α) - 1) / 4)
            (regDistinctSeries ℤ 2 7))
          (eulerProd ℤ 1 * eulerProd ℤ 14) ∧
        (∀ n : ℕ, regDistinctCount 2 7
          (2 * p ^ (2 * α + 1) * (p * n + j) + (5 * p ^ (2 * α + 2) - 1) / 4) ≡ 0 [MOD 2]) ∧
        SeriesModEq 2
          (PowerSeries.dissect (14 * p ^ (2 * α)) ((21 * p ^ (2 * α) - 1) / 4)
            (regDistinctSeries ℤ 2 7))
          (eulerProd ℤ 2 * eulerProd ℤ 7) ∧
        (∀ n : ℕ, regDistinctCount 2 7
          (14 * p ^ (2 * α + 1) * (p * n + j) + (21 * p ^ (2 * α + 2) - 1) / 4) ≡
            0 [MOD 2]) :=
  fun hp7 hleg _ hj1 hjp α ↦
    ⟨thm5_eq_f1 hp7 hleg α, thm5_eq_f2 hp7 hleg hj1 hjp α,
     thm5_eq_f1a hp7 hleg α, thm5_eq_f2a hp7 hleg hj1 hjp α⟩

/-- Non-vacuity witness for $(2, 7)$-regular parity congruences at
$(p, \alpha, j) = (11, 0, 1)$. -/
theorem thm5_nonvacuous_witness :
    Nat.Prime 11 ∧ 7 < 11 ∧ @legendreSym 11 ⟨by decide⟩ (-14) = -1 ∧
      1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 11 - 1 ∧
      SeriesModEq 2
        (PowerSeries.dissect (2 * 11 ^ (2 * 0)) ((5 * 11 ^ (2 * 0) - 1) / 4)
          (regDistinctSeries ℤ 2 7))
        (eulerProd ℤ 1 * eulerProd ℤ 14) ∧
      (∀ n : ℕ, regDistinctCount 2 7
        (2 * 11 ^ (2 * 0 + 1) * (11 * n + 1) + (5 * 11 ^ (2 * 0 + 2) - 1) / 4) ≡
          0 [MOD 2]) ∧
      SeriesModEq 2
        (PowerSeries.dissect (14 * 11 ^ (2 * 0)) ((21 * 11 ^ (2 * 0) - 1) / 4)
          (regDistinctSeries ℤ 2 7))
        (eulerProd ℤ 2 * eulerProd ℤ 7) ∧
      (∀ n : ℕ, regDistinctCount 2 7
        (14 * 11 ^ (2 * 0 + 1) * (11 * n + 1) + (21 * 11 ^ (2 * 0 + 2) - 1) / 4) ≡
          0 [MOD 2]) := by
  obtain ⟨hf1, hf2, hf1a, hf2a⟩ :=
    @thm5 11 ⟨by decide⟩ (by decide) legendreSym_eleven_neg_fourteen 1 (by decide) (by decide) 0
  exact ⟨by decide, by decide, legendreSym_eleven_neg_fourteen, by decide, by decide,
    hf1, hf2, hf1a, hf2a⟩

end SectionTwoSeven

/-! ### 2. Parity Congruences for $(4, 5)$-Regular Distinct Partitions -/

section SectionFourFive

/-- Exact $2$-dissection of the generating series `regDistinctSeries R 4 5`. -/
theorem regDistinctSeries_four_five_two_dissection (R : Type*) [CommRing R] :
    regDistinctSeries R 4 5 =
      eulerProd R 4 * eulerProd R 20 * Ring.inverse (eulerProd R 2 * eulerProd R 10) +
        PowerSeries.X *
          (eulerProd R 4 ^ 4 * eulerProd R 40 ^ 2 *
            Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 8 ^ 2 * eulerProd R 20 ^ 2)) := by
  have u {k : ℕ} (hk : k ≠ 0) := isUnit_eulerProd R hk
  set D0 := eulerProd R 1 * eulerProd R 8 * eulerProd R 10 * eulerProd R 20
  set D1 := eulerProd R 2 * eulerProd R 10
  set D2 := eulerProd R 2 ^ 2 * eulerProd R 8 ^ 2 * eulerProd R 20 ^ 2
  set D3 := eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40
  have uL : IsUnit D0 := ((u one_ne_zero).mul (u (NeZero.ne 8))).mul (u (NeZero.ne 10)) |>.mul
    (u (NeZero.ne 20))
  have uA : IsUnit D1 := (u (NeZero.ne 2)).mul (u (NeZero.ne 10))
  have uB : IsUnit D2 :=
    (((u (NeZero.ne 2)).pow 2).mul ((u (NeZero.ne 8)).pow 2)).mul ((u (NeZero.ne 20)).pow 2)
  have uD : IsUnit D3 := (((u (NeZero.ne 2)).pow 3).mul (u (NeZero.ne 8))).mul
    (u (NeZero.ne 20)) |>.mul (u (NeZero.ne 40))
  refine (uL.mul uD).mul_right_cancel ?_
  calc
    regDistinctSeries R 4 5 * (D0 * D3)
      = (regDistinctSeries R 4 5 * D0) * D3 := by ring
    _ = eulerProd R 2 * eulerProd R 4 * eulerProd R 40 * (eulerProd R 5 * D3) := by
        rw [regDistinctSeries_four_five_mul R]; ring
    _ = eulerProd R 2 * eulerProd R 4 * eulerProd R 40 *
          (eulerProd R 1 * (eulerProd R 2 * eulerProd R 8 ^ 2 * eulerProd R 20 ^ 3 +
            PowerSeries.X * (eulerProd R 4 ^ 3 * eulerProd R 10 * eulerProd R 40 ^ 2))) := by
        rw [two_dissection_eulerProd_five_div_one_mul R]
    _ = eulerProd R 1 * eulerProd R 2 ^ 2 * eulerProd R 4 * eulerProd R 8 ^ 2 *
          eulerProd R 20 ^ 3 * eulerProd R 40 * (D1 * Ring.inverse D1) +
        PowerSeries.X * (eulerProd R 1 * eulerProd R 2 * eulerProd R 4 ^ 4 * eulerProd R 10 *
          eulerProd R 40 ^ 3) * (D2 * Ring.inverse D2) := by
        rw [Ring.mul_inverse_cancel _ uA, Ring.mul_inverse_cancel _ uB]; ring
    _ = (eulerProd R 4 * eulerProd R 20 * Ring.inverse D1 +
          PowerSeries.X * (eulerProd R 4 ^ 4 * eulerProd R 40 ^ 2 * Ring.inverse D2)) *
          (D0 * D3) := by
        dsimp only [D0, D1, D2, D3]; ring

/-- Even $2$-dissection of `regDistinctSeries R 4 5`:
`dissect 2 0 (A_{4, 5}(X)) = f_2 f_{10} / (f_1 f_5)`. -/
theorem dissect_two_zero_regDistinctSeries_four_five (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (regDistinctSeries R 4 5) =
      eulerProd R 2 * eulerProd R 10 * Ring.inverse (eulerProd R 1 * eulerProd R 5) := by
  refine PowerSeries.dissect_two_zero_of_eq
    (h := eulerProd R 2 ^ 4 * eulerProd R 20 ^ 2 *
      Ring.inverse (eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2 * eulerProd R 10 ^ 2)) ?_
  rw [regDistinctSeries_four_five_two_dissection]
  have u {k : ℕ} (hk : k ≠ 0) := isUnit_eulerProd R hk
  have uA : IsUnit (eulerProd R 1 * eulerProd R 5) := (u one_ne_zero).mul (u (NeZero.ne 5))
  have uB : IsUnit (eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2 * eulerProd R 10 ^ 2) :=
    (((u one_ne_zero).pow 2).mul ((u (NeZero.ne 4)).pow 2)).mul ((u (NeZero.ne 10)).pow 2)
  simp only [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) uA,
    expand_ringInverse_of_isUnit (NeZero.ne 2) uB]

/-- Base-case $(2, 0)$-dissection congruence `dissect 2 0 (A_{4, 5}(X)) ≡ f_1 f_5 (mod 2)`. -/
theorem dissect_two_zero_regDistinctSeries_four_five_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 2 0 (regDistinctSeries ℤ 4 5))
      (eulerProd ℤ 1 * eulerProd ℤ 5) := by
  rw [dissect_two_zero_regDistinctSeries_four_five, seriesModEq_iff_map_zmod]
  have u15 : IsUnit (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5) :=
    (isUnit_eulerProd (ZMod 2) one_ne_zero).mul (isUnit_eulerProd (ZMod 2) (NeZero.ne 5))
  simp only [map_mul, map_eulerProd,
    map_ringInverse_of_isUnit _ ((isUnit_eulerProd ℤ one_ne_zero).mul
      (isUnit_eulerProd ℤ (NeZero.ne 5)))]
  refine u15.mul_right_cancel ?_
  calc
    eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 10 *
        Ring.inverse (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5) *
        (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5)
      = eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 10 := by
        rw [mul_assoc, Ring.inverse_mul_cancel _ u15, mul_one]
    _ = eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 5 ^ 2 := by
        rw [eulerProd_zmod_two_sq 1, eulerProd_zmod_two_sq 5]
    _ = eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5 *
          (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5) := by ring

/-- Inductive $5$-adic series congruence modulo $2$ for $a_{4, 5}(n)$. -/
theorem thm7_eq_c3 :
    ∀ α : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (2 * 5 ^ α) ((5 ^ α - 1) / 2) (regDistinctSeries ℤ 4 5))
        (eulerProd ℤ 1 * eulerProd ℤ 5) := by
  intro α
  induction α with
  | zero => simpa using dissect_two_zero_regDistinctSeries_four_five_mod_two
  | succ α ih =>
    have hd := ih.dissect 5 1
    rw [dissect_dissect] at hd
    have h2 : (5 ^ α - 1) / 2 + 2 * 5 ^ α * 1 = (5 ^ (α + 1) - 1) / 2 := by
      have hdvd := two_dvd_pow_sub_one_of_odd (a := 5) (by decide) α
      have hpos1 : 1 ≤ 5 ^ α := Nat.one_le_pow _ _ (by decide)
      have h2eq : 2 * ((5 ^ α - 1) / 2 + 2 * 5 ^ α * 1) = 5 ^ (α + 1) - 1 := by
        rw [mul_add, Nat.mul_div_cancel' hdvd, pow_succ]; omega
      rw [← h2eq, Nat.mul_div_cancel_left _ (by decide)]
    have hrhs : PowerSeries.dissect 5 1 (eulerProd ℤ 1 * eulerProd ℤ 5) =
        -(eulerProd ℤ 1 * eulerProd ℤ 5) := by
      conv_lhs =>
        rw [show eulerProd ℤ 5 = PowerSeries.expand 5 (NeZero.ne 5) (eulerProd ℤ 1) by
            rw [expand_eulerProd],
          PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide : 1 < 5),
          dissect_five_one_eulerProd_one]
      ring
    rw [show 2 * 5 ^ α * 5 = 2 * 5 ^ (α + 1) by rw [Nat.mul_assoc, ← pow_succ], h2, hrhs] at hd
    exact hd.trans (seriesModEq_two_neg_self _)

/-- $5$-adic arithmetic-progression parity vanishing for $a_{4, 5}(n)$ with $w \in \{13, 17\}$. -/
theorem thm7_eq_c4 :
    ∀ {w : ℕ}, w ∈ ({13, 17} : Finset ℕ) → ∀ α n : ℕ,
      regDistinctCount 4 5 (2 * 5 ^ (α + 1) * n + (w * 5 ^ α - 1) / 2) ≡ 0 [MOD 2] := by
  have aux : ∀ r, r < 5 → PowerSeries.dissect 5 r (eulerProd ℤ 1) = 0 → ∀ α n : ℕ,
      regDistinctCount 4 5 (2 * 5 ^ (α + 1) * n + ((4 * r + 1) * 5 ^ α - 1) / 2) ≡
        0 [MOD 2] := fun r hr hdis α n ↦ by
    have hd := (thm7_eq_c3 α).dissect 5 r
    rw [dissect_dissect,
      show eulerProd ℤ 5 = PowerSeries.expand 5 (NeZero.ne 5) (eulerProd ℤ 1) by
        rw [expand_eulerProd],
      PowerSeries.dissect_mul_expand (NeZero.ne 5) hr, hdis, zero_mul] at hd
    have h1 : 2 * 5 ^ α * 5 = 2 * 5 ^ (α + 1) := by rw [Nat.mul_assoc, ← pow_succ]
    have h2 : (5 ^ α - 1) / 2 + 2 * 5 ^ α * r = ((4 * r + 1) * 5 ^ α - 1) / 2 := by
      have hdvd := two_dvd_pow_sub_one_of_odd (a := 5) (by decide) α
      have hpos1 : 1 ≤ 5 ^ α := Nat.one_le_pow _ _ (by decide)
      have h2eq : 2 * ((5 ^ α - 1) / 2 + 2 * 5 ^ α * r) = (4 * r + 1) * 5 ^ α - 1 := by
        rw [mul_add, Nat.mul_div_cancel' hdvd]
        have hmul : 2 * (2 * 5 ^ α * r) + 5 ^ α = (4 * r + 1) * 5 ^ α := by ring
        omega
      rw [← h2eq, Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, h2] at hd
    exact nat_modEq_zero_of_dissect_mod_two 4 5 (2 * 5 ^ (α + 1)) (((4 * r + 1) * 5 ^ α - 1) / 2)
      n hd
  intro w hw α n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact aux 3 (by decide) (dissect_five_three_eulerProd_one ℤ) α n
  · exact aux 4 (by decide) (dissect_five_four_eulerProd_one ℤ) α n

/-- Bundled $5$-adic parity congruences modulo $2$ for $a_{4, 5}(n)$. -/
theorem thm7 :
    ∀ {w : ℕ}, w ∈ ({13, 17} : Finset ℕ) → ∀ α : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (2 * 5 ^ α) ((5 ^ α - 1) / 2) (regDistinctSeries ℤ 4 5))
        (eulerProd ℤ 1 * eulerProd ℤ 5) ∧
      (∀ n : ℕ, regDistinctCount 4 5 (2 * 5 ^ (α + 1) * n + (w * 5 ^ α - 1) / 2) ≡ 0 [MOD 2]) :=
  fun hw α ↦ ⟨thm7_eq_c3 α, thm7_eq_c4 hw α⟩

/-- Prime-power series congruence modulo $2$ for $a_{4, 5}(n)$ when $p > 5$ and
$\left(\frac{-5}{p}\right) = -1$. -/
theorem thm8_eq_c1 :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-5) = -1 → ∀ α : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (2 * p ^ (2 * α)) ((p ^ (2 * α) - 1) / 2) (regDistinctSeries ℤ 4 5))
        (eulerProd ℤ 1 * eulerProd ℤ 5) := by
  intro p hp_fact hp5 hleg α
  have hp : Nat.Prime p := Fact.out
  induction α with
  | zero => simpa using dissect_two_zero_regDistinctSeries_four_five_mod_two
  | succ α ih =>
    have hstep := dissect_prime_sq_eulerProd_mul_step (p := p) (u := 1) (v := 5) (by omega)
      (by simpa using hleg) ih
    rw [show 2 * p ^ (2 * α) * p ^ 2 = 2 * p ^ (2 * (α + 1)) by
        rw [Nat.mul_assoc, ← pow_add, Nat.mul_add],
      step_shift_div_two hp (by omega) α] at hstep
    exact hstep

/-- Prime-power arithmetic-progression parity vanishing for $a_{4, 5}(n)$. -/
theorem thm8_eq_c2 :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-5) = -1 →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ α n : ℕ,
        regDistinctCount 4 5
          (2 * p ^ (2 * α + 1) * (p * n + j) + (p ^ (2 * α + 2) - 1) / 2) ≡ 0 [MOD 2] := by
  intro p hp_fact hp5 hleg j hj1 hjp α n
  have hp : Nat.Prime p := Fact.out
  have hstep := coeff_prime_sq_mul_add_mod_eq_zero_of_dissect (p := p) (u := 1) (v := 5)
    (by omega) (by simpa using hleg) hj1 hjp (thm8_eq_c1 hp5 hleg α) n
  have h1 : 2 * p ^ (2 * α) * p = 2 * p ^ (2 * α + 1) := by rw [Nat.mul_assoc, ← pow_succ]
  have h2 : (p ^ (2 * α) - 1) / 2 + 2 * p ^ (2 * α) * ((1 + 5) * ((p ^ 2 - 1) / 24)) =
      (p ^ (2 * α + 2) - 1) / 2 := by
    simpa only [Nat.mul_add, Nat.mul_one] using step_shift_div_two hp (by omega) α
  rw [h1, h2, coeff_regDistinctSeries] at hstep
  exact Int.natCast_modEq_iff.mp hstep

/-- Bundled prime-power parity congruences modulo $2$ for $a_{4, 5}(n)$ when $p > 5$ is prime and
$\left(\frac{-5}{p}\right) = -1$. -/
theorem thm8 :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-5) = -1 →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ α : ℕ,
        SeriesModEq 2
          (PowerSeries.dissect (2 * p ^ (2 * α)) ((p ^ (2 * α) - 1) / 2)
            (regDistinctSeries ℤ 4 5))
          (eulerProd ℤ 1 * eulerProd ℤ 5) ∧
        (∀ n : ℕ, regDistinctCount 4 5
          (2 * p ^ (2 * α + 1) * (p * n + j) + (p ^ (2 * α + 2) - 1) / 2) ≡ 0 [MOD 2]) :=
  fun hp5 hleg _ hj1 hjp α ↦ ⟨thm8_eq_c1 hp5 hleg α, thm8_eq_c2 hp5 hleg hj1 hjp α⟩

/-- Non-vacuity witness for $(4, 5)$-regular parity congruences at
$(p, \alpha, j) = (11, 0, 1)$. -/
theorem thm8_nonvacuous_witness :
    Nat.Prime 11 ∧ 5 < 11 ∧ @legendreSym 11 ⟨by decide⟩ (-5) = -1 ∧
      1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 11 - 1 ∧
      SeriesModEq 2
        (PowerSeries.dissect (2 * 11 ^ (2 * 0)) ((11 ^ (2 * 0) - 1) / 2)
          (regDistinctSeries ℤ 4 5))
        (eulerProd ℤ 1 * eulerProd ℤ 5) ∧
      (∀ n : ℕ, regDistinctCount 4 5
        (2 * 11 ^ (2 * 0 + 1) * (11 * n + 1) + (11 ^ (2 * 0 + 2) - 1) / 2) ≡ 0 [MOD 2]) := by
  obtain ⟨hc1, hc2⟩ :=
    @thm8 11 ⟨by decide⟩ (by decide) legendreSym_eleven_neg_five 1 (by decide) (by decide) 0
  exact ⟨by decide, by decide, legendreSym_eleven_neg_five, by decide, by decide, hc1, hc2⟩

end SectionFourFive

/-! ### 3. Parity Congruences for $(4, 9)$-Regular Distinct Partitions -/

section SectionFourNine

/-- Exact $2$-dissection of the generating series `regDistinctSeries R 4 9`. -/
theorem regDistinctSeries_four_nine_two_dissection (R : Type*) [CommRing R] :
    regDistinctSeries R 4 9 =
      eulerProd R 4 * eulerProd R 12 ^ 3 * eulerProd R 72 *
          Ring.inverse (eulerProd R 2 * eulerProd R 6 * eulerProd R 8 * eulerProd R 36 ^ 2) +
        PowerSeries.X *
          (eulerProd R 4 ^ 3 * eulerProd R 6 * eulerProd R 72 *
            Ring.inverse
              (eulerProd R 2 ^ 2 * eulerProd R 8 * eulerProd R 12 * eulerProd R 18)) := by
  have u {k : ℕ} (hk : k ≠ 0) := isUnit_eulerProd R hk
  set D0 := eulerProd R 1 * eulerProd R 8 * eulerProd R 18 * eulerProd R 36
  set D1 := eulerProd R 2 * eulerProd R 6 * eulerProd R 8 * eulerProd R 36 ^ 2
  set D2 := eulerProd R 2 ^ 2 * eulerProd R 8 * eulerProd R 12 * eulerProd R 18
  set D3 := eulerProd R 2 ^ 3 * eulerProd R 6 * eulerProd R 12 * eulerProd R 36
  have uL : IsUnit D0 := ((u one_ne_zero).mul (u (NeZero.ne 8))).mul (u (NeZero.ne 18)) |>.mul
    (u (NeZero.ne 36))
  have uA : IsUnit D1 := ((u (NeZero.ne 2)).mul (u (NeZero.ne 6))).mul (u (NeZero.ne 8)) |>.mul
    ((u (NeZero.ne 36)).pow 2)
  have uB : IsUnit D2 := (((u (NeZero.ne 2)).pow 2).mul (u (NeZero.ne 8))).mul
    (u (NeZero.ne 12)) |>.mul (u (NeZero.ne 18))
  have uD : IsUnit D3 := (((u (NeZero.ne 2)).pow 3).mul (u (NeZero.ne 6))).mul
    (u (NeZero.ne 12)) |>.mul (u (NeZero.ne 36))
  refine (uL.mul uD).mul_right_cancel ?_
  calc
    regDistinctSeries R 4 9 * (D0 * D3)
      = (regDistinctSeries R 4 9 * D0) * D3 := by ring
    _ = eulerProd R 2 * eulerProd R 4 * eulerProd R 72 * (eulerProd R 9 * D3) := by
        rw [regDistinctSeries_four_nine_mul R]; ring
    _ = eulerProd R 2 * eulerProd R 4 * eulerProd R 72 *
          (eulerProd R 1 * (eulerProd R 2 * eulerProd R 12 ^ 4 * eulerProd R 18 +
            PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 6 ^ 2 * eulerProd R 36 ^ 2))) := by
        rw [two_dissection_eulerProd_nine_div_one_mul R]
    _ = eulerProd R 1 * eulerProd R 2 ^ 2 * eulerProd R 4 * eulerProd R 12 ^ 4 *
          eulerProd R 18 * eulerProd R 72 * (D1 * Ring.inverse D1) +
        PowerSeries.X * (eulerProd R 1 * eulerProd R 2 * eulerProd R 4 ^ 3 *
          eulerProd R 6 ^ 2 * eulerProd R 36 ^ 2 * eulerProd R 72) * (D2 * Ring.inverse D2) := by
        rw [Ring.mul_inverse_cancel _ uA, Ring.mul_inverse_cancel _ uB]; ring
    _ = (eulerProd R 4 * eulerProd R 12 ^ 3 * eulerProd R 72 * Ring.inverse D1 +
          PowerSeries.X * (eulerProd R 4 ^ 3 * eulerProd R 6 * eulerProd R 72 *
            Ring.inverse D2)) * (D0 * D3) := by
        dsimp only [D0, D1, D2, D3]; ring

/-- Odd $2$-dissection congruence `dissect 2 1 (A_{4, 9}(X)) ≡ f_9^3 / f_3 (mod 2)`. -/
theorem dissect_two_one_regDistinctSeries_four_nine_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 2 1 (regDistinctSeries ℤ 4 9))
      (eulerProd ℤ 9 ^ 3 * Ring.inverse (eulerProd ℤ 3)) := by
  have hd : PowerSeries.dissect 2 1 (regDistinctSeries ℤ 4 9) =
      eulerProd ℤ 2 ^ 3 * eulerProd ℤ 3 * eulerProd ℤ 36 *
        Ring.inverse (eulerProd ℤ 1 ^ 2 * eulerProd ℤ 4 * eulerProd ℤ 6 * eulerProd ℤ 9) := by
    refine PowerSeries.dissect_two_one_of_eq
      (g := eulerProd ℤ 2 * eulerProd ℤ 6 ^ 3 * eulerProd ℤ 36 *
        Ring.inverse (eulerProd ℤ 1 * eulerProd ℤ 3 * eulerProd ℤ 4 * eulerProd ℤ 18 ^ 2)) ?_
    rw [regDistinctSeries_four_nine_two_dissection]
    have u {k : ℕ} (hk : k ≠ 0) := isUnit_eulerProd ℤ hk
    have uA : IsUnit (eulerProd ℤ 1 * eulerProd ℤ 3 * eulerProd ℤ 4 * eulerProd ℤ 18 ^ 2) :=
      (((u one_ne_zero).mul (u (NeZero.ne 3))).mul (u (NeZero.ne 4))).mul
        ((u (NeZero.ne 18)).pow 2)
    have uB : IsUnit (eulerProd ℤ 1 ^ 2 * eulerProd ℤ 4 * eulerProd ℤ 6 * eulerProd ℤ 9) :=
      ((((u one_ne_zero).pow 2).mul (u (NeZero.ne 4))).mul (u (NeZero.ne 6))).mul
        (u (NeZero.ne 9))
    simp only [map_mul, map_pow, expand_eulerProd,
      expand_ringInverse_of_isUnit (NeZero.ne 2) uA,
      expand_ringInverse_of_isUnit (NeZero.ne 2) uB]
  rw [hd, seriesModEq_iff_map_zmod]
  have u {k : ℕ} (hk : k ≠ 0) := isUnit_eulerProd (ZMod 2) hk
  set D := eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 4 *
    eulerProd (ZMod 2) 6 * eulerProd (ZMod 2) 9
  have uD : IsUnit D :=
    ((((u one_ne_zero).pow 2).mul (u (NeZero.ne 4))).mul (u (NeZero.ne 6))).mul (u (NeZero.ne 9))
  simp only [map_mul, map_pow, map_eulerProd,
    map_ringInverse_of_isUnit _ ((((isUnit_eulerProd ℤ one_ne_zero).pow 2).mul
      (isUnit_eulerProd ℤ (NeZero.ne 4))).mul (isUnit_eulerProd ℤ (NeZero.ne 6)) |>.mul
      (isUnit_eulerProd ℤ (NeZero.ne 9))),
    map_ringInverse_of_isUnit _ (isUnit_eulerProd ℤ (NeZero.ne 3))]
  refine (uD.mul (u (NeZero.ne 3))).mul_right_cancel ?_
  have hf2 : eulerProd (ZMod 2) 2 = eulerProd (ZMod 2) 1 ^ 2 := by rw [← eulerProd_zmod_two_sq 1]
  have hf4 : eulerProd (ZMod 2) 4 = eulerProd (ZMod 2) 1 ^ 4 := by
    rw [← eulerProd_zmod_two_sq 2, hf2]; ring
  have hf6 : eulerProd (ZMod 2) 6 = eulerProd (ZMod 2) 3 ^ 2 := by rw [← eulerProd_zmod_two_sq 3]
  have hf18 : eulerProd (ZMod 2) 18 = eulerProd (ZMod 2) 9 ^ 2 := by
    rw [← eulerProd_zmod_two_sq 9]
  have hf36 : eulerProd (ZMod 2) 36 = eulerProd (ZMod 2) 9 ^ 4 := by
    rw [← eulerProd_zmod_two_sq 18, hf18]; ring
  calc
    eulerProd (ZMod 2) 2 ^ 3 * eulerProd (ZMod 2) 3 * eulerProd (ZMod 2) 36 *
        Ring.inverse D * (D * eulerProd (ZMod 2) 3)
      = eulerProd (ZMod 2) 1 ^ 6 * eulerProd (ZMod 2) 3 ^ 2 * eulerProd (ZMod 2) 9 ^ 4 := by
        rw [mul_assoc, ← mul_assoc (Ring.inverse D), Ring.inverse_mul_cancel _ uD, one_mul,
          hf2, hf36]
        ring
    _ = eulerProd (ZMod 2) 9 ^ 3 * (eulerProd (ZMod 2) 3 * Ring.inverse (eulerProd (ZMod 2) 3)) *
          (eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 1 ^ 4 * eulerProd (ZMod 2) 3 ^ 2 *
            eulerProd (ZMod 2) 9) := by
        rw [Ring.mul_inverse_cancel _ (u (NeZero.ne 3))]; ring
    _ = eulerProd (ZMod 2) 9 ^ 3 * Ring.inverse (eulerProd (ZMod 2) 3) *
          (D * eulerProd (ZMod 2) 3) := by
        dsimp only [D]; rw [hf4, hf6]; ring

private lemma eulerProd_nine_cube_div_three_eq_expand :
    eulerProd ℤ 9 ^ 3 * Ring.inverse (eulerProd ℤ 3) =
      PowerSeries.expand 3 (NeZero.ne 3) (eulerProd ℤ 3 ^ 3 * Ring.inverse (eulerProd ℤ 1)) := by
  rw [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd ℤ one_ne_zero),
    expand_eulerProd]
  rfl

/-- Arithmetic-progression parity vanishing $a_{4, 9}(6n + w_1) \equiv 0 \pmod{2}$ for
$w_1 \in \{3, 5\}$. -/
theorem thm9_eq_i1 :
    ∀ {w₁ : ℕ}, w₁ ∈ ({3, 5} : Finset ℕ) → ∀ n : ℕ,
      regDistinctCount 4 9 (6 * n + w₁) ≡ 0 [MOD 2] := by
  have aux : ∀ r, 0 < r → r < 3 →
      ∀ n : ℕ, regDistinctCount 4 9 (6 * n + (1 + 2 * r)) ≡ 0 [MOD 2] := fun r hr0 hr3 n ↦ by
    have hd := dissect_two_one_regDistinctSeries_four_nine_mod_two.dissect 3 r
    rw [dissect_dissect, eulerProd_nine_cube_div_three_eq_expand,
      PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3) hr0 hr3] at hd
    exact nat_modEq_zero_of_dissect_mod_two 4 9 6 (1 + 2 * r) n hd
  intro w₁ hw n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact aux 1 (by decide) (by decide) n
  · exact aux 2 (by decide) (by decide) n

/-- $(6, 1)$-dissection congruence `dissect 6 1 (A_{4, 9}(X)) ≡ f_3^3 / f_1 (mod 2)`. -/
theorem dissect_six_one_regDistinctSeries_four_nine_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 6 1 (regDistinctSeries ℤ 4 9))
      (eulerProd ℤ 3 ^ 3 * Ring.inverse (eulerProd ℤ 1)) := by
  have hd := dissect_two_one_regDistinctSeries_four_nine_mod_two.dissect 3 0
  rw [dissect_dissect, eulerProd_nine_cube_div_three_eq_expand,
    PowerSeries.dissect_expand_zero] at hd
  exact hd

/-- $2$-dissected $(6, 1)$-dissection congruence modulo $2$ for $A_{4, 9}(X)$. -/
theorem dissect_six_one_regDistinctSeries_four_nine_two_dissect_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 6 1 (regDistinctSeries ℤ 4 9))
      (eulerProd ℤ 4 ^ 3 * eulerProd ℤ 6 ^ 2 *
          Ring.inverse (eulerProd ℤ 2 ^ 2 * eulerProd ℤ 12) +
        PowerSeries.X * (eulerProd ℤ 12 ^ 3 * Ring.inverse (eulerProd ℤ 4))) := by
  simpa only [two_dissection_eulerProd_three_cube_div_one] using
    dissect_six_one_regDistinctSeries_four_nine_mod_two

/-- $(12, 7)$-dissection congruence `dissect 12 7 (A_{4, 9}(X)) ≡ f_6^3 / f_2 (mod 2)`. -/
theorem dissect_twelve_seven_regDistinctSeries_four_nine_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 12 7 (regDistinctSeries ℤ 4 9))
      (eulerProd ℤ 6 ^ 3 * Ring.inverse (eulerProd ℤ 2)) := by
  have hd := dissect_six_one_regDistinctSeries_four_nine_mod_two.dissect 2 1
  rw [dissect_dissect, dissect_two_one_eulerProd_three_cube_div_one] at hd
  exact hd

private lemma eulerProd_six_cube_div_two_eq_expand :
    eulerProd ℤ 6 ^ 3 * Ring.inverse (eulerProd ℤ 2) =
      PowerSeries.expand 2 (NeZero.ne 2) (eulerProd ℤ 3 ^ 3 * Ring.inverse (eulerProd ℤ 1)) := by
  rw [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_eulerProd ℤ one_ne_zero),
    expand_eulerProd]
  rfl

/-- Arithmetic-progression parity vanishing $a_{4, 9}(24n + 19) \equiv 0 \pmod{2}$. -/
theorem thm9_eq_i2 :
    ∀ n : ℕ, regDistinctCount 4 9 (24 * n + 19) ≡ 0 [MOD 2] := by
  intro n
  have hd := dissect_twelve_seven_regDistinctSeries_four_nine_mod_two.dissect 2 1
  rw [dissect_dissect, eulerProd_six_cube_div_two_eq_expand,
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide)] at hd
  exact nat_modEq_zero_of_dissect_mod_two 4 9 24 19 n hd

/-- $(24, 7)$-dissection congruence `dissect 24 7 (A_{4, 9}(X)) ≡ f_3^3 / f_1 (mod 2)`. -/
theorem dissect_twentyFour_seven_regDistinctSeries_four_nine_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 24 7 (regDistinctSeries ℤ 4 9))
      (eulerProd ℤ 3 ^ 3 * Ring.inverse (eulerProd ℤ 1)) := by
  have hd := dissect_twelve_seven_regDistinctSeries_four_nine_mod_two.dissect 2 0
  rw [dissect_dissect, eulerProd_six_cube_div_two_eq_expand,
    PowerSeries.dissect_expand_zero] at hd
  exact hd

/-- Parity step $a_{4, 9}(24n + 7) \equiv a_{4, 9}(6n + 1) \pmod{2}$. -/
theorem regDistinctCount_four_nine_twentyFour_add_seven_mod_two :
    ∀ n : ℕ, regDistinctCount 4 9 (24 * n + 7) ≡ regDistinctCount 4 9 (6 * n + 1) [MOD 2] := by
  intro n
  have h := (dissect_twentyFour_seven_regDistinctSeries_four_nine_mod_two.trans
    dissect_six_one_regDistinctSeries_four_nine_mod_two.symm).coeff n
  simp only [PowerSeries.coeff_dissect, coeff_regDistinctSeries] at h
  exact Int.natCast_modEq_iff.mp h

/-- Inductive $4$-adic parity invariance
$a_{4, 9}(6 \cdot 4^{\alpha + 1} n + 2 \cdot 4^{\alpha + 1} - 1) \equiv
a_{4, 9}(6n + 1) \pmod{2}$. -/
theorem regDistinctCount_four_nine_pow_four_mod_two :
    ∀ α n : ℕ,
      regDistinctCount 4 9 (6 * 4 ^ (α + 1) * n + 2 * 4 ^ (α + 1) - 1) ≡
        regDistinctCount 4 9 (6 * n + 1) [MOD 2] := by
  intro α
  induction α with
  | zero =>
    intro n
    rw [show 6 * 4 ^ (0 + 1) * n + 2 * 4 ^ (0 + 1) - 1 = 24 * n + 7 by
      simp only [zero_add, pow_one]; omega]
    exact regDistinctCount_four_nine_twentyFour_add_seven_mod_two n
  | succ α ih =>
    intro n
    rw [show 6 * 4 ^ (α + 2) * n + 2 * 4 ^ (α + 2) - 1 =
        6 * 4 ^ (α + 1) * (4 * n + 1) + 2 * 4 ^ (α + 1) - 1 by
      rw [show 4 ^ (α + 2) = 4 ^ (α + 1) * 4 by rw [pow_succ]]; congr 1; ring]
    refine (ih (4 * n + 1)).trans ?_
    rw [show 6 * (4 * n + 1) + 1 = 24 * n + 7 by ring]
    exact regDistinctCount_four_nine_twentyFour_add_seven_mod_two n

/-- Infinite family of $4$-adic parity vanishings
$a_{4, 9}(6 \cdot 4^{\alpha + 2} n + 20 \cdot 4^{\alpha + 1} - 1) \equiv 0 \pmod{2}$. -/
theorem thm9_eq_i3 :
    ∀ α n : ℕ,
      regDistinctCount 4 9 (6 * 4 ^ (α + 2) * n + 20 * 4 ^ (α + 1) - 1) ≡ 0 [MOD 2] := by
  intro α n
  rw [show 6 * 4 ^ (α + 2) * n + 20 * 4 ^ (α + 1) - 1 =
      6 * 4 ^ (α + 1) * (4 * n + 3) + 2 * 4 ^ (α + 1) - 1 by
    rw [show 4 ^ (α + 2) = 4 ^ (α + 1) * 4 by rw [pow_succ]]; congr 1; ring]
  refine (regDistinctCount_four_nine_pow_four_mod_two α (4 * n + 3)).trans ?_
  rw [show 6 * (4 * n + 3) + 1 = 24 * n + 19 by ring]
  exact thm9_eq_i2 n

/-- $(12, 1)$-dissection congruence `dissect 12 1 (A_{4, 9}(X)) ≡ f_4 (mod 2)`. -/
theorem dissect_twelve_one_regDistinctSeries_four_nine_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 12 1 (regDistinctSeries ℤ 4 9)) (eulerProd ℤ 4) := by
  have hd := dissect_six_one_regDistinctSeries_four_nine_mod_two.dissect 2 0
  rw [dissect_dissect, dissect_two_zero_eulerProd_three_cube_div_one] at hd
  refine hd.trans ?_
  rw [seriesModEq_iff_map_zmod]
  have uD : IsUnit (eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 6) :=
    ((isUnit_eulerProd (ZMod 2) one_ne_zero).pow 2).mul (isUnit_eulerProd (ZMod 2) (NeZero.ne 6))
  simp only [map_mul, map_pow, map_eulerProd,
    map_ringInverse_of_isUnit _ (((isUnit_eulerProd ℤ one_ne_zero).pow 2).mul
      (isUnit_eulerProd ℤ (NeZero.ne 6)))]
  refine uD.mul_right_cancel ?_
  have hf2 : eulerProd (ZMod 2) 2 = eulerProd (ZMod 2) 1 ^ 2 := by rw [← eulerProd_zmod_two_sq 1]
  have hf4 : eulerProd (ZMod 2) 4 = eulerProd (ZMod 2) 1 ^ 4 := by
    rw [← eulerProd_zmod_two_sq 2, hf2]; ring
  calc
    eulerProd (ZMod 2) 2 ^ 3 * eulerProd (ZMod 2) 3 ^ 2 *
        Ring.inverse (eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 6) *
        (eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 6)
      = eulerProd (ZMod 2) 2 ^ 3 * eulerProd (ZMod 2) 3 ^ 2 := by
        rw [mul_assoc, Ring.inverse_mul_cancel _ uD, mul_one]
    _ = eulerProd (ZMod 2) 4 * (eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 6) := by
        rw [hf2, eulerProd_zmod_two_sq 3, hf4]; ring

/-- Arithmetic-progression parity vanishing $a_{4, 9}(48n + w_2) \equiv 0 \pmod{2}$ for
$w_2 \in \{13, 25, 37\}$. -/
theorem thm9_eq_i4 :
    ∀ {w₂ : ℕ}, w₂ ∈ ({13, 25, 37} : Finset ℕ) → ∀ n : ℕ,
      regDistinctCount 4 9 (48 * n + w₂) ≡ 0 [MOD 2] := by
  have aux : ∀ r, 0 < r → r < 4 →
      ∀ n : ℕ, regDistinctCount 4 9 (48 * n + (1 + 12 * r)) ≡ 0 [MOD 2] := fun r hr0 hr4 n ↦ by
    have hd := dissect_twelve_one_regDistinctSeries_four_nine_mod_two.dissect 4 r
    rw [dissect_dissect,
      show eulerProd ℤ 4 = PowerSeries.expand 4 (NeZero.ne 4) (eulerProd ℤ 1) by
        rw [expand_eulerProd, Nat.mul_one],
      PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 4) hr0 hr4] at hd
    exact nat_modEq_zero_of_dissect_mod_two 4 9 48 (1 + 12 * r) n hd
  intro w₂ hw n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact aux 1 (by decide) (by decide) n
  · exact aux 2 (by decide) (by decide) n
  · exact aux 3 (by decide) (by decide) n

/-- Generalized pentagonal parity characterization: $a_{4, 9}(48n + 1)$ is odd if and only if
$n$ is a generalized pentagonal number. -/
theorem thm9_eq_i5 :
    ∀ n : ℕ,
      regDistinctCount 4 9 (48 * n + 1) ≡
        (if n ∈ Set.range pentagonal then 1 else 0) [MOD 2] := by
  intro n
  have hd := dissect_twelve_one_regDistinctSeries_four_nine_mod_two.dissect 4 0
  rw [dissect_dissect,
    show eulerProd ℤ 4 = PowerSeries.expand 4 (NeZero.ne 4) (eulerProd ℤ 1) by
      rw [expand_eulerProd, Nat.mul_one],
    PowerSeries.dissect_expand_zero] at hd
  have hc := hd.coeff n
  rw [PowerSeries.coeff_dissect, coeff_regDistinctSeries, eulerProd_one] at hc
  refine Int.natCast_modEq_iff.mp (hc.trans ?_)
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    have hmem : pentagonal k ∈ Set.range pentagonal := ⟨k, rfl⟩
    simp only [hmem, ↓reduceIte, PowerSeries.coeff_pentagonalSeries_pentagonal, Nat.cast_one]
    rcases Int.units_eq_one_or k.negOnePow with hk | hk <;> rw [hk] <;> decide
  · simp only [hn, ↓reduceIte, PowerSeries.coeff_pentagonalSeries_eq_zero _ hn, Nat.cast_zero]
    rfl

/-- Bundled parity congruences modulo $2$ and generalized pentagonal characterization for
$a_{4, 9}(n)$. -/
theorem thm9 :
    ∀ {w₁ w₂ : ℕ}, w₁ ∈ ({3, 5} : Finset ℕ) → w₂ ∈ ({13, 25, 37} : Finset ℕ) → ∀ α : ℕ,
      (∀ n : ℕ, regDistinctCount 4 9 (6 * n + w₁) ≡ 0 [MOD 2]) ∧
      (∀ n : ℕ, regDistinctCount 4 9 (24 * n + 19) ≡ 0 [MOD 2]) ∧
      (∀ n : ℕ, regDistinctCount 4 9 (6 * 4 ^ (α + 2) * n + 20 * 4 ^ (α + 1) - 1) ≡ 0 [MOD 2]) ∧
      (∀ n : ℕ, regDistinctCount 4 9 (48 * n + w₂) ≡ 0 [MOD 2]) ∧
      (∀ n : ℕ, regDistinctCount 4 9 (48 * n + 1) ≡
        (if n ∈ Set.range pentagonal then 1 else 0) [MOD 2]) :=
  fun hw₁ hw₂ α ↦
    ⟨thm9_eq_i1 hw₁, thm9_eq_i2, thm9_eq_i3 α, thm9_eq_i4 hw₂, thm9_eq_i5⟩

/-- Generalized pentagonal witness at $n = 2$: $2 = \mathrm{pentagonal}(-1) \in
\mathrm{Set.range}\ \mathrm{pentagonal}$, $k(3k - 1)/2 \ne 2$ for every $k \in \mathbb{N}$, and
$a_{4, 9}(48 \cdot 2 + 1) \equiv 1 \pmod{2}$. -/
theorem thm9_generalized_pentagonal_witness :
    2 ∈ Set.range pentagonal ∧ (∀ k : ℕ, k * (3 * k - 1) / 2 ≠ 2) ∧
      regDistinctCount 4 9 (48 * 2 + 1) ≡ 1 [MOD 2] := by
  obtain ⟨hmem, hnotnat, _⟩ := two_mem_range_pentagonal_and_not_nat
  have hi5 := thm9_eq_i5 2
  simp only [hmem, ↓reduceIte] at hi5
  exact ⟨hmem, hnotnat, hi5⟩

end SectionFourNine

end Papers.arxiv_2104_05303
