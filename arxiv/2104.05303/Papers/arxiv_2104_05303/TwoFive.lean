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
# Congruences Modulo $2$ and $4$ for $(2, 5)$-Regular Partitions into Distinct Parts

Formalization in Lean with standard axioms of all congruences modulo $2$ and $4$ for
$a_{2, 5}(n)$ (Theorems 1.1–1.3 and Section 3) in Rinchin Drema and Nipen Saikia,
*"Arithmetic Properties For $(r,s)$-Regular Partition Functions With Distinct Parts"*
(`arXiv:2104.05303v2`).

## Main declarations

* `Papers.arxiv_2104_05303.regDistinctSeries_two_five_two_dissection`,
  `Papers.arxiv_2104_05303.dissect_two_zero_regDistinctSeries_two_five`,
  `Papers.arxiv_2104_05303.dissect_two_zero_regDistinctSeries_two_five_mod_two`,
  `Papers.arxiv_2104_05303.thm1_eq_e1`, `Papers.arxiv_2104_05303.thm1_eq_e2`,
  `Papers.arxiv_2104_05303.thm1`: the $2$-dissection of $A_{2, 5}(X)$ and parity
  characterization of $a_{2, 5}(4n + 2)$ and $a_{2, 5}(4n)$ via generalized pentagonal numbers.
* `Papers.arxiv_2104_05303.dissect_two_one_regDistinctSeries_two_five`,
  `Papers.arxiv_2104_05303.dissect_four_one_regDistinctSeries_two_five_mod_two`,
  `Papers.arxiv_2104_05303.thm3_eq_e8`, `Papers.arxiv_2104_05303.thm3_eq_e9`,
  `Papers.arxiv_2104_05303.thm3_eq_e8a`, `Papers.arxiv_2104_05303.thm3_eq_e9b`,
  `Papers.arxiv_2104_05303.thm3`, `Papers.arxiv_2104_05303.thm3_nonvacuous_witness`:
  infinite parity families modulo $2$ for primes $p > 5$ with $\left(\frac{-10}{p}\right) = -1$.
* `Papers.arxiv_2104_05303.dissect_four_two_regDistinctSeries_two_five`,
  `Papers.arxiv_2104_05303.dissect_four_two_regDistinctSeries_two_five_mod_four`,
  `Papers.arxiv_2104_05303.thm4_eq_e10`, `Papers.arxiv_2104_05303.thm4_eq_e11`,
  `Papers.arxiv_2104_05303.thm4_eq_e12`, `Papers.arxiv_2104_05303.thm4_eq_e13`,
  `Papers.arxiv_2104_05303.thm4`, `Papers.arxiv_2104_05303.thm4_concrete_witness`:
  infinite congruence families modulo $4$ along powers of $5$.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.05303v2`, Sections 1 and 3):

* Theorem 1.1 (`\ref{thm1}`, `\eqref{e1}`–`\eqref{e2}`, `\eqref{j1}`–`\eqref{s3}`,
  lines 99–115 and 291–305):
  `regDistinctSeries_two_five_two_dissection`, `dissect_two_zero_regDistinctSeries_two_five`,
  `dissect_two_zero_regDistinctSeries_two_five_mod_two`, `thm1_eq_e1`, `thm1_eq_e2`, `thm1`.
* Theorem 1.2 (`\ref{thm3}`, `\eqref{e8}`–`\eqref{e9b}`, `\eqref{s4}`–`\eqref{yu1}`,
  lines 118–132 and 307–346):
  `dissect_two_one_regDistinctSeries_two_five`,
  `dissect_two_one_regDistinctSeries_two_five_mod_two`,
  `dissect_two_one_regDistinctSeries_two_five_two_dissect_mod_two`,
  `dissect_four_one_regDistinctSeries_two_five_mod_two`,
  `six_dvd_seven_mul_prime_pow_sub_one`, `six_dvd_fiftyFive_mul_prime_pow_sub_one`,
  `thm3_eq_s12`, `thm3_eq_e8`, `thm3_eq_e9`, `thm3_eq_e8a`, `thm3_eq_yu1`, `thm3_eq_e9b`, `thm3`,
  `thm3_nonvacuous_witness`.
* Theorem 1.3 (`\ref{thm4}`, `\eqref{e10}`–`\eqref{e13}`, `\eqref{s14}`–`\eqref{s19}`,
  lines 134–148 and 349–371):
  `dissect_four_two_regDistinctSeries_two_five`,
  `dissect_four_two_regDistinctSeries_two_five_mod_four`,
  `thm4_eq_e10`, `thm4_eq_e11`, `thm4_eq_e12`, `thm4_eq_e13`, `thm4`, `thm4_concrete_witness`.

## Formalization Notes

None in this section; note that "pentagonal number" in `thm1_eq_e2` denotes generalized
pentagonal numbers $k(3k-1)/2$ for $k \in \mathbb{Z}$ (see `two_mem_range_pentagonal_and_not_nat`
in `Papers/arxiv_2104_05303/Defs.lean`).
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2104_05303

/-! ### 1. Two-Dissection of $A_{2, 5}(X)$ and Parity Theorem (`thm1`) -/

section Theorem1

/-- Exact $2$-dissection of the generating series $A_{2, 5}(X)$ over any commutative ring $R$:
`A_{2, 5}(X) = f_8 f_{20}^3 / (f_4 f_{10}^2 f_{40}) + X f_4^2 f_{40} / (f_2 f_8 f_{10})`. -/
theorem regDistinctSeries_two_five_two_dissection (R : Type*) [CommRing R] :
    regDistinctSeries R 2 5 =
      eulerProd R 8 * eulerProd R 20 ^ 3 *
          Ring.inverse (eulerProd R 4 * eulerProd R 10 ^ 2 * eulerProd R 40) +
        PowerSeries.X *
          (eulerProd R 4 ^ 2 * eulerProd R 40 *
            Ring.inverse (eulerProd R 2 * eulerProd R 8 * eulerProd R 10)) := by
  have u1 := isUnit_eulerProd R one_ne_zero
  have u2 := isUnit_eulerProd R (NeZero.ne 2)
  have u4 := isUnit_eulerProd R (NeZero.ne 4)
  have u8 := isUnit_eulerProd R (NeZero.ne 8)
  have u10 := isUnit_eulerProd R (NeZero.ne 10)
  have u20 := isUnit_eulerProd R (NeZero.ne 20)
  have u40 := isUnit_eulerProd R (NeZero.ne 40)
  have ud1 : IsUnit (eulerProd R 4 * eulerProd R 10 ^ 2 * eulerProd R 40) :=
    (u4.mul (u10.pow 2)).mul u40
  have ud2 : IsUnit (eulerProd R 2 * eulerProd R 8 * eulerProd R 10) :=
    (u2.mul u8).mul u10
  have uall : IsUnit
      ((eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 2) *
        (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40)) :=
    ((u1.mul u4).mul (u10.pow 2)).mul ((((u2.pow 3).mul u8).mul u20).mul u40)
  refine uall.mul_right_cancel ?_
  calc
    regDistinctSeries R 2 5 *
        ((eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 2) *
          (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40))
      = (regDistinctSeries R 2 5 * (eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 2)) *
          (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40) := by ring
    _ = eulerProd R 2 ^ 2 * eulerProd R 20 *
          (eulerProd R 5 * (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40))
          := by rw [regDistinctSeries_two_five_mul R]; ring
    _ = eulerProd R 2 ^ 2 * eulerProd R 20 *
          (eulerProd R 1 * (eulerProd R 2 * eulerProd R 8 ^ 2 * eulerProd R 20 ^ 3 +
            PowerSeries.X * (eulerProd R 4 ^ 3 * eulerProd R 10 * eulerProd R 40 ^ 2))) := by
          rw [two_dissection_eulerProd_five_div_one_mul R]
    _ = eulerProd R 8 * eulerProd R 20 ^ 3 *
            (eulerProd R 1 * eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 *
              ((eulerProd R 4 * eulerProd R 10 ^ 2 * eulerProd R 40) *
                Ring.inverse (eulerProd R 4 * eulerProd R 10 ^ 2 * eulerProd R 40))) +
          PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 40) *
            (eulerProd R 1 * eulerProd R 2 ^ 2 * eulerProd R 4 * eulerProd R 10 *
              eulerProd R 20 * eulerProd R 40 *
              ((eulerProd R 2 * eulerProd R 8 * eulerProd R 10) *
                Ring.inverse (eulerProd R 2 * eulerProd R 8 * eulerProd R 10))) := by
          rw [Ring.mul_inverse_cancel _ ud1, Ring.mul_inverse_cancel _ ud2]; ring
    _ = _ := by ring

private theorem regDistinctSeries_two_five_eq_expand_two (R : Type*) [CommRing R] :
    regDistinctSeries R 2 5 =
      PowerSeries.expand 2 (NeZero.ne 2)
          (eulerProd R 4 * eulerProd R 10 ^ 3 *
            Ring.inverse (eulerProd R 2 * eulerProd R 5 ^ 2 * eulerProd R 20)) +
        PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
          (eulerProd R 2 ^ 2 * eulerProd R 20 *
            Ring.inverse (eulerProd R 1 * eulerProd R 4 * eulerProd R 5)) := by
  have u1 : IsUnit (eulerProd R 2 * eulerProd R 5 ^ 2 * eulerProd R 20) :=
    ((isUnit_eulerProd R (NeZero.ne 2)).mul ((isUnit_eulerProd R (NeZero.ne 5)).pow 2)).mul
      (isUnit_eulerProd R (NeZero.ne 20))
  have u2 : IsUnit (eulerProd R 1 * eulerProd R 4 * eulerProd R 5) :=
    ((isUnit_eulerProd R one_ne_zero).mul (isUnit_eulerProd R (NeZero.ne 4))).mul
      (isUnit_eulerProd R (NeZero.ne 5))
  rw [regDistinctSeries_two_five_two_dissection]
  simp only [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]

/-- Even $2$-dissection of $A_{2, 5}(X)$:
`dissect 2 0 (A_{2, 5}(X)) = f_4 f_{10}^3 / (f_2 f_5^2 f_{20})`. -/
theorem dissect_two_zero_regDistinctSeries_two_five (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (regDistinctSeries R 2 5) =
      eulerProd R 4 * eulerProd R 10 ^ 3 *
        Ring.inverse (eulerProd R 2 * eulerProd R 5 ^ 2 * eulerProd R 20) :=
  PowerSeries.dissect_two_zero_of_eq (regDistinctSeries_two_five_eq_expand_two R)

/-- Modulo-$2$ reduction of the even $2$-dissection of $A_{2, 5}(X)$:
`dissect 2 0 (A_{2, 5}(X)) ≡ f_2 (mod 2)`. -/
theorem dissect_two_zero_regDistinctSeries_two_five_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 2 0 (regDistinctSeries ℤ 2 5)) (eulerProd ℤ 2) := by
  rw [dissect_two_zero_regDistinctSeries_two_five, seriesModEq_iff_map_zmod]
  have u : IsUnit (eulerProd ℤ 2 * eulerProd ℤ 5 ^ 2 * eulerProd ℤ 20) :=
    ((isUnit_eulerProd ℤ (NeZero.ne 2)).mul ((isUnit_eulerProd ℤ (NeZero.ne 5)).pow 2)).mul
      (isUnit_eulerProd ℤ (NeZero.ne 20))
  simp only [map_mul, map_pow, map_eulerProd, map_ringInverse_of_isUnit _ u]
  have u' : IsUnit (eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 5 ^ 2 * eulerProd (ZMod 2) 20) :=
    ((isUnit_eulerProd (ZMod 2) (NeZero.ne 2)).mul
      ((isUnit_eulerProd (ZMod 2) (NeZero.ne 5)).pow 2)).mul
      (isUnit_eulerProd (ZMod 2) (NeZero.ne 20))
  symm
  refine eq_mul_ringInverse_of_mul_eq u' ?_
  calc
    eulerProd (ZMod 2) 2 *
        (eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 5 ^ 2 * eulerProd (ZMod 2) 20)
      = eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 5 ^ 2 * eulerProd (ZMod 2) 20 := by ring
    _ = eulerProd (ZMod 2) (2 * 2) * eulerProd (ZMod 2) (2 * 5) *
          eulerProd (ZMod 2) (2 * 10) := by
          rw [eulerProd_zmod_two_sq 2, eulerProd_zmod_two_sq 5]
    _ = eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 10 * eulerProd (ZMod 2) 10 ^ 2 := by
          rw [← eulerProd_zmod_two_sq 10]
    _ = eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 10 ^ 3 := by ring

/-- Parity vanishing along $4n + 2$: `a_{2, 5}(4n + 2) ≡ 0 [MOD 2]` for every `n : ℕ`. -/
theorem thm1_eq_e1 : ∀ n : ℕ, regDistinctCount 2 5 (4 * n + 2) ≡ 0 [MOD 2] := by
  intro n
  have hdis := dissect_two_zero_regDistinctSeries_two_five_mod_two.dissect 2 1
  rw [dissect_dissect, dissect_eulerProd_of_pos_of_lt ℤ (NeZero.ne 2) one_pos (by decide)] at hdis
  have hc := hdis.coeff n
  rw [PowerSeries.coeff_dissect, map_zero, coeff_regDistinctSeries,
    show 2 * 2 * n + (0 + 2 * 1) = 4 * n + 2 by ring,
    ← Nat.cast_zero (R := ℤ), Int.natCast_modEq_iff] at hc
  exact hc

/-- Parity characterization along $4n$: `a_{2, 5}(4n) ≡ 1 [MOD 2]` if `n` is a generalized
pentagonal number and `0 [MOD 2]` otherwise. -/
theorem thm1_eq_e2 :
    ∀ n : ℕ,
      regDistinctCount 2 5 (4 * n) ≡ (if n ∈ Set.range pentagonal then 1 else 0) [MOD 2] := by
  intro n
  have hdis := dissect_two_zero_regDistinctSeries_two_five_mod_two.dissect 2 0
  rw [dissect_dissect, dissect_eulerProd_zero ℤ (NeZero.ne 2)] at hdis
  have hc := hdis.coeff n
  rw [PowerSeries.coeff_dissect, coeff_regDistinctSeries,
    show 2 * 2 * n + (0 + 2 * 0) = 4 * n by ring] at hc
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, hkn⟩ := hn
    have hmem : n ∈ Set.range pentagonal := ⟨k, hkn⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    rw [← hkn, eulerProd_one, PowerSeries.coeff_pentagonalSeries_pentagonal, hkn] at hc
    have hmod : (k.negOnePow : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD (2 : ℕ)] := by
      rcases Int.units_eq_one_or k.negOnePow with hk | hk <;> rw [hk] <;> decide
    exact Int.natCast_modEq_iff.mp (hc.trans hmod)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    rw [eulerProd_one, PowerSeries.coeff_pentagonalSeries_eq_zero _ hn] at hc
    rw [← Nat.cast_zero (R := ℤ), Int.natCast_modEq_iff] at hc
    exact hc

/-- Parity theorem for $(2, 5)$-regular partitions into distinct parts along $4n + 2$ and $4n$.
-/
theorem thm1 :
    (∀ n : ℕ, regDistinctCount 2 5 (4 * n + 2) ≡ 0 [MOD 2]) ∧
      (∀ n : ℕ,
        regDistinctCount 2 5 (4 * n) ≡ (if n ∈ Set.range pentagonal then 1 else 0) [MOD 2]) :=
  ⟨thm1_eq_e1, thm1_eq_e2⟩

end Theorem1

/-! ### 2. Infinite Modulo-$2$ Congruence Families (`thm3`) -/

section Theorem3

/-- Odd $2$-dissection of $A_{2, 5}(X)$:
`dissect 2 1 (A_{2, 5}(X)) = f_2^2 f_{20} / (f_1 f_4 f_5)`. -/
theorem dissect_two_one_regDistinctSeries_two_five (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 1 (regDistinctSeries R 2 5) =
      eulerProd R 2 ^ 2 * eulerProd R 20 *
        Ring.inverse (eulerProd R 1 * eulerProd R 4 * eulerProd R 5) :=
  PowerSeries.dissect_two_one_of_eq (regDistinctSeries_two_five_eq_expand_two R)

/-- Modulo-$2$ reduction of the odd $2$-dissection of $A_{2, 5}(X)$:
`dissect 2 1 (A_{2, 5}(X)) ≡ f_1 f_5^3 / f_2 (mod 2)`. -/
theorem dissect_two_one_regDistinctSeries_two_five_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 2 1 (regDistinctSeries ℤ 2 5))
      (eulerProd ℤ 1 * eulerProd ℤ 5 ^ 3 * Ring.inverse (eulerProd ℤ 2)) := by
  rw [dissect_two_one_regDistinctSeries_two_five, seriesModEq_iff_map_zmod]
  have u1 : IsUnit (eulerProd ℤ 1 * eulerProd ℤ 4 * eulerProd ℤ 5) :=
    ((isUnit_eulerProd ℤ one_ne_zero).mul (isUnit_eulerProd ℤ (NeZero.ne 4))).mul
      (isUnit_eulerProd ℤ (NeZero.ne 5))
  have u2 : IsUnit (eulerProd ℤ 2) := isUnit_eulerProd ℤ (NeZero.ne 2)
  simp only [map_mul, map_pow, map_eulerProd, map_ringInverse_of_isUnit _ u1,
    map_ringInverse_of_isUnit _ u2]
  have u1' : IsUnit (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 5) :=
    ((isUnit_eulerProd (ZMod 2) one_ne_zero).mul (isUnit_eulerProd (ZMod 2) (NeZero.ne 4))).mul
      (isUnit_eulerProd (ZMod 2) (NeZero.ne 5))
  have u2' : IsUnit (eulerProd (ZMod 2) 2) := isUnit_eulerProd (ZMod 2) (NeZero.ne 2)
  refine (u1'.mul u2').mul_right_cancel ?_
  calc
    eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 20 *
          Ring.inverse (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 5) *
        (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 5 *
          eulerProd (ZMod 2) 2)
      = eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 20 *
          ((eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 5) *
            Ring.inverse (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 5))
          := by ring
    _ = eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 20 := by
          rw [Ring.mul_inverse_cancel _ u1', mul_one, eulerProd_zmod_two_sq 2]
    _ = eulerProd (ZMod 2) (2 * 1) * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) (2 * 10) := by
          norm_num only; ring
    _ = (eulerProd (ZMod 2) 1 ^ 2) * eulerProd (ZMod 2) 4 * (eulerProd (ZMod 2) (2 * 5)) ^ 2 := by
          rw [← eulerProd_zmod_two_sq 1, ← eulerProd_zmod_two_sq 10]
    _ = eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 4 * (eulerProd (ZMod 2) 5 ^ 2) ^ 2 := by
          rw [← eulerProd_zmod_two_sq 5]
    _ = eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5 ^ 3 *
          (eulerProd (ZMod 2) 2 * Ring.inverse (eulerProd (ZMod 2) 2)) *
          (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 4 * eulerProd (ZMod 2) 5) := by
          rw [Ring.mul_inverse_cancel _ u2', mul_one]; ring
    _ = _ := by ring

/-- Modulo-$2$ two-dissection expansion of `dissect 2 1 (A_{2, 5}(X))`:
`dissect 2 1 (A_{2, 5}(X)) ≡ f_2^2 f_{10} - X f_2 f_{10}^2 f_{20} / f_4 (mod 2)`. -/
theorem dissect_two_one_regDistinctSeries_two_five_two_dissect_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 2 1 (regDistinctSeries ℤ 2 5))
      (eulerProd ℤ 2 ^ 2 * eulerProd ℤ 10 -
        PowerSeries.X *
          (eulerProd ℤ 2 * eulerProd ℤ 10 ^ 2 * eulerProd ℤ 20 * Ring.inverse (eulerProd ℤ 4)))
      := by
  refine dissect_two_one_regDistinctSeries_two_five_mod_two.trans ?_
  rw [seriesModEq_iff_map_zmod]
  have u2 : IsUnit (eulerProd ℤ 2) := isUnit_eulerProd ℤ (NeZero.ne 2)
  have u4 : IsUnit (eulerProd ℤ 4) := isUnit_eulerProd ℤ (NeZero.ne 4)
  simp only [map_sub, map_mul, map_pow, map_eulerProd, PowerSeries.map_X,
    map_ringInverse_of_isUnit _ u2, map_ringInverse_of_isUnit _ u4]
  have ht3 := two_dissection_eulerProd_one_mul_five_cube (ZMod 2)
  have h2zero : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [h2zero] at ht3
  simp only [zero_mul, sub_zero, add_zero] at ht3
  have u2' : IsUnit (eulerProd (ZMod 2) 2) := isUnit_eulerProd (ZMod 2) (NeZero.ne 2)
  calc
    eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5 ^ 3 * Ring.inverse (eulerProd (ZMod 2) 2)
      = (eulerProd (ZMod 2) 2 ^ 3 * eulerProd (ZMod 2) 10 -
            PowerSeries.X * (eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 10 ^ 2 *
              eulerProd (ZMod 2) 20 * Ring.inverse (eulerProd (ZMod 2) 4))) *
          Ring.inverse (eulerProd (ZMod 2) 2) := by rw [ht3]
    _ = eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 10 *
            (eulerProd (ZMod 2) 2 * Ring.inverse (eulerProd (ZMod 2) 2)) -
          PowerSeries.X * (eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 10 ^ 2 *
            eulerProd (ZMod 2) 20 * Ring.inverse (eulerProd (ZMod 2) 4)) *
            (eulerProd (ZMod 2) 2 * Ring.inverse (eulerProd (ZMod 2) 2)) := by ring
    _ = eulerProd (ZMod 2) 2 ^ 2 * eulerProd (ZMod 2) 10 -
          PowerSeries.X * (eulerProd (ZMod 2) 2 * eulerProd (ZMod 2) 10 ^ 2 *
            eulerProd (ZMod 2) 20 * Ring.inverse (eulerProd (ZMod 2) 4)) := by
          rw [Ring.mul_inverse_cancel _ u2', mul_one, mul_one]

/-- Base-case congruence modulo $2$: `dissect 4 1 (A_{2, 5}(X)) ≡ f_2 f_5 (mod 2)`. -/
theorem dissect_four_one_regDistinctSeries_two_five_mod_two :
    SeriesModEq 2 (PowerSeries.dissect 4 1 (regDistinctSeries ℤ 2 5))
      (eulerProd ℤ 2 * eulerProd ℤ 5) := by
  have hdis := dissect_two_one_regDistinctSeries_two_five_two_dissect_mod_two.dissect 2 0
  rw [dissect_dissect] at hdis
  norm_num only at hdis
  have u2 := isUnit_eulerProd ℤ (NeZero.ne 2)
  have hsplit :
      eulerProd ℤ 2 ^ 2 * eulerProd ℤ 10 -
          PowerSeries.X * (eulerProd ℤ 2 * eulerProd ℤ 10 ^ 2 * eulerProd ℤ 20 *
            Ring.inverse (eulerProd ℤ 4)) =
        PowerSeries.expand 2 (NeZero.ne 2) (eulerProd ℤ 1 ^ 2 * eulerProd ℤ 5) +
          PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
            (-(eulerProd ℤ 1 * eulerProd ℤ 5 ^ 2 * eulerProd ℤ 10 *
              Ring.inverse (eulerProd ℤ 2))) := by
    simp only [map_neg, map_mul, map_pow, expand_eulerProd, expand_ringInverse_of_isUnit _ u2]
    norm_num only; ring
  rw [PowerSeries.dissect_two_zero_of_eq hsplit] at hdis
  exact hdis.trans ((eulerProd_sq_mod_two 1).mul (SeriesModEq.refl 2 (eulerProd ℤ 5)))

private theorem prime_pow_two_mul_mod_six {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) (γ : ℕ) :
    p ^ (2 * γ) % 6 = 1 := by
  have hmod := prime_mod_six_eq_one_or_five hp (by omega)
  have hp2 : p ^ 2 % 6 = 1 := by
    rcases hmod with h | h <;> rw [sq, Nat.mul_mod, h]
  induction γ with
  | zero => simp
  | succ γ ih =>
    rw [show 2 * (γ + 1) = 2 * γ + 2 by ring, pow_add, Nat.mul_mod, ih, hp2]

/-- Divisibility `6 ∣ 7 * p ^ (2 * γ) - 1` for every prime `p > 5` and `γ : ℕ`. -/
theorem six_dvd_seven_mul_prime_pow_sub_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (γ : ℕ) : 6 ∣ 7 * p ^ (2 * γ) - 1 := by
  have hmod := prime_pow_two_mul_mod_six hp hp5 γ
  have h1 : 1 ≤ p ^ (2 * γ) := Nat.one_le_pow _ _ hp.pos
  have h7 : (7 * p ^ (2 * γ)) % 6 = 1 := by
    rw [Nat.mul_mod, hmod]
  omega

/-- Divisibility `6 ∣ 55 * p ^ (2 * γ) - 1` for every prime `p > 5` and `γ : ℕ`. -/
theorem six_dvd_fiftyFive_mul_prime_pow_sub_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (γ : ℕ) : 6 ∣ 55 * p ^ (2 * γ) - 1 := by
  have hmod := prime_pow_two_mul_mod_six hp hp5 γ
  have h1 : 1 ≤ p ^ (2 * γ) := Nat.one_le_pow _ _ hp.pos
  have h55 : (55 * p ^ (2 * γ)) % 6 = 1 := by
    rw [Nat.mul_mod, hmod]
  omega

private theorem seven_step_offset_eq {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) (γ : ℕ) :
    (7 * p ^ (2 * γ) - 1) / 6 + 4 * p ^ (2 * γ) * ((2 + 5) * ((p ^ 2 - 1) / 24)) =
      (7 * p ^ (2 * γ + 2) - 1) / 6 := by
  have hdvd6 := six_dvd_seven_mul_prime_pow_sub_one hp hp5 γ
  have hdvd24 := twentyFour_dvd_sq_sub_one hp (by omega)
  set A := (7 * p ^ (2 * γ) - 1) / 6
  set B := (p ^ 2 - 1) / 24
  have h6 : 6 * A = 7 * p ^ (2 * γ) - 1 := Nat.mul_div_cancel' hdvd6
  have h24 : 24 * B = p ^ 2 - 1 := Nat.mul_div_cancel' hdvd24
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  have hpow : 1 ≤ p ^ (2 * γ) := Nat.one_le_pow _ _ hp.pos
  have hpow2 : 1 ≤ p ^ (2 * γ + 2) := Nat.one_le_pow _ _ hp.pos
  have h6z : (6 : ℤ) * (A : ℤ) = 7 * (p : ℤ) ^ (2 * γ) - 1 := by
    zify [show 1 ≤ 7 * p ^ (2 * γ) by omega] at h6
    exact h6
  have h24z : (24 : ℤ) * (B : ℤ) = (p : ℤ) ^ 2 - 1 := by
    zify [hp2] at h24
    exact h24
  have hmul : 6 * (A + 4 * p ^ (2 * γ) * ((2 + 5) * B)) = 7 * p ^ (2 * γ + 2) - 1 := by
    zify [show 1 ≤ 7 * p ^ (2 * γ + 2) by omega]
    calc
      (6 : ℤ) * ((A : ℤ) + 4 * (p : ℤ) ^ (2 * γ) * ((2 + 5) * (B : ℤ)))
        = 6 * (A : ℤ) + 7 * (p : ℤ) ^ (2 * γ) * (24 * (B : ℤ)) := by ring
      _ = (7 * (p : ℤ) ^ (2 * γ) - 1) + 7 * (p : ℤ) ^ (2 * γ) * ((p : ℤ) ^ 2 - 1) := by
          rw [h6z, h24z]
      _ = 7 * (p : ℤ) ^ (2 * γ + 2) - 1 := by rw [pow_add]; ring
  rw [← hmul, Nat.mul_div_right _ (by decide)]

private theorem seven_to_fiftyFive_offset_eq {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) (γ : ℕ) :
    (7 * p ^ (2 * γ) - 1) / 6 + 4 * p ^ (2 * γ) * 2 = (55 * p ^ (2 * γ) - 1) / 6 := by
  have hdvd6 := six_dvd_seven_mul_prime_pow_sub_one hp hp5 γ
  have h6 : 6 * ((7 * p ^ (2 * γ) - 1) / 6) = 7 * p ^ (2 * γ) - 1 := Nat.mul_div_cancel' hdvd6
  have hpow : 1 ≤ p ^ (2 * γ) := Nat.one_le_pow _ _ hp.pos
  have hmul : 6 * ((7 * p ^ (2 * γ) - 1) / 6 + 4 * p ^ (2 * γ) * 2) = 55 * p ^ (2 * γ) - 1 := by
    omega
  rw [← hmul, Nat.mul_div_right _ (by decide)]

private theorem fiftyFive_step_offset_eq {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) (γ : ℕ) :
    (55 * p ^ (2 * γ) - 1) / 6 + 20 * p ^ (2 * γ) * ((1 + 10) * ((p ^ 2 - 1) / 24)) =
      (55 * p ^ (2 * γ + 2) - 1) / 6 := by
  have hdvd6 := six_dvd_fiftyFive_mul_prime_pow_sub_one hp hp5 γ
  have hdvd24 := twentyFour_dvd_sq_sub_one hp (by omega)
  set A := (55 * p ^ (2 * γ) - 1) / 6
  set B := (p ^ 2 - 1) / 24
  have h6 : 6 * A = 55 * p ^ (2 * γ) - 1 := Nat.mul_div_cancel' hdvd6
  have h24 : 24 * B = p ^ 2 - 1 := Nat.mul_div_cancel' hdvd24
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  have hpow : 1 ≤ p ^ (2 * γ) := Nat.one_le_pow _ _ hp.pos
  have hpow2 : 1 ≤ p ^ (2 * γ + 2) := Nat.one_le_pow _ _ hp.pos
  have h6z : (6 : ℤ) * (A : ℤ) = 55 * (p : ℤ) ^ (2 * γ) - 1 := by
    zify [show 1 ≤ 55 * p ^ (2 * γ) by omega] at h6
    exact h6
  have h24z : (24 : ℤ) * (B : ℤ) = (p : ℤ) ^ 2 - 1 := by
    zify [hp2] at h24
    exact h24
  have hmul : 6 * (A + 20 * p ^ (2 * γ) * ((1 + 10) * B)) = 55 * p ^ (2 * γ + 2) - 1 := by
    zify [show 1 ≤ 55 * p ^ (2 * γ + 2) by omega]
    calc
      (6 : ℤ) * ((A : ℤ) + 20 * (p : ℤ) ^ (2 * γ) * ((1 + 10) * (B : ℤ)))
        = 6 * (A : ℤ) + 55 * (p : ℤ) ^ (2 * γ) * (24 * (B : ℤ)) := by ring
      _ = (55 * (p : ℤ) ^ (2 * γ) - 1) + 55 * (p : ℤ) ^ (2 * γ) * ((p : ℤ) ^ 2 - 1) := by
          rw [h6z, h24z]
      _ = 55 * (p : ℤ) ^ (2 * γ + 2) - 1 := by rw [pow_add]; ring
  rw [← hmul, Nat.mul_div_right _ (by decide)]

/-- Inductive prime-power dissection congruence modulo $2$ along $4 p^{2\gamma} n +
(7 p^{2\gamma} - 1)/6$ when $\left(\frac{-10}{p}\right) = -1$. -/
theorem thm3_eq_e8 :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-10) = -1 → ∀ γ : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (4 * p ^ (2 * γ)) ((7 * p ^ (2 * γ) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (eulerProd ℤ 2 * eulerProd ℤ 5) := by
  intro p _ hp5 hleg γ
  have hp : Nat.Prime p := Fact.out
  induction γ with
  | zero =>
    simpa using dissect_four_one_regDistinctSeries_two_five_mod_two
  | succ γ ih =>
    have hstep := dissect_prime_sq_eulerProd_mul_step (m := 2) (p := p) (u := 2) (v := 5)
      (by omega) (by simpa using hleg) ih
    rw [show 4 * p ^ (2 * γ) * p ^ 2 = 4 * p ^ (2 * (γ + 1)) by ring,
      seven_step_offset_eq hp hp5 γ, show 2 * γ + 2 = 2 * (γ + 1) by ring] at hstep
    exact hstep

/-- Intermediate odd prime-power dissection congruence modulo $2$ along
$4 p^{2\gamma+1} n + (7 p^{2\gamma+2} - 1)/6$ yielding $f_{2p} f_{5p} \pmod{2}$. -/
theorem thm3_eq_s12 :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-10) = -1 → ∀ γ : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (4 * p ^ (2 * γ + 1)) ((7 * p ^ (2 * γ + 2) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (eulerProd ℤ (2 * p) * eulerProd ℤ (5 * p)) := by
  intro p _ hp5 hleg γ
  have hp : Nat.Prime p := Fact.out
  have hstep := dissect_prime_eulerProd_mul_step (m := 2) (p := p) (u := 2) (v := 5)
    (by omega) (by simpa using hleg) (thm3_eq_e8 hp5 hleg γ)
  rw [show 4 * p ^ (2 * γ) * p = 4 * p ^ (2 * γ + 1) by ring,
    seven_step_offset_eq hp hp5 γ] at hstep
  exact hstep

/-- Congruence modulo $2$ along arithmetic progressions
$4 p^{2\gamma+1} (p n + j) + (7 p^{2\gamma+2} - 1)/6$ for $1 \le j \le p - 1$. -/
theorem thm3_eq_e9 :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-10) = -1 →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ γ n : ℕ,
        regDistinctCount 2 5
          (4 * p ^ (2 * γ + 1) * (p * n + j) + (7 * p ^ (2 * γ + 2) - 1) / 6) ≡ 0 [MOD 2] := by
  intro p _ hp5 hleg j hj1 hjp γ n
  have hp : Nat.Prime p := Fact.out
  have hc := coeff_prime_sq_mul_add_mod_eq_zero_of_dissect (m := 2) (p := p) (u := 2) (v := 5)
    (by omega) (by simpa using hleg) hj1 hjp (thm3_eq_e8 hp5 hleg γ) n
  rw [show 4 * p ^ (2 * γ) * p * (p * n + j) = 4 * p ^ (2 * γ + 1) * (p * n + j) by ring,
    seven_step_offset_eq hp hp5 γ, coeff_regDistinctSeries,
    ← Nat.cast_zero (R := ℤ), Int.natCast_modEq_iff] at hc
  exact hc

private theorem dissect_five_two_eulerProd_two (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 2 (eulerProd R 2) = -eulerProd R 10 := by
  ext n
  rw [PowerSeries.coeff_dissect, map_neg, eulerProd_of_ne_zero R (NeZero.ne 2)]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 5 * (2 * m) + 2 = 2 * (5 * m + 1) by ring, PowerSeries.coeff_expand_mul,
      show eulerProd R 10 = PowerSeries.expand 2 (NeZero.ne 2) (eulerProd R 5) by
        rw [expand_eulerProd],
      PowerSeries.coeff_expand_mul, ← PowerSeries.coeff_dissect, ← eulerProd_one,
      dissect_five_one_eulerProd_one, map_neg]
  · have hnd2 : ¬ 2 ∣ 5 * (2 * m + 1) + 2 := by omega
    have hnd10 : ¬ 10 ∣ 2 * m + 1 := by omega
    rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hnd2,
      eulerProd_of_ne_zero R (NeZero.ne 10),
      PowerSeries.coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ hnd10, neg_zero]

private theorem dissect_five_two_eulerProd_two_mul_five (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 2 (eulerProd R 2 * eulerProd R 5) =
      -(eulerProd R 1 * eulerProd R 10) := by
  rw [eulerProd_of_ne_zero R (NeZero.ne 5),
    PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide), dissect_five_two_eulerProd_two,
    ← eulerProd_one]
  ring

/-- Second prime-power dissection congruence modulo $2$ along
$20 p^{2\gamma} n + (55 p^{2\gamma} - 1)/6$ when $\left(\frac{-10}{p}\right) = -1$. -/
theorem thm3_eq_e8a :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-10) = -1 → ∀ γ : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (20 * p ^ (2 * γ)) ((55 * p ^ (2 * γ) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (eulerProd ℤ 1 * eulerProd ℤ 10) := by
  intro p _ hp5 hleg γ
  have hp : Nat.Prime p := Fact.out
  have hdis := (thm3_eq_e8 hp5 hleg γ).dissect 5 2
  rw [dissect_dissect, show 4 * p ^ (2 * γ) * 5 = 20 * p ^ (2 * γ) by ring,
    seven_to_fiftyFive_offset_eq hp hp5 γ, dissect_five_two_eulerProd_two_mul_five] at hdis
  exact hdis.trans (seriesModEq_two_neg_self (eulerProd ℤ 1 * eulerProd ℤ 10))

/-- Intermediate odd prime-power dissection congruence modulo $2$ along
$20 p^{2\gamma+1} n + (55 p^{2\gamma+2} - 1)/6$ yielding $f_p f_{10p} \pmod{2}$. -/
theorem thm3_eq_yu1 :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-10) = -1 → ∀ γ : ℕ,
      SeriesModEq 2
        (PowerSeries.dissect (20 * p ^ (2 * γ + 1)) ((55 * p ^ (2 * γ + 2) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (eulerProd ℤ p * eulerProd ℤ (10 * p)) := by
  intro p _ hp5 hleg γ
  have hp : Nat.Prime p := Fact.out
  have hstep := dissect_prime_eulerProd_mul_step (m := 2) (p := p) (u := 1) (v := 10)
    (by omega) (by simpa using hleg) (thm3_eq_e8a hp5 hleg γ)
  rw [show 20 * p ^ (2 * γ) * p = 20 * p ^ (2 * γ + 1) by ring, one_mul,
    fiftyFive_step_offset_eq hp hp5 γ] at hstep
  exact hstep

/-- Second congruence family modulo $2$ along arithmetic progressions
$20 p^{2\gamma+1} (p n + j) + (55 p^{2\gamma+2} - 1)/6$ for $1 \le j \le p - 1$. -/
theorem thm3_eq_e9b :
    ∀ {p : ℕ} [Fact p.Prime], 5 < p → legendreSym p (-10) = -1 →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ γ n : ℕ,
        regDistinctCount 2 5
          (20 * p ^ (2 * γ + 1) * (p * n + j) + (55 * p ^ (2 * γ + 2) - 1) / 6) ≡ 0 [MOD 2] := by
  intro p _ hp5 hleg j hj1 hjp γ n
  have hp : Nat.Prime p := Fact.out
  have hc := coeff_prime_sq_mul_add_mod_eq_zero_of_dissect (m := 2) (p := p) (u := 1) (v := 10)
    (by omega) (by simpa using hleg) hj1 hjp (thm3_eq_e8a hp5 hleg γ) n
  rw [show 20 * p ^ (2 * γ) * p * (p * n + j) = 20 * p ^ (2 * γ + 1) * (p * n + j) by ring,
    fiftyFive_step_offset_eq hp hp5 γ, coeff_regDistinctSeries,
    ← Nat.cast_zero (R := ℤ), Int.natCast_modEq_iff] at hc
  exact hc

/-- Infinite parity congruence families modulo $2$ for $(2, 5)$-regular distinct partitions for
every prime $p > 5$ with $\left(\frac{-10}{p}\right) = -1$. -/
theorem thm3 {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) (hleg : legendreSym p (-10) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (γ : ℕ) :
    SeriesModEq 2
        (PowerSeries.dissect (4 * p ^ (2 * γ)) ((7 * p ^ (2 * γ) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (eulerProd ℤ 2 * eulerProd ℤ 5) ∧
      (∀ n : ℕ, regDistinctCount 2 5
        (4 * p ^ (2 * γ + 1) * (p * n + j) + (7 * p ^ (2 * γ + 2) - 1) / 6) ≡ 0 [MOD 2]) ∧
      SeriesModEq 2
        (PowerSeries.dissect (20 * p ^ (2 * γ)) ((55 * p ^ (2 * γ) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (eulerProd ℤ 1 * eulerProd ℤ 10) ∧
      (∀ n : ℕ, regDistinctCount 2 5
        (20 * p ^ (2 * γ + 1) * (p * n + j) + (55 * p ^ (2 * γ + 2) - 1) / 6) ≡ 0 [MOD 2]) :=
  ⟨thm3_eq_e8 hp5 hleg γ, thm3_eq_e9 hp5 hleg hj1 hjp γ,
    thm3_eq_e8a hp5 hleg γ, thm3_eq_e9b hp5 hleg hj1 hjp γ⟩

/-- Non-vacuity witness for the prime-extraction hypotheses at $p = 17$, $\gamma = 0$, $j = 1$.
-/
theorem thm3_nonvacuous_witness :
    ∃ (hp : Fact (Nat.Prime 17)),
      5 < 17 ∧ @legendreSym 17 hp (-10) = -1 ∧ 1 ≤ 1 ∧ 1 ≤ 17 - 1 ∧
      (SeriesModEq 2
          (PowerSeries.dissect (4 * 17 ^ (2 * 0)) ((7 * 17 ^ (2 * 0) - 1) / 6)
            (regDistinctSeries ℤ 2 5))
          (eulerProd ℤ 2 * eulerProd ℤ 5) ∧
        (∀ n : ℕ, regDistinctCount 2 5
          (4 * 17 ^ (2 * 0 + 1) * (17 * n + 1) + (7 * 17 ^ (2 * 0 + 2) - 1) / 6) ≡
            0 [MOD 2]) ∧
        SeriesModEq 2
          (PowerSeries.dissect (20 * 17 ^ (2 * 0)) ((55 * 17 ^ (2 * 0) - 1) / 6)
            (regDistinctSeries ℤ 2 5))
          (eulerProd ℤ 1 * eulerProd ℤ 10) ∧
        (∀ n : ℕ, regDistinctCount 2 5
          (20 * 17 ^ (2 * 0 + 1) * (17 * n + 1) + (55 * 17 ^ (2 * 0 + 2) - 1) / 6) ≡
            0 [MOD 2])) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hleg : legendreSym 17 (-10) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    rintro ⟨y, hy⟩
    fin_cases y <;> revert hy <;> decide
  exact ⟨inferInstance, by decide, hleg, by decide, by decide,
    thm3 (by decide) hleg (by decide) (by decide) 0⟩

end Theorem3

/-! ### 3. Infinite Modulo-$4$ Congruence Families (`thm4`) -/

section Theorem4

private theorem dissect_two_zero_regDistinctSeries_two_five_two_dissect (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (regDistinctSeries R 2 5) =
      PowerSeries.expand 2 (NeZero.ne 2)
          (eulerProd R 2 * eulerProd R 20 ^ 5 *
            Ring.inverse
              (eulerProd R 1 * eulerProd R 5 ^ 2 * eulerProd R 10 * eulerProd R 40 ^ 2)) +
        PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
          (2 * PowerSeries.X ^ 2 * eulerProd R 2 * eulerProd R 10 * eulerProd R 40 ^ 2 *
            Ring.inverse (eulerProd R 1 * eulerProd R 5 ^ 2 * eulerProd R 20)) := by
  have u1 : IsUnit (eulerProd R 1 * eulerProd R 5 ^ 2 * eulerProd R 10 * eulerProd R 40 ^ 2) :=
    (((isUnit_eulerProd R one_ne_zero).mul ((isUnit_eulerProd R (NeZero.ne 5)).pow 2)).mul
      (isUnit_eulerProd R (NeZero.ne 10))).mul ((isUnit_eulerProd R (NeZero.ne 40)).pow 2)
  have u2 : IsUnit (eulerProd R 1 * eulerProd R 5 ^ 2 * eulerProd R 20) :=
    ((isUnit_eulerProd R one_ne_zero).mul ((isUnit_eulerProd R (NeZero.ne 5)).pow 2)).mul
      (isUnit_eulerProd R (NeZero.ne 20))
  have u1e : IsUnit (eulerProd R 2 * eulerProd R 10 ^ 2 * eulerProd R 20 * eulerProd R 80 ^ 2) :=
    (((isUnit_eulerProd R (NeZero.ne 2)).mul ((isUnit_eulerProd R (NeZero.ne 10)).pow 2)).mul
      (isUnit_eulerProd R (NeZero.ne 20))).mul ((isUnit_eulerProd R (NeZero.ne 80)).pow 2)
  have u2e : IsUnit (eulerProd R 2 * eulerProd R 10 ^ 2 * eulerProd R 40) :=
    ((isUnit_eulerProd R (NeZero.ne 2)).mul ((isUnit_eulerProd R (NeZero.ne 10)).pow 2)).mul
      (isUnit_eulerProd R (NeZero.ne 40))
  have u10_3 : IsUnit (eulerProd R 10 ^ 3) := (isUnit_eulerProd R (NeZero.ne 10)).pow 3
  have u10_3_20 : IsUnit (eulerProd R 10 ^ 3 * eulerProd R 20) :=
    u10_3.mul (isUnit_eulerProd R (NeZero.ne 20))
  have u10_80 : IsUnit (eulerProd R 10 ^ 5 * eulerProd R 80 ^ 2) :=
    ((isUnit_eulerProd R (NeZero.ne 10)).pow 5).mul ((isUnit_eulerProd R (NeZero.ne 80)).pow 2)
  have u10_40 : IsUnit (eulerProd R 10 ^ 5 * eulerProd R 40) :=
    ((isUnit_eulerProd R (NeZero.ne 10)).pow 5).mul (isUnit_eulerProd R (NeZero.ne 40))
  have u2_20 : IsUnit (eulerProd R 2 * eulerProd R 20) :=
    (isUnit_eulerProd R (NeZero.ne 2)).mul (isUnit_eulerProd R (NeZero.ne 20))
  have u5sq : IsUnit (eulerProd R 5 ^ 2) := (isUnit_eulerProd R (NeZero.ne 5)).pow 2
  have ht1 :
      Ring.inverse (eulerProd R 5 ^ 2) =
        eulerProd R 40 ^ 5 * Ring.inverse (eulerProd R 10 ^ 5 * eulerProd R 80 ^ 2) +
          2 * PowerSeries.X ^ 5 *
            (eulerProd R 20 ^ 2 * eulerProd R 80 ^ 2 *
              Ring.inverse (eulerProd R 10 ^ 5 * eulerProd R 40)) := by
    have h := congrArg (PowerSeries.expand 5 (NeZero.ne 5))
      (two_dissection_inv_eulerProd_one_sq R)
    have ua : IsUnit (eulerProd R 1 ^ 2) := (isUnit_eulerProd R one_ne_zero).pow 2
    have ub : IsUnit (eulerProd R 2 ^ 5 * eulerProd R 16 ^ 2) :=
      ((isUnit_eulerProd R (NeZero.ne 2)).pow 5).mul ((isUnit_eulerProd R (NeZero.ne 16)).pow 2)
    have uc : IsUnit (eulerProd R 2 ^ 5 * eulerProd R 8) :=
      ((isUnit_eulerProd R (NeZero.ne 2)).pow 5).mul (isUnit_eulerProd R (NeZero.ne 8))
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
      expand_ringInverse_of_isUnit (NeZero.ne 5) ua,
      expand_ringInverse_of_isUnit (NeZero.ne 5) ub,
      expand_ringInverse_of_isUnit (NeZero.ne 5) uc, expand_eulerProd] at h
    norm_num only at h; exact h
  have hRHS_eq :
      PowerSeries.expand 2 (NeZero.ne 2)
          (eulerProd R 2 * eulerProd R 20 ^ 5 *
            Ring.inverse
              (eulerProd R 1 * eulerProd R 5 ^ 2 * eulerProd R 10 * eulerProd R 40 ^ 2)) +
        PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
          (2 * PowerSeries.X ^ 2 * eulerProd R 2 * eulerProd R 10 * eulerProd R 40 ^ 2 *
            Ring.inverse (eulerProd R 1 * eulerProd R 5 ^ 2 * eulerProd R 20)) =
        eulerProd R 4 * eulerProd R 40 ^ 5 *
            Ring.inverse
              (eulerProd R 2 * eulerProd R 10 ^ 2 * eulerProd R 20 * eulerProd R 80 ^ 2) +
          2 * PowerSeries.X ^ 5 * (eulerProd R 4 * eulerProd R 20 * eulerProd R 80 ^ 2 *
            Ring.inverse (eulerProd R 2 * eulerProd R 10 ^ 2 * eulerProd R 40)) := by
    simp only [map_mul, map_pow, map_ofNat, PowerSeries.expand_X, expand_eulerProd,
      expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
      expand_ringInverse_of_isUnit (NeZero.ne 2) u2]
    norm_num only
    ring
  have hinv_split :
      Ring.inverse (eulerProd R 2 * eulerProd R 5 ^ 2 * eulerProd R 20) =
        Ring.inverse (eulerProd R 2 * eulerProd R 20) * Ring.inverse (eulerProd R 5 ^ 2) := by
    rw [show eulerProd R 2 * eulerProd R 5 ^ 2 * eulerProd R 20 =
        (eulerProd R 2 * eulerProd R 20) * eulerProd R 5 ^ 2 by ring]
    exact ringInverse_mul u2_20 u5sq
  have hterm1 :
      Ring.inverse (eulerProd R 2 * eulerProd R 20) *
          Ring.inverse (eulerProd R 10 ^ 5 * eulerProd R 80 ^ 2) =
        Ring.inverse (eulerProd R 10 ^ 3) *
          Ring.inverse
            (eulerProd R 2 * eulerProd R 10 ^ 2 * eulerProd R 20 * eulerProd R 80 ^ 2) := by
    rw [← ringInverse_mul u2_20 u10_80, ← ringInverse_mul u10_3 u1e]
    congr 1; ring
  have hterm2 :
      Ring.inverse (eulerProd R 2 * eulerProd R 20) *
          Ring.inverse (eulerProd R 10 ^ 5 * eulerProd R 40) =
        Ring.inverse (eulerProd R 10 ^ 3 * eulerProd R 20) *
          Ring.inverse (eulerProd R 2 * eulerProd R 10 ^ 2 * eulerProd R 40) := by
    rw [← ringInverse_mul u2_20 u10_40, ← ringInverse_mul u10_3_20 u2e]
    congr 1; ring
  rw [dissect_two_zero_regDistinctSeries_two_five, hRHS_eq, hinv_split, ht1]
  calc
    eulerProd R 4 * eulerProd R 10 ^ 3 *
        (Ring.inverse (eulerProd R 2 * eulerProd R 20) *
          (eulerProd R 40 ^ 5 * Ring.inverse (eulerProd R 10 ^ 5 * eulerProd R 80 ^ 2) +
            2 * PowerSeries.X ^ 5 * (eulerProd R 20 ^ 2 * eulerProd R 80 ^ 2 *
              Ring.inverse (eulerProd R 10 ^ 5 * eulerProd R 40))))
      = eulerProd R 4 * eulerProd R 40 ^ 5 * eulerProd R 10 ^ 3 *
            (Ring.inverse (eulerProd R 2 * eulerProd R 20) *
              Ring.inverse (eulerProd R 10 ^ 5 * eulerProd R 80 ^ 2)) +
          2 * PowerSeries.X ^ 5 * (eulerProd R 4 * eulerProd R 20 * eulerProd R 80 ^ 2 *
            (eulerProd R 10 ^ 3 * eulerProd R 20) *
            (Ring.inverse (eulerProd R 2 * eulerProd R 20) *
              Ring.inverse (eulerProd R 10 ^ 5 * eulerProd R 40))) := by ring
    _ = eulerProd R 4 * eulerProd R 40 ^ 5 *
            ((eulerProd R 10 ^ 3 * Ring.inverse (eulerProd R 10 ^ 3)) *
              Ring.inverse
                (eulerProd R 2 * eulerProd R 10 ^ 2 * eulerProd R 20 * eulerProd R 80 ^ 2)) +
          2 * PowerSeries.X ^ 5 * (eulerProd R 4 * eulerProd R 20 * eulerProd R 80 ^ 2 *
            ((eulerProd R 10 ^ 3 * eulerProd R 20 *
                Ring.inverse (eulerProd R 10 ^ 3 * eulerProd R 20)) *
              Ring.inverse (eulerProd R 2 * eulerProd R 10 ^ 2 * eulerProd R 40))) := by
          rw [hterm1, hterm2]; ring
    _ = _ := by
          rw [Ring.mul_inverse_cancel _ u10_3, Ring.mul_inverse_cancel _ u10_3_20, one_mul,
            one_mul]

/-- Exact $(4, 2)$-dissection of $A_{2, 5}(X)$ over any commutative ring $R$:
`dissect 4 2 (A_{2, 5}(X)) = 2 X^2 f_2 f_{10} f_{40}^2 / (f_1 f_5^2 f_{20})`. -/
theorem dissect_four_two_regDistinctSeries_two_five (R : Type*) [CommRing R] :
    PowerSeries.dissect 4 2 (regDistinctSeries R 2 5) =
      2 * PowerSeries.X ^ 2 * eulerProd R 2 * eulerProd R 10 * eulerProd R 40 ^ 2 *
        Ring.inverse (eulerProd R 1 * eulerProd R 5 ^ 2 * eulerProd R 20) := by
  rw [show 4 = 2 * 2 from rfl, show 2 = 0 + 2 * 1 from rfl, ← dissect_dissect]
  exact PowerSeries.dissect_two_one_of_eq
    (dissect_two_zero_regDistinctSeries_two_five_two_dissect R)

/-- Base-case congruence modulo $4$:
`dissect 4 2 (A_{2, 5}(X)) ≡ 2 X^2 f_1 f_{20}^3 (mod 4)`. -/
theorem dissect_four_two_regDistinctSeries_two_five_mod_four :
    SeriesModEq 4 (PowerSeries.dissect 4 2 (regDistinctSeries ℤ 2 5))
      (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) := by
  rw [dissect_four_two_regDistinctSeries_two_five,
    show 2 * PowerSeries.X ^ 2 * eulerProd ℤ 2 * eulerProd ℤ 10 * eulerProd ℤ 40 ^ 2 *
        Ring.inverse (eulerProd ℤ 1 * eulerProd ℤ 5 ^ 2 * eulerProd ℤ 20) =
      2 * (PowerSeries.X ^ 2 * eulerProd ℤ 2 * eulerProd ℤ 10 * eulerProd ℤ 40 ^ 2 *
        Ring.inverse (eulerProd ℤ 1 * eulerProd ℤ 5 ^ 2 * eulerProd ℤ 20)) by ring,
    show 2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3 =
      2 * (PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) by ring]
  refine seriesModEq_four_of_two ?_
  rw [seriesModEq_iff_map_zmod]
  have u : IsUnit (eulerProd ℤ 1 * eulerProd ℤ 5 ^ 2 * eulerProd ℤ 20) :=
    ((isUnit_eulerProd ℤ one_ne_zero).mul ((isUnit_eulerProd ℤ (NeZero.ne 5)).pow 2)).mul
      (isUnit_eulerProd ℤ (NeZero.ne 20))
  simp only [map_mul, map_pow, map_eulerProd, PowerSeries.map_X,
    map_ringInverse_of_isUnit _ u]
  have u' : IsUnit (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5 ^ 2 * eulerProd (ZMod 2) 20) :=
    ((isUnit_eulerProd (ZMod 2) one_ne_zero).mul
      ((isUnit_eulerProd (ZMod 2) (NeZero.ne 5)).pow 2)).mul
      (isUnit_eulerProd (ZMod 2) (NeZero.ne 20))
  symm
  refine eq_mul_ringInverse_of_mul_eq u' ?_
  calc
    PowerSeries.X ^ 2 * eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 20 ^ 3 *
        (eulerProd (ZMod 2) 1 * eulerProd (ZMod 2) 5 ^ 2 * eulerProd (ZMod 2) 20)
      = PowerSeries.X ^ 2 * eulerProd (ZMod 2) 1 ^ 2 * eulerProd (ZMod 2) 5 ^ 2 *
          (eulerProd (ZMod 2) 20 ^ 2) ^ 2 := by ring
    _ = PowerSeries.X ^ 2 * eulerProd (ZMod 2) (2 * 1) * eulerProd (ZMod 2) (2 * 5) *
          eulerProd (ZMod 2) (2 * 20) ^ 2 := by
          rw [eulerProd_zmod_two_sq 1, eulerProd_zmod_two_sq 5, eulerProd_zmod_two_sq 20]
    _ = _ := by norm_num only

private theorem five_pow_two_mul_mod_six (β : ℕ) : 5 ^ (2 * β) % 6 = 1 := by
  induction β with
  | zero => simp
  | succ β ih =>
    rw [show 2 * (β + 1) = 2 * β + 2 by ring, pow_add, Nat.mul_mod, ih]; decide

private theorem thm4_offset_add {a m k : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) (hmod : (a * m) % 6 = 1) :
    (a * m - 1) / 6 + 4 * m * k = ((a + 24 * k) * m - 1) / 6 := by
  have hdvd : 6 ∣ a * m - 1 := by omega
  have h6 : 6 * ((a * m - 1) / 6) = a * m - 1 := Nat.mul_div_cancel' hdvd
  have ham : 1 ≤ a * m := Nat.mul_pos ha hm
  have hmul : 6 * ((a * m - 1) / 6 + 4 * m * k) = (a + 24 * k) * m - 1 := by
    calc
      6 * ((a * m - 1) / 6 + 4 * m * k)
        = (a * m - 1) + 24 * k * m := by linarith [h6]
      _ = (a * m + 24 * k * m) - 1 := by omega
      _ = (a + 24 * k) * m - 1 := by ring_nf
  rw [← hmul, Nat.mul_div_right _ (by decide)]

private theorem thm4_offset_e10_to_e11 (β : ℕ) :
    (13 * 5 ^ (2 * β) - 1) / 6 + 4 * 5 ^ (2 * β) * 3 = (17 * 5 ^ (2 * β + 1) - 1) / 6 := by
  have h := thm4_offset_add (a := 13) (k := 3) (by decide) (Nat.one_le_pow (2 * β) 5 (by decide))
    (by rw [Nat.mul_mod, five_pow_two_mul_mod_six β])
  rwa [show (13 + 24 * 3) * 5 ^ (2 * β) = 17 * 5 ^ (2 * β + 1) by rw [pow_succ]; ring] at h

private theorem thm4_offset_e11_to_e10 (β : ℕ) :
    (17 * 5 ^ (2 * β + 1) - 1) / 6 + 4 * 5 ^ (2 * β + 1) * 2 =
      (13 * 5 ^ (2 * (β + 1)) - 1) / 6 := by
  have h := thm4_offset_add (a := 17) (k := 2) (by decide)
    (Nat.one_le_pow (2 * β + 1) 5 (by decide))
    (by rw [pow_succ, Nat.mul_mod, Nat.mul_mod _ 5, five_pow_two_mul_mod_six β])
  rwa [show (17 + 24 * 2) * 5 ^ (2 * β + 1) = 13 * 5 ^ (2 * (β + 1)) by
    rw [show 2 * (β + 1) = 2 * β + 1 + 1 by ring, pow_succ (5 : ℕ) (2 * β + 1)]; ring] at h

private theorem thm4_offset_w1_37 (β : ℕ) :
    (13 * 5 ^ (2 * β) - 1) / 6 + 4 * 5 ^ (2 * β) * 1 = (37 * 5 ^ (2 * β) - 1) / 6 :=
  thm4_offset_add (a := 13) (k := 1) (by decide) (Nat.one_le_pow (2 * β) 5 (by decide))
    (by rw [Nat.mul_mod, five_pow_two_mul_mod_six β])

private theorem thm4_offset_w3_41 (β : ℕ) :
    (17 * 5 ^ (2 * β + 1) - 1) / 6 + 4 * 5 ^ (2 * β + 1) * 1 =
      (41 * 5 ^ (2 * β + 1) - 1) / 6 :=
  thm4_offset_add (a := 17) (k := 1) (by decide) (Nat.one_le_pow (2 * β + 1) 5 (by decide))
    (by rw [pow_succ, Nat.mul_mod, Nat.mul_mod _ 5, five_pow_two_mul_mod_six β])

private theorem thm4_offset_w3_89 (β : ℕ) :
    (17 * 5 ^ (2 * β + 1) - 1) / 6 + 4 * 5 ^ (2 * β + 1) * 3 =
      (89 * 5 ^ (2 * β + 1) - 1) / 6 :=
  thm4_offset_add (a := 17) (k := 3) (by decide) (Nat.one_le_pow (2 * β + 1) 5 (by decide))
    (by rw [pow_succ, Nat.mul_mod, Nat.mul_mod _ 5, five_pow_two_mul_mod_six β])

private theorem dissect_five_zero_X_pow_two_mul {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.dissect 5 0 (PowerSeries.X ^ 2 * f) =
      PowerSeries.X * PowerSeries.dissect 5 3 f := by
  ext n
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow_mul']
  rcases n with _ | m
  · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ 5 * (m + 1) + 0) h,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dissect]
    congr 1

private theorem dissect_five_one_X_pow_two_mul {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.dissect 5 1 (PowerSeries.X ^ 2 * f) =
      PowerSeries.X * PowerSeries.dissect 5 4 f := by
  ext n
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow_mul']
  rcases n with _ | m
  · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ 5 * (m + 1) + 1) h,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dissect]
    congr 1

private theorem dissect_five_three_X_pow_two_mul {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.dissect 5 3 (PowerSeries.X ^ 2 * f) = PowerSeries.dissect 5 1 f := by
  ext n
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ 5 * n + 3) h,
    PowerSeries.coeff_dissect]
  congr 1

private theorem dissect_e10_rhs :
    PowerSeries.dissect 5 3 (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) =
      -(2 * (eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5)) := by
  rw [show 2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3 =
      (PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 2 * eulerProd ℤ 1)) *
        PowerSeries.expand 5 (NeZero.ne 5) (eulerProd ℤ 4 ^ 3) by
    simp only [map_pow, expand_eulerProd, map_ofNat]; norm_num only; ring]
  rw [PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide), PowerSeries.dissect_C_mul,
    dissect_five_three_X_pow_two_mul, dissect_five_one_eulerProd_one, map_ofNat]
  ring

private theorem thm4_e10_e11_pair (β : ℕ) :
    SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * β)) ((13 * 5 ^ (2 * β) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) ∧
      SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * β + 1)) ((17 * 5 ^ (2 * β + 1) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5) := by
  have step1 : ∀ k : ℕ,
      SeriesModEq 4
          (PowerSeries.dissect (4 * 5 ^ (2 * k)) ((13 * 5 ^ (2 * k) - 1) / 6)
            (regDistinctSeries ℤ 2 5))
          (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) →
        SeriesModEq 4
          (PowerSeries.dissect (4 * 5 ^ (2 * k + 1)) ((17 * 5 ^ (2 * k + 1) - 1) / 6)
            (regDistinctSeries ℤ 2 5))
          (2 * eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5) := by
    intro k hk
    have hdis := hk.dissect 5 3
    rw [dissect_dissect, show 4 * 5 ^ (2 * k) * 5 = 4 * 5 ^ (2 * k + 1) by ring,
      thm4_offset_e10_to_e11 k, dissect_e10_rhs] at hdis
    have hres := hdis.trans (seriesModEq_four_neg_two_mul (eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5))
    rwa [← mul_assoc] at hres
  induction β with
  | zero =>
    have h0 : SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * 0)) ((13 * 5 ^ (2 * 0) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) := by
      simpa using dissect_four_two_regDistinctSeries_two_five_mod_four
    exact ⟨h0, step1 0 h0⟩
  | succ β ih =>
    have h11 := ih.2
    have hdis := h11.dissect 5 2
    rw [dissect_dissect,
      show 4 * 5 ^ (2 * β + 1) * 5 = 4 * 5 ^ (2 * (β + 1)) by ring,
      thm4_offset_e11_to_e10 β] at hdis
    have hrhs : PowerSeries.dissect 5 2 (2 * eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5) =
        5 * (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) := by
      rw [eulerProd_of_ne_zero ℤ (NeZero.ne 5), show 2 * eulerProd ℤ 4 ^ 3 *
          PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries ℤ) =
          (PowerSeries.C (2 : ℤ) * eulerProd ℤ 4 ^ 3) *
            PowerSeries.expand 5 (NeZero.ne 5) (eulerProd ℤ 1) by
          rw [eulerProd_one, map_ofNat],
        PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide), PowerSeries.dissect_C_mul,
        dissect_five_two_eulerProd_four_cube, map_ofNat]
      ring
    have h5mod1 : SeriesModEq 4
        (5 * (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3))
        (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) := by
      rw [seriesModEq_def]
      intro m
      rw [← map_ofNat PowerSeries.C 5, PowerSeries.coeff_C_mul]
      exact (show (5 : ℤ) ≡ 1 [ZMOD 4] by decide).mul_right _ |>.trans (by rw [one_mul])
    rw [hrhs] at hdis
    have hnext := hdis.trans h5mod1
    exact ⟨hnext, step1 (β + 1) hnext⟩

/-- First congruence family modulo $4$ along $4 \cdot 5^{2\beta} n + (13 \cdot 5^{2\beta} - 1)/6$:
`dissect (4 * 5^(2*β)) ((13 * 5^(2*β) - 1)/6) (A_{2, 5}(X)) ≡ 2 X^2 f_1 f_{20}^3 (mod 4)`. -/
theorem thm4_eq_e10 :
    ∀ β : ℕ,
      SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * β)) ((13 * 5 ^ (2 * β) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) :=
  fun β ↦ (thm4_e10_e11_pair β).1

/-- Second congruence family modulo $4$ along $4 \cdot 5^{2\beta+1} n +
(17 \cdot 5^{2\beta+1} - 1)/6$:
`dissect (4 * 5^(2*β+1)) ((17 * 5^(2*β+1) - 1)/6) (A_{2, 5}(X)) ≡ 2 f_4^3 f_5 (mod 4)`. -/
theorem thm4_eq_e11 :
    ∀ β : ℕ,
      SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * β + 1)) ((17 * 5 ^ (2 * β + 1) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5) :=
  fun β ↦ (thm4_e10_e11_pair β).2

/-- Congruence modulo $4$ along $4 \cdot 5^{2\beta+1} n + (w_1 \cdot 5^{2\beta} - 1)/6$ for
$w_1 \in \{13, 37\}$. -/
theorem thm4_eq_e12 :
    ∀ {w₁ : ℕ}, w₁ ∈ ({13, 37} : Finset ℕ) → ∀ β n : ℕ,
      regDistinctCount 2 5 (4 * 5 ^ (2 * β + 1) * n + (w₁ * 5 ^ (2 * β) - 1) / 6) ≡ 0 [MOD 4] :=
  by
  intro w₁ hw₁ β n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁
  have hrhs_base : 2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3 =
      (PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 2 * eulerProd ℤ 1)) *
        PowerSeries.expand 5 (NeZero.ne 5) (eulerProd ℤ 4 ^ 3) := by
    simp only [map_pow, expand_eulerProd, map_ofNat]; norm_num only; ring
  rcases hw₁ with rfl | rfl
  · have hdis := (thm4_eq_e10 β).dissect 5 0
    rw [dissect_dissect, show 4 * 5 ^ (2 * β) * 5 = 4 * 5 ^ (2 * β + 1) by ring, mul_zero,
      add_zero, hrhs_base, PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide),
      PowerSeries.dissect_C_mul, dissect_five_zero_X_pow_two_mul,
      dissect_five_three_eulerProd_one, mul_zero, mul_zero, zero_mul] at hdis
    have hc := hdis.coeff n
    rw [PowerSeries.coeff_dissect, map_zero, coeff_regDistinctSeries,
      ← Nat.cast_zero (R := ℤ), Int.natCast_modEq_iff] at hc
    exact hc
  · have hdis := (thm4_eq_e10 β).dissect 5 1
    rw [dissect_dissect, show 4 * 5 ^ (2 * β) * 5 = 4 * 5 ^ (2 * β + 1) by ring,
      thm4_offset_w1_37 β, hrhs_base, PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide),
      PowerSeries.dissect_C_mul, dissect_five_one_X_pow_two_mul, dissect_five_four_eulerProd_one,
      mul_zero, mul_zero, zero_mul] at hdis
    have hc := hdis.coeff n
    rw [PowerSeries.coeff_dissect, map_zero, coeff_regDistinctSeries,
      ← Nat.cast_zero (R := ℤ), Int.natCast_modEq_iff] at hc
    exact hc

/-- Congruence modulo $4$ along $4 \cdot 5^{2(\beta+1)} n + (w_3 \cdot 5^{2\beta+1} - 1)/6$ for
$w_3 \in \{41, 89\}$. -/
theorem thm4_eq_e13 :
    ∀ {w₃ : ℕ}, w₃ ∈ ({41, 89} : Finset ℕ) → ∀ β n : ℕ,
      regDistinctCount 2 5
        (4 * 5 ^ (2 * (β + 1)) * n + (w₃ * 5 ^ (2 * β + 1) - 1) / 6) ≡ 0 [MOD 4] := by
  intro w₃ hw₃ β n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw₃
  have hrhs_base : 2 * eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5 =
      (PowerSeries.C (2 : ℤ) * eulerProd ℤ 4 ^ 3) *
        PowerSeries.expand 5 (NeZero.ne 5) (eulerProd ℤ 1) := by
    rw [eulerProd_of_ne_zero ℤ (NeZero.ne 5), eulerProd_one, map_ofNat]
  rcases hw₃ with rfl | rfl
  · have hdis := (thm4_eq_e11 β).dissect 5 1
    rw [dissect_dissect, show 4 * 5 ^ (2 * β + 1) * 5 = 4 * 5 ^ (2 * (β + 1)) by ring,
      thm4_offset_w3_41 β, hrhs_base, PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide),
      PowerSeries.dissect_C_mul, dissect_five_one_eulerProd_four_cube, mul_zero, zero_mul] at hdis
    have hc := hdis.coeff n
    rw [PowerSeries.coeff_dissect, map_zero, coeff_regDistinctSeries,
      ← Nat.cast_zero (R := ℤ), Int.natCast_modEq_iff] at hc
    exact hc
  · have hdis := (thm4_eq_e11 β).dissect 5 3
    rw [dissect_dissect, show 4 * 5 ^ (2 * β + 1) * 5 = 4 * 5 ^ (2 * (β + 1)) by ring,
      thm4_offset_w3_89 β, hrhs_base, PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide),
      PowerSeries.dissect_C_mul, dissect_five_three_eulerProd_four_cube, mul_zero, zero_mul]
      at hdis
    have hc := hdis.coeff n
    rw [PowerSeries.coeff_dissect, map_zero, coeff_regDistinctSeries,
      ← Nat.cast_zero (R := ℤ), Int.natCast_modEq_iff] at hc
    exact hc

/-- Infinite congruence families modulo $4$ for $(2, 5)$-regular distinct partitions along powers
of $5$. -/
theorem thm4 {w₁ w₃ : ℕ} (hw₁ : w₁ ∈ ({13, 37} : Finset ℕ))
    (hw₃ : w₃ ∈ ({41, 89} : Finset ℕ)) (β : ℕ) :
    SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * β)) ((13 * 5 ^ (2 * β) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) ∧
      SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * β + 1)) ((17 * 5 ^ (2 * β + 1) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5) ∧
      (∀ n : ℕ, regDistinctCount 2 5
        (4 * 5 ^ (2 * β + 1) * n + (w₁ * 5 ^ (2 * β) - 1) / 6) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, regDistinctCount 2 5
        (4 * 5 ^ (2 * (β + 1)) * n + (w₃ * 5 ^ (2 * β + 1) - 1) / 6) ≡ 0 [MOD 4]) :=
  ⟨thm4_eq_e10 β, thm4_eq_e11 β, thm4_eq_e12 hw₁ β, thm4_eq_e13 hw₃ β⟩

/-- Concrete sample evaluation of the modulo-$4$ congruences at $\beta = 0$, $w_1 = 13$,
$w_3 = 41$, and $n = 0$. -/
theorem thm4_concrete_witness :
    (13 : ℕ) ∈ ({13, 37} : Finset ℕ) ∧ (41 : ℕ) ∈ ({41, 89} : Finset ℕ) ∧
      SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * 0)) ((13 * 5 ^ (2 * 0) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * PowerSeries.X ^ 2 * eulerProd ℤ 1 * eulerProd ℤ 20 ^ 3) ∧
      SeriesModEq 4
        (PowerSeries.dissect (4 * 5 ^ (2 * 0 + 1)) ((17 * 5 ^ (2 * 0 + 1) - 1) / 6)
          (regDistinctSeries ℤ 2 5))
        (2 * eulerProd ℤ 4 ^ 3 * eulerProd ℤ 5) ∧
      regDistinctCount 2 5 (4 * 5 ^ (2 * 0 + 1) * 0 + (13 * 5 ^ (2 * 0) - 1) / 6) ≡ 0 [MOD 4] ∧
      regDistinctCount 2 5 (4 * 5 ^ (2 * (0 + 1)) * 0 + (41 * 5 ^ (2 * 0 + 1) - 1) / 6) ≡
        0 [MOD 4] := by
  have h13 : (13 : ℕ) ∈ ({13, 37} : Finset ℕ) := by decide
  have h41 : (41 : ℕ) ∈ ({41, 89} : Finset ℕ) := by decide
  obtain ⟨h10, h11, h12, h13'⟩ := thm4 h13 h41 0
  exact ⟨h13, h41, h10, h11, h12 0, h13' 0⟩

end Theorem4

end Papers.arxiv_2104_05303
