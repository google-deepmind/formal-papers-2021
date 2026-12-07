module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Kotsireas, Christoph Koutschan,
   "Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)", arXiv:2101.03116v3,
   https://arxiv.org/abs/2101.03116, DOI: https://doi.org/10.1002/jcd.21806. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LegendrePair.FinCompression

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic PSD Spectrum and Three-Squares Obstruction for Lengths Divisible by Three

This module formalizes the theoretical and algorithmic results on the $(\ell / 3)$-rd power
spectral density values of Legendre pairs of length $\ell \equiv 0 \pmod 3$, proved under
standard Lean axioms:

1. Exact evaluation of $\mathrm{DFT}(A, \ell / 3)$ and $\mathrm{PSD}(A, \ell / 3)$ on the
   $3$-compressed sequence $(A_1, A_2, A_3)$, and the Jacobi--Trudi identity
   $e_2 = p_1^2 / 2 - p_2 / 2$.
2. Unconditional sum-of-three-squares formula
   $\mathrm{PSD}(A, m) = \frac{3}{2}(A_1^2 + A_2^2 + A_3^2) - \frac{1}{2}$ and six-squares
   Diophantine identity $A_1^2 + A_2^2 + A_3^2 + B_1^2 + B_2^2 + B_3^2 = 4m + 2$ for every
   Legendre pair of length $\ell = 3m$.
3. Decoupled constraints $\widehat{A}_m + \widehat{B}_m = 2\ell + 2$,
   $3(A_1^2 + A_2^2 + A_3^2) = 2\widehat{A}_m + 1$, congruence obstruction
   $2\widehat{A}_m + 1 \equiv 9 \pmod{24}$ hence $\widehat{A}_m \equiv \widehat{B}_m \equiv 4
   \pmod{12}$, and linear constraint $A_1 + A_2 + A_3 = 1$.
4. Executable spectrum determination (`cubicPsdSpectrum`, `cubicPsdSortedSpectrum`), soundness
   and completeness of `hasCompatibleOddThreeSquaresBool`, completeness for all Legendre pairs
   of length $\ell = 3m$, and exact evaluations for $\ell \in \{3, 117, 129, 147\}$.

## Main declarations

- `Papers.arxiv_2101_03116.dft_div_three_eq`, `Papers.arxiv_2101_03116.psd_div_three_eq`,
  `Papers.arxiv_2101_03116.lemma_psd_length_divisible_by_three`
- `Papers.arxiv_2101_03116.elemSymmTwo_eq_powerSumOne_sq_div_two_sub_powerSumTwo_div_two`,
  `Papers.arxiv_2101_03116.psd_div_three_eq_three_halves_sum_sq_left`,
  `Papers.arxiv_2101_03116.six_squares_diophantine_eq`,
  `Papers.arxiv_2101_03116.corollary_psd_values`
- `Papers.arxiv_2101_03116.cubicPsdNat_add_cubicPsdNat_eq`,
  `Papers.arxiv_2101_03116.three_mul_sum_sq_eq_two_mul_cubicPsdNat_add_one`,
  `Papers.arxiv_2101_03116.two_mul_cubicPsdNat_add_one_mod_twentyFour`,
  `Papers.arxiv_2101_03116.cubicPsdNat_mod_twelve`
- `Papers.arxiv_2101_03116.HasCompatibleOddThreeSquares`,
  `Papers.arxiv_2101_03116.hasCompatibleOddThreeSquaresBool`,
  `Papers.arxiv_2101_03116.hasCompatibleOddThreeSquaresBool_eq_true_iff`,
  `Papers.arxiv_2101_03116.cubicPsdSpectrum`,
  `Papers.arxiv_2101_03116.cubicPsdSortedSpectrum`,
  `Papers.arxiv_2101_03116.mem_cubicPsdSpectrum_of_isLegendrePair`,
  `Papers.arxiv_2101_03116.min_max_mem_cubicPsdSortedSpectrum_of_isLegendrePair`
- `Papers.arxiv_2101_03116.cubicPsdSortedSpectrum_117`,
  `Papers.arxiv_2101_03116.cubicPsdSpectrum_117`,
  `Papers.arxiv_2101_03116.table1_discard_4_232`,
  `Papers.arxiv_2101_03116.cubicPsdSortedSpectrum_129`,
  `Papers.arxiv_2101_03116.cubicPsdSortedSpectrum_147`

## Source correspondence

- `arXiv:2101.03116v3`, Section 2 (``):
  - `` (`main.tex:110-130`): `dft_div_three_eq`,
    `psd_div_three_eq`, `lemma_psd_length_divisible_by_three`.
  - `` (`main.tex:134-150`):
    `elemSymmTwo_eq_powerSumOne_sq_div_two_sub_powerSumTwo_div_two`,
    `cast_elemSymmTwo_eq_powerSumOne_sq_div_two_sub_powerSumTwo_div_two`.
  - ``, ``,
    `` (`main.tex:155-201`):
    `psd_div_three_eq_three_halves_sum_sq_left`, `psd_div_three_eq_three_halves_sum_sq_right`,
    `six_squares_diophantine_eq`, `corollary_psd_values`.
  - ``, ``,
    `` (`main.tex:214-242`): `cubicPsdNat_add_cubicPsdNat_eq`,
    `three_mul_sum_sq_eq_two_mul_cubicPsdNat_add_one`,
    `two_mul_cubicPsdNat_add_one_mod_twentyFour`, `cubicPsdNat_mod_twelve`,
    `sum_compressOfEq_three_eq_one_of_powerSumOne_eq_one`.
  - `` (`main.tex:245-267`): `HasCompatibleOddThreeSquares`,
    `hasCompatibleOddThreeSquaresBool`, `hasCompatibleOddThreeSquaresBool_eq_true_iff`,
    `cubicPsdSpectrum`, `cubicPsdSortedSpectrum`, `mem_cubicPsdSpectrum_of_isLegendrePair`,
    `min_max_mem_cubicPsdSortedSpectrum_of_isLegendrePair`.
  - ``, `` (`main.tex:269-308`), and Sections 4.2--4.3
    (``, ``, `main.tex:605-609, 668-671`):
    `cubicPsdSortedSpectrum_117`, `cubicPsdSpectrum_117`, `table1_discard_4_232`,
    `table1_compatible_28_208`, `table1_compatible_64_172`, `table1_compatible_112_124`,
    `cubicPsdSortedSpectrum_129`, `cubicPsdSpectrum_129`, `cubicPsdSortedSpectrum_147`,
    `cubicPsdSpectrum_147`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq

section CubicDftAndPsd

/-- For an integer sequence of length `ℓ = 3 * m` with `0 < m`, `dft a m` evaluates in terms of
the `3`-compressed entries `𝒜 0`, `𝒜 1`, `𝒜 2` at the primitive cube roots of unity. -/
theorem dft_three_mul_eq {ℓ m : ℕ} (hm : 0 < m) (hℓ : ℓ = 3 * m) (a : Fin ℓ → ℤ) :
    let 𝒜 := compressOfEq 3 m hℓ a
    dft a m = (((𝒜 0 : ℝ) - (𝒜 1 : ℝ) / 2 - (𝒜 2 : ℝ) / 2 : ℝ) : ℂ) +
      (((Real.sqrt 3 / 2) * (𝒜 1 : ℝ) - (Real.sqrt 3 / 2) * (𝒜 2 : ℝ) : ℝ) : ℂ) * Complex.I := by
  dsimp only; rw [dft_eq_cubic_compress hm hℓ a]; simp only [eq_intCast, mul_sub]

/-- For an integer sequence of length `ℓ = 3 * m` with `0 < m`, `psd a m` equals the binary-cubic
quadratic form `𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 - 𝒜 0 * 𝒜 1 - 𝒜 0 * 𝒜 2 - 𝒜 1 * 𝒜 2` on `𝒜`. -/
theorem psd_three_mul_eq {ℓ m : ℕ} (hm : 0 < m) (hℓ : ℓ = 3 * m) (a : Fin ℓ → ℤ) :
    let 𝒜 := compressOfEq 3 m hℓ a
    psd a m =
      ((𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 - 𝒜 0 * 𝒜 1 - 𝒜 0 * 𝒜 2 - 𝒜 1 * 𝒜 2 : ℤ) : ℝ) := by
  dsimp only; rw [psd_eq_cubic_compress hm hℓ a]; simp only [eq_intCast]

/-- For odd length `ℓ` divisible by `3`, `dft a (ℓ / 3)` equals
`(A_1 - A_2 / 2 - A_3 / 2) + ((√3 / 2) A_2 - (√3 / 2) A_3) i` on the `3`-compressed sequence. -/
theorem dft_div_three_eq {ℓ : ℕ} (hodd : Odd ℓ) (hdvd : 3 ∣ ℓ) (a : Fin ℓ → ℤ) :
    let 𝒜 := compressOfEq 3 (ℓ / 3) (Nat.mul_div_cancel' hdvd).symm a
    dft a (ℓ / 3) = (((𝒜 0 : ℝ) - (𝒜 1 : ℝ) / 2 - (𝒜 2 : ℝ) / 2 : ℝ) : ℂ) +
      (((Real.sqrt 3 / 2) * (𝒜 1 : ℝ) - (Real.sqrt 3 / 2) * (𝒜 2 : ℝ) : ℝ) : ℂ) * Complex.I := by
  have hpos : 0 < ℓ := hodd.pos
  exact dft_three_mul_eq (by omega) (Nat.mul_div_cancel' hdvd).symm a

/-- For odd length `ℓ` divisible by `3`, `psd a (ℓ / 3)` equals
`A_1 ^ 2 + A_2 ^ 2 + A_3 ^ 2 - A_1 * A_2 - A_1 * A_3 - A_2 * A_3` on `(A_1, A_2, A_3)`. -/
theorem psd_div_three_eq {ℓ : ℕ} (hodd : Odd ℓ) (hdvd : 3 ∣ ℓ) (a : Fin ℓ → ℤ) :
    let 𝒜 := compressOfEq 3 (ℓ / 3) (Nat.mul_div_cancel' hdvd).symm a
    psd a (ℓ / 3) =
      ((𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 - 𝒜 0 * 𝒜 1 - 𝒜 0 * 𝒜 2 - 𝒜 1 * 𝒜 2 : ℤ) : ℝ) := by
  have hpos : 0 < ℓ := hodd.pos
  exact psd_three_mul_eq (by omega) (Nat.mul_div_cancel' hdvd).symm a

/-- Combined evaluation of both `dft a (ℓ / 3)` and `psd a (ℓ / 3)` for any integer sequence of
odd length `ℓ` divisible by `3` (including every `{-1, +1}`-sequence). -/
theorem lemma_psd_length_divisible_by_three {ℓ : ℕ} (hodd : Odd ℓ) (hdvd : 3 ∣ ℓ)
    (a : Fin ℓ → ℤ) :
    let 𝒜 := compressOfEq 3 (ℓ / 3) (Nat.mul_div_cancel' hdvd).symm a
    dft a (ℓ / 3) = (((𝒜 0 : ℝ) - (𝒜 1 : ℝ) / 2 - (𝒜 2 : ℝ) / 2 : ℝ) : ℂ) +
        (((Real.sqrt 3 / 2) * (𝒜 1 : ℝ) - (Real.sqrt 3 / 2) * (𝒜 2 : ℝ) : ℝ) : ℂ) * Complex.I ∧
      psd a (ℓ / 3) =
        ((𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 - 𝒜 0 * 𝒜 1 - 𝒜 0 * 𝒜 2 - 𝒜 1 * 𝒜 2 : ℤ) : ℝ) :=
  ⟨dft_div_three_eq hodd hdvd a, psd_div_three_eq hodd hdvd a⟩

end CubicDftAndPsd

section JacobiTrudiAndSixSquares

/-- Degree-two Jacobi--Trudi Newton identity on real sequences:
`e_2(a) = p_1(a)^2 / 2 - p_2(a) / 2`. -/
theorem elemSymmTwo_eq_powerSumOne_sq_div_two_sub_powerSumTwo_div_two {ℓ : ℕ} (a : Fin ℓ → ℝ) :
    elemSymmTwo a = powerSumOne a ^ 2 / 2 - powerSumTwo a / 2 := elemSymmTwo_eq_div a

/-- Degree-two Jacobi--Trudi Newton identity for integer sequences cast to `ℝ`. -/
theorem cast_elemSymmTwo_eq_powerSumOne_sq_div_two_sub_powerSumTwo_div_two {ℓ : ℕ}
    (a : Fin ℓ → ℤ) :
    ((elemSymmTwo a : ℤ) : ℝ) =
      ((powerSumOne a : ℤ) : ℝ) ^ 2 / 2 - ((powerSumTwo a : ℤ) : ℝ) / 2 := by
  have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (two_mul_elemSymmTwo_eq a)
  push_cast at h; linarith

/-- For the left member `a` of a Legendre pair of length `ℓ = 3 * m`, `psd a m` equals
`(3 / 2) * (A_1^2 + A_2^2 + A_3^2) - 1 / 2`. -/
theorem psd_div_three_eq_three_halves_sum_sq_left {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    let 𝒜 := compressOfEq 3 m hℓ a
    psd a m = (3 : ℝ) / 2 * ((𝒜 0 : ℝ) ^ 2 + (𝒜 1 : ℝ) ^ 2 + (𝒜 2 : ℝ) ^ 2) - 1 / 2 := by
  dsimp only
  have hm : 0 < m := h.pos_right_of_mul hℓ
  have hpsd := psd_eq_powerSumTwo_sub_elemSymmTwo_compress hm hℓ a
  simp only [eq_intCast, Int.cast_sub] at hpsd
  rw [hpsd, cast_elemSymmTwo_eq_powerSumOne_sq_div_two_sub_powerSumTwo_div_two]
  have hp1 : ((powerSumOne (compressOfEq 3 m hℓ a) : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast h.powerSumOne_compressOfEq_sq_left hℓ
  have hp2 : ((powerSumTwo (compressOfEq 3 m hℓ a) : ℤ) : ℝ) =
      ((compressOfEq 3 m hℓ a 0 : ℤ) : ℝ) ^ 2 + ((compressOfEq 3 m hℓ a 1 : ℤ) : ℝ) ^ 2 +
        ((compressOfEq 3 m hℓ a 2 : ℤ) : ℝ) ^ 2 := by
    rw [powerSumTwo_fin_three]; push_cast; rfl
  rw [hp1, hp2]; ring

/-- For the right member `b` of a Legendre pair of length `ℓ = 3 * m`, `psd b m` equals
`(3 / 2) * (B_1^2 + B_2^2 + B_3^2) - 1 / 2`. -/
theorem psd_div_three_eq_three_halves_sum_sq_right {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    let ℬ := compressOfEq 3 m hℓ b
    psd b m = (3 : ℝ) / 2 * ((ℬ 0 : ℝ) ^ 2 + (ℬ 1 : ℝ) ^ 2 + (ℬ 2 : ℝ) ^ 2) - 1 / 2 :=
  psd_div_three_eq_three_halves_sum_sq_left h.symm hℓ

/-- Six-squares Diophantine identity for any Legendre pair of length `ℓ = 3 * m`:
`A_1^2 + A_2^2 + A_3^2 + B_1^2 + B_2^2 + B_3^2 = 4m + 2`. -/
theorem six_squares_diophantine_eq {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    let 𝒜 := compressOfEq 3 m hℓ a
    let ℬ := compressOfEq 3 m hℓ b
    𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 + ℬ 0 ^ 2 + ℬ 1 ^ 2 + ℬ 2 ^ 2 = 4 * (m : ℤ) + 2 := by
  dsimp only
  have hm : 0 < m := h.pos_right_of_mul hℓ
  have hsum : psd a m + psd b m = 2 * (ℓ : ℝ) + 2 := h.psd_add_psd_eq (by omega) (by omega)
  have ha := psd_div_three_eq_three_halves_sum_sq_left h hℓ
  have hb := psd_div_three_eq_three_halves_sum_sq_right h hℓ
  dsimp only at ha hb
  have hreal :
      ((compressOfEq 3 m hℓ a 0 : ℤ) : ℝ) ^ 2 + ((compressOfEq 3 m hℓ a 1 : ℤ) : ℝ) ^ 2 +
        ((compressOfEq 3 m hℓ a 2 : ℤ) : ℝ) ^ 2 + ((compressOfEq 3 m hℓ b 0 : ℤ) : ℝ) ^ 2 +
        ((compressOfEq 3 m hℓ b 1 : ℤ) : ℝ) ^ 2 + ((compressOfEq 3 m hℓ b 2 : ℤ) : ℝ) ^ 2 =
        4 * (m : ℝ) + 2 := by
    have hℓr : (ℓ : ℝ) = 3 * (m : ℝ) := by exact_mod_cast hℓ
    linarith
  exact_mod_cast hreal

/-- Complete cubic PSD and six-squares corollary for a Legendre pair of length `ℓ` divisible by
`3`, stated directly at `m = ℓ / 3`. -/
theorem corollary_psd_values {ℓ : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hdvd : 3 ∣ ℓ) :
    let m := ℓ / 3
    let hℓ : ℓ = 3 * m := (Nat.mul_div_cancel' hdvd).symm
    let 𝒜 := compressOfEq 3 m hℓ a
    let ℬ := compressOfEq 3 m hℓ b
    (psd a m = (3 : ℝ) / 2 * ((𝒜 0 : ℝ) ^ 2 + (𝒜 1 : ℝ) ^ 2 + (𝒜 2 : ℝ) ^ 2) - 1 / 2 ∧
      psd b m = (3 : ℝ) / 2 * ((ℬ 0 : ℝ) ^ 2 + (ℬ 1 : ℝ) ^ 2 + (ℬ 2 : ℝ) ^ 2) - 1 / 2) ∧
      𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 + ℬ 0 ^ 2 + ℬ 1 ^ 2 + ℬ 2 ^ 2 = 4 * (m : ℤ) + 2 := by
  dsimp only
  have hℓ : ℓ = 3 * (ℓ / 3) := (Nat.mul_div_cancel' hdvd).symm
  exact ⟨⟨psd_div_three_eq_three_halves_sum_sq_left h hℓ,
    psd_div_three_eq_three_halves_sum_sq_right h hℓ⟩, six_squares_diophantine_eq h hℓ⟩

end JacobiTrudiAndSixSquares

section DecoupledConstraintsAndModTwelve

/-- Exact natural-number identity `cubicPsdNat 𝒜 + cubicPsdNat ℬ = 2 * ℓ + 2` for the
`m`-compressed components of a Legendre pair of length `ℓ = 3 * m`. -/
theorem cubicPsdNat_add_cubicPsdNat_eq {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    cubicPsdNat (compressOfEq 3 m hℓ a) + cubicPsdNat (compressOfEq 3 m hℓ b) = 2 * ℓ + 2 := by
  have hm : 0 < m := h.pos_right_of_mul hℓ
  have hsum : psd a m + psd b m = 2 * (ℓ : ℝ) + 2 := h.psd_add_psd_eq (by omega) (by omega)
  rw [psd_div_three_eq_cubicPsdNat hm hℓ a, psd_div_three_eq_cubicPsdNat hm hℓ b] at hsum
  exact_mod_cast hsum

/-- Exact integer three-squares relation `3 * (A_1^2 + A_2^2 + A_3^2) = 2 * cubicPsdNat 𝒜 + 1`
for the left member `a` of a Legendre pair of length `ℓ = 3 * m`. -/
theorem three_mul_sum_sq_eq_two_mul_cubicPsdNat_add_one {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    let 𝒜 := compressOfEq 3 m hℓ a
    3 * (𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2) = 2 * (cubicPsdNat 𝒜 : ℤ) + 1 := by
  dsimp only; set 𝒜 := compressOfEq 3 m hℓ a
  have hp1 : (𝒜 0 + 𝒜 1 + 𝒜 2) ^ 2 = 1 := by
    rw [← powerSumOne_fin_three]; exact h.powerSumOne_compressOfEq_sq_left hℓ
  rw [cast_cubicPsdNat_eq]
  linarith [show 3 * (𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2) -
      2 * (𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 - 𝒜 0 * 𝒜 1 - 𝒜 0 * 𝒜 2 - 𝒜 1 * 𝒜 2) =
      (𝒜 0 + 𝒜 1 + 𝒜 2) ^ 2 by ring]

/-- Exact integer three-squares relation `3 * (B_1^2 + B_2^2 + B_3^2) = 2 * cubicPsdNat ℬ + 1`
for the right member `b` of a Legendre pair of length `ℓ = 3 * m`. -/
theorem three_mul_sum_sq_eq_two_mul_cubicPsdNat_add_one_right {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    let ℬ := compressOfEq 3 m hℓ b
    3 * (ℬ 0 ^ 2 + ℬ 1 ^ 2 + ℬ 2 ^ 2) = 2 * (cubicPsdNat ℬ : ℤ) + 1 :=
  three_mul_sum_sq_eq_two_mul_cubicPsdNat_add_one h.symm hℓ

private lemma odd_sq_emod_eight {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  rcases hx with ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hsq : (2 * (t + t) + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by ring
    rw [hsq]; omega
  · have hsq : (2 * (2 * t + 1) + 1) ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by ring
    rw [hsq]; omega

/-- Modulo-`24` congruence `(2 * cubicPsdNat 𝒜 + 1) % 24 = 9` forced by oddness of the three
compressed entries `𝒜 0`, `𝒜 1`, `𝒜 2`. -/
theorem two_mul_cubicPsdNat_add_one_mod_twentyFour {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    (2 * cubicPsdNat (compressOfEq 3 m hℓ a) + 1) % 24 = 9 := by
  have h0 := odd_sq_emod_eight (h.odd_compressOfEq_left hℓ 0)
  have h1 := odd_sq_emod_eight (h.odd_compressOfEq_left hℓ 1)
  have h2 := odd_sq_emod_eight (h.odd_compressOfEq_left hℓ 2)
  have h3 := three_mul_sum_sq_eq_two_mul_cubicPsdNat_add_one h hℓ
  dsimp only at h3; omega

/-- Modulo-`24` congruence `(2 * cubicPsdNat ℬ + 1) % 24 = 9` for the right member `b`. -/
theorem two_mul_cubicPsdNat_add_one_mod_twentyFour_right {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    (2 * cubicPsdNat (compressOfEq 3 m hℓ b) + 1) % 24 = 9 :=
  two_mul_cubicPsdNat_add_one_mod_twentyFour h.symm hℓ

/-- Modulo-`12` obstruction on the $(\ell / 3)$-rd PSD values of a Legendre pair of length
`ℓ = 3 * m`: both `cubicPsdNat 𝒜 % 12 = 4` and `cubicPsdNat ℬ % 12 = 4`. -/
theorem cubicPsdNat_mod_twelve {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    cubicPsdNat (compressOfEq 3 m hℓ a) % 12 = 4 ∧
      cubicPsdNat (compressOfEq 3 m hℓ b) % 12 = 4 := by
  have ha := two_mul_cubicPsdNat_add_one_mod_twentyFour h hℓ
  have hb := two_mul_cubicPsdNat_add_one_mod_twentyFour_right h hℓ
  omega

/-- Under the standard sum-one normalization `powerSumOne a = 1`, the three compressed entries
satisfy the linear constraint `A_1 + A_2 + A_3 = 1`. -/
theorem sum_compressOfEq_three_eq_one_of_powerSumOne_eq_one {ℓ m : ℕ} (hℓ : ℓ = 3 * m)
    {a : Fin ℓ → ℤ} (hsum : powerSumOne a = 1) :
    compressOfEq 3 m hℓ a 0 + compressOfEq 3 m hℓ a 1 + compressOfEq 3 m hℓ a 2 = 1 := by
  rw [← powerSumOne_fin_three, powerSumOne_compressOfEq 3 m hℓ a, hsum]

end DecoupledConstraintsAndModTwelve

section CubicPsdSpectrumAlgorithm

/-- An ordered triple `(x₁, x₂, x₃)` of odd integers with sum `1` and sum of squares `q`. -/
def IsCompatibleOddTriple (x₁ x₂ x₃ : ℤ) (q : ℕ) : Prop :=
  Odd x₁ ∧ Odd x₂ ∧ Odd x₃ ∧ x₁ + x₂ + x₃ = 1 ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = (q : ℤ)

theorem isCompatibleOddTriple_def (x₁ x₂ x₃ : ℤ) (q : ℕ) :
    IsCompatibleOddTriple x₁ x₂ x₃ q =
      (Odd x₁ ∧ Odd x₂ ∧ Odd x₃ ∧ x₁ + x₂ + x₃ = 1 ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = (q : ℤ)) :=
  propext Iff.rfl

theorem isCompatibleOddTriple_iff {x₁ x₂ x₃ : ℤ} {q : ℕ} :
    IsCompatibleOddTriple x₁ x₂ x₃ q ↔
      Odd x₁ ∧ Odd x₂ ∧ Odd x₃ ∧ x₁ + x₂ + x₃ = 1 ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = (q : ℤ) := Iff.rfl

/-- Existence of three odd integers `(x₁, x₂, x₃)` satisfying `x₁ + x₂ + x₃ = 1` and
`x₁^2 + x₂^2 + x₃^2 = q`. -/
def HasCompatibleOddThreeSquares (q : ℕ) : Prop :=
  ∃ x₁ x₂ x₃ : ℤ, Odd x₁ ∧ Odd x₂ ∧ Odd x₃ ∧ x₁ + x₂ + x₃ = 1 ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = (q : ℤ)

theorem hasCompatibleOddThreeSquares_def (q : ℕ) :
    HasCompatibleOddThreeSquares q = ∃ x₁ x₂ x₃ : ℤ,
      Odd x₁ ∧ Odd x₂ ∧ Odd x₃ ∧ x₁ + x₂ + x₃ = 1 ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = (q : ℤ) :=
  propext Iff.rfl

theorem hasCompatibleOddThreeSquares_iff {q : ℕ} :
    HasCompatibleOddThreeSquares q ↔ ∃ x₁ x₂ x₃ : ℤ,
      Odd x₁ ∧ Odd x₂ ∧ Odd x₃ ∧ x₁ + x₂ + x₃ = 1 ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = (q : ℤ) := Iff.rfl

/-- Equivalent formulation of `HasCompatibleOddThreeSquares` via `IsCompatibleOddTriple`. -/
theorem hasCompatibleOddThreeSquares_iff_exists_triple {q : ℕ} :
    HasCompatibleOddThreeSquares q ↔ ∃ x₁ x₂ x₃ : ℤ, IsCompatibleOddTriple x₁ x₂ x₃ q := Iff.rfl

/-- Structural integer square-root loop stopping as soon as `(acc + 1)^2 > q`. -/
@[expose] def isqrtLoop (q : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc => if (acc + 1) * (acc + 1) ≤ q then isqrtLoop q fuel (acc + 1) else acc

/-- Kernel-reducible integer floor square root `⌊√q⌋`. -/
@[expose] def isqrt (q : ℕ) : ℕ := isqrtLoop q q 0

private lemma lt_succ_isqrtLoop_mul_self (q : ℕ) :
    ∀ fuel acc, q ≤ acc + fuel → q < (isqrtLoop q fuel acc + 1) * (isqrtLoop q fuel acc + 1)
  | 0, acc, hle => by dsimp only [isqrtLoop]; nlinarith
  | fuel + 1, acc, hle => by
      dsimp only [isqrtLoop]; split_ifs with hsq
      · exact lt_succ_isqrtLoop_mul_self q fuel (acc + 1) (by omega)
      · omega

private lemma le_isqrt_of_mul_self_le {k q : ℕ} (hk : k * k ≤ q) : k ≤ isqrt q := by
  have hlt : q < (isqrt q + 1) * (isqrt q + 1) := lt_succ_isqrtLoop_mul_self q q 0 (by omega)
  nlinarith

/-- Candidate odd integers in `[-⌊√q⌋, ⌊√q⌋]` enumerated when testing sum-of-three-squares
solvability for `q`. -/
@[expose] def oddThreeSquaresCandidates (q : ℕ) : List ℤ :=
  let L := isqrt q
  ((List.range (2 * L + 1)).map (fun i : ℕ ↦ (i : ℤ) - (L : ℤ))).filter fun x ↦ x % 2 != 0

theorem oddThreeSquaresCandidates_def (q : ℕ) :
    oddThreeSquaresCandidates q =
      ((List.range (2 * isqrt q + 1)).map (fun i : ℕ ↦ (i : ℤ) - (isqrt q : ℤ))).filter
        fun x ↦ x % 2 != 0 := rfl

/-- Executable Boolean decision procedure testing whether `q` admits an all-odd integer
representation `x₁^2 + x₂^2 + x₃^2 = q` with `x₁ + x₂ + x₃ = 1`. -/
@[expose] def hasCompatibleOddThreeSquaresBool (q : ℕ) : Bool :=
  let odds := oddThreeSquaresCandidates q
  odds.any fun x₁ ↦ odds.any fun x₂ ↦
    let x₃ : ℤ := 1 - x₁ - x₂
    (x₃ % 2 != 0) && (x₁ * x₁ + x₂ * x₂ + x₃ * x₃ == (q : ℤ))

theorem hasCompatibleOddThreeSquaresBool_def (q : ℕ) :
    hasCompatibleOddThreeSquaresBool q =
      (oddThreeSquaresCandidates q).any fun x₁ ↦ (oddThreeSquaresCandidates q).any fun x₂ ↦
        let x₃ : ℤ := 1 - x₁ - x₂
        (x₃ % 2 != 0) && (x₁ * x₁ + x₂ * x₂ + x₃ * x₃ == (q : ℤ)) := rfl

private lemma mem_oddThreeSquaresCandidates_iff {q : ℕ} {x : ℤ} :
    x ∈ oddThreeSquaresCandidates q ↔ |x| ≤ (isqrt q : ℤ) ∧ Odd x := by
  rw [oddThreeSquaresCandidates_def, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hmod⟩
    rw [List.mem_range] at hi; simp only [bne_iff_ne, ne_eq] at hmod
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, Int.odd_iff.mpr (by omega)⟩
  · rintro ⟨habs, hodd⟩
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    have hmod : x % 2 = 1 := Int.odd_iff.mp hodd
    refine ⟨⟨(x + (isqrt q : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    simp only [bne_iff_ne, ne_eq]; omega

private lemma abs_le_isqrt_of_sq_le_nat {x : ℤ} {q : ℕ} (h : x ^ 2 ≤ (q : ℤ)) :
    |x| ≤ (isqrt q : ℤ) := by
  have hsq : ((x.natAbs * x.natAbs : ℕ) : ℤ) = x ^ 2 := by
    rw [Nat.cast_mul, Int.natCast_natAbs, sq, abs_mul_abs_self]
  have hle : x.natAbs ≤ isqrt q := le_isqrt_of_mul_self_le (by exact_mod_cast hsq.symm ▸ h)
  rw [(Int.natCast_natAbs x).symm]; exact_mod_cast hle

/-- Exact equivalence between the executable Boolean check `hasCompatibleOddThreeSquaresBool q`
and the mathematical predicate `HasCompatibleOddThreeSquares q`. -/
@[simp] theorem hasCompatibleOddThreeSquaresBool_eq_true_iff (q : ℕ) :
    hasCompatibleOddThreeSquaresBool q = true ↔ HasCompatibleOddThreeSquares q := by
  rw [hasCompatibleOddThreeSquaresBool_def, hasCompatibleOddThreeSquares_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, hx₃, hsq⟩
    obtain ⟨-, hodd₁⟩ := mem_oddThreeSquaresCandidates_iff.mp hx₁
    obtain ⟨-, hodd₂⟩ := mem_oddThreeSquaresCandidates_iff.mp hx₂
    refine ⟨x₁, x₂, 1 - x₁ - x₂, hodd₁, hodd₂, Int.odd_iff.mpr (by omega), by ring, ?_⟩
    linear_combination hsq
  · rintro ⟨x₁, x₂, x₃, hodd₁, hodd₂, hodd₃, hsum, hsq⟩
    have hx₃ : x₃ = 1 - x₁ - x₂ := by linarith
    have hx₁_le : |x₁| ≤ (isqrt q : ℤ) :=
      abs_le_isqrt_of_sq_le_nat (by nlinarith [sq_nonneg x₂, sq_nonneg x₃])
    have hx₂_le : |x₂| ≤ (isqrt q : ℤ) :=
      abs_le_isqrt_of_sq_le_nat (by nlinarith [sq_nonneg x₁, sq_nonneg x₃])
    have hmod₃ : (1 - x₁ - x₂) % 2 = 1 := hx₃ ▸ Int.odd_iff.mp hodd₃
    refine ⟨x₁, mem_oddThreeSquaresCandidates_iff.mpr ⟨hx₁_le, hodd₁⟩,
      x₂, mem_oddThreeSquaresCandidates_iff.mpr ⟨hx₂_le, hodd₂⟩, by omega, ?_⟩
    rw [← hx₃]; linear_combination hsq

@[simp] theorem hasCompatibleOddThreeSquaresBool_eq_false_iff (q : ℕ) :
    hasCompatibleOddThreeSquaresBool q = false ↔ ¬ HasCompatibleOddThreeSquares q := by
  rw [← Bool.not_eq_true, hasCompatibleOddThreeSquaresBool_eq_true_iff]

/-- Executable spectrum of candidate $(\ell / 3)$-rd PSD pairs `[pa, pb]` for Legendre pairs of
length `ℓ = 3 * m`, enumerating `s = 0, ..., ⌊(ℓ - 1) / 6⌋` with `pa = 12 * s + 4` and
`pb = 2 * ℓ + 2 - pa`. -/
@[expose] def cubicPsdSpectrum (ℓ : ℕ) : List (ℕ × ℕ) :=
  ((List.range ((ℓ - 1) / 6 + 1)).map fun s ↦ (12 * s + 4, 2 * ℓ + 2 - (12 * s + 4))).filter
    fun p ↦ (2 * p.1 + 1) % 3 == 0 && (2 * p.2 + 1) % 3 == 0 &&
      hasCompatibleOddThreeSquaresBool ((2 * p.1 + 1) / 3) &&
      hasCompatibleOddThreeSquaresBool ((2 * p.2 + 1) / 3)

theorem cubicPsdSpectrum_def (ℓ : ℕ) :
    cubicPsdSpectrum ℓ =
      ((List.range ((ℓ - 1) / 6 + 1)).map fun s ↦ (12 * s + 4, 2 * ℓ + 2 - (12 * s + 4))).filter
        fun p ↦ (2 * p.1 + 1) % 3 == 0 && (2 * p.2 + 1) % 3 == 0 &&
          hasCompatibleOddThreeSquaresBool ((2 * p.1 + 1) / 3) &&
          hasCompatibleOddThreeSquaresBool ((2 * p.2 + 1) / 3) := rfl

/-- Logical characterization of membership in `cubicPsdSpectrum ℓ`. -/
theorem mem_cubicPsdSpectrum_iff {ℓ : ℕ} {p : ℕ × ℕ} :
    p ∈ cubicPsdSpectrum ℓ ↔
      (∃ s ≤ (ℓ - 1) / 6, p = (12 * s + 4, 2 * ℓ + 2 - (12 * s + 4))) ∧
        (2 * p.1 + 1) % 3 = 0 ∧ (2 * p.2 + 1) % 3 = 0 ∧
        HasCompatibleOddThreeSquares ((2 * p.1 + 1) / 3) ∧
        HasCompatibleOddThreeSquares ((2 * p.2 + 1) / 3) := by
  rw [cubicPsdSpectrum_def, List.mem_filter, List.mem_map]
  simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq,
    hasCompatibleOddThreeSquaresBool_eq_true_iff, and_assoc]
  exact and_congr_left' ⟨fun ⟨s, hs, hp⟩ ↦ ⟨s, by omega, hp.symm⟩,
    fun ⟨s, hs, hp⟩ ↦ ⟨s, by omega, hp.symm⟩⟩

/-- Symmetry-reduced spectrum retaining pairs `(pa, pb)` in `cubicPsdSpectrum ℓ` with
`pa ≤ pb`. -/
@[expose] def cubicPsdSortedSpectrum (ℓ : ℕ) : List (ℕ × ℕ) :=
  (cubicPsdSpectrum ℓ).filter fun p ↦ p.1 ≤ p.2

theorem cubicPsdSortedSpectrum_def (ℓ : ℕ) :
    cubicPsdSortedSpectrum ℓ = (cubicPsdSpectrum ℓ).filter fun p ↦ p.1 ≤ p.2 := rfl

/-- Logical characterization of membership in `cubicPsdSortedSpectrum ℓ`. -/
@[simp] theorem mem_cubicPsdSortedSpectrum_iff {ℓ : ℕ} {p : ℕ × ℕ} :
    p ∈ cubicPsdSortedSpectrum ℓ ↔ p ∈ cubicPsdSpectrum ℓ ∧ p.1 ≤ p.2 := by
  rw [cubicPsdSortedSpectrum_def, List.mem_filter, decide_eq_true_eq]

/-- Swap symmetry of `cubicPsdSpectrum ℓ` for odd length `ℓ` divisible by `3`. -/
theorem swap_mem_cubicPsdSpectrum {ℓ : ℕ} (hodd : Odd ℓ) (hdvd : 3 ∣ ℓ) {pa pb : ℕ}
    (hmem : (pa, pb) ∈ cubicPsdSpectrum ℓ) :
    (pb, pa) ∈ cubicPsdSpectrum ℓ := by
  rw [mem_cubicPsdSpectrum_iff] at hmem ⊢
  rcases hmem with ⟨⟨s, hs, hp⟩, hpa3, hpb3, hqa, hqb⟩
  injection hp with hpa hpb; rcases hodd with ⟨u, hu⟩
  refine ⟨⟨(ℓ - 1) / 6 - s, by omega, ?_⟩, hpb3, hpa3, hqb, hqa⟩
  ext <;> dsimp only <;> omega

/-- For any Legendre pair `(a, b)` of length `ℓ = 3 * m`, `(2 * cubicPsdNat 𝒜 + 1) / 3` admits a
compatible odd three-squares representation (negating `𝒜` when `powerSumOne 𝒜 = -1`). -/
theorem hasCompatibleOddThreeSquares_cubicPsdNat_left {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    HasCompatibleOddThreeSquares ((2 * cubicPsdNat (compressOfEq 3 m hℓ a) + 1) / 3) := by
  have hodd0 := h.odd_compressOfEq_left hℓ 0
  have hodd1 := h.odd_compressOfEq_left hℓ 1
  have hodd2 := h.odd_compressOfEq_left hℓ 2
  have hsq3 := three_mul_sum_sq_eq_two_mul_cubicPsdNat_add_one h hℓ
  dsimp only at hsq3
  have hsq : compressOfEq 3 m hℓ a 0 ^ 2 + compressOfEq 3 m hℓ a 1 ^ 2 +
      compressOfEq 3 m hℓ a 2 ^ 2 =
      (((2 * cubicPsdNat (compressOfEq 3 m hℓ a) + 1) / 3 : ℕ) : ℤ) := by omega
  have hsum_cases := h.powerSumOne_compressOfEq_eq_one_or_neg_one_left hℓ
  rw [powerSumOne_fin_three] at hsum_cases
  rcases hsum_cases with hpos | hneg
  · exact ⟨_, _, _, hodd0, hodd1, hodd2, hpos, hsq⟩
  · refine ⟨-compressOfEq 3 m hℓ a 0, -compressOfEq 3 m hℓ a 1, -compressOfEq 3 m hℓ a 2,
      hodd0.neg, hodd1.neg, hodd2.neg, by linarith, ?_⟩
    linear_combination hsq

/-- For any Legendre pair `(a, b)` of length `ℓ = 3 * m`, `(2 * cubicPsdNat ℬ + 1) / 3` admits a
compatible odd three-squares representation. -/
theorem hasCompatibleOddThreeSquares_cubicPsdNat_right {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    HasCompatibleOddThreeSquares ((2 * cubicPsdNat (compressOfEq 3 m hℓ b) + 1) / 3) :=
  hasCompatibleOddThreeSquares_cubicPsdNat_left h.symm hℓ

/-- Completeness of `cubicPsdSpectrum`: for every Legendre pair `(a, b)` of length `ℓ = 3 * m`,
the pair `(cubicPsdNat 𝒜, cubicPsdNat ℬ)` belongs to `cubicPsdSpectrum ℓ`. -/
theorem mem_cubicPsdSpectrum_of_isLegendrePair {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    (cubicPsdNat (compressOfEq 3 m hℓ a), cubicPsdNat (compressOfEq 3 m hℓ b)) ∈
      cubicPsdSpectrum ℓ := by
  have hm : 0 < m := h.pos_right_of_mul hℓ
  obtain ⟨hmodA, hmodB⟩ := cubicPsdNat_mod_twelve h hℓ
  have hsum := cubicPsdNat_add_cubicPsdNat_eq h hℓ
  rw [mem_cubicPsdSpectrum_iff]
  refine ⟨⟨cubicPsdNat (compressOfEq 3 m hℓ a) / 12, by omega, ?_⟩, ?_, ?_,
    hasCompatibleOddThreeSquares_cubicPsdNat_left h hℓ,
    hasCompatibleOddThreeSquares_cubicPsdNat_right h hℓ⟩
  · ext <;> dsimp only <;> omega
  · dsimp only; omega
  · dsimp only; omega

/-- Completeness of `cubicPsdSortedSpectrum`: for every Legendre pair `(a, b)` of length
`ℓ = 3 * m`, `(min (cubicPsdNat 𝒜) (cubicPsdNat ℬ), max (cubicPsdNat 𝒜) (cubicPsdNat ℬ))`
belongs to `cubicPsdSortedSpectrum ℓ`. -/
theorem min_max_mem_cubicPsdSortedSpectrum_of_isLegendrePair {ℓ m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = 3 * m) :
    (min (cubicPsdNat (compressOfEq 3 m hℓ a)) (cubicPsdNat (compressOfEq 3 m hℓ b)),
      max (cubicPsdNat (compressOfEq 3 m hℓ a)) (cubicPsdNat (compressOfEq 3 m hℓ b))) ∈
      cubicPsdSortedSpectrum ℓ := by
  set pa := cubicPsdNat (compressOfEq 3 m hℓ a)
  set pb := cubicPsdNat (compressOfEq 3 m hℓ b)
  rw [mem_cubicPsdSortedSpectrum_iff]
  by_cases hle : pa ≤ pb
  · rw [min_eq_left hle, max_eq_right hle]
    exact ⟨mem_cubicPsdSpectrum_of_isLegendrePair h hℓ, hle⟩
  · have hle' : pb ≤ pa := Nat.le_of_not_le hle
    rw [min_eq_right hle', max_eq_left hle']
    exact ⟨mem_cubicPsdSpectrum_of_isLegendrePair h.symm hℓ, hle'⟩

end CubicPsdSpectrumAlgorithm

section ConcreteSpectraAndBenchmarks

/-- Sanity benchmark at length `ℓ = 3`: the unique candidate pair is `(4, 4)`. -/
theorem cubicPsdSpectrum_3 :
    cubicPsdSpectrum 3 = [(4, 4)] ∧ cubicPsdSortedSpectrum 3 = [(4, 4)] := ⟨rfl, rfl⟩

/-- Symmetry-reduced cubic PSD spectrum for Legendre pairs of length `ℓ = 117 = 3 * 39`. -/
theorem cubicPsdSortedSpectrum_117 :
    cubicPsdSortedSpectrum 117 = [(28, 208), (64, 172), (112, 124)] := rfl

/-- Full ordered cubic PSD spectrum for Legendre pairs of length `ℓ = 117 = 3 * 39`. -/
theorem cubicPsdSpectrum_117 :
    cubicPsdSpectrum 117 =
      [(28, 208), (64, 172), (112, 124), (124, 112), (172, 64), (208, 28)] := rfl

/-- Obstruction certificate discarding candidate `[4, 232]` at length `ℓ = 117`: although `q = 3`
admits a compatible odd triple `(1, 1, -1)`, `q = 155` admits no odd sum-one three-squares
representation, so `(4, 232) ∉ cubicPsdSpectrum 117`. -/
theorem table1_discard_4_232 :
    hasCompatibleOddThreeSquaresBool 3 = true ∧ hasCompatibleOddThreeSquaresBool 155 = false ∧
      ¬ HasCompatibleOddThreeSquares 155 ∧ (4, 232) ∉ cubicPsdSpectrum 117 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  rw [← hasCompatibleOddThreeSquaresBool_eq_false_iff]
  rfl

/-- Explicit compatible odd three-squares triples `(1, -3, 3)` for `q = 19` (`pa = 28`) and
`(3, 7, -9)` for `q = 139` (`pb = 208`) at length `ℓ = 117`. -/
theorem table1_compatible_28_208 :
    IsCompatibleOddTriple 1 (-3) 3 19 ∧ IsCompatibleOddTriple 3 7 (-9) 139 := by
  simp only [isCompatibleOddTriple_iff, Int.odd_iff]; decide

/-- Explicit compatible odd three-squares triples `(3, 3, -5)` for `q = 43` (`pa = 64`) and
`(-3, -5, 9)` for `q = 115` (`pb = 172`) at length `ℓ = 117`. -/
theorem table1_compatible_64_172 :
    IsCompatibleOddTriple 3 3 (-5) 43 ∧ IsCompatibleOddTriple (-3) (-5) 9 115 := by
  simp only [isCompatibleOddTriple_iff, Int.odd_iff]; decide

/-- Explicit compatible odd three-squares triples `(-1, -5, 7)` for `q = 75` (`pa = 112`) and
`(3, 5, -7)` for `q = 83` (`pb = 124`) at length `ℓ = 117`. -/
theorem table1_compatible_112_124 :
    IsCompatibleOddTriple (-1) (-5) 7 75 ∧ IsCompatibleOddTriple 3 5 (-7) 83 := by
  simp only [isCompatibleOddTriple_iff, Int.odd_iff]; decide

/-- Symmetry-reduced cubic PSD spectrum for Legendre pairs of length `ℓ = 129 = 3 * 43`. -/
theorem cubicPsdSortedSpectrum_129 :
    cubicPsdSortedSpectrum 129 = [(4, 256), (16, 244), (52, 208), (64, 196), (112, 148)] := rfl

/-- Full ordered cubic PSD spectrum for Legendre pairs of length `ℓ = 129 = 3 * 43`. -/
theorem cubicPsdSpectrum_129 :
    cubicPsdSpectrum 129 =
      [(4, 256), (16, 244), (52, 208), (64, 196), (112, 148),
        (148, 112), (196, 64), (208, 52), (244, 16), (256, 4)] := rfl

/-- Symmetry-reduced cubic PSD spectrum for Legendre pairs of length `ℓ = 147 = 3 * 49`. -/
theorem cubicPsdSortedSpectrum_147 :
    cubicPsdSortedSpectrum 147 =
      [(4, 292), (28, 268), (52, 244), (100, 196), (124, 172), (148, 148)] := rfl

/-- Full ordered cubic PSD spectrum for Legendre pairs of length `ℓ = 147 = 3 * 49`. -/
theorem cubicPsdSpectrum_147 :
    cubicPsdSpectrum 147 =
      [(4, 292), (28, 268), (52, 244), (100, 196), (124, 172), (148, 148),
        (172, 124), (196, 100), (244, 52), (268, 28), (292, 4)] := rfl

end ConcreteSpectraAndBenchmarks

end Papers.arxiv_2101_03116

end
