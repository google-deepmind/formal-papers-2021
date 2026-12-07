module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ziteng Huang, Weijun Fang, Fang-Wei Fu, "New constructions of MDS self-dual and self-orthogonal
codes via GRS codes", arXiv:2103.11665 (v2), https://arxiv.org/abs/2103.11665. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic Finite Fields, Frobenius Power Criteria, and Divisor Parity Lemmas

This module develops finite-field arithmetic for square prime powers `q = r ^ 2` (`Odd r`) inside
`namespace Papers.arxiv_2103_11665`: `r`-th power additivity `(x + y) ^ r = x ^ r + y ^ r`,
squareness of `r`-fixed elements (`𝔽_r^* ⊆ QR_{r^2}`), the Euler-criterion identity
`(u ^ (r - 1)) ^ ((r + 1) / 2) = u ^ ((q - 1) / 2)` for evaluating `quadraticChar F` without
discrete logarithms, primitive-element sign formulas, and the divisor-parity lemmas used in the
`r ≡ 1 (mod 4)` and `r ≡ 3 (mod 4)` GRS constructions.

## Main declarations

* `Papers.arxiv_2103_11665.add_pow_eq_of_card_sq`,
  `Papers.arxiv_2103_11665.natCast_pow_eq_self_of_card_sq`: `r`-th power Frobenius additivity
  `(x + y) ^ r = x ^ r + y ^ r` and fixed-point property `(m : F) ^ r = m` on a finite field of
  order `r ^ 2`.
* `Papers.arxiv_2103_11665.isSquare_of_pow_eq_self`,
  `Papers.arxiv_2103_11665.quadraticChar_of_pow_eq_self`,
  `Papers.arxiv_2103_11665.quadraticChar_natCast_of_card_sq`,
  `Papers.arxiv_2103_11665.quadraticChar_neg_one_of_card_sq`: squareness and `quadraticChar = 1`
  for elements fixed by `x ↦ x ^ r` (including nonzero natural casts and `-1`).
* `Papers.arxiv_2103_11665.quadraticChar_of_pow_sub_one_mul_div_two_eq`: computes
  `quadraticChar F u` from `(u ^ (r - 1)) ^ ((r + 1) / 2)` when `Fintype.card F = r ^ 2` and
  `Odd r`.
* `Papers.arxiv_2103_11665.exists_primitive_unit_of_finite`,
  `Papers.arxiv_2103_11665.primitive_unit_pow_card_div_two`,
  `Papers.arxiv_2103_11665.quadraticChar_unit_pow_generator`: cyclic generator `θ : Fˣ` of order
  `Fintype.card F - 1` and its power parity formula under `quadraticChar F`.
* `Papers.arxiv_2103_11665.two_mul_dvd_sq_sub_one_of_mod_four_eq_two`,
  `Papers.arxiv_2103_11665.two_mul_b_dvd_sq_sub_one_of_mod_four_eq_one`,
  `Papers.arxiv_2103_11665.two_mul_a_dvd_sq_sub_one_of_mod_four_eq_three`: divisibility lemmas
  showing `2 * a ∣ r ^ 2 - 1` and `2 * b ∣ r ^ 2 - 1` under the parameter hypotheses of
  Theorems 1 and 2.

## Source correspondence

* `New-constr-of-MDS-self-dual.tex` (`arXiv:2103.11665v2`, Sec. 3):
  supports Frobenius norms, `𝔽_r^* ⊆ QR_q`, and divisor parity arguments in the proofs of
  Theorems 1 and 2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_11665

section SquareFieldFrobenius

variable {F : Type*} [Field F]

/-- Every `(r + 1)`-th power in a field with `Odd r` is a square. -/
theorem isSquare_pow_add_one {r : ℕ} (hr : Odd r) (y : F) : IsSquare (y ^ (r + 1)) := by
  rcases hr with ⟨m, hm⟩
  refine ⟨y ^ (m + 1), ?_⟩
  rw [← pow_add]
  congr 1
  omega

private lemma add_pow_prime_pow {p : ℕ} [CharP F p] (hp : Nat.Prime p) :
    ∀ (k : ℕ) (x y : F), (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k)
  | 0, x, y => by simp
  | k + 1, x, y => by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [pow_succ, pow_mul, add_pow_prime_pow hp k, add_pow_char, ← pow_mul, ← pow_mul]

private lemma pow_eq_inv_and_inv_pow_div_two_of_pow_div_two_eq {r : ℕ} (hr : Odd r)
    {z : F} {e : ℕ} (hz : z ^ ((r + 1) / 2) = (-1 : F) ^ e) :
    z ≠ 0 ∧ z ^ r = z⁻¹ ∧ (z ^ ((r + 1) / 2))⁻¹ = (-1 : F) ^ e := by
  have hmul2 : (r + 1) / 2 * 2 = r + 1 := by
    rcases hr with ⟨m, rfl⟩
    omega
  have hsq_neg : ((-1 : F) ^ e) * ((-1 : F) ^ e) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hz_r1 : z ^ (r + 1) = 1 := by
    rw [← hmul2, pow_mul, hz, sq, hsq_neg]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz_r1
    exact zero_ne_one hz_r1
  have hzr : z ^ r = z⁻¹ := by
    apply mul_right_cancel₀ hz0
    rw [← pow_succ, hz_r1, inv_mul_cancel₀ hz0]
  have hz_inv : (z ^ ((r + 1) / 2))⁻¹ = (-1 : F) ^ e := by
    rw [hz]
    apply mul_right_cancel₀ (pow_ne_zero e (neg_ne_zero.mpr one_ne_zero))
    rw [inv_mul_cancel₀ (pow_ne_zero e (neg_ne_zero.mpr one_ne_zero)), hsq_neg]
  exact ⟨hz0, hzr, hz_inv⟩

variable [Fintype F]

private lemma exists_char_pow_of_card_sq {r : ℕ} (hF : Fintype.card F = r ^ 2) :
    ∃ p k : ℕ, CharP F p ∧ Nat.Prime p ∧ r = p ^ k := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' (K := F)
  have hdvd : r ∣ p ^ (n : ℕ) := by
    rw [← hcard, hF, sq]
    exact dvd_mul_right r r
  obtain ⟨k, _, hrk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨p, k, hchar, hp, hrk⟩

/-- If `Fintype.card F = r ^ 2`, then `0 < r`. -/
theorem pos_of_card_sq {r : ℕ} (hF : Fintype.card F = r ^ 2) : 0 < r := by
  by_contra h
  have hr0 : r = 0 := by omega
  have hcard : Fintype.card F = 0 := by rw [hF, hr0]; norm_num
  exact Fintype.card_ne_zero hcard

/-- When a finite field `F` has cardinality `r ^ 2`, the `r`-th power map is additive:
`(x + y) ^ r = x ^ r + y ^ r`. -/
theorem add_pow_eq_of_card_sq {r : ℕ} (hF : Fintype.card F = r ^ 2) (x y : F) :
    (x + y) ^ r = x ^ r + y ^ r := by
  obtain ⟨p, k, hchar, hp, rfl⟩ := exists_char_pow_of_card_sq hF
  exact add_pow_prime_pow hp k x y

/-- Over a finite field of cardinality `r ^ 2`, every natural cast `m : F` is fixed by
`x ↦ x ^ r`. -/
theorem natCast_pow_eq_self_of_card_sq {r : ℕ} (hF : Fintype.card F = r ^ 2) (m : ℕ) :
    (m : F) ^ r = (m : F) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_pow (pos_of_card_sq hF).ne']
  | succ m ih =>
    rw [Nat.cast_succ, add_pow_eq_of_card_sq hF, ih, one_pow]

/-- When `Fintype.card F = r ^ 2` and `Odd r`, `ringChar F ≠ 2`. -/
theorem ringChar_ne_two_of_card_sq {r : ℕ} (hF : Fintype.card F = r ^ 2) (hr : Odd r) :
    ringChar F ≠ 2 := by
  obtain ⟨p, k, hchar, hp, hrk⟩ := exists_char_pow_of_card_sq hF
  have hrc : ringChar F = p := ringChar.eq F p
  rw [hrc]
  intro hp2
  subst hp2
  rcases hr with ⟨m, hm⟩
  by_cases hk : k = 0
  · subst hk
    rw [pow_zero] at hrk
    have hcard1 : Fintype.card F = 1 := by rw [hF, hrk]; norm_num
    exact absurd hcard1 (Nat.ne_of_gt Fintype.one_lt_card)
  · have h2r : 2 ∣ r := hrk ▸ dvd_pow_self 2 hk
    omega

/-- Arithmetic factorization `r ^ 2 / 2 = (r - 1) * ((r + 1) / 2)` for odd `r`. -/
theorem card_sq_div_two_eq {r : ℕ} (hr : Odd r) :
    r ^ 2 / 2 = (r - 1) * ((r + 1) / 2) := by
  rcases hr with ⟨m, hm⟩
  have h1 : (2 * m + 1) ^ 2 = 2 * (2 * m * (m + 1)) + 1 := by ring
  have h2 : (2 * m + 1 - 1) * ((2 * m + 1 + 1) / 2) = 2 * m * (m + 1) := by
    have hsub : 2 * m + 1 - 1 = 2 * m := Nat.add_sub_cancel _ _
    have hadd : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [hsub, hadd, Nat.mul_div_cancel_left _ two_pos]
  rw [hm, h1, Nat.mul_add_div two_pos, h2]
  norm_num

/-- Every element `x : F` fixed by `x ↦ x ^ r` in an odd-square field (`|F| = r ^ 2`, `Odd r`)
is a square in `F`. -/
theorem isSquare_of_pow_eq_self {r : ℕ} (hF : Fintype.card F = r ^ 2) (hr : Odd r)
    {x : F} (hxr : x ^ r = x) : IsSquare x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact IsSquare.zero
  have hrpos : 0 < r := pos_of_card_sq hF
  have hsub : x ^ (r - 1) = 1 := by
    have hmul : x ^ (r - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hrpos, hxr, one_mul]
    exact mul_right_cancel₀ hx hmul
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_sq hF hr
  rw [FiniteField.isSquare_iff hchar hx, hF, card_sq_div_two_eq hr, pow_mul, hsub, one_pow]

/-- Every nonzero element `x : F` fixed by `x ↦ x ^ r` satisfies `quadraticChar F x = 1`. -/
theorem quadraticChar_of_pow_eq_self [DecidableEq F] {r : ℕ} (hF : Fintype.card F = r ^ 2)
    (hr : Odd r) {x : F} (hx : x ≠ 0) (hxr : x ^ r = x) :
    quadraticChar F x = 1 :=
  (quadraticChar_one_iff_isSquare hx).mpr (isSquare_of_pow_eq_self hF hr hxr)

/-- Every `(r + 1)`-th power in a finite field of cardinality `r ^ 2` is fixed by `x ↦ x ^ r`. -/
theorem pow_card_add_one_pow_eq_self {r : ℕ} (hF : Fintype.card F = r ^ 2) (y : F) :
    (y ^ (r + 1)) ^ r = y ^ (r + 1) := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hrpos : 0 < r := pos_of_card_sq hF
    simp [hrpos.ne']
  have hpos : 1 ≤ r ^ 2 := by
    rw [← hF]
    exact Fintype.card_pos
  have hflt : y ^ (r ^ 2 - 1) = 1 := by
    rw [← hF]
    exact FiniteField.pow_card_sub_one_eq_one y hy
  have hexp : (r + 1) * r = r ^ 2 - 1 + (r + 1) := by
    have : (r + 1) * r + 1 = r ^ 2 + (r + 1) := by ring
    omega
  calc (y ^ (r + 1)) ^ r
      = y ^ ((r ^ 2 - 1) + (r + 1)) := by rw [← pow_mul, hexp]
    _ = y ^ (r ^ 2 - 1) * y ^ (r + 1) := pow_add y _ _
    _ = y ^ (r + 1) := by rw [hflt, one_mul]

/-- Over a finite field of cardinality `r ^ 2` (`Odd r`), every nonzero natural cast `m : F`
satisfies `quadraticChar F (m : F) = 1`. -/
theorem quadraticChar_natCast_of_card_sq [DecidableEq F] {r : ℕ} (hF : Fintype.card F = r ^ 2)
    (hr : Odd r) {m : ℕ} (hm : (m : F) ≠ 0) :
    quadraticChar F (m : F) = 1 :=
  quadraticChar_of_pow_eq_self hF hr hm (natCast_pow_eq_self_of_card_sq hF m)

/-- Over a finite field of cardinality `r ^ 2` (`Odd r`), `-1` is a square
(`quadraticChar = 1`). -/
theorem quadraticChar_neg_one_of_card_sq [DecidableEq F] {r : ℕ} (hF : Fintype.card F = r ^ 2)
    (hr : Odd r) :
    quadraticChar F (-1 : F) = 1 :=
  quadraticChar_of_pow_eq_self hF hr (by simp) hr.neg_one_pow

/-- Frobenius-ratio Euler criterion: over a finite field of cardinality `r ^ 2` (`Odd r`),
if `u ≠ 0` satisfies `(u ^ (r - 1)) ^ ((r + 1) / 2) = (-1 : F) ^ m`, then
`quadraticChar F u = (-1 : ℤ) ^ m`. -/
theorem quadraticChar_of_pow_sub_one_mul_div_two_eq [DecidableEq F] {r : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {u : F} (hu : u ≠ 0) {m : ℕ}
    (hm : (u ^ (r - 1)) ^ ((r + 1) / 2) = (-1 : F) ^ m) :
    quadraticChar F u = (-1 : ℤ) ^ m := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_sq hF hr
  have hneg_ne : (-1 : F) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
  rw [quadraticChar_apply, quadraticCharFun_eq_pow_of_char_ne_two hchar hu, hF,
    card_sq_div_two_eq hr, pow_mul, hm]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hF1 : (-1 : F) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hZ1 : (-1 : ℤ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    simp [hF1, hZ1]
  · have hF1 : (-1 : F) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hZ1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    simp [hF1, hZ1, hneg_ne]

/-- Every finite field `F` has a primitive unit `θ : Fˣ` of order `Fintype.card F - 1`. -/
theorem exists_primitive_unit_of_finite :
    ∃ θ : Fˣ, orderOf θ = Fintype.card F - 1 := by
  classical
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨θ, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hθ, Nat.card_eq_fintype_card, Fintype.card_units]

/-- If `θ : Fˣ` has order `Fintype.card F - 1` in a finite field of odd square cardinality `r ^ 2`,
then `(θ : F) ^ (Fintype.card F / 2) = -1`. -/
theorem primitive_unit_pow_card_div_two {r : ℕ} (hF : Fintype.card F = r ^ 2) (hr : Odd r)
    {θ : Fˣ} (hθ : orderOf θ = Fintype.card F - 1) :
    (θ : F) ^ (Fintype.card F / 2) = -1 := by
  have hr3 : 3 ≤ r := by
    rcases hr with ⟨m, hm⟩
    by_cases hm0 : m = 0
    · exfalso
      have hr1 : r = 1 := by omega
      have hcard1 : Fintype.card F = 1 := by rw [hF, hr1]; norm_num
      exact absurd hcard1 (Nat.ne_of_gt Fintype.one_lt_card)
    · omega
  have hdiv2 : Fintype.card F / 2 * 2 = Fintype.card F - 1 := by
    have hoddF : Odd (Fintype.card F) := hF ▸ hr.pow
    rcases hoddF with ⟨m, hm⟩
    omega
  have hsq : ((θ : F) ^ (Fintype.card F / 2)) ^ 2 = 1 := by
    rw [← pow_mul, hdiv2]
    exact FiniteField.pow_card_sub_one_eq_one (θ : F) θ.ne_zero
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exfalso
    have hu1 : θ ^ (Fintype.card F / 2) = 1 := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val] using h1
    have hdvd : Fintype.card F - 1 ∣ Fintype.card F / 2 := by
      rw [← hθ]
      exact orderOf_dvd_of_pow_eq_one hu1
    have hpos : 0 < Fintype.card F / 2 := by
      have : 9 ≤ Fintype.card F := by rw [hF]; nlinarith
      omega
    have hle : Fintype.card F - 1 ≤ Fintype.card F / 2 := Nat.le_of_dvd hpos hdvd
    omega
  · exact hneg1

/-- For a primitive unit `θ : Fˣ` of order `Fintype.card F - 1` in an odd-square field
(`|F| = r ^ 2`, `Odd r`), `quadraticChar F ((θ : F) ^ m) = (-1 : ℤ) ^ m`. -/
theorem quadraticChar_unit_pow_generator [DecidableEq F] {r : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1) (m : ℕ) :
    quadraticChar F ((θ : F) ^ m) = (-1 : ℤ) ^ m := by
  refine quadraticChar_of_pow_sub_one_mul_div_two_eq hF hr (pow_ne_zero m θ.ne_zero) ?_
  calc (((θ : F) ^ m) ^ (r - 1)) ^ ((r + 1) / 2)
      = ((θ : F) ^ m) ^ ((r - 1) * ((r + 1) / 2)) := by rw [← pow_mul]
    _ = ((θ : F) ^ m) ^ (Fintype.card F / 2) := by rw [← card_sq_div_two_eq hr, ← hF]
    _ = ((θ : F) ^ (Fintype.card F / 2)) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (-1 : F) ^ m := by rw [primitive_unit_pow_card_div_two hF hr hθ]

/-- The quadratic character of `x⁻¹` equals the quadratic character of `x`. -/
theorem quadraticChar_inv [DecidableEq F] (x : F) :
    quadraticChar F x⁻¹ = quadraticChar F x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hmul : quadraticChar F x⁻¹ * quadraticChar F x = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
    rcases quadraticChar_dichotomy hx with hx1 | hx1
    · rw [hx1, mul_one] at hmul; rw [hmul, hx1]
    · rw [hx1] at hmul ⊢; omega

/-- When `Fintype.card F = r ^ 2` and `Odd r`, `(x - y) ^ r = x ^ r - y ^ r`. -/
theorem sub_pow_eq_of_card_sq {r : ℕ} (hF : Fintype.card F = r ^ 2) (hr : Odd r) (x y : F) :
    (x - y) ^ r = x ^ r - y ^ r := by
  calc (x - y) ^ r
      = (x + (-1 : F) * y) ^ r := by ring_nf
    _ = x ^ r + ((-1 : F) * y) ^ r := add_pow_eq_of_card_sq hF x ((-1 : F) * y)
    _ = x ^ r + (-1 : F) ^ r * y ^ r := by rw [mul_pow]
    _ = x ^ r - y ^ r := by rw [hr.neg_one_pow]; ring

/-- Binomial Frobenius-ratio quadratic character formula: if `z₁, z₂ : F` in an odd-square
field (`|F| = r ^ 2`, `Odd r`) satisfy `z₁ ^ ((r + 1) / 2) = (-1 : F) ^ e₁`,
`z₂ ^ ((r + 1) / 2) = (-1 : F) ^ e₂`, and `z₁ - z₂ ≠ 0`, then
`quadraticChar F (z₁ - z₂) = (-1 : ℤ) ^ ((r + 1) / 2 + e₁ + e₂)`. -/
theorem quadraticChar_sub_of_pow_div_two_eq [DecidableEq F] {r : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {z₁ z₂ : F} {e₁ e₂ : ℕ}
    (hz₁ : z₁ ^ ((r + 1) / 2) = (-1 : F) ^ e₁)
    (hz₂ : z₂ ^ ((r + 1) / 2) = (-1 : F) ^ e₂)
    (hne : z₁ - z₂ ≠ 0) :
    quadraticChar F (z₁ - z₂) = (-1 : ℤ) ^ ((r + 1) / 2 + e₁ + e₂) := by
  obtain ⟨hz₁0, hz₁r, hz₁inv⟩ := pow_eq_inv_and_inv_pow_div_two_of_pow_div_two_eq hr hz₁
  obtain ⟨hz₂0, hz₂r, hz₂inv⟩ := pow_eq_inv_and_inv_pow_div_two_of_pow_div_two_eq hr hz₂
  have hrpos : 0 < r := pos_of_card_sq hF
  have hsub_r1 : (z₁ - z₂) ^ (r - 1) = (-1 : F) * z₁⁻¹ * z₂⁻¹ := by
    apply mul_right_cancel₀ hne
    calc (z₁ - z₂) ^ (r - 1) * (z₁ - z₂)
        = (z₁ - z₂) ^ r := by rw [← pow_succ, Nat.sub_add_cancel hrpos]
      _ = z₁⁻¹ - z₂⁻¹ := by rw [sub_pow_eq_of_card_sq hF hr, hz₁r, hz₂r]
      _ = z₁⁻¹ * (z₂⁻¹ * z₂) - (z₁⁻¹ * z₁) * z₂⁻¹ := by
          rw [inv_mul_cancel₀ hz₂0, inv_mul_cancel₀ hz₁0, mul_one, one_mul]
      _ = (-1 : F) * z₁⁻¹ * z₂⁻¹ * (z₁ - z₂) := by ring
  refine quadraticChar_of_pow_sub_one_mul_div_two_eq hF hr hne ?_
  rw [hsub_r1, mul_pow, mul_pow, inv_pow, inv_pow, hz₁inv, hz₂inv, ← pow_add, ← pow_add]

end SquareFieldFrobenius

section DivisorParity

/-- If `Odd r`, `a ∣ r ^ 2 - 1`, and `a % 4 = 2`, then `2 * a ∣ r ^ 2 - 1` and
`Even ((r ^ 2 - 1) / a)`. -/
theorem two_mul_dvd_sq_sub_one_of_mod_four_eq_two {r a : ℕ} (hr : Odd r)
    (ha : a ∣ r ^ 2 - 1) (ha4 : a % 4 = 2) :
    2 * a ∣ r ^ 2 - 1 ∧ Even ((r ^ 2 - 1) / a) := by
  rcases hr with ⟨k, rfl⟩
  obtain ⟨d, hd⟩ := ha
  have h4 : 4 ∣ (2 * k + 1) ^ 2 - 1 := by
    refine ⟨k * (k + 1), ?_⟩
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega
  obtain ⟨c, hc⟩ := h4
  have hd_even : Even d := by
    rcases Nat.even_or_odd d with hde | ⟨m, rfl⟩
    · exact hde
    · exfalso
      have hmod : (a * (2 * m + 1)) % 4 = 2 := by
        rw [Nat.mul_mod, ha4]
        omega
      omega
  rcases hd_even with ⟨e, rfl⟩
  have h2a : 2 * a ∣ (2 * k + 1) ^ 2 - 1 := ⟨e, by rw [hd]; ring⟩
  refine ⟨h2a, ?_⟩
  have ha_pos : 0 < a := by omega
  rw [hd, Nat.mul_div_cancel_left _ ha_pos]
  exact ⟨e, rfl⟩

/-- When `r % 4 = 1`, `a % 4 = 2`, `b ∣ r ^ 2 - 1`, and `2 * b ∣ a * (r - 1)`, we have
`2 * b ∣ r ^ 2 - 1` and `Even ((r ^ 2 - 1) / b)`. -/
theorem two_mul_b_dvd_sq_sub_one_of_mod_four_eq_one {r a b : ℕ}
    (hr4 : r % 4 = 1) (ha4 : a % 4 = 2) (hb : b ∣ r ^ 2 - 1)
    (h2b : 2 * b ∣ a * (r - 1)) :
    2 * b ∣ r ^ 2 - 1 ∧ Even ((r ^ 2 - 1) / b) := by
  let m : ℕ := a / 4
  have ha_eq : a = 2 * (2 * m + 1) := by omega
  let k : ℕ := (r + 1) / 2
  have hr_eq : r + 1 = 2 * k := by omega
  have hsq_eq : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    simpa [mul_comm] using Nat.sq_sub_sq r 1
  have hprod : a * (r - 1) * k = 2 * m * (r ^ 2 - 1) + (r ^ 2 - 1) := by
    calc a * (r - 1) * k
        = (2 * m + 1) * ((r - 1) * (2 * k)) := by rw [ha_eq]; ring
      _ = (2 * m + 1) * (r ^ 2 - 1) := by rw [← hr_eq, ← hsq_eq]
      _ = 2 * m * (r ^ 2 - 1) + (r ^ 2 - 1) := by ring
  have hdvd_sum : 2 * b ∣ 2 * m * (r ^ 2 - 1) + (r ^ 2 - 1) := by
    rw [← hprod]
    exact dvd_mul_of_dvd_left h2b k
  have hdvd_left : 2 * b ∣ 2 * m * (r ^ 2 - 1) := by
    obtain ⟨d, hd⟩ := hb
    refine ⟨m * d, ?_⟩
    rw [hd]
    ring
  have h2b_dvd : 2 * b ∣ r ^ 2 - 1 := (Nat.dvd_add_right hdvd_left).mp hdvd_sum
  refine ⟨h2b_dvd, ?_⟩
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · obtain ⟨e, he⟩ := h2b_dvd
    have hdiv : (r ^ 2 - 1) / b = 2 * e := by
      refine Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hb0) ?_
      rw [he]
      ring
    exact ⟨e, by omega⟩

/-- When `r % 4 = 3`, `b % 4 = 2`, `a ∣ r ^ 2 - 1`, and `2 * a ∣ b * (r + 1)`, we have
`2 * a ∣ r ^ 2 - 1` and `Even ((r ^ 2 - 1) / a)`. -/
theorem two_mul_a_dvd_sq_sub_one_of_mod_four_eq_three {r a b : ℕ}
    (hr4 : r % 4 = 3) (hb4 : b % 4 = 2) (ha : a ∣ r ^ 2 - 1)
    (h2a : 2 * a ∣ b * (r + 1)) :
    2 * a ∣ r ^ 2 - 1 ∧ Even ((r ^ 2 - 1) / a) := by
  let m : ℕ := b / 4
  have hb_eq : b = 2 * (2 * m + 1) := by omega
  let k : ℕ := (r - 1) / 2
  have hr_eq : r - 1 = 2 * k := by omega
  have hsq_eq : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    simpa [mul_comm] using Nat.sq_sub_sq r 1
  have hprod : b * (r + 1) * k = 2 * m * (r ^ 2 - 1) + (r ^ 2 - 1) := by
    calc b * (r + 1) * k
        = (2 * m + 1) * ((2 * k) * (r + 1)) := by rw [hb_eq]; ring
      _ = (2 * m + 1) * (r ^ 2 - 1) := by rw [← hr_eq, ← hsq_eq]
      _ = 2 * m * (r ^ 2 - 1) + (r ^ 2 - 1) := by ring
  have hdvd_sum : 2 * a ∣ 2 * m * (r ^ 2 - 1) + (r ^ 2 - 1) := by
    rw [← hprod]
    exact dvd_mul_of_dvd_left h2a k
  have hdvd_left : 2 * a ∣ 2 * m * (r ^ 2 - 1) := by
    obtain ⟨d, hd⟩ := ha
    refine ⟨m * d, ?_⟩
    rw [hd]
    ring
  have h2a_dvd : 2 * a ∣ r ^ 2 - 1 := (Nat.dvd_add_right hdvd_left).mp hdvd_sum
  refine ⟨h2a_dvd, ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · obtain ⟨e, he⟩ := h2a_dvd
    have hdiv : (r ^ 2 - 1) / a = 2 * e := by
      refine Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero ha0) ?_
      rw [he]
      ring
    exact ⟨e, by omega⟩

end DivisorParity

end Papers.arxiv_2103_11665
