module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Mohit Pal, Pantelimon
   Stanica, "Boomerang uniformity of a class of power maps", arXiv:2105.04284 (v3),
   https://arxiv.org/abs/2105.04284, DOI: https://doi.org/10.1007/s10623-021-00944-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04284.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Differential Uniformity of $x \mapsto x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$

This module establishes the characteristic-two Frobenius identities, cube-root-of-unity order
criteria, and exact Difference Distribution Table (DDT) values at $a = 1$ for the power map
$f(x) = x^{2^m - 1}$ over a finite field $\mathbb{F}_{2^{2m}}$ (`Lemma 2.2`), deducing that
$f$ is locally-APN and has differential uniformity $\Delta_f = 2^m - 2$ for $m \ge 2$.

## Main declarations

- `Papers.arxiv_2105_04284.charP_two_of_natCard_eq_two_pow`: characteristic two for fields of
  cardinality $2^n$ ($n \ge 1$).
- `Papers.arxiv_2105_04284.exists_primitive_cube_root`: existence of a primitive cube root of
  unity $\omega \in \mathbb{F}_{2^{2m}}$ ($m \ge 1$).
- `Papers.arxiv_2105_04284.pow_two_pow_sub_one_eq_one_iff_cube_root`: parity dichotomy for
  $y^{2^{m-1} - 1} = 1$ in $\mathbb{F}_{2^{2m}}^\times$.
- `Papers.arxiv_2105_04284.ddtEntry_pow_two_pow_sub_one`: complete DDT characterization at
  $a = 1$ (`Lemma 2.2`).
- `Papers.arxiv_2105_04284.isLocallyAPN_pow_two_pow_sub_one`: local-APNness of $x^{2^m - 1}$.
- `Papers.arxiv_2105_04284.diffUniformity_pow_two_pow_sub_one`: exact differential uniformity
  $\Delta_f = 2^m - 2$ for $m \ge 2$.

## Source correspondence

- `main.tex` Section 2, lines 101–176.

## Formalization notes

- None in this module; see `## Formalization Notes` in `Papers/arxiv_2105_04284/README.md` for the
  $n = 1$ boundary case of Theorem 3.8.
-/

namespace Papers.arxiv_2105_04284

private lemma charTwo_eq_of_add {F : Type*} [Ring F] [CharP F 2] {a b : F} (k : F)
    (h : a + b = 2 * k) : a = b :=
  CharTwo.add_eq_zero.1 (by rw [h, CharTwo.two_eq_zero, zero_mul])

private lemma three_dvd_two_pow_two_mul_sub_one (m : ℕ) : 3 ∣ 2 ^ (2 * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨k, hk⟩
    have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    refine ⟨4 * k + 1, ?_⟩
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      rw [Nat.mul_add, pow_add]
      ring
    omega

private lemma pow_gcd_eq_one_of_ne_zero {F : Type*} [Field F] {y : F} (hy : y ≠ 0) {a b : ℕ}
    (ha : y ^ a = 1) (hb : y ^ b = 1) : y ^ Nat.gcd a b = 1 := by
  let u : Fˣ := Units.mk0 y hy
  have hua : u ^ a = 1 := Units.ext ha
  have hub : u ^ b = 1 := Units.ext hb
  have hdvd : orderOf u ∣ Nat.gcd a b :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.2 hua) (orderOf_dvd_iff_pow_eq_one.2 hub)
  exact congr_arg Units.val (orderOf_dvd_iff_pow_eq_one.1 hdvd)

private lemma exists_primitive_root_pow_sub_one {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card F = 2 ^ (2 * m)) :
    ∃ ζ : F, IsPrimitiveRoot ζ (2 ^ m - 1) := by
  let _ := Fintype.ofFinite F
  classical
  have hcard_units : Fintype.card Fˣ = 2 ^ (2 * m) - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have hord_g : orderOf g = 2 ^ (2 * m) - 1 := by
    rw [← hcard_units, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers fun x ↦
      let ⟨k, hk⟩ := hg x
      ⟨(k : ℤ), hk⟩
  have hprim_g : IsPrimitiveRoot (g : F) (2 ^ (2 * m) - 1) := by
    rw [← orderOf_units] at hord_g
    rw [← hord_g]
    exact IsPrimitiveRoot.orderOf (g : F)
  have hfac : 2 ^ (2 * m) - 1 = (2 ^ m + 1) * (2 ^ m - 1) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add, two_mul]
    zify [h1, Nat.one_le_two_pow] at hsq ⊢
    linear_combination hsq
  have hpos : 0 < 2 ^ (2 * m) - 1 := by
    have : 2 ≤ 2 ^ (2 * m) := Nat.le_self_pow (by omega) 2
    omega
  exact ⟨(g : F) ^ (2 ^ m + 1), hprim_g.pow hpos hfac⟩

public section

section FieldArithmetic

variable {F : Type*} [Field F]

/-- A finite field of cardinality $2^n$ ($n \ge 1$) has characteristic $2$. -/
theorem charP_two_of_natCard_eq_two_pow [Finite F] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Nat.card F = 2 ^ n) :
    CharP F 2 := by
  let _ := Fintype.ofFinite F
  have heven : Even (Fintype.card F) := by
    rw [← Nat.card_eq_fintype_card, hcard]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
    exact ⟨2 ^ k, by rw [pow_succ]; ring⟩
  exact ringChar.of_eq
    ((@FiniteField.even_card_iff_char_two F _ ‹Fintype F›).mpr (Nat.even_iff.mp heven))

/-- Iterated Frobenius linearity $(x + y)^{2^k} = x^{2^k} + y^{2^k}$ in characteristic $2$. -/
theorem add_pow_two_pow [CharP F 2] (x y : F) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact charTwo_eq_of_add (x ^ 2 ^ k * y ^ 2 ^ k + x ^ (2 ^ k * 2) + y ^ (2 ^ k * 2)) (by ring)

/-- Every element of a field of cardinality $2^{2m}$ satisfies $x^{2^{2m}} = x$. -/
theorem pow_two_pow_two_mul_eq_self [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m))
    (x : F) :
    x ^ (2 ^ (2 * m)) = x := by
  let _ := Fintype.ofFinite F
  have h := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, hcard] at h

/-- For $x \neq 0$, $x^{2^m - 1} = 1$ is equivalent to $x^{2^m} = x$. -/
theorem pow_two_pow_sub_one_eq_one_iff {m : ℕ} {x : F} (hx : x ≠ 0) :
    x ^ (2 ^ m - 1) = 1 ↔ x ^ (2 ^ m) = x := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow : x ^ (2 ^ m) = x ^ (2 ^ m - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
  constructor
  · intro h
    rw [hpow, h, one_mul]
  · intro h
    apply mul_right_cancel₀ hx
    rw [← hpow, h, one_mul]

/-- Every finite field $\mathbb{F}_{2^{2m}}$ ($m \ge 1$) contains a primitive cube root of
unity $\omega$ satisfying $\omega^2 + \omega + 1 = 0$ and $\omega^3 = 1$. -/
theorem exists_primitive_cube_root [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    ∃ ω : F, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ 0 ∧ ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ ω ∧
      ω ^ 2 + ω + 1 = 0 ∧ ω ^ 3 = 1 := by
  let _ := Fintype.ofFinite F
  classical
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  have hcard_units : Fintype.card Fˣ = 2 ^ (2 * m) - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨k, hk⟩ := three_dvd_two_pow_two_mul_sub_one m
  have hk_pos : 0 < k := by
    have h4 : 4 ≤ 2 ^ (2 * m) := by
      calc
        4 = 2 ^ (2 * 1) := by norm_num
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  let u : Fˣ := g ^ k
  have hu3 : u ^ 3 = 1 := by
    change (g ^ k) ^ 3 = 1
    rw [← pow_mul, mul_comm k 3, ← hk, ← hcard_units, pow_card_eq_one]
  have hu1 : u ≠ 1 := by
    intro hu1
    dsimp [u] at hu1
    have hall : ∀ y : Fˣ, (y : F) ∈ Polynomial.nthRootsFinset k (1 : F) := by
      intro y
      obtain ⟨r, hr⟩ := hg y
      rw [Polynomial.mem_nthRootsFinset hk_pos]
      have hyk : y ^ k = 1 := by
        rw [← hr, ← pow_mul, mul_comm r k, pow_mul, hu1, one_pow]
      exact congr_arg Units.val hyk
    have hle : Fintype.card Fˣ ≤ k := by
      calc
        Fintype.card Fˣ =
            (Finset.univ.image (fun y : Fˣ ↦ (y : F))).card := by
          rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ]
        _ ≤ (Polynomial.nthRootsFinset k (1 : F)).card := by
          refine Finset.card_le_card fun x hx ↦ ?_
          rcases Finset.mem_image.1 hx with ⟨y, _, rfl⟩
          exact hall y
        _ ≤ k := by
          rw [Polynomial.nthRootsFinset_def]
          exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots k 1)
    omega
  let ω : F := (u : F)
  have hω0 : ω ≠ 0 := u.ne_zero
  have hω1 : ω ≠ 1 := fun h ↦ hu1 (Units.ext h)
  have hω3 : ω ^ 3 = 1 := congr_arg Units.val hu3
  have hquad : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω + 1) * (ω ^ 2 + ω + 1) = ω ^ 3 + 1 :=
      charTwo_eq_of_add (1 + ω + ω ^ 2 + ω ^ 3) (by ring)
    rw [hω3, CharTwo.add_self_eq_zero] at hfac
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd (CharTwo.add_eq_zero.1 h) hω1
    · exact h
  have hω2_0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hω2_1 : ω ^ 2 ≠ 1 := by
    intro h
    rw [h] at hquad
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    exact hω0 (by linear_combination hquad - h2)
  have hω2_ω : ω ^ 2 ≠ ω := by
    intro h
    rw [h] at hquad
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    exact one_ne_zero (by linear_combination hquad - ω * h2)
  exact ⟨ω, hω0, hω1, hω2_0, hω2_1, hω2_ω, hquad, hω3⟩

/-- If $\omega^3 = 1$ and $m$ is odd, then $\omega^{2^m - 1} = \omega$. -/
theorem cube_root_pow_two_pow_sub_one_odd {ω : F} (hω : ω ^ 3 = 1) {m : ℕ} (hm : Odd m) :
    ω ^ (2 ^ m - 1) = ω := by
  rcases hm with ⟨k, rfl⟩
  obtain ⟨r, hr⟩ := three_dvd_two_pow_two_mul_sub_one k
  have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have hexp : 2 ^ (2 * k + 1) - 1 = 3 * (2 * r) + 1 := by
    have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ]; ring
    rw [hpow]
    omega
  rw [hexp, pow_succ, pow_mul, hω, one_pow, one_mul]

/-- If $\omega^3 = 1$ and $m$ is even, then $\omega^{2^m - 1} = 1$. -/
theorem cube_root_pow_two_pow_sub_one_even {ω : F} (hω : ω ^ 3 = 1) {m : ℕ} (hm : Even m) :
    ω ^ (2 ^ m - 1) = 1 := by
  rcases hm with ⟨k, rfl⟩
  rw [← two_mul]
  obtain ⟨r, hr⟩ := three_dvd_two_pow_two_mul_sub_one k
  rw [hr, pow_mul, hω, one_pow]

/-- Over $\mathbb{F}_{2^{2m}}$ ($m \ge 1$), for $y \neq 0$, $y^{2^{m-1} - 1} = 1$ holds if and
only if $y^3 = 1$ when $m$ is odd, and if and only if $y = 1$ when $m$ is even. -/
theorem pow_two_pow_sub_one_eq_one_iff_cube_root [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) {y : F} (hy : y ≠ 0) :
    (Odd m → (y ^ (2 ^ (m - 1) - 1) = 1 ↔ y ^ 3 = 1)) ∧
      (Even m → (y ^ (2 ^ (m - 1) - 1) = 1 ↔ y = 1)) := by
  have hy_all : y ^ (2 ^ (2 * m) - 1) = 1 :=
    (pow_two_pow_sub_one_eq_one_iff hy).2 (pow_two_pow_two_mul_eq_self hcard y)
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · constructor
    · intro hy_sub
      rcases hodd with ⟨k, rfl⟩
      simp only [Nat.add_sub_cancel] at hy_sub
      have hgcd : Nat.gcd (2 ^ (2 * k) - 1) (2 ^ (2 * (2 * k + 1)) - 1) = 3 := by
        obtain ⟨r, hr⟩ := three_dvd_two_pow_two_mul_sub_one k
        have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
        have hrel : 2 ^ (2 * (2 * k + 1)) - 1 =
            (2 ^ (2 * k) - 1) * (4 * (2 ^ (2 * k) + 1)) + 3 := by
          have hpow : 2 ^ (2 * (2 * k + 1)) = 4 * (2 ^ (2 * k) * 2 ^ (2 * k)) := by
            have : 2 * (2 * k + 1) = 2 + (2 * k + 2 * k) := by omega
            rw [this, pow_add, pow_add]
            norm_num
          zify [h1, Nat.one_le_two_pow] at hpow ⊢
          linear_combination hpow
        rw [hrel, Nat.gcd_mul_left_add_right]
        exact Nat.gcd_eq_right ⟨r, hr⟩
      rw [← hgcd]
      exact pow_gcd_eq_one_of_ne_zero hy hy_sub hy_all
    · intro hy3
      have hev : Even (m - 1) := by
        rcases hodd with ⟨k, rfl⟩
        exact ⟨k, by omega⟩
      exact cube_root_pow_two_pow_sub_one_even hy3 hev
  · constructor
    · intro hy_sub
      rcases heven with ⟨k, rfl⟩
      rw [← two_mul] at hy_sub hy_all
      set b := 2 ^ (2 * k - 1)
      have hb1 : 1 ≤ b := Nat.one_le_two_pow
      have hgcd : Nat.gcd (b - 1) (2 ^ (2 * (2 * k)) - 1) = 1 := by
        have hrel : 2 ^ (2 * (2 * k)) - 1 = (b - 1) * (4 * (b + 1)) + 3 := by
          have hpow : 2 ^ (2 * (2 * k)) = 4 * (b * b) := by
            dsimp [b]
            have : 2 * (2 * k) = 2 + ((2 * k - 1) + (2 * k - 1)) := by omega
            rw [this, pow_add, pow_add]
            norm_num
          zify [hb1, Nat.one_le_two_pow] at hpow ⊢
          linear_combination hpow
        rw [hrel, Nat.gcd_mul_left_add_right]
        obtain ⟨r, hr⟩ := three_dvd_two_pow_two_mul_sub_one (k - 1)
        have h1 : 1 ≤ 2 ^ (2 * (k - 1)) := Nat.one_le_two_pow
        have hb_form : b - 1 = 3 * (2 * r) + 1 := by
          dsimp [b]
          have hpow : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * (k - 1)) := by
            have : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
            rw [this, pow_succ]
            ring
          rw [hpow]
          omega
        rw [hb_form, Nat.gcd_comm, Nat.gcd_mul_left_add_right]
        norm_num
      have hy1 : y ^ Nat.gcd (b - 1) (2 ^ (2 * (2 * k)) - 1) = 1 :=
        pow_gcd_eq_one_of_ne_zero hy hy_sub hy_all
      rwa [hgcd, pow_one] at hy1
    · intro hy1
      rw [hy1, one_pow]

end FieldArithmetic

section Lemma22

variable {F : Type*} [Field F] [Finite F]

/-- At $b = 0$, $\Delta_f(1, 0) = 2^m - 2$ for $f(x) = x^{2^m - 1}$ on $\mathbb{F}_{2^{2m}}$
($m \ge 1$). -/
theorem ddtEntry_pow_two_pow_sub_one_zero {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 0 = 2 ^ m - 2 := by
  let _ := Fintype.ofFinite F
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  have hexp_ne : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  have hsol_iff : ∀ x : F,
      derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 x = 0 ↔
        x ≠ 0 ∧ x ≠ 1 ∧ ((x + 1) / x) ^ (2 ^ m - 1) = 1 := by
    intro x
    rw [derivative_apply_charTwo, CharTwo.add_eq_zero]
    constructor
    · intro h
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_add, one_pow, zero_pow hexp_ne] at h
        exact one_ne_zero h
      have hx1 : x ≠ 1 := by
        rintro rfl
        rw [CharTwo.add_self_eq_zero, zero_pow hexp_ne, one_pow] at h
        exact zero_ne_one h
      refine ⟨hx0, hx1, ?_⟩
      rw [div_pow, h, div_self (pow_ne_zero _ hx0)]
    · rintro ⟨hx0, _, hpow⟩
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hx0)] at hpow
      exact hpow
  rw [ddtEntry_def]
  have hequiv :
      {x : F // derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 x = 0} ≃
        {y : F // y ≠ 0 ∧ y ≠ 1 ∧ y ^ (2 ^ m - 1) = 1} :=
    { toFun := fun ⟨x, hx⟩ ↦
        let ⟨hx0, hx1, hpow⟩ := (hsol_iff x).1 hx
        ⟨(x + 1) / x,
          div_ne_zero (fun h ↦ hx1 (CharTwo.add_eq_zero.1 h)) hx0,
          fun h ↦ one_ne_zero (add_right_cancel
            ((add_comm 1 x).trans (((div_eq_one_iff_eq hx0).1 h).trans (zero_add x).symm))),
          hpow⟩
      invFun := fun ⟨y, hy0, hy1, hpow⟩ ↦
        have hy1' : y + 1 ≠ 0 := fun h ↦ hy1 (CharTwo.add_eq_zero.1 h)
        have hx0 : (y + 1)⁻¹ ≠ 0 := inv_ne_zero hy1'
        have hx1 : (y + 1)⁻¹ ≠ 1 := fun h ↦ hy0 (by
          have : y + 1 = 1 := inv_eq_one.1 h
          calc
            y = (y + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = 1 + 1 := by rw [this]
            _ = 0 := CharTwo.add_self_eq_zero 1)
        have hstep : ((y + 1)⁻¹ + 1) / (y + 1)⁻¹ = y := by
          rw [div_inv_eq_mul, add_mul, inv_mul_cancel₀ hy1', one_mul, add_comm 1 (y + 1),
            add_assoc, CharTwo.add_self_eq_zero, add_zero]
        ⟨(y + 1)⁻¹, (hsol_iff _).2 ⟨hx0, hx1, by rwa [hstep]⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨hx0, _, _⟩ := (hsol_iff x).1 hx
        apply Subtype.ext
        have h1 : (x + 1) / x + 1 = x⁻¹ := by
          rw [add_div, div_self hx0, one_div, add_comm, ← add_assoc,
            CharTwo.add_self_eq_zero, zero_add]
        simp only [h1, inv_inv]
      right_inv := fun ⟨y, _, hy1, _⟩ ↦ by
        have hy1' : y + 1 ≠ 0 := fun h ↦ hy1 (CharTwo.add_eq_zero.1 h)
        apply Subtype.ext
        dsimp only
        rw [div_inv_eq_mul, add_mul, inv_mul_cancel₀ hy1', one_mul, add_comm 1 (y + 1),
          add_assoc, CharTwo.add_self_eq_zero, add_zero] }
  rw [Nat.card_congr hequiv]
  classical
  obtain ⟨ζ, hζ⟩ := exists_primitive_root_pow_sub_one hm hcard
  have hpos : 0 < 2 ^ m - 1 := Nat.pos_of_ne_zero hexp_ne
  let S : Finset F := Polynomial.nthRootsFinset (2 ^ m - 1) (1 : F)
  have hS_card : S.card = 2 ^ m - 1 := hζ.card_nthRootsFinset
  have h1_mem : (1 : F) ∈ S := by
    rw [Polynomial.mem_nthRootsFinset hpos, one_pow]
  have h0_not_mem : (0 : F) ∉ S := by
    rw [Polynomial.mem_nthRootsFinset hpos, zero_pow hexp_ne]
    exact zero_ne_one
  have hequiv2 : {y : F // y ≠ 0 ∧ y ≠ 1 ∧ y ^ (2 ^ m - 1) = 1} ≃ {y : F // y ∈ S.erase 1} :=
    { toFun := fun ⟨y, _, hy1, hpow⟩ ↦
        ⟨y, Finset.mem_erase.2 ⟨hy1, (Polynomial.mem_nthRootsFinset hpos 1).2 hpow⟩⟩
      invFun := fun ⟨y, hy⟩ ↦
        let ⟨hy1, hyS⟩ := Finset.mem_erase.1 hy
        ⟨y, fun h0 ↦ h0_not_mem (h0 ▸ hyS), hy1,
          (Polynomial.mem_nthRootsFinset hpos 1).1 hyS⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv2, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem h1_mem, hS_card]
  omega

private lemma ddtEntry_pow_two_pow_sub_one_one_card_eq {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 1 =
      Nat.card {y : F // y = 0 ∨ y ^ (2 ^ (m - 1) - 1) = 1} := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  have hexp_ne : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsol_iff : ∀ x : F,
      derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 x = 1 ↔
        x ^ 2 = 0 ∨ (x ^ 2) ^ (2 ^ (m - 1) - 1) = 1 := by
    intro x
    rw [derivative_apply_charTwo]
    by_cases hx0 : x = 0
    · subst hx0
      simp [hexp_ne]
    by_cases hx1 : x = 1
    · subst hx1
      simp [CharTwo.add_self_eq_zero, hexp_ne]
    have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.1 h)
    have hprod_ne : (x + 1) * x ≠ 0 := mul_ne_zero hx1' hx0
    have hmul1 : (x + 1) ^ (2 ^ m - 1) * ((x + 1) * x) = (x ^ (2 ^ m) + 1) * x := by
      calc
        (x + 1) ^ (2 ^ m - 1) * ((x + 1) * x) =
            ((x + 1) ^ (2 ^ m - 1) * (x + 1)) * x := by ring
        _ = (x + 1) ^ (2 ^ m) * x := by rw [← pow_succ, Nat.sub_add_cancel h1]
        _ = (x ^ (2 ^ m) + 1) * x := by rw [add_pow_two_pow, one_pow]
    have hmul2 : x ^ (2 ^ m - 1) * ((x + 1) * x) = x ^ (2 ^ m) * (x + 1) := by
      calc
        x ^ (2 ^ m - 1) * ((x + 1) * x) =
            (x ^ (2 ^ m - 1) * x) * (x + 1) := by ring
        _ = x ^ (2 ^ m) * (x + 1) := by rw [← pow_succ, Nat.sub_add_cancel h1]
    have halg : ((x + 1) ^ (2 ^ m - 1) + x ^ (2 ^ m - 1)) * ((x + 1) * x) =
        x ^ (2 ^ m) + x := by
      rw [add_mul, hmul1, hmul2]
      exact charTwo_eq_of_add (x + x * x ^ (2 ^ m) + x ^ (2 ^ m)) (by ring)
    have hstep1 : (x + 1) ^ (2 ^ m - 1) + x ^ (2 ^ m - 1) = 1 ↔ x ^ (2 ^ m) = x ^ 2 := by
      rw [← mul_left_inj' hprod_ne, halg, one_mul]
      have hsub : x ^ (2 ^ m) + x = (x + 1) * x ↔ x ^ (2 ^ m) + x ^ 2 = 0 := by
        have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
        constructor
        · intro h
          linear_combination h + (x ^ 2) * h2
        · intro h
          linear_combination h - (x ^ 2) * h2
      rw [hsub, CharTwo.add_eq_zero]
    have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    have hpow2m : x ^ (2 ^ m) = x ^ 2 ↔ (x ^ 2) ^ (2 ^ (m - 1) - 1) = 1 := by
      rcases Nat.eq_or_lt_of_le hm with rfl | hm2
      · simp
      · have hpow : x ^ (2 ^ m) = (x ^ 2) ^ (2 ^ (m - 1)) := by
          have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
          conv_lhs => rw [hm_eq, pow_succ, mul_comm, pow_mul]
        rw [hpow, ← pow_two_pow_sub_one_eq_one_iff hx2_ne]
    rw [hstep1, hpow2m]
    simp [hx2_ne]
  have hsq_inj : Function.Injective (fun x : F ↦ x ^ 2) := by
    intro a b hab
    dsimp only at hab
    rw [← CharTwo.add_eq_zero] at hab ⊢
    exact (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).1
      (charTwo_eq_of_add (a * b) (by linear_combination hab))
  have hsq_bij : Function.Bijective (fun x : F ↦ x ^ 2) :=
    Finite.injective_iff_bijective.1 hsq_inj
  let e : F ≃ F := Equiv.ofBijective (fun x : F ↦ x ^ 2) hsq_bij
  rw [ddtEntry_def]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, (hsol_iff x).1 hx⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨e.symm y, (hsol_iff (e.symm y)).2 (by
          have hsq_y : (e.symm y) ^ 2 = y := e.apply_symm_apply y
          rwa [hsq_y])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }

/-- At $b = 1$ with $m$ even, $\Delta_f(1, 1) = 2$ for $f(x) = x^{2^m - 1}$ on
$\mathbb{F}_{2^{2m}}$ ($m \ge 1$). -/
theorem ddtEntry_pow_two_pow_sub_one_one_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 1 = 2 := by
  let _ := Fintype.ofFinite F
  classical
  rw [ddtEntry_pow_two_pow_sub_one_one_card_eq hm hcard]
  have hequiv : {y : F // y = 0 ∨ y ^ (2 ^ (m - 1) - 1) = 1} ≃ ({0, 1} : Finset F) :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        refine ⟨y, ?_⟩
        rcases hy with rfl | hy1
        · simp
        · by_cases hy0 : y = 0
          · simp [hy0]
          · have h1 := ((pow_two_pow_sub_one_eq_one_iff_cube_root hm hcard hy0).2 heven).1 hy1
            simp [h1]
      invFun := fun ⟨y, hy⟩ ↦ by
        refine ⟨y, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (one_pow _)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_pair zero_ne_one]

/-- At $b = 1$ with $m$ odd, $\Delta_f(1, 1) = 4$ for $f(x) = x^{2^m - 1}$ on
$\mathbb{F}_{2^{2m}}$ ($m \ge 1$). -/
theorem ddtEntry_pow_two_pow_sub_one_one_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 1 = 4 := by
  let _ := Fintype.ofFinite F
  classical
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  rw [ddtEntry_pow_two_pow_sub_one_one_card_eq hm hcard]
  obtain ⟨ω, hω0, hω1, hω2_0, hω2_1, hω2_ω, hquad, hω3⟩ := exists_primitive_cube_root hm hcard
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by
    calc
      (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3, one_pow]
  have hcube_cases : ∀ y : F, y ^ 3 = 1 ↔ y = 1 ∨ y = ω ∨ y = ω ^ 2 := by
    intro y
    constructor
    · intro hy3
      have hfac : (y + 1) * (y + ω) * (y + ω ^ 2) = 0 := by
        have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
        linear_combination hy3 + (y ^ 2 + y) * hquad + (y + 1) * hω3 + h2
      rcases mul_eq_zero.1 hfac with h12 | h3
      · rcases mul_eq_zero.1 h12 with h1 | h2
        · exact Or.inl (CharTwo.add_eq_zero.1 h1)
        · exact Or.inr (Or.inl (CharTwo.add_eq_zero.1 h2))
      · exact Or.inr (Or.inr (CharTwo.add_eq_zero.1 h3))
    · rintro (rfl | rfl | rfl)
      · exact one_pow 3
      · exact hω3
      · exact hω2_3
  let S : Finset F := {0, 1, ω, ω ^ 2}
  have hS_card : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hω2_ω.symm]
    · simp [hω1.symm, hω2_1.symm]
    · simp [hω0.symm, hω2_0.symm]
  have hequiv : {y : F // y = 0 ∨ y ^ (2 ^ (m - 1) - 1) = 1} ≃ S :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        refine ⟨y, ?_⟩
        rcases hy with rfl | hy1
        · simp [S]
        · by_cases hy0 : y = 0
          · simp [S, hy0]
          · have hy3 := ((pow_two_pow_sub_one_eq_one_iff_cube_root hm hcard hy0).1 hodd).1 hy1
            rcases (hcube_cases y).1 hy3 with rfl | rfl | rfl <;> simp [S]
      invFun := fun ⟨y, hy⟩ ↦ by
        refine ⟨y, ?_⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (one_pow _)
        · exact Or.inr (((pow_two_pow_sub_one_eq_one_iff_cube_root hm hcard hω0).1 hodd).2 hω3)
        · exact Or.inr (((pow_two_pow_sub_one_eq_one_iff_cube_root hm hcard hω2_0).1 hodd).2
            hω2_3)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]

/-- For all $b \in \mathbb{F}_{2^{2m}} \setminus \{0, 1\}$, $\Delta_f(1, b) \le 2$ for
$f(x) = x^{2^m - 1}$ on $\mathbb{F}_{2^{2m}}$ ($m \ge 1$). -/
theorem ddtEntry_pow_two_pow_sub_one_of_ne_zero_ne_one {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 b ≤ 2 := by
  let _ := Fintype.ofFinite F
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  have hexp_ne : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  set c := b ^ (2 ^ m)
  let P : Polynomial F :=
    Polynomial.C (c * b ^ 2) * Polynomial.X ^ 4 +
      Polynomial.C (c * b ^ 2 + c * b + c + b) * Polynomial.X ^ 2 +
      Polynomial.C (c * b + c + b) * Polynomial.X
  have hlead : c * b ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero 2 hb0)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h4 : P.coeff 4 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero] at h4
    exact hlead h4
  have hP_deg : P.natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le 4)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (le_trans (Polynomial.natDegree_X_pow_le 2) (by norm_num))
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
        (le_trans Polynomial.natDegree_X_le (by norm_num))
  have hP_eval0 : P.eval 0 = 0 := by
    simp [P]
  have hP_eval1 : P.eval 1 = 0 := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    exact charTwo_eq_of_add (c * b ^ 2 + c * b + c + b) (by ring)
  have hsol_root : ∀ x : F,
      derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 x = b →
        x ≠ 0 ∧ x ≠ 1 ∧ P.eval x = 0 := by
    intro x hx
    rw [derivative_apply_charTwo] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_add, one_pow, zero_pow hexp_ne, add_zero] at hx
      exact hb1 hx.symm
    have hx1 : x ≠ 1 := by
      rintro rfl
      rw [CharTwo.add_self_eq_zero, zero_pow hexp_ne, one_pow, zero_add] at hx
      exact hb1 hx.symm
    have hmul := congr_arg (fun z ↦ z * ((x + 1) * x)) hx
    have hmul1 : (x + 1) ^ (2 ^ m - 1) * ((x + 1) * x) = (x ^ (2 ^ m) + 1) * x := by
      calc
        (x + 1) ^ (2 ^ m - 1) * ((x + 1) * x) =
            ((x + 1) ^ (2 ^ m - 1) * (x + 1)) * x := by ring
        _ = (x + 1) ^ (2 ^ m) * x := by rw [← pow_succ, Nat.sub_add_cancel h1]
        _ = (x ^ (2 ^ m) + 1) * x := by rw [add_pow_two_pow, one_pow]
    have hmul2 : x ^ (2 ^ m - 1) * ((x + 1) * x) = x ^ (2 ^ m) * (x + 1) := by
      calc
        x ^ (2 ^ m - 1) * ((x + 1) * x) = (x ^ (2 ^ m - 1) * x) * (x + 1) := by ring
        _ = x ^ (2 ^ m) * (x + 1) := by rw [← pow_succ, Nat.sub_add_cancel h1]
    rw [add_mul, hmul1, hmul2] at hmul
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have hdue1 : x ^ (2 ^ m) = b * x ^ 2 + (b + 1) * x := by
      linear_combination -hmul + (x ^ (2 ^ m) + x ^ (2 ^ m) * x - b * x ^ 2 - b * x) * h2
    have hdue2 : x + c * (x ^ (2 ^ m)) ^ 2 + (c + 1) * x ^ (2 ^ m) = 0 := by
      have hpow := congr_arg (fun z : F ↦ z ^ (2 ^ m)) hdue1
      have hleft : (x ^ (2 ^ m)) ^ (2 ^ m) = x := by
        rw [← pow_mul, ← pow_add, ← two_mul]
        exact pow_two_pow_two_mul_eq_self hcard x
      have hright : (b * x ^ 2 + (b + 1) * x) ^ (2 ^ m) =
          c * (x ^ (2 ^ m)) ^ 2 + (c + 1) * x ^ (2 ^ m) := by
        rw [add_pow_two_pow, mul_pow, mul_pow, add_pow_two_pow, one_pow, ← pow_mul, mul_comm 2,
          pow_mul]
      rw [hleft, hright] at hpow
      refine charTwo_eq_of_add x ?_
      linear_combination -hpow
    rw [hdue1] at hdue2
    have hsq : (b * x ^ 2 + (b + 1) * x) ^ 2 = b ^ 2 * x ^ 4 + (b ^ 2 + 1) * x ^ 2 := by
      have hsq1 : (b * x ^ 2 + (b + 1) * x) ^ 2 =
          (b * x ^ 2) ^ 2 + ((b + 1) * x) ^ 2 := by
        simpa using add_pow_two_pow (b * x ^ 2) ((b + 1) * x) 1
      have hsq2 : (b + 1) ^ 2 = b ^ 2 + 1 := by
        simpa using add_pow_two_pow b 1 1
      rw [hsq1, mul_pow, mul_pow, hsq2]
      ring
    rw [hsq] at hdue2
    refine ⟨hx0, hx1, ?_⟩
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination hdue2 - x * h2
  classical
  let Sol : Finset F :=
    Finset.univ.filter fun x ↦ derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 x = b
  have h0_not : (0 : F) ∉ Sol := by
    simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h ↦ (hsol_root 0 h).1 rfl
  have h1_not : (1 : F) ∉ Sol := by
    simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h ↦ (hsol_root 1 h).2.1 rfl
  have hsub : insert (0 : F) (insert (1 : F) Sol) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    simp only [Finset.mem_insert, Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | hx
    · exact hP_eval0
    · exact hP_eval1
    · exact (hsol_root x hx).2.2
  have hcard_ins : (insert (0 : F) (insert (1 : F) Sol)).card = Sol.card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem h1_not]
    simp [zero_ne_one, h0_not]
  have hcard_le4 : (P.roots.toFinset).card ≤ 4 :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hP_deg)
  rw [ddtEntry_eq_card_filter]
  change Sol.card ≤ 2
  have hle : Sol.card + 2 ≤ 4 := by
    rw [← hcard_ins]
    exact le_trans (Finset.card_le_card hsub) hcard_le4
  omega

/-- Complete characterization of $\Delta_f(1, b)$ for $f(x) = x^{2^m - 1}$ on
$\mathbb{F}_{2^{2m}}$ ($m \ge 1$). -/
theorem ddtEntry_pow_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 0 = 2 ^ m - 2 ∧
      (Even m → ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 1 = 2) ∧
      (Odd m → ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 1 = 4) ∧
      (∀ b : F, b ≠ 0 → b ≠ 1 → ddtEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 b ≤ 2) :=
  ⟨ddtEntry_pow_two_pow_sub_one_zero hm hcard,
   fun heven ↦ ddtEntry_pow_two_pow_sub_one_one_even hm heven hcard,
   fun hodd ↦ ddtEntry_pow_two_pow_sub_one_one_odd hm hodd hcard,
   fun _ hb0 hb1 ↦ ddtEntry_pow_two_pow_sub_one_of_ne_zero_ne_one hm hcard hb0 hb1⟩

end Lemma22

section Uniformity

variable {F : Type*} [Field F] [Finite F]

/-- The power map $f(x) = x^{2^m - 1}$ on $\mathbb{F}_{2^{2m}}$ ($m \ge 1$) is locally-APN. -/
theorem isLocallyAPN_pow_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    IsLocallyAPN (fun x : F ↦ x ^ (2 ^ m - 1)) := by
  rw [isLocallyAPN_iff]
  intro b hb0 hb1
  exact ddtEntry_pow_two_pow_sub_one_of_ne_zero_ne_one hm hcard hb0 hb1

/-- For $m \ge 2$, the differential uniformity of $f(x) = x^{2^m - 1}$ on $\mathbb{F}_{2^{2m}}$
is $\Delta_f = 2^m - 2$. -/
theorem diffUniformity_pow_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    diffUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) = 2 ^ m - 2 := by
  refine le_antisymm ?_ ?_
  · rw [diffUniformity_pow_le_iff]
    intro b
    by_cases hb0 : b = 0
    · subst hb0
      exact le_of_eq (ddtEntry_pow_two_pow_sub_one_zero (by omega) hcard)
    by_cases hb1 : b = 1
    · subst hb1
      rcases Nat.even_or_odd m with heven | hodd
      · rw [ddtEntry_pow_two_pow_sub_one_one_even (by omega) heven hcard]
        have : 4 ≤ 2 ^ m := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        omega
      · rw [ddtEntry_pow_two_pow_sub_one_one_odd (by omega) hodd hcard]
        have hm3 : 3 ≤ m := by
          rcases hodd with ⟨k, rfl⟩
          omega
        have : 8 ≤ 2 ^ m := by
          calc
            8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
        omega
    · have hle2 := ddtEntry_pow_two_pow_sub_one_of_ne_zero_ne_one (by omega) hcard hb0 hb1
      have : 4 ≤ 2 ^ m := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
  · rw [← ddtEntry_pow_two_pow_sub_one_zero (by omega) hcard]
    exact ddtEntry_le_diffUniformity _ one_ne_zero 0

end Uniformity

end

end Papers.arxiv_2105_04284
