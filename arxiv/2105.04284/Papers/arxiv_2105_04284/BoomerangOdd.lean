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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2105_04284.BoomerangEven
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd-Parameter Boomerang Uniformity, Strict Separation, CCZ Bound, and Examples

This module proves that for $m > 1$ odd, the boomerang uniformity of $f(x) = x^{2^m - 1}$ over
$\mathbb{F}_{2^{2m}}$ is $4$ (`Theorem 3.1`), deduces the strict inequality
$\mathcal{B}_f < \Delta_f$ for all $m \ge 3$ and the non-strict bound $\mathcal{B}_f \le \Delta_f$
for all $m \ge 2$, establishes non-bijectivity of $x^{2^m - 1}$ for
$m \ge 2$, proves the CCZ-equivalence lower bound that no permutation CCZ-equivalent to
$x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ has boomerang uniformity smaller than $2^m - 2$
(`Section 1`, line 98), and verifies the explicit examples on $\mathbb{F}_{2^6}$ and
$\mathbb{F}_{2^8}$.

## Main declarations

- `Papers.arxiv_2105_04284.boomerangUniformity_pow_two_pow_sub_one_odd`: $\mathcal{B}_f = 4$ for
  $f(x) = x^{2^m - 1}$ on $\mathbb{F}_{2^{2m}}$ with $m > 1$ odd (`Theorem 3.1`).
- `Papers.arxiv_2105_04284.boomerangUniformity_lt_diffUniformity_pow_two_pow_sub_one`:
  $\mathcal{B}_f < \Delta_f$ for all $m \ge 3$.
- `Papers.arxiv_2105_04284.boomerangUniformity_le_diffUniformity_pow_two_pow_sub_one`:
  $\mathcal{B}_f \le \Delta_f$ for all $m \ge 2$.
- `Papers.arxiv_2105_04284.not_bijective_pow_two_pow_sub_one`: $x \mapsto x^{2^m - 1}$ is not a
  permutation on $\mathbb{F}_{2^{2m}}$ for $m \ge 2$.
- `Papers.arxiv_2105_04284.boomerangUniformity_ge_of_isCCZEquiv_pow_two_pow_sub_one`: every
  permutation CCZ-equivalent to $x \mapsto x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ ($m \ge 2$) has
  boomerang uniformity at least $2^m - 2$ (`Section 1`, line 98).
- `Papers.arxiv_2105_04284.not_exists_perm_isCCZEquiv_pow_two_pow_sub_one_boomerangUniformity_lt`:
  no permutation CCZ-equivalent to $x \mapsto x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ ($m \ge 2$)
  has boomerang uniformity strictly less than $2^m - 2$.
- `Papers.arxiv_2105_04284.example_gf64_pow_seven`: $\Delta_{x^7} = 6$ and
  $\mathcal{B}_{x^7} = 4$ on $\mathbb{F}_{2^6}$ (`Example 3.2`).
- `Papers.arxiv_2105_04284.example_gf256_pow_fifteen`: $\Delta_{x^{15}} = 14$,
  $\mathcal{B}_{x^{15}} = 2$, and non-APNness on $\mathbb{F}_{2^8}$ (`Example 3.4` and
  `Remark 3.9`).

## Source correspondence

- `main.tex` Section 1, line 98 (CCZ-equivalence lower bound),
  Section 3, lines 183–328 (`\label{T1}` and `Example 3.2`), lines 370–372 (`Example 3.4`), and
  lines 448–450 (`Remark 3.9`).

## Formalization notes

- None in this module; see `## Formalization Notes` in `Papers/arxiv_2105_04284/README.md` for the
  $n = 1$ boundary case of Theorem 3.8.
-/

namespace Papers.arxiv_2105_04284

public section

section OddTheorem

variable {F : Type*} [Field F] [Finite F]

/-- For $m > 1$ odd, the boomerang uniformity of $f(x) = x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$
is $4$. -/
theorem boomerangUniformity_pow_two_pow_sub_one_odd {m : ℕ} (hm : 1 < m) (hodd : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    boomerangUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) = 4 := by
  let _ := Fintype.ofFinite F
  classical
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
  have hexp : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  obtain ⟨ω, hω0, hω1, hω2_0, hω2_1, hω2_ω, hquad, hω3⟩ :=
    exists_primitive_cube_root (by omega : 1 ≤ m) hcard
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by
    calc
      (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3, one_pow]
  have hω_pow : ω ^ (2 ^ m - 1) = ω := cube_root_pow_two_pow_sub_one_odd hω3 hodd
  have hω2_pow : (ω ^ 2) ^ (2 ^ m - 1) = ω ^ 2 := cube_root_pow_two_pow_sub_one_odd hω2_3 hodd
  have hω_add1 : ω + 1 = ω ^ 2 := by linear_combination hquad - ω ^ 2 * htwo
  have hω2_add1 : ω ^ 2 + 1 = ω := by linear_combination hquad - ω * htwo
  have hω_sum : ω ^ 2 + ω = 1 := by
    calc
      ω ^ 2 + ω = (ω ^ 2 + ω + 1) + 1 := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 := by rw [hquad, zero_add]
  have hderiv_odd : ∀ y : F,
      derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 y = 1 ↔
        y = 0 ∨ y = 1 ∨ y = ω ∨ y = ω ^ 2 := by
    intro y
    constructor
    · intro hy
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      by_cases hy1 : y = 1
      · exact Or.inr (Or.inl hy1)
      right; right
      have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hmul := congr_arg (fun z ↦ z * ((y + 1) * y)) hy
      rw [derivative_apply_charTwo, add_mul] at hmul
      have hm_a : (y + 1) ^ (2 ^ m - 1) * ((y + 1) * y) = (y ^ (2 ^ m) + 1) * y := by
        calc
          (y + 1) ^ (2 ^ m - 1) * ((y + 1) * y) =
              ((y + 1) ^ (2 ^ m - 1) * (y + 1)) * y := by ring
          _ = (y + 1) ^ (2 ^ m) * y := by rw [← pow_succ, Nat.sub_add_cancel hm1]
          _ = (y ^ (2 ^ m) + 1) * y := by rw [add_pow_two_pow, one_pow]
      have hm_b : y ^ (2 ^ m - 1) * ((y + 1) * y) = y ^ (2 ^ m) * (y + 1) := by
        calc
          y ^ (2 ^ m - 1) * ((y + 1) * y) = (y ^ (2 ^ m - 1) * y) * (y + 1) := by ring
          _ = y ^ (2 ^ m) * (y + 1) := by rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [hm_a, hm_b, one_mul] at hmul
      have hsq_eq : y ^ (2 ^ m) = y ^ 2 := by
        linear_combination hmul - (y ^ (2 ^ m) * y) * htwo
      have hpow2 : y ^ (2 ^ m) = (y ^ 2) ^ (2 ^ (m - 1)) := by
        have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
        conv_lhs => rw [hm_eq, pow_succ, mul_comm, pow_mul]
      rw [hpow2] at hsq_eq
      have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
      have hy2_sub : (y ^ 2) ^ (2 ^ (m - 1) - 1) = 1 :=
        (pow_two_pow_sub_one_eq_one_iff hy2_ne).2 hsq_eq
      have hy2_3 : (y ^ 2) ^ 3 = 1 :=
        ((pow_two_pow_sub_one_eq_one_iff_cube_root (by omega) hcard hy2_ne).1 hodd).1 hy2_sub
      have hy_all : y ^ (2 ^ (2 * m) - 1) = 1 :=
        (pow_two_pow_sub_one_eq_one_iff hy0).2 (pow_two_pow_two_mul_eq_self hcard y)
      have hy3 : y ^ 3 = 1 := by
        have hcop : Nat.gcd 6 (2 ^ (2 * m) - 1) = 3 := by
          have hdvd3 : 3 ∣ 2 ^ (2 * m) - 1 := by
            have h3 := cube_root_pow_two_pow_sub_one_even hω3 (even_two_mul m)
            have hord : orderOf (Units.mk0 ω hω0) = 3 :=
              orderOf_eq_prime (Units.ext hω3) (fun h1 ↦ hω1 (congr_arg Units.val h1))
            rw [← hord, orderOf_dvd_iff_pow_eq_one]
            exact Units.ext h3
          have hodd_card : Odd (2 ^ (2 * m) - 1) := by
            have h2pow : Even (2 ^ (2 * m)) :=
              even_iff_two_dvd.2 (dvd_pow_self 2 (by omega : 2 * m ≠ 0))
            rcases h2pow with ⟨k, hk⟩
            have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
            exact ⟨k - 1, by omega⟩
          have hd_le : Nat.gcd 6 (2 ^ (2 * m) - 1) ≤ 6 :=
            Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 6 _)
          have hd_not2 : ¬ 2 ∣ Nat.gcd 6 (2 ^ (2 * m) - 1) := fun h2 ↦
            Nat.not_even_iff_odd.2 hodd_card
              (even_iff_two_dvd.2 (dvd_trans h2 (Nat.gcd_dvd_right 6 _)))
          have hd_3 : 3 ∣ Nat.gcd 6 (2 ^ (2 * m) - 1) := Nat.dvd_gcd (by norm_num) hdvd3
          omega
        rw [← hcop]
        let u : Fˣ := Units.mk0 y hy0
        have hu6 : u ^ 6 = 1 := Units.ext (by
          calc
            y ^ 6 = (y ^ 2) ^ 3 := by ring
            _ = 1 := hy2_3)
        have huall : u ^ (2 ^ (2 * m) - 1) = 1 := Units.ext hy_all
        have hdvd : orderOf u ∣ Nat.gcd 6 (2 ^ (2 * m) - 1) :=
          Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.2 hu6) (orderOf_dvd_iff_pow_eq_one.2 huall)
        exact congr_arg Units.val (orderOf_dvd_iff_pow_eq_one.1 hdvd)
      have hfac : (y + 1) * (y + ω) * (y + ω ^ 2) = 0 := by
        linear_combination hy3 + (y ^ 2 + y) * hquad + (y + 1) * hω3 + htwo
      rcases mul_eq_zero.1 hfac with h12 | h3
      · rcases mul_eq_zero.1 h12 with h1 | h2
        · exact absurd (CharTwo.add_eq_zero.1 h1) hy1
        · exact Or.inl (CharTwo.add_eq_zero.1 h2)
      · exact Or.inr (CharTwo.add_eq_zero.1 h3)
    · rintro (rfl | rfl | rfl | rfl)
      · rw [derivative_apply_charTwo]; simp [hexp]
      · rw [derivative_apply_charTwo]; simp [CharTwo.add_self_eq_zero, hexp]
      · rw [derivative_apply_charTwo, hω_add1, hω2_pow, hω_pow]
        exact hω_sum
      · rw [derivative_apply_charTwo, hω2_add1, hω_pow, hω2_pow, add_comm]
        exact hω_sum
  have hbdry_one :
      Nat.card {p : F × F // BctPowSubOneSys m 1 p.1 p.2 ∧
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} = 2 := by
    let S : Finset (F × F) := {(0, 1), (1, 0)}
    have hS_card : S.card = 2 :=
      Finset.card_pair (fun h ↦ zero_ne_one (Prod.ext_iff.1 h).1)
    have heq : {p : F × F // BctPowSubOneSys m 1 p.1 p.2 ∧
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} ≃ S :=
      { toFun := fun ⟨⟨x, y⟩, hsys, hbd⟩ ↦ by
          refine ⟨(x, y), ?_⟩
          rcases hbd with rfl | rfl | rfl | rfl
          · obtain ⟨hy1, hder⟩ := (bctPowSubOneSys_zero_left_iff (by omega)).1 hsys
            rcases (hderiv_odd y).1 hder with rfl | rfl | rfl | rfl
            · simp [hexp] at hy1
            · simp [S]
            · rw [hω_pow] at hy1; exact absurd hy1 hω1
            · rw [hω2_pow] at hy1; exact absurd hy1 hω2_1
          · obtain ⟨hy0, hder⟩ := (bctPowSubOneSys_one_left_iff (by omega)).1 hsys
            rcases (hderiv_odd y).1 hder with rfl | rfl | rfl | rfl
            · simp [S]
            · rw [one_pow, CharTwo.add_self_eq_zero] at hy0; exact absurd hy0 one_ne_zero
            · rw [hω_pow, CharTwo.add_self_eq_zero] at hy0; exact absurd hy0 hω0
            · rw [hω2_pow, CharTwo.add_self_eq_zero] at hy0; exact absurd hy0 hω2_0
          · obtain ⟨hx1, hder⟩ :=
              (bctPowSubOneSys_zero_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
            rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
            · simp [hexp] at hx1
            · simp [S]
            · rw [hω_pow] at hx1; exact absurd hx1 hω1
            · rw [hω2_pow] at hx1; exact absurd hx1 hω2_1
          · obtain ⟨hx0, hder⟩ :=
              (bctPowSubOneSys_one_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
            rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
            · simp [S]
            · rw [one_pow, CharTwo.add_self_eq_zero] at hx0; exact absurd hx0 one_ne_zero
            · rw [hω_pow, CharTwo.add_self_eq_zero] at hx0; exact absurd hx0 hω0
            · rw [hω2_pow, CharTwo.add_self_eq_zero] at hx0; exact absurd hx0 hω2_0
        invFun := fun ⟨p, hp⟩ ↦ by
          refine ⟨p, ?_⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ⟨(bctPowSubOneSys_zero_left_iff (by omega)).2
              ⟨one_pow _, (hderiv_odd 1).2 (Or.inr (Or.inl rfl))⟩, Or.inl rfl⟩
          · exact ⟨(bctPowSubOneSys_one_left_iff (by omega)).2
              ⟨by simp [hexp, CharTwo.add_self_eq_zero], (hderiv_odd 0).2 (Or.inl rfl)⟩,
              Or.inr (Or.inl rfl)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
  have hint_one :
      Nat.card {p : F × F // BctPowSubOneSys m 1 p.1 p.2 ∧
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} = 2 := by
    let S : Finset (F × F) := {(ω, ω ^ 2), (ω ^ 2, ω)}
    have hS_card : S.card = 2 :=
      Finset.card_pair (fun h ↦ hω2_ω (Prod.ext_iff.1 h).1.symm)
    have heq : {p : F × F // BctPowSubOneSys m 1 p.1 p.2 ∧
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} ≃ S :=
      { toFun := fun ⟨⟨x, y⟩, hsys, hx0, hx1, hy0, hy1⟩ ↦ by
          refine ⟨(x, y), ?_⟩
          obtain ⟨_, hlin⟩ :=
            bctPowSubOneSys_interior_equations (by omega) hcard hsys
          have htwo_pow : ((1 : F) + 1) ^ (2 ^ m + 1) = 0 := by
            rw [CharTwo.add_self_eq_zero, zero_pow (by positivity)]
          rw [htwo_pow, zero_add, one_mul] at hlin
          have hy_eq : y = x + 1 := by linear_combination hlin - (x + 1) * htwo
          have hder : derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 x = 1 := by
            rw [derivative_apply_charTwo, add_comm]
            simpa [hy_eq] using hsys.1
          rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
          · exact absurd rfl hx0
          · exact absurd rfl hx1
          · rw [hy_eq, hω_add1]; simp [S]
          · rw [hy_eq, hω2_add1]; simp [S]
        invFun := fun ⟨p, hp⟩ ↦ by
          refine ⟨p, ?_⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · refine ⟨⟨?_, ?_⟩, hω0, hω1, hω2_0, hω2_1⟩
            · rw [hω_pow, hω2_pow, add_comm]; exact hω_sum
            · rw [hω_add1, hω2_add1, hω2_pow, hω_pow]; exact hω_sum
          · refine ⟨⟨?_, ?_⟩, hω2_0, hω2_1, hω0, hω1⟩
            · rw [hω2_pow, hω_pow]; exact hω_sum
            · rw [hω2_add1, hω_add1, hω_pow, hω2_pow, add_comm]; exact hω_sum
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
  have hbct_one : bctEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 1 = 4 := by
    rw [bctEntry_split_boundary_interior, hbdry_one, hint_one]
  refine le_antisymm ?_ ?_
  · rw [boomerangUniformity_pow_le_iff]
    intro b hb0
    by_cases hb1 : b = 1
    · subst b
      exact le_of_eq hbct_one
    by_cases hbω : b = ω
    · subst b
      have hspec_ω : (ω + 1) ^ (2 ^ m + 1) = 1 := by
        have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hexp_eq : 2 ^ m + 1 = (2 ^ m - 1) + 2 := by omega
        rw [hω_add1, hexp_eq, pow_add, hω2_pow]
        calc
          ω ^ 2 * (ω ^ 2) ^ 2 = (ω ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hω3, one_pow]
      have hbdry_ω :
          Nat.card {p : F × F // BctPowSubOneSys m ω p.1 p.2 ∧
            (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} = 4 := by
        let S : Finset (F × F) := {(0, ω), (1, ω ^ 2), (ω, 0), (ω ^ 2, 1)}
        have hS_card : S.card = 4 := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_pair (fun h ↦ hω2_ω (Prod.ext_iff.1 h).1.symm)]
          · simp [hω1.symm, hω2_1.symm]
          · simp [hω0.symm, hω2_0.symm]
        have heq : {p : F × F // BctPowSubOneSys m ω p.1 p.2 ∧
            (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} ≃ S :=
          { toFun := fun ⟨⟨x, y⟩, hsys, hbd⟩ ↦ by
              refine ⟨(x, y), ?_⟩
              rcases hbd with rfl | rfl | rfl | rfl
              · obtain ⟨hyω, hder⟩ := (bctPowSubOneSys_zero_left_iff (by omega)).1 hsys
                rcases (hderiv_odd y).1 hder with rfl | rfl | rfl | rfl
                · rw [zero_pow hexp] at hyω; exact absurd hyω hω0.symm
                · rw [one_pow] at hyω; exact absurd hyω.symm hω1
                · simp [S]
                · rw [hω2_pow] at hyω; exact absurd hyω hω2_ω
              · obtain ⟨hyω1, hder⟩ := (bctPowSubOneSys_one_left_iff (by omega)).1 hsys
                rcases (hderiv_odd y).1 hder with rfl | rfl | rfl | rfl
                · rw [zero_pow hexp, hω_add1] at hyω1; exact absurd hyω1.symm hω2_0
                · rw [one_pow, hω_add1] at hyω1; exact absurd hyω1.symm hω2_1
                · rw [hω_pow, hω_add1] at hyω1; exact absurd hyω1.symm hω2_ω
                · simp [S]
              · obtain ⟨hxω, hder⟩ :=
                  (bctPowSubOneSys_zero_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
                rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
                · rw [zero_pow hexp] at hxω; exact absurd hxω hω0.symm
                · rw [one_pow] at hxω; exact absurd hxω.symm hω1
                · simp [S]
                · rw [hω2_pow] at hxω; exact absurd hxω hω2_ω
              · obtain ⟨hxω1, hder⟩ :=
                  (bctPowSubOneSys_one_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
                rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
                · rw [zero_pow hexp, hω_add1] at hxω1; exact absurd hxω1.symm hω2_0
                · rw [one_pow, hω_add1] at hxω1; exact absurd hxω1.symm hω2_1
                · rw [hω_pow, hω_add1] at hxω1; exact absurd hxω1.symm hω2_ω
                · simp [S]
            invFun := fun ⟨p, hp⟩ ↦ by
              refine ⟨p, ?_⟩
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact ⟨(bctPowSubOneSys_zero_left_iff (by omega)).2
                  ⟨hω_pow, (hderiv_odd ω).2 (Or.inr (Or.inr (Or.inl rfl)))⟩, Or.inl rfl⟩
              · exact ⟨(bctPowSubOneSys_one_left_iff (by omega)).2
                  ⟨by rw [hω2_pow, hω_add1], (hderiv_odd (ω ^ 2)).2 (Or.inr (Or.inr (Or.inr rfl)))⟩,
                  Or.inr (Or.inl rfl)⟩
              · exact ⟨bctPowSubOneSys_comm ((bctPowSubOneSys_zero_left_iff (by omega)).2
                  ⟨hω_pow, (hderiv_odd ω).2 (Or.inr (Or.inr (Or.inl rfl)))⟩),
                  Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨bctPowSubOneSys_comm ((bctPowSubOneSys_one_left_iff (by omega)).2
                  ⟨by rw [hω2_pow, hω_add1],
                    (hderiv_odd (ω ^ 2)).2 (Or.inr (Or.inr (Or.inr rfl)))⟩),
                  Or.inr (Or.inr (Or.inr rfl))⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
      have hint_ω :
          Nat.card {p : F × F // BctPowSubOneSys m ω p.1 p.2 ∧
            p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} = 0 := by
        rw [Nat.card_eq_zero]
        left
        exact ⟨fun ⟨⟨x, y⟩, hsys, hx0, hx1, hy0, hy1⟩ ↦
          bctPowSubOneSys_interior_no_sol_of_special
            (by omega) hcard hω0 hspec_ω hx0 hx1 hy0 hy1 hsys⟩
      rw [bctEntry_split_boundary_interior, hbdry_ω, hint_ω]
    by_cases hbω2 : b = ω ^ 2
    · subst b
      have hspec_ω2 : (ω ^ 2 + 1) ^ (2 ^ m + 1) = 1 := by
        have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hexp_eq : 2 ^ m + 1 = (2 ^ m - 1) + 2 := by omega
        rw [hω2_add1, hexp_eq, pow_add, hω_pow]
        calc
          ω * ω ^ 2 = ω ^ 3 := by ring
          _ = 1 := hω3
      have hbdry_ω2 :
          Nat.card {p : F × F // BctPowSubOneSys m (ω ^ 2) p.1 p.2 ∧
            (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} = 4 := by
        let S : Finset (F × F) := {(0, ω ^ 2), (1, ω), (ω ^ 2, 0), (ω, 1)}
        have hS_card : S.card = 4 := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_pair (fun h ↦ hω2_ω (Prod.ext_iff.1 h).1)]
          · simp [hω1.symm, hω2_1.symm]
          · simp [hω0.symm, hω2_0.symm]
        have heq : {p : F × F // BctPowSubOneSys m (ω ^ 2) p.1 p.2 ∧
            (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} ≃ S :=
          { toFun := fun ⟨⟨x, y⟩, hsys, hbd⟩ ↦ by
              refine ⟨(x, y), ?_⟩
              rcases hbd with rfl | rfl | rfl | rfl
              · obtain ⟨hyω2, hder⟩ := (bctPowSubOneSys_zero_left_iff (by omega)).1 hsys
                rcases (hderiv_odd y).1 hder with rfl | rfl | rfl | rfl
                · rw [zero_pow hexp] at hyω2; exact absurd hyω2 hω2_0.symm
                · rw [one_pow] at hyω2; exact absurd hyω2.symm hω2_1
                · rw [hω_pow] at hyω2; exact absurd hyω2.symm hω2_ω
                · simp [S]
              · obtain ⟨hyω21, hder⟩ := (bctPowSubOneSys_one_left_iff (by omega)).1 hsys
                rcases (hderiv_odd y).1 hder with rfl | rfl | rfl | rfl
                · rw [zero_pow hexp, hω2_add1] at hyω21; exact absurd hyω21.symm hω0
                · rw [one_pow, hω2_add1] at hyω21; exact absurd hyω21.symm hω1
                · simp [S]
                · rw [hω2_pow, hω2_add1] at hyω21; exact absurd hyω21 hω2_ω
              · obtain ⟨hxω2, hder⟩ :=
                  (bctPowSubOneSys_zero_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
                rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
                · rw [zero_pow hexp] at hxω2; exact absurd hxω2 hω2_0.symm
                · rw [one_pow] at hxω2; exact absurd hxω2.symm hω2_1
                · rw [hω_pow] at hxω2; exact absurd hxω2.symm hω2_ω
                · simp [S]
              · obtain ⟨hxω21, hder⟩ :=
                  (bctPowSubOneSys_one_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
                rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
                · rw [zero_pow hexp, hω2_add1] at hxω21; exact absurd hxω21.symm hω0
                · rw [one_pow, hω2_add1] at hxω21; exact absurd hxω21.symm hω1
                · simp [S]
                · rw [hω2_pow, hω2_add1] at hxω21; exact absurd hxω21 hω2_ω
            invFun := fun ⟨p, hp⟩ ↦ by
              refine ⟨p, ?_⟩
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact ⟨(bctPowSubOneSys_zero_left_iff (by omega)).2
                  ⟨hω2_pow, (hderiv_odd (ω ^ 2)).2 (Or.inr (Or.inr (Or.inr rfl)))⟩, Or.inl rfl⟩
              · exact ⟨(bctPowSubOneSys_one_left_iff (by omega)).2
                  ⟨by rw [hω_pow, hω2_add1], (hderiv_odd ω).2 (Or.inr (Or.inr (Or.inl rfl)))⟩,
                  Or.inr (Or.inl rfl)⟩
              · exact ⟨bctPowSubOneSys_comm ((bctPowSubOneSys_zero_left_iff (by omega)).2
                  ⟨hω2_pow, (hderiv_odd (ω ^ 2)).2 (Or.inr (Or.inr (Or.inr rfl)))⟩),
                  Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨bctPowSubOneSys_comm ((bctPowSubOneSys_one_left_iff (by omega)).2
                  ⟨by rw [hω_pow, hω2_add1],
                    (hderiv_odd ω).2 (Or.inr (Or.inr (Or.inl rfl)))⟩),
                  Or.inr (Or.inr (Or.inr rfl))⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
      have hint_ω2 :
          Nat.card {p : F × F // BctPowSubOneSys m (ω ^ 2) p.1 p.2 ∧
            p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} = 0 := by
        rw [Nat.card_eq_zero]
        left
        exact ⟨fun ⟨⟨x, y⟩, hsys, hx0, hx1, hy0, hy1⟩ ↦
          bctPowSubOneSys_interior_no_sol_of_special
            (by omega) hcard hω2_0 hspec_ω2 hx0 hx1 hy0 hy1 hsys⟩
      rw [bctEntry_split_boundary_interior, hbdry_ω2, hint_ω2]
    · have hbdry_zero :
          Nat.card {p : F × F // BctPowSubOneSys m b p.1 p.2 ∧
            (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} = 0 := by
        rw [Nat.card_eq_zero]
        left
        refine ⟨fun ⟨⟨x, y⟩, hsys, hbd⟩ ↦ ?_⟩
        rcases hbd with rfl | rfl | rfl | rfl
        · obtain ⟨hyb, hder⟩ := (bctPowSubOneSys_zero_left_iff (by omega)).1 hsys
          rcases (hderiv_odd y).1 hder with rfl | rfl | rfl | rfl
          · rw [zero_pow hexp] at hyb; exact hb0 hyb.symm
          · rw [one_pow] at hyb; exact hb1 hyb.symm
          · rw [hω_pow] at hyb; exact hbω hyb.symm
          · rw [hω2_pow] at hyb; exact hbω2 hyb.symm
        · obtain ⟨hyb1, hder⟩ := (bctPowSubOneSys_one_left_iff (by omega)).1 hsys
          rcases (hderiv_odd y).1 hder with rfl | rfl | rfl | rfl
          · rw [zero_pow hexp] at hyb1; exact hb1 (CharTwo.add_eq_zero.1 hyb1.symm)
          · rw [one_pow] at hyb1
            exact hb0 (by
              have h11 := congr_arg (fun z : F ↦ z + 1) hyb1
              simpa [add_assoc, CharTwo.add_self_eq_zero] using h11.symm)
          · rw [hω_pow] at hyb1
            exact hbω2 (by linear_combination -hyb1 + hω_add1 - htwo)
          · rw [hω2_pow] at hyb1
            exact hbω (by linear_combination -hyb1 + hω2_add1 - htwo)
        · obtain ⟨hxb, hder⟩ :=
            (bctPowSubOneSys_zero_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
          rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
          · rw [zero_pow hexp] at hxb; exact hb0 hxb.symm
          · rw [one_pow] at hxb; exact hb1 hxb.symm
          · rw [hω_pow] at hxb; exact hbω hxb.symm
          · rw [hω2_pow] at hxb; exact hbω2 hxb.symm
        · obtain ⟨hxb1, hder⟩ :=
            (bctPowSubOneSys_one_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
          rcases (hderiv_odd x).1 hder with rfl | rfl | rfl | rfl
          · rw [zero_pow hexp] at hxb1; exact hb1 (CharTwo.add_eq_zero.1 hxb1.symm)
          · rw [one_pow] at hxb1
            exact hb0 (by
              have h11 := congr_arg (fun z : F ↦ z + 1) hxb1
              simpa [add_assoc, CharTwo.add_self_eq_zero] using h11.symm)
          · rw [hω_pow] at hxb1
            exact hbω2 (by linear_combination -hxb1 + hω_add1 - htwo)
          · rw [hω2_pow] at hxb1
            exact hbω (by linear_combination -hxb1 + hω2_add1 - htwo)
      rw [bctEntry_split_boundary_interior, hbdry_zero, zero_add]
      exact le_trans
        (bctPowSubOneSys_interior_bound_of_ne_one (by omega) hcard hb0 hb1) (by norm_num)
  · rw [← hbct_one]
    exact bctEntry_le_boomerangUniformity _ one_ne_zero one_ne_zero

/-- For every $m \ge 3$, the power map $f(x) = x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ satisfies
$\mathcal{B}_f < \Delta_f$. -/
theorem boomerangUniformity_lt_diffUniformity_pow_two_pow_sub_one {m : ℕ} (hm : 3 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    boomerangUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) <
      diffUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) := by
  rw [diffUniformity_pow_two_pow_sub_one (by omega) hcard]
  have h8 : 8 ≤ 2 ^ m := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rcases Nat.even_or_odd m with heven | hodd
  · rw [boomerangUniformity_pow_two_pow_sub_one_even (by omega) heven hcard]
    omega
  · rw [boomerangUniformity_pow_two_pow_sub_one_odd (by omega) hodd hcard]
    omega

/-- For every $m \ge 2$, the power map $f(x) = x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ satisfies
$\mathcal{B}_f \le \Delta_f$, with equality at $m = 2$. -/
theorem boomerangUniformity_le_diffUniformity_pow_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    boomerangUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) ≤
      diffUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm3
  · rw [diffUniformity_pow_two_pow_sub_one (by norm_num) hcard,
      boomerangUniformity_pow_two_pow_sub_one_even (by norm_num) (by decide) hcard]
    norm_num
  · exact (boomerangUniformity_lt_diffUniformity_pow_two_pow_sub_one hm3 hcard).le

/-- For $m \ge 2$, the power map $x \mapsto x^{2^m - 1}$ on $\mathbb{F}_{2^{2m}}$ is not
bijective. -/
theorem not_bijective_pow_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    ¬ Function.Bijective (fun x : F ↦ x ^ (2 ^ m - 1)) := by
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
  have hfac : 2 ^ (2 * m) - 1 = (2 ^ m + 1) * (2 ^ m - 1) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add, two_mul]
    zify [h1, Nat.one_le_two_pow] at hsq ⊢
    linear_combination hsq
  let ζ : F := (g : F) ^ (2 ^ m + 1)
  have hζ_pow : ζ ^ (2 ^ m - 1) = 1 := by
    dsimp [ζ]
    rw [← pow_mul, ← hfac, ← Units.val_pow_eq_pow_val, ← hord_g, pow_orderOf_eq_one,
      Units.val_one]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hu1 : g ^ (2 ^ m + 1) = 1 := Units.ext (by simpa [ζ] using h1)
    have hdvd : orderOf g ∣ 2 ^ m + 1 := orderOf_dvd_iff_pow_eq_one.2 hu1
    rw [hord_g] at hdvd
    set N := 2 ^ m
    have h4 : 4 ≤ N := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ N := Nat.pow_le_pow_right (by norm_num) hm
    have hsq : 2 ^ (2 * m) = N * N := by dsimp [N]; rw [← pow_add, two_mul]
    have hlt : N + 1 < 2 ^ (2 * m) - 1 := by
      have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      zify [h1] at hsq ⊢
      nlinarith
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  intro hbij
  exact hζ_ne (hbij.injective (hζ_pow.trans (one_pow _).symm))

end OddTheorem

section CCZBound

/-- No permutation in the CCZ-equivalence class of $x \mapsto x^{2^m - 1}$ over
$\mathbb{F}_{2^{2m}}$ ($m \ge 2$) has boomerang uniformity smaller than $2^m - 2$. -/
theorem boomerangUniformity_ge_of_isCCZEquiv_pow_two_pow_sub_one
    {F G : Type*} [Field F] [Finite F] [Module (ZMod 2) F]
    [AddCommGroup G] [Finite G] [Module (ZMod 2) G]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card F = 2 ^ (2 * m))
    {g : G → G} (hccz : Function.IsCCZEquiv (fun x : F ↦ x ^ (2 ^ m - 1)) g)
    (hg : Function.Bijective g) :
    2 ^ m - 2 ≤ boomerangUniformity g := by
  have hG : ∀ x : G, x + x = 0 := fun x ↦ by
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 x, h2, zero_smul]
  rw [← diffUniformity_pow_two_pow_sub_one hm hcard]
  exact hccz.differentialUniformity_le_boomerangUniformity_of_bijective hG hG hg

/-- Direct negative-existential form of the CCZ boomerang-uniformity lower bound: there is no
permutation CCZ-equivalent to $x \mapsto x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ ($m \ge 2$) with
boomerang uniformity strictly less than $2^m - 2$. -/
theorem not_exists_perm_isCCZEquiv_pow_two_pow_sub_one_boomerangUniformity_lt
    {F G : Type*} [Field F] [Finite F] [Module (ZMod 2) F]
    [AddCommGroup G] [Finite G] [Module (ZMod 2) G]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card F = 2 ^ (2 * m)) :
    ¬ ∃ g : G → G, Function.Bijective g ∧
        Function.IsCCZEquiv (fun x : F ↦ x ^ (2 ^ m - 1)) g ∧
        boomerangUniformity g < 2 ^ m - 2 := by
  rintro ⟨g, hg, hccz, hlt⟩
  exact Nat.not_lt.2
    (boomerangUniformity_ge_of_isCCZEquiv_pow_two_pow_sub_one hm hcard hccz hg) hlt

/-- Specialization of `boomerangUniformity_ge_of_isCCZEquiv_pow_two_pow_sub_one` to
$\mathrm{GF}(2^{2m})$. -/
theorem boomerangUniformity_ge_of_isCCZEquiv_pow_two_pow_sub_one_galoisField
    {m : ℕ} (hm : 2 ≤ m) {g : GaloisField 2 (2 * m) → GaloisField 2 (2 * m)}
    (hccz : Function.IsCCZEquiv (fun x : GaloisField 2 (2 * m) ↦ x ^ (2 ^ m - 1)) g)
    (hg : Function.Bijective g) :
    2 ^ m - 2 ≤ boomerangUniformity g := by
  have hcard : Nat.card (GaloisField 2 (2 * m)) = 2 ^ (2 * m) := by
    simpa using GaloisField.card 2 (2 * m) (by omega)
  exact boomerangUniformity_ge_of_isCCZEquiv_pow_two_pow_sub_one hm hcard hccz hg

/-- Specialization of `not_exists_perm_isCCZEquiv_pow_two_pow_sub_one_boomerangUniformity_lt` to
$\mathrm{GF}(2^{2m})$. -/
theorem not_exists_perm_isCCZEquiv_pow_two_pow_sub_one_galoisField_boomerangUniformity_lt
    {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ g : GaloisField 2 (2 * m) → GaloisField 2 (2 * m),
        Function.Bijective g ∧
          Function.IsCCZEquiv (fun x : GaloisField 2 (2 * m) ↦ x ^ (2 ^ m - 1)) g ∧
          boomerangUniformity g < 2 ^ m - 2 := by
  have hcard : Nat.card (GaloisField 2 (2 * m)) = 2 ^ (2 * m) := by
    simpa using GaloisField.card 2 (2 * m) (by omega)
  exact not_exists_perm_isCCZEquiv_pow_two_pow_sub_one_boomerangUniformity_lt hm hcard

end CCZBound

section ConcreteExamples

/-- Non-vacuity check: the CCZ-equivalence class of $x \mapsto x^{2^m - 1}$ on
$\mathrm{GF}(2^{2m})$ ($m \ge 2$) is inhabited (by the power map itself) and satisfies all
field, cardinality, characteristic-`2`, and `ZMod 2`-module hypotheses. -/
theorem isCCZEquiv_pow_two_pow_sub_one_self_galoisField {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (GaloisField 2 (2 * m)) = 2 ^ (2 * m) ∧
      Function.IsCCZEquiv (fun x : GaloisField 2 (2 * m) ↦ x ^ (2 ^ m - 1))
        (fun x : GaloisField 2 (2 * m) ↦ x ^ (2 ^ m - 1)) :=
  ⟨by simpa using GaloisField.card 2 (2 * m) (by omega), Function.IsCCZEquivOver.refl _⟩

/-- Over $\mathbb{F}_{2^6}$, the non-permutation power map $x \mapsto x^7$ has differential
uniformity $6$ and boomerang uniformity $4$. -/
theorem example_gf64_pow_seven :
    ¬ Function.Bijective (fun x : GaloisField 2 6 ↦ x ^ 7) ∧
      diffUniformity (fun x : GaloisField 2 6 ↦ x ^ 7) = 6 ∧
      boomerangUniformity (fun x : GaloisField 2 6 ↦ x ^ 7) = 4 := by
  let K := GaloisField 2 6
  have hcardK : Nat.card K = 2 ^ (2 * 3) := by
    simpa using GaloisField.card 2 6 (by norm_num)
  have hfn : (fun x : K ↦ x ^ 7) = (fun x : K ↦ x ^ (2 ^ 3 - 1)) := by
    ext x
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hfn]
    exact not_bijective_pow_two_pow_sub_one (m := 3) (by norm_num) hcardK
  · rw [hfn, diffUniformity_pow_two_pow_sub_one (m := 3) (by norm_num) hcardK]
    norm_num
  · rw [hfn, boomerangUniformity_pow_two_pow_sub_one_odd (m := 3) (by norm_num) (by decide) hcardK]

/-- Over $\mathbb{F}_{2^8}$, the non-permutation power map $x \mapsto x^{15}$ has differential
uniformity $14$ and boomerang uniformity $2$, witnessing that boomerang uniformity $2$ does not
imply APNness. -/
theorem example_gf256_pow_fifteen :
    ¬ Function.Bijective (fun x : GaloisField 2 8 ↦ x ^ 15) ∧
      diffUniformity (fun x : GaloisField 2 8 ↦ x ^ 15) = 14 ∧
      boomerangUniformity (fun x : GaloisField 2 8 ↦ x ^ 15) = 2 ∧
      ¬ IsAPN (fun x : GaloisField 2 8 ↦ x ^ 15) := by
  let K := GaloisField 2 8
  have hcardK : Nat.card K = 2 ^ (2 * 4) := by
    simpa using GaloisField.card 2 8 (by norm_num)
  have hfn : (fun x : K ↦ x ^ 15) = (fun x : K ↦ x ^ (2 ^ 4 - 1)) := by
    ext x
    norm_num
  have hdiff : diffUniformity (fun x : K ↦ x ^ 15) = 14 := by
    rw [hfn, diffUniformity_pow_two_pow_sub_one (m := 4) (by norm_num) hcardK]
    norm_num
  refine ⟨?_, hdiff, ?_, ?_⟩
  · rw [hfn]
    exact not_bijective_pow_two_pow_sub_one (m := 4) (by norm_num) hcardK
  · rw [hfn,
      boomerangUniformity_pow_two_pow_sub_one_even (m := 4) (by norm_num) (by decide) hcardK]
  · rw [isAPN_iff, hdiff]
    norm_num

end ConcreteExamples

end

end Papers.arxiv_2105_04284
