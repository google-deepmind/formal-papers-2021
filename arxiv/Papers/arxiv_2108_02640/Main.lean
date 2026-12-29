module

/-
Source paper attribution (adapted work):
Adapted (AI-assisted Lean 4 formalization) from: Dipramit Majumdar and B. Sury,
"Fruit Diophantine Equation", arXiv:2108.02640 (v2),
https://arxiv.org/abs/2108.02640v2.
Original paper copyright (c) 2021 Dipramit Majumdar and B. Sury, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.

Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib

@[expose] public section

namespace Papers.arxiv_2108_02640

private lemma mod_twelve_factor (a b : ℕ)
    (h : (a * b) % 12 = 5 ∨ (a * b) % 12 = 7) :
    (a % 12 = 5 ∨ a % 12 = 7) ∨ (b % 12 = 5 ∨ b % 12 = 7) := by
  have hmul : (a % 12) * (b % 12) % 12 = (a * b) % 12 :=
    (Nat.mul_mod a b 12).symm
  have ha : a % 12 < 12 := Nat.mod_lt a (by norm_num)
  have hb : b % 12 < 12 := Nat.mod_lt b (by norm_num)
  interval_cases a % 12 <;> interval_cases b % 12 <;> omega

private lemma exists_prime_factor_mod_twelve (n : ℕ)
    (hn : n % 12 = 5 ∨ n % 12 = 7) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p % 12 = 5 ∨ p % 12 = 7) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn2 : 2 ≤ n := by
      have := Nat.mod_le n 12
      omega
    by_cases hp : n.Prime
    · exact ⟨n, hp, dvd_refl n, hn⟩
    · obtain ⟨a, b, ha_lt, hb_lt, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn2).mp hp
      have hfab : (a * b) % 12 = 5 ∨ (a * b) % 12 = 7 := by
        rwa [hab]
      rcases mod_twelve_factor a b hfab with ha | hb12
      · obtain ⟨p, hp', hpdvd, hpmod⟩ := ih a ha_lt ha
        exact ⟨p, hp', dvd_trans hpdvd ⟨b, hab.symm⟩, hpmod⟩
      · obtain ⟨p, hp', hpdvd, hpmod⟩ := ih b hb_lt hb12
        exact ⟨p, hp', dvd_trans hpdvd ⟨a, by rw [mul_comm, hab]⟩, hpmod⟩

private lemma legendreSym_three_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp : p % 12 = 5 ∨ p % 12 = 7) : legendreSym p 3 = -1 := by
  have h32 : legendreSym 3 2 = -1 := by
    apply (legendreSym.eq_neg_one_iff (p := 3) (a := 2)).mpr
    decide
  rcases hp with hp5 | hp7
  · have hp4 : p % 4 = 1 := by omega
    have hp3 : p % 3 = 2 := by omega
    have hrec := legendreSym.quadratic_reciprocity_one_mod_four
      (p := p) (q := 3) hp4 (by norm_num)
    have h3p : legendreSym 3 (p : ℤ) = -1 := by
      rw [legendreSym.mod (p := 3) (p : ℤ), ← Int.natCast_emod, hp3]
      exact h32
    have hrec' : legendreSym 3 (p : ℤ) = legendreSym p 3 := by
      simpa using hrec
    rw [← hrec']
    exact h3p
  · have hp4 : p % 4 = 3 := by omega
    have hp3 : p % 3 = 1 := by omega
    have hrec := legendreSym.quadratic_reciprocity_three_mod_four
      (p := p) (q := 3) hp4 (by norm_num)
    have h3p : legendreSym 3 (p : ℤ) = 1 := by
      rw [legendreSym.mod (p := 3) (p : ℤ), ← Int.natCast_emod, hp3]
      simp
    rw [h3p] at hrec
    have hrec' : (1 : ℤ) = -legendreSym p 3 := by
      simpa using hrec
    rw [hrec']
    omega

private lemma not_isSquare_three_mod_prime {p : ℕ} [Fact p.Prime]
    (hp : p % 12 = 5 ∨ p % 12 = 7) : ¬ IsSquare (3 : ZMod p) := by
  simpa using
    (legendreSym.eq_neg_one_iff (p := p) (a := 3)).mp
      (legendreSym_three_eq_neg_one hp)

private lemma natAbs_mod_twelve {z : ℤ} (hz : z % 12 = 5 ∨ z % 12 = 7) :
    z.natAbs % 12 = 5 ∨ z.natAbs % 12 = 7 := by
  set n := z.natAbs
  rcases Int.natAbs_eq z with h | h
  · rcases hz with hz | hz
    · left; omega
    · right; omega
  · rcases hz with hz | hz
    · right; omega
    · left; omega

theorem theorem_1_1 : ¬ ∃ x y z : ℤ, y^2 - x*y*z + z^2 = x^3 - 5 := by
  rintro ⟨x, y, z, h⟩
  rcases Int.even_or_odd' x with ⟨k, hx | hx⟩
  · -- x = 2*k
    rw [hx] at h
    have hu : (y - k*z)^2 - (k^2 - 1)*z^2 = 8*k^3 - 5 := by
      calc
        (y - k*z)^2 - (k^2 - 1)*z^2 = y^2 - (2*k)*y*z + z^2 := by ring
        _ = (2*k)^3 - 5 := h
        _ = 8*k^3 - 5 := by ring
    rcases Int.even_or_odd' k with ⟨m, hk | hk⟩
    · -- k even
      have hlem : ∀ U M Z : ZMod 4,
          U^2 - (((2 : ZMod 4)*M)^2 - 1)*Z^2 = 8*((2 : ZMod 4)*M)^3 - 5 →
          False := by decide
      have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hu
      rw [hk] at hc
      push_cast at hc
      exact hlem _ _ _ hc
    · -- k odd
      have hlem : ∀ U M Z : ZMod 8,
          U^2 - (((2 : ZMod 8)*M + 1)^2 - 1)*Z^2 =
            8*((2 : ZMod 8)*M + 1)^3 - 5 → False := by decide
      have hc := congrArg (fun t : ℤ => (t : ZMod 8)) hu
      rw [hk] at hc
      push_cast at hc
      exact hlem _ _ _ hc
  · -- x = 2*k + 1
    -- y and z are even
    have hlem2 : ∀ Y K Z : ZMod 2,
        Y^2 - (((2 : ZMod 2)*K + 1)*Y*Z) + Z^2 =
          (((2 : ZMod 2)*K + 1)^3 - 5) → Y = 0 ∧ Z = 0 := by decide
    have hc2 := congrArg (fun t : ℤ => (t : ZMod 2)) h
    rw [hx] at hc2
    push_cast at hc2
    have hyz2 := hlem2 (y : ZMod 2) (k : ZMod 2) (z : ZMod 2) hc2
    have hy_even : Even y := ZMod.intCast_eq_zero_iff_even.mp hyz2.1
    have hz_even : Even z := ZMod.intCast_eq_zero_iff_even.mp hyz2.2
    rcases hy_even with ⟨a, ha⟩
    rcases hz_even with ⟨b, hb⟩
    have hy2 : y = 2*a := by omega
    have hz2 : z = 2*b := by omega
    -- x is 1 mod 4
    have hxZ4 : (x : ZMod 4) = 1 := by
      have hlem4 : ∀ X A B : ZMod 4,
          ((2 : ZMod 4)*A)^2 - X*((2 : ZMod 4)*A)*((2 : ZMod 4)*B) +
            ((2 : ZMod 4)*B)^2 = X^3 - 5 → X = 1 := by decide
      have hc4 := congrArg (fun t : ℤ => (t : ZMod 4)) h
      rw [hy2, hz2] at hc4
      push_cast at hc4
      exact hlem4 (x : ZMod 4) (a : ZMod 4) (b : ZMod 4) hc4
    have hxmod4 : x % 4 = 1 := by
      have ht := (ZMod.intCast_eq_intCast_iff' x 1 4).mp hxZ4
      norm_num at ht
      exact ht
    have hxmod12 : x % 12 = 1 ∨ x % 12 = 5 ∨ x % 12 = 9 := by
      have hxmod2 : x % 2 = 1 := by omega
      omega
    -- equation (4)
    let u : ℤ := y - x*b
    have hu4 : u^2 - (x^2 - 4)*b^2 = x^3 - 5 := by
      dsimp [u]
      calc
        (y - x*b)^2 - (x^2 - 4)*b^2 = y^2 - x*y*(2*b) + (2*b)^2 := by ring
        _ = y^2 - x*y*z + z^2 := by rw [hz2]
        _ = x^3 - 5 := h
    rcases hxmod12 with hx1 | hx5 | hx9
    · -- x ≡ 1 mod 12
      have hxZ3 : (x : ZMod 3) = 1 := by
        have hxmod3 : x % 3 = 1 := by omega
        exact (ZMod.intCast_eq_intCast_iff' x 1 3).mpr (by norm_num [hxmod3])
      have hlem3 : ∀ U V : ZMod 3,
          U^2 - (((1 : ZMod 3)^2 - 4)*V^2) = (1 : ZMod 3)^3 - 5 →
          False := by decide
      have hc3 := congrArg (fun t : ℤ => (t : ZMod 3)) hu4
      push_cast at hc3
      rw [hxZ3] at hc3
      exact hlem3 (u : ZMod 3) (b : ZMod 3) hc3
    · -- x ≡ 5 mod 12
      have hxmod3 : x % 3 = 2 := by omega
      have hxZ3 : (x : ZMod 3) = 2 := by
        exact (ZMod.intCast_eq_intCast_iff' x 2 3).mpr (by norm_num [hxmod3])
      have hlem3 : ∀ U V : ZMod 3,
          U^2 - (((2 : ZMod 3)^2 - 4)*V^2) = (2 : ZMod 3)^3 - 5 →
          U = 0 := by decide
      have hc3 := congrArg (fun t : ℤ => (t : ZMod 3)) hu4
      push_cast at hc3
      rw [hxZ3] at hc3
      have huZ3 : (u : ZMod 3) = 0 := hlem3 (u : ZMod 3) (b : ZMod 3) hc3
      have h3dvd : (3 : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp huZ3
      obtain ⟨w, hw⟩ := h3dvd
      obtain ⟨r, hr⟩ : ∃ r : ℤ, x = 12*r + 5 := by
        refine ⟨x / 12, ?_⟩
        omega
      have hlem9 : ∀ R W V : ZMod 9,
          ((3 : ZMod 9)*W)^2 -
              ((((12 : ZMod 9)*R + 5)^2 - 4)*V^2) =
            ((12 : ZMod 9)*R + 5)^3 - 5 →
          R = 1 ∨ R = 4 ∨ R = 7 := by decide
      have hc9 := congrArg (fun t : ℤ => (t : ZMod 9)) hu4
      rw [hw, hr] at hc9
      push_cast at hc9
      have hrZ9 := hlem9 (r : ZMod 9) (w : ZMod 9) (b : ZMod 9) hc9
      have hr_mod9 : r % 9 = 1 ∨ r % 9 = 4 ∨ r % 9 = 7 := by
        rcases hrZ9 with h1 | h4 | h7
        · left
          have ht := (ZMod.intCast_eq_intCast_iff' r 1 9).mp h1
          norm_num at ht
          exact ht
        · right; left
          have ht := (ZMod.intCast_eq_intCast_iff' r 4 9).mp h4
          norm_num at ht
          exact ht
        · right; right
          have ht := (ZMod.intCast_eq_intCast_iff' r 7 9).mp h7
          norm_num at ht
          exact ht
      have hr_mod3 : r % 3 = 1 := by omega
      obtain ⟨s, hs⟩ : ∃ s : ℤ, r = 3*s + 1 := by
        refine ⟨r / 3, ?_⟩
        omega
      have hzmod : (12*s + 5) % 12 = 5 := by omega
      let n : ℕ := (12*s + 5).natAbs
      have hnmod : n % 12 = 5 ∨ n % 12 = 7 := natAbs_mod_twelve (Or.inl hzmod)
      obtain ⟨p, hp_prime, hp_dvd_n, hp_mod⟩ := exists_prime_factor_mod_twelve n hnmod
      have hpdvd_nZ : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hp_dvd_n
      have hpdvd_z : (p : ℤ) ∣ 12*s + 5 := by
        rcases Int.natAbs_eq (12*s + 5) with hpos | hneg
        · rw [hpos]; exact hpdvd_nZ
        · rw [hneg]; exact dvd_neg.mpr hpdvd_nZ
      have hpdvd_x2 : (p : ℤ) ∣ x - 2 := by
        have hmul : (p : ℤ) ∣ 3*(12*s + 5) := dvd_mul_of_dvd_right hpdvd_z 3
        have hx2 : x - 2 = 3*(12*s + 5) := by omega
        rwa [hx2]
      have : Fact p.Prime := ⟨hp_prime⟩
      have hxZp : (x : ZMod p) = 2 := by
        have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 2) p).mpr hpdvd_x2
        push_cast at hzero
        exact sub_eq_zero.mp hzero
      have hcu := congrArg (fun t : ℤ => (t : ZMod p)) hu4
      push_cast at hcu
      rw [hxZp] at hcu
      ring_nf at hcu
      have hs : IsSquare (3 : ZMod p) :=
        ⟨(u : ZMod p), by simpa [pow_two] using hcu.symm⟩
      exact not_isSquare_three_mod_prime hp_mod hs
    · -- x ≡ 9 mod 12
      have hx2mod : (x - 2) % 12 = 7 := by omega
      have hnmod : (x - 2).natAbs % 12 = 5 ∨ (x - 2).natAbs % 12 = 7 :=
        natAbs_mod_twelve (Or.inr hx2mod)
      let n : ℕ := (x - 2).natAbs
      obtain ⟨p, hp_prime, hp_dvd_n, hp_mod⟩ := exists_prime_factor_mod_twelve n hnmod
      have hpdvd_nZ : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hp_dvd_n
      have hpdvd_x2 : (p : ℤ) ∣ x - 2 := by
        rcases Int.natAbs_eq (x - 2) with hpos | hneg
        · rw [hpos]; exact hpdvd_nZ
        · rw [hneg]; exact dvd_neg.mpr hpdvd_nZ
      have : Fact p.Prime := ⟨hp_prime⟩
      have hxZp : (x : ZMod p) = 2 := by
        have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 2) p).mpr hpdvd_x2
        push_cast at hzero
        exact sub_eq_zero.mp hzero
      have hcu := congrArg (fun t : ℤ => (t : ZMod p)) hu4
      push_cast at hcu
      rw [hxZp] at hcu
      ring_nf at hcu
      have hs : IsSquare (3 : ZMod p) :=
        ⟨(u : ZMod p), by simpa [pow_two] using hcu.symm⟩
      exact not_isSquare_three_mod_prime hp_mod hs

theorem theorem_1_2 (k : ℤ) :
    ¬ ∃ X Y : ℤ, Y ^ 2 - k * X * Y = X ^ 3 - (k ^ 2 + 5) := by
  rintro ⟨X, Y, h⟩
  exact theorem_1_1 ⟨X, Y, k, by linarith⟩

end Papers.arxiv_2108_02640
