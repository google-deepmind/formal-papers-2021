module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bodiu, "A note on some properties of
   the $\lambda$-Polynomial", arXiv:2110.05194 (v2), https://arxiv.org/abs/2110.05194. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.RingTheory.Int.Basic

/-!
# Preliminary Coprimality and Divisibility Lemmas (`arXiv:2110.05194`, Section 1)

Formalizes the elementary divisibility and coprimality lemmas in Section 1 of David Bodiu,
*A note on some properties of the $\lambda$-Polynomial* (`arXiv:2110.05194v2`).

## Main declarations

- `Papers.arxiv_2110_05194.not_dvd_add_of_dvd_of_not_dvd`: if $d \mid a$ and $d \nmid b$, then
  $d \nmid (a + b)$.
- `Papers.arxiv_2110_05194.isCoprime_mul_add`: if $a, b \in \mathbb{Z}$ are coprime, then
  $ab$ and $a + b$ are coprime.
- `Papers.arxiv_2110_05194.isCoprime_pow_mul_pow_add`: if $a, b \in \mathbb{Z}$ are coprime and
  $m_1, m_2 > 0$, then $(ab)^{m_1}$ and $(a + b)^{m_2}$ are coprime.

## Source correspondence

- `sample.tex:46` (Lemma 1.1) →
  `Papers.arxiv_2110_05194.not_dvd_add_of_dvd_of_not_dvd`
- `sample.tex:51` (Lemma 1.2) →
  `Papers.arxiv_2110_05194.isCoprime_mul_add`
- `sample.tex:56` (Corollary 1.3) →
  `Papers.arxiv_2110_05194.isCoprime_pow_mul_pow_add`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_05194

/-- Let $a, b, d \in \mathbb{Z}$. If $d$ divides $a$ and does not divide $b$, then $d$ does not
divide $a + b$. -/
lemma not_dvd_add_of_dvd_of_not_dvd {a b d : ℤ} (hda : d ∣ a) (hdb : ¬ d ∣ b) :
    ¬ d ∣ (a + b) := by
  intro hdab
  obtain ⟨k, rfl⟩ := hda
  obtain ⟨h, hh⟩ := hdab
  refine hdb ⟨h - k, ?_⟩
  linarith

/-- Let $a, b \in \mathbb{Z}$ be coprime. Then $a b$ and $a + b$ are coprime. -/
lemma isCoprime_mul_add {a b : ℤ} (hab : IsCoprime a b) : IsCoprime (a * b) (a + b) := by
  by_cases hunit : (a * b).natAbs = 1
  · obtain ⟨u, hu⟩ := Int.isUnit_iff_natAbs_eq.mpr hunit
    exact ⟨(u⁻¹ : ℤˣ), 0, by simp [← hu]⟩
  · rw [Int.isCoprime_iff_nat_coprime]
    by_contra hncop
    obtain ⟨p, hp, hpdvd_ab, hpdvd_add⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdiv_mul : (p : ℤ) ∣ a * b := Int.natCast_dvd.mpr hpdvd_ab
    have hdiv_add : (p : ℤ) ∣ a + b := Int.natCast_dvd.mpr hpdvd_add
    rcases hp_int.dvd_mul.mp hdiv_mul with hpa | hpb
    · have hnpb : ¬ (p : ℤ) ∣ b := fun hpb ↦
        hp_int.not_isUnit (hab.isUnit_of_dvd' hpa hpb)
      exact not_dvd_add_of_dvd_of_not_dvd hpa hnpb hdiv_add
    · have hnpa : ¬ (p : ℤ) ∣ a := fun hpa ↦
        hp_int.not_isUnit (hab.isUnit_of_dvd' hpa hpb)
      rw [add_comm] at hdiv_add
      exact not_dvd_add_of_dvd_of_not_dvd hpb hnpa hdiv_add

/-- Let $a, b \in \mathbb{Z}$ be coprime. Then $(a b)^{m_1}$ and $(a + b)^{m_2}$ are coprime for
any positive integers $m_1$ and $m_2$. -/
lemma isCoprime_pow_mul_pow_add {a b : ℤ} {m₁ m₂ : ℕ} (hab : IsCoprime a b)
    (_hm₁ : 0 < m₁) (_hm₂ : 0 < m₂) :
    IsCoprime ((a * b) ^ m₁) ((a + b) ^ m₂) :=
  (isCoprime_mul_add hab).pow

end Papers.arxiv_2110_05194
