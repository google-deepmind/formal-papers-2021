module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manideepa Saha, Sucharita Biswas, Angsuman Das, "On Perfectness of Annihilating-Ideal Graph of
\mathbb{Z}_n", arXiv:2108.12260 (2021-08-26), https://arxiv.org/abs/2108.12260,
DOI: 10.22049/cco.2021.27382.1252. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2108_12260.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Papers.arxiv_2108_12260.FourPrimes
import Papers.arxiv_2108_12260.NonPerfectCases
import Papers.arxiv_2108_12260.ThreePrimes
import Papers.arxiv_2108_12260.TwoAndOnePrimes

/-!
# Characterization of Perfect Annihilating-Ideal Graphs of $\mathbb{Z}_n$

This module combines the necessity and sufficiency results for the perfection of the
annihilating-ideal graph `annihilatingIdealGraph (ZMod n)` (`arXiv:2108.12260v1`), isolated inside
`namespace Papers.arxiv_2108_12260`:

1. **Four-prime biconditional**: for $n = \prod_{i=0}^3 p_i^{\alpha_i}$ with pairwise distinct
   primes $p_i$ and exponents $\alpha_i \ge 1$, $\mathbb{AG}(\mathbb{Z}_n)$ is perfect if and only
   if $\alpha_i = 1$ for every $i$.
2. **Main characterization**: for $n \ge 2$, $\mathbb{AG}(\mathbb{Z}_n)$ is perfect if and only if
   $n$ has one of the four forms $p_1^{\alpha_1}$, $p_1^{\alpha_1} p_2^{\alpha_2}$,
   $p_1^{\alpha_1} p_2 p_3$, or $p_1 p_2 p_3 p_4$ for pairwise distinct primes $p_i$ and
   exponents $\alpha_i \ge 1$. Including $n \le 1$ gives the complete characterization for all
   `n : ℕ`.
3. **Concrete non-vacuous witnesses**: intended-domain sanity checks covering `ZMod 0`, `ZMod 1`,
   `ZMod 8`, `ZMod 36`, `ZMod 120`, `ZMod 210`, and imperfection for `ZMod 180`, `ZMod 420`, and
   `ZMod 2310`.

## Main declarations

- `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_of_four_primes_iff`
- `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_four_primes_iff`
- `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_zmod_iff`
- `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_zmod_iff_all`

## Source correspondence

All references are to `arXiv:2108.12260v1`:

- Lemma 2.2 full iff (Section 2):
  `isPerfect_annihilatingIdealGraph_of_four_primes_iff`,
  `isPerfect_annihilatingIdealGraph_four_primes_iff`.
- Theorem 1.1 (Section 1; proved in Section 2):
  `isPerfect_annihilatingIdealGraph_zmod_iff`,
  `isPerfect_annihilatingIdealGraph_zmod_iff_all`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_12260

open SimpleGraph

section FourPrimesIff

/-- For pairwise distinct primes `p : Fin 4 → ℕ` and exponents `α : Fin 4 → ℕ` with `1 ≤ α i`,
the annihilating-ideal graph `annihilatingIdealGraph (ZMod n)` for `n = ∏ i, p i ^ α i` is
perfect if and only if `α i = 1` for all `i`. -/
theorem isPerfect_annihilatingIdealGraph_of_four_primes_iff {n : ℕ}
    (p α : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hα : ∀ i, 1 ≤ α i) (hn : n = ∏ i, p i ^ α i) :
    (annihilatingIdealGraph (ZMod n)).IsPerfect ↔ ∀ i, α i = 1 := by
  refine ⟨fun hperf i ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra hne
    have hgt : 1 < α i := by
      have hi := hα i
      omega
    exact not_isPerfect_annihilatingIdealGraph_of_four_primes_exists_gt_one
      p α hp hinj hα hn ⟨i, hgt⟩ hperf
  · have hprod : n = ∏ i, p i := by
      rw [hn]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [h1 i, pow_one]
    rw [hprod]
    exact isPerfect_annihilatingIdealGraph_prod_four_primes hp hinj

/-- For pairwise distinct primes `p₁, p₂, p₃, p₄` and exponents `α₁, α₂, α₃, α₄ ≥ 1`, the
annihilating-ideal graph `annihilatingIdealGraph (ZMod n)` for
`n = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄` is perfect if and only if
`α₁ = 1 ∧ α₂ = 1 ∧ α₃ = 1 ∧ α₄ = 1`. -/
theorem isPerfect_annihilatingIdealGraph_four_primes_iff
    {n p₁ p₂ p₃ p₄ α₁ α₂ α₃ α₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄)
    (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hα₃ : 1 ≤ α₃) (hα₄ : 1 ≤ α₄)
    (hn : n = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄) :
    (annihilatingIdealGraph (ZMod n)).IsPerfect ↔
      α₁ = 1 ∧ α₂ = 1 ∧ α₃ = 1 ∧ α₄ = 1 := by
  refine ⟨fun hperf ↦ ?_, ?_⟩
  · by_contra hne
    have hgt : 1 < α₁ ∨ 1 < α₂ ∨ 1 < α₃ ∨ 1 < α₄ := by omega
    exact not_isPerfect_annihilatingIdealGraph_four_primes_exists_gt_one
      h₁ h₂ h₃ h₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hα₁ hα₂ hα₃ hα₄ hn hgt hperf
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp only [pow_one] at hn
    rw [hn]
    exact isPerfect_annihilatingIdealGraph_four_primes h₁ h₂ h₃ h₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄

end FourPrimesIff

section MainTheorem

private lemma exists_fin_prime_pow_prod {n k : ℕ} (hn : n ≠ 0) (hk : n.primeFactors.card = k) :
    ∃ p α : Fin k → ℕ,
      (∀ i, (p i).Prime) ∧ Function.Injective p ∧ (∀ i, 1 ≤ α i) ∧ n = ∏ i, p i ^ α i := by
  let eqv : n.primeFactors ≃ Fin k := n.primeFactors.equivFin.trans (finCongr hk)
  let p : Fin k → ℕ := fun i ↦ (eqv.symm i).1
  let α : Fin k → ℕ := fun i ↦ n.factorization (p i)
  have hp : ∀ i, (p i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (eqv.symm i).2
  have hinj : Function.Injective p := Subtype.val_injective.comp eqv.symm.injective
  have hα : ∀ i, 1 ≤ α i := fun i ↦ by
    have hmem : p i ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact (eqv.symm i).2
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have hn_prod : n = ∏ i : Fin k, p i ^ α i := by
    have hfact : n.factorization.prod (fun q e ↦ q ^ e) = n := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at hfact
    calc
      n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := hfact.symm
      _ = ∏ q ∈ n.primeFactors.attach, q.1 ^ n.factorization q.1 := (Finset.prod_attach _ _).symm
      _ = ∏ q : n.primeFactors, q.1 ^ n.factorization q.1 := by rw [Finset.univ_eq_attach]
      _ = ∏ i : Fin k, p i ^ α i := (Fintype.prod_equiv eqv.symm _ _ fun _ ↦ rfl).symm
  exact ⟨p, α, hp, hinj, hα, hn_prod⟩

/-- For every `n ≥ 2`, the annihilating-ideal graph `annihilatingIdealGraph (ZMod n)` is perfect
if and only if `n` has the form `p₁ ^ α₁`, `p₁ ^ α₁ * p₂ ^ α₂`, `p₁ ^ α₁ * p₂ * p₃`, or
`p₁ * p₂ * p₃ * p₄` for pairwise distinct primes `pᵢ` and positive exponents `αᵢ ≥ 1`. -/
theorem isPerfect_annihilatingIdealGraph_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    (annihilatingIdealGraph (ZMod n)).IsPerfect ↔
      (∃ p₁ α₁ : ℕ, p₁.Prime ∧ 1 ≤ α₁ ∧ n = p₁ ^ α₁) ∨
      (∃ p₁ p₂ α₁ α₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
        1 ≤ α₁ ∧ 1 ≤ α₂ ∧ n = p₁ ^ α₁ * p₂ ^ α₂) ∨
      (∃ p₁ p₂ p₃ α₁ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ 1 ≤ α₁ ∧ n = p₁ ^ α₁ * p₂ * p₃) ∨
      (∃ p₁ p₂ p₃ p₄ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
        n = p₁ * p₂ * p₃ * p₄) := by
  constructor
  · intro hperf
    have hn0 : n ≠ 0 := by omega
    have hcard_pos : 0 < n.primeFactors.card :=
      Finset.card_pos.mpr
        ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩⟩
    have hcard_lt : n.primeFactors.card < 5 := by
      by_contra! hge
      exact not_isPerfect_annihilatingIdealGraph_of_five_le_card_primeFactors hn0 hge hperf
    have hcases :
        n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨
          n.primeFactors.card = 3 ∨ n.primeFactors.card = 4 := by
      omega
    rcases hcases with h1 | h2 | h3 | h4
    · obtain ⟨p, α, hp, _, hα, hn_prod⟩ := exists_fin_prime_pow_prod hn0 h1
      rw [Fin.prod_univ_one] at hn_prod
      exact Or.inl ⟨p 0, α 0, hp 0, hα 0, hn_prod⟩
    · obtain ⟨p, α, hp, hinj, hα, hn_prod⟩ := exists_fin_prime_pow_prod hn0 h2
      rw [Fin.prod_univ_two] at hn_prod
      exact Or.inr (Or.inl ⟨p 0, p 1, α 0, α 1, hp 0, hp 1, hinj.ne (by decide),
        hα 0, hα 1, hn_prod⟩)
    · obtain ⟨p, α, hp, hinj, hα, hn_prod⟩ := exists_fin_prime_pow_prod hn0 h3
      have hnot_two : ¬ ∃ i j : Fin 3, i ≠ j ∧ 1 < α i ∧ 1 < α j := fun hgt ↦
        not_isPerfect_annihilatingIdealGraph_of_three_primes_two_gt_one p α hp hinj hα hn_prod
          hgt hperf
      have h01 : ¬ (1 < α 0 ∧ 1 < α 1) := fun ⟨h0, h1⟩ ↦ hnot_two ⟨0, 1, by decide, h0, h1⟩
      have h02 : ¬ (1 < α 0 ∧ 1 < α 2) := fun ⟨h0, h2⟩ ↦ hnot_two ⟨0, 2, by decide, h0, h2⟩
      have h12 : ¬ (1 < α 1 ∧ 1 < α 2) := fun ⟨h1, h2⟩ ↦ hnot_two ⟨1, 2, by decide, h1, h2⟩
      have hα0 := hα 0
      have hα1 := hα 1
      have hα2 := hα 2
      have hsub : (α 1 = 1 ∧ α 2 = 1) ∨ (α 0 = 1 ∧ α 2 = 1) ∨ (α 0 = 1 ∧ α 1 = 1) := by omega
      rcases hsub with ⟨ha1, ha2⟩ | ⟨ha0, ha2⟩ | ⟨ha0, ha1⟩
      · rw [Fin.prod_univ_three, ha1, ha2, pow_one, pow_one] at hn_prod
        exact Or.inr (Or.inr (Or.inl ⟨p 0, p 1, p 2, α 0, hp 0, hp 1, hp 2,
          hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hα 0, hn_prod⟩))
      · rw [Fin.prod_univ_three, ha0, ha2, pow_one, pow_one,
          mul_comm (p 0) (p 1 ^ α 1)] at hn_prod
        exact Or.inr (Or.inr (Or.inl ⟨p 1, p 0, p 2, α 1, hp 1, hp 0, hp 2,
          hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hα 1, hn_prod⟩))
      · rw [Fin.prod_univ_three, ha0, ha1, pow_one, pow_one,
          mul_comm (p 0 * p 1) (p 2 ^ α 2), ← mul_assoc] at hn_prod
        exact Or.inr (Or.inr (Or.inl ⟨p 2, p 0, p 1, α 2, hp 2, hp 0, hp 1,
          hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hα 2, hn_prod⟩))
    · obtain ⟨p, α, hp, hinj, hα, hn_prod⟩ := exists_fin_prime_pow_prod hn0 h4
      have hα_one : ∀ i, α i = 1 :=
        (isPerfect_annihilatingIdealGraph_of_four_primes_iff p α hp hinj hα hn_prod).mp hperf
      have hn_four : n = p 0 * p 1 * p 2 * p 3 := by
        rw [hn_prod, Fin.prod_univ_four, hα_one 0, hα_one 1, hα_one 2, hα_one 3]
        simp only [pow_one]
      exact Or.inr (Or.inr (Or.inr ⟨p 0, p 1, p 2, p 3, hp 0, hp 1, hp 2, hp 3,
        hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
        hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hn_four⟩))
  · rintro (⟨p₁, α₁, hp₁, _, rfl⟩ |
        ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, h₁₂, _, _, rfl⟩ |
        ⟨p₁, p₂, p₃, α₁, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃, _, rfl⟩ |
        ⟨p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, rfl⟩)
    · exact isPerfect_annihilatingIdealGraph_prime_pow hp₁
    · exact isPerfect_annihilatingIdealGraph_two_primes hp₁ hp₂ h₁₂
    · exact isPerfect_annihilatingIdealGraph_three_primes_one_pow hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃
    · exact isPerfect_annihilatingIdealGraph_four_primes hp₁ hp₂ hp₃ hp₄
        h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄

/-- For every natural number `n : ℕ`, the annihilating-ideal graph
`annihilatingIdealGraph (ZMod n)` is perfect if and only if `n ≤ 1` or `n` has the form
`p₁ ^ α₁`, `p₁ ^ α₁ * p₂ ^ α₂`, `p₁ ^ α₁ * p₂ * p₃`, or `p₁ * p₂ * p₃ * p₄` for pairwise distinct
primes `pᵢ` and positive exponents `αᵢ ≥ 1`. -/
theorem isPerfect_annihilatingIdealGraph_zmod_iff_all (n : ℕ) :
    (annihilatingIdealGraph (ZMod n)).IsPerfect ↔
      n ≤ 1 ∨
      (∃ p₁ α₁ : ℕ, p₁.Prime ∧ 1 ≤ α₁ ∧ n = p₁ ^ α₁) ∨
      (∃ p₁ p₂ α₁ α₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
        1 ≤ α₁ ∧ 1 ≤ α₂ ∧ n = p₁ ^ α₁ * p₂ ^ α₂) ∨
      (∃ p₁ p₂ p₃ α₁ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ 1 ≤ α₁ ∧ n = p₁ ^ α₁ * p₂ * p₃) ∨
      (∃ p₁ p₂ p₃ p₄ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
        n = p₁ * p₂ * p₃ * p₄) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hle : n ≤ 1 := by omega
    have hperf : (annihilatingIdealGraph (ZMod n)).IsPerfect := by
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · exact annihilatingIdealGraph_isPerfect_zmod_zero
      · exact annihilatingIdealGraph_isPerfect_zmod_one
    exact ⟨fun _ ↦ Or.inl hle, fun _ ↦ hperf⟩
  · have hnot : ¬ n ≤ 1 := by omega
    rw [isPerfect_annihilatingIdealGraph_zmod_iff hn]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hle ↦ absurd hle hnot) id⟩

end MainTheorem

section ConcreteExamples

example : (annihilatingIdealGraph (ZMod 0)).IsPerfect :=
  (isPerfect_annihilatingIdealGraph_zmod_iff_all 0).mpr (Or.inl (by decide))

example : (annihilatingIdealGraph (ZMod 1)).IsPerfect :=
  (isPerfect_annihilatingIdealGraph_zmod_iff_all 1).mpr (Or.inl (by decide))

example : (annihilatingIdealGraph (ZMod 8)).IsPerfect :=
  (isPerfect_annihilatingIdealGraph_zmod_iff (n := 8) (by decide)).mpr
    (Or.inl ⟨2, 3, by decide, by decide, by decide⟩)

example : (annihilatingIdealGraph (ZMod 36)).IsPerfect :=
  (isPerfect_annihilatingIdealGraph_zmod_iff (n := 36) (by decide)).mpr
    (Or.inr (Or.inl ⟨2, 3, 2, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩))

example : (annihilatingIdealGraph (ZMod 120)).IsPerfect :=
  (isPerfect_annihilatingIdealGraph_zmod_iff (n := 120) (by decide)).mpr
    (Or.inr (Or.inr (Or.inl ⟨2, 3, 5, 3, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩)))

example : (annihilatingIdealGraph (ZMod 210)).IsPerfect :=
  (isPerfect_annihilatingIdealGraph_zmod_iff (n := 210) (by decide)).mpr
    (Or.inr (Or.inr (Or.inr ⟨2, 3, 5, 7, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)))

example : (annihilatingIdealGraph (ZMod 210)).IsPerfect :=
  (isPerfect_annihilatingIdealGraph_of_four_primes_iff (n := 210)
    ![2, 3, 5, 7] ![1, 1, 1, 1] (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

example : ¬ (annihilatingIdealGraph (ZMod 180)).IsPerfect :=
  not_isPerfect_annihilatingIdealGraph_three_primes_two_gt_one
    (n := 180) (p₁ := 2) (p₂ := 3) (p₃ := 5) (α₁ := 2) (α₂ := 2) (α₃ := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨by decide, by decide⟩)

example : ¬ (annihilatingIdealGraph (ZMod 420)).IsPerfect := by
  intro hperf
  have h1 := (isPerfect_annihilatingIdealGraph_four_primes_iff
    (n := 420) (p₁ := 2) (p₂ := 3) (p₃ := 5) (p₄ := 7)
    (α₁ := 2) (α₂ := 1) (α₃ := 1) (α₄ := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mp hperf
  omega

example : ¬ (annihilatingIdealGraph (ZMod 2310)).IsPerfect :=
  not_isPerfect_annihilatingIdealGraph_of_five_le_primes (k := 5) (by decide)
    ![2, 3, 5, 7, 11] ![1, 1, 1, 1, 1] (by decide) (by decide) (by decide) (by decide)

end ConcreteExamples

end Papers.arxiv_2108_12260
