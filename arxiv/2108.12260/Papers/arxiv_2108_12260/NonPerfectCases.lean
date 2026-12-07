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
import Papers.arxiv_2108_12260.CycleHelpers

/-!
# Non-Perfect Annihilating-Ideal Graphs of $\mathbb{Z}_n$

This module formalizes the non-perfect cases in the characterization of when the annihilating-ideal
graph $\mathbb{AG}(\mathbb{Z}_n)$ is perfect (`arXiv:2108.12260`), constructing explicit induced
$5$-cycles in `annihilatingDivisorGraph n` and concluding imperfection in Lean with standard
axioms via `not_isPerfect_of_five_cycle`:

1. **Five or more distinct prime factors**: if $n = \prod_{i=0}^{k-1} p_i^{\alpha_i}$ with
   $k \ge 5$, distinct primes $p_i$, and $\alpha_i \ge 1$ (equivalently, $n \ne 0$ and
   `5 ≤ n.primeFactors.card`), then $\mathbb{AG}(\mathbb{Z}_n)$ contains an induced $5$-cycle and
   is not perfect.
2. **Four distinct prime factors with a repeated prime factor**: if
   $n = p_1^{\alpha_1} p_2^{\alpha_2} p_3^{\alpha_3} p_4^{\alpha_4}$ with distinct primes,
   $\alpha_i \ge 1$, and at least one $\alpha_i > 1$, then $\mathbb{AG}(\mathbb{Z}_n)$ contains
   an induced $5$-cycle and is not perfect.
3. **Three distinct prime factors with at least two exponents exceeding `1`**: if
   $n = p_1^{\alpha_1} p_2^{\alpha_2} p_3^{\alpha_3}$ with distinct primes, $\alpha_i \ge 1$,
   and at least two $\alpha_i > 1$, then $\mathbb{AG}(\mathbb{Z}_n)$ contains an induced $5$-cycle
   and is not perfect.

## Main declarations

- `Papers.arxiv_2108_12260.not_isPerfect_annihilatingIdealGraph_of_five_le_primes`
- `Papers.arxiv_2108_12260.not_isPerfect_annihilatingIdealGraph_of_five_le_card_primeFactors`
- `Papers.arxiv_2108_12260.not_isPerfect_annihilatingIdealGraph_of_four_primes_exists_gt_one`
- `Papers.arxiv_2108_12260.not_isPerfect_annihilatingIdealGraph_four_primes_exists_gt_one`
- `Papers.arxiv_2108_12260.not_isPerfect_annihilatingIdealGraph_of_three_primes_two_gt_one`
- `Papers.arxiv_2108_12260.not_isPerfect_annihilatingIdealGraph_three_primes_two_gt_one`

## Source correspondence

All references are to `arXiv:2108.12260v1`:

- Lemma 2.1 (Section 2):
  `not_isPerfect_annihilatingIdealGraph_of_five_le_primes`,
  `not_isPerfect_annihilatingIdealGraph_of_five_le_card_primeFactors`.
- Lemma 2.2 ($\Rightarrow$ contrapositive, Section 2):
  `not_isPerfect_annihilatingIdealGraph_of_four_primes_exists_gt_one`,
  `not_isPerfect_annihilatingIdealGraph_four_primes_exists_gt_one`.
- Lemma 2.3 (Section 2):
  `not_isPerfect_annihilatingIdealGraph_of_three_primes_two_gt_one`,
  `not_isPerfect_annihilatingIdealGraph_three_primes_two_gt_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_12260

open SimpleGraph

section NonPerfectHelpers

private lemma divisorVertex_mem {k : ℕ} {p α e : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hle : ∀ i, e i ≤ α i) (hpos : ∃ i, 0 < e i) (hlt : ∃ i, e i < α i) :
    (∏ i, p i ^ e i) ∣ (∏ i, p i ^ α i) ∧
      1 < (∏ i, p i ^ e i) ∧
      (∏ i, p i ^ e i) < (∏ i, p i ^ α i) :=
  ⟨dvd_prod_prime_pow_of_le p hle,
    let ⟨_, hi⟩ := hpos; one_lt_prod_prime_pow_of_pos hp hi,
    let ⟨_, hi⟩ := hlt; prod_prime_pow_lt_of_le_of_lt hp hinj hle hi⟩

private lemma not_isPerfect_annihilatingIdealGraph_of_exponent_five_cycle
    {n k : ℕ} {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hn : n = ∏ i, p i ^ α i) (e : Fin 5 → Fin k → ℕ)
    (hle : ∀ r i, e r i ≤ α i) (hpos : ∀ r, ∃ i, 0 < e r i) (hlt : ∀ r, ∃ i, e r i < α i)
    (hne : ∀ r : Fin 5, ∃ i, e r i ≠ e (r + 1) i)
    (hadj : ∀ r : Fin 5, ∀ i, α i ≤ e r i + e (r + 1) i)
    (hnadj : ∀ r : Fin 5, ∃ i, e r i + e (r + 2) i < α i) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  subst hn
  rw [isPerfect_annihilatingIdealGraph_zmod_iff_divisorGraph]
  let v : Fin 5 → {m : ℕ // m ∣ (∏ i, p i ^ α i) ∧ 1 < m ∧ m < (∏ i, p i ^ α i)} :=
    fun r ↦ ⟨∏ i, p i ^ e r i, divisorVertex_mem hp hinj (hle r) (hpos r) (hlt r)⟩
  have hadj_step : ∀ r : Fin 5,
      (annihilatingDivisorGraph (∏ i, p i ^ α i)).Adj (v r) (v (r + 1)) := by
    intro r
    rw [annihilatingDivisorGraph_adj]
    refine ⟨fun heq ↦ ?_, (prod_prime_pow_dvd_mul_iff hp hinj α (e r) (e (r + 1))).mpr (hadj r)⟩
    obtain ⟨i, hi⟩ := hne r
    exact hi ((prod_prime_pow_eq_iff hp hinj (e r) (e (r + 1))).mp
      (congrArg Subtype.val heq) i)
  have hnadj_step : ∀ r : Fin 5,
      ¬ (annihilatingDivisorGraph (∏ i, p i ^ α i)).Adj (v r) (v (r + 2)) := by
    intro r h
    rw [annihilatingDivisorGraph_adj] at h
    obtain ⟨i, hi⟩ := hnadj r
    have hle_sum := (prod_prime_pow_dvd_mul_iff hp hinj α (e r) (e (r + 2))).mp h.2 i
    omega
  exact not_isPerfect_of_five_cycle (hadj_step 0) (hadj_step 1) (hadj_step 2) (hadj_step 3)
    (hadj_step 4) (hnadj_step 0) (fun h ↦ hnadj_step 3 h.symm) (hnadj_step 1)
    (fun h ↦ hnadj_step 4 h.symm) (hnadj_step 2)

end NonPerfectHelpers

/-! ### Lemma 2.1: Five or more distinct prime factors -/

section FiveOrMorePrimes

private def fiveCycleKeep (r : Fin 5) (m : ℕ) : Bool :=
  match r with
  | 0 => m != 2 && m != 4
  | 1 => m != 0 && m != 1
  | 2 => m != 3 && m != 4
  | 3 => m != 0 && m != 2
  | 4 => m != 1 && m != 3

private lemma fiveCycleKeep_ge_five (r : Fin 5) {m : ℕ} (hm : 5 ≤ m) :
    fiveCycleKeep r m = true := by
  fin_cases r <;> simp only [fiveCycleKeep, Bool.and_eq_true, bne_iff_ne, ne_eq] <;> omega

private lemma fiveCycleKeep_adj_pair :
    ∀ r m : Fin 5, fiveCycleKeep r m.1 = true ∨ fiveCycleKeep (r + 1) m.1 = true := by
  decide

private lemma fiveCycleKeep_exists_true :
    ∀ r : Fin 5, ∃ m : Fin 5, fiveCycleKeep r m.1 = true := by
  decide

private lemma fiveCycleKeep_exists_false :
    ∀ r : Fin 5, ∃ m : Fin 5, fiveCycleKeep r m.1 = false := by
  decide

private lemma fiveCycleKeep_exists_ne :
    ∀ r : Fin 5, ∃ m : Fin 5, fiveCycleKeep r m.1 ≠ fiveCycleKeep (r + 1) m.1 := by
  decide

private lemma fiveCycleKeep_exists_both_false :
    ∀ r : Fin 5, ∃ m : Fin 5, fiveCycleKeep r m.1 = false ∧ fiveCycleKeep (r + 2) m.1 = false := by
  decide

/-- If `n = ∏ i : Fin k, p i ^ α i` with `5 ≤ k`, distinct primes `p i`, and `1 ≤ α i`, then
`annihilatingIdealGraph (ZMod n)` is not perfect. -/
theorem not_isPerfect_annihilatingIdealGraph_of_five_le_primes {n k : ℕ} (hk : 5 ≤ k)
    (p α : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hα : ∀ i, 1 ≤ α i) (hn : n = ∏ i, p i ^ α i) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  let e : Fin 5 → Fin k → ℕ := fun r i ↦ if fiveCycleKeep r i.1 then α i else 0
  refine not_isPerfect_annihilatingIdealGraph_of_exponent_five_cycle hp hinj hn e ?_ ?_ ?_ ?_ ?_ ?_
  · intro r i
    dsimp [e]
    split_ifs <;> omega
  · intro r
    obtain ⟨m, hm⟩ := fiveCycleKeep_exists_true r
    refine ⟨⟨m.1, lt_of_lt_of_le m.2 hk⟩, ?_⟩
    simp only [e, hm, ↓reduceIte]
    exact hα _
  · intro r
    obtain ⟨m, hm⟩ := fiveCycleKeep_exists_false r
    refine ⟨⟨m.1, lt_of_lt_of_le m.2 hk⟩, ?_⟩
    simp only [e, hm, Bool.false_eq_true, ↓reduceIte]
    exact hα _
  · intro r
    obtain ⟨m, hm⟩ := fiveCycleKeep_exists_ne r
    refine ⟨⟨m.1, lt_of_lt_of_le m.2 hk⟩, ?_⟩
    have hpos := hα ⟨m.1, lt_of_lt_of_le m.2 hk⟩
    dsimp [e]
    rcases Bool.eq_false_or_eq_true (fiveCycleKeep r m.1) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (fiveCycleKeep (r + 1) m.1) with h2 | h2 <;>
      simp [h1, h2] at hm ⊢ <;> omega
  · intro r i
    by_cases hi : i.1 < 5
    · rcases fiveCycleKeep_adj_pair r ⟨i.1, hi⟩ with h1 | h2
      · simp only [e, h1, ↓reduceIte]
        exact Nat.le_add_right _ _
      · simp only [e, h2, ↓reduceIte]
        exact Nat.le_add_left _ _
    · have h1 : fiveCycleKeep r i.1 = true := fiveCycleKeep_ge_five r (by omega)
      simp only [e, h1, ↓reduceIte]
      exact Nat.le_add_right _ _
  · intro r
    obtain ⟨m, hm1, hm2⟩ := fiveCycleKeep_exists_both_false r
    refine ⟨⟨m.1, lt_of_lt_of_le m.2 hk⟩, ?_⟩
    simp only [e, hm1, hm2, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact hα _

/-- If `n ≠ 0` has at least `5` distinct prime factors, then `annihilatingIdealGraph (ZMod n)` is
not perfect. -/
theorem not_isPerfect_annihilatingIdealGraph_of_five_le_card_primeFactors {n : ℕ}
    (hn : n ≠ 0) (hcard : 5 ≤ n.primeFactors.card) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  let k := n.primeFactors.card
  let eqv : n.primeFactors ≃ Fin k := n.primeFactors.equivFin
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
  exact not_isPerfect_annihilatingIdealGraph_of_five_le_primes hcard p α hp hinj hα hn_prod

end FiveOrMorePrimes

/-! ### Lemma 2.2 ($\Rightarrow$ contrapositive): Four distinct prime factors -/

section FourPrimes

private lemma not_isPerfect_annihilatingIdealGraph_of_four_primes_zero_gt_one {n : ℕ}
    (p α : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hα : ∀ i, 1 ≤ α i) (hn : n = ∏ i, p i ^ α i) (h0 : 1 < α 0) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  let e : Fin 5 → Fin 4 → ℕ
    | 0 => fun | 0 => α 0 | 1 => 0 | 2 => 0 | 3 => α 3
    | 1 => fun | 0 => 0 | 1 => α 1 | 2 => α 2 | 3 => α 3
    | 2 => fun | 0 => α 0 | 1 => α 1 | 2 => 0 | 3 => 0
    | 3 => fun | 0 => 1 | 1 => 0 | 2 => α 2 | 3 => α 3
    | 4 => fun | 0 => α 0 - 1 | 1 => α 1 | 2 => α 2 | 3 => 0
  refine not_isPerfect_annihilatingIdealGraph_of_exponent_five_cycle hp hinj hn e ?_ ?_ ?_ ?_ ?_ ?_
  · intro r i
    have h0' := hα 0
    have h1' := hα 1
    have h2' := hα 2
    have h3' := hα 3
    fin_cases r <;> fin_cases i <;> dsimp [e] <;> omega
  · intro r
    have h0' := hα 0
    have h1' := hα 1
    have h2' := hα 2
    have h3' := hα 3
    fin_cases r
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
  · intro r
    have h0' := hα 0
    have h1' := hα 1
    have h2' := hα 2
    have h3' := hα 3
    fin_cases r
    · exact ⟨1, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨2, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨3, by dsimp [e]; omega⟩
  · intro r
    have h0' := hα 0
    have h1' := hα 1
    fin_cases r
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
  · intro r i
    have h0' := hα 0
    have h1' := hα 1
    have h2' := hα 2
    have h3' := hα 3
    fin_cases r <;> fin_cases i <;> dsimp [e] <;> omega
  · intro r
    have h0' := hα 0
    have h1' := hα 1
    have h2' := hα 2
    have h3' := hα 3
    fin_cases r
    · exact ⟨2, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨3, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩

/-- If `n = ∏ i : Fin 4, p i ^ α i` with distinct primes `p i`, `1 ≤ α i`, and `1 < α i` for
some `i`, then `annihilatingIdealGraph (ZMod n)` is not perfect. -/
theorem not_isPerfect_annihilatingIdealGraph_of_four_primes_exists_gt_one {n : ℕ}
    (p α : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hα : ∀ i, 1 ≤ α i) (hn : n = ∏ i, p i ^ α i) (hgt : ∃ i, 1 < α i) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  obtain ⟨i, hi⟩ := hgt
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 i
  have hn' : n = ∏ j : Fin 4, p (σ j) ^ α (σ j) := by
    rw [hn, ← Equiv.prod_comp σ (fun j ↦ p j ^ α j)]
  exact not_isPerfect_annihilatingIdealGraph_of_four_primes_zero_gt_one (p ∘ σ) (α ∘ σ)
    (fun j ↦ hp (σ j)) (hinj.comp σ.injective) (fun j ↦ hα (σ j)) hn'
    (by simpa [σ] using hi)

/-- Explicit four-prime version: if `n = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄` for pairwise
distinct primes `p₁, p₂, p₃, p₄` with `1 ≤ αᵢ` and at least one `αᵢ > 1`, then
`annihilatingIdealGraph (ZMod n)` is not perfect. -/
theorem not_isPerfect_annihilatingIdealGraph_four_primes_exists_gt_one
    {n p₁ p₂ p₃ p₄ α₁ α₂ α₃ α₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄)
    (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hα₃ : 1 ≤ α₃) (hα₄ : 1 ≤ α₄)
    (hn : n = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄)
    (hgt : 1 < α₁ ∨ 1 < α₂ ∨ 1 < α₃ ∨ 1 < α₄) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  let p : Fin 4 → ℕ | 0 => p₁ | 1 => p₂ | 2 => p₃ | 3 => p₄
  let α : Fin 4 → ℕ | 0 => α₁ | 1 => α₂ | 2 => α₃ | 3 => α₄
  have hp : ∀ i, (p i).Prime := fun i ↦ by fin_cases i <;> assumption
  have hinj : Function.Injective p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hα : ∀ i, 1 ≤ α i := fun i ↦ by fin_cases i <;> assumption
  have hn' : n = ∏ i, p i ^ α i := by
    rw [hn, Fin.prod_univ_four]
  have hgt' : ∃ i, 1 < α i := by
    rcases hgt with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  exact not_isPerfect_annihilatingIdealGraph_of_four_primes_exists_gt_one p α hp hinj hα hn' hgt'

end FourPrimes

/-! ### Lemma 2.3: Three distinct prime factors with two exponents exceeding `1` -/

section ThreePrimes

private lemma not_isPerfect_annihilatingIdealGraph_of_three_primes_zero_one_gt_one {n : ℕ}
    (p α : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hα : ∀ i, 1 ≤ α i) (hn : n = ∏ i, p i ^ α i) (h0 : 1 < α 0) (h1 : 1 < α 1) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  let e : Fin 5 → Fin 3 → ℕ
    | 0 => fun | 0 => 0 | 1 => α 1 | 2 => α 2
    | 1 => fun | 0 => α 0 | 1 => 1 | 2 => 0
    | 2 => fun | 0 => 1 | 1 => α 1 - 1 | 2 => α 2
    | 3 => fun | 0 => α 0 - 1 | 1 => α 1 | 2 => 0
    | 4 => fun | 0 => α 0 | 1 => 0 | 2 => α 2
  refine not_isPerfect_annihilatingIdealGraph_of_exponent_five_cycle hp hinj hn e ?_ ?_ ?_ ?_ ?_ ?_
  · intro r i
    have h0' := hα 0
    have h1' := hα 1
    have h2' := hα 2
    fin_cases r <;> fin_cases i <;> dsimp [e] <;> omega
  · intro r
    have h0' := hα 0
    have h1' := hα 1
    fin_cases r
    · exact ⟨1, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
  · intro r
    have h0' := hα 0
    have h1' := hα 1
    fin_cases r
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
  · intro r
    have h0' := hα 0
    have h1' := hα 1
    have h2' := hα 2
    fin_cases r
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨2, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
  · intro r i
    have h0' := hα 0
    have h1' := hα 1
    have h2' := hα 2
    fin_cases r <;> fin_cases i <;> dsimp [e] <;> omega
  · intro r
    have h2' := hα 2
    fin_cases r
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨2, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩
    · exact ⟨0, by dsimp [e]; omega⟩
    · exact ⟨1, by dsimp [e]; omega⟩

/-- If `n = ∏ i : Fin 3, p i ^ α i` with distinct primes `p i`, `1 ≤ α i`, and `1 < α i ∧ 1 < α j`
for some distinct `i ≠ j`, then `annihilatingIdealGraph (ZMod n)` is not perfect. -/
theorem not_isPerfect_annihilatingIdealGraph_of_three_primes_two_gt_one {n : ℕ}
    (p α : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hα : ∀ i, 1 ≤ α i) (hn : n = ∏ i, p i ^ α i)
    (hgt : ∃ i j, i ≠ j ∧ 1 < α i ∧ 1 < α j) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  obtain ⟨i, j, hij, hi, hj⟩ := hgt
  let σ₁ : Fin 3 ≃ Fin 3 := Equiv.swap 0 i
  let j' : Fin 3 := σ₁.symm j
  have hj'0 : j' ≠ 0 := fun h ↦ hij (by
    have := congrArg σ₁ h
    simpa [j', σ₁] using this.symm)
  let σ₂ : Fin 3 ≃ Fin 3 := Equiv.swap 1 j'
  let σ : Fin 3 ≃ Fin 3 := σ₂.trans σ₁
  have hσ0 : σ 0 = i := by
    change σ₁ (σ₂ 0) = i
    have hswap0 : σ₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj'0.symm
    rw [hswap0]
    exact Equiv.swap_apply_left 0 i
  have hσ1 : σ 1 = j := by
    change σ₁ (σ₂ 1) = j
    rw [show σ₂ 1 = j' from Equiv.swap_apply_left 1 j']
    exact σ₁.apply_symm_apply j
  have hn' : n = ∏ k : Fin 3, p (σ k) ^ α (σ k) := by
    rw [hn, ← Equiv.prod_comp σ (fun k ↦ p k ^ α k)]
  exact not_isPerfect_annihilatingIdealGraph_of_three_primes_zero_one_gt_one (p ∘ σ) (α ∘ σ)
    (fun k ↦ hp (σ k)) (hinj.comp σ.injective) (fun k ↦ hα (σ k)) hn'
    (by simpa [hσ0] using hi) (by simpa [hσ1] using hj)

/-- Explicit three-prime version: if `n = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃` for pairwise distinct
primes `p₁, p₂, p₃` with `1 ≤ αᵢ` and at least two exponents strictly greater than `1`, then
`annihilatingIdealGraph (ZMod n)` is not perfect. -/
theorem not_isPerfect_annihilatingIdealGraph_three_primes_two_gt_one
    {n p₁ p₂ p₃ α₁ α₂ α₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hα₃ : 1 ≤ α₃)
    (hn : n = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃)
    (hgt : (1 < α₁ ∧ 1 < α₂) ∨ (1 < α₁ ∧ 1 < α₃) ∨ (1 < α₂ ∧ 1 < α₃)) :
    ¬ (annihilatingIdealGraph (ZMod n)).IsPerfect := by
  let p : Fin 3 → ℕ | 0 => p₁ | 1 => p₂ | 2 => p₃
  let α : Fin 3 → ℕ | 0 => α₁ | 1 => α₂ | 2 => α₃
  have hp : ∀ i, (p i).Prime := fun i ↦ by fin_cases i <;> assumption
  have hinj : Function.Injective p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hα : ∀ i, 1 ≤ α i := fun i ↦ by fin_cases i <;> assumption
  have hn' : n = ∏ i, p i ^ α i := by
    rw [hn, Fin.prod_univ_three]
  have hgt' : ∃ i j, i ≠ j ∧ 1 < α i ∧ 1 < α j := by
    rcases hgt with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact ⟨0, 1, by decide, h1, h2⟩
    · exact ⟨0, 2, by decide, h1, h3⟩
    · exact ⟨1, 2, by decide, h2, h3⟩
  exact not_isPerfect_annihilatingIdealGraph_of_three_primes_two_gt_one p α hp hinj hα hn' hgt'

end ThreePrimes

/-! ### Concrete non-vacuous examples -/

section ConcreteExamples

example : ¬ (annihilatingIdealGraph (ZMod 2310)).IsPerfect :=
  not_isPerfect_annihilatingIdealGraph_of_five_le_card_primeFactors (by decide) (by
    have hcard : (2310 : ℕ).primeFactors.card = 5 := by
      have hp : ∀ i : Fin 5, ((![2, 3, 5, 7, 11] : Fin 5 → ℕ) i).Prime := by decide
      have hinj : Function.Injective (![2, 3, 5, 7, 11] : Fin 5 → ℕ) := by decide
      have hα : ∀ i : Fin 5, 1 ≤ (1 : Fin 5 → ℕ) i := fun _ ↦ le_rfl
      have h2310 : (2310 : ℕ) = ∏ i : Fin 5, (![2, 3, 5, 7, 11] : Fin 5 → ℕ) i ^ (1 : ℕ) := by
        decide
      rw [h2310]
      exact card_primeFactors_prod_prime_pow hp hinj hα
    omega)

example : ¬ (annihilatingIdealGraph (ZMod 420)).IsPerfect :=
  not_isPerfect_annihilatingIdealGraph_four_primes_exists_gt_one
    (n := 420) (p₁ := 2) (p₂ := 3) (p₃ := 5) (p₄ := 7) (α₁ := 2) (α₂ := 1) (α₃ := 1) (α₄ := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inl (by decide))

example : ¬ (annihilatingIdealGraph (ZMod 180)).IsPerfect :=
  not_isPerfect_annihilatingIdealGraph_three_primes_two_gt_one
    (n := 180) (p₁ := 2) (p₂ := 3) (p₃ := 5) (α₁ := 2) (α₂ := 2) (α₃ := 1)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (Or.inl ⟨by decide, by decide⟩)

end ConcreteExamples

end Papers.arxiv_2108_12260
