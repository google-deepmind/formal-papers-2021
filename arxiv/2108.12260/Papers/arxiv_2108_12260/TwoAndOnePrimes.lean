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

import Papers.arxiv_2108_12260.CycleHelpers

/-!
# Annihilating-Ideal Graphs for Prime Powers and Products of Two Prime Powers

This module proves that the annihilating-ideal graph `annihilatingIdealGraph (ZMod n)` contains no
odd holes and no odd antiholes—and is therefore perfect—whenever `n = p ^ α` for a prime `p` or
`n = p ^ α * q ^ β` for distinct primes `p` and `q`, isolated inside
`namespace Papers.arxiv_2108_12260`:

1. **Prime-power case (`n = p ^ α`)**:
   - Under standard Lean axioms, neither `annihilatingIdealGraph (ZMod (p ^ α))` nor its
     complement contains an odd hole, via summing consecutive adjacency and distance-two
     non-adjacency exponent inequalities over `Fin t`.
   - Hence `annihilatingIdealGraph (ZMod (p ^ α))` is perfect.
2. **Two-prime-power case (`n = p ^ α * q ^ β`)**:
   - Under standard Lean axioms, neither `annihilatingIdealGraph (ZMod (p ^ α * q ^ β))` nor
     its complement contains an induced odd cycle of length strictly greater than `3` (and hence
     neither contains an odd hole), reducing `α = 0` or `β = 0` to the prime-power case and
     analyzing the exponent pairs `(a i, b i)` along the cycle otherwise.
   - Hence `annihilatingIdealGraph (ZMod (p ^ α * q ^ β))` is perfect.

## Main declarations

- `Papers.arxiv_2108_12260.not_hasOddHole_annihilatingIdealGraph_prime_pow`
- `Papers.arxiv_2108_12260.not_hasOddHole_compl_annihilatingIdealGraph_prime_pow`
- `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_prime_pow`
- `Papers.arxiv_2108_12260.isEmpty_cycleGraph_annihilatingIdealGraph_two_primes`
- `Papers.arxiv_2108_12260.not_hasOddHole_annihilatingIdealGraph_two_primes`
- `Papers.arxiv_2108_12260.isEmpty_cycleGraph_compl_annihilatingIdealGraph_two_primes`
- `Papers.arxiv_2108_12260.not_hasOddHole_compl_annihilatingIdealGraph_two_primes`
- `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_two_primes`

## Source correspondence

All references are to `arXiv:2108.12260v1`:

- Lemma 2.8 (Section 2, $n = p^\alpha$):
  `not_hasOddHole_annihilatingIdealGraph_prime_pow`,
  `not_hasOddHole_compl_annihilatingIdealGraph_prime_pow`,
  `isPerfect_annihilatingIdealGraph_prime_pow`.
- Lemma 2.6 (Section 2):
  `isEmpty_cycleGraph_annihilatingIdealGraph_two_primes`,
  `not_hasOddHole_annihilatingIdealGraph_two_primes`.
- Lemma 2.7 (Section 2):
  `isEmpty_cycleGraph_compl_annihilatingIdealGraph_two_primes`,
  `not_hasOddHole_compl_annihilatingIdealGraph_two_primes`.
- Perfection corollary (Section 2):
  `isPerfect_annihilatingIdealGraph_two_primes`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_12260

open SimpleGraph
open PaperLib.SimpleGraph (HasOddHole IsBerge)

/-! ### Prime-power case (`n = p ^ α`) -/

section PrimePow

private lemma sum_shift_fin {t : ℕ} [NeZero t] (k : Fin t → ℕ) (s : Fin t) :
    ∑ i : Fin t, k (i + s) = ∑ i : Fin t, k i :=
  Equiv.sum_comp (Equiv.addRight s) k

private lemma prime_pow_sum_contradiction {t α : ℕ} [NeZero t] (s₁ s₂ : Fin t)
    {k : Fin t → ℕ}
    (hle : ∀ i : Fin t, α ≤ k i + k (i + s₁))
    (hlt : ∀ i : Fin t, k i + k (i + s₂) < α) : False := by
  have h1 : t * α ≤ 2 * ∑ i : Fin t, k i := by
    calc
      t * α = ∑ _i : Fin t, α := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin t, (k i + k (i + s₁)) := Finset.sum_le_sum fun i _ ↦ hle i
      _ = ∑ i : Fin t, k i + ∑ i : Fin t, k (i + s₁) := Finset.sum_add_distrib
      _ = 2 * ∑ i : Fin t, k i := by rw [sum_shift_fin k s₁, two_mul]
  have h2 : 2 * ∑ i : Fin t, k i < t * α := by
    calc
      2 * ∑ i : Fin t, k i = ∑ i : Fin t, k i + ∑ i : Fin t, k (i + s₂) := by
        rw [sum_shift_fin k s₂, two_mul]
      _ = ∑ i : Fin t, (k i + k (i + s₂)) := Finset.sum_add_distrib.symm
      _ < ∑ _i : Fin t, α :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
      _ = t * α := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private lemma isEmpty_cycleGraph_divisorGraph_prime_pow {p α : ℕ} (hp : p.Prime) :
    ∀ {t : ℕ}, Odd t → 3 < t →
      IsEmpty (cycleGraph t ↪g annihilatingDivisorGraph (p ^ α)) := by
  intro t hodd ht3
  refine ⟨fun f ↦ ?_⟩
  have ht5 : 5 ≤ t := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have : NeZero t := ⟨by omega⟩
  have hexp : ∀ i : Fin t, ∃ k : ℕ, (f i).1 = p ^ k := fun i ↦ by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (f i).2.1
    exact ⟨k, hk⟩
  let k : Fin t → ℕ := fun i ↦ (hexp i).choose
  have hk_eq : ∀ i : Fin t, (f i).1 = p ^ k i := fun i ↦ (hexp i).choose_spec
  refine prime_pow_sum_contradiction (t := t) (α := α) 1 2 (k := k) (fun i ↦ ?_) (fun i ↦ ?_)
  · have hadj := (cycleGraph_adj_add_one f (by omega) i).2
    rw [hk_eq i, hk_eq (i + 1), ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hadj
    exact hadj
  · have hnadj := cycleGraph_not_adj_add_two f ht5 i
    have hne : f i ≠ f (i + 2) := by
      open scoped Fin.NatCast in
      simpa using cycleGraph_ne_add_nat f (k := 2) (by omega) (by omega) i
    rw [annihilatingDivisorGraph_adj, not_and] at hnadj
    have hndvd := hnadj hne
    rw [hk_eq i, hk_eq (i + 2), ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hndvd
    omega

private lemma isEmpty_cycleGraph_compl_divisorGraph_prime_pow {p α : ℕ} (hp : p.Prime) :
    ∀ {t : ℕ}, Odd t → 3 < t →
      IsEmpty (cycleGraph t ↪g (annihilatingDivisorGraph (p ^ α))ᶜ) := by
  intro t hodd ht3
  refine ⟨fun f ↦ ?_⟩
  have ht5 : 5 ≤ t := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have : NeZero t := ⟨by omega⟩
  have hexp : ∀ i : Fin t, ∃ k : ℕ, (f i).1 = p ^ k := fun i ↦ by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (f i).2.1
    exact ⟨k, hk⟩
  let k : Fin t → ℕ := fun i ↦ (hexp i).choose
  have hk_eq : ∀ i : Fin t, (f i).1 = p ^ k i := fun i ↦ (hexp i).choose_spec
  refine prime_pow_sum_contradiction (t := t) (α := α) 2 1 (k := k) (fun i ↦ ?_) (fun i ↦ ?_)
  · have hadj := (compl_cycleGraph_adj_add_two f ht5 i).2
    rw [hk_eq i, hk_eq (i + 2), ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hadj
    exact hadj
  · have hnadj := compl_cycleGraph_not_adj_add_one f (by omega) i
    have hne : f i ≠ f (i + 1) := by
      open scoped Fin.NatCast in
      simpa using cycleGraph_ne_add_nat f (k := 1) (by omega) (by omega) i
    rw [annihilatingDivisorGraph_adj, not_and] at hnadj
    have hndvd := hnadj hne
    rw [hk_eq i, hk_eq (i + 1), ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hndvd
    omega

private lemma isEmpty_cycleGraph_annihilatingIdealGraph_prime_pow {p α : ℕ} (hp : p.Prime) :
    ∀ {t : ℕ}, Odd t → 3 < t →
      IsEmpty (cycleGraph t ↪g annihilatingIdealGraph (ZMod (p ^ α))) := by
  intro t hodd ht
  exact ⟨fun f ↦ (isEmpty_cycleGraph_divisorGraph_prime_pow hp hodd ht).false
    ((annihilatingIdealGraphIso (p ^ α)).toEmbedding.comp f)⟩

private lemma isEmpty_cycleGraph_compl_annihilatingIdealGraph_prime_pow {p α : ℕ}
    (hp : p.Prime) :
    ∀ {t : ℕ}, Odd t → 3 < t →
      IsEmpty (cycleGraph t ↪g (annihilatingIdealGraph (ZMod (p ^ α)))ᶜ) := by
  intro t hodd ht
  exact ⟨fun f ↦ (isEmpty_cycleGraph_compl_divisorGraph_prime_pow hp hodd ht).false
    ((annihilatingIdealGraphIso (p ^ α)).compl.toEmbedding.comp f)⟩

/-- For any prime `p` and exponent `α`, the annihilating-ideal graph
`annihilatingIdealGraph (ZMod (p ^ α))` contains no odd hole (proved in Lean with standard
axioms). -/
theorem not_hasOddHole_annihilatingIdealGraph_prime_pow {p α : ℕ} (hp : p.Prime) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (p ^ α))) :=
  not_hasOddHole_of_three_lt fun _ hodd ht ↦
    isEmpty_cycleGraph_annihilatingIdealGraph_prime_pow hp hodd ht

/-- For any prime `p` and exponent `α`, the complement of `annihilatingIdealGraph (ZMod (p ^ α))`
contains no odd hole (proved under standard Lean axioms). -/
theorem not_hasOddHole_compl_annihilatingIdealGraph_prime_pow {p α : ℕ} (hp : p.Prime) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (p ^ α)))ᶜ :=
  not_hasOddHole_of_three_lt fun _ hodd ht ↦
    isEmpty_cycleGraph_compl_annihilatingIdealGraph_prime_pow hp hodd ht

/-- For any prime `p` and exponent `α`, the annihilating-ideal graph
`annihilatingIdealGraph (ZMod (p ^ α))` is perfect. -/
theorem isPerfect_annihilatingIdealGraph_prime_pow {p α : ℕ} (hp : p.Prime) :
    (annihilatingIdealGraph (ZMod (p ^ α))).IsPerfect :=
  IsBerge.isPerfect
    ⟨not_hasOddHole_annihilatingIdealGraph_prime_pow hp,
     not_hasOddHole_compl_annihilatingIdealGraph_prime_pow hp⟩

end PrimePow

/-! ### Cycle-exponent helpers for two prime powers (`n = p ^ α * q ^ β`) -/

section CycleHelpersTwoPrimes

open scoped Fin.NatCast

private lemma cycleGraph_ne_zero_nat {t : ℕ} [NeZero t] (k : ℕ) (hk1 : 1 ≤ k)
    (hkt : k + 1 ≤ t) : (0 : Fin t) ≠ (k : Fin t) := by
  have h := cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t) hk1 hkt 0
  change (0 : Fin t) ≠ 0 + (k : Fin t) at h
  rwa [zero_add] at h

private lemma cycleGraph_not_adj_zero_nat {t : ℕ} [NeZero t] (k : ℕ) (hk2 : 2 ≤ k)
    (hkt : k + 2 ≤ t) : ¬ (cycleGraph t).Adj (0 : Fin t) (k : Fin t) := by
  have h := cycleGraph_not_adj_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t) hk2 hkt 0
  change ¬ (cycleGraph t).Adj (0 : Fin t) (0 + (k : Fin t)) at h
  rwa [zero_add] at h

private lemma cycleGraph_ne_zero_two {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    (0 : Fin t) ≠ 2 := by
  have h := cycleGraph_ne_zero_nat (t := t) 2 (by omega) (by omega)
  rwa [Nat.cast_ofNat] at h

private lemma cycleGraph_ne_zero_three {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    (0 : Fin t) ≠ 3 := by
  have h := cycleGraph_ne_zero_nat (t := t) 3 (by omega) (by omega)
  rwa [Nat.cast_ofNat] at h

private lemma cycleGraph_ne_one_three {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    (1 : Fin t) ≠ 3 := by
  have h := cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
    (k := 2) (by omega) (by omega) 1
  change (1 : Fin t) ≠ 1 + ((2 : ℕ) : Fin t) at h
  rw [Nat.cast_ofNat, show (1 : Fin t) + 2 = 3 by open scoped Fin.CommRing in ring] at h
  exact h

private lemma cycleGraph_ne_one_four {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    (1 : Fin t) ≠ 4 := by
  have h := cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
    (k := 3) (by omega) (by omega) 1
  change (1 : Fin t) ≠ 1 + ((3 : ℕ) : Fin t) at h
  rw [Nat.cast_ofNat, show (1 : Fin t) + 3 = 4 by open scoped Fin.CommRing in ring] at h
  exact h

private lemma cycleGraph_ne_two_four {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    (2 : Fin t) ≠ 4 := by
  have h := cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
    (k := 2) (by omega) (by omega) 2
  change (2 : Fin t) ≠ 2 + ((2 : ℕ) : Fin t) at h
  rw [Nat.cast_ofNat, show (2 : Fin t) + 2 = 4 by open scoped Fin.CommRing in ring] at h
  exact h

private lemma cycleGraph_ne_zero_neg_two {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    (0 : Fin t) ≠ (-2 : Fin t) := by
  have h := cycleGraph_ne_sub_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
    (k := 2) (by omega) (by omega) 0
  change (0 : Fin t) ≠ 0 - ((2 : ℕ) : Fin t) at h
  rwa [Nat.cast_ofNat, zero_sub] at h

private lemma cycleGraph_ne_one_neg_one {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    (1 : Fin t) ≠ (-1 : Fin t) := by
  have h := cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
    (k := 2) (by omega) (by omega) (-1)
  change (-1 : Fin t) ≠ -1 + ((2 : ℕ) : Fin t) at h
  rw [Nat.cast_ofNat, show (-1 : Fin t) + 2 = 1 by open scoped Fin.CommRing in ring] at h
  exact h.symm

private lemma cycleGraph_ne_two_neg_one {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    (2 : Fin t) ≠ (-1 : Fin t) := by
  have h := cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
    (k := 3) (by omega) (by omega) (-1)
  change (-1 : Fin t) ≠ -1 + ((3 : ℕ) : Fin t) at h
  rw [Nat.cast_ofNat, show (-1 : Fin t) + 3 = 2 by open scoped Fin.CommRing in ring] at h
  exact h.symm

private lemma cycleGraph_ne_three_neg_one {t : ℕ} [NeZero t] (ht : 7 ≤ t) :
    (3 : Fin t) ≠ (-1 : Fin t) := by
  have h := cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
    (k := 4) (by omega) (by omega) (-1)
  change (-1 : Fin t) ≠ -1 + ((4 : ℕ) : Fin t) at h
  rw [Nat.cast_ofNat, show (-1 : Fin t) + 4 = 3 by open scoped Fin.CommRing in ring] at h
  exact h.symm

private lemma cycleGraph_ne_four_neg_one {t : ℕ} [NeZero t] (ht : 7 ≤ t) :
    (4 : Fin t) ≠ (-1 : Fin t) := by
  have h := cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
    (k := 5) (by omega) (by omega) (-1)
  change (-1 : Fin t) ≠ -1 + ((5 : ℕ) : Fin t) at h
  rw [Nat.cast_ofNat, show (-1 : Fin t) + 5 = 4 by open scoped Fin.CommRing in ring] at h
  exact h.symm

private lemma natCast_sub_three_eq_neg_three {t : ℕ} [NeZero t] (ht : 5 ≤ t) :
    ((t - 3 : ℕ) : Fin t) = -3 := by
  refine eq_neg_of_add_eq_zero_left ?_
  have h3 : (3 : Fin t) = ((3 : ℕ) : Fin t) := (Nat.cast_ofNat).symm
  rw [h3, ← Nat.cast_add, show t - 3 + 3 = t by omega, Fin.natCast_eq_zero]

end CycleHelpersTwoPrimes

/-! ### Odd-cycle exclusion for `n = p ^ α * q ^ β` (direct graph) -/

section TwoPrimesDirect

open scoped Fin.NatCast

private lemma direct_claim1 {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, α ≤ a i + a (i + 1) ∧ β ≤ b i + b (i + 1))
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      a i + a j < α ∨ b i + b j < β)
    (i : Fin t) : α < 2 * a i ∨ β < 2 * b i := by
  by_contra! hle
  obtain ⟨ha_le, hb_le⟩ := hle
  have h1 := hadj i
  have h2 := hadj (i - 1)
  rw [sub_add_cancel] at h2
  have hne : i + 1 ≠ i - 1 := by
    have hne' : i - 1 ≠ i - 1 + 2 := by
      simpa using cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
        (k := 2) (by omega) (by omega) (i - 1)
    rw [show i - 1 + (2 : Fin t) = i + 1 by open scoped Fin.CommRing in ring] at hne'
    exact hne'.symm
  have hna := hnadj (i + 1) (i - 1) hne
    (cycleGraph_not_adj_add_one_sub_one (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht i)
  omega

private lemma direct_claim2_wlog {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) (hodd : Odd t)
    {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, α ≤ a i + a (i + 1) ∧ β ≤ b i + b (i + 1))
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      a i + a j < α ∨ b i + b j < β)
    (ha0 : α ≤ 2 * a 0) (hb0 : β ≤ 2 * b 0) (ha2 : 2 * a 2 < α) : False := by
  have hc1 := fun i ↦ direct_claim1 ht hadj hnadj i
  have hb2 : β < 2 * b 2 := (hc1 2).resolve_left (by omega)
  have h12 := hadj 1
  rw [show (1 : Fin t) + 1 = 2 by open scoped Fin.CommRing in ring] at h12
  have ha1 : α < 2 * a 1 := by omega
  have h23 := hadj 2
  rw [show (2 : Fin t) + 1 = 3 by open scoped Fin.CommRing in ring] at h23
  have ha3 : α < 2 * a 3 := by omega
  have h03 : a 0 + a 3 < α ∨ b 0 + b 3 < β :=
    hnadj 0 3 (cycleGraph_ne_zero_three ht)
      (cycleGraph_not_adj_zero_three (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  have hb03 : b 0 + b 3 < β := h03.resolve_left (by omega)
  have hb3 : 2 * b 3 < β := by omega
  have h34 := hadj 3
  rw [show (3 : Fin t) + 1 = 4 by open scoped Fin.CommRing in ring] at h34
  have hb4 : β < 2 * b 4 := by omega
  have hind : ∀ m : ℕ, 2 * m + 2 ≤ t - 3 →
      2 * a ((2 * m + 2 : ℕ) : Fin t) < α ∧ β < 2 * b ((2 * m + 2 : ℕ) : Fin t) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using ⟨ha2, hb2⟩
    | succ m ih =>
      intro hm
      obtain ⟨hak, hbk⟩ := ih (by omega)
      let k : ℕ := 2 * m + 2
      change 2 * a (k : Fin t) < α at hak
      change β < 2 * b (k : Fin t) at hbk
      have hk_bound : k + 4 ≤ t := by omega
      have hkk1 := hadj (k : Fin t)
      rw [← Nat.cast_succ, Nat.succ_eq_add_one] at hkk1
      have hak1 : α < 2 * a ((k + 1 : ℕ) : Fin t) := by omega
      have h0k1 := hnadj 0 ((k + 1 : ℕ) : Fin t)
        (cycleGraph_ne_zero_nat (k + 1) (by omega) (by omega))
        (cycleGraph_not_adj_zero_nat (k + 1) (by omega) (by omega))
      have hbk1 : 2 * b ((k + 1 : ℕ) : Fin t) < β := by
        have := h0k1.resolve_left (by omega)
        omega
      have hk1k2 := hadj ((k + 1 : ℕ) : Fin t)
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, show k + 1 + 1 = k + 2 by omega] at hk1k2
      have hbk2 : β < 2 * b ((k + 2 : ℕ) : Fin t) := by omega
      have h0k2 := hnadj 0 ((k + 2 : ℕ) : Fin t)
        (cycleGraph_ne_zero_nat (k + 2) (by omega) (by omega))
        (cycleGraph_not_adj_zero_nat (k + 2) (by omega) (by omega))
      have hak2 : 2 * a ((k + 2 : ℕ) : Fin t) < α := by
        have := h0k2.resolve_right (by omega)
        omega
      have hstep : 2 * (m + 1) + 2 = k + 2 := by omega
      rw [hstep]
      exact ⟨hak2, hbk2⟩
  have htm3_eq : 2 * ((t - 5) / 2) + 2 = t - 3 := by
    obtain ⟨s, rfl⟩ := hodd
    omega
  have htm3 := hind ((t - 5) / 2) (by omega)
  rw [htm3_eq, natCast_sub_three_eq_neg_three ht] at htm3
  obtain ⟨ham3, _⟩ := htm3
  have hm3m2 := hadj (-3 : Fin t)
  rw [show (-3 : Fin t) + 1 = -2 by open scoped Fin.CommRing in ring] at hm3m2
  have ham2 : α < 2 * a (-2) := by omega
  have h0m2 := hnadj 0 (-2) (cycleGraph_ne_zero_neg_two ht)
    (cycleGraph_not_adj_zero_neg_two (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  have hb0m2 : b 0 + b (-2) < β := h0m2.resolve_left (by omega)
  have hm2m1 := hadj (-2 : Fin t)
  rw [show (-2 : Fin t) + 1 = -1 by open scoped Fin.CommRing in ring] at hm2m1
  have hbm1_gt : b 0 < b (-1) := by omega
  have h01 := hadj 0
  rw [zero_add] at h01
  have hb1m1 : β < b 1 + b (-1) := by omega
  have h1m1 := hnadj 1 (-1) (cycleGraph_ne_one_neg_one ht)
    (cycleGraph_not_adj_one_neg_one (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  have ha1m1 : a 1 + a (-1) < α := h1m1.resolve_right (by omega)
  have hm10 := hadj (-1 : Fin t)
  rw [neg_add_cancel] at hm10
  have ha1_lt : a 1 < a 0 := by omega
  have h02 := hnadj 0 2 (cycleGraph_ne_zero_two ht)
    (cycleGraph_not_adj_zero_two (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  omega

private lemma direct_claim2_at_zero {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) (hodd : Odd t)
    {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, α ≤ a i + a (i + 1) ∧ β ≤ b i + b (i + 1))
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      a i + a j < α ∨ b i + b j < β)
    (ha0 : α ≤ 2 * a 0) (hb0 : β ≤ 2 * b 0) : False := by
  have h02 := hnadj 0 2 (cycleGraph_ne_zero_two ht)
    (cycleGraph_not_adj_zero_two (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  rcases h02 with ha02 | hb02
  · exact direct_claim2_wlog ht hodd hadj hnadj ha0 hb0 (by omega)
  · exact direct_claim2_wlog ht hodd
      (fun i ↦ (hadj i).symm)
      (fun i j hne hna ↦ (hnadj i j hne hna).symm)
      hb0 ha0 (by omega)

private lemma direct_claim2 {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) (hodd : Odd t)
    {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, α ≤ a i + a (i + 1) ∧ β ≤ b i + b (i + 1))
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      a i + a j < α ∨ b i + b j < β)
    (i₀ : Fin t) : ¬ (α ≤ 2 * a i₀ ∧ β ≤ 2 * b i₀) := by
  rintro ⟨hai, hbi⟩
  have hadj' : ∀ i : Fin t, α ≤ a (i + i₀) + a (i + 1 + i₀) ∧
      β ≤ b (i + i₀) + b (i + 1 + i₀) := fun i ↦ by
    simpa [show i + 1 + i₀ = (i + i₀) + 1 by open scoped Fin.CommRing in ring] using hadj (i + i₀)
  have hnadj' : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      a (i + i₀) + a (j + i₀) < α ∨ b (i + i₀) + b (j + i₀) < β := by
    intro i j hne hna
    have hne' : i + i₀ ≠ j + i₀ := fun h ↦ hne (add_right_cancel h)
    have hna' : ¬ (cycleGraph t).Adj (i + i₀) (j + i₀) :=
      fun h ↦ hna ((cycleGraphRotate i₀).map_rel_iff.mp h)
    exact hnadj (i + i₀) (j + i₀) hne' hna'
  exact direct_claim2_at_zero ht hodd hadj' hnadj' (by simpa using hai) (by simpa using hbi)

private lemma direct_two_primes_contradiction {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) (hodd : Odd t)
    {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, α ≤ a i + a (i + 1) ∧ β ≤ b i + b (i + 1))
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      a i + a j < α ∨ b i + b j < β) : False := by
  have hdich : ∀ i : Fin t,
      (2 * a i < α ∧ β < 2 * b i) ∨ (α < 2 * a i ∧ 2 * b i < β) := fun i ↦ by
    have hc1 := direct_claim1 ht hadj hnadj i
    have hc2 := direct_claim2 ht hodd hadj hnadj i
    omega
  let P : Fin t → Prop := fun i ↦ 2 * a i < α ∧ β < 2 * b i
  let Q : Fin t → Prop := fun i ↦ α < 2 * a i ∧ 2 * b i < β
  have step_PQ : ∀ i : Fin t, P i → Q (i + 1) := by
    intro i ⟨hai, _⟩
    have hi := (hadj i).1
    rcases hdich (i + 1) with ⟨hai1, _⟩ | hqi1
    · omega
    · exact hqi1
  have step_QP : ∀ i : Fin t, Q i → P (i + 1) := by
    intro i ⟨_, hbi⟩
    have hi := (hadj i).2
    rcases hdich (i + 1) with hpi1 | ⟨_, hbi1⟩
    · exact hpi1
    · omega
  have parity_from_P : P 0 → ∀ k : ℕ, (Even k → P (k : Fin t)) ∧ (¬ Even k → Q (k : Fin t)) := by
    intro hp0 k
    induction k with
    | zero => exact ⟨fun _ ↦ by simpa using hp0, fun h ↦ absurd Even.zero h⟩
    | succ k ih =>
      constructor
      · intro hke
        have hko : ¬ Even k := Nat.even_add_one.mp hke
        simpa [Nat.cast_add] using step_QP (k : Fin t) (ih.2 hko)
      · intro hko
        have hke : Even k := by
          by_contra hne
          exact hko (Nat.even_add_one.mpr hne)
        simpa [Nat.cast_add] using step_PQ (k : Fin t) (ih.1 hke)
  have parity_from_Q : Q 0 → ∀ k : ℕ, (Even k → Q (k : Fin t)) ∧ (¬ Even k → P (k : Fin t)) := by
    intro hq0 k
    induction k with
    | zero => exact ⟨fun _ ↦ by simpa using hq0, fun h ↦ absurd Even.zero h⟩
    | succ k ih =>
      constructor
      · intro hke
        have hko : ¬ Even k := Nat.even_add_one.mp hke
        simpa [Nat.cast_add] using step_PQ (k : Fin t) (ih.2 hko)
      · intro hko
        have hke : Even k := by
          by_contra hne
          exact hko (Nat.even_add_one.mpr hne)
        simpa [Nat.cast_add] using step_QP (k : Fin t) (ih.1 hke)
  have heven : Even (t - 1) := by
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨m, by omega⟩
  have hcast_m1 : ((t - 1 : ℕ) : Fin t) = -1 := by
    refine eq_neg_of_add_eq_zero_left ?_
    have h1 : (1 : Fin t) = ((1 : ℕ) : Fin t) := Nat.cast_one.symm
    rw [h1, ← Nat.cast_add, show t - 1 + 1 = t by omega, Fin.natCast_eq_zero]
  have hm10 := hadj (-1 : Fin t)
  rw [neg_add_cancel] at hm10
  rcases hdich 0 with hp0 | hq0
  · have hpm1 := (parity_from_P hp0 (t - 1)).1 heven
    rw [hcast_m1] at hpm1
    omega
  · have hqm1 := (parity_from_Q hq0 (t - 1)).1 heven
    rw [hcast_m1] at hqm1
    omega

/-- For distinct primes `p, q` and exponents `α, β`, no odd cycle graph of length strictly
greater than `3` embeds as an induced subgraph into
`annihilatingIdealGraph (ZMod (p ^ α * q ^ β))` (proved under standard Lean axioms). -/
theorem isEmpty_cycleGraph_annihilatingIdealGraph_two_primes {p q α β : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ {t : ℕ}, Odd t → 3 < t →
      IsEmpty (cycleGraph t ↪g annihilatingIdealGraph (ZMod (p ^ α * q ^ β))) := by
  intro t hodd ht3
  by_cases hα : α = 0
  · subst hα
    rw [pow_zero, one_mul]
    exact isEmpty_cycleGraph_annihilatingIdealGraph_prime_pow hq hodd ht3
  by_cases hβ : β = 0
  · subst hβ
    rw [pow_zero, mul_one]
    exact isEmpty_cycleGraph_annihilatingIdealGraph_prime_pow hp hodd ht3
  refine ⟨fun f_ideal ↦ ?_⟩
  let f : cycleGraph t ↪g annihilatingDivisorGraph (p ^ α * q ^ β) :=
    (annihilatingIdealGraphIso (p ^ α * q ^ β)).toEmbedding.comp f_ideal
  have ht5 : 5 ≤ t := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have : NeZero t := ⟨by omega⟩
  have hexp : ∀ i : Fin t, ∃ a b : ℕ, (f i).1 = p ^ a * q ^ b := fun i ↦ by
    obtain ⟨a, b, _, _, hab⟩ := exists_exponents_of_dvd_prime_pow_mul hp hq hpq (f i).2.1
    exact ⟨a, b, hab⟩
  let a : Fin t → ℕ := fun i ↦ (hexp i).choose
  let b : Fin t → ℕ := fun i ↦ (hexp i).choose_spec.choose
  have hab_eq : ∀ i : Fin t, (f i).1 = p ^ a i * q ^ b i :=
    fun i ↦ (hexp i).choose_spec.choose_spec
  refine direct_two_primes_contradiction (t := t) (α := α) (β := β) ht5 hodd (a := a) (b := b)
    (fun i ↦ ?_) (fun i j hne hna ↦ ?_)
  · have hadj := (cycleGraph_adj_add_one f (by omega) i).2
    rw [hab_eq i, hab_eq (i + 1), prime_pow_mul_dvd_mul_iff hp hq hpq] at hadj
    exact hadj
  · have hna_g : ¬ (annihilatingDivisorGraph (p ^ α * q ^ β)).Adj (f i) (f j) :=
      fun h ↦ hna (f.map_adj_iff.mp h)
    rw [annihilatingDivisorGraph_adj, not_and] at hna_g
    have hndvd := hna_g (f.injective.ne hne)
    rw [hab_eq i, hab_eq j, prime_pow_mul_dvd_mul_iff hp hq hpq] at hndvd
    omega

/-- For distinct primes `p, q` and exponents `α, β`, the annihilating-ideal graph
`annihilatingIdealGraph (ZMod (p ^ α * q ^ β))` contains no odd hole (proved in Lean with
standard axioms). -/
theorem not_hasOddHole_annihilatingIdealGraph_two_primes {p q α β : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (p ^ α * q ^ β))) :=
  not_hasOddHole_of_three_lt fun _ hodd ht ↦
    isEmpty_cycleGraph_annihilatingIdealGraph_two_primes hp hq hpq hodd ht

end TwoPrimesDirect

/-! ### Odd-cycle exclusion for `n = p ^ α * q ^ β` (complement graph) -/

section TwoPrimesCompl

open scoped Fin.NatCast

private lemma compl_claim1 {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, a i + a (i + 1) < α ∨ b i + b (i + 1) < β)
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      α ≤ a i + a j ∧ β ≤ b i + b j)
    (i : Fin t) : α < 2 * a i ∨ β < 2 * b i := by
  by_contra! hle
  obtain ⟨ha_le, hb_le⟩ := hle
  have hne2 : i ≠ i + 2 :=
    cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
      (k := 2) (by omega) (by omega) i
  have hne3 : i ≠ i + 3 :=
    cycleGraph_ne_add_nat (Embedding.refl : cycleGraph t ↪g cycleGraph t)
      (k := 3) (by omega) (by omega) i
  have hna2 := hnadj i (i + 2) hne2
    (cycleGraph_not_adj_add_two (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht i)
  have hna3 := hnadj i (i + 3) hne3
    (cycleGraph_not_adj_add_three (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht i)
  have h23 := hadj (i + 2)
  rw [show i + 2 + 1 = i + 3 by open scoped Fin.CommRing in ring] at h23
  omega

private lemma compl_claim2_wlog {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) (hodd : Odd t)
    {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, a i + a (i + 1) < α ∨ b i + b (i + 1) < β)
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      α ≤ a i + a j ∧ β ≤ b i + b j)
    (ha0 : α ≤ 2 * a 0) (hb0 : β ≤ 2 * b 0) (ha01 : a 0 + a 1 < α) : False := by
  have ha1 : 2 * a 1 < α := by omega
  have h1m1 := hnadj 1 (-1) (cycleGraph_ne_one_neg_one ht)
    (cycleGraph_not_adj_one_neg_one (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  have ham1 : α < 2 * a (-1) := by omega
  have hm10 := hadj (-1 : Fin t)
  rw [neg_add_cancel] at hm10
  have hb0m1 : b (-1) + b 0 < β := hm10.resolve_left (by omega)
  have hbm1 : 2 * b (-1) < β := by omega
  by_cases ht5 : t = 5
  · subst ht5
    have h02 := hnadj 0 2 (cycleGraph_ne_zero_two (by omega))
      (cycleGraph_not_adj_zero_two (Embedding.refl : cycleGraph 5 ↪g cycleGraph 5) (by omega))
    have h13 := hnadj 1 3 (cycleGraph_ne_one_three (by omega))
      (cycleGraph_not_adj_one_three (Embedding.refl : cycleGraph 5 ↪g cycleGraph 5) (by omega))
    have h03 := hnadj 0 3 (cycleGraph_ne_zero_three (by omega))
      (cycleGraph_not_adj_zero_three (Embedding.refl : cycleGraph 5 ↪g cycleGraph 5) (by omega))
    have h2m1 := hnadj 2 (-1) (cycleGraph_ne_two_neg_one (by omega))
      (cycleGraph_not_adj_two_neg_one (Embedding.refl : cycleGraph 5 ↪g cycleGraph 5) (by omega))
    have h23 := hadj 2
    rw [show (2 : Fin 5) + 1 = 3 by open scoped Fin.CommRing in ring] at h23
    omega
  · have ht7 : 7 ≤ t := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    have h13 := hnadj 1 3 (cycleGraph_ne_one_three ht)
      (cycleGraph_not_adj_one_three (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
    have h14 := hnadj 1 4 (cycleGraph_ne_one_four ht)
      (cycleGraph_not_adj_one_four (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
    have h3m1 := hnadj 3 (-1) (cycleGraph_ne_three_neg_one ht7)
      (cycleGraph_not_adj_three_neg_one (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht7)
    have h4m1 := hnadj 4 (-1) (cycleGraph_ne_four_neg_one ht7)
      (cycleGraph_not_adj_four_neg_one (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht7)
    have h34 := hadj 3
    rw [show (3 : Fin t) + 1 = 4 by open scoped Fin.CommRing in ring] at h34
    omega

private lemma compl_claim2_at_zero {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) (hodd : Odd t)
    {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, a i + a (i + 1) < α ∨ b i + b (i + 1) < β)
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      α ≤ a i + a j ∧ β ≤ b i + b j)
    (ha0 : α ≤ 2 * a 0) (hb0 : β ≤ 2 * b 0) : False := by
  have h01 := hadj 0
  rw [zero_add] at h01
  rcases h01 with ha01 | hb01
  · exact compl_claim2_wlog ht hodd hadj hnadj ha0 hb0 ha01
  · exact compl_claim2_wlog ht hodd
      (fun i ↦ (hadj i).symm)
      (fun i j hne hna ↦ (hnadj i j hne hna).symm)
      hb0 ha0 hb01

private lemma compl_claim2 {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) (hodd : Odd t)
    {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, a i + a (i + 1) < α ∨ b i + b (i + 1) < β)
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      α ≤ a i + a j ∧ β ≤ b i + b j)
    (i₀ : Fin t) : ¬ (α ≤ 2 * a i₀ ∧ β ≤ 2 * b i₀) := by
  rintro ⟨hai, hbi⟩
  have hadj' : ∀ i : Fin t, a (i + i₀) + a (i + 1 + i₀) < α ∨
      b (i + i₀) + b (i + 1 + i₀) < β := fun i ↦ by
    simpa [show i + 1 + i₀ = (i + i₀) + 1 by open scoped Fin.CommRing in ring] using hadj (i + i₀)
  have hnadj' : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      α ≤ a (i + i₀) + a (j + i₀) ∧ β ≤ b (i + i₀) + b (j + i₀) := by
    intro i j hne hna
    have hne' : i + i₀ ≠ j + i₀ := fun h ↦ hne (add_right_cancel h)
    have hna' : ¬ (cycleGraph t).Adj (i + i₀) (j + i₀) :=
      fun h ↦ hna ((cycleGraphRotate i₀).map_rel_iff.mp h)
    exact hnadj (i + i₀) (j + i₀) hne' hna'
  exact compl_claim2_at_zero ht hodd hadj' hnadj' (by simpa using hai) (by simpa using hbi)

private lemma compl_two_primes_wlog {t α β : ℕ} [NeZero t] (ht : 5 ≤ t)
    {a b : Fin t → ℕ}
    (hdich : ∀ i : Fin t, (2 * a i < α ∧ β < 2 * b i) ∨ (α < 2 * a i ∧ 2 * b i < β))
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      α ≤ a i + a j ∧ β ≤ b i + b j)
    (ha0 : 2 * a 0 < α) : False := by
  have h02 := hnadj 0 2 (cycleGraph_ne_zero_two ht)
    (cycleGraph_not_adj_zero_two (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  have hb2 : 2 * b 2 < β := by
    rcases hdich 2 with ⟨_, _⟩ | ⟨_, h⟩ <;> omega
  have h03 := hnadj 0 3 (cycleGraph_ne_zero_three ht)
    (cycleGraph_not_adj_zero_three (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  have hb3 : 2 * b 3 < β := by
    rcases hdich 3 with ⟨_, _⟩ | ⟨_, h⟩ <;> omega
  have h13 := hnadj 1 3 (cycleGraph_ne_one_three ht)
    (cycleGraph_not_adj_one_three (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  have ha1 : 2 * a 1 < α := by
    rcases hdich 1 with ⟨h, _⟩ | ⟨_, _⟩ <;> omega
  have h14 := hnadj 1 4 (cycleGraph_ne_one_four ht)
    (cycleGraph_not_adj_one_four (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  have hb4 : 2 * b 4 < β := by
    rcases hdich 4 with ⟨_, _⟩ | ⟨_, h⟩ <;> omega
  have h24 := hnadj 2 4 (cycleGraph_ne_two_four ht)
    (cycleGraph_not_adj_two_four (Embedding.refl : cycleGraph t ↪g cycleGraph t) ht)
  omega

private lemma compl_two_primes_contradiction {t α β : ℕ} [NeZero t] (ht : 5 ≤ t) (hodd : Odd t)
    {a b : Fin t → ℕ}
    (hadj : ∀ i : Fin t, a i + a (i + 1) < α ∨ b i + b (i + 1) < β)
    (hnadj : ∀ i j : Fin t, i ≠ j → ¬ (cycleGraph t).Adj i j →
      α ≤ a i + a j ∧ β ≤ b i + b j) : False := by
  have hdich : ∀ i : Fin t,
      (2 * a i < α ∧ β < 2 * b i) ∨ (α < 2 * a i ∧ 2 * b i < β) := fun i ↦ by
    have hc1 := compl_claim1 ht hadj hnadj i
    have hc2 := compl_claim2 ht hodd hadj hnadj i
    omega
  rcases hdich 0 with ⟨ha0, _⟩ | ⟨_, hb0⟩
  · exact compl_two_primes_wlog ht hdich hnadj ha0
  · exact compl_two_primes_wlog ht
      (fun i ↦ (hdich i).elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩))
      (fun i j hne hna ↦ (hnadj i j hne hna).symm)
      hb0

/-- For distinct primes `p, q` and exponents `α, β`, no odd cycle graph of length strictly
greater than `3` embeds as an induced subgraph into the complement of
`annihilatingIdealGraph (ZMod (p ^ α * q ^ β))` (proved under standard Lean axioms). -/
theorem isEmpty_cycleGraph_compl_annihilatingIdealGraph_two_primes {p q α β : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ {t : ℕ}, Odd t → 3 < t →
      IsEmpty (cycleGraph t ↪g (annihilatingIdealGraph (ZMod (p ^ α * q ^ β)))ᶜ) := by
  intro t hodd ht3
  by_cases hα : α = 0
  · subst hα
    rw [pow_zero, one_mul]
    exact isEmpty_cycleGraph_compl_annihilatingIdealGraph_prime_pow hq hodd ht3
  by_cases hβ : β = 0
  · subst hβ
    rw [pow_zero, mul_one]
    exact isEmpty_cycleGraph_compl_annihilatingIdealGraph_prime_pow hp hodd ht3
  refine ⟨fun f_ideal ↦ ?_⟩
  let f : cycleGraph t ↪g (annihilatingDivisorGraph (p ^ α * q ^ β))ᶜ :=
    (annihilatingIdealGraphIso (p ^ α * q ^ β)).compl.toEmbedding.comp f_ideal
  have ht5 : 5 ≤ t := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have : NeZero t := ⟨by omega⟩
  have hexp : ∀ i : Fin t, ∃ a b : ℕ, (f i).1 = p ^ a * q ^ b := fun i ↦ by
    obtain ⟨a, b, _, _, hab⟩ := exists_exponents_of_dvd_prime_pow_mul hp hq hpq (f i).2.1
    exact ⟨a, b, hab⟩
  let a : Fin t → ℕ := fun i ↦ (hexp i).choose
  let b : Fin t → ℕ := fun i ↦ (hexp i).choose_spec.choose
  have hab_eq : ∀ i : Fin t, (f i).1 = p ^ a i * q ^ b i :=
    fun i ↦ (hexp i).choose_spec.choose_spec
  refine compl_two_primes_contradiction (t := t) (α := α) (β := β) ht5 hodd (a := a) (b := b)
    (fun i ↦ ?_) (fun i j hne hna ↦ ?_)
  · have hna_g := compl_cycleGraph_not_adj_add_one f (by omega) i
    have hne : f i ≠ f (i + 1) := by
      simpa using cycleGraph_ne_add_nat f (k := 1) (by omega) (by omega) i
    rw [annihilatingDivisorGraph_adj, not_and] at hna_g
    have hndvd := hna_g hne
    rw [hab_eq i, hab_eq (i + 1), prime_pow_mul_dvd_mul_iff hp hq hpq] at hndvd
    omega
  · have hna_c : ¬ (annihilatingDivisorGraph (p ^ α * q ^ β))ᶜ.Adj (f i) (f j) :=
      fun h ↦ hna (f.map_adj_iff.mp h)
    rw [compl_adj, not_and, not_not] at hna_c
    have hadj := (hna_c (f.injective.ne hne)).2
    rw [hab_eq i, hab_eq j, prime_pow_mul_dvd_mul_iff hp hq hpq] at hadj
    exact hadj

/-- For distinct primes `p, q` and exponents `α, β`, the complement of
`annihilatingIdealGraph (ZMod (p ^ α * q ^ β))` contains no odd hole (proved in Lean with
standard axioms). -/
theorem not_hasOddHole_compl_annihilatingIdealGraph_two_primes {p q α β : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (p ^ α * q ^ β)))ᶜ :=
  not_hasOddHole_of_three_lt fun _ hodd ht ↦
    isEmpty_cycleGraph_compl_annihilatingIdealGraph_two_primes hp hq hpq hodd ht

end TwoPrimesCompl

/-! ### Perfection for `n = p ^ α * q ^ β` -/

section TwoPrimesPerfection

/-- For distinct primes `p, q` and exponents `α, β`, the annihilating-ideal graph
`annihilatingIdealGraph (ZMod (p ^ α * q ^ β))` is perfect. -/
theorem isPerfect_annihilatingIdealGraph_two_primes {p q α β : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (annihilatingIdealGraph (ZMod (p ^ α * q ^ β))).IsPerfect :=
  IsBerge.isPerfect
    ⟨not_hasOddHole_annihilatingIdealGraph_two_primes hp hq hpq,
     not_hasOddHole_compl_annihilatingIdealGraph_two_primes hp hq hpq⟩

end TwoPrimesPerfection

end Papers.arxiv_2108_12260
