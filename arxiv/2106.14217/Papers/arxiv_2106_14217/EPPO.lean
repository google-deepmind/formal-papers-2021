module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Basic
public import Mathlib.GroupTheory.Nilpotent
import Papers.arxiv_2106_14217.Minimal

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# EPPO groups (Theorem 1.2) and the prime-power and cyclic cases

Cameron–Manna–Mehatari, *On finite groups whose power graph is a cograph*, Section 1
(`main.tex:139–175`, Theorem 1.2 `prime:cograph`) and the "if" direction of Theorem 1.1
(`t:nilp_cograph`, cited from [cmm]).

## Main declarations

- `HasGKEdge G`: the Gruenberg–Kegel (prime) graph of `G` has an edge, i.e. `G` has an element
  of order `p q` for distinct primes `p, q`.
- `thm_1_2_a_iff_b`, `thm_1_2_a_iff_c`, `thm_1_2_pcg`: **Theorem 1.2**.
- `isPCG_of_isPrimePow_card`, `isPCG_of_isCyclic_of_card_eq_mul`: the "if" direction of
  Theorem 1.1.
- `isPCG_of_isCyclic_iff`: a finite cyclic group is a power-cograph group iff its order is `1`, a
  prime power or a product of two distinct primes.
-/

public section

open Subgroup

namespace Papers.arxiv_2106_14217

variable {G : Type*} [Group G]

variable (G) in
/-- The Gruenberg–Kegel graph of `G` has an edge: `G` has an element of order `p q` for some
distinct primes `p, q`. -/
def HasGKEdge : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∃ g : G, orderOf g = p * q

theorem hasGKEdge_iff :
    HasGKEdge G ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∃ g : G, orderOf g = p * q := Iff.rfl

/-- A positive integer `n ≠ 1` that is not a prime power has two distinct prime divisors. -/
theorem exists_two_primes_of_not_isPrimePow {n : ℕ} (hn1 : n ≠ 1) (hpp : ¬IsPrimePow n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  by_contra hcon
  push Not at hcon
  exact hpp (isPrimePow_iff_unique_prime_dvd.mpr
    ⟨p, ⟨hp, hpn⟩, fun q ⟨hq, hqn⟩ ↦ by_contra fun hqp ↦ hcon p q hp hq (Ne.symm hqp) hpn hqn⟩)

/-- A product of two distinct primes is not a prime power. -/
theorem not_isPrimePow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬IsPrimePow (p * q) := by
  intro h
  obtain ⟨s, -, hs⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  exact hpq ((hs p ⟨hp, dvd_mul_right p q⟩).trans (hs q ⟨hq, dvd_mul_left q p⟩).symm)

/-- Two elements of distinct prime orders `p ≠ q` inside some cyclic subgroup `⟨g⟩` of order
divisible by `p q`. -/
theorem exists_of_not_isPrimePow [Finite G] {g : G} (hg : g ≠ 1)
    (hpp : ¬IsPrimePow (orderOf g)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∃ x y : G, orderOf x = p ∧ orderOf y = q ∧
      x ∈ zpowers g ∧ y ∈ zpowers g := by
  obtain ⟨p, q, hp, hq, hpq, hpn, hqn⟩ :=
    exists_two_primes_of_not_isPrimePow (fun h ↦ hg (orderOf_eq_one_iff.mp h)) hpp
  exact ⟨p, q, hp, hq, hpq, _, _, orderOf_pow_div (orderOf_pos g) hpn,
    orderOf_pow_div (orderOf_pos g) hqn, pow_mem (mem_zpowers g) _, pow_mem (mem_zpowers g) _⟩

/-- **Theorem 1.2, (a) ⇔ (b).** `G` is EPPO iff its Gruenberg–Kegel graph has no edges. -/
theorem thm_1_2_a_iff_b [Finite G] : IsEPPO G ↔ ¬HasGKEdge G := by
  refine ⟨fun hE ⟨p, q, hp, hq, hpq, g, hg⟩ ↦ ?_,
    fun hN ↦ isEPPO_iff.mpr fun g hg ↦ ?_⟩
  · refine not_isPrimePow_mul hp hq hpq (hg ▸ isEPPO_iff.mp hE g fun h1 ↦ ?_)
    rw [h1, orderOf_one] at hg
    have := hp.two_le
    have := hq.two_le
    nlinarith
  · by_contra hpp
    obtain ⟨p, q, hp, hq, hpq, hpn, hqn⟩ :=
      exists_two_primes_of_not_isPrimePow (fun h ↦ hg (orderOf_eq_one_iff.mp h)) hpp
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    exact hN ⟨p, q, hp, hq, hpq, _,
      orderOf_pow_div (orderOf_pos g) (hcop.mul_dvd_of_dvd_of_dvd hpn hqn)⟩

/-- **Theorem 1.2, (a) ⇔ (c).** `G` is EPPO iff its power graph equals its enhanced power
graph. -/
theorem thm_1_2_a_iff_c [Finite G] :
    IsEPPO G ↔ Group.powerGraph G = Group.enhancedPowerGraph G := by
  refine ⟨fun hE ↦ ?_, fun hEq ↦ isEPPO_iff.mpr fun g hg ↦ ?_⟩
  · refine le_antisymm (Group.powerGraph_le_enhancedPowerGraph G) fun u v huv ↦ ?_
    obtain ⟨hne, z, hu, hv⟩ := Group.enhancedPowerGraph_adj.mp huv
    by_cases hz : z = 1
    · subst hz
      rw [zpowers_one_eq_bot, mem_bot] at hu hv
      exact absurd (hu.trans hv.symm) hne
    · exact Group.powerGraph_adj.mpr
        ⟨hne, mem_zpowers_or_of_isPrimePow (isEPPO_iff.mp hE z hz) hu hv⟩
  · by_contra hpp
    obtain ⟨p, q, hp, hq, hpq, x, y, hx, hy, hxg, hyg⟩ := exists_of_not_isPrimePow hg hpp
    have hxy : x ≠ y := fun h ↦ hpq (hx ▸ hy ▸ congrArg orderOf h)
    have hadj : (Group.enhancedPowerGraph G).Adj x y :=
      Group.enhancedPowerGraph_adj.mpr ⟨hxy, g, hxg, hyg⟩
    rw [← hEq, Group.powerGraph_adj] at hadj
    rcases hadj.2 with h | h
    · have := orderOf_dvd_of_mem_zpowers h
      rw [hx, hy] at this
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp this)
    · have := orderOf_dvd_of_mem_zpowers h
      rw [hx, hy] at this
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp this).symm

/-- **Theorem 1.2, last assertion.** An EPPO group is a power-cograph group. -/
theorem thm_1_2_pcg [Finite G] (hE : IsEPPO G) : IsPCG G := by
  by_contra hG
  obtain ⟨g, h, p, q, r, hp, hq, -, hpq, -, hh, -⟩ := thm_3_1.mp hG
  refine not_isPrimePow_mul hp hq hpq (hh ▸ isEPPO_iff.mp hE h fun h1 ↦ ?_)
  rw [h1, orderOf_one] at hh
  have := hp.two_le
  have := hq.two_le
  nlinarith

/-- A group of prime power order is EPPO. -/
theorem isEPPO_of_isPrimePow_card (hG : IsPrimePow (Nat.card G)) : IsEPPO G :=
  isEPPO_iff.mpr fun g hg ↦ hG.dvd (orderOf_dvd_natCard g) fun h ↦ hg (orderOf_eq_one_iff.mp h)

/-- **Theorem 1.1, "if" direction, prime power case.** A group of prime power order is a
power-cograph group. -/
theorem isPCG_of_isPrimePow_card [Finite G] (hG : IsPrimePow (Nat.card G)) : IsPCG G :=
  thm_1_2_pcg (isEPPO_of_isPrimePow_card hG)

/-- A finite cyclic group is a power-cograph group iff its order is `1`, a prime power, or a
product of two distinct primes (`PaperLib`). -/
theorem isPCG_of_isCyclic_iff [Finite G] [IsCyclic G] :
    IsPCG G ↔ (Nat.card G).IsPrimePowOrSemiprime :=
  isPCG_iff.trans Group.isCograph_powerGraph_of_isCyclic_iff

/-- **Theorem 1.1, "if" direction, cyclic case.** A cyclic group of order `p q` is a
power-cograph group. -/
theorem isPCG_of_isCyclic_of_card_eq_mul [Finite G] [IsCyclic G] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p * q) : IsPCG G :=
  isPCG_of_isCyclic_iff.mpr (hG ▸ Or.inr (Or.inr ⟨p, q, hp, hq, hpq, rfl⟩))

private theorem not_prime_sq_dvd_card_of_isNilpotent [Finite G] [Group.IsNilpotent G]
    (hPCG : IsPCG G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {y : G}
    (hy : orderOf y = q) : ¬(p ^ 2 ∣ Nat.card G) := by
  intro hp2
  obtain ⟨N, hN, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hp2
  by_cases ha : ∃ a ∈ N, orderOf a = p ^ 2
  · obtain ⟨a, -, hoa⟩ := ha
    have hcop : (orderOf a).Coprime (orderOf y) := by
      rw [hoa, hy]
      exact ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
    have hcomm : Commute a y := Group.IsNilpotent.commute_of_orderOf_coprime hcop
    have hord : orderOf (a * y) = p ^ 2 * q := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hoa, hy]
    have hcyc := hPCG.subgroup (zpowers (a * y))
    rw [isPCG_of_isCyclic_iff, Nat.card_zpowers, hord] at hcyc
    exact (Nat.not_isPrimePowOrSemiprime_iff (Nat.mul_pos (pow_pos hp.pos 2) hq.pos)).mpr
      (Or.inr ⟨p, q, hp, hq, hpq, dvd_rfl⟩) hcyc
  · push Not at ha
    have hord_eq : ∀ a ∈ N, a ≠ 1 → orderOf a = p := by
      intro a haN ha1
      have hdvd : orderOf a ∣ p ^ 2 := by
        simpa [hN] using orderOf_dvd_natCard (⟨a, haN⟩ : N)
      rw [Nat.dvd_prime_pow hp] at hdvd
      obtain ⟨k, hk2, hk⟩ := hdvd
      interval_cases k
      · exact absurd (orderOf_eq_one_iff.mp (by simpa using hk)) ha1
      · simpa using hk
      · exact absurd (by simpa using hk) (ha a haN)
    have hNgt : 1 < Nat.card N := by
      rw [hN]
      exact one_lt_pow₀ hp.one_lt (by decide)
    have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp hNgt
    obtain ⟨x₁, hx₁1⟩ := exists_ne (1 : N)
    have hx₁N : (x₁ : G) ∈ N := x₁.2
    have hx₁ne : (x₁ : G) ≠ 1 := Subtype.coe_ne_coe.mpr hx₁1
    have hox₁ : orderOf (x₁ : G) = p := hord_eq x₁ hx₁N hx₁ne
    have hlt : Nat.card (zpowers (x₁ : G)) < Nat.card N := by
      rw [Nat.card_zpowers, hox₁, hN]
      exact lt_self_pow₀ hp.one_lt (by decide)
    have hx₂ : ∃ x₂ ∈ N, x₂ ∉ zpowers (x₁ : G) := by
      by_contra hsub
      push Not at hsub
      have hle : N ≤ zpowers (x₁ : G) := fun z hz ↦ hsub z hz
      have := Subgroup.card_le_of_le hle
      omega
    obtain ⟨x₂, hx₂N, hx₂mem⟩ := hx₂
    have hx₂ne : x₂ ≠ 1 := fun h ↦ hx₂mem (h ▸ one_mem _)
    have hox₂ : orderOf x₂ = p := hord_eq x₂ hx₂N hx₂ne
    have hyx₁ : Commute y (x₁ : G) := Group.IsNilpotent.commute_of_orderOf_coprime (by
      rw [hy, hox₁]; exact (Nat.coprime_primes hq hp).mpr hpq.symm)
    have hyx₂ : Commute y x₂ := Group.IsNilpotent.commute_of_orderOf_coprime (by
      rw [hy, hox₂]; exact (Nat.coprime_primes hq hp).mpr hpq.symm)
    exact not_isPCG_of_commute_two hq hp hpq.symm hy hox₂ hox₁ hyx₂ hyx₁ hx₂mem hPCG

/-- **Theorem 1.1** (`t:nilp_cograph`, Cameron–Manna–Mehatari, citing [cmm, Theorem 3.2]).
A nontrivial finite nilpotent group `G` is a power-cograph group iff either `|G|` is a prime power
or `G` is cyclic of order `p q` for distinct primes `p, q`. -/
theorem thm_1_1 [Finite G] [Nontrivial G] [Group.IsNilpotent G] :
    IsPCG G ↔ IsPrimePow (Nat.card G) ∨
      (IsCyclic G ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q) := by
  refine ⟨fun hPCG ↦ ?_, fun h ↦ ?_⟩
  · by_cases hpp : IsPrimePow (Nat.card G)
    · exact Or.inl hpp
    · refine Or.inr ?_
      let := Fintype.ofFinite G
      have hcard_ne : Nat.card G ≠ 1 :=
        (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne'
      obtain ⟨p, q, hp, hq, hpq, hpG, hqG⟩ := exists_two_primes_of_not_isPrimePow hcard_ne hpp
      have : Fact p.Prime := ⟨hp⟩
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) p
        (by rwa [← Nat.card_eq_fintype_card])
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card (G := G) q
        (by rwa [← Nat.card_eq_fintype_card])
      have hr_mem : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → r = p ∨ r = q := by
        intro r hr hrG
        by_contra hrne
        obtain ⟨hrp, hrq⟩ := not_or.mp hrne
        have : Fact r.Prime := ⟨hr⟩
        obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card (G := G) r
          (by rwa [← Nat.card_eq_fintype_card])
        have hxz : Commute x z := Group.IsNilpotent.commute_of_orderOf_coprime (by
          rw [hx, hz]; exact (Nat.coprime_primes hp hr).mpr (Ne.symm hrp))
        have hyz : Commute y z := Group.IsNilpotent.commute_of_orderOf_coprime (by
          rw [hy, hz]; exact (Nat.coprime_primes hq hr).mpr (Ne.symm hrq))
        exact not_isPCG_of_commute_three_primes hp hq hr hpq (Ne.symm hrp) (Ne.symm hrq)
          hx hy hz hxz hyz hPCG
      have hnp2 := not_prime_sq_dvd_card_of_isNilpotent hPCG hp hq hpq hy
      have hnq2 := not_prime_sq_dvd_card_of_isNilpotent hPCG hq hp hpq.symm hx
      have hcard_pos : 0 < Nat.card G := Nat.card_pos
      have hfac : ∀ r : ℕ, (Nat.card G).factorization r = if r = p ∨ r = q then 1 else 0 := by
        intro r
        by_cases hr : r.Prime
        · by_cases hrdvd : r ∣ Nat.card G
          · rcases hr_mem r hr hrdvd with rfl | rfl
            · simp only [true_or, ↓reduceIte]
              have h1 : 1 ≤ (Nat.card G).factorization r :=
                (hr.pow_dvd_iff_le_factorization hcard_pos.ne').mp (by simpa using hpG)
              have h2 : ¬(2 ≤ (Nat.card G).factorization r) :=
                fun hle ↦ hnp2 ((hr.pow_dvd_iff_le_factorization hcard_pos.ne').mpr hle)
              omega
            · simp only [or_true, ↓reduceIte]
              have h1 : 1 ≤ (Nat.card G).factorization r :=
                (hr.pow_dvd_iff_le_factorization hcard_pos.ne').mp (by simpa using hqG)
              have h2 : ¬(2 ≤ (Nat.card G).factorization r) :=
                fun hle ↦ hnq2 ((hr.pow_dvd_iff_le_factorization hcard_pos.ne').mpr hle)
              omega
          · have : ¬(r = p ∨ r = q) := fun h ↦ by rcases h with rfl | rfl <;> exact hrdvd ‹_›
            simp only [this, ↓reduceIte]
            exact Nat.factorization_eq_zero_of_not_dvd hrdvd
        · have : ¬(r = p ∨ r = q) := fun h ↦ by
            rcases h with rfl | rfl
            · exact hr hp
            · exact hr hq
          simp only [this, ↓reduceIte]
          exact Nat.factorization_eq_zero_of_not_prime _ hr
      have hcard_eq : Nat.card G = p * q := by
        have hfac_pq : (p * q).factorization = (Nat.card G).factorization := by
          ext r
          rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
            Nat.Prime.factorization hp, Nat.Prime.factorization hq, hfac r]
          split_ifs with h
          · rcases h with rfl | rfl
            · simp [hpq]
            · simp [hpq.symm]
          · obtain ⟨hrp, hrq⟩ := not_or.mp h
            simp [hrp, hrq]
        exact (Nat.factorization_inj (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
          hcard_pos.ne' hfac_pq).symm
      have hxy : Commute x y := Group.IsNilpotent.commute_of_orderOf_coprime (by
        rw [hx, hy]; exact (Nat.coprime_primes hp hq).mpr hpq)
      have hoxy : orderOf (x * y) = Nat.card G := by
        rw [orderOf_mul_of_commute_prime hp hq hpq hx hy hxy, hcard_eq]
      exact ⟨isCyclic_of_orderOf_eq_card (x * y) hoxy, p, q, hp, hq, hpq, hcard_eq⟩
  · rcases h with hpp | ⟨hcyc, p, q, hp, hq, hpq, hcard⟩
    · exact isPCG_of_isPrimePow_card hpp
    · exact isPCG_of_isCyclic_of_card_eq_mul hp hq hpq hcard

end Papers.arxiv_2106_14217
