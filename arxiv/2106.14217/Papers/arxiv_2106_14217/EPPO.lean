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

public import Papers.arxiv_2106_14217.Minimal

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

/-- In a cyclic group `⟨c⟩` of prime power order, any two elements are comparable for the power
relation. -/
theorem mem_zpowers_or_of_isPrimePow [Finite G] {c x y : G} (hc : IsPrimePow (orderOf c))
    (hx : x ∈ zpowers c) (hy : y ∈ zpowers c) : x ∈ zpowers y ∨ y ∈ zpowers x := by
  obtain ⟨p, k, hp, -, hpk⟩ := (isPrimePow_nat_iff _).mp hc
  have hx' : orderOf x ∣ p ^ k := by rw [hpk]; exact orderOf_dvd_of_mem_zpowers hx
  have hy' : orderOf y ∣ p ^ k := by rw [hpk]; exact orderOf_dvd_of_mem_zpowers hy
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hx'
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hy'
  rcases le_total i j with hij | hji
  · exact Or.inl (mem_zpowers_of_orderOf_dvd hx hy (by rw [hi, hj]; exact Nat.pow_dvd_pow p hij))
  · exact Or.inr (mem_zpowers_of_orderOf_dvd hy hx (by rw [hi, hj]; exact Nat.pow_dvd_pow p hji))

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

end Papers.arxiv_2106_14217
