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
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Papers.arxiv_2106_14217.EPPO

/-!
# Maximal cyclic subgroups and dihedral groups (Section 4)

Cameron–Manna–Mehatari, *On finite groups whose power graph is a cograph*, Section 4
(`main.tex:391–444`) and the remark after Theorem 1.2 (`main.tex:174–176`).

## Main declarations

- `isPCG_of_cyclic_subgroup`: if a cyclic subgroup `C` whose order is a prime power or a product
  of two distinct primes contains every element of order `p q` (`p, q` primes), then `G` is a
  power-cograph group.
- `thm_4_1`: **Theorem 4.1** (`t:maxcyclic`).
- `dihedral_isPCG_iff`: **Theorem 4.4**: `D_{2m}` is a power-cograph group iff `m` is a prime
  power or a product of two distinct primes.
- `not_isPCG_C12`, `isPCG_D12`: `C₁₂` is not a power-cograph group but the dihedral group of
  order `12` is, although both have the same Gruenberg–Kegel graph.
-/

public section

open Subgroup

namespace Papers.arxiv_2106_14217

variable {G : Type*} [Group G]

/-- A witness `(g, h)` of Theorem 3.1 is a pair of elements of orders `p r`, `p q`. -/
theorem not_isPCG_iff_exists [Finite G] :
    ¬IsPCG G ↔ ∃ (g h : G) (p q r : ℕ), IsCographWitness g h p q r :=
  thm_3_1.trans <| by simp only [isCographWitness_iff]

/-- A cyclic group of order a prime power or a product of two distinct primes has no
Theorem 3.1 witness. -/
theorem not_isCographWitness_of_isCyclic [Finite G] (C : Subgroup G) [IsCyclic C]
    (hC : (Nat.card C).IsPrimePowOrSemiprime) {g h : G} {p q r : ℕ} (hg : g ∈ C) (hh : h ∈ C) :
    ¬IsCographWitness g h p q r :=
  fun hw ↦ (hw.subgroup C hg hh).not_isPCG (isPCG_of_isCyclic_iff.mpr hC)

/-- If a cyclic subgroup `C` of order `1`, a prime power or a product of two distinct primes
contains every element whose order is a product of two primes, then `G` is a power-cograph
group. -/
theorem isPCG_of_cyclic_subgroup [Finite G] (C : Subgroup G) [IsCyclic C]
    (hC : (Nat.card C).IsPrimePowOrSemiprime)
    (h : ∀ g : G, ∀ p q : ℕ, p.Prime → q.Prime → orderOf g = p * q → g ∈ C) : IsPCG G := by
  by_contra hG
  obtain ⟨g, h', p, q, r, hw⟩ := not_isPCG_iff_exists.mp hG
  obtain ⟨hp, hq, hr, -, hg, hh, -⟩ := isCographWitness_iff.mp hw
  exact not_isCographWitness_of_isCyclic C hC (h g p r hp hr hg) (h h' p q hp hq hh) hw

/-- **Theorem 4.1, "only if" direction** (no hypothesis on intersections needed). In a finite
power-cograph group, every maximal cyclic subgroup has order a prime power or a product of two
distinct primes. -/
theorem IsPCG.card_isPrimePowOrSemiprime [Finite G] (hG : IsPCG G) {M : Subgroup G}
    (hM : Group.IsMaximalCyclicSubgroup M) : (Nat.card M).IsPrimePowOrSemiprime :=
  haveI := hM.isCyclic
  isPCG_of_isCyclic_iff.mp (hG.subgroup M)

/-- **Theorem 4.1** (`t:maxcyclic`). Let `G` be a finite group in which any two distinct maximal
cyclic subgroups intersect in the identity. Then `P(G)` is a cograph iff the order of every
maximal cyclic subgroup is a prime power or a product of two distinct primes. -/
theorem thm_4_1 [Finite G]
    (hG : ∀ M M' : Subgroup G, Group.IsMaximalCyclicSubgroup M →
      Group.IsMaximalCyclicSubgroup M' → M ≠ M' → M ⊓ M' = ⊥) :
    IsPCG G ↔ ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M →
      (Nat.card M).IsPrimePowOrSemiprime := by
  refine ⟨fun h M hM ↦ h.card_isPrimePowOrSemiprime hM, fun h ↦ ?_⟩
  by_contra hP
  obtain ⟨g, h', p, q, r, hw⟩ := not_isPCG_iff_exists.mp hP
  obtain ⟨M, hM, hgM⟩ := Group.exists_isMaximalCyclicSubgroup_le (Subgroup.isCyclic_zpowers g)
  obtain ⟨M', hM', hhM⟩ := Group.exists_isMaximalCyclicSubgroup_le (Subgroup.isCyclic_zpowers h')
  have hg : g ∈ M := hgM (mem_zpowers g)
  have hh : h' ∈ M' := hhM (mem_zpowers h')
  obtain ⟨hp, -, -, -, -, -, hgh, -⟩ := isCographWitness_iff.mp hw
  have hMM : M = M' := by
    by_contra hne
    have hmem : g ^ r ∈ M ⊓ M' := ⟨pow_mem hg r, hgh ▸ pow_mem hh q⟩
    rw [hG M M' hM hM' hne, mem_bot] at hmem
    have := hw.orderOf_pow_r
    rw [hmem, orderOf_one] at this
    exact hp.one_lt.ne this
  subst hMM
  have := hM.isCyclic
  exact not_isCographWitness_of_isCyclic M (h M hM) hg hh hw

/-- In `D_{2m}`, every element of order different from `2` is a rotation. -/
theorem mem_zpowers_r_one_of_orderOf_ne_two {m : ℕ} [NeZero m] {x : DihedralGroup m}
    (hx : orderOf x ≠ 2) : x ∈ zpowers (DihedralGroup.r 1) := by
  cases x with
  | r i =>
    exact mem_zpowers_iff.mpr ⟨(i.val : ℤ), by
      rw [zpow_natCast, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]⟩
  | sr i => exact absurd (DihedralGroup.orderOf_sr i) hx

/-- **Theorem 4.4.** The dihedral group `D_{2m}` of order `2m` is a power-cograph group iff `m` is
a prime power or a product of two distinct primes (or `m = 1`). -/
theorem dihedral_isPCG_iff {m : ℕ} [NeZero m] :
    IsPCG (DihedralGroup m) ↔ m.IsPrimePowOrSemiprime := by
  have hcard : Nat.card (zpowers (DihedralGroup.r 1 : DihedralGroup m)) = m := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  refine ⟨fun h ↦ hcard ▸ isPCG_of_isCyclic_iff.mp (h.subgroup _), fun h ↦ ?_⟩
  refine isPCG_of_cyclic_subgroup _ (hcard ▸ h) fun g p q hp hq hg ↦ ?_
  refine mem_zpowers_r_one_of_orderOf_ne_two fun h2 ↦ ?_
  have := hp.two_le
  have := hq.two_le
  rw [hg] at h2
  nlinarith

/-- The number `12` is neither a prime power nor a product of two distinct primes. -/
theorem not_isPrimePowOrSemiprime_twelve : ¬(12 : ℕ).IsPrimePowOrSemiprime :=
  (Nat.not_isPrimePowOrSemiprime_iff (by norm_num)).mpr
    (Or.inr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by norm_num⟩)

/-- The cyclic group `C₁₂` is not a power-cograph group (remark after Theorem 1.2). -/
theorem not_isPCG_C12 : ¬IsPCG (Multiplicative (ZMod 12)) := by
  rw [isPCG_of_isCyclic_iff, Nat.card_eq_fintype_card]
  exact not_isPrimePowOrSemiprime_twelve

/-- The dihedral group of order `12` is a power-cograph group (remark after Theorem 1.2). -/
theorem isPCG_D12 : IsPCG (DihedralGroup 6) :=
  dihedral_isPCG_iff.mpr (Or.inr (Or.inr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, rfl⟩))

/-- `C₁₂` and the dihedral group of order `12` have the same Gruenberg–Kegel graph on the same
prime set `{2, 3}`: both have elements of order `6 = 2 · 3`. -/
theorem hasGKEdge_C12_D12 :
    (∃ g : Multiplicative (ZMod 12), orderOf g = 2 * 3) ∧
      ∃ g : DihedralGroup 6, orderOf g = 2 * 3 := by
  refine ⟨⟨Multiplicative.ofAdd ((2 : ℕ) : ZMod 12), ?_⟩,
    ⟨DihedralGroup.r 1, DihedralGroup.orderOf_r_one⟩⟩
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe 2 (by norm_num)]
  norm_num

end Papers.arxiv_2106_14217
