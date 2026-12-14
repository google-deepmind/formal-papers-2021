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
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Defs
import Papers.arxiv_2106_14217.EPPO
import Mathlib.FieldTheory.Finite.Basic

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

section Semidirect

private theorem mulAut_multiplicative_zmod_apply {p : ℕ} [Fact p.Prime]
    (e : MulAut (Multiplicative (ZMod p))) :
    ∃ c : (ZMod p)ˣ, ∀ a : Multiplicative (ZMod p),
      e a = Multiplicative.ofAdd ((c : ZMod p) * Multiplicative.toAdd a) := by
  let a1 : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  have h1 : e a1 ≠ 1 := fun h ↦ by
    have : a1 = 1 := e.injective (h.trans (map_one e).symm)
    have h01 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd this
    exact one_ne_zero h01
  let c0 : ZMod p := Multiplicative.toAdd (e a1)
  have hc0 : c0 ≠ 0 := fun h ↦ h1 (by simpa [c0] using congrArg Multiplicative.ofAdd h)
  refine ⟨Units.mk0 c0 hc0, fun a ↦ ?_⟩
  have ha : a = a1 ^ (Multiplicative.toAdd a).val := by
    apply Multiplicative.toAdd.injective
    simp [a1]
  conv_lhs => rw [ha, map_pow]
  apply Multiplicative.toAdd.injective
  simp [c0, mul_comm]

theorem semidirect_pow_right_eq_one {p q m : ℕ} (hp : p.Prime) (_hq : q.Prime)
    (_hpq : p ≠ q) (φ : Multiplicative (ZMod (q ^ m)) →* MulAut (Multiplicative (ZMod p)))
    (hφ : Function.Injective φ) (a : Multiplicative (ZMod p))
    {b : Multiplicative (ZMod (q ^ m))} (hb : b ≠ 1) :
    (⟨a, b⟩ : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) ^ orderOf b = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := mulAut_multiplicative_zmod_apply (φ b)
  have hc1 : (c : ZMod p) ≠ 1 := by
    intro hc1
    have hφ1 : φ b = 1 := by
      ext x
      have hx := hc x
      rw [hc1, one_mul] at hx
      exact hx
    exact hb (hφ (hφ1.trans (map_one φ).symm))
  have hφk : ∀ j : ℕ, ∀ x : Multiplicative (ZMod p),
      (φ (b ^ j)) x = Multiplicative.ofAdd ((c : ZMod p) ^ j * Multiplicative.toAdd x) := by
    intro j x
    rw [map_pow]
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [pow_succ', MulAut.mul_apply, hc, ihj]
      simp [pow_succ', mul_assoc]
  have hc_pow : (c : ZMod p) ^ orderOf b = 1 := by
    have hφb : φ (b ^ orderOf b) = 1 := by rw [pow_orderOf_eq_one, map_one]
    have hx := congrArg (fun e ↦ Multiplicative.toAdd (e (Multiplicative.ofAdd 1))) hφb
    rw [hφk, toAdd_ofAdd, toAdd_ofAdd, mul_one] at hx
    simpa using hx
  have hsum : ∑ i ∈ Finset.range (orderOf b), (c : ZMod p) ^ i = 0 := by
    have hmul : ((c : ZMod p) - 1) * ∑ i ∈ Finset.range (orderOf b), (c : ZMod p) ^ i = 0 := by
      rw [mul_comm, geom_sum_mul, hc_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc1)
  have hpow_mk : ∀ k : ℕ,
      (⟨a, b⟩ : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) ^ k =
        ⟨Multiplicative.ofAdd
          ((∑ i ∈ Finset.range k, (c : ZMod p) ^ i) * Multiplicative.toAdd a), b ^ k⟩ := by
    intro k
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih, SemidirectProduct.mul_def]
      ext
      · dsimp only
        rw [hφk, Finset.sum_range_succ, add_mul]
        apply Multiplicative.toAdd.injective
        simp
      · dsimp only
        rw [pow_succ]
  rw [hpow_mk, hsum, zero_mul, pow_orderOf_eq_one]
  rfl

/-- Every element of a faithful semidirect product `C_p ⋊ C_{q^m}` has order `1`, `p`, or a
power of `q`. In particular, it is an EPPO group. -/
theorem isEPPO_semidirect_prime_primePow {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (φ : Multiplicative (ZMod (q ^ m)) →* MulAut (Multiplicative (ZMod p)))
    (hφ : Function.Injective φ) :
    IsEPPO (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero m hq.ne_zero⟩
  rw [isEPPO_iff]
  intro ⟨a, b⟩ hx
  by_cases hb : b = 1
  · subst hb
    have ha : a ≠ 1 := fun h ↦ hx (by subst h; rfl)
    have hord : orderOf (⟨a, 1⟩ :
        Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) = orderOf a := by
      simpa using orderOf_injective (SemidirectProduct.inl (φ := φ))
        SemidirectProduct.inl_injective a
    have hcard : orderOf a = p := by
      have hdvd : orderOf a ∣ p := by
        simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard a
      exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left (fun h ↦ ha (orderOf_eq_one_iff.mp h))
    rw [hord, hcard]
    exact hp.isPrimePow
  · have hdvd1 : orderOf (⟨a, b⟩ :
        Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) ∣ orderOf b :=
      orderOf_dvd_of_pow_eq_one (semidirect_pow_right_eq_one hp hq hpq φ hφ a hb)
    have hdvd2 : orderOf b ∣ q ^ m := by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard b
    have hdvd : orderOf (⟨a, b⟩ :
        Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) ∣ q ^ m :=
      hdvd1.trans hdvd2
    rw [Nat.dvd_prime_pow hq] at hdvd
    obtain ⟨k, -, hk⟩ := hdvd
    rcases k with _ | k
    · exact absurd (orderOf_eq_one_iff.mp (by simpa using hk)) hx
    · exact hk ▸ hq.isPrimePow.pow (Nat.succ_ne_zero k)

/-- **Theorem 4.3** (`main.tex:428–430`). Let `p` and `q < p` be primes and `G` be a faithful
semidirect product of `C_p` by `C_{q^m}`. Then `P(G)` is a cograph. -/
theorem thm_4_3 {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (φ : Multiplicative (ZMod (q ^ m)) →* MulAut (Multiplicative (ZMod p)))
    (hφ : Function.Injective φ) :
    IsPCG (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero m hq.ne_zero⟩
  have : Finite (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) :=
    Finite.of_equiv (Multiplicative (ZMod p) × Multiplicative (ZMod (q ^ m)))
      ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ (x.left, x.right), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact thm_1_2_pcg (isEPPO_semidirect_prime_primePow hp hq hqp.ne' φ hφ)

end Semidirect

end Papers.arxiv_2106_14217
