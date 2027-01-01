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
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Data.ZMod.Defs
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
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
- `Frobenius7`, `example_4_5`: **Example 4.5**: the Frobenius group `F₇ = C₇ ⋊ C₆` of order `42`
  is a power-cograph group with an element of order `6` and Fitting subgroup `C₇`.
- `not_isPCG_heisenberg3_semidirect_C2`: **Example 4.6 (counterexample)**: no semidirect product
  `H₃ ⋊ C₂` of the Heisenberg group of order `27` by `C₂` is a power-cograph group.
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

section SolvableExamples

/-- The faithful action of `C₆` on `C₇` sending the generator to multiplication by `3 ∈ (ZMod 7)ˣ`.
-/
@[expose] def frobenius7Aut :
    Multiplicative (ZMod 6) →* MulAut (Multiplicative (ZMod 7)) where
  toFun k :=
    { toFun := fun a ↦ Multiplicative.ofAdd ((3 : ZMod 7) ^ (Multiplicative.toAdd k).val *
        Multiplicative.toAdd a)
      invFun := fun a ↦ Multiplicative.ofAdd ((5 : ZMod 7) ^ (Multiplicative.toAdd k).val *
        Multiplicative.toAdd a)
      left_inv := fun a ↦ by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, ← mul_assoc, ← mul_pow]
        have h15 : (5 : ZMod 7) * 3 = 1 := by decide
        rw [h15, one_pow, one_mul]
      right_inv := fun a ↦ by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, ← mul_assoc, ← mul_pow]
        have h15 : (3 : ZMod 7) * 5 = 1 := by decide
        rw [h15, one_pow, one_mul]
      map_mul' := fun a b ↦ by
        apply Multiplicative.toAdd.injective
        simp [mul_add] }
  map_one' := by
    ext a
    simp
  map_mul' := fun k₁ k₂ ↦ by
    ext a
    change Multiplicative.toAdd (Multiplicative.ofAdd
      ((3 : ZMod 7) ^ (Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂).val *
        Multiplicative.toAdd a)) =
      Multiplicative.toAdd (Multiplicative.ofAdd
        ((3 : ZMod 7) ^ (Multiplicative.toAdd k₁).val *
          ((3 : ZMod 7) ^ (Multiplicative.toAdd k₂).val * Multiplicative.toAdd a)))
    simp only [toAdd_ofAdd, ← mul_assoc, ← pow_add]
    have hpow : (3 : ZMod 7) ^ (Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂).val =
        (3 : ZMod 7) ^ ((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) := by
      rw [ZMod.val_add]
      have h36 : (3 : ZMod 7) ^ 6 = 1 := by decide
      have hdiv := Nat.div_add_mod
        ((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) 6
      conv_rhs => rw [← hdiv, pow_add, pow_mul, h36, one_pow, one_mul]
    rw [hpow]

/-- The Frobenius group `F₇ = C₇ ⋊ C₆` of order `42` (`Example 4.5`, `main.tex:479–481`). -/
abbrev Frobenius7 : Type :=
  Multiplicative (ZMod 7) ⋊[frobenius7Aut] Multiplicative (ZMod 6)

private theorem frobenius7_pow (a : Multiplicative (ZMod 7)) (b : Multiplicative (ZMod 6))
    (k : ℕ) :
    (⟨a, b⟩ : Frobenius7) ^ k =
      ⟨Multiplicative.ofAdd
        ((∑ i ∈ Finset.range k, ((3 : ZMod 7) ^ (Multiplicative.toAdd b).val) ^ i) *
          Multiplicative.toAdd a), b ^ k⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih, SemidirectProduct.mul_def]
    ext
    · dsimp only
      have hact : ∀ j : ℕ, ∀ x : Multiplicative (ZMod 7),
          (frobenius7Aut (b ^ j)) x = Multiplicative.ofAdd
            (((3 : ZMod 7) ^ (Multiplicative.toAdd b).val) ^ j * Multiplicative.toAdd x) := by
        intro j x
        induction j with
        | zero => simp
        | succ j ihj =>
          rw [pow_succ', map_mul, MulAut.mul_apply, ihj]
          apply Multiplicative.toAdd.injective
          simp [frobenius7Aut, pow_succ', mul_assoc]
      rw [hact, Finset.sum_range_succ, add_mul]
      apply Multiplicative.toAdd.injective
      simp
    · dsimp only
      rw [pow_succ]

private theorem zmod7_three_pow_six : (3 : ZMod 7) ^ 6 = 1 := by decide

private theorem zmod7_three_pow_ne_one {n : ℕ} (h0 : n ≠ 0) (h6 : n < 6) :
    (3 : ZMod 7) ^ n ≠ 1 := by
  interval_cases n
  · exact absurd rfl h0
  all_goals decide

private theorem frobenius7_orderOf_of_right_ne_one (a : Multiplicative (ZMod 7))
    {b : Multiplicative (ZMod 6)} (hb : b ≠ 1) :
    orderOf (⟨a, b⟩ : Frobenius7) = orderOf b := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hc1 : (3 : ZMod 7) ^ (Multiplicative.toAdd b).val ≠ 1 :=
    zmod7_three_pow_ne_one
      (fun h0 ↦ hb (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0)))
      (ZMod.val_lt _)
  have hc_pow : ((3 : ZMod 7) ^ (Multiplicative.toAdd b).val) ^ orderOf b = 1 := by
    have hord : ((Multiplicative.toAdd b).val * orderOf b) % 6 = 0 := by
      have h1 : b ^ orderOf b = 1 := pow_orderOf_eq_one b
      have h2 : orderOf b • Multiplicative.toAdd b = (0 : ZMod 6) := by
        simpa only [toAdd_pow, toAdd_one] using congrArg Multiplicative.toAdd h1
      have h3 : (orderOf b * (Multiplicative.toAdd b).val) % 6 = 0 := by
        have h4 := congrArg ZMod.val h2
        rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, ZMod.val_zero, Nat.mod_mul_mod] at h4
        exact h4
      rwa [mul_comm] at h3
    rw [← pow_mul]
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hord
    rw [ht, pow_mul, zmod7_three_pow_six, one_pow]
  have hsum : ∑ i ∈ Finset.range (orderOf b),
      ((3 : ZMod 7) ^ (Multiplicative.toAdd b).val) ^ i = 0 := by
    have hmul : ((3 : ZMod 7) ^ (Multiplicative.toAdd b).val - 1) *
        ∑ i ∈ Finset.range (orderOf b),
          ((3 : ZMod 7) ^ (Multiplicative.toAdd b).val) ^ i = 0 := by
      rw [mul_comm, geom_sum_mul, hc_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc1)
  apply dvd_antisymm
  · refine orderOf_dvd_of_pow_eq_one ?_
    rw [frobenius7_pow, hsum, zero_mul, pow_orderOf_eq_one]
    rfl
  · exact orderOf_dvd_of_pow_eq_one (by
      have h := congrArg (SemidirectProduct.rightHom (φ := frobenius7Aut))
        (pow_orderOf_eq_one (⟨a, b⟩ : Frobenius7))
      simpa only [map_pow, map_one, SemidirectProduct.rightHom_eq_right] using h)

/-- **Example 4.5** (`main.tex:479–481`). The Frobenius group `F₇ = C₇ ⋊ C₆` has order `42`,
is a power-cograph group, contains an element of order `6`, and its Fitting subgroup (unique
largest normal nilpotent subgroup) is `C₇ = SemidirectProduct.inl.range`. -/
theorem example_4_5 :
    Nat.card Frobenius7 = 42 ∧
      IsPCG Frobenius7 ∧
      (∃ g : Frobenius7, orderOf g = 6) ∧
      (SemidirectProduct.inl (φ := frobenius7Aut)).range.Normal ∧
      Group.IsNilpotent (SemidirectProduct.inl (φ := frobenius7Aut)).range ∧
      ∀ N : Subgroup Frobenius7, N.Normal → Group.IsNilpotent N →
        N ≤ (SemidirectProduct.inl (φ := frobenius7Aut)).range := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Finite Frobenius7 :=
    Finite.of_equiv (Multiplicative (ZMod 7) × Multiplicative (ZMod 6))
      ⟨fun x ↦ ⟨x.fst, x.snd⟩, fun x ↦ (x.left, x.right),
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hcard : Nat.card Frobenius7 = 42 := by
    rw [Nat.card_congr (⟨fun x : Frobenius7 ↦ (x.left, x.right),
      fun p ↦ ⟨p.fst, p.snd⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ :
      Frobenius7 ≃ Multiplicative (ZMod 7) × Multiplicative (ZMod 6)),
      Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  have hpcg : IsPCG Frobenius7 := by
    by_contra hnot
    obtain ⟨g, h, p, q, r, hp, hq, hr, hpq, hog, hoh, hgh, hcond⟩ := thm_3_1.mp hnot
    have hright_ne : ∀ x : Frobenius7, ∀ u v : ℕ, u.Prime → v.Prime → orderOf x = u * v →
        x.right ≠ 1 := by
      intro ⟨a, b⟩ u v hu hv ho hb1
      subst hb1
      have hord_a : orderOf (⟨a, 1⟩ : Frobenius7) = orderOf a := by
        simpa using orderOf_injective (SemidirectProduct.inl (φ := frobenius7Aut))
          SemidirectProduct.inl_injective a
      have hdvd7 : orderOf a ∣ 7 := by
        simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard a
      rw [hord_a] at ho
      have h7 : u * v ∣ 7 := ho ▸ hdvd7
      have hu2 := hu.two_le
      have hv2 := hv.two_le
      have hle := Nat.le_of_dvd (by decide) h7
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7 with h1 | h7'
      · nlinarith
      · have h7dvd : 7 ∣ u * v := ⟨1, by rw [mul_one, h7']⟩
        rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp h7dvd with h | h
        · have := Nat.le_of_dvd hu.pos h; nlinarith
        · have := Nat.le_of_dvd hv.pos h; nlinarith
    have hg_ne : g.right ≠ 1 := hright_ne g p r hp hr hog
    have hh_ne : h.right ≠ 1 := hright_ne h p q hp hq hoh
    have hgo6 : orderOf g = 6 := by
      have hdvd : orderOf g ∣ 6 := by
        rw [show g = ⟨g.left, g.right⟩ from rfl, frobenius7_orderOf_of_right_ne_one _ hg_ne]
        simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard g.right
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hp2 := hp.two_le
      have hr2 := hr.two_le
      have h4 : 4 ≤ orderOf g := by rw [hog]; nlinarith
      rcases (show orderOf g = 4 ∨ orderOf g = 5 ∨ orderOf g = 6 by omega) with h4' | h5' | h6'
      · rw [h4'] at hdvd; exact absurd hdvd (by decide)
      · rw [h5'] at hdvd; exact absurd hdvd (by decide)
      · exact h6'
    have hho6 : orderOf h = 6 := by
      have hdvd : orderOf h ∣ 6 := by
        rw [show h = ⟨h.left, h.right⟩ from rfl, frobenius7_orderOf_of_right_ne_one _ hh_ne]
        simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard h.right
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have h4 : 4 ≤ orderOf h := by rw [hoh]; nlinarith
      rcases (show orderOf h = 4 ∨ orderOf h = 5 ∨ orderOf h = 6 by omega) with h4' | h5' | h6'
      · rw [h4'] at hdvd; exact absurd hdvd (by decide)
      · rw [h5'] at hdvd; exact absurd hdvd (by decide)
      · exact h6'
    -- Show `g` and `h` fix the same point `u ∈ ZMod 7`, hence lie in the same conjugate of `C₆`.
    have hfix_eq : ∀ (x : Frobenius7) (k : ℕ),
        x.right ≠ 1 → x.right ^ k ≠ 1 →
        (Multiplicative.toAdd (x ^ k).left) *
          ((3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val - 1) =
        (Multiplicative.toAdd x.left) *
          ((3 : ZMod 7) ^ (Multiplicative.toAdd (x ^ k).right).val - 1) := by
      intro ⟨a, b⟩ k _ _
      rw [frobenius7_pow]
      dsimp only
      rw [toAdd_ofAdd]
      have hcpow : (3 : ZMod 7) ^ (Multiplicative.toAdd (b ^ k)).val =
          ((3 : ZMod 7) ^ (Multiplicative.toAdd b).val) ^ k := by
        rw [← pow_mul]
        have hval : (Multiplicative.toAdd (b ^ k)).val =
            (k * (Multiplicative.toAdd b).val) % 6 := by
          have : Multiplicative.toAdd (b ^ k) = (k : ZMod 6) * Multiplicative.toAdd b := by
            simp
          rw [this, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
        rw [hval, mul_comm (Multiplicative.toAdd b).val k]
        have h36 : (3 : ZMod 7) ^ 6 = 1 := zmod7_three_pow_six
        have hdiv := Nat.div_add_mod (k * (Multiplicative.toAdd b).val) 6
        conv_rhs => rw [← hdiv, pow_add, pow_mul, h36, one_pow, one_mul]
      rw [hcpow, mul_right_comm, geom_sum_mul, mul_comm]
    have hgr_ne : (g ^ r).right ≠ 1 := by
      intro h1
      have hgr_ord : orderOf (g ^ r) = p :=
        orderOf_pow_eq_div hog hr.ne_zero (dvd_mul_left r p) ▸
          (Nat.mul_div_cancel _ hr.pos ▸ rfl)
      have hgr_right : orderOf (g ^ r) = orderOf (g ^ r).left := by
        have heq : g ^ r = SemidirectProduct.inl (g ^ r).left :=
          SemidirectProduct.ext rfl h1
        rw [heq]
        simpa using orderOf_injective (SemidirectProduct.inl (φ := frobenius7Aut))
          SemidirectProduct.inl_injective (g ^ r).left
      have hdvd7 : p ∣ 7 := by
        rw [← hgr_ord, hgr_right]
        simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard (g ^ r).left
      have hp_le6 : p ≤ 6 := by
        have := hr.two_le; nlinarith
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd7 with h1' | h7'
      · exact hp.ne_one h1'
      · omega
    have hhq_ne : (h ^ q).right ≠ 1 := hgh ▸ hgr_ne
    have hcg_ne : (3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1 ≠ 0 :=
      sub_ne_zero.mpr (zmod7_three_pow_ne_one
        (fun h0 ↦ hg_ne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0)))
        (ZMod.val_lt _))
    have hch_ne : (3 : ZMod 7) ^ (Multiplicative.toAdd h.right).val - 1 ≠ 0 :=
      sub_ne_zero.mpr (zmod7_three_pow_ne_one
        (fun h0 ↦ hh_ne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0)))
        (ZMod.val_lt _))
    have hcgr_ne : (3 : ZMod 7) ^ (Multiplicative.toAdd (g ^ r).right).val - 1 ≠ 0 :=
      sub_ne_zero.mpr (zmod7_three_pow_ne_one
        (fun h0 ↦ hgr_ne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0)))
        (ZMod.val_lt _))
    have hgr_right_eq : (g ^ r).right = g.right ^ r := by
      simpa using map_pow (SemidirectProduct.rightHom (φ := frobenius7Aut)) g r
    have hhq_right_eq : (h ^ q).right = h.right ^ q := by
      simpa using map_pow (SemidirectProduct.rightHom (φ := frobenius7Aut)) h q
    have hfg := hfix_eq g r hg_ne (hgr_right_eq ▸ hgr_ne)
    have hfh := hfix_eq h q hh_ne (hhq_right_eq ▸ hhq_ne)
    rw [← hgh] at hfh
    let u : ZMod 7 := Multiplicative.toAdd g.left *
      ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1)⁻¹
    have hu_g : Multiplicative.toAdd g.left =
        u * ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1) := by
      simp [u, mul_assoc, inv_mul_cancel₀ hcg_ne]
    have hu_h : Multiplicative.toAdd h.left =
        u * ((3 : ZMod 7) ^ (Multiplicative.toAdd h.right).val - 1) := by
      have hmul_eq : Multiplicative.toAdd h.left *
            ((3 : ZMod 7) ^ (Multiplicative.toAdd (g ^ r).right).val - 1) *
            ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1) =
          Multiplicative.toAdd g.left *
            ((3 : ZMod 7) ^ (Multiplicative.toAdd (g ^ r).right).val - 1) *
            ((3 : ZMod 7) ^ (Multiplicative.toAdd h.right).val - 1) := by
        calc _ = (Multiplicative.toAdd (g ^ r).left *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd h.right).val - 1)) *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1) := by rw [← hfh]
          _ = (Multiplicative.toAdd (g ^ r).left *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1)) *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd h.right).val - 1) := by ring
          _ = _ := by rw [hfg]
      have hcancel := mul_right_cancel₀ hcgr_ne (by
        calc Multiplicative.toAdd h.left *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1) *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd (g ^ r).right).val - 1)
            = Multiplicative.toAdd h.left *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd (g ^ r).right).val - 1) *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1) := by ring
          _ = Multiplicative.toAdd g.left *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd h.right).val - 1) *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd (g ^ r).right).val - 1) := by
                rw [hmul_eq]; ring)
      calc Multiplicative.toAdd h.left
          = (Multiplicative.toAdd h.left *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1)) *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hcg_ne, mul_one]
        _ = (Multiplicative.toAdd g.left *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd h.right).val - 1)) *
              ((3 : ZMod 7) ^ (Multiplicative.toAdd g.right).val - 1)⁻¹ := by rw [hcancel]
        _ = u * ((3 : ZMod 7) ^ (Multiplicative.toAdd h.right).val - 1) := by
            simp only [u]; ring
    let t : Frobenius7 := SemidirectProduct.inl (Multiplicative.ofAdd (-u))
    let C : Subgroup Frobenius7 :=
      (SemidirectProduct.inr (φ := frobenius7Aut)).range.map (MulAut.conj t).toMonoidHom
    have hCcyc : IsCyclic C := by
      have hinr_cyc : IsCyclic (SemidirectProduct.inr (φ := frobenius7Aut)).range :=
        isCyclic_of_surjective _
          (SemidirectProduct.inr (φ := frobenius7Aut)).rangeRestrict_surjective
      exact isCyclic_of_surjective
        ((MulAut.conj t).toMonoidHom.subgroupMap (SemidirectProduct.inr (φ := frobenius7Aut)).range)
        ((MulAut.conj t).toMonoidHom.subgroupMap_surjective _)
    have hCcard : Nat.card C = 6 := by
      have hinr_card : Nat.card (SemidirectProduct.inr (φ := frobenius7Aut)).range = 6 := by
        have hinj : Function.Injective
            (SemidirectProduct.inr (φ := frobenius7Aut)).rangeRestrict := fun a b h ↦
          SemidirectProduct.inr_injective (congrArg Subtype.val h)
        rw [Nat.card_congr (Equiv.ofBijective _
          ⟨hinj, (SemidirectProduct.inr (φ := frobenius7Aut)).rangeRestrict_surjective⟩).symm,
          Nat.card_eq_fintype_card]
        decide
      have hmap_eq : Nat.card C = Nat.card (SemidirectProduct.inr (φ := frobenius7Aut)).range :=
        Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj t).injective).toEquiv.symm
      exact hmap_eq.trans hinr_card
    have hmemC : ∀ x : Frobenius7,
        Multiplicative.toAdd x.left =
          u * ((3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val - 1) → x ∈ C := by
      intro ⟨a, b⟩ hx
      refine ⟨SemidirectProduct.inr b, ⟨b, rfl⟩, ?_⟩
      change t * SemidirectProduct.inr b * t⁻¹ = ⟨a, b⟩
      rw [mul_inv_eq_iff_eq_mul]
      apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        change -u + (3 : ZMod 7) ^ (0 : ZMod 6).val * 0 =
          Multiplicative.toAdd a + (3 : ZMod 7) ^ (Multiplicative.toAdd b).val * (-u)
        rw [hx]
        ring
      · change (1 : Multiplicative (ZMod 6)) * b = b * 1
        rw [one_mul, mul_one]
    have hC_sp : (Nat.card C).IsPrimePowOrSemiprime := by
      rw [hCcard]
      exact Nat.isPrimePowOrSemiprime_mul_of_prime Nat.prime_two Nat.prime_three
    exact not_isCographWitness_of_isCyclic C hC_sp (hmemC g hu_g) (hmemC h hu_h)
      (isCographWitness_iff.mpr ⟨hp, hq, hr, hpq, hog, hoh, hgh, hcond⟩)
  have hord6 : ∃ g : Frobenius7, orderOf g = 6 := by
    refine ⟨SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 6)), ?_⟩
    rw [show SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 6)) =
        (⟨1, Multiplicative.ofAdd (1 : ZMod 6)⟩ : Frobenius7) from rfl,
      frobenius7_orderOf_of_right_ne_one 1 (by decide)]
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hnorm : (SemidirectProduct.inl (φ := frobenius7Aut)).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact MonoidHom.normal_ker _
  have hnilp : Group.IsNilpotent (SemidirectProduct.inl (φ := frobenius7Aut)).range := by
    have hcomm : CommGroup (SemidirectProduct.inl (φ := frobenius7Aut)).range :=
      { mul_comm := fun u v ↦ by
          rcases u with ⟨_, a, rfl⟩
          rcases v with ⟨_, b, rfl⟩
          apply Subtype.ext
          change SemidirectProduct.inl a * SemidirectProduct.inl b =
            SemidirectProduct.inl b * SemidirectProduct.inl a
          rw [← map_mul, ← map_mul, mul_comm] }
    exact inferInstance
  refine ⟨hcard, hpcg, hord6, hnorm, hnilp, fun N hNnorm hNnilp x hx ↦ ?_⟩
  by_contra hnot_inl
  have hx_ne : x.right ≠ 1 := fun h1 ↦ hnot_inl ⟨x.left, SemidirectProduct.ext rfl h1.symm⟩
  have hc_ne : (3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val ≠ 1 :=
    zmod7_three_pow_ne_one
      (fun h0 ↦ hx_ne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0)))
      (ZMod.val_lt _)
  let a1 : Frobenius7 := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7))
  have hcomm_in : x * (a1 * x⁻¹ * a1⁻¹) ∈ N :=
    N.mul_mem hx (hNnorm.conj_mem x⁻¹ (N.inv_mem hx) a1)
  have hcomm_eq : x * (a1 * x⁻¹ * a1⁻¹) =
      SemidirectProduct.inl (Multiplicative.ofAdd
        ((3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val - 1)) := by
    have hconj : x * a1 * x⁻¹ = SemidirectProduct.inl
        (Multiplicative.ofAdd ((3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val)) := by
      rw [mul_inv_eq_iff_eq_mul]
      apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd x.left +
            (3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val * 1 =
          (3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val +
            (3 : ZMod 7) ^ (0 : ZMod 6).val * Multiplicative.toAdd x.left
        simp [add_comm]
      · change x.right * 1 = 1 * x.right
        rw [mul_one, one_mul]
    calc x * (a1 * x⁻¹ * a1⁻¹) = (x * a1 * x⁻¹) * a1⁻¹ := by group
      _ = SemidirectProduct.inl
            (Multiplicative.ofAdd ((3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val)) *
          SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7))⁻¹ := by
            rw [hconj, map_inv]
      _ = _ := by
            rw [← map_mul]
            congr 1
            apply Multiplicative.toAdd.injective
            simp [sub_eq_add_neg]
  have hinl_gen : SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7)) ∈ N := by
    rw [hcomm_eq] at hcomm_in
    let d : ZMod 7 := (3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val - 1
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hc_ne
    have hd_pow : (SemidirectProduct.inl (φ := frobenius7Aut) (Multiplicative.ofAdd d)) ^
        (d⁻¹).val = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7)) := by
      rw [← map_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hd_ne]
    exact hd_pow ▸ N.pow_mem hcomm_in (d⁻¹).val
  have ha1_ord : orderOf (⟨a1, hinl_gen⟩ : N) = 7 := by
    rw [Subgroup.orderOf_mk]
    have h1 : orderOf a1 = orderOf (Multiplicative.ofAdd (1 : ZMod 7)) := by
      simpa [a1] using orderOf_injective (SemidirectProduct.inl (φ := frobenius7Aut))
        SemidirectProduct.inl_injective (Multiplicative.ofAdd (1 : ZMod 7))
    rw [h1, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hx_ord_dvd6 : orderOf (⟨x, hx⟩ : N) ∣ 6 := by
    rw [Subgroup.orderOf_mk, show x = ⟨x.left, x.right⟩ from rfl,
      frobenius7_orderOf_of_right_ne_one _ hx_ne]
    simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard x.right
  have hx_ord_ne1 : orderOf (⟨x, hx⟩ : N) ≠ 1 := by
    intro h1
    have hx1 : (⟨x, hx⟩ : N) = 1 := orderOf_eq_one_iff.mp h1
    exact hx_ne (congrArg (fun u : N ↦ u.val.right) hx1)
  have hN_pcg : IsPCG N := hpcg.subgroup N
  have hN_ntriv : Nontrivial N := ⟨⟨⟨a1, hinl_gen⟩, 1, fun h ↦ by
    have := congrArg orderOf h; rw [ha1_ord, orderOf_one] at this; omega⟩⟩
  have hN_cyc : IsCyclic N := by
    rcases (thm_1_1 (G := N)).mp hN_pcg with hpp | ⟨hcyc, -⟩
    · exfalso
      obtain ⟨q, k, hq, -, hcardN⟩ := (isPrimePow_nat_iff _).mp hpp
      have h7N : 7 ∣ q ^ k := by
        have h7 := orderOf_dvd_natCard (⟨a1, hinl_gen⟩ : N)
        rw [ha1_ord, ← hcardN] at h7
        exact h7
      have hq7 : q = 7 := (hq.dvd_iff_eq (by decide)).mp
        ((by decide : Nat.Prime 7).dvd_of_dvd_pow h7N)
      subst hq7
      have hxN : orderOf (⟨x, hx⟩ : N) ∣ 7 ^ k := hcardN ▸ orderOf_dvd_natCard (⟨x, hx⟩ : N)
      obtain ⟨r, hr, hrx⟩ := Nat.exists_prime_and_dvd hx_ord_ne1
      have hr7 : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp
        (hr.dvd_of_dvd_pow (hrx.trans hxN))
      have hr6 : 7 ∣ 6 := hr7 ▸ hrx.trans hx_ord_dvd6
      exact absurd hr6 (by decide)
    · exact hcyc
  have hcomm_ax : Commute (⟨a1, hinl_gen⟩ : N) ⟨x, hx⟩ :=
    IsCyclic.commGroup.mul_comm _ _
  have hcomm_val : a1 * x = x * a1 := congrArg Subtype.val hcomm_ax.eq
  have hleft : (1 : ZMod 7) + Multiplicative.toAdd x.left =
      Multiplicative.toAdd x.left + (3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val := by
    have hl := congrArg (fun u : Frobenius7 ↦ Multiplicative.toAdd u.left) hcomm_val
    change (1 : ZMod 7) + (3 : ZMod 7) ^ (0 : ZMod 6).val * Multiplicative.toAdd x.left =
      Multiplicative.toAdd x.left + (3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val * 1 at hl
    simpa using hl
  have h1eq : (1 : ZMod 7) = (3 : ZMod 7) ^ (Multiplicative.toAdd x.right).val :=
    add_left_cancel (by rw [add_comm] at hleft; exact hleft)
  exact hc_ne h1eq.symm

private abbrev H3 : Type := TauCeti.HeisenbergGroup (ZMod 3)

/-- **Example 4.6 (counterexample)** (`main.tex:482–484`). No semidirect product
`H₃ ⋊[φ] C₂` of the Heisenberg group of order `27` over `𝔽₃` by `C₂` is a power-cograph group. -/
theorem not_isPCG_heisenberg3_semidirect_C2
    (φ : Multiplicative (ZMod 2) →* MulAut (TauCeti.HeisenbergGroup (ZMod 3))) :
    ¬IsPCG (TauCeti.HeisenbergGroup (ZMod 3) ⋊[φ] Multiplicative (ZMod 2)) := by
  let G := H3 ⋊[φ] Multiplicative (ZMod 2)
  have : Finite G :=
    Finite.of_equiv (H3 × Multiplicative (ZMod 2))
      ⟨fun x ↦ ⟨x.fst, x.snd⟩, fun x ↦ (x.left, x.right),
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let τ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hτ2 : τ ^ 2 = 1 := by decide
  have hτne : τ ≠ 1 := by decide
  let f : MulAut H3 := φ τ
  have hf2 : ∀ a : H3, f (f a) = a := fun a ↦ by
    have h1 : f * f = 1 := by
      dsimp only [f]
      rw [← map_mul, ← sq, hτ2, map_one]
    exact congrArg (fun e : MulAut H3 ↦ e a) h1
  have hH_pow3 : ∀ a : H3, a ^ 3 = 1 := fun a ↦ by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    have h3 : (3 : ZMod 3) = 0 := by decide
    ext <;> simp [h3]
  have hH_ord3 : ∀ a : H3, a ≠ 1 → orderOf a = 3 := fun a ha ↦
    orderOf_eq_prime (hH_pow3 a) ha
  have hord_inl : ∀ a : H3, a ≠ 1 → orderOf (SemidirectProduct.inl (φ := φ) a) = 3 := fun a ha ↦ by
    rw [orderOf_injective (SemidirectProduct.inl (φ := φ)) SemidirectProduct.inl_injective a]
    exact hH_ord3 a ha
  have hord_inv : ∀ y : H3, f y = y⁻¹ → orderOf (⟨y, τ⟩ : G) = 2 := fun y hy ↦ by
    refine orderOf_eq_prime ?_ (fun h1 ↦ hτne (congrArg SemidirectProduct.right h1))
    rw [sq]
    apply SemidirectProduct.ext
    · change y * f y = 1
      rw [hy, mul_inv_cancel]
    · change τ * τ = 1
      rw [← sq, hτ2]
  have hcomm_inl_inv : ∀ u y : H3, f u = u → Commute u y →
      Commute (SemidirectProduct.inl (φ := φ) u) (⟨y, τ⟩ : G) := fun u y hfu huy ↦ by
    change SemidirectProduct.inl (φ := φ) u * ⟨y, τ⟩ = ⟨y, τ⟩ * SemidirectProduct.inl (φ := φ) u
    apply SemidirectProduct.ext
    · change u * (φ 1) y = y * f u
      rw [map_one, MulAut.one_apply, hfu, huy.eq]
    · change 1 * τ = τ * 1
      rw [one_mul, mul_one]
  have hnot_zpowers_inv : ∀ y : H3, y ≠ 1 →
      (⟨y, τ⟩ : G) ∉ zpowers (⟨1, τ⟩ : G) := fun y hy hmem ↦ by
    have ht1_sq : (⟨1, τ⟩ : G) ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat, sq]
      apply SemidirectProduct.ext
      · change 1 * f 1 = 1; simp
      · change τ * τ = 1; rw [← sq, hτ2]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem
    have hmod : (⟨1, τ⟩ : G) ^ k = (⟨1, τ⟩ : G) ^ (k % (2 : ℤ)).toNat := by
      have hdiv := Int.mul_ediv_add_emod k 2
      conv_lhs => rw [← hdiv, zpow_add, zpow_mul, ht1_sq, one_zpow, one_mul]
      have hnn : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    rw [hmod] at hk
    have hlt : (k % (2 : ℤ)).toNat < 2 := by
      have h1 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
      omega
    interval_cases (k % (2 : ℤ)).toNat
    · exact hτne (congrArg SemidirectProduct.right hk).symm
    · exact hy (by simpa using (congrArg SemidirectProduct.left hk).symm)
  let z : H3 := ⟨0, 0, 1⟩
  have hz_ne : z ≠ 1 := fun h ↦ absurd (congrArg TauCeti.HeisenbergGroup.z h) (by decide)
  have hz_cent : ∀ a : H3, Commute z a := fun a ↦ by
    change z * a = a * z
    ext
    · rw [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_x]; exact add_comm _ _
    · rw [TauCeti.HeisenbergGroup.mul_y, TauCeti.HeisenbergGroup.mul_y]; exact add_comm _ _
    · rw [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.mul_z]
      simp only [z, zero_mul, mul_zero, add_zero]; exact add_comm _ _
  by_cases hfz : f z = z
  · by_cases hf1 : ∀ a : H3, f a = a
    · -- Trivial action: `z` and `e₁` both commute with `(1, τ)`.
      let e1 : H3 := ⟨1, 0, 0⟩
      have he1_ne : e1 ≠ 1 := fun h ↦ absurd (congrArg TauCeti.HeisenbergGroup.x h) (by decide)
      have ht1_ord : orderOf (⟨1, τ⟩ : G) = 2 := hord_inv 1 (by simp)
      refine not_isPCG_of_commute_two Nat.prime_two Nat.prime_three (by decide) ht1_ord
        (hord_inl e1 he1_ne) (hord_inl z hz_ne)
        (hcomm_inl_inv e1 1 (hf1 e1) (Commute.one_right e1)).symm
        (hcomm_inl_inv z 1 hfz (Commute.one_right z)).symm ?_
      intro hmem
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem
      have h0 : (e1 : H3).x = 0 := by
        have hx := congrArg (fun g : G ↦ g.left.x) hk
        have hzpow : ∀ m : ℤ, ((SemidirectProduct.inl (φ := φ) z) ^ m).left.x = 0 := by
          intro m
          have h3 : (SemidirectProduct.inl (φ := φ) z) ^ (3 : ℤ) = 1 := by
            rw [zpow_ofNat, ← map_pow, hH_pow3 z, map_one]
          have hdiv := Int.mul_ediv_add_emod m 3
          have hnn : 0 ≤ m % 3 := Int.emod_nonneg m (by decide)
          have hmod_eq : (SemidirectProduct.inl (φ := φ) z) ^ m =
              (SemidirectProduct.inl (φ := φ) z) ^ (m % (3 : ℤ)).toNat := by
            conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h3, one_zpow, one_mul]
            rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
          rw [hmod_eq, ← map_pow]
          change (z ^ (m % (3 : ℤ)).toNat).x = 0
          rw [TauCeti.HeisenbergGroup.pow_eq]
          simp [z]
        rw [hzpow k] at hx
        exact hx.symm
      exact absurd h0 (by decide)
    · -- Nontrivial action fixing `z`: find `y = a * (f a)⁻¹ ≠ 1` inverted by `f`.
      push Not at hf1
      obtain ⟨a, ha⟩ := hf1
      let y : H3 := a * (f a)⁻¹
      have hy_ne : y ≠ 1 := fun h1 ↦ ha (eq_of_mul_inv_eq_one h1).symm
      have hfy : f y = y⁻¹ := by
        dsimp only [y]
        rw [map_mul, map_inv, hf2, mul_inv_rev, inv_inv]
      exact not_isPCG_of_commute_two Nat.prime_three Nat.prime_two (by decide)
        (hord_inl z hz_ne) (hord_inv y hfy) (hord_inv 1 (by simp))
        (hcomm_inl_inv z y hfz (hz_cent y))
        (hcomm_inl_inv z 1 hfz (Commute.one_right z))
        (hnot_zpowers_inv y hy_ne)
  · -- `f` does not fix `z`, hence `f z = z⁻¹` and `f` fixes some non-central `u ∈ H3`.
    have hfz_mem : f z ∈ Subgroup.center H3 := by
      rw [Subgroup.mem_center_iff]
      intro a
      have := congrArg f (hz_cent (f a)).eq
      rw [map_mul, map_mul, hf2] at this
      exact this.symm
    have hfz_zaxis : (f z).x = 0 ∧ (f z).y = 0 := by
      have h1 := congrArg TauCeti.HeisenbergGroup.z
        (Subgroup.mem_center_iff.mp hfz_mem ⟨1, 0, 0⟩)
      have h2 := congrArg TauCeti.HeisenbergGroup.z
        (Subgroup.mem_center_iff.mp hfz_mem ⟨0, 1, 0⟩)
      rw [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.mul_z] at h1 h2
      dsimp only at h1 h2
      simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at h1 h2
      constructor
      · exact add_left_cancel (by rw [add_zero]; exact h2.symm)
      · exact add_left_cancel (by rw [add_zero]; exact h1)
    have hfz_inv : f z = z⁻¹ := by
      have hne1 : f z ≠ 1 := fun h1 ↦ hz_ne (f.injective (h1.trans (map_one f).symm))
      have hz2 : (f z).z = 2 := by
        have h0 : (f z).z ≠ 0 := fun h0 ↦ hne1 (by
          ext
          · exact hfz_zaxis.left
          · exact hfz_zaxis.right
          · exact h0)
        have h1 : (f z).z ≠ 1 := fun h1 ↦ hfz (by
          ext
          · exact hfz_zaxis.left
          · exact hfz_zaxis.right
          · exact h1)
        rcases (show ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 from by decide) (f z).z with
          h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
      ext
      · simpa [z] using hfz_zaxis.left
      · simpa [z] using hfz_zaxis.right
      · simpa [z, show (-1 : ZMod 3) = 2 from by decide] using hz2
    -- Find `u ∈ H3 \ zAxis` fixed by `f`.
    have hex_u : ∃ u : H3, u ≠ 1 ∧ f u = u := by
      let e1 : H3 := ⟨1, 0, 0⟩
      let e2 : H3 := ⟨0, 1, 0⟩
      have hcomm_e12 : e1 * e2 * e1⁻¹ * e2⁻¹ = z := by
        have hc := TauCeti.HeisenbergGroup.commutatorElement_eq e1 e2
        rw [commutatorElement_def] at hc
        rw [hc]
        ext <;> simp [e1, e2, z]
      have hdet : (f e1).x * (f e2).y - (f e1).y * (f e2).x = 2 := by
        have h := congrArg TauCeti.HeisenbergGroup.z (by
          calc f e1 * f e2 * (f e1)⁻¹ * (f e2)⁻¹ = f (e1 * e2 * e1⁻¹ * e2⁻¹) := by
                simp [map_mul, map_inv]
            _ = f z := by rw [hcomm_e12]
            _ = z⁻¹ := hfz_inv)
        have hc := TauCeti.HeisenbergGroup.commutatorElement_eq (f e1) (f e2)
        have hcz : (f e1 * f e2 * (f e1)⁻¹ * (f e2)⁻¹).z =
            (f e1).x * (f e2).y - (f e1).y * (f e2).x := by
          simpa [commutatorElement_def, mul_comm] using congrArg TauCeti.HeisenbergGroup.z hc
        rw [hcz] at h
        simpa [z, show (-1 : ZMod 3) = 2 from by decide] using h
      have hcand : (e1 * f e1).x ≠ 0 ∨ (e1 * f e1).y ≠ 0 ∨
          (e2 * f e2).x ≠ 0 ∨ (e2 * f e2).y ≠ 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨h1x, h1y, h2x, h2y⟩ := hall
        simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y, e1, e2,
          zero_add] at h1x h1y h2x h2y
        have hf1x : (f e1).x = 2 := by
          rw [show (2 : ZMod 3) = -1 from by decide]
          exact eq_neg_of_add_eq_zero_right h1x
        have hf2y : (f e2).y = 2 := by
          rw [show (2 : ZMod 3) = -1 from by decide]
          exact eq_neg_of_add_eq_zero_right h2y
        rw [hf1x, hf2y, h1y, h2x] at hdet
        exact absurd hdet (by decide)
      have hfix_of : ∀ a : H3, (a * f a).x ≠ 0 ∨ (a * f a).y ≠ 0 →
          ∃ u : H3, u ≠ 1 ∧ f u = u := by
        intro a ha
        let w : H3 := a * f a
        have hfw_xy : (f w).x = w.x ∧ (f w).y = w.y := by
          have hfw : f w = f a * a := by simp [w, map_mul, hf2]
          rw [hfw]
          exact ⟨by simp [w, add_comm], by simp [w, add_comm]⟩
        let k : ZMod 3 := (f w).z - w.z
        let zk : H3 := ⟨0, 0, 2 * k⟩
        have hf_zk : f zk = ⟨0, 0, -2 * k⟩ := by
          have hzk : zk = z ^ (2 * k).val := by
            have h := TauCeti.HeisenbergGroup.pow_eq z (2 * k).val
            ext
            · simp [zk, h, z]
            · simp [zk, h, z]
            · simp [zk, h, z]
          rw [hzk, map_pow, hfz_inv]
          have h := TauCeti.HeisenbergGroup.pow_eq z⁻¹ (2 * k).val
          ext
          · simp [h, z]
          · simp [h, z]
          · simp [h, z]
        have hfw_eq : f w = w * ⟨0, 0, k⟩ := by
          ext
          · simpa using hfw_xy.left
          · simpa using hfw_xy.right
          · simp [k]
        refine ⟨w * zk, ?_, ?_⟩
        · intro h1
          rcases ha with hx | hy
          · exact hx (by simpa [w, zk] using congrArg TauCeti.HeisenbergGroup.x h1)
          · exact hy (by simpa [w, zk] using congrArg TauCeti.HeisenbergGroup.y h1)
        · rw [map_mul, hfw_eq, hf_zk, mul_assoc]
          congr 1
          ext
          · simp [zk]
          · simp [zk]
          · simp only [TauCeti.HeisenbergGroup.mul_z, mul_zero, add_zero, zk]
            rcases (show ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 from by decide) k with
              hk | hk | hk <;> rw [hk] <;> decide
      rcases hcand with h1 | h2 | h3 | h4
      · exact hfix_of e1 (Or.inl h1)
      · exact hfix_of e1 (Or.inr h2)
      · exact hfix_of e2 (Or.inl h3)
      · exact hfix_of e2 (Or.inr h4)
    obtain ⟨u, hu_ne, hfu⟩ := hex_u
    exact not_isPCG_of_commute_two Nat.prime_three Nat.prime_two (by decide)
      (hord_inl u hu_ne) (hord_inv z hfz_inv) (hord_inv 1 (by simp))
      (hcomm_inl_inv u z hfu (hz_cent u).symm)
      (hcomm_inl_inv u 1 hfu (Commute.one_right u))
      (hnot_zpowers_inv z hz_ne)

end SolvableExamples

end Papers.arxiv_2106_14217
