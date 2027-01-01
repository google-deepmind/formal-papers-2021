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
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SemidirectProduct
import Papers.arxiv_2106_14217.Minimal
import Papers.arxiv_2106_14217.Examples
import Papers.arxiv_2106_14217.EPPO
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Direct products (Section 2)

Cameron–Manna–Mehatari, *On finite groups whose power graph is a cograph*, Section 2
(`main.tex:218–303`, Theorem 2.1 `product:cographs` and the following remark).

## Main declarations

- `not_isPCG_of_commute_three_primes`: elements `x, y, z` of pairwise distinct prime orders with
  `z` commuting with `x` and `y` force an induced `P₄` (the path `(b, bc, c, ac)` of the proof of
  Theorem 2.1).
- `not_isPCG_of_commute_two`: an element of prime order `p` commuting with two elements of prime
  order `q ≠ p` generating different subgroups forces an induced `P₄` (the path `(b, ab, a, ac)`).
- `prod_not_isPCG_three_primes`, `prod_not_isPCG_two_subgroups`: the corresponding steps of the
  "only if" direction of Theorem 2.1 for `G × H`.
- `prod_isPCG_of_prime_pow`, `prod_isPCG_of_prime_prime`: cases (a) and (b) of the "if" direction
  of Theorem 2.1.
- `remark_2_2`: `C₄` and `C₆` are power-cograph groups but `C₄ × C₆` is not.
-/

public section

open Subgroup

namespace Papers.arxiv_2106_14217

variable {G : Type*} [Group G] {H : Type*} [Group H]

theorem orderOf_inl (a : G) : orderOf ((a, 1) : G × H) = orderOf a := by
  rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right]

theorem orderOf_inr (b : H) : orderOf ((1, b) : G × H) = orderOf b := by
  rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left]

theorem commute_inl_inr (a : G) (b : H) : Commute ((a, 1) : G × H) (1, b) :=
  Prod.ext (by simp) (by simp)

/-- **Theorem 2.1, "only if" direction, first step.** If `p, q` are distinct primes dividing
`|G|` and `r ∉ {p, q}` is a prime dividing `|H|`, then `G × H` is not a power-cograph group. -/
theorem prod_not_isPCG_three_primes [Finite G] [Finite H] {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpG : p ∣ Nat.card G) (hqG : q ∣ Nat.card G) (hrH : r ∣ Nat.card H) : ¬IsPCG (G × H) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have := Fact.mk hr
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hpG
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' q hqG
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' r hrH
  exact not_isPCG_of_commute_three_primes hp hq hr hpq hpr hqr
    ((orderOf_inl a).trans ha) ((orderOf_inl b).trans hb) ((orderOf_inr c).trans hc)
    (commute_inl_inr a c) (commute_inl_inr b c)

/-- **Theorem 2.1, "only if" direction, second step.** If `G` has an element of prime order `p`
and `H` has two elements of prime order `q ≠ p` that are not joined in `P(H)`, then `G × H` is
not a power-cograph group. -/
theorem prod_not_isPCG_two_subgroups [Finite G] [Finite H] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {a : G} {b c : H} (ha : orderOf a = p) (hb : orderOf b = q)
    (hc : orderOf c = q) (hbc : b ≠ c) (hbc' : ¬(Group.powerGraph H).Adj b c) :
    ¬IsPCG (G × H) := by
  have hne : b ∉ zpowers c := fun hmem ↦ hbc' (Group.powerGraph_adj.mpr ⟨hbc, Or.inl hmem⟩)
  refine not_isPCG_of_commute_two hp hq hpq ((orderOf_inl a).trans ha)
    ((orderOf_inr b).trans hb) ((orderOf_inr c).trans hc) (commute_inl_inr a b)
    (commute_inl_inr a c) fun hmem ↦ hne ?_
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem
  refine mem_zpowers_iff.mpr ⟨k, ?_⟩
  have := congrArg Prod.snd hk
  simpa using this

/-- **Theorem 2.1, "if" direction, case (a).** If `|G|` and `|H|` are powers of the same prime,
then `G × H` is a power-cograph group. -/
theorem prod_isPCG_of_prime_pow [Finite G] [Finite H] {p a b : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hG : Nat.card G = p ^ a) (hH : Nat.card H = p ^ b) : IsPCG (G × H) := by
  refine isPCG_of_isPrimePow_card ?_
  rw [Nat.card_prod, hG, hH, ← pow_add]
  exact hp.isPrimePow.pow (by omega)

/-- **Theorem 2.1, "if" direction, case (b).** If `G` and `H` are cyclic of distinct prime orders
`p` and `q`, then `G × H` is a power-cograph group. -/
theorem prod_isPCG_of_prime_prime [Finite G] [Finite H] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p) (hH : Nat.card H = q) :
    IsPCG (G × H) := by
  have : IsCyclic G := isCyclic_of_prime_card (p := p) (hp := ⟨hp⟩) hG
  have : IsCyclic H := isCyclic_of_prime_card (p := q) (hp := ⟨hq⟩) hH
  have : IsCyclic (G × H) := Group.isCyclic_prod_iff.mpr
    ⟨inferInstance, inferInstance, by rw [hG, hH]; exact (Nat.coprime_primes hp hq).mpr hpq⟩
  exact isPCG_of_isCyclic_of_card_eq_mul hp hq hpq (by rw [Nat.card_prod, hG, hH])

/-- **Remark 2.2.** `C₄` and `C₆` are power-cograph groups, but `C₄ × C₆` is not: it contains an
element of order `12`. -/
theorem remark_2_2 :
    IsPCG (Multiplicative (ZMod 4)) ∧ IsPCG (Multiplicative (ZMod 6)) ∧
      ¬IsPCG (Multiplicative (ZMod 4) × Multiplicative (ZMod 6)) := by
  refine ⟨isPCG_of_isCyclic_iff.mpr ?_, isPCG_of_isCyclic_iff.mpr ?_, fun h ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact (Or.inr (Or.inl ⟨2, 2, Nat.prime_two.prime, two_pos, by norm_num⟩) :
      (4 : ℕ).IsPrimePowOrSemiprime)
  · rw [Nat.card_eq_fintype_card]
    exact (Or.inr (Or.inr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, rfl⟩) :
      (6 : ℕ).IsPrimePowOrSemiprime)
  · set x : Multiplicative (ZMod 4) × Multiplicative (ZMod 6) :=
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    have hx : orderOf x = 12 := by
      rw [Prod.orderOf_mk, orderOf_ofAdd_eq_addOrderOf, orderOf_ofAdd_eq_addOrderOf,
        ZMod.addOrderOf_one, ZMod.addOrderOf_one]
      rfl
    have := isPCG_of_isCyclic_iff.mp (h.subgroup (zpowers x))
    rw [Nat.card_zpowers, hx] at this
    exact not_isPrimePowOrSemiprime_twelve this

/-- `K` is isomorphic to a faithful semidirect product `C_p ⋊ C_{q^m}`. -/
def IsFaithfulPrimeSemidirect (K : Type*) [Group K] (p q m : ℕ) : Prop :=
  ∃ φ : Multiplicative (ZMod (q ^ m)) →* MulAut (Multiplicative (ZMod p)),
    Function.Injective φ ∧
      Nonempty (K ≃* Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m)))

/-- Logical characterization of `IsFaithfulPrimeSemidirect`. -/
theorem isFaithfulPrimeSemidirect_iff {K : Type*} [Group K] {p q m : ℕ} :
    IsFaithfulPrimeSemidirect K p q m ↔
      ∃ φ : Multiplicative (ZMod (q ^ m)) →* MulAut (Multiplicative (ZMod p)),
        Function.Injective φ ∧
          Nonempty (K ≃* Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) :=
  Iff.rfl

private theorem semidirect_orderOf_cases {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (φ : Multiplicative (ZMod (q ^ m)) →* MulAut (Multiplicative (ZMod p)))
    (hφ : Function.Injective φ) (x : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) :
    orderOf x = 1 ∨ orderOf x = p ∨ ∃ k : ℕ, 1 ≤ k ∧ orderOf x = q ^ k := by
  by_cases hx : x = 1
  · exact Or.inl (hx ▸ orderOf_one)
  · have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (q ^ m) := ⟨pow_ne_zero m hq.ne_zero⟩
    have : Finite (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) :=
      Finite.of_equiv (Multiplicative (ZMod p) × Multiplicative (ZMod (q ^ m)))
        ⟨fun y ↦ ⟨y.1, y.2⟩, fun y ↦ (y.left, y.right), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hE := isEPPO_iff.mp (isEPPO_semidirect_prime_primePow hp hq hpq φ hφ) x hx
    obtain ⟨r, k, hr, hk, hrk⟩ := hE
    have hcard : Nat.card (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) =
        p * q ^ m := by
      have heq := Nat.card_congr
        ⟨fun y : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m)) ↦ (y.left, y.right),
          fun y ↦ ⟨y.1, y.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [heq, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      simp [ZMod.card]
    have hdvd : r ^ k ∣ p * q ^ m := hrk ▸ hcard ▸ orderOf_dvd_natCard x
    have hr_dvd : r ∣ p * q ^ m := (dvd_pow_self r hk.ne').trans hdvd
    have hr' : r.Prime := Nat.prime_iff.mpr hr
    rcases hr'.dvd_mul.mp hr_dvd with hrp | hrq
    · have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr' hp).mp hrp
      have h1 : r ^ k ∣ p := by
        have hcop : Nat.Coprime (r ^ k) (q ^ m) :=
          ((Nat.coprime_primes hr' hq).mpr (hr_eq ▸ hpq)).pow k m
        exact hcop.dvd_of_dvd_mul_right hdvd
      rcases (Nat.dvd_prime hp).mp h1 with h1' | hp'
      · exact absurd (by simpa [h1'] using hrk.symm) (fun h ↦ hx (orderOf_eq_one_iff.mp h))
      · exact Or.inr (Or.inl (hrk.symm.trans hp'))
    · have hr_eq : r = q := (Nat.prime_dvd_prime_iff_eq hr' hq).mp (hr'.dvd_of_dvd_pow hrq)
      subst hr_eq
      exact Or.inr (Or.inr ⟨k, hk, hrk.symm⟩)

private theorem prod_semidirect_orderOf_cases {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (φ : Multiplicative (ZMod (q ^ m)) →* MulAut (Multiplicative (ZMod p)))
    (hφ : Function.Injective φ) (hG : Nat.card G = q)
    (z : G × (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m)))) :
    orderOf z = 1 ∨ orderOf z = p ∨ orderOf z = p * q ∨
      ∃ k : ℕ, 1 ≤ k ∧ orderOf z = q ^ k := by
  obtain ⟨y, x⟩ := z
  have hy_dvd : orderOf y ∣ q := hG ▸ orderOf_dvd_natCard y
  rcases (Nat.dvd_prime hq).mp hy_dvd with hy1 | hyq
  · rw [Prod.orderOf_mk, hy1, Nat.lcm_one_left]
    rcases semidirect_orderOf_cases hp hq hpq φ hφ x with h1 | hp' | ⟨k, hk1, hqk⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl hp')
    · exact Or.inr (Or.inr (Or.inr ⟨k, hk1, hqk⟩))
  · rw [Prod.orderOf_mk, hyq]
    rcases semidirect_orderOf_cases hp hq hpq φ hφ x with h1 | hp' | ⟨k, hk1, hqk⟩
    · rw [h1, Nat.lcm_one_right]
      exact Or.inr (Or.inr (Or.inr ⟨1, le_rfl, by simp⟩))
    · rw [hp', (Nat.coprime_primes hq hp).mpr hpq.symm |>.lcm_eq_mul, mul_comm]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hqk]
      have hlcm : Nat.lcm q (q ^ k) = q ^ k :=
        Nat.lcm_eq_right (dvd_pow_self q (by omega))
      rw [hlcm]
      exact Or.inr (Or.inr (Or.inr ⟨k, hk1, rfl⟩))

/-- **Theorem 2.1, "if" direction, case (c).** If `G` is cyclic of prime order `q` and `H` is a
faithful semidirect product `C_p ⋊ C_{q^m}` with `m ≥ 1` and `q ^ m ∣ p - 1`, then `G × H` is
a power-cograph group. -/
theorem prod_isPCG_of_semidirect [Finite G] {p q m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hm : 1 ≤ m) (hdvd : q ^ m ∣ p - 1) (hG : Nat.card G = q)
    (hH : IsFaithfulPrimeSemidirect H p q m) : IsPCG (G × H) := by
  obtain ⟨φ, hφ, ⟨eH⟩⟩ := hH
  rw [isPCG_iff, (MulEquiv.prodCongr (MulEquiv.refl G) eH).isCograph_powerGraph_iff, ← isPCG_iff]
  have hpq : p ≠ q := by
    have hq_le : q ≤ q ^ m := Nat.le_self_pow (by omega) q
    have hp1 : q ^ m ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero m hq.ne_zero⟩
  have : Finite (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m))) :=
    Finite.of_equiv (Multiplicative (ZMod p) × Multiplicative (ZMod (q ^ m)))
      ⟨fun y ↦ ⟨y.1, y.2⟩, fun y ↦ (y.left, y.right), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  by_contra hPCG
  obtain ⟨g, h, r₁, r₂, r₃, hr₁, hr₂, hr₃, hr₁₂, hog, hoh, hpow, hne⟩ := thm_3_1.mp hPCG
  have hoh_pq : orderOf h = p * q := by
    rcases prod_semidirect_orderOf_cases hp hq hpq φ hφ hG h with h1 | hp' | hpq' | ⟨k, hk1, hqk⟩
    · rw [h1] at hoh; have := hr₁.two_le; have := hr₂.two_le; nlinarith
    · exfalso; exact not_isPrimePow_mul hr₁ hr₂ hr₁₂ (by rw [← hoh, hp']; exact hp.isPrimePow)
    · exact hpq'
    · exfalso
      exact not_isPrimePow_mul hr₁ hr₂ hr₁₂
        (by rw [← hoh, hqk]; exact hq.isPrimePow.pow (by omega))
  have hcases : (r₁ = p ∧ r₂ = q) ∨ (r₁ = q ∧ r₂ = p) := by
    have hmul : r₁ * r₂ = p * q := hoh.symm.trans hoh_pq
    have hd1 : r₁ ∣ p * q := ⟨r₂, hmul.symm⟩
    rcases hr₁.dvd_mul.mp hd1 with h1 | h2
    · have h1' := (Nat.prime_dvd_prime_iff_eq hr₁ hp).mp h1
      have h2' : r₂ = q := mul_left_cancel₀ hp.ne_zero (h1' ▸ hmul)
      exact Or.inl ⟨h1', h2'⟩
    · have h2' := (Nat.prime_dvd_prime_iff_eq hr₁ hq).mp h2
      have h1' : r₂ = p := mul_left_cancel₀ hq.ne_zero ((h2' ▸ hmul).trans (mul_comm p q))
      exact Or.inr ⟨h2', h1'⟩
  by_cases hr₁₃ : r₁ = r₃
  · subst hr₁₃
    rcases hcases with ⟨hr1p, hr2q⟩ | ⟨hr1q, hr2p⟩
    · rw [hr1p] at hog
      rcases prod_semidirect_orderOf_cases hp hq hpq φ hφ hG g with
        h1 | hp' | hpq' | ⟨k, hk1, hqk⟩
      · rw [h1] at hog; have := hp.two_le; nlinarith
      · rw [hp'] at hog
        have hpp : 1 = p := mul_left_cancel₀ hp.ne_zero (by simpa using hog)
        exact hp.ne_one hpp.symm
      · rw [hpq'] at hog; exact hpq (mul_left_cancel₀ hp.ne_zero hog).symm
      · rw [hqk] at hog
        have hpdvd : p ∣ q ^ k := ⟨p, hog⟩
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd))
    · rw [hr1q, hr2p] at hpow
      obtain ⟨g₁, g₂⟩ := g
      obtain ⟨h₁, h₂⟩ := h
      have hg1_pow : g₁ ^ q = 1 := by
        have hdvd : orderOf g₁ ∣ q := hG ▸ orderOf_dvd_natCard g₁
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hh1_ord : orderOf h₁ = q := by
        have hdvd : orderOf h₁ ∣ q := hG ▸ orderOf_dvd_natCard h₁
        rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
        · exfalso
          have hord_h : orderOf (h₁, h₂) = orderOf h₂ := by
            rw [Prod.orderOf_mk, h1, Nat.lcm_one_left]
          rw [hord_h] at hoh_pq
          rcases semidirect_orderOf_cases hp hq hpq φ hφ h₂ with h2_1 | h2_p | ⟨k, hk1, h2_qk⟩
          · rw [h2_1] at hoh_pq; have := hp.two_le; have := hq.two_le; nlinarith
          · rw [h2_p] at hoh_pq; have := hp.pos; have := hq.two_le; nlinarith
          · rw [h2_qk] at hoh_pq
            have hpdvd : p ∣ q ^ k := ⟨q, hoh_pq⟩
            exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd))
        · exact hq'
      have hpow1 := congrArg Prod.fst hpow
      change g₁ ^ q = h₁ ^ p at hpow1
      rw [hg1_pow] at hpow1
      have hdvd_p : q ∣ p := hh1_ord ▸ orderOf_dvd_of_pow_eq_one hpow1.symm
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd_p).symm
  · have hog_pq : orderOf g = p * q := by
      rcases prod_semidirect_orderOf_cases hp hq hpq φ hφ hG g with
        h1 | hp' | hpq' | ⟨k, hk1, hqk⟩
      · rw [h1] at hog; have := hr₁.two_le; have := hr₃.two_le; nlinarith
      · exfalso; exact not_isPrimePow_mul hr₁ hr₃ hr₁₃ (by rw [← hog, hp']; exact hp.isPrimePow)
      · exact hpq'
      · exfalso
        exact not_isPrimePow_mul hr₁ hr₃ hr₁₃
          (by rw [← hog, hqk]; exact hq.isPrimePow.pow (by omega))
    have hr₂₃ : r₂ = r₃ := by
      have h1 : r₁ * r₂ = p * q := hoh.symm.trans hoh_pq
      have h2 : r₁ * r₃ = p * q := hog.symm.trans hog_pq
      exact mul_left_cancel₀ hr₁.ne_zero (h1.trans h2.symm)
    subst hr₂₃
    obtain ⟨g₁, g₂⟩ := g
    obtain ⟨h₁, h₂⟩ := h
    have hright_eq_one : ∀ y₁ : G,
        ∀ y₂ : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m)),
        orderOf (y₁, y₂) = p * q → y₂.right = 1 := by
      intro y₁ y₂ hy_ord
      by_contra hb
      have hdvd1 : orderOf y₂ ∣ orderOf y₂.right :=
        orderOf_dvd_of_pow_eq_one (semidirect_pow_right_eq_one hp hq hpq φ hφ y₂.left hb)
      have hdvd2 : orderOf y₂.right ∣ q ^ m := by
        simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard y₂.right
      have hy2_dvd : orderOf y₂ ∣ q ^ m := hdvd1.trans hdvd2
      have hy1_dvd : orderOf y₁ ∣ q := hG ▸ orderOf_dvd_natCard y₁
      have hord_y : orderOf (y₁, y₂) ∣ q ^ m := by
        rw [Prod.orderOf_mk]
        exact Nat.lcm_dvd (hy1_dvd.trans (dvd_pow_self q (by omega))) hy2_dvd
      rw [hy_ord] at hord_y
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
        (hp.dvd_of_dvd_pow (dvd_trans ⟨q, rfl⟩ hord_y)))
    have hg2_b : g₂.right = 1 := hright_eq_one g₁ g₂ hog_pq
    have hh2_b : h₂.right = 1 := hright_eq_one h₁ h₂ hoh_pq
    rcases hcases with ⟨hr1p, hr2q⟩ | ⟨hr1q, hr2p⟩
    · rw [hr1p] at hne
      apply hne rfl
      have hh1_ne : h₁ ^ p ≠ 1 := by
        intro h1
        have hdvd : orderOf h₁ ∣ p := orderOf_dvd_of_pow_eq_one h1
        have hdvd' : orderOf h₁ ∣ q := hG ▸ orderOf_dvd_natCard h₁
        have h1' : orderOf h₁ = 1 := Nat.eq_one_of_dvd_coprimes
          ((Nat.coprime_primes hp hq).mpr hpq) hdvd hdvd'
        have hord_h : orderOf (h₁, h₂) = orderOf h₂ := by
          rw [Prod.orderOf_mk, h1', Nat.lcm_one_left]
        rw [hord_h] at hoh_pq
        have hdvd_p : orderOf h₂ ∣ p := by
          have hmem : h₂ = SemidirectProduct.inl h₂.left := by ext <;> simp [hh2_b]
          rw [hmem, orderOf_injective (SemidirectProduct.inl (φ := φ))
            SemidirectProduct.inl_injective]
          simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard h₂.left
        have : p * q ≤ p := hoh_pq ▸ Nat.le_of_dvd hp.pos hdvd_p
        have := hp.pos; have := hq.two_le; nlinarith
      have hord_h1p : orderOf (h₁ ^ p) = q := by
        have hdvd : orderOf (h₁ ^ p) ∣ q := hG ▸ orderOf_dvd_natCard (h₁ ^ p)
        exact (Nat.dvd_prime hq).mp hdvd |>.resolve_left
          (fun h1 ↦ hh1_ne (orderOf_eq_one_iff.mp h1))
      have htop : zpowers (h₁ ^ p) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_h1p, hG])
      have hmem1 : g₁ ^ p ∈ zpowers (h₁ ^ p) := by rw [htop]; exact mem_top _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem1
      refine ⟨k, Prod.ext hk ?_⟩
      have hg2_p : g₂ ^ p = 1 := by
        have hmem : g₂ = SemidirectProduct.inl g₂.left := by ext <;> simp [hg2_b]
        rw [hmem, ← map_pow]
        have : g₂.left ^ p = 1 := by
          exact orderOf_dvd_iff_pow_eq_one.mp
            (by simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard g₂.left)
        rw [this, map_one]
      have hh2_p : h₂ ^ p = 1 := by
        have hmem : h₂ = SemidirectProduct.inl h₂.left := by ext <;> simp [hh2_b]
        rw [hmem, ← map_pow]
        have : h₂.left ^ p = 1 := by
          exact orderOf_dvd_iff_pow_eq_one.mp
            (by simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard h₂.left)
        rw [this, map_one]
      change (h₂ ^ p) ^ k = g₂ ^ p
      rw [hg2_p, hh2_p, one_zpow]
    · rw [hr1q] at hne
      apply hne rfl
      have hh2_ne : h₂ ^ q ≠ 1 := by
        intro h1
        have hmem : h₂ = SemidirectProduct.inl h₂.left := by ext <;> simp [hh2_b]
        rw [hmem, ← map_pow] at h1
        have h1' : h₂.left ^ q = 1 := SemidirectProduct.inl_injective (h1.trans (map_one _).symm)
        have hdvd_q : orderOf h₂.left ∣ q := orderOf_dvd_of_pow_eq_one h1'
        have hdvd_p : orderOf h₂.left ∣ p := by
          simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard h₂.left
        have h1'' : orderOf h₂.left = 1 := Nat.eq_one_of_dvd_coprimes
          ((Nat.coprime_primes hq hp).mpr hpq.symm) hdvd_q hdvd_p
        have h2_1 : h₂ = 1 := by rw [hmem, orderOf_eq_one_iff.mp h1'', map_one]
        have hord_h : orderOf (h₁, h₂) ∣ q := by
          rw [Prod.orderOf_mk, h2_1, orderOf_one, Nat.lcm_one_right]
          exact hG ▸ orderOf_dvd_natCard h₁
        rw [hoh_pq] at hord_h
        have := Nat.le_of_dvd hq.pos hord_h
        have := hq.pos; have := hp.two_le; nlinarith
      have hne_l : h₂.left ^ q ≠ 1 := by
        intro h1
        apply hh2_ne
        have hmem : h₂ = SemidirectProduct.inl h₂.left := by ext <;> simp [hh2_b]
        rw [hmem, ← map_pow, h1, map_one]
      have hord_l : orderOf (h₂.left ^ q) = p := by
        have hdvd : orderOf (h₂.left ^ q) ∣ p := by
          simpa [Nat.card_eq_fintype_card, ZMod.card] using orderOf_dvd_natCard (h₂.left ^ q)
        exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left (fun h1 ↦ hne_l (orderOf_eq_one_iff.mp h1))
      have htop : zpowers (h₂.left ^ q) = ⊤ :=
        Subgroup.eq_top_of_card_eq _
          (by rw [Nat.card_zpowers, hord_l, Nat.card_eq_fintype_card]; simp [ZMod.card])
      have hmem_l : g₂.left ^ q ∈ zpowers (h₂.left ^ q) := by rw [htop]; exact mem_top _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem_l
      refine ⟨k, Prod.ext ?_ ?_⟩
      · have hg1_q : g₁ ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp (hG ▸ orderOf_dvd_natCard g₁)
        have hh1_q : h₁ ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp (hG ▸ orderOf_dvd_natCard h₁)
        change (h₁ ^ q) ^ k = g₁ ^ q
        rw [hg1_q, hh1_q, one_zpow]
      · have hg2_m : g₂ ^ q = SemidirectProduct.inl (g₂.left ^ q) := by
          have h1 : SemidirectProduct.inl g₂.left = g₂ := by ext <;> simp [hg2_b]
          conv_lhs => rw [← h1, ← map_pow]
        have hh2_m : h₂ ^ q = SemidirectProduct.inl (h₂.left ^ q) := by
          have h1 : SemidirectProduct.inl h₂.left = h₂ := by ext <;> simp [hh2_b]
          conv_lhs => rw [← h1, ← map_pow]
        change (h₂ ^ q) ^ k = g₂ ^ q
        rw [hg2_m, hh2_m, ← map_zpow, hk]

private theorem sylow_unique_card_prime {K : Type*} [Group K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hpK : p ∣ Nat.card K) (hno_sq : ∀ x : K, orderOf x ≠ p ^ 2)
    (hadj : ∀ x y : K, orderOf x = p → orderOf y = p → x ≠ y → (Group.powerGraph K).Adj x y) :
    ∃ P : Subgroup K, P.Normal ∧ Nat.card P = p ∧ ∀ x : K, orderOf x = p → x ∈ P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p K))
  have hS_card : Nat.card S = p ^ (Nat.card K).factorization p := by
    rw [Sylow.card_eq_multiplicity]
  have hS_gt : 1 < Nat.card S := by
    rw [hS_card]
    have h1 : 1 ≤ (Nat.card K).factorization p :=
      (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by simpa using hpK)
    exact one_lt_pow₀ hp.one_lt (by omega)
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp hS_gt
  have hS_ord : ∀ x ∈ S, x ≠ 1 → orderOf x = p := by
    intro x hxS hx1
    have hpG : IsPGroup p S := S.isPGroup
    obtain ⟨k, hk⟩ := hpG (⟨x, hxS⟩ : S)
    have hxk_pow : x ^ p ^ k = 1 := congrArg Subtype.val hk
    have hdvd : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hxk_pow
    rw [Nat.dvd_prime_pow hp] at hdvd
    obtain ⟨m, -, hm⟩ := hdvd
    rcases m with _ | _ | m
    · exact absurd (orderOf_eq_one_iff.mp (by simpa using hm)) hx1
    · simpa using hm
    · exfalso
      have hord_pow : orderOf (x ^ p ^ m) = p ^ 2 := by
        rw [orderOf_pow_of_dvd (pow_ne_zero m hp.ne_zero)
          (by rw [hm, show m + 1 + 1 = m + 2 from rfl, pow_add]; exact dvd_mul_right _ _),
          hm, show m + 1 + 1 = m + 2 from rfl, pow_add,
          Nat.mul_div_cancel_left _ (pow_pos hp.pos m)]
      exact hno_sq (x ^ p ^ m) hord_pow
  obtain ⟨x₀, hx₀1⟩ := exists_ne (1 : S)
  have hx₀_ord : orderOf (x₀ : K) = p := hS_ord x₀ x₀.2 (Subtype.coe_ne_coe.mpr hx₀1)
  have hmem_z : ∀ y : K, orderOf y = p → y ∈ zpowers (x₀ : K) := by
    intro y hy
    by_cases hyx : y = x₀
    · rw [hyx]; exact mem_zpowers _
    · rcases (Group.powerGraph_adj.mp (hadj y x₀ hy hx₀_ord hyx)).2 with h1 | h2
      · exact h1
      · have htop : zpowers (x₀ : K) = zpowers y := SetLike.coe_injective
          (Set.eq_of_subset_of_ncard_le (zpowers_le.mpr h2)
            (by change Nat.card (zpowers y) ≤ Nat.card (zpowers (x₀ : K))
                rw [Nat.card_zpowers, Nat.card_zpowers, hy, hx₀_ord])
            (Set.toFinite _))
        rw [htop]; exact mem_zpowers _
  refine ⟨zpowers (x₀ : K), ⟨fun g hg n ↦ ?_⟩,
    by rw [Nat.card_zpowers, hx₀_ord], hmem_z⟩
  by_cases hn1 : g = 1
  · rw [hn1, mul_one, mul_inv_cancel]; exact one_mem _
  · have hg_ord : orderOf g = p := by
      have hdvd : orderOf g ∣ p := by
        simpa [Nat.card_zpowers, hx₀_ord] using orderOf_dvd_natCard (⟨g, hg⟩ : zpowers (x₀ : K))
      exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left (fun h ↦ hn1 (orderOf_eq_one_iff.mp h))
    exact hmem_z (n * g * n⁻¹) (by simpa using (MulAut.conj n).orderOf_eq g |>.trans hg_ord)

private noncomputable def mulEquivMultiplicativeZMod {K : Type*} [Group K] [Finite K]
    [IsCyclic K] {n : ℕ} [NeZero n] (hcard : Nat.card K = n) :
    K ≃* Multiplicative (ZMod n) := by
  let := Fintype.ofFinite K
  let g : K := Classical.choose (IsCyclic.exists_generator (α := K))
  have hg : ∀ x : K, x ∈ zpowers g := Classical.choose_spec (IsCyclic.exists_generator (α := K))
  have hord : orderOf g = n := by
    have htop : zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
    rw [← hcard, ← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
  refine (MulEquiv.ofBijective
    ({ toFun := fun k ↦ g ^ (Multiplicative.toAdd k).val
       map_one' := by simp
       map_mul' := fun a b ↦ by
         rw [toAdd_mul, ZMod.val_add]
         have hmod := pow_mod_orderOf g
           ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
         rw [hord] at hmod
         rw [hmod, pow_add] } :
      Multiplicative (ZMod n) →* K) ?_).symm
  have hinj : Function.Injective (fun k : Multiplicative (ZMod n) ↦
      g ^ (Multiplicative.toAdd k).val) := by
    intro a b hab
    dsimp only at hab
    have hmod : (Multiplicative.toAdd a).val ≡ (Multiplicative.toAdd b).val [MOD orderOf g] :=
      pow_eq_pow_iff_modEq.mp hab
    rw [hord] at hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _),
      Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod)
  exact ⟨hinj, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
    rw [Fintype.card_multiplicative, ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩ |>.2⟩

private noncomputable def mulAutToUnits (p : ℕ) [hp : Fact p.Prime] :
    MulAut (Multiplicative (ZMod p)) →* (ZMod p)ˣ where
  toFun e := Units.mk0 (Multiplicative.toAdd (e (Multiplicative.ofAdd 1))) fun h0 ↦ by
    have h1 : e (Multiplicative.ofAdd 1) = 1 :=
      Multiplicative.toAdd.injective (h0.trans (toAdd_one).symm)
    have h2 : (Multiplicative.ofAdd (1 : ZMod p)) = 1 := e.injective (h1.trans (map_one e).symm)
    have h3 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd h2
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    exact one_ne_zero h3
  map_one' := by ext; simp
  map_mul' e₁ e₂ := by
    ext
    simp only [Units.val_mul, Units.val_mk0, MulAut.mul_apply]
    have h1 : ∀ a : Multiplicative (ZMod p),
        e₁ a = Multiplicative.ofAdd
          (Multiplicative.toAdd (e₁ (Multiplicative.ofAdd 1)) * Multiplicative.toAdd a) := by
      intro a
      have ha : a = (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd a).val := by
        apply Multiplicative.toAdd.injective; simp
      conv_lhs => rw [ha, map_pow]
      apply Multiplicative.toAdd.injective
      simp [mul_comm]
    rw [h1 (e₂ (Multiplicative.ofAdd 1)), toAdd_ofAdd]

private theorem mulAutToUnits_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (mulAutToUnits p) := by
  intro e₁ e₂ h
  have h1 : Multiplicative.toAdd (e₁ (Multiplicative.ofAdd 1)) =
      Multiplicative.toAdd (e₂ (Multiplicative.ofAdd 1)) := by
    simpa [mulAutToUnits] using congrArg Units.val h
  ext a
  have ha : a = (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd a).val := by
    apply Multiplicative.toAdd.injective; simp
  conv_lhs => rw [ha, map_pow]
  conv_rhs => rw [ha, map_pow]
  rw [Multiplicative.toAdd.injective h1]

private theorem no_prime_sq_of_prod_isPCG [Finite G] [Finite H] (hPCG : IsPCG (G × H))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {y : G} (hy : orderOf y = q)
    (x : H) : orderOf x ≠ p ^ 2 := by
  intro hx
  have hcop : (orderOf y).Coprime (orderOf x) := by
    rw [hy, hx]; exact ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right 2
  have hord : orderOf (y, x) = q * p ^ 2 := by
    rw [Prod.orderOf_mk, hcop.lcm_eq_mul, hy, hx]
  have hcyc := isPCG_of_isCyclic_iff.mp (hPCG.subgroup (zpowers (y, x)))
  rw [Nat.card_zpowers, hord] at hcyc
  exact (Nat.not_isPrimePowOrSemiprime_iff (Nat.mul_pos hq.pos (pow_pos hp.pos 2))).mpr
    (Or.inr ⟨p, q, hp, hq, hpq, ⟨1, by ring⟩⟩) hcyc

private theorem adj_of_prod_isPCG [Finite G] [Finite H] (hPCG : IsPCG (G × H))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a : G} (ha : orderOf a = q)
    {b c : H} (hb : orderOf b = p) (hc : orderOf c = p) (hbc : b ≠ c) :
    (Group.powerGraph H).Adj b c := by
  by_contra hadj
  exact prod_not_isPCG_two_subgroups hq hp hpq.symm ha hb hc hbc hadj hPCG

private theorem prod_isPCG_only_if_aux [Finite G] [Finite H] [Nontrivial G] [Nontrivial H]
    (hPCG : IsPCG (G × H)) (hnH : ¬IsPrimePow (Nat.card H)) :
    ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ q ^ m ∣ p - 1 ∧
      Nat.card G = q ∧ IsCyclic G ∧ IsFaithfulPrimeSemidirect H p q m := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  have hcardH_ne : Nat.card H ≠ 1 := (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne'
  obtain ⟨p₁, q₁, hp₁, hq₁, hpq₁, hp₁H, hq₁H⟩ := exists_two_primes_of_not_isPrimePow hcardH_ne hnH
  have hG_pp : IsPrimePow (Nat.card G) := by
    by_contra hnG
    have hcardG_ne : Nat.card G ≠ 1 := (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne'
    obtain ⟨r₁, r₂, hr₁, hr₂, hr₁₂, hr₁G, hr₂G⟩ := exists_two_primes_of_not_isPrimePow hcardG_ne hnG
    have hrG_mem : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → r = p₁ ∨ r = q₁ := by
      intro r hr hrG
      by_contra hne
      obtain ⟨h1, h2⟩ := not_or.mp hne
      exact prod_not_isPCG_three_primes hp₁ hq₁ hr hpq₁ (Ne.symm h1) (Ne.symm h2)
        hp₁H hq₁H hrG
        (isPCG_iff.mpr ((MulEquiv.prodComm (M := G) (N := H)).isCograph_powerGraph_iff.mp
          (isPCG_iff.mp hPCG)))
    have hp₁G : p₁ ∣ Nat.card G := by
      rcases hrG_mem r₁ hr₁ hr₁G with rfl | rfl
      · exact hr₁G
      · rcases hrG_mem r₂ hr₂ hr₂G with rfl | rfl
        · exact hr₂G
        · exact absurd rfl hr₁₂
    have hq₁G : q₁ ∣ Nat.card G := by
      rcases hrG_mem r₁ hr₁ hr₁G with rfl | rfl
      · rcases hrG_mem r₂ hr₂ hr₂G with rfl | rfl
        · exact absurd rfl hr₁₂
        · exact hr₂G
      · exact hr₁G
    have : Fact p₁.Prime := ⟨hp₁⟩
    have : Fact q₁.Prime := ⟨hq₁⟩
    obtain ⟨aG, haG⟩ := exists_prime_orderOf_dvd_card (G := G) p₁
      (by rwa [← Nat.card_eq_fintype_card])
    obtain ⟨bG, hbG⟩ := exists_prime_orderOf_dvd_card (G := G) q₁
      (by rwa [← Nat.card_eq_fintype_card])
    have hPCG' : IsPCG (H × G) :=
      isPCG_iff.mpr ((MulEquiv.prodComm (M := G) (N := H)).isCograph_powerGraph_iff.mp
        (isPCG_iff.mp hPCG))
    obtain ⟨PH, hPH_norm, hPH_card, hPH_mem⟩ := sylow_unique_card_prime hp₁ hp₁H
      (no_prime_sq_of_prod_isPCG hPCG hp₁ hq₁ hpq₁ hbG)
      (fun _ _ ↦ adj_of_prod_isPCG hPCG hp₁ hq₁ hpq₁ hbG)
    obtain ⟨QH, hQH_norm, hQH_card, hQH_mem⟩ := sylow_unique_card_prime hq₁ hq₁H
      (no_prime_sq_of_prod_isPCG hPCG hq₁ hp₁ hpq₁.symm haG)
      (fun _ _ ↦ adj_of_prod_isPCG hPCG hq₁ hp₁ hpq₁.symm haG)
    obtain ⟨bH, hbH⟩ := exists_prime_orderOf_dvd_card (G := H) p₁
      (by rwa [← Nat.card_eq_fintype_card])
    obtain ⟨cH, hcH⟩ := exists_prime_orderOf_dvd_card (G := H) q₁
      (by rwa [← Nat.card_eq_fintype_card])
    have hdisj : PH ⊓ QH = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro z ⟨hzP, hzQ⟩
      have hdvdP : orderOf z ∣ p₁ := by
        simpa [hPH_card] using orderOf_dvd_natCard (⟨z, hzP⟩ : PH)
      have hdvdQ : orderOf z ∣ q₁ := by
        simpa [hQH_card] using orderOf_dvd_natCard (⟨z, hzQ⟩ : QH)
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        ((Nat.coprime_primes hp₁ hq₁).mpr hpq₁) hdvdP hdvdQ)
    have hcomm : Commute bH cH := by
      have h1 : bH * cH * bH⁻¹ * cH⁻¹ ∈ PH ⊓ QH := by
        refine ⟨?_, ?_⟩
        · have hconj : bH * (cH * bH⁻¹ * cH⁻¹) ∈ PH :=
            PH.mul_mem (hPH_mem bH hbH) (hPH_norm.conj_mem _ (PH.inv_mem (hPH_mem bH hbH)) cH)
          simpa [mul_assoc] using hconj
        · have hconj : (bH * cH * bH⁻¹) * cH⁻¹ ∈ QH :=
            QH.mul_mem (hQH_norm.conj_mem _ (hQH_mem cH hcH) bH) (QH.inv_mem (hQH_mem cH hcH))
          simpa [mul_assoc] using hconj
      rw [hdisj, Subgroup.mem_bot] at h1
      rw [show bH * cH * bH⁻¹ * cH⁻¹ = (bH * cH) * (cH * bH)⁻¹ by group] at h1
      exact eq_of_mul_inv_eq_one h1
    have hmem_not : ((aG, 1) : G × H) ∉ zpowers ((1, bH) : G × H) := by
      intro ⟨k, hk⟩
      have h1 : (1 : G) = aG := by simpa using congrArg Prod.fst hk
      rw [← h1, orderOf_one] at haG
      exact hp₁.ne_one haG.symm
    exact not_isPCG_of_commute_two hq₁ hp₁ hpq₁.symm
      (by simpa [orderOf_inr] using hcH) (by simpa [orderOf_inl] using haG)
      (by simpa [orderOf_inr] using hbH)
      (commute_inl_inr aG cH).symm
      (Prod.ext (by simp only [Prod.mk_mul_mk, mul_one])
        (by simp only [Prod.mk_mul_mk]; exact hcomm.symm))
      hmem_not hPCG
  obtain ⟨q, a, hq_prime, ha_pos, hG_card⟩ := hG_pp
  have hq : q.Prime := Nat.prime_iff.mpr hq_prime
  have hp_exists : ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ p ∣ Nat.card H := by
    by_cases hp1q : p₁ = q
    · exact ⟨q₁, hq₁, hp1q ▸ hpq₁.symm, hq₁H⟩
    · exact ⟨p₁, hp₁, hp1q, hp₁H⟩
  obtain ⟨p, hp, hpq, hpH⟩ := hp_exists
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card (G := H) p
    (by rwa [← Nat.card_eq_fintype_card])
  have hG_nilp : Group.IsNilpotent G := (IsPGroup.of_card hG_card.symm).isNilpotent
  have hx₀_nilp : Group.IsNilpotent (zpowers x₀) :=
    haveI : CommGroup (zpowers x₀) := IsCyclic.commGroup
    inferInstance
  have hprod_nilp : Group.IsNilpotent (G × zpowers x₀) := inferInstance
  have hprod_pcg : IsPCG (G × zpowers x₀) :=
    IsPCG.of_injective (MonoidHom.prodMap (MonoidHom.id G) (zpowers x₀).subtype)
      (Prod.map_injective.mpr ⟨Function.injective_id, Subtype.coe_injective⟩) hPCG
  have hprod_card : Nat.card (G × zpowers x₀) = q ^ a * p := by
    rw [Nat.card_prod, ← hG_card, Nat.card_zpowers, hx₀]
  have hprod_npp : ¬IsPrimePow (Nat.card (G × zpowers x₀)) := by
    rw [hprod_card]
    intro ⟨r, k, hr, hk, hrk⟩
    have hr' := Nat.prime_iff.mpr hr
    have hq_dvd : q ∣ r ^ k := hrk ▸ dvd_mul_of_dvd_left (dvd_pow_self q ha_pos.ne') p
    have hp_dvd : p ∣ r ^ k := hrk ▸ dvd_mul_left p (q ^ a)
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hq hr').mp (hq.dvd_of_dvd_pow hq_dvd) |>.symm
    have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hp hr').mp (hp.dvd_of_dvd_pow hp_dvd) |>.symm
    exact hpq (hrp.symm.trans hrq)
  have hprod_cyc := (thm_1_1.mp hprod_pcg).resolve_left hprod_npp
  obtain ⟨hcyc_prod, r₁, r₂, hr₁, hr₂, hr₁₂, hcard_prod⟩ := hprod_cyc
  have ha1 : a = 1 := by
    have hcard_eq : q ^ a * p = r₁ * r₂ := hprod_card.symm.trans hcard_prod
    have hq2_ndvd : ¬(q ^ 2 ∣ r₁ * r₂) := by
      intro hq2
      rcases hq.dvd_mul.mp (dvd_trans (dvd_pow_self q (by decide)) hq2) with hqr1 | hqr2
      · have h1 : q = r₁ := (Nat.prime_dvd_prime_iff_eq hq hr₁).mp hqr1
        subst h1
        have h2 : q ∣ r₂ := (Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa [sq] using hq2)
        exact hr₁₂ ((Nat.prime_dvd_prime_iff_eq hq hr₂).mp h2)
      · have h1 : q = r₂ := (Nat.prime_dvd_prime_iff_eq hq hr₂).mp hqr2
        subst h1
        have h2 : q ∣ r₁ := (Nat.mul_dvd_mul_iff_right hq.pos).mp
          (by simpa [sq, mul_comm] using hq2)
        exact hr₁₂ ((Nat.prime_dvd_prime_iff_eq hq hr₁).mp h2).symm
    by_contra ha_ne
    have ha2 : 2 ≤ a := by omega
    exact hq2_ndvd (hcard_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow q ha2) p)
  have hG_q : Nat.card G = q := by rw [← hG_card, ha1, pow_one]
  have hG_cyc : IsCyclic G := isCyclic_of_prime_card hG_q
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
  have hg₀_ord : orderOf g₀ = q := by
    have htop : zpowers g₀ = ⊤ := eq_top_iff.mpr fun x _ ↦ hg₀ x
    rw [← hG_q, ← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hPCG' : IsPCG (H × G) :=
    isPCG_iff.mpr ((MulEquiv.prodComm (M := G) (N := H)).isCograph_powerGraph_iff.mp
      (isPCG_iff.mp hPCG))
  have hrH_mem : ∀ r : ℕ, r.Prime → r ∣ Nat.card H → r = p ∨ r = q := by
    intro r hr hrH
    by_contra hne
    obtain ⟨h1, h2⟩ := not_or.mp hne
    exact prod_not_isPCG_three_primes hp hr hq (Ne.symm h1) hpq h2
      hpH hrH (hG_q ▸ dvd_rfl) hPCG'
  obtain ⟨P, hP_norm, hP_card, hP_mem⟩ := sylow_unique_card_prime hp hpH
    (no_prime_sq_of_prod_isPCG hPCG hp hq hpq hg₀_ord)
    (fun _ _ ↦ adj_of_prod_isPCG hPCG hp hq hpq hg₀_ord)
  have hnp2H : ¬(p ^ 2 ∣ Nat.card H) := by
    intro hp2
    obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p H))
    have hS_le : (S : Subgroup H) ≤ P := by
      intro s hs
      by_cases hs1 : s = 1
      · rw [hs1]; exact one_mem _
      · have hpS : IsPGroup p S := S.isPGroup
        obtain ⟨k, hk⟩ := hpS (⟨s, hs⟩ : S)
        have hdvd : orderOf s ∣ p ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
        rw [Nat.dvd_prime_pow hp] at hdvd
        obtain ⟨m, -, hm⟩ := hdvd
        rcases m with _ | _ | m
        · exact absurd (orderOf_eq_one_iff.mp (by simpa using hm)) hs1
        · exact hP_mem s (by simpa using hm)
        · exfalso
          have hord_pow : orderOf (s ^ p ^ m) = p ^ 2 := by
            rw [orderOf_pow_of_dvd (pow_ne_zero m hp.ne_zero)
              (by rw [hm, show m + 1 + 1 = m + 2 from rfl, pow_add]; exact dvd_mul_right _ _),
              hm, show m + 1 + 1 = m + 2 from rfl, pow_add,
              Nat.mul_div_cancel_left _ (pow_pos hp.pos m)]
          exact no_prime_sq_of_prod_isPCG hPCG hp hq hpq hg₀_ord (s ^ p ^ m) hord_pow
    have hS_card : Nat.card (S : Subgroup H) ≤ p := (Subgroup.card_le_of_le hS_le).trans_eq hP_card
    rw [show Nat.card (S : Subgroup H) = Nat.card S from rfl,
      Sylow.card_eq_multiplicity] at hS_card
    have h2 : 2 ≤ (Nat.card H).factorization p :=
      (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hp2
    have hle : p ^ 2 ≤ p ^ (Nat.card H).factorization p := Nat.pow_le_pow_right hp.pos h2
    have hle' : p ^ 2 ≤ p := le_trans hle hS_card
    have hlt : p < p ^ 2 := by nlinarith [hp.one_lt, sq p]
    omega
  have hfacP : (Nat.card H).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card H).factorization p :=
      (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by simpa using hpH)
    have h2 : ¬(2 ≤ (Nat.card H).factorization p) :=
      fun hle ↦ hnp2H ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hle)
    omega
  set m := (Nat.card H).factorization q
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hcard_p : Nat.card H = p := by
      have hfac_eq : (Nat.card H).factorization = p.factorization := by
        ext r
        by_cases hr : r = p
        · subst hr; rw [hfacP, hp.factorization_self]
        · by_cases hrq : r = q
          · subst hrq
            rw [show (Nat.card H).factorization r = 0 from hm_zero,
              Nat.factorization_eq_zero_of_not_dvd
                (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm)]
          · by_cases hrp : r.Prime
            · have : ¬(r ∣ Nat.card H) := fun hrd ↦
                (hrH_mem r hrp hrd).elim hr hrq
              rw [Nat.factorization_eq_zero_of_not_dvd this,
                Nat.factorization_eq_zero_of_not_dvd
                  (fun h ↦ hr ((Nat.prime_dvd_prime_iff_eq hrp hp).mp h))]
            · rw [Nat.factorization_eq_zero_of_not_prime _ hrp,
                Nat.factorization_eq_zero_of_not_prime _ hrp]
      exact Nat.factorization_inj Nat.card_pos.ne' hp.ne_zero hfac_eq
    exact hnH (hcard_p ▸ hp.isPrimePow)
  have hcardH_eq : Nat.card H = p * q ^ m := by
    have hfac_eq : (Nat.card H).factorization = (p * q ^ m).factorization := by
      ext r
      rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero m hq.ne_zero), Finsupp.add_apply,
        Nat.Prime.factorization hp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization hq]
      by_cases hrp : r = p
      · subst hrp
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, add_zero, mul_zero]
        exact hfacP
      · by_cases hrq : r = q
        · subst hrq
          simp only [Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_same, zero_add, mul_one]
          rfl
        · by_cases hr : r.Prime
          · have : ¬(r ∣ Nat.card H) := fun hrd ↦ (hrH_mem r hr hrd).elim hrp hrq
            rw [Nat.factorization_eq_zero_of_not_dvd this]
            simp [hrp, hrq]
          · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
            simp [hrp, hrq]
    exact Nat.factorization_inj Nat.card_pos.ne'
      (Nat.mul_ne_zero hp.ne_zero (pow_ne_zero m hq.ne_zero)) hfac_eq
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q H))
  have hQ_card : Nat.card Q = q ^ m := by rw [Sylow.card_eq_multiplicity]
  have hPQ_disj : P ⊓ (Q : Subgroup H) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro z ⟨hzP, hzQ⟩
    have hdvdP : orderOf z ∣ p := by simpa [hP_card] using orderOf_dvd_natCard (⟨z, hzP⟩ : P)
    have hdvdQ : orderOf z ∣ q ^ m := by
      simpa [hQ_card] using orderOf_dvd_natCard (⟨z, hzQ⟩ : (Q : Subgroup H))
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (((Nat.coprime_primes hp hq).mpr hpq).pow_right m) hdvdP hdvdQ)
  have hPQ_comp : P.IsComplement' (Q : Subgroup H) := by
    have hinj : Function.Injective (fun x : P × (Q : Subgroup H) ↦ (x.1 : H) * x.2) := by
      rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ heq
      dsimp only at heq
      have hmul : p₂⁻¹ * p₁ = q₂ * q₁⁻¹ := by
        calc p₂⁻¹ * p₁ = p₂⁻¹ * (p₁ * q₁) * q₁⁻¹ := by group
          _ = p₂⁻¹ * (p₂ * q₂) * q₁⁻¹ := by rw [heq]
          _ = q₂ * q₁⁻¹ := by group
      have hmem : p₂⁻¹ * p₁ ∈ P ⊓ (Q : Subgroup H) :=
        ⟨P.mul_mem (P.inv_mem hp₂) hp₁,
          hmul ▸ (Q : Subgroup H).mul_mem hq₂ ((Q : Subgroup H).inv_mem hq₁)⟩
      rw [hPQ_disj, Subgroup.mem_bot] at hmem
      have hp_eq : p₁ = p₂ := eq_of_inv_mul_eq_one hmem |>.symm
      have hq_eq : q₁ = q₂ := (eq_of_mul_inv_eq_one (hmul.symm.trans hmem)).symm
      subst hp_eq; subst hq_eq; rfl
    change Function.Bijective (fun x : P × (Q : Subgroup H) ↦ (x.1 : H) * x.2)
    let := Fintype.ofFinite P
    let := Fintype.ofFinite (Q : Subgroup H)
    exact ⟨hinj, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hP_card, hQ_card, hcardH_eq]⟩ |>.2⟩
  let ψ : (Q : Subgroup H) →* MulAut P :=
    (P.normalizerMonoidHom).comp (Subgroup.inclusion (P.normalizer_eq_top ▸ le_top))
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro ⟨y, hyQ⟩ hy1
    by_contra hy_ne
    have hy_ne' : y ≠ 1 := fun h ↦ hy_ne (Subtype.ext h)
    have hpQ : IsPGroup q Q := Q.isPGroup
    obtain ⟨k, hk⟩ := hpQ (⟨y, hyQ⟩ : Q)
    have hdvd : orderOf y ∣ q ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
    rw [Nat.dvd_prime_pow hq] at hdvd
    obtain ⟨k', -, hk'⟩ := hdvd
    have hk_pos : 1 ≤ k' := by
      rcases k' with _ | k'
      · exact absurd (orderOf_eq_one_iff.mp (by simpa using hk')) hy_ne'
      · omega
    let y' : H := y ^ q ^ (k' - 1)
    have hy'_ord : orderOf y' = q := by
      have hdiv : q ^ k' / q ^ (k' - 1) = q := by
        have hmul : q ^ k' = q * q ^ (k' - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        rw [hmul, Nat.mul_div_cancel _ (pow_pos hq.pos _)]
      rw [orderOf_pow_of_dvd (pow_ne_zero _ hq.ne_zero)
        (by rw [hk']; exact pow_dvd_pow q (Nat.sub_le k' 1)), hk', hdiv]
    have hx₀_P : x₀ ∈ P := hP_mem x₀ hx₀
    have hcomm : Commute y x₀ := by
      have hconj := congrArg (fun e : MulAut P ↦ (e ⟨x₀, hx₀_P⟩ : H)) hy1
      change y * x₀ * y⁻¹ = x₀ at hconj
      exact mul_inv_eq_iff_eq_mul.mp hconj
    have hcomm' : Commute y' x₀ := hcomm.pow_left _
    have hyx_ord : orderOf (y' * x₀) = q * p := by
      have hcop : (orderOf y').Coprime (orderOf x₀) := by
        rw [hy'_ord, hx₀]; exact (Nat.coprime_primes hq hp).mpr hpq.symm
      rw [hcomm'.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hy'_ord, hx₀]
    have hsub_nilp : Group.IsNilpotent (G × zpowers (y' * x₀)) :=
      haveI : Group.IsNilpotent G := (IsPGroup.of_card hG_card.symm).isNilpotent
      haveI : Group.IsNilpotent (zpowers (y' * x₀)) := inferInstance
      inferInstance
    have hsub_pcg : IsPCG (G × zpowers (y' * x₀)) :=
      IsPCG.of_injective (MonoidHom.prodMap (MonoidHom.id G) (zpowers (y' * x₀)).subtype)
        (Prod.map_injective.mpr ⟨Function.injective_id, Subtype.coe_injective⟩) hPCG
    have hsub_npp : ¬IsPrimePow (Nat.card (G × zpowers (y' * x₀))) := by
      rw [Nat.card_prod, hG_q, Nat.card_zpowers, hyx_ord]
      intro ⟨r, s, hr, hs, hrs⟩
      have hr' := Nat.prime_iff.mpr hr
      have hq_dvd : q ∣ r ^ s := hrs ▸ dvd_mul_right q (q * p)
      have hp_dvd : p ∣ r ^ s := hrs ▸ dvd_mul_of_dvd_right (dvd_mul_left p q) q
      have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hq hr').mp (hq.dvd_of_dvd_pow hq_dvd) |>.symm
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hp hr').mp (hp.dvd_of_dvd_pow hp_dvd) |>.symm
      exact hpq (hrp.symm.trans hrq)
    have hsub_cyc := (thm_1_1.mp hsub_pcg).resolve_left hsub_npp
    obtain ⟨-, r₁, r₂, hr₁, hr₂, hr₁₂, hcard_sub⟩ := hsub_cyc
    rw [Nat.card_prod, hG_q, Nat.card_zpowers, hyx_ord] at hcard_sub
    have hq2_dvd : q ^ 2 ∣ r₁ * r₂ := hcard_sub ▸ ⟨p, by ring⟩
    rcases hq.dvd_mul.mp (dvd_trans (dvd_pow_self q (by decide)) hq2_dvd) with hqr1 | hqr2
    · have h1 : q = r₁ := (Nat.prime_dvd_prime_iff_eq hq hr₁).mp hqr1
      subst h1
      exact hr₁₂ ((Nat.prime_dvd_prime_iff_eq hq hr₂).mp
        ((Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa [sq] using hq2_dvd)))
    · have h1 : q = r₂ := (Nat.prime_dvd_prime_iff_eq hq hr₂).mp hqr2
      subst h1
      exact hr₁₂ ((Nat.prime_dvd_prime_iff_eq hq hr₁).mp
        ((Nat.mul_dvd_mul_iff_right hq.pos).mp (by simpa [sq, mul_comm] using hq2_dvd))).symm
  have : IsCyclic P := isCyclic_of_prime_card hP_card
  have : NeZero p := ⟨hp.ne_zero⟩
  let eP : P ≃* Multiplicative (ZMod p) := mulEquivMultiplicativeZMod hP_card
  let emb : (Q : Subgroup H) →* (ZMod p)ˣ :=
    (mulAutToUnits p).comp ((MulAut.congr eP).toMonoidHom.comp ψ)
  have hemb_inj : Function.Injective emb :=
    (mulAutToUnits_injective p).comp ((MulAut.congr eP).injective.comp hψ_inj)
  have hQ_cyc : IsCyclic (Q : Subgroup H) := isCyclic_of_injective emb hemb_inj
  have hqm_dvd : q ^ m ∣ p - 1 := by
    have hdvd := Subgroup.card_dvd_of_injective emb hemb_inj
    rw [hQ_card, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] at hdvd
    exact hdvd
  have : NeZero (q ^ m) := ⟨pow_ne_zero m hq.ne_zero⟩
  let eQ : (Q : Subgroup H) ≃* Multiplicative (ZMod (q ^ m)) := mulEquivMultiplicativeZMod hQ_card
  let φ : Multiplicative (ZMod (q ^ m)) →* MulAut (Multiplicative (ZMod p)) :=
    (MulAut.congr eP).toMonoidHom.comp (ψ.comp eQ.symm.toMonoidHom)
  have hφ_inj : Function.Injective φ :=
    (MulAut.congr eP).injective.comp (hψ_inj.comp eQ.symm.injective)
  let eSemi : P ⋊[ψ] (Q : Subgroup H) ≃*
      Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m)) :=
    MulEquiv.ofBijective
      (SemidirectProduct.map eP.toMonoidHom eQ.toMonoidHom fun g ↦ by
        ext x
        simp [φ, eQ, MulAut.congr_apply])
      ⟨fun a b hab ↦ by
        have ha : eP a.left = eP b.left := congrArg SemidirectProduct.left hab
        have hb : eQ a.right = eQ b.right := congrArg SemidirectProduct.right hab
        exact SemidirectProduct.ext (eP.injective ha) (eQ.injective hb),
       fun y ↦ ⟨⟨eP.symm y.left, eQ.symm y.right⟩, by
        ext <;> simp⟩⟩
  let eH : H ≃* Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (q ^ m)) :=
    (SemidirectProduct.mulEquivSubgroup hPQ_comp).symm.trans eSemi
  exact ⟨p, q, m, hp, hq, hm_pos, hqm_dvd, hG_q, hG_cyc, φ, hφ_inj, ⟨eH⟩⟩

/-- **Theorem 2.1** (`product:cographs`). Let `G` and `H` be nontrivial finite groups. Then
`G × H` is a power-cograph group iff one of the following holds:
1. `|G|` and `|H|` are powers of the same prime;
2. `G` and `H` are cyclic of distinct prime orders;
3. `G` (resp. `H`) is cyclic of prime order `q` and `H` (resp. `G`) is a faithful semidirect
   product `C_p ⋊ C_{q^m}` with `m ≥ 1` and `q ^ m ∣ p - 1`. -/
theorem thm_2_1 [Finite G] [Finite H] [Nontrivial G] [Nontrivial H] :
    IsPCG (G × H) ↔
      (∃ p a b : ℕ, p.Prime ∧ 0 < a ∧ 0 < b ∧ Nat.card G = p ^ a ∧ Nat.card H = p ^ b) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ IsCyclic G ∧ IsCyclic H ∧
        Nat.card G = p ∧ Nat.card H = q) ∨
      (∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ q ^ m ∣ p - 1 ∧
        ((Nat.card G = q ∧ IsCyclic G ∧ IsFaithfulPrimeSemidirect H p q m) ∨
         (Nat.card H = q ∧ IsCyclic H ∧ IsFaithfulPrimeSemidirect G p q m))) := by
  refine ⟨fun hPCG ↦ ?_, fun h ↦ ?_⟩
  · by_cases hppG : IsPrimePow (Nat.card G)
    · by_cases hppH : IsPrimePow (Nat.card H)
      · obtain ⟨p, a, hp, ha, hG_card⟩ := hppG
        obtain ⟨q, b, hq, hb, hH_card⟩ := hppH
        by_cases hpq : p = q
        · subst hpq
          exact Or.inl ⟨p, a, b, Nat.prime_iff.mpr hp, ha, hb, hG_card.symm, hH_card.symm⟩
        · have : Fact (Nat.Prime p) := ⟨Nat.prime_iff.mpr hp⟩
          have : Fact (Nat.Prime q) := ⟨Nat.prime_iff.mpr hq⟩
          have : Group.IsNilpotent G := (IsPGroup.of_card hG_card.symm).isNilpotent
          have : Group.IsNilpotent H := (IsPGroup.of_card hH_card.symm).isNilpotent
          have : Group.IsNilpotent (G × H) := inferInstance
          have hnpp : ¬IsPrimePow (Nat.card (G × H)) := by
            rw [Nat.card_prod, ← hG_card, ← hH_card]
            intro ⟨r, k, hr, hk, hrk⟩
            have hr' := Nat.prime_iff.mpr hr
            have hp_dvd : p ∣ r ^ k := hrk ▸ dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') _
            have hq_dvd : q ∣ r ^ k := hrk ▸ dvd_mul_of_dvd_right (dvd_pow_self q hb.ne') _
            have hp' := Nat.prime_iff.mpr hp
            have hq' := Nat.prime_iff.mpr hq
            have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hp' hr').mp
              (hp'.dvd_of_dvd_pow hp_dvd) |>.symm
            have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hq' hr').mp
              (hq'.dvd_of_dvd_pow hq_dvd) |>.symm
            exact hpq (hrp.symm.trans hrq)
          obtain ⟨hcyc, r₁, r₂, hr₁, hr₂, hr₁₂, hcard⟩ := (thm_1_1.mp hPCG).resolve_left hnpp
          rw [Nat.card_prod, ← hG_card, ← hH_card] at hcard
          have hp' := Nat.prime_iff.mpr hp
          have hq' := Nat.prime_iff.mpr hq
          have ha1 : a = 1 := by
            by_contra ha_ne
            have ha2 : 2 ≤ a := by omega
            have hp2 : p ^ 2 ∣ r₁ * r₂ := hcard ▸ dvd_mul_of_dvd_left (pow_dvd_pow p ha2) _
            rcases hp'.dvd_mul.mp (dvd_trans (dvd_pow_self p (by decide)) hp2) with h1 | h2
            · have h1' := (Nat.prime_dvd_prime_iff_eq hp' hr₁).mp h1
              subst h1'
              exact hr₁₂ ((Nat.prime_dvd_prime_iff_eq hp' hr₂).mp
                ((Nat.mul_dvd_mul_iff_left hp'.pos).mp (by simpa [sq] using hp2)))
            · have h2' := (Nat.prime_dvd_prime_iff_eq hp' hr₂).mp h2
              subst h2'
              exact hr₁₂ ((Nat.prime_dvd_prime_iff_eq hp' hr₁).mp
                ((Nat.mul_dvd_mul_iff_right hp'.pos).mp
                  (by simpa [sq, mul_comm] using hp2))).symm
          have hb1 : b = 1 := by
            by_contra hb_ne
            have hb2 : 2 ≤ b := by omega
            have hq2 : q ^ 2 ∣ r₁ * r₂ := hcard ▸ dvd_mul_of_dvd_right (pow_dvd_pow q hb2) _
            rcases hq'.dvd_mul.mp (dvd_trans (dvd_pow_self q (by decide)) hq2) with h1 | h2
            · have h1' := (Nat.prime_dvd_prime_iff_eq hq' hr₁).mp h1
              subst h1'
              exact hr₁₂ ((Nat.prime_dvd_prime_iff_eq hq' hr₂).mp
                ((Nat.mul_dvd_mul_iff_left hq'.pos).mp (by simpa [sq] using hq2)))
            · have h2' := (Nat.prime_dvd_prime_iff_eq hq' hr₂).mp h2
              subst h2'
              exact hr₁₂ ((Nat.prime_dvd_prime_iff_eq hq' hr₁).mp
                ((Nat.mul_dvd_mul_iff_right hq'.pos).mp
                  (by simpa [sq, mul_comm] using hq2))).symm
          have hGp : Nat.card G = p := by rw [← hG_card, ha1, pow_one]
          have hHq : Nat.card H = q := by rw [← hH_card, hb1, pow_one]
          exact Or.inr (Or.inl ⟨p, q, hp', hq', hpq, isCyclic_of_prime_card hGp,
            isCyclic_of_prime_card hHq, hGp, hHq⟩)
      · obtain ⟨p, q, m, hp, hq, hm, hdvd, hGq, hGc, hH⟩ :=
          prod_isPCG_only_if_aux hPCG hppH
        exact Or.inr (Or.inr ⟨p, q, m, hp, hq, hm, hdvd, Or.inl ⟨hGq, hGc, hH⟩⟩)
    · have hPCG' : IsPCG (H × G) :=
        isPCG_iff.mpr ((MulEquiv.prodComm (M := G) (N := H)).isCograph_powerGraph_iff.mp
          (isPCG_iff.mp hPCG))
      obtain ⟨p, q, m, hp, hq, hm, hdvd, hHq, hHc, hG⟩ :=
        prod_isPCG_only_if_aux hPCG' hppG
      exact Or.inr (Or.inr ⟨p, q, m, hp, hq, hm, hdvd, Or.inr ⟨hHq, hHc, hG⟩⟩)
  · rcases h with ⟨p, a, b, hp, ha, -, hG, hH⟩ | ⟨p, q, hp, hq, hpq, -, -, hG, hH⟩ |
      ⟨p, q, m, hp, hq, hm, hdvd, hcase⟩
    · exact prod_isPCG_of_prime_pow hp ha hG hH
    · exact prod_isPCG_of_prime_prime hp hq hpq hG hH
    · rcases hcase with ⟨hGq, -, hH⟩ | ⟨hHq, -, hG⟩
      · exact prod_isPCG_of_semidirect hp hq hm hdvd hGq hH
      · exact isPCG_iff.mpr ((MulEquiv.prodComm (M := G) (N := H)).isCograph_powerGraph_iff.mpr
          (isPCG_iff.mp (prod_isPCG_of_semidirect hp hq hm hdvd hHq hG)))

end Papers.arxiv_2106_14217
