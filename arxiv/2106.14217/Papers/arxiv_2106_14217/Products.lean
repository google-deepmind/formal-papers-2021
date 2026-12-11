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
import Papers.arxiv_2106_14217.Examples
import Papers.arxiv_2106_14217.EPPO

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

variable {G : Type*} [Group G]

theorem orderOf_mul_of_commute_prime {x y : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hx : orderOf x = p) (hy : orderOf y = q) (hxy : Commute x y) :
    orderOf (x * y) = p * q := by
  have hcop : (orderOf x).Coprime (orderOf y) := by
    rw [hx, hy]
    exact (Nat.coprime_primes hp hq).mpr hpq
  rw [hxy.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]

theorem orderOf_pow_prime_of_ne {y : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hy : orderOf y = q) : orderOf (y ^ p) = q := by
  rw [Nat.Coprime.orderOf_pow (by rw [hy]; exact (Nat.coprime_primes hq hp).mpr hpq.symm), hy]

/-- **Three primes** (proof of Theorem 2.1). If `x, y, z` have pairwise distinct prime orders
`p, q, r` and `z` commutes with `x` and `y`, then `P(G)` is not a cograph. -/
theorem not_isPCG_of_commute_three_primes [Finite G] {x y z : G} {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hx : orderOf x = p) (hy : orderOf y = q) (hz : orderOf z = r) (hxz : Commute x z)
    (hyz : Commute y z) : ¬IsPCG G := by
  have hzq := orderOf_pow_prime_of_ne hq hr hqr hz
  have hzp := orderOf_pow_prime_of_ne hp hr hpr hz
  refine IsCographWitness.not_isPCG (g := x * z ^ q) (h := y * z ^ p) (p := r) (q := q) (r := p)
    (isCographWitness_iff.mpr ⟨hr, hq, hp, hqr.symm, ?_, ?_, ?_, fun h ↦ absurd h hpq.symm⟩)
  · rw [orderOf_mul_of_commute_prime hp hr hpr hx hzq (hxz.pow_right q), mul_comm]
  · rw [orderOf_mul_of_commute_prime hq hr hqr hy hzp (hyz.pow_right p), mul_comm]
  · rw [(hxz.pow_right q).mul_pow, (hyz.pow_right p).mul_pow, ← hx, ← hy, pow_orderOf_eq_one,
      pow_orderOf_eq_one, one_mul, one_mul, ← pow_mul, ← pow_mul, hx, hy, mul_comm]

/-- **Two subgroups** (proof of Theorem 2.1). If `x` has prime order `p` and commutes with `y`
and `y'` of prime order `q ≠ p`, where `y ∉ ⟨y'⟩`, then `P(G)` is not a cograph. -/
theorem not_isPCG_of_commute_two [Finite G] {x y y' : G} {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hx : orderOf x = p) (hy : orderOf y = q)
    (hy' : orderOf y' = q) (hxy : Commute x y) (hxy' : Commute x y') (hyy : y ∉ zpowers y') :
    ¬IsPCG G := by
  refine IsCographWitness.not_isPCG (g := x * y) (h := x * y') (p := p) (q := q) (r := q)
    (isCographWitness_iff.mpr ⟨hp, hq, hq, hpq, orderOf_mul_of_commute_prime hp hq hpq hx hy hxy,
      orderOf_mul_of_commute_prime hp hq hpq hx hy' hxy', ?_, fun _ hmem ↦ ?_⟩)
  · rw [hxy.mul_pow, hxy'.mul_pow, ← hy, pow_orderOf_eq_one, hy, ← hy', pow_orderOf_eq_one]
  · rw [hxy.mul_pow, hxy'.mul_pow, ← hx, pow_orderOf_eq_one, one_mul, one_mul] at hmem
    have h1 : y ∈ zpowers (y ^ orderOf x) := mem_zpowers_of_orderOf_dvd (c := y) (mem_zpowers y)
      (pow_mem (mem_zpowers y) _) (by rw [hx, orderOf_pow_prime_of_ne hp hq hpq hy, hy])
    exact hyy (zpowers_le_of_mem (zpowers_le_of_mem (pow_mem (mem_zpowers y') _) hmem) h1)

variable {H : Type*} [Group H]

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

end Papers.arxiv_2106_14217
