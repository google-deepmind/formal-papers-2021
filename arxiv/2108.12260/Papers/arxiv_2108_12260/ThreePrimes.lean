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
# Odd-Hole Exclusion and Perfection for `ZMod (p ^ α * q * r)`

This module formalizes the case where the modulus has three distinct prime factors with at most one
prime raised to a power greater than `1`, namely $n = p^\alpha q r$ for distinct primes $p, q, r$
(`arXiv:2108.12260v1`), isolated inside `namespace Papers.arxiv_2108_12260`:

1. **Direct odd-hole exclusion**: `annihilatingIdealGraph (ZMod (p ^ α * q * r))` contains no
   induced odd cycle of length greater than `3` and hence no odd hole (proved in Lean with standard
   axioms).
2. **Complement odd-hole exclusion**: `(annihilatingIdealGraph (ZMod (p ^ α * q * r)))ᶜ` contains
   no induced odd cycle of length greater than `3` and hence no odd hole (proved in Lean with
   standard axioms).
3. **Perfection**: `annihilatingIdealGraph (ZMod (p ^ α * q * r))` is perfect, deduced from the
   Strong Perfect Graph Theorem (`PaperLib.SimpleGraph.IsBerge.isPerfect`).

## Main declarations

* `Papers.arxiv_2108_12260.isEmpty_cycleGraph_annihilatingIdealGraph_three_primes_one_pow`
* `Papers.arxiv_2108_12260.not_hasOddHole_annihilatingIdealGraph_three_primes_one_pow`
* `Papers.arxiv_2108_12260.isEmpty_cycleGraph_compl_annihilatingIdealGraph_three_primes_one_pow`
* `Papers.arxiv_2108_12260.not_hasOddHole_compl_annihilatingIdealGraph_three_primes_one_pow`
* `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_three_primes_one_pow`

## Source correspondence

All references are to `arXiv:2108.12260v1`:

* Lemma 2.4 (Section 2):
  `isEmpty_cycleGraph_annihilatingIdealGraph_three_primes_one_pow`,
  `not_hasOddHole_annihilatingIdealGraph_three_primes_one_pow`.
* Lemma 2.5 (Section 2):
  `isEmpty_cycleGraph_compl_annihilatingIdealGraph_three_primes_one_pow`,
  `not_hasOddHole_compl_annihilatingIdealGraph_three_primes_one_pow`.
* Perfection corollary (Section 2):
  `isPerfect_annihilatingIdealGraph_three_primes_one_pow`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_12260

open SimpleGraph
open PaperLib.SimpleGraph (HasOddHole IsBerge)

section ThreePrimes

/-! ### Internal exponent graph and divisor embedding -/

@[ext]
private structure ThreePrimeExp (α : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : a ≤ α
  hb : b ≤ 1
  hc : c ≤ 1
  hpos : 0 < a ∨ 0 < b ∨ 0 < c
  hlt : a < α ∨ b = 0 ∨ c = 0

private def ThreePrimeExp.swap {α : ℕ} (v : ThreePrimeExp α) : ThreePrimeExp α where
  a := v.a
  b := v.c
  c := v.b
  ha := v.ha
  hb := v.hc
  hc := v.hb
  hpos := by rcases v.hpos with h | h | h <;> simp_all
  hlt := by rcases v.hlt with h | h | h <;> simp_all

private def threePrimeExpGraph (α : ℕ) : SimpleGraph (ThreePrimeExp α) where
  Adj u v := u ≠ v ∧ α ≤ u.a + v.a ∧ 1 ≤ u.b + v.b ∧ 1 ≤ u.c + v.c
  symm := ⟨fun u v h ↦ ⟨h.1.symm, add_comm u.a v.a ▸ h.2.1,
    add_comm u.b v.b ▸ h.2.2.1, add_comm u.c v.c ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma threePrimeExpGraph_adj {α : ℕ} {u v : ThreePrimeExp α} :
    (threePrimeExpGraph α).Adj u v ↔
      u ≠ v ∧ α ≤ u.a + v.a ∧ 1 ≤ u.b + v.b ∧ 1 ≤ u.c + v.c :=
  Iff.rfl

private def threePrimeExpSwapIso (α : ℕ) :
    threePrimeExpGraph α ≃g threePrimeExpGraph α where
  toFun := ThreePrimeExp.swap
  invFun := ThreePrimeExp.swap
  left_inv v := by cases v; rfl
  right_inv v := by cases v; rfl
  map_rel_iff' {u v} := by
    simp only [threePrimeExpGraph_adj]
    constructor <;> rintro ⟨hne, ha, hb, hc⟩
    · exact ⟨fun h ↦ hne (by cases u; cases v; cases h; rfl), ha, hc, hb⟩
    · exact ⟨fun h ↦ hne (by cases u; cases v; cases h; rfl), ha, hc, hb⟩

private noncomputable def divToExpFun {p q r α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (m : {m : ℕ // m ∣ p ^ α * q * r ∧ 1 < m ∧ m < p ^ α * q * r}) : ThreePrimeExp α :=
  let h := exists_exponents_of_dvd_prime_pow_mul_prime_mul_prime hp hq hr hpq hpr hqr m.2.1
  let a := h.choose
  let b := h.choose_spec.choose
  let c := h.choose_spec.choose_spec.choose
  let spec := h.choose_spec.choose_spec.choose_spec
  { a := a
    b := b
    c := c
    ha := spec.1
    hb := spec.2.1
    hc := spec.2.2.1
    hpos := by
      by_contra! h0
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      have hm_eq : m.1 = p ^ a * q ^ b * r ^ c := spec.2.2.2
      rw [ha0, hb0, hc0, pow_zero, pow_zero, pow_zero, mul_one, mul_one] at hm_eq
      have hgt : 1 < m.1 := m.2.2.1
      omega
    hlt := by
      by_contra! h1
      have ha_eq : a = α := by omega
      have hb_eq : b = 1 := by have := spec.2.1; omega
      have hc_eq : c = 1 := by have := spec.2.2.1; omega
      have hm_eq : m.1 = p ^ a * q ^ b * r ^ c := spec.2.2.2
      rw [ha_eq, hb_eq, hc_eq, pow_one, pow_one] at hm_eq
      have hlt' : m.1 < p ^ α * q * r := m.2.2.2
      omega }

private lemma divToExpFun_eq {p q r α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (m : {m : ℕ // m ∣ p ^ α * q * r ∧ 1 < m ∧ m < p ^ α * q * r}) :
    m.1 =
      p ^ (divToExpFun hp hq hr hpq hpr hqr m).a *
        q ^ (divToExpFun hp hq hr hpq hpr hqr m).b *
        r ^ (divToExpFun hp hq hr hpq hpr hqr m).c := by
  exact (exists_exponents_of_dvd_prime_pow_mul_prime_mul_prime
    hp hq hr hpq hpr hqr m.2.1).choose_spec.choose_spec.choose_spec.2.2.2

private noncomputable def divToExpEmbedding {p q r α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    annihilatingDivisorGraph (p ^ α * q * r) ↪g threePrimeExpGraph α where
  toFun := divToExpFun hp hq hr hpq hpr hqr
  inj' m₁ m₂ heq := by
    apply Subtype.ext
    rw [divToExpFun_eq hp hq hr hpq hpr hqr m₁, divToExpFun_eq hp hq hr hpq hpr hqr m₂, heq]
  map_rel_iff' {m₁ m₂} := by
    simp only [threePrimeExpGraph_adj, annihilatingDivisorGraph_adj]
    have hinj :
        divToExpFun hp hq hr hpq hpr hqr m₁ ≠ divToExpFun hp hq hr hpq hpr hqr m₂ ↔ m₁ ≠ m₂ :=
      not_congr ⟨fun h ↦ Subtype.ext (by
        rw [divToExpFun_eq hp hq hr hpq hpr hqr m₁,
          divToExpFun_eq hp hq hr hpq hpr hqr m₂, h]), congrArg _⟩
    have hdvd :
        p ^ α * q * r ∣ m₁.1 * m₂.1 ↔
          α ≤ (divToExpFun hp hq hr hpq hpr hqr m₁).a +
              (divToExpFun hp hq hr hpq hpr hqr m₂).a ∧
            1 ≤ (divToExpFun hp hq hr hpq hpr hqr m₁).b +
              (divToExpFun hp hq hr hpq hpr hqr m₂).b ∧
            1 ≤ (divToExpFun hp hq hr hpq hpr hqr m₁).c +
              (divToExpFun hp hq hr hpq hpr hqr m₂).c := by
      conv_lhs =>
        rw [divToExpFun_eq hp hq hr hpq hpr hqr m₁, divToExpFun_eq hp hq hr hpq hpr hqr m₂]
      exact prime_pow_mul_two_primes_dvd_mul_iff hp hq hr hpq hpr hqr α _ _ _ _ _ _
    exact and_congr hinj hdvd.symm

/-! ### Shared arithmetic and cycle navigation helpers -/

private lemma not_adj_lt_of_bc {α : ℕ} {u v : ThreePrimeExp α}
    (hne : u ≠ v) (hnc : ¬ (threePrimeExpGraph α).Adj u v)
    (hb : 1 ≤ u.b + v.b) (hc : 1 ≤ u.c + v.c) : u.a + v.a < α := by
  have hnot : ¬ (α ≤ u.a + v.a ∧ 1 ≤ u.b + v.b ∧ 1 ≤ u.c + v.c) :=
    fun h ↦ hnc (threePrimeExpGraph_adj.mpr ⟨hne, h⟩)
  omega

private lemma not_adj_b_zero_of_ac {α : ℕ} {u v : ThreePrimeExp α}
    (hne : u ≠ v) (hnc : ¬ (threePrimeExpGraph α).Adj u v)
    (ha : α ≤ u.a + v.a) (hc : 1 ≤ u.c + v.c) : u.b = 0 ∧ v.b = 0 := by
  have hnot : ¬ (α ≤ u.a + v.a ∧ 1 ≤ u.b + v.b ∧ 1 ≤ u.c + v.c) :=
    fun h ↦ hnc (threePrimeExpGraph_adj.mpr ⟨hne, h⟩)
  have hub := u.hb
  have hvb := v.hb
  omega

private lemma not_adj_c_zero_of_ab {α : ℕ} {u v : ThreePrimeExp α}
    (hne : u ≠ v) (hnc : ¬ (threePrimeExpGraph α).Adj u v)
    (ha : α ≤ u.a + v.a) (hb : 1 ≤ u.b + v.b) : u.c = 0 ∧ v.c = 0 := by
  have hnot : ¬ (α ≤ u.a + v.a ∧ 1 ≤ u.b + v.b ∧ 1 ≤ u.c + v.c) :=
    fun h ↦ hnc (threePrimeExpGraph_adj.mpr ⟨hne, h⟩)
  have huc := u.hc
  have hvc := v.hc
  omega

private lemma not_adj_bc_zero_of_a {α : ℕ} {u v : ThreePrimeExp α}
    (hne : u ≠ v) (hnc : ¬ (threePrimeExpGraph α).Adj u v)
    (ha : α ≤ u.a + v.a) : (u.b = 0 ∧ v.b = 0) ∨ (u.c = 0 ∧ v.c = 0) := by
  have hnot : ¬ (α ≤ u.a + v.a ∧ 1 ≤ u.b + v.b ∧ 1 ≤ u.c + v.c) :=
    fun h ↦ hnc (threePrimeExpGraph_adj.mpr ⟨hne, h⟩)
  have hub := u.hb
  have hvb := v.hb
  have huc := u.hc
  have hvc := v.hc
  omega

private lemma bc_sum_one_of_adj {α : ℕ} {u v : ThreePrimeExp α}
    (hadj : (threePrimeExpGraph α).Adj u v)
    (hnu : ¬ (u.b = 1 ∧ u.c = 1)) (hnv : ¬ (v.b = 1 ∧ v.c = 1)) :
    (u.b = 1 ∧ u.c = 0) ∨ (u.b = 0 ∧ u.c = 1) := by
  have hub := u.hb
  have huc := u.hc
  have hvb := v.hb
  have hvc := v.hc
  have hb := hadj.2.2.1
  have hc := hadj.2.2.2
  omega

private lemma compl_adj_unpack {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : Gᶜ.Adj u v) : u ≠ v ∧ ¬ G.Adj u v := by
  rwa [compl_adj] at h

private lemma ne_add_two {V : Type*} {G : SimpleGraph V} {t : ℕ} [NeZero t]
    (ht : 5 ≤ t) (f : cycleGraph t ↪g G) (i : Fin t) : f i ≠ f (i + 2) := by
  open scoped Fin.NatCast in simpa using cycleGraph_ne_add_nat f (k := 2) (by omega) (by omega) i

private lemma ne_add_three {V : Type*} {G : SimpleGraph V} {t : ℕ} [NeZero t]
    (ht : 5 ≤ t) (f : cycleGraph t ↪g G) (i : Fin t) : f i ≠ f (i + 3) := by
  open scoped Fin.NatCast in simpa using cycleGraph_ne_add_nat f (k := 3) (by omega) (by omega) i

/-! ### Direct graph: no induced cycle of length at least `5` -/

private lemma direct_claim1 {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α) (i : Fin t) :
    α < 2 * (f i).a ∨ (f i).b ≠ 0 ∨ (f i).c ≠ 0 := by
  have : NeZero t := ⟨by omega⟩
  by_contra! h
  obtain ⟨ha, hb, hc⟩ := h
  have hp1 := cycleGraph_adj_add_one f (by omega) i
  have hm1 := cycleGraph_adj_sub_one f (by omega) i
  have hne : f (i + 1) ≠ f (i - 1) := by
    simpa [show (i - 1) + 2 = i + 1 by open scoped Fin.CommRing in ring] using
      (ne_add_two ht f (i - 1)).symm
  have hno := cycleGraph_not_adj_add_one_sub_one f ht i
  have hadj : (threePrimeExpGraph α).Adj (f (i + 1)) (f (i - 1)) :=
    ⟨hne, by have := hp1.2.1; have := hm1.2.1; omega,
      by have := hp1.2.2.1; have := hm1.2.2.1; omega,
      by have := hp1.2.2.2; have := hm1.2.2.2; omega⟩
  exact hno hadj

private lemma direct_claim2 {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α) (i : Fin t) :
    2 * (f i).a < α ∨ (f i).b ≠ 1 ∨ (f i).c ≠ 1 := by
  have : NeZero t := ⟨by omega⟩
  by_contra! h
  obtain ⟨ha, hb, hc⟩ := h
  have hne2 : f i ≠ f (i + 2) := ne_add_two ht f i
  have hne3 : f i ≠ f (i + 3) := ne_add_three ht f i
  have hlt2 : (f i).a + (f (i + 2)).a < α :=
    not_adj_lt_of_bc hne2 (cycleGraph_not_adj_add_two f ht i) (by omega) (by omega)
  have hlt3 : (f i).a + (f (i + 3)).a < α :=
    not_adj_lt_of_bc hne3 (cycleGraph_not_adj_add_three f ht i) (by omega) (by omega)
  have h23 := cycleGraph_adj_add_one f (by omega) (i + 2)
  rw [show (i + 2) + 1 = i + 3 by open scoped Fin.CommRing in ring] at h23
  have ha23 := h23.2.1
  omega

private lemma direct_claim3_aux {α t : ℕ} [NeZero t] (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α)
    (hb0 : (f 0).b = 1) (hc0 : (f 0).c = 1)
    (hb1 : (f 1).b = 0) (hbm1 : (f (-1)).b = 0) : False := by
  have h01 := cycleGraph_adj_zero_one f (by omega)
  have h0m1 := cycleGraph_adj_zero_neg_one f (by omega)
  have h12 := cycleGraph_adj_one_two f (by omega)
  have hm12 := cycleGraph_adj_neg_one_neg_two f (by omega)
  have h23 := cycleGraph_adj_two_three f (by omega)
  have hm23 := cycleGraph_adj_neg_two_neg_three f (by omega)
  have hne03 : f 0 ≠ f 3 := by simpa using ne_add_three ht f 0
  have hlt03 : (f 0).a + (f 3).a < α :=
    not_adj_lt_of_bc hne03 (cycleGraph_not_adj_zero_three f ht) (by omega) (by omega)
  have hne2m1 : f 2 ≠ f (-1) := by
    simpa [show (-1 : Fin t) + 3 = 2 by open scoped Fin.CommRing in ring] using
      (ne_add_three ht f (-1)).symm
  have hb2 : (f 2).b = 1 := by have := (f 2).hb; have := h12.2.2.1; omega
  have ha2m1 : α ≤ (f 2).a + (f (-1)).a := by
    have := h0m1.2.1; have := h23.2.1; omega
  have hcm1 : (f (-1)).c = 0 :=
    (not_adj_c_zero_of_ab hne2m1 (cycleGraph_not_adj_two_neg_one f ht)
      ha2m1 (by omega)).2
  have hcm2 : (f (-2)).c = 1 := by
    have := (f (-2)).hc; have := hm12.2.2.2; omega
  have hbm2 : (f (-2)).b = 1 := by
    have := (f (-2)).hb; have := hm12.2.2.1; omega
  have hne1m2 : f 1 ≠ f (-2) := by
    simpa [show (-2 : Fin t) + 3 = 1 by open scoped Fin.CommRing in ring] using
      (ne_add_three ht f (-2)).symm
  have hlt1m2 : (f 1).a + (f (-2)).a < α :=
    not_adj_lt_of_bc hne1m2 (cycleGraph_not_adj_one_neg_two f ht) (by omega) (by omega)
  have hne0m3 : f 0 ≠ f (-3) := by
    simpa [show (-3 : Fin t) + 3 = 0 by open scoped Fin.CommRing in ring] using
      (ne_add_three ht f (-3)).symm
  have ha0m3 : α ≤ (f 0).a + (f (-3)).a := by
    have := h01.2.1; have := hm23.2.1; omega
  exact cycleGraph_not_adj_zero_neg_three f ht
    ⟨hne0m3, ha0m3, by omega, by omega⟩

private lemma direct_claim3 {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α) (i : Fin t) :
    α < 2 * (f i).a ∨ (f i).b ≠ 1 ∨ (f i).c ≠ 1 := by
  have : NeZero t := ⟨by omega⟩
  by_contra! h
  obtain ⟨ha, hb, hc⟩ := h
  let g : cycleGraph t ↪g threePrimeExpGraph α := embeddingRotate f i
  have hg01 := cycleGraph_adj_zero_one g (by omega)
  have hg0m1 := cycleGraph_adj_zero_neg_one g (by omega)
  have ha1m1 : α ≤ (g 1).a + (g (-1)).a := by
    have ha0 : 2 * (g 0).a ≤ α := by simpa [g] using ha
    have := hg01.2.1; have := hg0m1.2.1; omega
  have hne1m1 : g 1 ≠ g (-1) := by
    simpa [show (-1 : Fin t) + 2 = 1 by open scoped Fin.CommRing in ring] using
      (ne_add_two ht g (-1)).symm
  rcases not_adj_bc_zero_of_a hne1m1 (cycleGraph_not_adj_one_neg_one g ht) ha1m1 with
    ⟨hb1, hbm1⟩ | ⟨hc1, hcm1⟩
  · exact direct_claim3_aux ht g (by simpa [g] using hb)
      (by simpa [g] using hc) hb1 hbm1
  · exact direct_claim3_aux ht ((threePrimeExpSwapIso α).toEmbedding.comp g)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using hc)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using hb)
      hc1 hcm1

private lemma direct_bc_sum_one {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α) (i : Fin t) :
    ((f i).b = 1 ∧ (f i).c = 0) ∨ ((f i).b = 0 ∧ (f i).c = 1) := by
  have : NeZero t := ⟨by omega⟩
  have not_both : ∀ j : Fin t, ¬ ((f j).b = 1 ∧ (f j).c = 1) := fun j ⟨hb, hc⟩ ↦ by
    have h2 := direct_claim2 ht f j
    have h3 := direct_claim3 ht f j
    omega
  exact bc_sum_one_of_adj (cycleGraph_adj_add_one f (by omega) i) (not_both i) (not_both (i + 1))

private lemma direct_claim4_aux {α t : ℕ} [NeZero t] (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α)
    (ha0 : 2 * (f 0).a ≤ α) (hc0 : (f 0).c = 0) : False := by
  have h01 := cycleGraph_adj_zero_one f (by omega)
  have h0m1 := cycleGraph_adj_zero_neg_one f (by omega)
  have hc1 : (f 1).c = 1 := by have := (f 1).hc; have := h01.2.2.2; omega
  have hcm1 : (f (-1)).c = 1 := by have := (f (-1)).hc; have := h0m1.2.2.2; omega
  have hne1m1 : f 1 ≠ f (-1) := by
    simpa [show (-1 : Fin t) + 2 = 1 by open scoped Fin.CommRing in ring] using
      (ne_add_two ht f (-1)).symm
  have ha1m1 : α ≤ (f 1).a + (f (-1)).a := by
    have := h01.2.1; have := h0m1.2.1; omega
  have ⟨hb1, hbm1⟩ :=
    not_adj_b_zero_of_ac hne1m1 (cycleGraph_not_adj_one_neg_one f ht) ha1m1 (by omega)
  have h12 := cycleGraph_adj_one_two f (by omega)
  have hm12 := cycleGraph_adj_neg_one_neg_two f (by omega)
  have hb2 : (f 2).b = 1 := by have := (f 2).hb; have := h12.2.2.1; omega
  have hbm2 : (f (-2)).b = 1 := by have := (f (-2)).hb; have := hm12.2.2.1; omega
  have hne2m1 : f 2 ≠ f (-1) := by
    simpa [show (-1 : Fin t) + 3 = 2 by open scoped Fin.CommRing in ring] using
      (ne_add_three ht f (-1)).symm
  have hlt2m1 : (f 2).a + (f (-1)).a < α :=
    not_adj_lt_of_bc hne2m1 (cycleGraph_not_adj_two_neg_one f ht) (by omega) (by omega)
  have hne1m2 : f 1 ≠ f (-2) := by
    simpa [show (-2 : Fin t) + 3 = 1 by open scoped Fin.CommRing in ring] using
      (ne_add_three ht f (-2)).symm
  have ha1m2 : α ≤ (f 1).a + (f (-2)).a := by
    have := h12.2.1; have := hm12.2.1; omega
  exact cycleGraph_not_adj_one_neg_two f ht
    ⟨hne1m2, ha1m2, by omega, by omega⟩

private lemma direct_claim4 {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α) (i : Fin t) :
    α < 2 * (f i).a := by
  have : NeZero t := ⟨by omega⟩
  by_contra! ha
  let g : cycleGraph t ↪g threePrimeExpGraph α := embeddingRotate f i
  rcases direct_bc_sum_one ht f i with ⟨_, hc⟩ | ⟨hb, _⟩
  · exact direct_claim4_aux ht g (by simpa [g] using ha) (by simpa [g] using hc)
  · exact direct_claim4_aux ht ((threePrimeExpSwapIso α).toEmbedding.comp g)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using ha)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using hb)

private lemma threePrimeExpGraph_no_cycle_aux {α t : ℕ} [NeZero t] (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α) (hb0 : (f 0).b = 1) (hc0 : (f 0).c = 0) :
    False := by
  have ha0 := direct_claim4 ht f 0
  have ha2 := direct_claim4 ht f 2
  have ha3 := direct_claim4 ht f 3
  have hne02 : f 0 ≠ f 2 := by simpa using ne_add_two ht f 0
  have hc2 : (f 2).c = 0 :=
    (not_adj_c_zero_of_ab hne02 (cycleGraph_not_adj_zero_two f ht) (by omega) (by omega)).2
  have h23 := cycleGraph_adj_two_three f (by omega)
  have hc3 : (f 3).c = 1 := by have := (f 3).hc; have := h23.2.2.2; omega
  have hne03 : f 0 ≠ f 3 := by simpa using ne_add_three ht f 0
  exact cycleGraph_not_adj_zero_three f ht
    ⟨hne03, by omega, by omega, by omega⟩

private lemma threePrimeExpGraph_no_cycle {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g threePrimeExpGraph α) : False := by
  have : NeZero t := ⟨by omega⟩
  rcases direct_bc_sum_one ht f 0 with ⟨hb0, hc0⟩ | ⟨hb0, hc0⟩
  · exact threePrimeExpGraph_no_cycle_aux ht f hb0 hc0
  · exact threePrimeExpGraph_no_cycle_aux ht ((threePrimeExpSwapIso α).toEmbedding.comp f)
      (by simpa [threePrimeExpSwapIso, ThreePrimeExp.swap] using hc0)
      (by simpa [threePrimeExpSwapIso, ThreePrimeExp.swap] using hb0)

/-! ### Complement graph: no induced cycle of length at least `5` -/

private lemma compl_claim1 {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ) (i : Fin t) :
    α < 2 * (f i).a ∨ (f i).b ≠ 0 ∨ (f i).c ≠ 0 := by
  have : NeZero t := ⟨by omega⟩
  by_contra! h
  obtain ⟨ha, hb, hc⟩ := h
  have h2 := compl_cycleGraph_adj_add_two f ht i
  have h3 := compl_cycleGraph_adj_add_three f ht i
  have hnc := compl_adj_unpack (cycleGraph_adj_add_one f (by omega) (i + 2))
  rw [show (i + 2) + 1 = i + 3 by open scoped Fin.CommRing in ring] at hnc
  have hadj : (threePrimeExpGraph α).Adj (f (i + 2)) (f (i + 3)) :=
    ⟨hnc.1, by have := h2.2.1; have := h3.2.1; omega,
      by have := h2.2.2.1; have := h3.2.2.1; omega,
      by have := h2.2.2.2; have := h3.2.2.2; omega⟩
  exact hnc.2 hadj

private lemma compl_claim2 {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ) (i : Fin t) :
    2 * (f i).a < α ∨ (f i).b ≠ 1 ∨ (f i).c ≠ 1 := by
  have : NeZero t := ⟨by omega⟩
  by_contra! h
  obtain ⟨ha, hb, hc⟩ := h
  have h1 := compl_adj_unpack (cycleGraph_adj_add_one f (by omega) i)
  have h2 := compl_adj_unpack (cycleGraph_adj_sub_one f (by omega) i)
  have hlt1 : (f i).a + (f (i + 1)).a < α :=
    not_adj_lt_of_bc h1.1 h1.2 (by omega) (by omega)
  have hlt2 : (f i).a + (f (i - 1)).a < α :=
    not_adj_lt_of_bc h2.1 h2.2 (by omega) (by omega)
  have hadj := compl_cycleGraph_adj_add_one_sub_one f ht i
  have ha12 := hadj.2.1
  omega

private lemma compl_claim3_aux {α t : ℕ} [NeZero t] (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ)
    (hb0 : (f 0).b = 1) (hc0 : (f 0).c = 1)
    (hb2 : (f 2).b = 0) (hb3 : (f 3).b = 0) : False := by
  have h02 := compl_cycleGraph_adj_zero_two f ht
  have h03 := compl_cycleGraph_adj_zero_three f ht
  have h13 := compl_cycleGraph_adj_one_three f ht
  have h2m1 := compl_cycleGraph_adj_two_neg_one f ht
  have h1m1 := compl_cycleGraph_adj_one_neg_one f ht
  have h0m2 := compl_cycleGraph_adj_zero_neg_two f ht
  have hb1 : (f 1).b = 1 := by have := (f 1).hb; have := h13.2.2.1; omega
  have hbm1 : (f (-1)).b = 1 := by have := (f (-1)).hb; have := h2m1.2.2.1; omega
  have h01 := compl_adj_unpack (cycleGraph_adj_zero_one f (by omega))
  have h0m1 := compl_adj_unpack (cycleGraph_adj_zero_neg_one f (by omega))
  have hlt01 : (f 0).a + (f 1).a < α :=
    not_adj_lt_of_bc h01.1 h01.2 (by omega) (by omega)
  have hlt0m1 : (f 0).a + (f (-1)).a < α :=
    not_adj_lt_of_bc h0m1.1 h0m1.2 (by omega) (by omega)
  have hm1m2 := compl_adj_unpack (cycleGraph_adj_neg_one_neg_two f (by omega))
  have ham1m2 : α ≤ (f (-1)).a + (f (-2)).a := by
    have := h1m1.2.1; have := h0m2.2.1; omega
  have hcm1 : (f (-1)).c = 0 :=
    (not_adj_c_zero_of_ab hm1m2.1 hm1m2.2 ham1m2 (by omega)).1
  have h12 := compl_adj_unpack (cycleGraph_adj_one_two f (by omega))
  have ha12 : α ≤ (f 1).a + (f 2).a := by
    have := h1m1.2.1; have := h02.2.1; omega
  have hc1 : (f 1).c = 0 :=
    (not_adj_c_zero_of_ab h12.1 h12.2 ha12 (by omega)).1
  have hc1m1 := h1m1.2.2.2
  omega

private lemma compl_claim3 {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ) (i : Fin t) :
    α < 2 * (f i).a ∨ (f i).b ≠ 1 ∨ (f i).c ≠ 1 := by
  have : NeZero t := ⟨by omega⟩
  by_contra! h
  obtain ⟨ha, hb, hc⟩ := h
  let g : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ := embeddingRotate f i
  have hg02 := compl_cycleGraph_adj_zero_two g ht
  have hg03 := compl_cycleGraph_adj_zero_three g ht
  have ha23 : α ≤ (g 2).a + (g 3).a := by
    have ha0 : 2 * (g 0).a ≤ α := by simpa [g] using ha
    have := hg02.2.1; have := hg03.2.1; omega
  have h23 := compl_adj_unpack (cycleGraph_adj_two_three g (by omega))
  rcases not_adj_bc_zero_of_a h23.1 h23.2 ha23 with ⟨hb2, hb3⟩ | ⟨hc2, hc3⟩
  · exact compl_claim3_aux ht g (by simpa [g] using hb) (by simpa [g] using hc) hb2 hb3
  · exact compl_claim3_aux ht ((threePrimeExpSwapIso α).compl.toEmbedding.comp g)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using hc)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using hb)
      hc2 hc3

private lemma compl_not_both_one {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ) (j : Fin t) :
    ¬ ((f j).b = 1 ∧ (f j).c = 1) := fun ⟨hb, hc⟩ ↦ by
  have h2 := compl_claim2 ht f j
  have h3 := compl_claim3 ht f j
  omega

private lemma compl_bc_sum_one {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ) (i : Fin t) :
    ((f i).b = 1 ∧ (f i).c = 0) ∨ ((f i).b = 0 ∧ (f i).c = 1) := by
  have : NeZero t := ⟨by omega⟩
  exact bc_sum_one_of_adj (compl_cycleGraph_adj_add_two f ht i)
    (compl_not_both_one ht f i) (compl_not_both_one ht f (i + 2))

private lemma compl_claim4_aux {α t : ℕ} [NeZero t] (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ)
    (ha0 : 2 * (f 0).a ≤ α) (hb0 : (f 0).b = 1) (hc0 : (f 0).c = 0) : False := by
  have h02 := compl_cycleGraph_adj_zero_two f ht
  have h03 := compl_cycleGraph_adj_zero_three f ht
  have hc2 : (f 2).c = 1 := by have := (f 2).hc; have := h02.2.2.2; omega
  have hc3 : (f 3).c = 1 := by have := (f 3).hc; have := h03.2.2.2; omega
  have h23 := compl_adj_unpack (cycleGraph_adj_two_three f (by omega))
  have ha23 : α ≤ (f 2).a + (f 3).a := by
    have := h02.2.1; have := h03.2.1; omega
  have ⟨hb2, hb3⟩ := not_adj_b_zero_of_ac h23.1 h23.2 ha23 (by omega)
  have h13 := compl_cycleGraph_adj_one_three f ht
  have hb1 : (f 1).b = 1 := by have := (f 1).hb; have := h13.2.2.1; omega
  have h12 := compl_adj_unpack (cycleGraph_adj_one_two f (by omega))
  have hlt12 : (f 1).a + (f 2).a < α :=
    not_adj_lt_of_bc h12.1 h12.2 (by omega) (by omega)
  have h1m1 := compl_cycleGraph_adj_one_neg_one f ht
  have h0m1 := compl_adj_unpack (cycleGraph_adj_zero_neg_one f (by omega))
  have ha0m1 : α ≤ (f 0).a + (f (-1)).a := by
    have := h02.2.1; have := h1m1.2.1; omega
  have hcm1 : (f (-1)).c = 0 :=
    (not_adj_c_zero_of_ab h0m1.1 h0m1.2 ha0m1 (by omega)).2
  have hc1 : (f 1).c = 1 := by have := (f 1).hc; have := h1m1.2.2.2; omega
  exact compl_not_both_one ht f 1 ⟨hb1, hc1⟩

private lemma compl_claim4 {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ) (i : Fin t) :
    α < 2 * (f i).a := by
  have : NeZero t := ⟨by omega⟩
  by_contra! ha
  let g : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ := embeddingRotate f i
  rcases compl_bc_sum_one ht f i with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · exact compl_claim4_aux ht g (by simpa [g] using ha) (by simpa [g] using hb)
      (by simpa [g] using hc)
  · exact compl_claim4_aux ht ((threePrimeExpSwapIso α).compl.toEmbedding.comp g)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using ha)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using hc)
      (by simpa [g, threePrimeExpSwapIso, ThreePrimeExp.swap] using hb)

private lemma compl_threePrimeExpGraph_no_cycle_aux {α t : ℕ} [NeZero t] (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ) (hc0 : (f 0).c = 0) : False := by
  have h02 := compl_cycleGraph_adj_zero_two f ht
  have h03 := compl_cycleGraph_adj_zero_three f ht
  have hc2 : (f 2).c = 1 := by have := (f 2).hc; have := h02.2.2.2; omega
  have hc3 : (f 3).c = 1 := by have := (f 3).hc; have := h03.2.2.2; omega
  have ha1 := compl_claim4 ht f 1
  have ha2 := compl_claim4 ht f 2
  have ha3 := compl_claim4 ht f 3
  have h23 := compl_adj_unpack (cycleGraph_adj_two_three f (by omega))
  have ⟨hb2, hb3⟩ := not_adj_b_zero_of_ac h23.1 h23.2 (by omega) (by omega)
  have h12 := compl_adj_unpack (cycleGraph_adj_one_two f (by omega))
  have ⟨hb1, _⟩ := not_adj_b_zero_of_ac h12.1 h12.2 (by omega) (by omega)
  have h13 := compl_cycleGraph_adj_one_three f ht
  have hb13 := h13.2.2.1
  omega

private lemma compl_threePrimeExpGraph_no_cycle {α t : ℕ} (ht : 5 ≤ t)
    (f : cycleGraph t ↪g (threePrimeExpGraph α)ᶜ) : False := by
  have : NeZero t := ⟨by omega⟩
  rcases compl_bc_sum_one ht f 0 with ⟨_, hc0⟩ | ⟨hb0, _⟩
  · exact compl_threePrimeExpGraph_no_cycle_aux ht f hc0
  · exact compl_threePrimeExpGraph_no_cycle_aux ht
      ((threePrimeExpSwapIso α).compl.toEmbedding.comp f)
      (by simpa [threePrimeExpSwapIso, ThreePrimeExp.swap] using hb0)

/-! ### Main theorems for `ZMod (p ^ α * q * r)` -/

/-- For pairwise distinct primes `p, q, r` and any `α : ℕ`, the annihilating-ideal graph
`annihilatingIdealGraph (ZMod (p ^ α * q * r))` has no induced odd cycle of length strictly
greater than `3`. -/
theorem isEmpty_cycleGraph_annihilatingIdealGraph_three_primes_one_pow
    {p q r α : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ {t : ℕ}, Odd t → 3 < t →
      IsEmpty (cycleGraph t ↪g annihilatingIdealGraph (ZMod (p ^ α * q * r))) := by
  intro t hodd ht
  obtain ⟨k, rfl⟩ := hodd
  have ht5 : 5 ≤ 2 * k + 1 := by omega
  refine ⟨fun f ↦ ?_⟩
  let g : cycleGraph (2 * k + 1) ↪g threePrimeExpGraph α :=
    (divToExpEmbedding hp hq hr hpq hpr hqr).comp
      ((annihilatingIdealGraphIso (p ^ α * q * r)).toEmbedding.comp f)
  exact threePrimeExpGraph_no_cycle ht5 g

/-- For pairwise distinct primes `p, q, r` and any `α : ℕ`, the annihilating-ideal graph
`annihilatingIdealGraph (ZMod (p ^ α * q * r))` contains no odd hole. -/
theorem not_hasOddHole_annihilatingIdealGraph_three_primes_one_pow
    {p q r α : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (p ^ α * q * r))) :=
  not_hasOddHole_of_three_lt
    (fun _ hodd ht ↦ isEmpty_cycleGraph_annihilatingIdealGraph_three_primes_one_pow
      hp hq hr hpq hpr hqr hodd ht)

/-- For pairwise distinct primes `p, q, r` and any `α : ℕ`, the complement of
`annihilatingIdealGraph (ZMod (p ^ α * q * r))` has no induced odd cycle of length strictly
greater than `3`. -/
theorem isEmpty_cycleGraph_compl_annihilatingIdealGraph_three_primes_one_pow
    {p q r α : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ {t : ℕ}, Odd t → 3 < t →
      IsEmpty (cycleGraph t ↪g (annihilatingIdealGraph (ZMod (p ^ α * q * r)))ᶜ) := by
  intro t hodd ht
  obtain ⟨k, rfl⟩ := hodd
  have ht5 : 5 ≤ 2 * k + 1 := by omega
  refine ⟨fun f ↦ ?_⟩
  let g : cycleGraph (2 * k + 1) ↪g (threePrimeExpGraph α)ᶜ :=
    (Embedding.complEquiv (divToExpEmbedding hp hq hr hpq hpr hqr)).comp
      ((Embedding.complEquiv (annihilatingIdealGraphIso (p ^ α * q * r)).toEmbedding).comp f)
  exact compl_threePrimeExpGraph_no_cycle ht5 g

/-- For pairwise distinct primes `p, q, r` and any `α : ℕ`, the complement of
`annihilatingIdealGraph (ZMod (p ^ α * q * r))` contains no odd hole. -/
theorem not_hasOddHole_compl_annihilatingIdealGraph_three_primes_one_pow
    {p q r α : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (p ^ α * q * r)))ᶜ :=
  not_hasOddHole_of_three_lt
    (fun _ hodd ht ↦ isEmpty_cycleGraph_compl_annihilatingIdealGraph_three_primes_one_pow
      hp hq hr hpq hpr hqr hodd ht)

/-- For pairwise distinct primes `p, q, r` and any `α : ℕ`, the annihilating-ideal graph
`annihilatingIdealGraph (ZMod (p ^ α * q * r))` is perfect. -/
theorem isPerfect_annihilatingIdealGraph_three_primes_one_pow
    {p q r α : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (annihilatingIdealGraph (ZMod (p ^ α * q * r))).IsPerfect :=
  IsBerge.isPerfect
    ⟨not_hasOddHole_annihilatingIdealGraph_three_primes_one_pow hp hq hr hpq hpr hqr,
      not_hasOddHole_compl_annihilatingIdealGraph_three_primes_one_pow hp hq hr hpq hpr hqr⟩

end ThreePrimes

end Papers.arxiv_2108_12260
