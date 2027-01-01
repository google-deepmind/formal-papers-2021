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

/-!
# Minimal non-power-cograph groups (Theorem 3.1)

Cameron–Manna–Mehatari, *On finite groups whose power graph is a cograph*, Section 3
(`main.tex:305–390`).

## Main declarations

- `IsCographWitness g h p q r`: `o(g) = p r`, `o(h) = p q` with primes `p ≠ q`, `r`,
  `g^r = h^q`, and `g^p ∉ ⟨h^p⟩` if `q = r`.
- `IsCographWitness.isInducedP4`: then `(g, g^r, h, h^p)` is an induced `P₄` of `P(G)`.
- `thm_3_1`: **Theorem 3.1**: `P(G)` is not a cograph iff such `g, h` exist.
- `cor_3_3`: **Corollary 3.3**: `P(G)` is a cograph iff its induced subgraph on the elements
  whose order is a prime or a product of two primes is a cograph.
- `not_isPCG_of_four_six`: the *4-6 test* (`main.tex:382–389`).
-/

public section

open Subgroup

namespace Papers.arxiv_2106_14217

variable {G : Type*} [Group G]

/-- The configuration of Theorem 3.1: primes `p ≠ q` and `r`, `o(g) = p r`, `o(h) = p q`,
`g^r = h^q`, and `g^p ∉ ⟨h^p⟩` in case `q = r`. -/
def IsCographWitness (g h : G) (p q r : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ orderOf g = p * r ∧ orderOf h = p * q ∧
    g ^ r = h ^ q ∧ (q = r → g ^ p ∉ zpowers (h ^ p))

theorem isCographWitness_iff {g h : G} {p q r : ℕ} :
    IsCographWitness g h p q r ↔
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ orderOf g = p * r ∧ orderOf h = p * q ∧
        g ^ r = h ^ q ∧ (q = r → g ^ p ∉ zpowers (h ^ p)) := Iff.rfl

/-- If `o(y) = m` and `k ∣ m`, then `o(y^k) = m / k`. -/
theorem orderOf_pow_eq_div {y : G} {m k : ℕ} (hy : orderOf y = m) (hk : k ≠ 0) (hkm : k ∣ m) :
    orderOf (y ^ k) = m / k := by
  rw [orderOf_pow_of_dvd hk (hy ▸ hkm), hy]

/-- An element of order `m` for every divisor `m` of `o(x)`. -/
theorem orderOf_pow_div {x : G} {m : ℕ} (hx : 0 < orderOf x) (hm : m ∣ orderOf x) :
    orderOf (x ^ (orderOf x / m)) = m := by
  have hk : orderOf x / m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hx hm) (Nat.pos_of_dvd_of_pos hm hx)).ne'
  rw [orderOf_pow_of_dvd hk (Nat.div_dvd_of_dvd hm), Nat.div_div_self hm hx.ne']

section Witness

variable {g h : G} {p q r : ℕ}

theorem IsCographWitness.orderOf_pow_r (hw : IsCographWitness g h p q r) :
    orderOf (g ^ r) = p := by
  obtain ⟨hp, -, hr, -, hg, -⟩ := hw
  rw [orderOf_pow_eq_div hg hr.ne_zero (dvd_mul_left r p), Nat.mul_div_cancel _ hr.pos]

theorem IsCographWitness.orderOf_pow_p (hw : IsCographWitness g h p q r) :
    orderOf (h ^ p) = q := by
  obtain ⟨hp, -, -, -, -, hh, -⟩ := hw
  rw [orderOf_pow_eq_div hh hp.ne_zero (dvd_mul_right p q), Nat.mul_div_cancel_left _ hp.pos]

theorem IsCographWitness.orderOf_g_pow_p (hw : IsCographWitness g h p q r) :
    orderOf (g ^ p) = r := by
  obtain ⟨hp, -, -, -, hg, -⟩ := hw
  rw [orderOf_pow_eq_div hg hp.ne_zero (dvd_mul_right p r), Nat.mul_div_cancel_left _ hp.pos]

/-- **Theorem 3.1, converse direction.** A witness `(g, h)` yields the induced path
`(g, g^r = h^q, h, h^p)` in `P(G)`. -/
theorem IsCographWitness.isInducedP4 [Finite G] (hw : IsCographWitness g h p q r) :
    (Group.powerGraph G).Adj g (g ^ r) ∧ (Group.powerGraph G).Adj (g ^ r) h ∧
      (Group.powerGraph G).Adj h (h ^ p) ∧ ¬(Group.powerGraph G).Adj g h ∧
      ¬(Group.powerGraph G).Adj g (h ^ p) ∧ ¬(Group.powerGraph G).Adj (g ^ r) (h ^ p) := by
  have hgr := hw.orderOf_pow_r
  have hhp := hw.orderOf_pow_p
  have hgp := hw.orderOf_g_pow_p
  obtain ⟨hp, hq, hr, hpq, hg, hh, hgh, hcond⟩ := hw
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have key : ∀ c : G, q = r → g ^ p ∈ zpowers c → h ^ p ∈ zpowers c → False :=
    fun c hqr h1 h2 ↦ hcond hqr (mem_zpowers_of_orderOf_dvd h1 h2 (by rw [hgp, hhp, hqr]))
  have hdvd : ∀ {x y : G}, x ∈ zpowers y → orderOf x ∣ orderOf y :=
    fun hxy ↦ orderOf_dvd_of_mem_zpowers hxy
  have hpq' : ¬p ∣ q := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hqp' : ¬q ∣ p := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  refine ⟨Group.powerGraph_adj.mpr ⟨fun he ↦ ?_, Or.inr (pow_mem (mem_zpowers g) r)⟩,
    Group.powerGraph_adj.mpr ⟨fun he ↦ ?_, Or.inl (hgh ▸ pow_mem (mem_zpowers h) q)⟩,
    Group.powerGraph_adj.mpr ⟨fun he ↦ ?_, Or.inr (pow_mem (mem_zpowers h) p)⟩, ?_, ?_, ?_⟩
  · have := congrArg orderOf he
    rw [hg, hgr] at this
    nlinarith
  · have := congrArg orderOf he
    rw [hgr, hh] at this
    nlinarith
  · have := congrArg orderOf he
    rw [hh, hhp] at this
    nlinarith
  · rintro ⟨-, h1 | h1⟩
    · have h2 : r ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos (hg ▸ hh ▸ hdvd h1)
      exact key h ((Nat.prime_dvd_prime_iff_eq hr hq).mp h2).symm (pow_mem h1 p)
        (pow_mem (mem_zpowers h) p)
    · have h2 : q ∣ r := Nat.dvd_of_mul_dvd_mul_left hp.pos (hg ▸ hh ▸ hdvd h1)
      exact key g ((Nat.prime_dvd_prime_iff_eq hq hr).mp h2) (pow_mem (mem_zpowers g) p)
        (pow_mem h1 p)
  · rintro ⟨-, h1 | h1⟩
    · exact hpq' ((dvd_mul_right p r).trans (hg ▸ hhp ▸ hdvd h1))
    · rcases (Nat.Prime.dvd_mul hq).mp (hhp ▸ hg ▸ hdvd h1) with h2 | h2
      · exact hqp' h2
      · exact key g ((Nat.prime_dvd_prime_iff_eq hq hr).mp h2) (pow_mem (mem_zpowers g) p) h1
  · rintro ⟨-, h1 | h1⟩
    · have := hdvd h1
      rw [hgr, hhp] at this
      exact hpq' this
    · have := hdvd h1
      rw [hgr, hhp] at this
      exact hqp' this

/-- **Theorem 3.1, converse direction.** If a witness exists, then `P(G)` is not a cograph. -/
theorem IsCographWitness.not_isPCG [Finite G] (hw : IsCographWitness g h p q r) : ¬IsPCG G := by
  rw [isPCG_iff, SimpleGraph.isCograph_iff_forall_four]
  intro hP
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.isInducedP4
  exact hP g (g ^ r) h (h ^ p) ⟨h1, h2, h3, h4, h5, h6⟩

/-- A witness inside a subgroup `K` is a witness of `K`. -/
theorem IsCographWitness.subgroup (hw : IsCographWitness g h p q r) (K : Subgroup G)
    (hg : g ∈ K) (hh : h ∈ K) : IsCographWitness (⟨g, hg⟩ : K) ⟨h, hh⟩ p q r := by
  obtain ⟨hp, hq, hr, hpq, hog, hoh, hgh, hcond⟩ := hw
  refine ⟨hp, hq, hr, hpq, by rw [Subgroup.orderOf_mk, hog], by rw [Subgroup.orderOf_mk, hoh],
    Subtype.ext (by simpa using hgh), fun hqr hmem ↦ hcond hqr ?_⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem
  exact mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩

end Witness

/-- Elements in the same cyclic subgroup `⟨c⟩` commute. -/
private theorem commute_of_mem_zpowers {c x y : G} (hx : x ∈ zpowers c) (hy : y ∈ zpowers c) :
    Commute x y := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
  exact Commute.zpow_zpow_self c i j

/-- In a cyclic group of prime order `p ≠ q`, every element `x` has a `q`-th root `u` of order
`p` (namely `u = x ^ (q ^ (p - 2))`). -/
private theorem exists_pow_eq_of_orderOf_prime {x : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hx : orderOf x = p) :
    ∃ u : G, u ∈ zpowers x ∧ orderOf u = p ∧ u ^ q = x := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  refine ⟨x ^ (q ^ (p - 2)), pow_mem (mem_zpowers x) _, ?_, ?_⟩
  · rw [Nat.Coprime.orderOf_pow (by rw [hx]; exact Nat.Coprime.pow_right _ hcop), hx]
  · rw [← pow_mul, ← pow_succ]
    have hp2 : p - 2 + 1 = p - 1 := by have := hp.two_le; omega
    rw [hp2]
    conv_rhs => rw [← pow_one x]
    rw [pow_eq_pow_iff_modEq, hx]
    have := Nat.ModEq.pow_totient hcop.symm
    rwa [Nat.totient_prime hp] at this

/-- The configuration produced in the main case of the proof of Theorem 3.1: `o(b) = p`,
`o(d) = q`, `b ∈ ⟨a⟩ ∩ ⟨c⟩`, `d ∈ ⟨c⟩ \ ⟨a⟩` and `a ∉ ⟨c⟩`. -/
theorem exists_witness_of_pq [Finite G] {a b c d : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hob : orderOf b = p) (hod : orderOf d = q) (hba : b ∈ zpowers a)
    (hbc : b ∈ zpowers c) (hdc : d ∈ zpowers c) (hac : a ∉ zpowers c) (hda : d ∉ zpowers a) :
    ∃ (g h : G) (p q r : ℕ), IsCographWitness g h p q r := by
  have hm0 : 0 < orderOf a := orderOf_pos a
  have hpm : p ∣ orderOf a := hob ▸ orderOf_dvd_of_mem_zpowers hba
  have hmp : orderOf a / p ≠ 1 := by
    intro h1
    have hmeq : orderOf a = p := by
      have := Nat.div_mul_cancel hpm
      rw [h1, one_mul] at this
      exact this.symm
    apply hac
    have : a ∈ zpowers b :=
      mem_zpowers_of_orderOf_dvd (c := a) (mem_zpowers a) hba (by rw [hob, hmeq])
    exact zpowers_le_of_mem hbc this
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hmp
  have hprm : p * r ∣ orderOf a := Nat.mul_dvd_of_dvd_div hpm hrdvd
  set w := a ^ (orderOf a / (p * r)) with hw
  have hwo : orderOf w = p * r := orderOf_pow_div hm0 hprm
  have hwa : w ∈ zpowers a := pow_mem (mem_zpowers a) _
  have hwr : orderOf (w ^ r) = p := by
    rw [orderOf_pow_eq_div hwo hr.ne_zero (dvd_mul_left r p), Nat.mul_div_cancel _ hr.pos]
  have hwp : orderOf (w ^ p) = r := by
    rw [orderOf_pow_eq_div hwo hp.ne_zero (dvd_mul_right p r), Nat.mul_div_cancel_left _ hp.pos]
  have hwrb : w ^ r ∈ zpowers b :=
    mem_zpowers_of_orderOf_dvd (pow_mem hwa r) hba (by rw [hwr, hob])
  have hwrc : w ^ r ∈ zpowers c := zpowers_le_of_mem hbc hwrb
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  obtain ⟨u, hux, huo, huq⟩ := exists_pow_eq_of_orderOf_prime hp hq hpq hwr
  have huc : u ∈ zpowers c := zpowers_le_of_mem hwrc hux
  have hcomm : Commute u d := commute_of_mem_zpowers huc hdc
  have hup : u ^ p = 1 := by rw [← huo]; exact pow_orderOf_eq_one u
  have hdq : d ^ q = 1 := by rw [← hod]; exact pow_orderOf_eq_one d
  refine ⟨w, u * d, p, q, r, hp, hq, hr, hpq, hwo, ?_, ?_, ?_⟩
  · rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [huo, hod]; exact hcop), huo, hod]
  · rw [hcomm.mul_pow, huq, hdq, mul_one]
  · intro hqr hmem
    rw [hcomm.mul_pow, hup, one_mul] at hmem
    have h1 : w ^ p ∈ zpowers c := zpowers_le_of_mem (pow_mem hdc p) hmem
    have h2 : d ∈ zpowers (w ^ p) := mem_zpowers_of_orderOf_dvd hdc h1 (by rw [hod, hwp, hqr])
    exact hda (zpowers_le_of_mem (pow_mem hwa p) h2)

/-- The divisors of `p q` other than `1` and `p q` are `p` and `q`. -/
theorem eq_or_eq_of_dvd_mul_primes {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : m ∣ p * q)
    (h1 : m ≠ 1) (h2 : m ≠ p * q) : m = p ∨ m = q := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime hp).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hz with rfl | rfl <;> simp_all

/-- Witness construction when `orderOf c` is neither a prime power nor a semiprime. -/
private theorem exists_witness_of_not_isPrimePowOrSemiprime [Finite G] {c : G}
    (hn : ¬(orderOf c).IsPrimePowOrSemiprime) :
    ∃ (g h : G) (p q r : ℕ), IsCographWitness g h p q r := by
  have hn0 : 0 < orderOf c := orderOf_pos c
  rcases (Nat.not_isPrimePowOrSemiprime_iff hn0).mp hn with
    ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, hdvd⟩ | ⟨p, q, hp, hq, hpq, hdvd⟩
  · set y := c ^ (orderOf c / (p * q * r))
    have hy : orderOf y = p * q * r := orderOf_pow_div hn0 hdvd
    refine ⟨y ^ q, y ^ r, p, q, r, hp, hq, hr, hpq, ?_, ?_, ?_, fun h ↦ absurd h hqr⟩
    · rw [orderOf_pow_eq_div hy hq.ne_zero ⟨p * r, by ring⟩,
        show p * q * r = p * r * q by ring, Nat.mul_div_cancel _ hq.pos]
    · rw [orderOf_pow_eq_div hy hr.ne_zero (dvd_mul_left r _), Nat.mul_div_cancel _ hr.pos]
    · exact pow_right_comm _ _ _
  · set y := c ^ (orderOf c / (p ^ 2 * q))
    have hy : orderOf y = p ^ 2 * q := orderOf_pow_div hn0 hdvd
    refine ⟨y ^ q, y ^ p, p, q, p, hp, hq, hp, hpq, ?_, ?_, ?_, fun h ↦ absurd h hpq.symm⟩
    · rw [orderOf_pow_eq_div hy hq.ne_zero (dvd_mul_left q _), Nat.mul_div_cancel _ hq.pos, sq]
    · rw [orderOf_pow_eq_div hy hp.ne_zero (Dvd.intro (p * q) (by ring)),
        show p ^ 2 * q = p * (p * q) by ring, Nat.mul_div_cancel_left _ hp.pos]
    · exact pow_right_comm _ _ _

/-- The core of the proof of Theorem 3.1: a configuration `b ∈ ⟨a⟩ ∩ ⟨c⟩`, `d ∈ ⟨c⟩`, with
`a ∉ ⟨c⟩`, `d ∉ ⟨a⟩` and `b, d` incomparable, yields a witness. -/
theorem exists_witness_of_config [Finite G] {a b c d : G} (hba : b ∈ zpowers a)
    (hbc : b ∈ zpowers c) (hdc : d ∈ zpowers c) (hac : a ∉ zpowers c) (hda : d ∉ zpowers a)
    (hbd : b ∉ zpowers d) (hdb : d ∉ zpowers b) :
    ∃ (g h : G) (p q r : ℕ), IsCographWitness g h p q r := by
  have hbo : orderOf b ∣ orderOf c := orderOf_dvd_of_mem_zpowers hbc
  have hdo : orderOf d ∣ orderOf c := orderOf_dvd_of_mem_zpowers hdc
  by_cases hn : (orderOf c).IsPrimePowOrSemiprime
  · rcases Nat.isPrimePowOrSemiprime_iff.mp hn with hn1 | hpp | ⟨p, q, hp, hq, hpq, hpqn⟩
    · have hc : c = 1 := orderOf_eq_one_iff.mp hn1
      subst hc
      rw [zpowers_one_eq_bot, mem_bot] at hbc hdc
      subst hbc hdc
      exact absurd (one_mem _) hbd
    · exact (mem_zpowers_or_of_isPrimePow hpp hbc hdc).elim
        (fun h ↦ absurd h hbd) (fun h ↦ absurd h hdb)
    · have hb1 : orderOf b ≠ 1 := fun h1 ↦ hbd (orderOf_eq_one_iff.mp h1 ▸ one_mem _)
      have hd1 : orderOf d ≠ 1 := fun h1 ↦ hdb (orderOf_eq_one_iff.mp h1 ▸ one_mem _)
      have hbn : orderOf b ≠ p * q := fun h1 ↦ hdb (zpowers_le_of_mem
        (mem_zpowers_of_orderOf_dvd (mem_zpowers c) hbc (by rw [h1, hpqn])) hdc)
      have hdn : orderOf d ≠ p * q := fun h1 ↦ hbd (zpowers_le_of_mem
        (mem_zpowers_of_orderOf_dvd (mem_zpowers c) hdc (by rw [h1, hpqn])) hbc)
      have hbd' : orderOf b ≠ orderOf d := fun h1 ↦
        hbd (mem_zpowers_of_orderOf_dvd hbc hdc (h1 ▸ dvd_rfl))
      rcases eq_or_eq_of_dvd_mul_primes hp hq (hpqn ▸ hbo) hb1 hbn with hb | hb <;>
        rcases eq_or_eq_of_dvd_mul_primes hp hq (hpqn ▸ hdo) hd1 hdn with hd | hd
      · exact absurd (hb.trans hd.symm) hbd'
      · exact exists_witness_of_pq hp hq hpq hb hd hba hbc hdc hac hda
      · exact exists_witness_of_pq hq hp hpq.symm hb hd hba hbc hdc hac hda
      · exact absurd (hb.trans hd.symm) hbd'
  · exact exists_witness_of_not_isPrimePowOrSemiprime hn

/-- From an induced path `a - b - c - d` with `b ∈ ⟨c⟩`, the orientation `a → b ← c → d` of the
proof of Theorem 3.1 yields a witness. -/
theorem exists_witness_of_p4 [Finite G] {a b c d : G} (hab : (Group.powerGraph G).Adj a b)
    (hcd : (Group.powerGraph G).Adj c d) (hnac : ¬(Group.powerGraph G).Adj a c)
    (hnad : ¬(Group.powerGraph G).Adj a d) (hnbd : ¬(Group.powerGraph G).Adj b d)
    (hbc : b ∈ zpowers c) : ∃ (g h : G) (p q r : ℕ), IsCographWitness g h p q r := by
  have hne_ac : a ≠ c := by rintro rfl; exact hnad hcd
  have hne_ad : a ≠ d := by rintro rfl; exact hnac hcd.symm
  have hne_bd : b ≠ d := by rintro rfl; exact hnad hab
  have hdc : d ∈ zpowers c := by
    rcases (Group.powerGraph_adj.mp hcd).2 with h | h
    · exact absurd (Group.powerGraph_adj.mpr ⟨hne_bd, Or.inl (zpowers_le_of_mem h hbc)⟩) hnbd
    · exact h
  have hba : b ∈ zpowers a := by
    rcases (Group.powerGraph_adj.mp hab).2 with h | h
    · exact absurd (Group.powerGraph_adj.mpr ⟨hne_ac, Or.inl (zpowers_le_of_mem hbc h)⟩) hnac
    · exact h
  exact exists_witness_of_config hba hbc hdc
    (fun h ↦ hnac (Group.powerGraph_adj.mpr ⟨hne_ac, Or.inl h⟩))
    (fun h ↦ hnad (Group.powerGraph_adj.mpr ⟨hne_ad, Or.inr h⟩))
    (fun h ↦ hnbd (Group.powerGraph_adj.mpr ⟨hne_bd, Or.inl h⟩))
    (fun h ↦ hnbd (Group.powerGraph_adj.mpr ⟨hne_bd, Or.inr h⟩))

/-- **Theorem 3.1** (`minimal:cograph`). For a finite group `G`, the power graph `P(G)` is not a
cograph iff `G` contains elements `g, h` of orders `p r` and `p q`, with primes `p, q, r`,
`p ≠ q`, such that `g^r = h^q`, and `g^p ∉ ⟨h^p⟩` if `q = r`. -/
theorem thm_3_1 [Finite G] :
    ¬IsPCG G ↔ ∃ (g h : G) (p q r : ℕ), p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧
      orderOf g = p * r ∧ orderOf h = p * q ∧ g ^ r = h ^ q ∧
      (q = r → g ^ p ∉ zpowers (h ^ p)) := by
  refine ⟨fun hG ↦ ?_, fun ⟨g, h, p, q, r, hw⟩ ↦ IsCographWitness.not_isPCG hw⟩
  rw [isPCG_iff, SimpleGraph.isCograph_iff_forall_four] at hG
  simp only [not_forall, not_not] at hG
  obtain ⟨a, b, c, d, hab, hbc, hcd, hnac, hnad, hnbd⟩ := hG
  rcases (Group.powerGraph_adj.mp hbc).2 with h | h
  · exact exists_witness_of_p4 hab hcd hnac hnad hnbd h
  · exact exists_witness_of_p4 hcd.symm hab.symm (fun h' ↦ hnbd h'.symm)
      (fun h' ↦ hnad h'.symm) (fun h' ↦ hnac h'.symm) h

/-- `P₂(G)`: the non-identity elements whose order is a prime or a product of two primes. -/
def P2 (G : Type*) [Group G] : Set G :=
  {g | g ≠ 1 ∧ ((orderOf g).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ orderOf g = p * q)}

theorem mem_P2 {g : G} :
    g ∈ P2 G ↔ g ≠ 1 ∧ ((orderOf g).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ orderOf g = p * q) :=
  Iff.rfl

theorem mem_P2_of_prime {g : G} (hg : (orderOf g).Prime) : g ∈ P2 G :=
  ⟨fun h1 ↦ by rw [h1, orderOf_one] at hg; exact Nat.not_prime_one hg, Or.inl hg⟩

theorem mem_P2_of_mul {g : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hg : orderOf g = p * q) :
    g ∈ P2 G := by
  refine ⟨fun h1 ↦ ?_, Or.inr ⟨p, q, hp, hq, hg⟩⟩
  rw [h1, orderOf_one] at hg
  have := hp.two_le
  have := hq.two_le
  nlinarith

/-- **Corollary 3.3.** `P(G)` is a cograph iff the induced subgraph of `P(G)` on `P₂(G)` is a
cograph. -/
theorem cor_3_3 [Finite G] : IsPCG G ↔ ((Group.powerGraph G).induce (P2 G)).IsCograph := by
  refine ⟨fun hG ↦ SimpleGraph.IsCograph.induce (isPCG_iff.mp hG) _, fun hP ↦ ?_⟩
  by_contra hG
  obtain ⟨g, h, p, q, r, hw⟩ := thm_3_1.mp hG
  have hw' : IsCographWitness g h p q r := hw
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw'.isInducedP4
  obtain ⟨hp, hq, hr, -, hog, hoh, -⟩ := hw
  rw [SimpleGraph.isCograph_iff_forall_four] at hP
  exact hP ⟨g, mem_P2_of_mul hp hr hog⟩ ⟨g ^ r, mem_P2_of_prime (hw'.orderOf_pow_r ▸ hp)⟩
    ⟨h, mem_P2_of_mul hp hq hoh⟩ ⟨h ^ p, mem_P2_of_prime (hw'.orderOf_pow_p ▸ hq)⟩
    ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The 4-6 test.** If `G` has elements `a` of order `4` and `b` of order `6` with
`a^2 = b^3`, then `P(G)` is not a cograph. -/
theorem not_isPCG_of_four_six_eq [Finite G] {a b : G} (ha : orderOf a = 4) (hb : orderOf b = 6)
    (hab : a ^ 2 = b ^ 3) : ¬IsPCG G :=
  IsCographWitness.not_isPCG (g := a) (h := b) (p := 2) (q := 3) (r := 2)
    ⟨Nat.prime_two, Nat.prime_three, Nat.prime_two, by decide, ha, hb, hab,
      fun h ↦ absurd h (by decide)⟩

/-- **The 6-10 test** (`thm_3_1` with `p = 2`, `q = 5`, `r = 3`). If `G` has elements `a` of order
`6` and `b` of order `10` with `a^3 = b^5`, then `P(G)` is not a cograph. -/
theorem not_isPCG_of_six_ten_eq [Finite G] {a b : G} (ha : orderOf a = 6) (hb : orderOf b = 10)
    (hab : a ^ 3 = b ^ 5) : ¬IsPCG G :=
  IsCographWitness.not_isPCG (g := a) (h := b) (p := 2) (q := 5) (r := 3)
    ⟨Nat.prime_two, by decide, Nat.prime_three, by decide, ha, hb, hab,
      fun h ↦ absurd h (by decide)⟩

/-- **The 4-6 test** (`main.tex:382–389`). If `G` has elements `a` of order `4` and `b` of order
`6` such that `a^2` and `b^3` are conjugate, then `P(G)` is not a cograph. -/
theorem not_isPCG_of_four_six [Finite G] {a b : G} (ha : orderOf a = 4) (hb : orderOf b = 6)
    (hab : IsConj (a ^ 2) (b ^ 3)) : ¬IsPCG G := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hab
  set e := MulAut.conj c⁻¹
  refine not_isPCG_of_four_six_eq (b := e b) ha ?_ ?_
  · rw [MulEquiv.orderOf_eq, hb]
  · rw [← map_pow, ← hc]
    simp [e, mul_assoc]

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

/-- A group is a *minimal non-power-cograph group* (`main.tex:370–373`) if it is not a
power-cograph group while every proper subgroup is. -/
def IsMinimalNonPCG (G : Type*) [Group G] : Prop :=
  ¬IsPCG G ∧ ∀ H : Subgroup G, H < ⊤ → IsPCG H

theorem isMinimalNonPCG_iff {G : Type*} [Group G] :
    IsMinimalNonPCG G ↔ ¬IsPCG G ∧ ∀ H : Subgroup G, H < ⊤ → IsPCG H :=
  Iff.rfl

/-- **Remark 3.2** (`main.tex:370–373`). Every finite minimal non-power-cograph group has
nontrivial centre: it is generated by Theorem 3.1 witnesses `g, h` and `g ^ r = h ^ q ≠ 1` is
central. -/
theorem remark_3_2 [Finite G] (hG : IsMinimalNonPCG G) :
    Nontrivial (Subgroup.center G) := by
  obtain ⟨hnot, hmin⟩ := hG
  obtain ⟨g, h, p, q, r, hw⟩ := thm_3_1.mp hnot
  have hw' : IsCographWitness g h p q r := hw
  obtain ⟨hp, -, -, -, -, -, hgh, -⟩ := hw
  let K : Subgroup G := Subgroup.closure ({g, h} : Set G)
  have hgK : g ∈ K := Subgroup.subset_closure (Set.mem_insert g _)
  have hhK : h ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem g (Set.mem_singleton h))
  have hKnot : ¬IsPCG K := (hw'.subgroup K hgK hhK).not_isPCG
  have hKtop : K = ⊤ := by
    by_contra hne
    exact hKnot (hmin K (lt_top_iff_ne_top.mpr hne))
  have hmemZ : g ^ r ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : x ∈ K := hKtop.symm ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction (p := fun y _ ↦ y * g ^ r = g ^ r * y)
      ?_ (by simp)
      (fun y z _ _ hy hz ↦ by rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc])
      (fun y _ hy ↦ by
        have := congrArg (fun t ↦ y⁻¹ * t * y⁻¹) hy.symm
        simpa [mul_assoc] using this)
      hx
    intro y hy
    rcases hy with rfl | rfl
    · exact (Commute.pow_right rfl r).eq
    · rw [hgh]; exact (Commute.pow_right rfl q).eq
  have hne1 : g ^ r ≠ 1 := by
    intro h1
    have ho := hw'.orderOf_pow_r
    rw [h1, orderOf_one] at ho
    exact hp.ne_one ho.symm
  exact ⟨⟨⟨1, one_mem _⟩, ⟨g ^ r, hmemZ⟩, fun h ↦ hne1 (congrArg Subtype.val h).symm⟩⟩

end Papers.arxiv_2106_14217
