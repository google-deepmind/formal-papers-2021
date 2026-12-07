module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Engelthaler, Isaac Hellerman, Tori
   Hudgins, "A combinatorial approach to counting primitive periodic and primitive pseudo orbits
   on circulant graphs", arXiv:2107.13051, https://arxiv.org/abs/2107.13051. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13051.PeriodicOrbits
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive Pseudo Orbits on $C_n^+(1, 2)$

Formalizes Section 4.1 of Engelthaler, Hellerman, and Hudgins (`arXiv:2107.13051v2`), counting
primitive pseudo orbits of length $0 < l \le n$ on $C_n^+(1, 2)$ ($n > 2$) and proving that they
have no self-intersections:

- Walk-sum bounds and single-orbit structure for lengths $0 < l < n$
  (`firstFamily_primPseudoOrbit_single_orbit_walkSum`).
- Closed-form enumeration of primitive pseudo orbits of length $0 < l \le n$
  (`card_primitivePseudoOrbits_firstFamily`).
- Absence of self-intersections for all primitive pseudo orbits of length $0 < l \le n$ and
  equality of total and self-intersection-free counts
  (`firstFamily_primPseudoOrbit_noSelfIntersection` and
  `card_primitivePseudoOrbits_noSelfIntersection_firstFamily`).

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.firstFamily_pseudoOrbit_walkSum_eq_or_two_mul`
- `Papers.arxiv_2107_13051.firstFamily_primPseudoOrbit_single_orbit_walkSum`
- `Papers.arxiv_2107_13051.card_primitivePseudoOrbits_firstFamily`
- `Papers.arxiv_2107_13051.firstFamily_primPseudoOrbit_noSelfIntersection`
- `Papers.arxiv_2107_13051.card_primitivePseudoOrbits_noSelfIntersection_firstFamily`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 4.1, lines 634–698):
  - `\label{thm:primPsOwalksumfirstfamily}` (lines 653–662):
    `firstFamily_primPseudoOrbit_single_orbit_walkSum`.
  - `\label{thm:numPsOfirstfamily}` (lines 638–676):
    `card_primitivePseudoOrbits_firstFamily`.
  - `\label{thm:noselfintfirstfamily}` (lines 678–698):
    `firstFamily_primPseudoOrbit_noSelfIntersection` and
    `card_primitivePseudoOrbits_noSelfIntersection_firstFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

/-! ### 1. Walk-Sum Bounds and Dichotomy on $C_n^+(1, 2)$ -/

section WalkSumBounds

private lemma bond_arc_one_or_two_firstFamily {n : ℕ} (hn : 2 < n)
    (b : Bond (Digraph.twoArcCirculant n 1 2)) : b.arc = 1 ∨ b.arc = 2 :=
  bond_arc_twoArcCirculant (by omega) hn b

private lemma multiset_sum_arc_bounds_firstFamily {n : ℕ} (hn : 2 < n)
    (s : Multiset (Bond (Digraph.twoArcCirculant n 1 2))) :
    s.card ≤ (s.map Bond.arc).sum ∧ (s.map Bond.arc).sum ≤ 2 * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have hb := bond_arc_one_or_two_firstFamily hn b
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega

private lemma pseudoOrbit_length_le_walkSum_le_two_mul {n : ℕ} (hn : 2 < n)
    (p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)) :
    p.length ≤ p.walkSum ∧ p.walkSum ≤ 2 * p.length := by
  rw [← p.card_bonds, PseudoOrbit.walkSum_def]
  exact multiset_sum_arc_bounds_firstFamily hn p.bonds

private lemma multiset_forall_arc_eq_two_of_sum {n : ℕ} (hn : 2 < n)
    (s : Multiset (Bond (Digraph.twoArcCirculant n 1 2)))
    (hs : (s.map Bond.arc).sum = 2 * s.card) :
    ∀ b ∈ s, b.arc = 2 := by
  induction s using Multiset.induction_on with
  | empty => intro b hb; simp at hb
  | cons a s ih =>
    have ha := bond_arc_one_or_two_firstFamily hn a
    have hbd := (multiset_sum_arc_bounds_firstFamily hn s).2
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at hs
    have ha2 : a.arc = 2 := by omega
    have hs2 : (s.map Bond.arc).sum = 2 * s.card := by omega
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | hbm
    · exact ha2
    · exact ih hs2 b hbm

private lemma pseudoOrbit_forall_arc_eq_two {n : ℕ} (hn : 2 < n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)} (hw : p.walkSum = 2 * p.length) :
    ∀ b ∈ p.bonds, b.arc = 2 := by
  rw [PseudoOrbit.walkSum_def, ← p.card_bonds] at hw
  exact multiset_forall_arc_eq_two_of_sum hn p.bonds hw

/-- Every nonempty pseudo orbit of length `0 < p.length ≤ n` on `C_n^+(1, 2)` (`2 < n`) has
walk sum `n` or `2 * n`. -/
theorem firstFamily_pseudoOrbit_walkSum_eq_or_two_mul {n : ℕ} [NeZero n] (hn : 2 < n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)}
    (hl0 : 0 < p.length) (hln : p.length ≤ n) :
    p.walkSum = n ∨ p.walkSum = 2 * n := by
  obtain ⟨m, hm⟩ := pseudoOrbit_walkSum_mod_eq_zero p
  obtain ⟨h1, h2⟩ := pseudoOrbit_length_le_walkSum_le_two_mul hn p
  rcases m with _ | _ | _ | m
  · rw [hm, Nat.zero_mul] at h1; omega
  · left; simpa using hm
  · right; exact hm
  · exfalso
    have hmul : (m + 3) * n ≤ 2 * n := by nlinarith
    have : 3 * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
    omega

end WalkSumBounds

/-! ### 2. Single-Orbit Lemma (Lemma 4.2) and Enumeration (Proposition 4.1) -/

section SingleOrbitAndCount

private lemma forall_two_mul_length_ge_of_isPrimitive {n : ℕ} [NeZero n] (hn : 2 < n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)} (hprim : p.IsPrimitive)
    {γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2)} (hγ : γ ∈ p.orbits) :
    n ≤ 2 * γ.length := by
  by_contra hlt
  have hlt' : 2 * γ.length < n := by omega
  have hzero :=
    card_primitivePeriodicOrbits_firstFamily_eq_zero_of_two_mul_lt hn γ.length_pos hlt'
  have hpos : 0 < Fintype.card { γ' : PeriodicOrbit (Digraph.twoArcCirculant n 1 2) //
      γ'.length = γ.length ∧ γ'.IsPrimitive } :=
    Fintype.card_pos_iff.mpr ⟨⟨γ, rfl, hprim.2 γ hγ⟩⟩
  omega

private lemma multiset_card_mul_le_sum_two_mul_length {n : ℕ}
    (s : Multiset (PeriodicOrbit (Digraph.twoArcCirculant n 1 2)))
    (hs : ∀ γ ∈ s, n ≤ 2 * γ.length) :
    s.card * n ≤ 2 * (s.map PeriodicOrbit.length).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons γ s ih =>
    have hγ := hs γ (Multiset.mem_cons_self _ _)
    have ihs := ih fun γ' hγ' ↦ hs γ' (Multiset.mem_cons_of_mem hγ')
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.succ_mul]
    linarith

private lemma card_orbits_mul_le_two_mul_length {n : ℕ} [NeZero n] (hn : 2 < n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)} (hprim : p.IsPrimitive) :
    p.orbits.card * n ≤ 2 * p.length := by
  rw [PseudoOrbit.length_def]
  exact multiset_card_mul_le_sum_two_mul_length p.orbits
    fun _ hγ ↦ forall_two_mul_length_ge_of_isPrimitive hn hprim hγ

private lemma orbits_card_pos_of_length_pos {V : Type*} {D : Digraph V}
    {p : PseudoOrbit D} (hl0 : 0 < p.length) : 0 < p.orbits.card := by
  refine Multiset.card_pos.mpr fun h0 ↦ hl0.ne' ?_
  rw [PseudoOrbit.length_def, h0]
  simp

/-- **Lemma 4.2**: any primitive pseudo orbit `p` on
`C_n^+(1, 2)` (`2 < n`) of length `0 < p.length < n` consists of a single primitive periodic orbit
and has walk sum `n`. -/
theorem firstFamily_primPseudoOrbit_single_orbit_walkSum
    {n : ℕ} [NeZero n] (hn : 2 < n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)}
    (hl0 : 0 < p.length) (hln : p.length < n) (hprim : p.IsPrimitive) :
    p.orbits.card = 1 ∧
      (∃ γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2),
        p.orbits = {γ} ∧ γ.length = p.length ∧ γ.IsPrimitive) ∧
      p.walkSum = n := by
  have hmul : p.orbits.card * n ≤ 2 * p.length := card_orbits_mul_le_two_mul_length hn hprim
  have hlt2 : p.orbits.card * n < 2 * n := by omega
  have hcard_lt : p.orbits.card < 2 := Nat.lt_of_mul_lt_mul_right hlt2
  have hcard_pos : 0 < p.orbits.card := orbits_card_pos_of_length_pos hl0
  have hcard1 : p.orbits.card = 1 := by omega
  obtain ⟨γ, hγ⟩ := Multiset.card_eq_one.mp hcard1
  have hlen : γ.length = p.length := by
    rw [PseudoOrbit.length_def, hγ]
    simp
  have hγ_prim : γ.IsPrimitive := hprim.2 γ (by rw [hγ]; simp)
  have hws : p.walkSum = n := by
    rcases firstFamily_pseudoOrbit_walkSum_eq_or_two_mul hn hl0 hln.le with h | h
    · exact h
    · exfalso
      have h2 := (pseudoOrbit_length_le_walkSum_le_two_mul hn p).2
      omega
  exact ⟨hcard1, ⟨γ, hγ, hlen, hγ_prim⟩, hws⟩

private lemma card_pseudoOrbits_eq_card_periodicOrbits_of_card_one
    {n l : ℕ} [NeZero n]
    (hsingle : ∀ p : PseudoOrbit (Digraph.twoArcCirculant n 1 2),
      p.length = l → p.IsPrimitive → p.orbits.card = 1) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = l ∧ p.IsPrimitive } =
      Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2) //
        γ.length = l ∧ γ.IsPrimitive } := by
  let f : { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2) //
        γ.length = l ∧ γ.IsPrimitive } →
      { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) // p.length = l ∧ p.IsPrimitive } :=
    fun γ ↦ ⟨⟨{γ.1}⟩, by simp [PseudoOrbit.length_def, γ.2.1],
      by simp [PseudoOrbit.isPrimitive_def, γ.2.2]⟩
  refine (Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩).symm
  · intro γ₁ γ₂ heq
    have horb : ({γ₁.1} : Multiset _) = {γ₂.1} := congrArg (fun x ↦ x.1.orbits) heq
    exact Subtype.ext (Multiset.singleton_inj.mp horb)
  · rintro ⟨p, hlen, hprim⟩
    obtain ⟨γ, hγ⟩ := Multiset.card_eq_one.mp (hsingle p hlen hprim)
    have hγlen : γ.length = l := by rw [← hlen, PseudoOrbit.length_def, hγ]; simp
    have hγprim : γ.IsPrimitive := hprim.2 γ (by rw [hγ]; simp)
    exact ⟨⟨γ, hγlen, hγprim⟩, Subtype.ext (PseudoOrbit.ext hγ.symm)⟩

private lemma card_pseudoOrbits_firstFamily_full_odd
    {n : ℕ} [NeZero n] (hn : 2 < n) (hodd : Odd n) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = n ∧ p.IsPrimitive } = 2 := by
  have hsingle : ∀ p : PseudoOrbit (Digraph.twoArcCirculant n 1 2),
      p.length = n → p.IsPrimitive → p.orbits.card = 1 := by
    intro p hlen hprim
    have hmul := card_orbits_mul_le_two_mul_length hn hprim
    rw [hlen] at hmul
    have hn0 : 0 < n := by omega
    have hle2 : p.orbits.card ≤ 2 := Nat.le_of_mul_le_mul_right hmul hn0
    have hl_pos : 0 < p.length := by rw [hlen]; exact hn0
    have hpos : 0 < p.orbits.card := orbits_card_pos_of_length_pos hl_pos
    by_contra hne1
    have hcard2 : p.orbits.card = 2 := by omega
    obtain ⟨γ₁, γ₂, hγ⟩ := Multiset.card_eq_two.mp hcard2
    have h1 := forall_two_mul_length_ge_of_isPrimitive hn hprim (γ := γ₁) (by rw [hγ]; simp)
    have h2 := forall_two_mul_length_ge_of_isPrimitive hn hprim (γ := γ₂) (by rw [hγ]; simp)
    have hsum : γ₁.length + γ₂.length = n := by
      calc γ₁.length + γ₂.length
          = (({γ₁, γ₂} : Multiset (PeriodicOrbit (Digraph.twoArcCirculant n 1 2))).map
              PeriodicOrbit.length).sum := by
              rw [Multiset.insert_eq_cons]; simp
        _ = p.length := by rw [← hγ, ← PseudoOrbit.length_def]
        _ = n := hlen
    have heven : Even n := ⟨γ₁.length, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  rw [card_pseudoOrbits_eq_card_periodicOrbits_of_card_one hsingle]
  have hq := card_primitivePeriodicOrbits_firstFamily hn (by omega : 0 < n) le_rfl
  simp only [lt_irrefl, ↓reduceIte, hodd] at hq
  exact Nat.cast_inj.mp (by simpa using hq)

private lemma card_pseudoOrbits_firstFamily_full_even
    {n : ℕ} [NeZero n] (hn : 2 < n) (heven : Even n) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = n ∧ p.IsPrimitive } = 2 := by
  set D := Digraph.twoArcCirculant n 1 2
  have hn0 : 0 < n := by omega
  have hcases : ∀ p : { p : PseudoOrbit D // p.length = n ∧ p.IsPrimitive },
      p.1.orbits.card = 1 ∨ p.1.orbits.card = 2 := by
    intro ⟨p, hlen, hprim⟩
    have hmul := card_orbits_mul_le_two_mul_length hn hprim
    rw [hlen] at hmul
    have hle2 : p.orbits.card ≤ 2 := Nat.le_of_mul_le_mul_right hmul hn0
    have hl_pos : 0 < p.length := by rw [hlen]; exact hn0
    have hpos : 0 < p.orbits.card := orbits_card_pos_of_length_pos hl_pos
    rcases Nat.eq_or_lt_of_le hle2 with h2 | hlt
    · exact Or.inr h2
    · exact Or.inl (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hpos)
  let eSplit : { p : PseudoOrbit D // p.length = n ∧ p.IsPrimitive } ≃
      { p : { p : PseudoOrbit D // p.length = n ∧ p.IsPrimitive } // p.1.orbits.card = 1 } ⊕
      { p : { p : PseudoOrbit D // p.length = n ∧ p.IsPrimitive } // p.1.orbits.card = 2 } :=
    { toFun := fun p ↦
        if h : p.1.orbits.card = 1 then Sum.inl ⟨p, h⟩
        else Sum.inr ⟨p, (hcases p).resolve_left h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with p | p <;> dsimp only [Sum.elim] <;> split_ifs with h
        · rfl
        · exact (h p.2).elim
        · exfalso; have := p.2; omega
        · rfl }
  let eOne :
      { p : { p : PseudoOrbit D // p.length = n ∧ p.IsPrimitive } // p.1.orbits.card = 1 } ≃
      { γ : PeriodicOrbit D // γ.length = n ∧ γ.IsPrimitive } :=
    Equiv.ofBijective
      (fun p ↦
        let γ := (Multiset.card_eq_one.mp p.2).choose
        have hγ : p.1.1.orbits = {γ} := (Multiset.card_eq_one.mp p.2).choose_spec
        ⟨γ, by
          calc γ.length
              = (({γ} : Multiset (PeriodicOrbit D)).map PeriodicOrbit.length).sum := by simp
            _ = p.1.1.length := by rw [← hγ, ← PseudoOrbit.length_def]
            _ = n := p.1.2.1,
          p.1.2.2.2 γ (by rw [hγ]; simp)⟩)
      ⟨by
        rintro ⟨⟨p₁, h1l, h1p⟩, h1c⟩ ⟨⟨p₂, h2l, h2p⟩, h2c⟩ heq
        have heq1 : (Multiset.card_eq_one.mp h1c).choose =
            (Multiset.card_eq_one.mp h2c).choose := congrArg Subtype.val heq
        apply Subtype.ext; apply Subtype.ext; apply PseudoOrbit.ext
        rw [(Multiset.card_eq_one.mp h1c).choose_spec,
          (Multiset.card_eq_one.mp h2c).choose_spec, heq1],
       by
        rintro ⟨γ, hlen, hprim⟩
        refine ⟨⟨⟨⟨{γ}⟩, by simp [PseudoOrbit.length_def, hlen],
          by simp [PseudoOrbit.isPrimitive_def, hprim]⟩, by simp⟩, ?_⟩
        apply Subtype.ext
        have hcard1 : ({γ} : Multiset (PeriodicOrbit D)).card = 1 := by simp
        have hspec := (Multiset.card_eq_one.mp hcard1).choose_spec
        exact (Multiset.singleton_inj.mp hspec).symm⟩
  have hcardOne : Fintype.card
      { p : { p : PseudoOrbit D // p.length = n ∧ p.IsPrimitive } //
        p.1.orbits.card = 1 } = 1 := by
    rw [Fintype.card_congr eOne]
    have hq := card_primitivePeriodicOrbits_firstFamily hn hn0 le_rfl
    have hnodd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
    simp only [lt_irrefl, ↓reduceIte, hnodd] at hq
    simpa using hq
  obtain ⟨k, hk_eq⟩ := heven
  have hk_pos : 0 < k := by omega
  have hk_lt : k < n := by omega
  have hcard_half_q := card_primitivePeriodicOrbits_firstFamily hn hk_pos hk_lt.le
  simp only [hk_lt, ↓reduceIte] at hcard_half_q
  have hsub_k : n - k = k := by omega
  have hcard_half : Fintype.card
      { γ : PeriodicOrbit D // γ.length = k ∧ γ.IsPrimitive } = 2 := by
    have hq : (Fintype.card { γ : PeriodicOrbit D // γ.length = k ∧ γ.IsPrimitive } : ℚ) =
        (2 : ℕ) := by
      rw [hcard_half_q, hsub_k, Nat.choose_self, Nat.cast_one, mul_one, hk_eq]
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      push_cast; field_simp [hk_ne]; ring
    exact Nat.cast_inj.mp hq
  obtain ⟨a, b, hab, hab_univ⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hcard_half)
  let p₀ : PseudoOrbit D := ⟨a.1 ::ₘ {b.1}⟩
  have hp₀_len : p₀.length = n := by
    rw [PseudoOrbit.length_def]
    simp only [p₀, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, a.2.1, b.2.1]
    omega
  have hp₀_prim : p₀.IsPrimitive := by
    refine ⟨?_, ?_⟩
    · change (a.1 ::ₘ {b.1}).Nodup
      rw [Multiset.nodup_cons]
      exact ⟨fun hmem ↦ hab (Subtype.ext (Multiset.mem_singleton.mp hmem)),
        Multiset.nodup_singleton _⟩
    · intro γ hγ
      change γ ∈ (a.1 ::ₘ {b.1} : Multiset (PeriodicOrbit D)) at hγ
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hγ
      rcases hγ with rfl | rfl <;> [exact a.2.2; exact b.2.2]
  have hp₀_card : p₀.orbits.card = 2 := by simp [p₀]
  have hcardTwo : Fintype.card
      { p : { p : PseudoOrbit D // p.length = n ∧ p.IsPrimitive } //
        p.1.orbits.card = 2 } = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨p₀, hp₀_len, hp₀_prim⟩, hp₀_card⟩, ?_⟩
    rintro ⟨⟨p, hlen, hprim⟩, hcard2⟩
    obtain ⟨γ₁, γ₂, hγ⟩ := Multiset.card_eq_two.mp hcard2
    have hne : γ₁ ≠ γ₂ := by
      have hnd := hprim.1
      rw [hγ, Multiset.insert_eq_cons, Multiset.nodup_cons] at hnd
      exact fun heq ↦ hnd.1 (by simp [heq])
    have h1 := forall_two_mul_length_ge_of_isPrimitive hn hprim (γ := γ₁) (by rw [hγ]; simp)
    have h2 := forall_two_mul_length_ge_of_isPrimitive hn hprim (γ := γ₂) (by rw [hγ]; simp)
    have hsum : γ₁.length + γ₂.length = n := by
      calc γ₁.length + γ₂.length
          = (({γ₁, γ₂} : Multiset (PeriodicOrbit D)).map PeriodicOrbit.length).sum := by
              rw [Multiset.insert_eq_cons]; simp
        _ = p.length := by rw [← hγ, ← PseudoOrbit.length_def]
        _ = n := hlen
    have hl1 : γ₁.length = k := by omega
    have hl2 : γ₂.length = k := by omega
    let x₁ : { γ : PeriodicOrbit D // γ.length = k ∧ γ.IsPrimitive } :=
      ⟨γ₁, hl1, hprim.2 γ₁ (by rw [hγ]; simp)⟩
    let x₂ : { γ : PeriodicOrbit D // γ.length = k ∧ γ.IsPrimitive } :=
      ⟨γ₂, hl2, hprim.2 γ₂ (by rw [hγ]; simp)⟩
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
    have hx1_or : x₁ = a ∨ x₁ = b := by
      have hm := Finset.mem_univ x₁
      rw [hab_univ, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    have hx2_or : x₂ = a ∨ x₂ = b := by
      have hm := Finset.mem_univ x₂
      rw [hab_univ, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    have horbs : p.orbits = p₀.orbits := by
      rw [hγ, Multiset.insert_eq_cons]
      change γ₁ ::ₘ {γ₂} = a.1 ::ₘ {b.1}
      rcases hx1_or with hx1 | hx1 <;> rcases hx2_or with hx2 | hx2
      · exact (hxne (hx1.trans hx2.symm)).elim
      · rw [show γ₁ = a.1 from congrArg Subtype.val hx1,
          show γ₂ = b.1 from congrArg Subtype.val hx2]
      · rw [show γ₁ = b.1 from congrArg Subtype.val hx1,
          show γ₂ = a.1 from congrArg Subtype.val hx2]
        simpa [Multiset.insert_eq_cons] using Multiset.pair_comm b.1 a.1
      · exact (hxne (hx1.trans hx2.symm)).elim
    exact Subtype.ext (Subtype.ext (PseudoOrbit.ext horbs))
  rw [Fintype.card_congr eSplit, Fintype.card_sum, hcardOne, hcardTwo]

/-- **Proposition 4.1**: for `2 < n` and `0 < l ≤ n`, the number
of primitive pseudo orbits of length `l` on `C_n^+(1, 2)` is `(n / l) * Nat.choose l (n - l)`
when `l < n`, and `2` when `l = n`. -/
theorem card_primitivePseudoOrbits_firstFamily
    {n l : ℕ} [NeZero n] (hn : 2 < n) (hl0 : 0 < l) (hln : l ≤ n) :
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = l ∧ p.IsPrimitive } : ℚ) =
      if l < n then ((n : ℚ) / (l : ℚ)) * (Nat.choose l (n - l) : ℚ) else 2 := by
  rcases lt_or_eq_of_le hln with hlt | hln_eq
  · simp only [hlt, ↓reduceIte]
    have hsingle : ∀ p : PseudoOrbit (Digraph.twoArcCirculant n 1 2),
        p.length = l → p.IsPrimitive → p.orbits.card = 1 :=
      fun p hlen hprim ↦
        (firstFamily_primPseudoOrbit_single_orbit_walkSum hn (hlen ▸ hl0) (hlen ▸ hlt) hprim).1
    rw [card_pseudoOrbits_eq_card_periodicOrbits_of_card_one hsingle]
    have hq := card_primitivePeriodicOrbits_firstFamily hn hl0 hln
    simpa [hlt] using hq
  · subst l
    simp only [lt_irrefl, ↓reduceIte]
    by_cases hodd : Odd n
    · rw [card_pseudoOrbits_firstFamily_full_odd hn hodd]; norm_num
    · rw [card_pseudoOrbits_firstFamily_full_even hn (Nat.not_odd_iff_even.mp hodd)]; norm_num

end SingleOrbitAndCount

/-! ### 3. Absence of Self-Intersections (Proposition 4.3) -/

section NoSelfIntersection

private lemma forall_arc_eq_two_of_mem_orbits {n : ℕ} (hn : 2 < n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)}
    (hw : p.walkSum = 2 * p.length) {γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2)}
    (hγ : γ ∈ p.orbits) : ∀ b ∈ γ.bonds, b.arc = 2 := by
  have hall := pseudoOrbit_forall_arc_eq_two hn hw
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hγ
  intro b hb
  apply hall b
  rw [PseudoOrbit.bonds_def, ht, Multiset.map_cons, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl hb)

private lemma circuit_vertices_getElem_of_all_arc_two {n : ℕ} [NeZero n]
    {c : Circuit (Digraph.twoArcCirculant n 1 2)}
    (harc : ∀ b ∈ c.bonds, b.arc = 2) (k : ℕ) :
    c.vertices[k % c.length]'(c.length_def ▸ Nat.mod_lt _ c.length_pos) =
      c.vertices[0]'(c.length_def ▸ c.length_pos) + (2 * k : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmod_lt : k % c.length < c.length := Nat.mod_lt _ c.length_pos
    let b := c.bondAt ⟨k % c.length, hmod_lt⟩
    have hb_mem : b ∈ c.bonds := by
      have hget : c.bonds[k % c.length]'(by simpa using hmod_lt) = b :=
        c.getElem_bonds (k % c.length) (by simpa using hmod_lt)
      rw [← hget]
      exact List.getElem_mem _
    have harc_b : b.arc = 2 := harc b hb_mem
    have hstep := Bond.origin_add_arc b
    rw [harc_b, Nat.cast_ofNat] at hstep
    have horig : b.origin =
        c.vertices[k % c.length]'(c.length_def ▸ hmod_lt) := by
      rw [Circuit.bondAt_origin]
    have hterm : b.term =
        c.vertices[(k + 1) % c.length]'(c.length_def ▸ Nat.mod_lt _ c.length_pos) := by
      rw [Circuit.bondAt_term]
      congr 1
      exact Nat.mod_add_mod k c.length 1
    rw [← hterm, ← hstep, horig, ih]
    push_cast; ring

private lemma two_mul_length_dvd_of_all_arc_two {n : ℕ} [NeZero n]
    {c : Circuit (Digraph.twoArcCirculant n 1 2)}
    (harc : ∀ b ∈ c.bonds, b.arc = 2) : n ∣ 2 * c.length := by
  have h := circuit_vertices_getElem_of_all_arc_two harc c.length
  have h0 : c.vertices[c.length % c.length]'(c.length_def ▸ Nat.mod_lt _ c.length_pos) =
      c.vertices[0]'(c.length_def ▸ c.length_pos) := by
    congr 1; exact Nat.mod_self c.length
  rw [h0, left_eq_add] at h
  have hzero : ((2 * c.length : ℕ) : ZMod n) = 0 := by push_cast; exact h
  exact (ZMod.natCast_eq_zero_iff (2 * c.length) n).mp hzero

private lemma nodup_of_all_arc_two_and_dvd {n : ℕ} [NeZero n]
    {c : Circuit (Digraph.twoArcCirculant n 1 2)}
    (harc : ∀ b ∈ c.bonds, b.arc = 2)
    (huniq : ∀ d : ℕ, d < c.length → n ∣ 2 * d → d = 0) :
    c.vertices.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  have hi' : i < c.length := c.length_def ▸ hi
  have hj' : j < c.length := c.length_def ▸ hj
  have hget : ∀ (t : ℕ) (ht : t < c.vertices.length),
      c.vertices[t]'ht = c.vertices[0]'(c.length_def ▸ c.length_pos) + (2 * t : ZMod n) := by
    intro t ht
    have h := circuit_vertices_getElem_of_all_arc_two harc t
    have hidx : c.vertices[t]'ht =
        c.vertices[t % c.length]'(c.length_def ▸ Nat.mod_lt _ c.length_pos) := by
      congr 1; exact (Nat.mod_eq_of_lt (c.length_def ▸ ht)).symm
    exact hidx.trans h
  rw [hget i hi, hget j hj] at heq
  have hcast : (2 * i : ZMod n) = (2 * j : ZMod n) := add_left_cancel heq
  rcases le_total i j with hij | hji
  · have hdiff : ((2 * (j - i) : ℕ) : ZMod n) = 0 := by
      have : 2 * j = 2 * i + 2 * (j - i) := by omega
      have hc := congrArg (Nat.cast (R := ZMod n)) this
      push_cast at hc
      rw [← hcast] at hc
      exact (add_left_cancel (a := (2 * i : ZMod n)) (by simpa using hc)).symm
    have hdvd := (ZMod.natCast_eq_zero_iff (2 * (j - i)) n).mp hdiff
    have hz := huniq (j - i) (by omega) hdvd
    have hij_eq : i = j := by omega
    subst hij_eq; rfl
  · have hdiff : ((2 * (i - j) : ℕ) : ZMod n) = 0 := by
      have : 2 * i = 2 * j + 2 * (i - j) := by omega
      have hc := congrArg (Nat.cast (R := ZMod n)) this
      push_cast at hc
      rw [hcast] at hc
      exact (add_left_cancel (a := (2 * j : ZMod n)) (by simpa using hc)).symm
    have hdvd := (ZMod.natCast_eq_zero_iff (2 * (i - j)) n).mp hdiff
    have hz := huniq (i - j) (by omega) hdvd
    have hij_eq : i = j := by omega
    subst hij_eq; rfl

private lemma periodicOrbit_eq_of_shared_vertex_all_arc_two {n : ℕ} [NeZero n]
    {γ₁ γ₂ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2)}
    (hlen : γ₁.length = γ₂.length)
    (harc1 : ∀ b ∈ γ₁.bonds, b.arc = 2) (harc2 : ∀ b ∈ γ₂.bonds, b.arc = 2)
    {u : ZMod n} (hu1 : u ∈ γ₁.vertices) (hu2 : u ∈ γ₂.vertices) :
    γ₁ = γ₂ := by
  induction γ₁ using PeriodicOrbit.ind with | h c₁ =>
  induction γ₂ using PeriodicOrbit.ind with | h c₂ =>
  rw [PeriodicOrbit.length_mk] at hlen
  rw [PeriodicOrbit.bonds_mk] at harc1 harc2
  rw [PeriodicOrbit.vertices_mk, Multiset.mem_coe] at hu1 hu2
  obtain ⟨i₁, hi₁, hiu₁⟩ := List.getElem_of_mem hu1
  obtain ⟨i₂, hi₂, hiu₂⟩ := List.getElem_of_mem hu2
  let c₁' := c₁.rotate i₁
  let c₂' := c₂.rotate i₂
  have h1' : PeriodicOrbit.mk c₁ = PeriodicOrbit.mk c₁' := (PeriodicOrbit.mk_rotate c₁ i₁).symm
  have h2' : PeriodicOrbit.mk c₂ = PeriodicOrbit.mk c₂' := (PeriodicOrbit.mk_rotate c₂ i₂).symm
  rw [h1', h2']
  congr 1
  have harc1' : ∀ b ∈ c₁'.bonds, b.arc = 2 := by
    intro b hb
    rw [Circuit.bonds_rotate, List.mem_rotate] at hb
    exact harc1 b (Multiset.mem_coe.mpr hb)
  have harc2' : ∀ b ∈ c₂'.bonds, b.arc = 2 := by
    intro b hb
    rw [Circuit.bonds_rotate, List.mem_rotate] at hb
    exact harc2 b (Multiset.mem_coe.mpr hb)
  have h0₁ : c₁'.vertices[0]'(c₁'.length_def ▸ c₁'.length_pos) = u := by
    simpa [c₁', List.getElem_rotate, Nat.mod_eq_of_lt hi₁] using hiu₁
  have h0₂ : c₂'.vertices[0]'(c₂'.length_def ▸ c₂'.length_pos) = u := by
    simpa [c₂', List.getElem_rotate, Nat.mod_eq_of_lt hi₂] using hiu₂
  apply Circuit.ext
  have hlen' : c₁'.vertices.length = c₂'.vertices.length := by
    simp [c₁', c₂', ← Circuit.length_def, hlen]
  refine List.ext_getElem hlen' fun j hj1 hj2 ↦ ?_
  have hj1' : j % c₁'.length = j := Nat.mod_eq_of_lt (c₁'.length_def ▸ hj1)
  have hj2' : j % c₂'.length = j := Nat.mod_eq_of_lt (c₂'.length_def ▸ hj2)
  have hv1 := circuit_vertices_getElem_of_all_arc_two harc1' j
  have hv2 := circuit_vertices_getElem_of_all_arc_two harc2' j
  calc c₁'.vertices[j]'hj1
      = c₁'.vertices[j % c₁'.length]'(c₁'.length_def ▸ Nat.mod_lt _ c₁'.length_pos) := by
          congr 1; exact hj1'.symm
    _ = u + (2 * j : ZMod n) := by rw [hv1, h0₁]
    _ = c₂'.vertices[j % c₂'.length]'(c₂'.length_def ▸ Nat.mod_lt _ c₂'.length_pos) := by
          rw [hv2, h0₂]
    _ = c₂'.vertices[j]'hj2 := by congr 1

private lemma odd_firstFamily_all_arc_two_noSelfIntersection {n : ℕ} [NeZero n]
    (hn : 2 < n) (hodd : Odd n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)}
    (hlen : p.length = n) (hw : p.walkSum = 2 * p.length) :
    p.NoSelfIntersection := by
  have hcop : Nat.Coprime n 2 := by
    have hndvd : ¬ 2 ∣ n := fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm
  have hall_len : ∀ γ ∈ p.orbits, γ.length = n := by
    intro γ hγ
    have hle : γ.length ≤ n := (p.length_le_of_mem_orbits hγ).trans_eq hlen
    have harc := forall_arc_eq_two_of_mem_orbits hn hw hγ
    induction γ using PeriodicOrbit.ind with | h c =>
    rw [PeriodicOrbit.length_mk] at hle ⊢
    rw [PeriodicOrbit.bonds_mk] at harc
    have hdvd := hcop.dvd_of_dvd_mul_left
      (two_mul_length_dvd_of_all_arc_two fun b hb ↦ harc b (Multiset.mem_coe.mpr hb))
    exact le_antisymm hle (Nat.le_of_dvd c.length_pos hdvd)
  have hcard1 : p.orbits.card = 1 := by
    have hpos := orbits_card_pos_of_length_pos (by rw [hlen]; omega : 0 < p.length)
    have hle1 : p.orbits.card ≤ 1 := by
      have hsum : p.orbits.card * n = n := by
        have hmap : p.orbits.map PeriodicOrbit.length = Multiset.replicate p.orbits.card n := by
          rw [Multiset.eq_replicate]
          refine ⟨by simp, fun x hx ↦ ?_⟩
          obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hx
          exact hall_len γ hγ
        calc p.orbits.card * n
            = (Multiset.replicate p.orbits.card n).sum := by
                rw [Multiset.sum_replicate, smul_eq_mul]
          _ = (p.orbits.map PeriodicOrbit.length).sum := by rw [← hmap]
          _ = p.length := (PseudoOrbit.length_def p).symm
          _ = n := hlen
      exact Nat.le_of_mul_le_mul_right (by omega : p.orbits.card * n ≤ 1 * n) (by omega)
    omega
  obtain ⟨γ, hγ⟩ := Multiset.card_eq_one.mp hcard1
  have harc := forall_arc_eq_two_of_mem_orbits hn hw (γ := γ) (by rw [hγ]; simp)
  have hγ_len : γ.length = n := hall_len γ (by rw [hγ]; simp)
  rw [PseudoOrbit.noSelfIntersection_def, PseudoOrbit.vertices_def, hγ]
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.vertices_mk, Multiset.coe_nodup]
  rw [PeriodicOrbit.bonds_mk] at harc
  rw [PeriodicOrbit.length_mk] at hγ_len
  refine nodup_of_all_arc_two_and_dvd (fun b hb ↦ harc b (Multiset.mem_coe.mpr hb)) ?_
  intro d hd hdvd
  have hdn := hcop.dvd_of_dvd_mul_left hdvd
  exact Nat.eq_zero_of_dvd_of_lt hdn (hγ_len ▸ hd)

private lemma even_firstFamily_all_arc_two_noSelfIntersection {n : ℕ} [NeZero n]
    (hn : 2 < n) (heven : Even n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)}
    (hlen : p.length = n) (hw : p.walkSum = 2 * p.length) (hprim : p.IsPrimitive) :
    p.NoSelfIntersection := by
  obtain ⟨m, hm_eq⟩ := heven
  have hm_pos : 0 < m := by omega
  have hm2 : 2 * m = n := by omega
  have hlen_m : ∀ γ ∈ p.orbits, γ.length = m := by
    intro γ hγ
    have hγprim : γ.IsPrimitive := hprim.2 γ hγ
    have harc := forall_arc_eq_two_of_mem_orbits hn hw hγ
    have hle : γ.length ≤ n := (p.length_le_of_mem_orbits hγ).trans_eq hlen
    induction γ using PeriodicOrbit.ind with | h c =>
    rw [PeriodicOrbit.length_mk] at hle ⊢
    rw [PeriodicOrbit.isPrimitive_mk] at hγprim
    rw [PeriodicOrbit.bonds_mk] at harc
    have hdvd2 := two_mul_length_dvd_of_all_arc_two fun b hb ↦ harc b (Multiset.mem_coe.mpr hb)
    have hdvd : m ∣ c.length := by
      have : 2 * m ∣ 2 * c.length := hm2 ▸ hdvd2
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) this
    have hne : c.length ≠ n := by
      intro hcn
      have hrot : c.vertices.rotate m = c.vertices := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        have hi : i < c.length := c.length_def ▸ hi2
        have hstep1 := circuit_vertices_getElem_of_all_arc_two
          (fun b hb ↦ harc b (Multiset.mem_coe.mpr hb)) (i + m)
        push_cast at hstep1
        have hstep2 := circuit_vertices_getElem_of_all_arc_two
          (fun b hb ↦ harc b (Multiset.mem_coe.mpr hb)) i
        have hi_mod : i % c.length = i := Nat.mod_eq_of_lt hi
        have h2m : ((2 * m : ℕ) : ZMod n) = 0 := by rw [hm2, ZMod.natCast_self]
        calc (c.vertices.rotate m)[i]'hi1
            = c.vertices[(i + m) % c.length]'(c.length_def ▸ Nat.mod_lt _ c.length_pos) := by
                simp [List.getElem_rotate, c.length_def]
          _ = c.vertices[0]'(c.length_def ▸ c.length_pos) + 2 * ((i : ZMod n) + (m : ZMod n)) :=
                hstep1
          _ = c.vertices[0]'(c.length_def ▸ c.length_pos) + (2 * i : ZMod n) := by
                have hadd : 2 * ((i : ZMod n) + (m : ZMod n)) =
                    (2 * i : ZMod n) + ((2 * m : ℕ) : ZMod n) := by
                  push_cast; ring
                rw [hadd, h2m, add_zero]
          _ = c.vertices[i % c.length]'(c.length_def ▸ Nat.mod_lt _ c.length_pos) := hstep2.symm
          _ = c.vertices[i]'hi2 := by congr 1
      exact hγprim m hm_pos (by omega) hrot
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      rcases q with _ | _ | q
      · have hc0 : c.length = 0 := by simpa using hq
        exact absurd hc0 c.length_pos.ne'
      · rfl
      · exfalso
        have hlt2m : c.length < 2 * m := by omega
        have hle_m : 2 * m ≤ m * (q + 2) := by nlinarith
        linarith
    rw [hq, hq1, mul_one]
  have hcard2 : p.orbits.card = 2 := by
    have hsum : p.orbits.card * m = 2 * m := by
      have hmap : p.orbits.map PeriodicOrbit.length = Multiset.replicate p.orbits.card m := by
        rw [Multiset.eq_replicate]
        refine ⟨by simp, fun x hx ↦ ?_⟩
        obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hx
        exact hlen_m γ hγ
      calc p.orbits.card * m
          = (Multiset.replicate p.orbits.card m).sum := by
              rw [Multiset.sum_replicate, smul_eq_mul]
        _ = (p.orbits.map PeriodicOrbit.length).sum := by rw [← hmap]
        _ = p.length := (PseudoOrbit.length_def p).symm
        _ = n := hlen
        _ = 2 * m := hm2.symm
    exact Nat.eq_of_mul_eq_mul_right hm_pos hsum
  obtain ⟨γ₁, γ₂, hγ⟩ := Multiset.card_eq_two.mp hcard2
  have hne : γ₁ ≠ γ₂ := by
    have hnd := hprim.1
    rw [hγ, Multiset.insert_eq_cons, Multiset.nodup_cons] at hnd
    exact fun heq ↦ hnd.1 (by simp [heq])
  have hγ1_mem : γ₁ ∈ p.orbits := by rw [hγ]; simp
  have hγ2_mem : γ₂ ∈ p.orbits := by rw [hγ]; simp
  have harc1 := forall_arc_eq_two_of_mem_orbits hn hw hγ1_mem
  have harc2 := forall_arc_eq_two_of_mem_orbits hn hw hγ2_mem
  have hl1 := hlen_m γ₁ hγ1_mem
  have hl2 := hlen_m γ₂ hγ2_mem
  have hnodup_m : ∀ γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2),
      γ.length = m → (∀ b ∈ γ.bonds, b.arc = 2) → γ.vertices.Nodup := by
    intro γ hgl harc
    induction γ using PeriodicOrbit.ind with | h c =>
    rw [PeriodicOrbit.vertices_mk, Multiset.coe_nodup]
    rw [PeriodicOrbit.length_mk] at hgl
    rw [PeriodicOrbit.bonds_mk] at harc
    refine nodup_of_all_arc_two_and_dvd (fun b hb ↦ harc b (Multiset.mem_coe.mpr hb)) ?_
    intro d hd hdvd
    have hdm : m ∣ d := by
      have : 2 * m ∣ 2 * d := hm2 ▸ hdvd
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) this
    exact Nat.eq_zero_of_dvd_of_lt hdm (hgl ▸ hd)
  have hnd1 := hnodup_m γ₁ hl1 harc1
  have hnd2 := hnodup_m γ₂ hl2 harc2
  have hdisj : Disjoint γ₁.vertices γ₂.vertices := by
    rw [Multiset.disjoint_left]
    intro u hu1 hu2
    exact hne (periodicOrbit_eq_of_shared_vertex_all_arc_two (hl1.trans hl2.symm) harc1 harc2
      hu1 hu2)
  rw [PseudoOrbit.noSelfIntersection_def, PseudoOrbit.vertices_def, hγ, Multiset.insert_eq_cons]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  exact Multiset.nodup_add.mpr ⟨hnd1, hnd2, hdisj⟩

/-- **Proposition 4.3**: every primitive pseudo orbit on
`C_n^+(1, 2)` (`2 < n`) of length `0 < p.length ≤ n` has no self-intersections. -/
theorem firstFamily_primPseudoOrbit_noSelfIntersection
    {n : ℕ} (hn : 2 < n)
    {p : PseudoOrbit (Digraph.twoArcCirculant n 1 2)}
    (hl0 : 0 < p.length) (hln : p.length ≤ n) (hprim : p.IsPrimitive) :
    p.NoSelfIntersection := by
  have : NeZero n := ⟨by omega⟩
  rcases firstFamily_pseudoOrbit_walkSum_eq_or_two_mul hn hl0 hln with hw | hw
  · have hloopless := Digraph.isLoopless_twoArcCirculant Nat.one_pos (by decide) hn
    have hpass := pseudoOrbit_passes_eq p (m := 1) (by simpa using hw)
    rw [PseudoOrbit.noSelfIntersection_def, Multiset.nodup_iff_count_le_one]
    intro v
    exact (PseudoOrbit.count_vertices_le_passes hloopless p v).trans_eq (hpass v)
  · have h2 := (pseudoOrbit_length_le_walkSum_le_two_mul hn p).2
    have hlen : p.length = n := by omega
    have hw' : p.walkSum = 2 * p.length := by rw [hlen, hw]
    by_cases hodd : Odd n
    · exact odd_firstFamily_all_arc_two_noSelfIntersection hn hodd hlen hw'
    · exact even_firstFamily_all_arc_two_noSelfIntersection hn
        (Nat.not_odd_iff_even.mp hodd) hlen hw' hprim

/-- **Proposition 4.3**: for `2 < n` and `0 < l ≤ n`, the
count of primitive self-intersection-free pseudo orbits of length `l` on `C_n^+(1, 2)` equals the
total primitive pseudo orbit count from Proposition 4.1. -/
theorem card_primitivePseudoOrbits_noSelfIntersection_firstFamily
    {n l : ℕ} [NeZero n] (hn : 2 < n) (hl0 : 0 < l) (hln : l ≤ n) :
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } : ℚ) =
      if l < n then ((n : ℚ) / (l : ℚ)) * (Nat.choose l (n - l) : ℚ) else 2 := by
  let e : { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
        p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } ≃
      { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) // p.length = l ∧ p.IsPrimitive } :=
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1⟩
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2,
        firstFamily_primPseudoOrbit_noSelfIntersection hn
          (by rw [p.2.1]; exact hl0) (by rw [p.2.1]; exact hln) p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_primitivePseudoOrbits_firstFamily hn hl0 hln]

end NoSelfIntersection

end Papers.arxiv_2107_13051
