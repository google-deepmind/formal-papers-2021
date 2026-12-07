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

public import Papers.arxiv_2107_13051.PseudoOrbit
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.List.Chain
import Mathlib.Data.List.ChainOfFn
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Bond-to-Pseudo-Orbit Enumeration (`2^N`) and Extended Binomials

Formalizes the bond-to-pseudo-orbit bijection and counting theorem from
Section 2 of Engelthaler, Hellerman, and Hudgins (`arXiv:2107.13051v2`): for any balanced finite
set `B` of distinct bonds in a digraph `D` where every vertex has out-degree at most `2` in `B`,
the number of pseudo orbits whose bond multiset equals `B` is `2^N`, where `N` is the number of
vertices appearing twice as bond origins in `B`.

Also provides the equivalence `pseudoOrbitOfBondsEquivPerm` between `{ p // p.bonds = B.val }`
and transition-compatible bond permutations `{ π : Equiv.Perm B // ∀ b, (π b).origin = b.term }`,
characterization lemmas relating balanced bond sets to `OnlyTwoEncountersOfLengthZero` and
`NoSelfIntersection`, and the extended binomial coefficient `fracChoose` used in Sections 3 and 4.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.PseudoOrbit.instFiniteOfBondsEq`,
  `Papers.arxiv_2107_13051.PseudoOrbit.instFintypeOfBondsEq`
- `Papers.arxiv_2107_13051.card_pseudoOrbits_of_bonds_eq`
- `Papers.arxiv_2107_13051.onlyTwoEncountersOfLengthZero_of_bonds_eq`,
  `Papers.arxiv_2107_13051.noSelfIntersection_of_bonds_eq`
- `Papers.arxiv_2107_13051.fracChoose`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 2, lines 320–342):
  `card_pseudoOrbits_of_bonds_eq`.
- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 3.2, lines 461 & 490):
  `fracChoose` convention for fractional binomial arguments.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

section BondsToPseudoOrbit
variable {V : Type*} {D : Digraph V}

private lemma mem_of_mem_bonds_periodicOrbit {p : PseudoOrbit D} (h : p.bonds.Nodup)
    {γ₁ γ₂ : PeriodicOrbit D} (h1 : γ₁ ∈ p.orbits) (h2 : γ₂ ∈ p.orbits) {b : Bond D}
    (hb1 : b ∈ γ₁.bonds) (hb2 : b ∈ γ₂.bonds) : γ₁ = γ₂ := by
  by_contra hne; rcases p with ⟨s⟩; change γ₁ ∈ s at h1; change γ₂ ∈ s at h2
  obtain ⟨s₁, hs₁⟩ := Multiset.exists_cons_of_mem h1
  obtain ⟨s₂, hs₂⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp (hs₁ ▸ h2)).resolve_left (Ne.symm hne))
  have hsum : (s.map PeriodicOrbit.bonds).sum =
      γ₁.bonds + (γ₂.bonds + (s₂.map PeriodicOrbit.bonds).sum) := by
    rw [hs₁, hs₂, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
  rw [PseudoOrbit.bonds_def] at h; change (s.map PeriodicOrbit.bonds).sum.Nodup at h
  rw [hsum, Multiset.nodup_add] at h
  exact Multiset.disjoint_left.mp h.2.2 hb1 (Multiset.mem_add.mpr (Or.inl hb2))

private lemma orbit_exists_of_mem_bonds {p : PseudoOrbit D}
    {b : Bond D} (hb : b ∈ p.bonds) : ∃ γ ∈ p.orbits, b ∈ γ.bonds := by
  rcases p with ⟨s⟩; simp only [PseudoOrbit.bonds_def] at hb
  induction s using Multiset.induction_on with
  | empty => simp at hb
  | cons γ s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_add] at hb
    rcases hb with hbγ | hbs
    · exact ⟨γ, Multiset.mem_cons_self _ _, hbγ⟩
    · obtain ⟨γ', hγ', hb'⟩ := ih hbs; exact ⟨γ', Multiset.mem_cons_of_mem hγ', hb'⟩

private lemma nodup_bonds_of_mem_orbits {p : PseudoOrbit D}
    (h : p.bonds.Nodup) {γ : PeriodicOrbit D} (hγ : γ ∈ p.orbits) : γ.bonds.Nodup := by
  rcases p with ⟨s⟩; obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hγ
  rw [PseudoOrbit.bonds_def, ht, Multiset.map_cons, Multiset.sum_cons, Multiset.nodup_add] at h
  exact h.1

private lemma bonds_le_of_mem_orbits {p : PseudoOrbit D}
    {γ : PeriodicOrbit D} (hγ : γ ∈ p.orbits) : γ.bonds ≤ p.bonds := by
  rcases p with ⟨s⟩; obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hγ
  rw [PseudoOrbit.bonds_def, ht, Multiset.map_cons, Multiset.sum_cons]
  exact Multiset.le_add_right _ _

private def periodicOrbitNextBond [DecidableEq V] (γ : PeriodicOrbit D) (b : Bond D) : Bond D :=
  Quotient.liftOn γ (fun c ↦ if h : c.bonds.Nodup ∧ b ∈ c.bonds then c.bonds.next b h.2 else b)
    fun c₁ c₂ ⟨k, hk⟩ ↦ by
      have hc : c₂ = c₁.rotate k := Circuit.ext hk.symm
      have hrot : c₁.bonds.IsRotated c₂.bonds := ⟨k, (hc ▸ c₁.bonds_rotate k).symm⟩
      by_cases h1 : c₁.bonds.Nodup ∧ b ∈ c₁.bonds
      · have h2 : c₂.bonds.Nodup ∧ b ∈ c₂.bonds := ⟨hrot.nodup_iff.mp h1.1, hrot.mem_iff.mp h1.2⟩
        split_ifs; exact List.isRotated_next_eq hrot h1.1 h1.2
      · have h2 : ¬ (c₂.bonds.Nodup ∧ b ∈ c₂.bonds) := fun ⟨hn, hm⟩ ↦
          h1 ⟨hrot.nodup_iff.mpr hn, hrot.mem_iff.mpr hm⟩
        split_ifs; rfl

private lemma periodicOrbitNextBond_mk [DecidableEq V] (c : Circuit D) (hc : c.bonds.Nodup)
    (b : Bond D) (hb : b ∈ c.bonds) :
    periodicOrbitNextBond (PeriodicOrbit.mk c) b = c.bonds.next b hb := by
  change (if h : c.bonds.Nodup ∧ b ∈ c.bonds then c.bonds.next b h.2 else b) = _
  split_ifs with h <;> [rfl; exact (h ⟨hc, hb⟩).elim]

private lemma periodicOrbitNextBond_mem [DecidableEq V] {γ : PeriodicOrbit D}
    (hγ : γ.bonds.Nodup) {b : Bond D} (hb : b ∈ γ.bonds) :
    periodicOrbitNextBond γ b ∈ γ.bonds := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.bonds_mk, Multiset.coe_nodup] at hγ
  rw [PeriodicOrbit.bonds_mk, Multiset.mem_coe] at hb ⊢
  rw [periodicOrbitNextBond_mk c hγ b hb]; exact List.next_mem _ _ _

private lemma periodicOrbitNextBond_origin [DecidableEq V] {γ : PeriodicOrbit D}
    (hγ : γ.bonds.Nodup) {b : Bond D} (hb : b ∈ γ.bonds) :
    (periodicOrbitNextBond γ b).origin = b.term := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.bonds_mk, Multiset.coe_nodup] at hγ
  rw [PeriodicOrbit.bonds_mk, Multiset.mem_coe] at hb
  rw [periodicOrbitNextBond_mk c hγ b hb]; obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hb
  have hcl : i < c.length := by simpa using hi
  have hb_at : b = c.bondAt ⟨i, hcl⟩ := by rw [← hib]; simp [Circuit.bonds_def]
  have hnext : c.bonds.next b hb = c.bondAt ⟨(i + 1) % c.length, Nat.mod_lt _ c.length_pos⟩ := by
    have hib' : c.bonds.next b hb = c.bonds.next (c.bonds[i]'hi) (List.getElem_mem hi) := by
      cases hib; rfl
    rw [hib', List.next_getElem _ hγ i hi]; simp [Circuit.bonds_def]
  rw [hnext, hb_at]; rfl

private lemma periodicOrbitNextBond_inj [DecidableEq V] {γ : PeriodicOrbit D}
    (hγ : γ.bonds.Nodup) {b₁ b₂ : Bond D} (hb₁ : b₁ ∈ γ.bonds) (hb₂ : b₂ ∈ γ.bonds)
    (heq : periodicOrbitNextBond γ b₁ = periodicOrbitNextBond γ b₂) : b₁ = b₂ := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.bonds_mk, Multiset.coe_nodup] at hγ
  rw [PeriodicOrbit.bonds_mk, Multiset.mem_coe] at hb₁ hb₂
  rw [periodicOrbitNextBond_mk c hγ b₁ hb₁, periodicOrbitNextBond_mk c hγ b₂ hb₂] at heq
  have hprev := congrArg (fun x : Bond D ↦ if hx : x ∈ c.bonds then c.bonds.prev x hx else b₁) heq
  have hm1 : c.bonds.next b₁ hb₁ ∈ c.bonds := List.next_mem _ _ _
  have hm2 : c.bonds.next b₂ hb₂ ∈ c.bonds := List.next_mem _ _ _
  split_ifs at hprev; rwa [List.prev_next _ hγ, List.prev_next _ hγ] at hprev

private lemma exists_pow_apply_eq_self {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) x = x := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (π ^ n) x)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨j - i, by omega, (π ^ i).injective ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, hij]
  · refine ⟨i - j, by omega, (π ^ j).injective ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, ← hij]

private noncomputable def permCycleLen {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) : ℕ := by
  classical exact Nat.find (exists_pow_apply_eq_self π x)

private lemma permCycleLen_pos {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) :
    0 < permCycleLen π x := by classical exact (Nat.find_spec (exists_pow_apply_eq_self π x)).1

private lemma perm_pow_cycleLen {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) :
    (π ^ permCycleLen π x) x = x := by
  classical exact (Nat.find_spec (exists_pow_apply_eq_self π x)).2

private lemma permCycleLen_min {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α)
    {k : ℕ} (hk0 : 0 < k) (hk : k < permCycleLen π x) : (π ^ k) x ≠ x := by
  classical exact fun heq ↦ Nat.find_min (exists_pow_apply_eq_self π x) hk ⟨hk0, heq⟩

private lemma permCycleLen_le {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α)
    {k : ℕ} (hk0 : 0 < k) (hk : (π ^ k) x = x) : permCycleLen π x ≤ k := by
  classical exact Nat.find_min' _ ⟨hk0, hk⟩

private lemma perm_pow_mod_cycleLen {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α)
    (k : ℕ) : (π ^ (k % permCycleLen π x)) x = (π ^ k) x := by
  have hmul : ∀ q : ℕ, (π ^ (q * permCycleLen π x)) x = x := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, perm_pow_cycleLen, ih]
  conv_rhs => rw [← Nat.div_add_mod k (permCycleLen π x), add_comm, pow_add,
    Equiv.Perm.mul_apply, mul_comm, hmul]

private lemma perm_pow_injOn_lt_cycleLen {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α)
    {i j : ℕ} (hi : i < permCycleLen π x) (hj : j < permCycleLen π x)
    (heq : (π ^ i) x = (π ^ j) x) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd ((π ^ i).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, heq]))
      (permCycleLen_min π x (by omega) (by omega))
  · rfl
  · exact absurd ((π ^ j).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hji.le, ← heq]))
      (permCycleLen_min π x (by omega) (by omega))

private lemma permCycleLen_eq_of_sameCycle {α : Type*} [Finite α] (π : Equiv.Perm α)
    {x y : α} (h : π.SameCycle x y) : permCycleLen π x = permCycleLen π y := by
  obtain ⟨m, rfl⟩ := h
  have hiff : ∀ k : ℕ, (π ^ k) x = x ↔ (π ^ k) ((π ^ m) x) = (π ^ m) x := fun k ↦ by
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, zpow_natCast, (π ^ m).injective.eq_iff]
  exact le_antisymm
    (permCycleLen_le π x (permCycleLen_pos π _) ((hiff _).mpr (perm_pow_cycleLen π _)))
    (permCycleLen_le π _ (permCycleLen_pos π x) ((hiff _).mp (perm_pow_cycleLen π x)))

private noncomputable def permCycleCircuit {B : Finset (Bond D)}
    (π : Equiv.Perm B) (hπ : ∀ b : B, (π b).1.origin = b.1.term) (b : B) : Circuit D where
  vertices := List.ofFn fun i : Fin (permCycleLen π b) ↦ ((π ^ i.1) b).1.origin
  nonempty := fun h ↦ (permCycleLen_pos π b).ne' (by simpa using congrArg List.length h)
  chain := by
    rw [List.isChain_ofFn]; intro i _
    have hstep : ((π ^ (i + 1)) b).1.origin = ((π ^ i) b).1.term := by
      rw [pow_succ', Equiv.Perm.mul_apply, hπ]
    rw [hstep]; exact ((π ^ i) b).1.adj
  closed := by
    have hpos := permCycleLen_pos π b
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hwrap : ((π ^ 0) b).1.origin = ((π ^ (permCycleLen π b - 1)) b).1.term := by
      rw [pow_zero, Equiv.Perm.one_apply]
      conv_lhs => rw [← perm_pow_cycleLen π b,
        show permCycleLen π b = permCycleLen π b - 1 + 1 from (Nat.sub_add_cancel hpos).symm,
        pow_succ', Equiv.Perm.mul_apply]
      exact hπ _
    rw [hwrap]; exact ((π ^ (permCycleLen π b - 1)) b).1.adj

private lemma permCycleCircuit_vertices {B : Finset (Bond D)}
    (π : Equiv.Perm B) (hπ : ∀ b : B, (π b).1.origin = b.1.term) (b : B) :
    (permCycleCircuit π hπ b).vertices =
      List.ofFn fun i : Fin (permCycleLen π b) ↦ ((π ^ i.1) b).1.origin := rfl

private lemma permCycleCircuit_length {B : Finset (Bond D)}
    (π : Equiv.Perm B) (hπ : ∀ b : B, (π b).1.origin = b.1.term) (b : B) :
    (permCycleCircuit π hπ b).length = permCycleLen π b := by
  rw [Circuit.length_def, permCycleCircuit_vertices, List.length_ofFn]

private lemma permCycleCircuit_bonds {B : Finset (Bond D)}
    (π : Equiv.Perm B) (hπ : ∀ b : B, (π b).1.origin = b.1.term) (b : B) :
    (permCycleCircuit π hπ b).bonds =
      List.ofFn fun i : Fin (permCycleLen π b) ↦ ((π ^ i.1) b).1 := by
  refine List.ext_getElem (by simp [permCycleCircuit_length]) fun i hi1 hi2 ↦ ?_
  have hi : i < permCycleLen π b := by simpa using hi2
  have h1 : (permCycleCircuit π hπ b).bonds[i]'hi1 = (permCycleCircuit π hπ b).bondAt
      ⟨i, by rwa [permCycleCircuit_length]⟩ := by simp [Circuit.bonds_def]
  have h2 : (List.ofFn fun i : Fin (permCycleLen π b) ↦ ((π ^ i.1) b).1)[i]'hi2 =
      ((π ^ i) b).1 := by simp
  rw [h1, h2]; ext1
  · rw [Circuit.bondAt_origin]
    simp only [permCycleCircuit_vertices, List.getElem_ofFn]
  · rw [Circuit.bondAt_term]
    have hlen := permCycleCircuit_length π hπ b
    have hterm : (permCycleCircuit π hπ b).vertices[(i + 1) % (permCycleCircuit π hπ b).length]'(
        Nat.mod_lt _ (permCycleCircuit π hπ b).length_pos) =
        ((π ^ ((i + 1) % permCycleLen π b)) b).1.origin := by
      simp only [permCycleCircuit_vertices, List.getElem_ofFn, hlen]
    rw [hterm, perm_pow_mod_cycleLen, pow_succ', Equiv.Perm.mul_apply, hπ]

private lemma permCycleCircuit_bonds_nodup {B : Finset (Bond D)}
    (π : Equiv.Perm B) (hπ : ∀ b : B, (π b).1.origin = b.1.term) (b : B) :
    (permCycleCircuit π hπ b).bonds.Nodup := by
  rw [permCycleCircuit_bonds]
  exact List.nodup_ofFn.mpr fun i j hij ↦
    Fin.ext (perm_pow_injOn_lt_cycleLen π b i.2 j.2 (Subtype.ext hij))

private lemma permCycleCircuit_mem_bonds_iff {B : Finset (Bond D)}
    (π : Equiv.Perm B) (hπ : ∀ b : B, (π b).1.origin = b.1.term) (b : B) (x : Bond D) :
    x ∈ (permCycleCircuit π hπ b).bonds ↔ ∃ hx : x ∈ B, π.SameCycle b ⟨x, hx⟩ := by
  rw [permCycleCircuit_bonds]; simp only [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨((π ^ i.1) b).2, ⟨i.1, rfl⟩⟩
  · rintro ⟨hx, hsc⟩; obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    exact ⟨⟨m % permCycleLen π b, Nat.mod_lt _ (permCycleLen_pos π b)⟩,
      by rw [perm_pow_mod_cycleLen, hm]⟩

private noncomputable def permCycleOrbit {B : Finset (Bond D)}
    (π : Equiv.Perm B) (hπ : ∀ b : B, (π b).1.origin = b.1.term) :
    Quotient (Equiv.Perm.SameCycle.setoid π) → PeriodicOrbit D :=
  Quotient.lift (fun b ↦ PeriodicOrbit.mk (permCycleCircuit π hπ b)) fun b₁ b₂ hsc ↦ by
    apply PeriodicOrbit.mk_eq_mk.mpr
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    refine ⟨m, List.ext_getElem (by simp [permCycleCircuit_vertices,
      permCycleLen_eq_of_sameCycle π hsc]) fun i hi1 hi2 ↦ ?_⟩
    simp only [permCycleCircuit_vertices, List.getElem_rotate, List.length_ofFn, List.getElem_ofFn]
    rw [perm_pow_mod_cycleLen, pow_add, Equiv.Perm.mul_apply, hm]

private noncomputable def toPermOfBonds [DecidableEq V] {B : Finset (Bond D)}
    (p : { p : PseudoOrbit D // p.bonds = B.val }) :
    { π : Equiv.Perm B // ∀ b : B, (π b).1.origin = b.1.term } := by
  classical
  have hnodup : p.1.bonds.Nodup := p.2.symm ▸ B.nodup
  have hmem_p : ∀ b : B, b.1 ∈ p.1.bonds := fun b ↦ p.2.symm ▸ Finset.mem_val.mpr b.2
  let γof : B → PeriodicOrbit D := fun b ↦ (orbit_exists_of_mem_bonds (hmem_p b)).choose
  have hγof : ∀ b : B, γof b ∈ p.1.orbits ∧ b.1 ∈ (γof b).bonds := fun b ↦
    (orbit_exists_of_mem_bonds (hmem_p b)).choose_spec
  let f : B → B := fun b ↦
    ⟨periodicOrbitNextBond (γof b) b.1,
      Finset.mem_val.mp (p.2 ▸ Multiset.mem_of_le (bonds_le_of_mem_orbits (hγof b).1)
        (periodicOrbitNextBond_mem (nodup_bonds_of_mem_orbits hnodup (hγof b).1) (hγof b).2))⟩
  have hinj : Function.Injective f := by
    intro b₁ b₂ hfeq
    have hmem1 :=
      periodicOrbitNextBond_mem (nodup_bonds_of_mem_orbits hnodup (hγof b₁).1) (hγof b₁).2
    have hmem2 : (f b₁).1 ∈ (γof b₂).bonds := by
      rw [hfeq]; exact periodicOrbitNextBond_mem (nodup_bonds_of_mem_orbits hnodup (hγof b₂).1)
        (hγof b₂).2
    have hγeq : γof b₁ = γof b₂ :=
      mem_of_mem_bonds_periodicOrbit hnodup (hγof b₁).1 (hγof b₂).1 hmem1 hmem2
    have hnext : periodicOrbitNextBond (γof b₁) b₁.1 = periodicOrbitNextBond (γof b₁) b₂.1 := by
      have h1 : (f b₁).1 = (f b₂).1 := congrArg Subtype.val hfeq; simpa [f, hγeq] using h1
    exact Subtype.ext (periodicOrbitNextBond_inj (nodup_bonds_of_mem_orbits hnodup (hγof b₁).1)
      (hγof b₁).2 (hγeq ▸ (hγof b₂).2) hnext)
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), fun b ↦
    periodicOrbitNextBond_origin (nodup_bonds_of_mem_orbits hnodup (hγof b).1) (hγof b).2⟩

private lemma toPermOfBonds_apply [DecidableEq V] {B : Finset (Bond D)}
    (p : { p : PseudoOrbit D // p.bonds = B.val }) {γ : PeriodicOrbit D}
    (hγ : γ ∈ p.1.orbits) {b : B} (hb : b.1 ∈ γ.bonds) :
    ((toPermOfBonds p).1 b).1 = periodicOrbitNextBond γ b.1 := by
  classical
  have hnodup : p.1.bonds.Nodup := p.2.symm ▸ B.nodup
  have hex := (orbit_exists_of_mem_bonds (p.2.symm ▸ Finset.mem_val.mpr b.2)).choose_spec
  have heq : (orbit_exists_of_mem_bonds (p.2.symm ▸ Finset.mem_val.mpr b.2)).choose = γ :=
    mem_of_mem_bonds_periodicOrbit hnodup hex.1 hγ hex.2 hb
  change periodicOrbitNextBond
    (orbit_exists_of_mem_bonds (p.2.symm ▸ Finset.mem_val.mpr b.2)).choose b.1 = _
  rw [heq]

private noncomputable def ofPermOfBonds [DecidableEq V] {B : Finset (Bond D)}
    (π : { π : Equiv.Perm B // ∀ b : B, (π b).1.origin = b.1.term }) :
    { p : PseudoOrbit D // p.bonds = B.val } := by
  classical
  let p : PseudoOrbit D :=
    ⟨(Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid π.1))).val.map
      (permCycleOrbit π.1 π.2)⟩
  refine ⟨p, ?_⟩; ext x; rw [PseudoOrbit.bonds_def]
  have hcount_sum : ∀ (s : Finset (Quotient (Equiv.Perm.SameCycle.setoid π.1))),
      ((s.val.map (permCycleOrbit π.1 π.2)).map PeriodicOrbit.bonds).sum.count x =
        ∑ q ∈ s, (permCycleOrbit π.1 π.2 q).bonds.count x := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.sum_cons,
        Multiset.count_add, Finset.sum_insert ha, ih]
  rw [hcount_sum Finset.univ]
  by_cases hx : x ∈ B
  · rw [Multiset.count_eq_one_of_mem B.nodup hx]
    have hq : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid π.1),
        (permCycleOrbit π.1 π.2 q).bonds.count x = if q = Quotient.mk _ ⟨x, hx⟩ then 1 else 0 := by
      intro q; induction q using Quotient.inductionOn with | _ b =>
      have hnodup_c : (permCycleOrbit π.1 π.2 (Quotient.mk _ b)).bonds.Nodup := by
        change (PeriodicOrbit.mk (permCycleCircuit π.1 π.2 b)).bonds.Nodup
        rw [PeriodicOrbit.bonds_mk, Multiset.coe_nodup]
        exact permCycleCircuit_bonds_nodup π.1 π.2 b
      have hmem_iff : x ∈ (permCycleOrbit π.1 π.2 (Quotient.mk _ b)).bonds ↔
          ∃ hx' : x ∈ B, π.1.SameCycle b ⟨x, hx'⟩ := by
        change x ∈ (PeriodicOrbit.mk (permCycleCircuit π.1 π.2 b)).bonds ↔ _
        rw [PeriodicOrbit.bonds_mk, Multiset.mem_coe, permCycleCircuit_mem_bonds_iff]
      split_ifs with hqb
      · exact Multiset.count_eq_one_of_mem hnodup_c (hmem_iff.mpr ⟨hx, Quotient.exact hqb⟩)
      · exact Multiset.count_eq_zero.mpr fun hm ↦ hqb (Quotient.sound (hmem_iff.mp hm).2)
    simp only [hq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [Multiset.count_eq_zero.mpr hx, Finset.sum_eq_zero]
    intro q _; induction q using Quotient.inductionOn with | _ b =>
    refine Multiset.count_eq_zero.mpr fun hm ↦ hx ?_
    change x ∈ (PeriodicOrbit.mk (permCycleCircuit π.1 π.2 b)).bonds at hm
    rw [PeriodicOrbit.bonds_mk, Multiset.mem_coe, permCycleCircuit_mem_bonds_iff] at hm
    exact hm.1

/-- Bijection between pseudo orbits with bond multiset `B` and origin-terminus-compatible
permutations of `B`. -/
noncomputable def pseudoOrbitOfBondsEquivPerm [DecidableEq V] (B : Finset (Bond D)) :
    { p : PseudoOrbit D // p.bonds = B.val } ≃
      { π : Equiv.Perm B // ∀ b : B, (π b).1.origin = b.1.term } where
  toFun := toPermOfBonds
  invFun := ofPermOfBonds
  left_inv p := by
    classical
    let π := toPermOfBonds p
    have hnext_eq : ∀ {c : Circuit D} {x y : Bond D} (h : x = y) (hx : x ∈ c.bonds)
        (hy : y ∈ c.bonds), c.bonds.next x hx = c.bonds.next y hy := fun h _ _ ↦ by subst h; rfl
    have hkey : ∀ (γ : PeriodicOrbit D), γ ∈ p.1.orbits → ∀ (b : B), b.1 ∈ γ.bonds →
        permCycleOrbit π.1 π.2 (Quotient.mk _ b) = γ := by
      intro γ hγ b hb; obtain ⟨c₀, hc₀_raw⟩ := Quotient.exists_rep γ
      have hc₀_rep : PeriodicOrbit.mk c₀ = γ := hc₀_raw
      subst hc₀_rep
      have hb' : b.1 ∈ c₀.bonds := by rwa [PeriodicOrbit.bonds_mk, Multiset.mem_coe] at hb
      obtain ⟨i₀, hi₀, hi₀eq⟩ := List.getElem_of_mem hb'
      let c := c₀.rotate i₀
      have hmk : PeriodicOrbit.mk c = PeriodicOrbit.mk c₀ := PeriodicOrbit.mk_rotate c₀ i₀
      have hcnodup : c.bonds.Nodup := by
        have := nodup_bonds_of_mem_orbits (p.2.symm ▸ B.nodup) hγ
        rw [← hmk, PeriodicOrbit.bonds_mk, Multiset.coe_nodup] at this; exact this
      have hc0 : c.bondAt ⟨0, c.length_pos⟩ = b.1 := by
        have hi₀' : i₀ < c₀.length := by simpa using hi₀
        have hc₀b : c₀.bondAt ⟨i₀, hi₀'⟩ = b.1 := by simpa [Circuit.bonds_def] using hi₀eq
        ext1
        · rw [Circuit.bondAt_origin]
          have h0 : c.vertices[0]'(c.length_def ▸ c.length_pos) =
              c₀.vertices[i₀]'(c₀.length_def ▸ hi₀') := by
            simp only [c, Circuit.vertices_rotate, List.getElem_rotate, zero_add]
            congr 1; exact Nat.mod_eq_of_lt (c₀.length_def ▸ hi₀')
          rw [h0, ← Circuit.bondAt_origin c₀ ⟨i₀, hi₀'⟩, hc₀b]
        · rw [Circuit.bondAt_term]
          have hterm : c.vertices[(0 + 1) % c.length]'(Nat.mod_lt _ c.length_pos) =
              (c₀.bondAt ⟨i₀, hi₀'⟩).term := by
            rw [Circuit.bondAt_term]
            simp only [c, Circuit.vertices_rotate, Circuit.length_rotate, List.getElem_rotate]
            congr 1; simp only [Circuit.length_def]; rw [Nat.mod_add_mod, Nat.add_comm 1 i₀]
          rw [hterm, hc₀b]
      have hpow : ∀ k : ℕ,
          ((π.1 ^ k) b).1 = c.bondAt ⟨k % c.length, Nat.mod_lt _ c.length_pos⟩ := by
        intro k; induction k with
        | zero => simpa using hc0.symm
        | succ k ih =>
          have hmem_k : ((π.1 ^ k) b).1 ∈ (PeriodicOrbit.mk c).bonds := by
            rw [PeriodicOrbit.bonds_mk, Multiset.mem_coe, ih, Circuit.bonds_def]
            exact List.mem_ofFn.mpr ⟨_, rfl⟩
          rw [pow_succ', Equiv.Perm.mul_apply, toPermOfBonds_apply p (hmk ▸ hγ) hmem_k,
            periodicOrbitNextBond_mk c hcnodup _ (by simpa using hmem_k)]
          have hidx : ((π.1 ^ k) b).1 =
              c.bonds[k % c.length]'(by simp [Nat.mod_lt _ c.length_pos]) := by
            simp [Circuit.bonds_def, ih]
          rw [hnext_eq hidx (by simpa using hmem_k) (List.getElem_mem _),
            List.next_getElem _ hcnodup _ (by simp [Nat.mod_lt _ c.length_pos])]
          simp only [Circuit.bonds_def, List.getElem_ofFn, List.length_ofFn]
          congr 2; rw [Nat.mod_add_mod]
      have hlen : permCycleLen π.1 b = c.length := by
        have hdvd : c.length ∣ permCycleLen π.1 b := by
          have h1 := congrArg Subtype.val (perm_pow_cycleLen π.1 b); rw [hpow, ← hc0] at h1
          have hidx : c.bonds[permCycleLen π.1 b % c.length]'(by
              simp [Nat.mod_lt _ c.length_pos]) = c.bonds[0]'(by simp [c.length_pos]) := by
            simpa [Circuit.bonds_def] using h1
          have hmod0 : permCycleLen π.1 b % c.length = 0 := hcnodup.getElem_inj_iff.mp hidx
          exact Nat.dvd_of_mod_eq_zero hmod0
        have hle : permCycleLen π.1 b ≤ c.length := by
          refine permCycleLen_le π.1 b c.length_pos (Subtype.ext ?_)
          have hfin : (⟨c.length % c.length, Nat.mod_lt _ c.length_pos⟩ : Fin c.length) =
              ⟨0, c.length_pos⟩ := Fin.ext (Nat.mod_self _)
          rw [hpow, hfin, hc0]
        exact le_antisymm hle (Nat.le_of_dvd (permCycleLen_pos π.1 b) hdvd)
      rw [← hmk]; change PeriodicOrbit.mk (permCycleCircuit π.1 π.2 b) = PeriodicOrbit.mk c
      apply PeriodicOrbit.mk_eq_mk.mpr; refine ⟨0, ?_⟩; rw [List.rotate_zero]
      refine List.ext_getElem (by simp [permCycleCircuit_vertices, hlen, c.length_def])
        fun i hi1 _ ↦ ?_
      have hi : i < c.length := by simpa [permCycleCircuit_vertices, hlen] using hi1
      simp only [permCycleCircuit_vertices, List.getElem_ofFn]
      have hbi := congrArg Bond.origin (hpow i)
      have hfin : (⟨i % c.length, Nat.mod_lt _ c.length_pos⟩ : Fin c.length) = ⟨i, hi⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      rw [hbi, hfin, Circuit.bondAt_origin]
    ext1; apply PseudoOrbit.ext
    have hnodupL : (ofPermOfBonds π).1.orbits.Nodup :=
      (PseudoOrbit.isPrimitive_of_nodup_bonds ((ofPermOfBonds π).2.symm ▸ B.nodup)).1
    have hnodupR : p.1.orbits.Nodup :=
      (PseudoOrbit.isPrimitive_of_nodup_bonds (p.2.symm ▸ B.nodup)).1
    have hfs : (⟨(ofPermOfBonds π).1.orbits, hnodupL⟩ : Finset (PeriodicOrbit D)) =
        ⟨p.1.orbits, hnodupR⟩ := Finset.ext fun γ ↦ by
      change γ ∈ (ofPermOfBonds π).1.orbits ↔ γ ∈ p.1.orbits
      constructor
      · intro hmem
        simp only [ofPermOfBonds, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
          true_and] at hmem
        obtain ⟨q, rfl⟩ := hmem
        induction q using Quotient.inductionOn with | _ b =>
        obtain ⟨γ₀, hγ₀, hb₀⟩ := orbit_exists_of_mem_bonds (p.2.symm ▸ Finset.mem_val.mpr b.2)
        rw [hkey γ₀ hγ₀ b hb₀]; exact hγ₀
      · intro hmem
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero γ.bonds_ne_zero
        have hxB : x ∈ B := by
          have := Multiset.mem_of_le (bonds_le_of_mem_orbits hmem) hx
          rwa [p.2, Finset.mem_val] at this
        rw [← hkey γ hmem ⟨x, hxB⟩ hx]
        exact Multiset.mem_map.mpr ⟨Quotient.mk _ ⟨x, hxB⟩, Finset.mem_univ _, rfl⟩
    exact congrArg Finset.val hfs
  right_inv π := by
    rcases π with ⟨π, hπ⟩
    classical
    refine Subtype.ext (Equiv.ext fun b ↦ Subtype.ext ?_)
    have hnext_eq : ∀ {c : Circuit D} {x y : Bond D} (h : x = y) (hx : x ∈ c.bonds)
        (hy : y ∈ c.bonds), c.bonds.next x hx = c.bonds.next y hy := fun h _ _ ↦ by subst h; rfl
    have hmem_o : permCycleOrbit π hπ (Quotient.mk (Equiv.Perm.SameCycle.setoid π) b) ∈
        (ofPermOfBonds ⟨π, hπ⟩).1.orbits :=
      Multiset.mem_map.mpr
        ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid π) b, Finset.mem_univ _, rfl⟩
    have hmem_b_list : b.1 ∈ (permCycleCircuit π hπ b).bonds :=
      (permCycleCircuit_mem_bonds_iff π hπ b b.1).mpr ⟨b.2, Equiv.Perm.SameCycle.refl π b⟩
    have hmem_b : b.1 ∈
        (permCycleOrbit π hπ (Quotient.mk (Equiv.Perm.SameCycle.setoid π) b)).bonds := by
      change b.1 ∈ (PeriodicOrbit.mk (permCycleCircuit π hπ b)).bonds
      rwa [PeriodicOrbit.bonds_mk, Multiset.mem_coe]
    change ((toPermOfBonds (ofPermOfBonds ⟨π, hπ⟩)).1 b).1 = (π b).1
    rw [toPermOfBonds_apply (ofPermOfBonds ⟨π, hπ⟩) hmem_o hmem_b]
    change periodicOrbitNextBond (PeriodicOrbit.mk (permCycleCircuit π hπ b)) b.1 = (π b).1
    rw [periodicOrbitNextBond_mk _ (permCycleCircuit_bonds_nodup π hπ b) _ hmem_b_list]
    have h0 : b.1 = (permCycleCircuit π hπ b).bonds[0]'(by
        simp [Circuit.length_bonds, permCycleCircuit_length, permCycleLen_pos]) := by
      simp [permCycleCircuit_bonds]
    rw [hnext_eq h0 hmem_b_list (List.getElem_mem _),
      List.next_getElem _ (permCycleCircuit_bonds_nodup π hπ b) 0]
    simp only [permCycleCircuit_bonds, List.length_ofFn, List.getElem_ofFn, zero_add]
    rw [perm_pow_mod_cycleLen, pow_one]

/-- Finiteness of pseudo orbits realizing a given `Finset` of bonds. -/
instance PseudoOrbit.instFiniteOfBondsEq (B : Finset (Bond D)) :
    Finite { p : PseudoOrbit D // p.bonds = B.val } := by
  classical exact Finite.of_equiv _ (pseudoOrbitOfBondsEquivPerm B).symm

/-- Noncomputable `Fintype` instance on pseudo orbits realizing a given `Finset` of bonds. -/
noncomputable instance PseudoOrbit.instFintypeOfBondsEq (B : Finset (Bond D)) :
    Fintype { p : PseudoOrbit D // p.bonds = B.val } := Fintype.ofFinite _

private def permBondEquivProdEquiv (B : Finset (Bond D)) (Vsub : Finset V)
    (hV : ∀ b : B, b.1.origin ∈ Vsub ∧ b.1.term ∈ Vsub) :
    { π : Equiv.Perm B // ∀ b : B, (π b).1.origin = b.1.term } ≃
      ((v : Vsub) → ({ b : B // b.1.term = v.1 } ≃ { b : B // b.1.origin = v.1 })) where
  toFun π v :=
    { toFun := fun b ↦ ⟨π.1 b.1, (π.2 b.1).trans b.2⟩
      invFun := fun b ↦ ⟨π.1.symm b.1, by
        have h := π.2 (π.1.symm b.1)
        simp only [Equiv.apply_symm_apply] at h; exact h.symm.trans b.2⟩
      left_inv := fun b ↦ Subtype.ext (π.1.symm_apply_apply b.1)
      right_inv := fun b ↦ Subtype.ext (π.1.apply_symm_apply b.1) }
  invFun e :=
    ⟨{ toFun := fun b ↦ (e ⟨b.1.term, (hV b).2⟩ ⟨b, rfl⟩).1
       invFun := fun b ↦ ((e ⟨b.1.origin, (hV b).1⟩).symm ⟨b, rfl⟩).1
       left_inv := fun b ↦ by
         dsimp only
         let b' := (e ⟨b.1.term, (hV b).2⟩ ⟨b, rfl⟩).1
         have hb' : b'.1.origin = b.1.term := (e ⟨b.1.term, (hV b).2⟩ ⟨b, rfl⟩).2
         have hsub : ∀ {v₁ v₂ : Vsub} (hv : v₁ = v₂) (x : { x : B // x.1.origin = v₁.1 }),
             ((e v₁).symm x).1 = ((e v₂).symm ⟨x.1, x.2.trans (congrArg Subtype.val hv)⟩).1 := by
           rintro v₁ _ rfl x; rfl
         rw [hsub (Subtype.ext hb' : ⟨b'.1.origin, (hV b').1⟩ = ⟨b.1.term, (hV b).2⟩)]
         exact congrArg Subtype.val ((e ⟨b.1.term, (hV b).2⟩).symm_apply_apply ⟨b, rfl⟩)
       right_inv := fun b ↦ by
         dsimp only
         let b' := ((e ⟨b.1.origin, (hV b).1⟩).symm ⟨b, rfl⟩).1
         have hb' : b'.1.term = b.1.origin := ((e ⟨b.1.origin, (hV b).1⟩).symm ⟨b, rfl⟩).2
         have hsub : ∀ {v₁ v₂ : Vsub} (hv : v₁ = v₂) (x : { x : B // x.1.term = v₁.1 }),
             (e v₁ x).1 = (e v₂ ⟨x.1, x.2.trans (congrArg Subtype.val hv)⟩).1 := by
           rintro v₁ _ rfl x; rfl
         rw [hsub (Subtype.ext hb' : ⟨b'.1.term, (hV b').2⟩ = ⟨b.1.origin, (hV b).1⟩)]
         exact congrArg Subtype.val ((e ⟨b.1.origin, (hV b).1⟩).apply_symm_apply ⟨b, rfl⟩) },
     fun b ↦ (e ⟨b.1.term, (hV b).2⟩ ⟨b, rfl⟩).2⟩
  left_inv _ := by apply Subtype.ext; apply Equiv.ext; intro; rfl
  right_inv e := by
    funext v; apply Equiv.ext; rintro ⟨b, hb⟩; apply Subtype.ext
    cases v with | mk v hv => dsimp only at hb ⊢; subst hb; rfl

private lemma card_subtype_bond_eq_count [DecidableEq V] (B : Finset (Bond D))
    (f : Bond D → V) (v : V) : Fintype.card { b : B // f b.1 = v } = (B.val.map f).count v := by
  have h2 : (B.filter fun b ↦ f b = v).card = (B.val.map f).count v := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      by_cases hfa : f a = v
      · simp only [Finset.filter_insert, hfa, ↓reduceIte, Finset.insert_val_of_notMem ha,
          Multiset.map_cons]
        rw [Finset.card_insert_of_notMem (by simp [ha]), ih, Multiset.count_cons_self]
      · simp only [Finset.filter_insert, hfa, ↓reduceIte, Finset.insert_val_of_notMem ha,
          Multiset.map_cons]
        rw [ih, Multiset.count_cons_of_ne (Ne.symm hfa)]
  let e : { b : B // f b.1 = v } ≃ { b : Bond D // b ∈ B.filter (fun b ↦ f b = v) } :=
    { toFun := fun b ↦ ⟨b.1.1, Finset.mem_filter.mpr ⟨b.1.2, b.2⟩⟩
      invFun := fun b ↦ ⟨⟨b.1, (Finset.mem_filter.mp b.2).1⟩, (Finset.mem_filter.mp b.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : Fintype.card { b : B // f b.1 = v } = (B.filter fun b ↦ f b = v).card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  exact h1.trans h2

/-- For any balanced finite set `B` of bonds in which each vertex has out-degree at most `2`,
the number of pseudo orbits with bond multiset `B.val` is `2^N`, where `N` is the number of
vertices appearing twice in `B.val.map Bond.origin`. -/
theorem card_pseudoOrbits_of_bonds_eq {V : Type*} {D : Digraph V}
    [DecidableEq V] (B : Finset (Bond D))
    (hbal : B.val.map Bond.origin = B.val.map Bond.term)
    (hle : ∀ v : V, (B.val.map Bond.origin).count v ≤ 2) :
    Fintype.card { p : PseudoOrbit D // p.bonds = B.val } =
      2 ^ ((B.val.map Bond.origin).toFinset.filter
        (fun v ↦ (B.val.map Bond.origin).count v = 2)).card := by
  let Vsub : Finset V := B.image Bond.origin ∪ B.image Bond.term
  have hV : ∀ b : B, b.1.origin ∈ Vsub ∧ b.1.term ∈ Vsub := fun b ↦
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ b.2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ b.2)⟩
  rw [Fintype.card_congr (pseudoOrbitOfBondsEquivPerm B),
    Fintype.card_congr (permBondEquivProdEquiv B Vsub hV), Fintype.card_pi]
  have hfac : ∀ v : Vsub,
      Fintype.card ({ b : B // b.1.term = v.1 } ≃ { b : B // b.1.origin = v.1 }) =
        Nat.factorial ((B.val.map Bond.origin).count v.1) := fun v ↦ by
    have hcard_eq : Fintype.card { b : B // b.1.term = v.1 } =
        Fintype.card { b : B // b.1.origin = v.1 } := by
      rw [card_subtype_bond_eq_count, card_subtype_bond_eq_count, hbal]
    obtain ⟨e⟩ := Fintype.card_eq.mp hcard_eq
    rw [Fintype.card_equiv e, card_subtype_bond_eq_count, ← hbal]
  simp_rw [hfac]
  let S : Finset V := (B.val.map Bond.origin).toFinset.filter
    (fun v ↦ (B.val.map Bond.origin).count v = 2)
  have hprod : (∏ v : Vsub, Nat.factorial ((B.val.map Bond.origin).count v.1)) =
      ∏ v ∈ Vsub, Nat.factorial ((B.val.map Bond.origin).count v) :=
    Finset.prod_coe_sort Vsub fun v ↦ Nat.factorial ((B.val.map Bond.origin).count v)
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not Vsub
    (fun v : V ↦ (B.val.map Bond.origin).count v = 2)
    (fun v : V ↦ Nat.factorial ((B.val.map Bond.origin).count v))]
  have hS : Vsub.filter (fun v : V ↦ (B.val.map Bond.origin).count v = 2) = S := by
    ext v; simp only [S, Vsub, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Multiset.mem_toFinset]
    constructor
    · rintro ⟨_, hc⟩
      have hpos : 0 < (B.val.map Bond.origin).count v := by omega
      obtain ⟨b, hb, hbo⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
      exact ⟨Multiset.mem_map.mpr ⟨b, Finset.mem_val.mp hb, hbo⟩, hc⟩
    · rintro ⟨hm, hc⟩
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hm
      exact ⟨Or.inl ⟨b, Finset.mem_val.mp hb, rfl⟩, hc⟩
  have hp1 : ∏ v ∈ S, Nat.factorial ((B.val.map Bond.origin).count v) = 2 ^ S.card := by
    calc ∏ v ∈ S, Nat.factorial ((B.val.map Bond.origin).count v)
        = ∏ _v ∈ S, 2 := Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      _ = 2 ^ S.card := by simp
  have hp2 : ∏ v ∈ Vsub.filter (fun v : V ↦ ¬ (B.val.map Bond.origin).count v = 2),
      Nat.factorial ((B.val.map Bond.origin).count v) = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_
    have hne := (Finset.mem_filter.mp hv).2; have hvle := hle v
    have hcases : (B.val.map Bond.origin).count v = 0 ∨
        (B.val.map Bond.origin).count v = 1 := by omega
    rcases hcases with h0 | h1 <;> [rw [h0, Nat.factorial_zero]; rw [h1, Nat.factorial_one]]
  rw [hS, hp1, hp2, mul_one]

/-- If `p.bonds = B.val` where each vertex has origin multiplicity at most `2` and `N` vertices
have multiplicity `2`, then `p` has only `N` 2-encounters of length zero. -/
theorem onlyTwoEncountersOfLengthZero_of_bonds_eq [DecidableEq V]
    {p : PseudoOrbit D} {B : Finset (Bond D)} (hbonds : p.bonds = B.val)
    (hle : ∀ v : V, (B.val.map Bond.origin).count v ≤ 2) {N : ℕ}
    (hN : ((B.val.map Bond.origin).toFinset.filter
      (fun v ↦ (B.val.map Bond.origin).count v = 2)).card = N) :
    p.OnlyTwoEncountersOfLengthZero N := by
  have hverts : p.vertices = B.val.map Bond.origin := by
    rw [← p.map_origin_bonds, hbonds]
  refine ⟨hbonds ▸ B.nodup, fun v ↦ by rw [hverts]; exact hle v, ?_⟩
  rw [hverts]; exact hN

/-- If `p.bonds = B.val` and `B.val.map Bond.origin` has no duplicates, then `p` has no
self-intersections. -/
theorem noSelfIntersection_of_bonds_eq {p : PseudoOrbit D} {B : Finset (Bond D)}
    (hbonds : p.bonds = B.val) (hnodup : (B.val.map Bond.origin).Nodup) :
    p.NoSelfIntersection := by
  rw [PseudoOrbit.noSelfIntersection_def, ← p.map_origin_bonds, hbonds]
  exact hnodup

end BondsToPseudoOrbit

/-! ### Extended Binomial Coefficients (`fracChoose`) -/

section FracChoose

/-- Extended binomial coefficient evaluating to `Nat.choose (aNum.toNat / aDen) (bNum.toNat / bDen)`
when `aDen ≠ 0`, `bDen ≠ 0`, `(aDen : ℤ) ∣ aNum`, `(bDen : ℤ) ∣ bNum`, `0 ≤ aNum`, and `0 ≤ bNum`,
and `0` otherwise. -/
def fracChoose (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ) : ℕ :=
  if aDen ≠ 0 ∧ bDen ≠ 0 ∧ (aDen : ℤ) ∣ aNum ∧ (bDen : ℤ) ∣ bNum ∧ 0 ≤ aNum ∧ 0 ≤ bNum then
    Nat.choose (aNum.toNat / aDen) (bNum.toNat / bDen)
  else 0

lemma fracChoose_def (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ) :
    fracChoose aNum aDen bNum bDen =
      if aDen ≠ 0 ∧ bDen ≠ 0 ∧ (aDen : ℤ) ∣ aNum ∧ (bDen : ℤ) ∣ bNum ∧ 0 ≤ aNum ∧ 0 ≤ bNum then
        Nat.choose (aNum.toNat / aDen) (bNum.toNat / bDen)
      else 0 := by rfl

/-- Evaluation of `fracChoose` when all validity conditions hold. -/
@[simp] theorem fracChoose_eq_choose {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    (ha : aDen ≠ 0) (hb : bDen ≠ 0) (hda : (aDen : ℤ) ∣ aNum) (hdb : (bDen : ℤ) ∣ bNum)
    (ha0 : 0 ≤ aNum) (hb0 : 0 ≤ bNum) :
    fracChoose aNum aDen bNum bDen = Nat.choose (aNum.toNat / aDen) (bNum.toNat / bDen) := by
  simp [fracChoose, ha, hb, hda, hdb, ha0, hb0]

@[simp] theorem fracChoose_zero_left_den (aNum bNum : ℤ) (bDen : ℕ) :
    fracChoose aNum 0 bNum bDen = 0 := by simp [fracChoose]

@[simp] theorem fracChoose_zero_right_den (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) :
    fracChoose aNum aDen bNum 0 = 0 := by simp [fracChoose]

@[simp] theorem fracChoose_of_not_dvd_left {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    (h : ¬ (aDen : ℤ) ∣ aNum) : fracChoose aNum aDen bNum bDen = 0 := by simp [fracChoose, h]

@[simp] theorem fracChoose_of_not_dvd_right {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    (h : ¬ (bDen : ℤ) ∣ bNum) : fracChoose aNum aDen bNum bDen = 0 := by simp [fracChoose, h]

@[simp] theorem fracChoose_of_neg_left {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    (h : aNum < 0) : fracChoose aNum aDen bNum bDen = 0 := by simp [fracChoose, not_le.mpr h]

@[simp] theorem fracChoose_of_neg_right {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    (h : bNum < 0) : fracChoose aNum aDen bNum bDen = 0 := by simp [fracChoose, not_le.mpr h]

/-- Specialization of `fracChoose` to integer denominators `1`. -/
theorem fracChoose_one_one_nat (a b : ℕ) :
    fracChoose (a : ℤ) 1 (b : ℤ) 1 = Nat.choose a b := by simp [fracChoose]

/-- Specialization of `fracChoose` to exact natural multiples of the denominators. -/
theorem fracChoose_mul_nat {a aDen b bDen : ℕ} (ha : aDen ≠ 0) (hb : bDen ≠ 0) :
    fracChoose ((a * aDen : ℕ) : ℤ) aDen ((b * bDen : ℕ) : ℤ) bDen = Nat.choose a b := by
  rw [fracChoose_eq_choose ha hb ⟨a, by push_cast; ring⟩ ⟨b, by push_cast; ring⟩
    (Int.natCast_nonneg _) (Int.natCast_nonneg _), Int.toNat_natCast, Int.toNat_natCast,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ha), Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hb)]

/-- Positivity characterization for `fracChoose`. -/
theorem fracChoose_pos_iff {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ} :
    0 < fracChoose aNum aDen bNum bDen ↔
      aDen ≠ 0 ∧ bDen ≠ 0 ∧ (aDen : ℤ) ∣ aNum ∧ (bDen : ℤ) ∣ bNum ∧
        0 ≤ aNum ∧ 0 ≤ bNum ∧ bNum.toNat / bDen ≤ aNum.toNat / aDen := by
  rw [fracChoose_def]
  split_ifs with h
  · rcases h with ⟨ha, hb, hda, hdb, ha0, hb0⟩
    simp only [ha, hb, hda, hdb, ha0, hb0, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun hc ↦ le_of_not_gt fun hlt ↦ (Nat.choose_eq_zero_of_lt hlt ▸ hc).false,
      Nat.choose_pos⟩
  · constructor
    · intro hlt; exact (lt_irrefl 0 hlt).elim
    · rintro ⟨ha, hb, hda, hdb, ha0, hb0, _⟩; exact (h ⟨ha, hb, hda, hdb, ha0, hb0⟩).elim

/-- Whenever `0 < fracChoose aNum aDen bNum bDen`, `bNum.toNat / bDen ≤ aNum.toNat / aDen` holds. -/
theorem le_of_fracChoose_pos {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    (h : 0 < fracChoose aNum aDen bNum bDen) : bNum.toNat / bDen ≤ aNum.toNat / aDen :=
  (fracChoose_pos_iff.mp h).2.2.2.2.2.2

end FracChoose

end Papers.arxiv_2107_13051
