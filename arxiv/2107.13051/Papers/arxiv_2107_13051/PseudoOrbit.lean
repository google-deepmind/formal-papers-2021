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

public import Papers.arxiv_2107_13051.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Pseudo Orbits, Self-Intersections, Walk Sums, and Vertex Passing

Formalizes pseudo orbits (`PseudoOrbit`), self-intersection classes (`NoSelfIntersection` and
`OnlyTwoEncountersOfLengthZero`), and the walk-sum and vertex-passing lemmas from Section 2 of
Engelthaler, Hellerman, and Hudgins (`arXiv:2107.13051v2`):

- `PseudoOrbit`, `nullPseudoOrbit`, `PseudoOrbit.IsPrimitive`, `PseudoOrbit.NoSelfIntersection`,
  `PseudoOrbit.OnlyTwoEncountersOfLengthZero`, and primitivity of bond-nodup pseudo orbits.
- Walk-sum divisibility: `circuit_walkSum_mod_eq_zero`,
  `periodicOrbit_walkSum_mod_eq_zero`, and `pseudoOrbit_walkSum_mod_eq_zero`.
- Vertex-passing count: `circuit_passes_eq`,
  `periodicOrbit_passes_eq`, and `pseudoOrbit_passes_eq`.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.PseudoOrbit`, `Papers.arxiv_2107_13051.nullPseudoOrbit`
- `Papers.arxiv_2107_13051.PseudoOrbit.NoSelfIntersection`,
  `Papers.arxiv_2107_13051.PseudoOrbit.OnlyTwoEncountersOfLengthZero`
- `Papers.arxiv_2107_13051.circuit_walkSum_mod_eq_zero`,
  `Papers.arxiv_2107_13051.periodicOrbit_walkSum_mod_eq_zero`,
  `Papers.arxiv_2107_13051.pseudoOrbit_walkSum_mod_eq_zero`
- `Papers.arxiv_2107_13051.circuit_passes_eq`,
  `Papers.arxiv_2107_13051.periodicOrbit_passes_eq`,
  `Papers.arxiv_2107_13051.pseudoOrbit_passes_eq`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 2, lines 252–319):
  - Pseudo orbits and $2$-encounters of length zero (lines 252–268).
  - `\label{thm:circuitwalksum}` (lines 273–285): walk sum is a multiple of $n$.
  - `\label{thm:circuitpassing}` (lines 294–315): walk sum $mn$ passes each vertex $m$ times.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

/-! ### 1. Pseudo Orbits and Self-Intersections -/

/-- A pseudo orbit in a digraph `D`, represented as a finite multiset of periodic orbits. -/
@[ext]
structure PseudoOrbit {V : Type*} (D : Digraph V) where
  /-- The multiset of periodic orbits comprising the pseudo orbit. -/
  orbits : Multiset (PeriodicOrbit D)

/-- The null pseudo orbit containing no periodic orbits. -/
@[expose] def nullPseudoOrbit {V : Type*} (D : Digraph V) : PseudoOrbit D := ⟨0⟩

namespace PseudoOrbit
section Basic
variable {V : Type*} {D : Digraph V}

/-- Decidable equality on `PseudoOrbit D`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (PseudoOrbit D) :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁.orbits = p₂.orbits) PseudoOrbit.ext_iff.symm

/-- The total length of a pseudo orbit. -/
@[expose] def length (p : PseudoOrbit D) : ℕ := (p.orbits.map PeriodicOrbit.length).sum

lemma length_def (p : PseudoOrbit D) : p.length = (p.orbits.map PeriodicOrbit.length).sum := rfl

@[simp] theorem nullPseudoOrbit_orbits (D : Digraph V) : (nullPseudoOrbit D).orbits = 0 := rfl

@[simp] theorem nullPseudoOrbit_length (D : Digraph V) : (nullPseudoOrbit D).length = 0 := by
  simp [length_def]

/-- A pseudo orbit is primitive if its constituent periodic orbits are distinct and primitive. -/
@[expose] def IsPrimitive (p : PseudoOrbit D) : Prop :=
  p.orbits.Nodup ∧ ∀ γ ∈ p.orbits, γ.IsPrimitive

lemma isPrimitive_def (p : PseudoOrbit D) :
    p.IsPrimitive = (p.orbits.Nodup ∧ ∀ γ ∈ p.orbits, γ.IsPrimitive) := rfl

@[simp] theorem nullPseudoOrbit_isPrimitive (D : Digraph V) : (nullPseudoOrbit D).IsPrimitive := by
  simp [isPrimitive_def]

/-- Decidability of `PseudoOrbit.IsPrimitive`. -/
instance instDecidableIsPrimitive [DecidableEq V] (p : PseudoOrbit D) : Decidable p.IsPrimitive :=
  inferInstanceAs (Decidable (p.orbits.Nodup ∧ ∀ γ ∈ p.orbits, γ.IsPrimitive))

/-- The multiset of bonds appearing in a pseudo orbit, counted with multiplicity. -/
def bonds (p : PseudoOrbit D) : Multiset (Bond D) :=
  (p.orbits.map PeriodicOrbit.bonds).sum

lemma bonds_def (p : PseudoOrbit D) : p.bonds = (p.orbits.map PeriodicOrbit.bonds).sum := by rfl

@[simp] theorem nullPseudoOrbit_bonds (D : Digraph V) : (nullPseudoOrbit D).bonds = 0 := by
  simp [bonds_def]

/-- The multiset of vertices appearing in a pseudo orbit, counted with multiplicity. -/
def vertices (p : PseudoOrbit D) : Multiset V := (p.orbits.map PeriodicOrbit.vertices).sum

lemma vertices_def (p : PseudoOrbit D) :
    p.vertices = (p.orbits.map PeriodicOrbit.vertices).sum := by rfl

@[simp] theorem nullPseudoOrbit_vertices (D : Digraph V) : (nullPseudoOrbit D).vertices = 0 := by
  simp [vertices_def]

/-- Mapping `Bond.origin` over `p.bonds` yields `p.vertices`. -/
@[simp] theorem map_origin_bonds (p : PseudoOrbit D) : p.bonds.map Bond.origin = p.vertices := by
  rcases p with ⟨s⟩; simp only [bonds_def, vertices_def]
  induction s using Multiset.induction_on <;> simp [*]

/-- Mapping `Bond.term` over `p.bonds` yields `p.vertices`. -/
@[simp] theorem map_term_bonds (p : PseudoOrbit D) : p.bonds.map Bond.term = p.vertices := by
  rcases p with ⟨s⟩; simp only [bonds_def, vertices_def]
  induction s using Multiset.induction_on <;> simp [*]

/-- The number of bonds in a pseudo orbit equals its length. -/
@[simp] theorem card_bonds (p : PseudoOrbit D) : p.bonds.card = p.length := by
  rcases p with ⟨s⟩; simp only [bonds_def, length_def]
  induction s using Multiset.induction_on <;> simp [*]

/-- The number of vertices (with multiplicity) in a pseudo orbit equals its length. -/
@[simp] theorem card_vertices (p : PseudoOrbit D) : p.vertices.card = p.length := by
  rcases p with ⟨s⟩; simp only [vertices_def, length_def]
  induction s using Multiset.induction_on <;> simp [*]

/-- The number of periodic orbits in `p` is at most `p.length`. -/
theorem card_orbits_le_length (p : PseudoOrbit D) : p.orbits.card ≤ p.length := by
  rcases p with ⟨s⟩; simp only [length_def]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons γ s ih =>
    have := γ.length_pos
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega

/-- Every periodic orbit in `p` has length at most `p.length`. -/
theorem length_le_of_mem_orbits {p : PseudoOrbit D} {γ : PeriodicOrbit D}
    (hγ : γ ∈ p.orbits) : γ.length ≤ p.length := by
  rcases p with ⟨s⟩; simp only [length_def]
  induction s using Multiset.induction_on with
  | empty => simp at hγ
  | cons γ' s ih =>
    simp only [Multiset.mem_cons, Multiset.map_cons, Multiset.sum_cons] at hγ ⊢
    rcases hγ with rfl | hγ <;> [omega; exact Nat.le_add_left_of_le (ih hγ)]

/-- Finite ambient superset containing all pseudo orbits of length `l`. -/
def allOfLengthFinset [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (l : ℕ) :
    Finset (PseudoOrbit D) :=
  ((Finset.univ : Finset (Σ k : Fin (l + 1),
    (Fin k.1 → { γ : PeriodicOrbit D // γ.length ≤ l }))).image
    fun q ↦ ⟨↑(List.ofFn fun i ↦ (q.2 i).1)⟩).filter (fun p ↦ p.length = l)

/-- Membership in `allOfLengthFinset l` holds iff `p.length = l`. -/
theorem mem_allOfLengthFinset_iff [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (l : ℕ) (p : PseudoOrbit D) :
    p ∈ allOfLengthFinset (D := D) l ↔ p.length = l := by
  rw [allOfLengthFinset, Finset.mem_filter]
  refine ⟨And.right, fun hlen ↦ ⟨?_, hlen⟩⟩
  obtain ⟨L, hL_raw⟩ := Quot.exists_rep p.orbits
  have hL : (L : Multiset (PeriodicOrbit D)) = p.orbits := hL_raw
  have hcard : L.length ≤ l := by
    have h1 := p.card_orbits_le_length
    rw [← hL, Multiset.coe_card, hlen] at h1
    exact h1
  have hmem : ∀ i : Fin L.length, L[i.1].length ≤ l := fun i ↦
    (p.length_le_of_mem_orbits (hL ▸ Multiset.mem_coe.mpr (List.getElem_mem i.2))).trans hlen.le
  rw [Finset.mem_image]
  refine ⟨⟨⟨L.length, Nat.lt_succ_of_le hcard⟩, fun i ↦ ⟨L[i.1], hmem i⟩⟩, Finset.mem_univ _, ?_⟩
  apply PseudoOrbit.ext
  change (↑(List.ofFn fun i : Fin L.length ↦ L[i.1]) : Multiset (PeriodicOrbit D)) = p.orbits
  rw [List.ofFn_getElem, hL]

/-- Finiteness of pseudo orbits of fixed length `l` on a finite digraph. -/
instance instFintypeOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (l : ℕ) :
    Fintype { p : PseudoOrbit D // p.length = l } :=
  Fintype.subtype (allOfLengthFinset (D := D) l) (mem_allOfLengthFinset_iff l)

/-- Finiteness of primitive pseudo orbits of fixed length `l` on a finite digraph. -/
instance instFintypePrimitiveOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (l : ℕ) :
    Fintype { p : PseudoOrbit D // p.length = l ∧ p.IsPrimitive } :=
  Fintype.ofEquiv { p : { p : PseudoOrbit D // p.length = l } // p.1.IsPrimitive }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Basic

section WalkSumAndPasses
variable {n : ℕ} {D : Digraph (ZMod n)}

/-- The walk sum of a pseudo orbit on `Digraph (ZMod n)`. -/
def walkSum (p : PseudoOrbit D) : ℕ := (p.bonds.map Bond.arc).sum

lemma walkSum_def (p : PseudoOrbit D) : p.walkSum = (p.bonds.map Bond.arc).sum := by rfl

/-- The walk sum of a pseudo orbit equals the sum of walk sums of its constituent orbits. -/
theorem walkSum_eq_sum (p : PseudoOrbit D) :
    p.walkSum = (p.orbits.map PeriodicOrbit.walkSum).sum := by
  rcases p with ⟨s⟩; simp only [walkSum_def, bonds_def]
  induction s using Multiset.induction_on <;> simp [PeriodicOrbit.walkSum_def, *]

@[simp] theorem nullPseudoOrbit_walkSum (n : ℕ) (D : Digraph (ZMod n)) :
    (nullPseudoOrbit D).walkSum = 0 := by simp [walkSum_def]

/-- The number of times a pseudo orbit passes vertex `v : ZMod n`. -/
def passes (p : PseudoOrbit D) (v : ZMod n) : ℕ :=
  p.bonds.countP (fun b ↦ decide ((v - b.origin).val < b.arc))

lemma passes_def (p : PseudoOrbit D) (v : ZMod n) :
    p.passes v = p.bonds.countP (fun b ↦ decide ((v - b.origin).val < b.arc)) := by rfl

/-- The passing count of a pseudo orbit equals the sum of passing counts of its orbits. -/
theorem passes_eq_sum (p : PseudoOrbit D) (v : ZMod n) :
    p.passes v = (p.orbits.map (fun γ ↦ γ.passes v)).sum := by
  rcases p with ⟨s⟩; simp only [passes_def, bonds_def]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons γ s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_add, ih,
      PeriodicOrbit.passes_def]

@[simp] theorem nullPseudoOrbit_passes (n : ℕ) (D : Digraph (ZMod n)) (v : ZMod n) :
    (nullPseudoOrbit D).passes v = 0 := by simp [passes_def]

end WalkSumAndPasses

section SelfIntersections
variable {V : Type*} {D : Digraph V}

/-- A pseudo orbit has no self-intersections if its vertex multiset has no duplicates. -/
@[expose] def NoSelfIntersection (p : PseudoOrbit D) : Prop := p.vertices.Nodup

lemma noSelfIntersection_def (p : PseudoOrbit D) : p.NoSelfIntersection = p.vertices.Nodup := rfl

@[simp] theorem nullPseudoOrbit_noSelfIntersection (D : Digraph V) :
    (nullPseudoOrbit D).NoSelfIntersection := by simp [noSelfIntersection_def]

/-- Decidability of `PseudoOrbit.NoSelfIntersection`. -/
instance instDecidableNoSelfIntersection [DecidableEq V] (p : PseudoOrbit D) :
    Decidable p.NoSelfIntersection := inferInstanceAs (Decidable p.vertices.Nodup)

/-- Finiteness of self-intersection-free pseudo orbits of length `l`. -/
instance instFintypeNoSelfIntOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (l : ℕ) :
    Fintype { p : PseudoOrbit D // p.length = l ∧ p.NoSelfIntersection } :=
  Fintype.ofEquiv { p : { p : PseudoOrbit D // p.length = l } // p.1.NoSelfIntersection }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Finiteness of primitive self-intersection-free pseudo orbits of length `l`. -/
instance instFintypePrimNoSelfIntOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (l : ℕ) :
    Fintype { p : PseudoOrbit D // p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } :=
  Fintype.ofEquiv
    { p : { p : PseudoOrbit D // p.length = l ∧ p.IsPrimitive } // p.1.NoSelfIntersection }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1, p.2.2.1⟩, p.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A pseudo orbit has only `N` 2-encounters of length zero (and no other self-intersections) if no
bond repeats, every vertex appears at most twice, and exactly `N` vertices appear twice. -/
@[expose] def OnlyTwoEncountersOfLengthZero [DecidableEq V] (p : PseudoOrbit D) (N : ℕ) : Prop :=
  p.bonds.Nodup ∧ (∀ v, p.vertices.count v ≤ 2) ∧
    (p.vertices.toFinset.filter (fun v ↦ p.vertices.count v = 2)).card = N

lemma onlyTwoEncountersOfLengthZero_def [DecidableEq V] (p : PseudoOrbit D) (N : ℕ) :
    p.OnlyTwoEncountersOfLengthZero N =
      (p.bonds.Nodup ∧ (∀ v, p.vertices.count v ≤ 2) ∧
        (p.vertices.toFinset.filter (fun v ↦ p.vertices.count v = 2)).card = N) := rfl

/-- Decidability of `PseudoOrbit.OnlyTwoEncountersOfLengthZero`. -/
instance instDecidableOnlyTwoEncountersOfLengthZero [DecidableEq V] (p : PseudoOrbit D)
    (N : ℕ) : Decidable (p.OnlyTwoEncountersOfLengthZero N) :=
  decidable_of_iff (p.bonds.Nodup ∧ (∀ v ∈ p.vertices.toFinset, p.vertices.count v ≤ 2) ∧
      (p.vertices.toFinset.filter (fun v ↦ p.vertices.count v = 2)).card = N)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun v ↦
      if hv : v ∈ p.vertices then h2 v (Multiset.mem_toFinset.mpr hv)
      else by rw [Multiset.count_eq_zero.mpr hv]; exact Nat.zero_le 2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun v _ ↦ h2 v, h3⟩⟩

/-- Finiteness of pseudo orbits of length `l` with only `N` 2-encounters of length zero. -/
instance instFintypeTwoEncOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (l N : ℕ) : Fintype { p : PseudoOrbit D // p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } :=
  Fintype.ofEquiv
    { p : { p : PseudoOrbit D // p.length = l } // p.1.OnlyTwoEncountersOfLengthZero N }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Finiteness of primitive pseudo orbits of length `l` with only `N` 2-encounters of length zero.
-/
instance instFintypePrimTwoEncOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (l N : ℕ) :
    Fintype { p : PseudoOrbit D //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } :=
  Fintype.ofEquiv
    { p : { p : PseudoOrbit D // p.length = l ∧ p.IsPrimitive } //
      p.1.OnlyTwoEncountersOfLengthZero N }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1, p.2.2.1⟩, p.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Any pseudo orbit with nodup bond multiset is primitive. -/
theorem isPrimitive_of_nodup_bonds {p : PseudoOrbit D} (h : p.bonds.Nodup) : p.IsPrimitive := by
  rcases p with ⟨s⟩; simp only [bonds_def] at h
  refine ⟨?_, ?_⟩
  · induction s using Multiset.induction_on with
    | empty => simp
    | cons γ s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.nodup_add] at h
      rw [Multiset.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih h.2.1⟩
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero γ.bonds_ne_zero
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
      have hbs : b ∈ (s.map PeriodicOrbit.bonds).sum := by
        rw [ht, Multiset.map_cons, Multiset.sum_cons]; exact Multiset.mem_add.mpr (Or.inl hb)
      exact Multiset.disjoint_left.mp h.2.2 hb hbs
  · intro γ hγ; change γ ∈ s at hγ
    apply periodicOrbit_isPrimitive_of_nodup_bonds
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hγ
    rw [ht, Multiset.map_cons, Multiset.sum_cons, Multiset.nodup_add] at h; exact h.1

/-- Any pseudo orbit with only 2-encounters of length zero is primitive. -/
theorem OnlyTwoEncountersOfLengthZero.isPrimitive [DecidableEq V]
    {p : PseudoOrbit D} {N : ℕ} (h : p.OnlyTwoEncountersOfLengthZero N) : p.IsPrimitive :=
  isPrimitive_of_nodup_bonds h.1

/-- A pseudo orbit has no self-intersections iff it has `0` 2-encounters of length zero. -/
theorem noSelfIntersection_iff_onlyTwoEncounters_zero [DecidableEq V] (p : PseudoOrbit D) :
    p.NoSelfIntersection ↔ p.OnlyTwoEncountersOfLengthZero 0 := by
  constructor
  · intro h
    have hnodup_b : p.bonds.Nodup := Multiset.Nodup.of_map Bond.origin (p.map_origin_bonds ▸ h)
    have hcnt : ∀ v, p.vertices.count v ≤ 1 := Multiset.nodup_iff_count_le_one.mp h
    refine ⟨hnodup_b, fun v ↦ (hcnt v).trans (by decide), ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; have := hcnt v; omega
  · rintro ⟨_, hle, hcard⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    rw [noSelfIntersection_def, Multiset.nodup_iff_count_le_one]; intro v
    by_cases hv : v ∈ p.vertices
    · have hne2 := hcard (Multiset.mem_toFinset.mpr hv); have := hle v; omega
    · rw [Multiset.count_eq_zero.mpr hv]; exact zero_le_one

/-- Any pseudo orbit without self-intersections is primitive. -/
theorem NoSelfIntersection.isPrimitive {p : PseudoOrbit D} (h : p.NoSelfIntersection) :
    p.IsPrimitive := by
  classical exact ((noSelfIntersection_iff_onlyTwoEncounters_zero p).mp h).isPrimitive

end SelfIntersections
end PseudoOrbit

/-! ### 2. Walk-Sum Divisibility and Vertex-Passing Lemmas -/

section WalkSumAndPassesLemmas

private lemma list_sum_map_sub {V : Type*} [AddCommGroup V] {D : Digraph V}
    (f g : Bond D → V) (l : List (Bond D)) :
    (l.map fun b ↦ f b - g b).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private lemma list_sum_bond_arc_cast {n : ℕ} [NeZero n] {D : Digraph (ZMod n)} (l : List (Bond D)) :
    ((l.map Bond.arc).sum : ZMod n) = (l.map fun b ↦ (b.term - b.origin : ZMod n)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, Nat.cast_add, ih, Bond.arc_def, ZMod.natCast_zmod_val]; simp

/-- The walk sum of any circuit on `Digraph (ZMod n)` (`n ≠ 0`) is a multiple of `n`. -/
theorem circuit_walkSum_mod_eq_zero {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (c : Circuit D) : ∃ m : ℕ, c.walkSum = m * n := by
  have hcast : (c.walkSum : ZMod n) = 0 := by
    rw [Circuit.walkSum_def, list_sum_bond_arc_cast, list_sum_map_sub Bond.term Bond.origin]
    have h1 : (c.bonds.map Bond.term).sum = c.vertices.sum := by
      rw [c.map_term_bonds]; exact (List.rotate_perm c.vertices 1).sum_eq
    have h2 : (c.bonds.map Bond.origin).sum = c.vertices.sum := by rw [c.map_origin_bonds]
    rw [h1, h2, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff c.walkSum n).mp hcast
  exact ⟨m, by rw [hm, mul_comm]⟩

/-- The walk sum of any periodic orbit on `Digraph (ZMod n)` (`n ≠ 0`) is a multiple of `n`. -/
theorem periodicOrbit_walkSum_mod_eq_zero {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (γ : PeriodicOrbit D) : ∃ m : ℕ, γ.walkSum = m * n := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.walkSum_mk]; exact circuit_walkSum_mod_eq_zero c

/-- The walk sum of any pseudo orbit on `Digraph (ZMod n)` (`n ≠ 0`) is a multiple of `n`. -/
theorem pseudoOrbit_walkSum_mod_eq_zero {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (p : PseudoOrbit D) : ∃ m : ℕ, p.walkSum = m * n := by
  rw [p.walkSum_eq_sum]; rcases p with ⟨s⟩
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons γ s ih =>
    obtain ⟨m₁, hm₁⟩ := periodicOrbit_walkSum_mod_eq_zero γ; obtain ⟨m₂, hm₂⟩ := ih
    exact ⟨m₁ + m₂, by simp only [Multiset.map_cons, Multiset.sum_cons, hm₁, hm₂, Nat.add_mul]⟩

/-- On a loopless `ZMod n` digraph, every circuit has positive walk sum. -/
theorem circuit_walkSum_pos {n : ℕ} {D : Digraph (ZMod n)}
    (hD : D.IsLoopless) (c : Circuit D) : 0 < c.walkSum := by
  rw [Circuit.walkSum_def]
  have hne : c.bonds ≠ [] := fun h ↦
    c.length_pos.ne' (by simpa [c.length_bonds] using congrArg List.length h)
  rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
  rw [hbs, List.map_cons, List.sum_cons]; exact Nat.add_pos_left (Bond.arc_pos hD b) _

/-- On a loopless `ZMod n` digraph, every periodic orbit has positive walk sum. -/
theorem periodicOrbit_walkSum_pos {n : ℕ} {D : Digraph (ZMod n)}
    (hD : D.IsLoopless) (γ : PeriodicOrbit D) : 0 < γ.walkSum := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.walkSum_mk]; exact circuit_walkSum_pos hD c

private noncomputable def circuitPartialSum {n : ℕ} {D : Digraph (ZMod n)} (c : Circuit D) : ℕ → ℕ
  | 0 => (c.vertices[0]'c.length_pos).val
  | i + 1 => circuitPartialSum c i + if h : i < c.length then (c.bondAt ⟨i, h⟩).arc else 0

private lemma circuitPartialSum_mono {n : ℕ} {D : Digraph (ZMod n)} (c : Circuit D)
    {i j : ℕ} (hij : i ≤ j) : circuitPartialSum c i ≤ circuitPartialSum c j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma circuitPartialSum_cast {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (c : Circuit D) (i : ℕ) (hi : i ≤ c.length) :
    (circuitPartialSum c i : ZMod n) = c.vertices[i % c.length]'(Nat.mod_lt _ c.length_pos) := by
  induction i with
  | zero => rw [circuitPartialSum, ZMod.natCast_zmod_val]; congr 1
  | succ i ih =>
    have hil : i < c.length := hi
    change ((circuitPartialSum c i +
      if h : i < c.length then (c.bondAt ⟨i, h⟩).arc else 0 : ℕ) : ZMod n) = _
    split_ifs; rw [Nat.cast_add, ih hil.le]
    have h1 : (c.bondAt ⟨i, hil⟩).origin =
        c.vertices[i % c.length]'(Nat.mod_lt _ c.length_pos) := by
      rw [Circuit.bondAt_origin]; congr 1; exact (Nat.mod_eq_of_lt hil).symm
    rw [← h1, Bond.origin_add_arc]; rfl

private lemma circuitPartialSum_end {n : ℕ} {D : Digraph (ZMod n)} (c : Circuit D) :
    circuitPartialSum c c.length = circuitPartialSum c 0 + c.walkSum := by
  have hsum : ∀ k ≤ c.length,
      circuitPartialSum c k = circuitPartialSum c 0 +
        ∑ i ∈ Finset.range k, if h : i < c.length then (c.bondAt ⟨i, h⟩).arc else 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      change circuitPartialSum c k + _ = _
      rw [ih (Nat.le_of_succ_le hk), Finset.sum_range_succ, Nat.add_assoc]
  rw [hsum c.length le_rfl]; congr 1
  rw [Circuit.walkSum_def, Circuit.bonds_def, List.map_ofFn, List.sum_ofFn]
  let f : ℕ → ℕ := fun i ↦ if h : i < c.length then (c.bondAt ⟨i, h⟩).arc else 0
  have hf : (∑ i : Fin c.length, (Bond.arc ∘ c.bondAt) i) = ∑ i : Fin c.length, f i.1 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
  rw [hf, Fin.sum_univ_eq_sum_range]

private lemma card_filter_mod_mul (m n r : ℕ) (hn : 0 < n) (hr : r < n) :
    ((Finset.range (m * n)).filter fun k ↦ k % n = r).card = m := by
  have himg : (Finset.range (m * n)).filter (fun k ↦ k % n = r) =
      (Finset.range m).image (fun q ↦ q * n + r) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, hmod⟩
      exact ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr hk, by rw [← hmod, Nat.div_add_mod']⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
      calc q * n + r < q * n + n := Nat.add_lt_add_left hr _
        _ = (q + 1) * n := by rw [Nat.succ_mul]
        _ ≤ m * n := Nat.mul_le_mul_right n hq
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel h)), Finset.card_range]

private lemma card_Ico_filter_cast_eq {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (c : Circuit D) (v : ZMod n) (k : ℕ) (hk : k ≤ c.length) :
    ((Finset.Ico (circuitPartialSum c 0) (circuitPartialSum c k)).filter
      fun x : ℕ ↦ (x : ZMod n) = v).card =
      ∑ i ∈ Finset.range k, if hi : i < c.length then
        if (v - (c.bondAt ⟨i, hi⟩).origin).val < (c.bondAt ⟨i, hi⟩).arc then 1 else 0 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkl : k < c.length := hk
    have hsplit : Finset.Ico (circuitPartialSum c 0) (circuitPartialSum c (k + 1)) =
        Finset.Ico (circuitPartialSum c 0) (circuitPartialSum c k) ∪
          Finset.Ico (circuitPartialSum c k) (circuitPartialSum c (k + 1)) := by
      have h0k := circuitPartialSum_mono c (Nat.zero_le k)
      have hkk := circuitPartialSum_mono c (Nat.le_add_right k 1)
      ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint
        ((Finset.Ico (circuitPartialSum c 0) (circuitPartialSum c k)).filter
          fun x : ℕ ↦ (x : ZMod n) = v)
        ((Finset.Ico (circuitPartialSum c k) (circuitPartialSum c (k + 1))).filter
          fun x : ℕ ↦ (x : ZMod n) = v) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
    have hite : (if hi : k < c.length then
        if (v - (c.bondAt ⟨k, hi⟩).origin).val < (c.bondAt ⟨k, hi⟩).arc then 1 else 0 else 0) =
        if (v - (c.bondAt ⟨k, hkl⟩).origin).val < (c.bondAt ⟨k, hkl⟩).arc then 1 else 0 := by
      simp [hkl]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih hkl.le,
      Finset.sum_range_succ, hite]
    congr 1; set b := c.bondAt ⟨k, hkl⟩
    have hsk : (circuitPartialSum c k : ZMod n) = b.origin := by
      rw [circuitPartialSum_cast c k hkl.le]
      change _ = (c.bondAt ⟨k, hkl⟩).origin
      rw [Circuit.bondAt_origin]
      congr 1; exact Nat.mod_eq_of_lt hkl
    have hstep : circuitPartialSum c (k + 1) = circuitPartialSum c k + b.arc := by
      simp [circuitPartialSum, hkl, b]
    let x₀ := circuitPartialSum c k + (v - b.origin).val
    have hx₀_cast : (x₀ : ZMod n) = v := by simp [x₀, hsk]
    split_ifs with hlt
    · rw [Finset.card_eq_one]; refine ⟨x₀, Finset.ext fun x ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxcast⟩
        have hdiff_lt : x - circuitPartialSum c k < n := by
          have := Bond.arc_lt b; rw [hstep] at hx2; omega
        have hval : x - circuitPartialSum c k = (v - b.origin).val := by
          rw [← ZMod.val_natCast_of_lt hdiff_lt, Nat.cast_sub hx1, hsk, hxcast]
        omega
      · rintro rfl
        exact ⟨⟨Nat.le_add_right _ _, by rw [hstep]; exact Nat.add_lt_add_left hlt _⟩, hx₀_cast⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hxcast; simp only [Finset.mem_Ico] at hx
      have hdiff_lt : x - circuitPartialSum c k < n := by
        have := Bond.arc_lt b; rw [hstep] at hx; omega
      have hval : x - circuitPartialSum c k = (v - b.origin).val := by
        rw [← ZMod.val_natCast_of_lt hdiff_lt, Nat.cast_sub hx.1, hsk, hxcast]
      have hlt' : x - circuitPartialSum c k < b.arc := by omega
      rw [hval] at hlt'
      exact hlt hlt'

/-- On a `ZMod n` digraph (`n ≠ 0`), a circuit with walk sum `m * n` passes every vertex
exactly `m` times (generalizing `\label{thm:circuitpassing}`, since any loop bond has arc `0`
and contributes `0` both to `walkSum` and to `passes`). -/
theorem circuit_passes_eq {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (c : Circuit D) {m : ℕ} (hm : c.walkSum = m * n) (v : ZMod n) :
    c.passes v = m := by
  have hn : 0 < n := NeZero.pos n
  have hpass : c.passes v =
      ((Finset.Ico (circuitPartialSum c 0) (circuitPartialSum c c.length)).filter
        fun x : ℕ ↦ (x : ZMod n) = v).card := by
    rw [card_Ico_filter_cast_eq c v c.length le_rfl, Circuit.passes_def, Circuit.bonds_def,
      List.countP_ofFn, Finset.card_filter]
    let g : ℕ → ℕ := fun i ↦ if hi : i < c.length then
      if (v - (c.bondAt ⟨i, hi⟩).origin).val < (c.bondAt ⟨i, hi⟩).arc then 1 else 0 else 0
    have hg : (∑ i : Fin c.length,
        if decide ((v - (c.bondAt i).origin).val < (c.bondAt i).arc) = true then 1 else 0) =
        ∑ i : Fin c.length, g i.1 := Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [g]; simp only [i.2, ↓reduceDIte, decide_eq_true_eq]
    rw [hg, Fin.sum_univ_eq_sum_range]
  rw [hpass, circuitPartialSum_end, hm]
  let r := (v - (circuitPartialSum c 0 : ZMod n)).val
  have hshift :
      ((Finset.Ico (circuitPartialSum c 0) (circuitPartialSum c 0 + m * n)).filter
        fun x : ℕ ↦ (x : ZMod n) = v).card =
      ((Finset.range (m * n)).filter fun k ↦ k % n = r).card := by
    refine Finset.card_bij (fun x _ ↦ x - circuitPartialSum c 0) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      refine ⟨by omega, ?_⟩
      have hdiff : ((x - circuitPartialSum c 0 : ℕ) : ZMod n) =
          v - (circuitPartialSum c 0 : ZMod n) := by rw [Nat.cast_sub hx.1.1, hx.2]
      rw [← ZMod.val_natCast, hdiff]
    · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨circuitPartialSum c 0 + k, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, ?_⟩, by omega⟩
      have hkcast : (k : ZMod n) = v - (circuitPartialSum c 0 : ZMod n) := by
        rw [← ZMod.natCast_zmod_val k, ZMod.val_natCast, hk.2, ZMod.natCast_zmod_val]
      simp [hkcast]
  rw [hshift, card_filter_mod_mul m n r hn (ZMod.val_lt _)]

/-- On a `ZMod n` digraph (`n ≠ 0`), a periodic orbit with walk sum `m * n` passes every vertex
exactly `m` times. -/
theorem periodicOrbit_passes_eq {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (γ : PeriodicOrbit D) {m : ℕ} (hm : γ.walkSum = m * n) (v : ZMod n) :
    γ.passes v = m := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.passes_mk]
  rw [PeriodicOrbit.walkSum_mk] at hm
  exact circuit_passes_eq c hm v

/-- On a `ZMod n` digraph (`n ≠ 0`), a pseudo orbit with walk sum `m * n` passes every vertex
exactly `m` times. -/
theorem pseudoOrbit_passes_eq {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (p : PseudoOrbit D) {m : ℕ} (hm : p.walkSum = m * n) (v : ZMod n) :
    p.passes v = m := by
  have hn : 0 < n := NeZero.pos n
  have hsum_step : ∀ (s : Multiset (PeriodicOrbit D)) (m : ℕ),
      (s.map PeriodicOrbit.walkSum).sum = m * n → (s.map (fun γ ↦ γ.passes v)).sum = m := by
    intro s; induction s using Multiset.induction_on with
    | empty =>
      intro m h; simp only [Multiset.map_zero, Multiset.sum_zero] at h
      have hm0 : m = 0 := by by_contra hne; exact (Nat.mul_pos (Nat.pos_of_ne_zero hne) hn).ne h
      simp [hm0]
    | cons γ s ih =>
      intro m h; obtain ⟨m₁, hm₁⟩ := periodicOrbit_walkSum_mod_eq_zero γ
      obtain ⟨m₂, hm₂⟩ := by
        simpa [PseudoOrbit.walkSum_eq_sum] using
          pseudoOrbit_walkSum_mod_eq_zero (⟨s⟩ : PseudoOrbit D)
      simp only [Multiset.map_cons, Multiset.sum_cons, hm₁, hm₂, ← Nat.add_mul] at h
      have hmeq : m₁ + m₂ = m := Nat.eq_of_mul_eq_mul_right hn h
      simp only [Multiset.map_cons, Multiset.sum_cons,
        periodicOrbit_passes_eq γ hm₁ v, ih m₂ hm₂, hmeq]
  rw [p.passes_eq_sum]; exact hsum_step p.orbits m (p.walkSum_eq_sum ▸ hm)

/-- On a loopless `ZMod n` digraph, every visit of a pseudo orbit to vertex `v` counts as a
pass of `v`, so `p.vertices.count v ≤ p.passes v`. -/
theorem PseudoOrbit.count_vertices_le_passes {n : ℕ} {D : Digraph (ZMod n)}
    (hD : D.IsLoopless) (p : PseudoOrbit D) (v : ZMod n) :
    p.vertices.count v ≤ p.passes v := by
  rw [← p.map_origin_bonds, Multiset.count_map, ← Multiset.countP_eq_card_filter,
    PseudoOrbit.passes_def]
  induction p.bonds using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons]
    by_cases hv : v = b.origin
    · subst hv
      rw [ite_eq_left rfl, ite_eq_left (decide_eq_true (by simpa using Bond.arc_pos hD b))]
      exact Nat.add_le_add_right ih 1
    · rw [ite_eq_right hv, Nat.add_zero]
      exact ih.trans (Nat.le_add_right _ _)

end WalkSumAndPassesLemmas

/-! ### 3. Bonds and Vertex Passing on `Digraph.twoArcCirculant` -/

section TwoArcCirculantBonds

/-- The outgoing bond of step `a₁` at vertex `u` in `Digraph.twoArcCirculant n a₁ a₂`. -/
@[expose] def twoArcBondLeft {n a₁ a₂ : ℕ} (u : ZMod n) :
    Bond (Digraph.twoArcCirculant n a₁ a₂) where
  origin := u
  term := u + (a₁ : ZMod n)
  adj := (Digraph.twoArcCirculant_adj_iff n a₁ a₂ u _).mpr (Or.inl (add_sub_cancel_left u _))

/-- The outgoing bond of step `a₂` at vertex `u` in `Digraph.twoArcCirculant n a₁ a₂`. -/
@[expose] def twoArcBondRight {n a₁ a₂ : ℕ} (u : ZMod n) :
    Bond (Digraph.twoArcCirculant n a₁ a₂) where
  origin := u
  term := u + (a₂ : ZMod n)
  adj := (Digraph.twoArcCirculant_adj_iff n a₁ a₂ u _).mpr (Or.inr (add_sub_cancel_left u _))

@[simp] theorem twoArcBondLeft_origin {n a₁ a₂ : ℕ} (u : ZMod n) :
    (twoArcBondLeft (a₁ := a₁) (a₂ := a₂) u).origin = u := rfl

@[simp] theorem twoArcBondLeft_term {n a₁ a₂ : ℕ} (u : ZMod n) :
    (twoArcBondLeft (a₁ := a₁) (a₂ := a₂) u).term = u + (a₁ : ZMod n) := rfl

@[simp] theorem twoArcBondRight_origin {n a₁ a₂ : ℕ} (u : ZMod n) :
    (twoArcBondRight (a₁ := a₁) (a₂ := a₂) u).origin = u := rfl

@[simp] theorem twoArcBondRight_term {n a₁ a₂ : ℕ} (u : ZMod n) :
    (twoArcBondRight (a₁ := a₁) (a₂ := a₂) u).term = u + (a₂ : ZMod n) := rfl

/-- The arc of `twoArcBondLeft u` equals `a₁` whenever `a₁ < n`. -/
@[simp] theorem twoArcBondLeft_arc {n a₁ a₂ : ℕ} (ha₁ : a₁ < n) (u : ZMod n) :
    (twoArcBondLeft (a₁ := a₁) (a₂ := a₂) u).arc = a₁ := by
  have : NeZero n := ⟨by omega⟩
  rw [Bond.arc_def, twoArcBondLeft_origin, twoArcBondLeft_term, add_sub_cancel_left,
    ZMod.val_natCast_of_lt ha₁]

/-- The arc of `twoArcBondRight u` equals `a₂` whenever `a₂ < n`. -/
@[simp] theorem twoArcBondRight_arc {n a₁ a₂ : ℕ} (ha₂ : a₂ < n) (u : ZMod n) :
    (twoArcBondRight (a₁ := a₁) (a₂ := a₂) u).arc = a₂ := by
  have : NeZero n := ⟨by omega⟩
  rw [Bond.arc_def, twoArcBondRight_origin, twoArcBondRight_term, add_sub_cancel_left,
    ZMod.val_natCast_of_lt ha₂]

/-- Every bond in `Digraph.twoArcCirculant n a₁ a₂` is either `twoArcBondLeft b.origin` or
`twoArcBondRight b.origin`. -/
theorem bond_eq_twoArcBondLeft_or_right {n a₁ a₂ : ℕ}
    (b : Bond (Digraph.twoArcCirculant n a₁ a₂)) :
    b = twoArcBondLeft b.origin ∨ b = twoArcBondRight b.origin := by
  rcases (Digraph.twoArcCirculant_adj_iff n a₁ a₂ b.origin b.term).mp b.adj with h1 | h2
  · left; ext1
    · rfl
    · rw [twoArcBondLeft_term, ← h1, add_sub_cancel]
  · right; ext1
    · rfl
    · rw [twoArcBondRight_term, ← h2, add_sub_cancel]

/-- At each vertex `u`, `twoArcBondLeft u` and `twoArcBondRight u` are distinct whenever
`a₁ < a₂ < n`. -/
theorem twoArcBondLeft_ne_twoArcBondRight {n a₁ a₂ : ℕ} (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < n)
    (u : ZMod n) :
    twoArcBondLeft (a₁ := a₁) (a₂ := a₂) u ≠ twoArcBondRight (a₁ := a₁) (a₂ := a₂) u := by
  intro h
  have h1 := congrArg Bond.arc h
  rw [twoArcBondLeft_arc (ha₁₂.trans ha₂), twoArcBondRight_arc ha₂] at h1
  omega

/-- Every bond in `Digraph.twoArcCirculant n a₁ a₂` has arc `a₁` or `a₂` when `a₁ < n` and
`a₂ < n`. -/
theorem bond_arc_twoArcCirculant {n a₁ a₂ : ℕ} (ha₁ : a₁ < n) (ha₂ : a₂ < n)
    (b : Bond (Digraph.twoArcCirculant n a₁ a₂)) :
    b.arc = a₁ ∨ b.arc = a₂ := by
  rcases bond_eq_twoArcBondLeft_or_right b with h | h
  · left; conv_lhs => rw [h, twoArcBondLeft_arc ha₁]
  · right; conv_lhs => rw [h, twoArcBondRight_arc ha₂]

/-- On `Digraph.twoArcCirculant n 1 (1 + d)` with `1 + d < n`, a bond `b` passes `v` if and only
if `b.origin = v` or `b = twoArcBondRight b.origin` with `1 ≤ (v - b.origin).val ≤ d`. -/
theorem bond_passes_iff_of_arc_one {n d : ℕ} (hd : 1 + d < n)
    (b : Bond (Digraph.twoArcCirculant n 1 (1 + d))) (v : ZMod n) :
    (v - b.origin).val < b.arc ↔
      b.origin = v ∨ (b = twoArcBondRight b.origin ∧ 1 ≤ (v - b.origin).val ∧
        (v - b.origin).val ≤ d) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : 1 < n := by omega
  rcases bond_eq_twoArcBondLeft_or_right b with hb | hb
  · have harc : b.arc = 1 := by conv_lhs => rw [hb, twoArcBondLeft_arc h1]
    rw [harc, Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero]
    constructor
    · intro hv; exact Or.inl hv.symm
    · rintro (hv | ⟨heq, hge, hle⟩)
      · exact hv.symm
      · exfalso
        have ha : b.arc = 1 + d := by conv_lhs => rw [heq, twoArcBondRight_arc hd]
        omega
  · have harc : b.arc = 1 + d := by conv_lhs => rw [hb, twoArcBondRight_arc hd]
    rw [harc]
    constructor
    · intro hlt
      by_cases hv0 : (v - b.origin).val = 0
      · left; exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hv0)).symm
      · right; exact ⟨hb, by omega, by omega⟩
    · rintro (rfl | ⟨_, _, hle⟩)
      · simp
      · omega

/-- On `C_n^+(1, 3)` (`3 < n`), a bond `b` passes `v` if and only if `b` is one of the four
pairwise distinct bonds `(v, v+1)`, `(v, v+3)`, `(v-1, v+2)`, or `(v-2, v+1)`. -/
theorem bond_passes_iff_one_three {n : ℕ} (hn : 3 < n)
    (b : Bond (Digraph.twoArcCirculant n 1 3)) (v : ZMod n) :
    (v - b.origin).val < b.arc ↔
      b = twoArcBondLeft v ∨ b = twoArcBondRight v ∨
        b = twoArcBondRight (v - 1) ∨ b = twoArcBondRight (v - 2) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : 1 < n := by omega
  rcases bond_eq_twoArcBondLeft_or_right b with hb | hb
  · have harc : b.arc = 1 := by conv_lhs => rw [hb, twoArcBondLeft_arc h1]
    rw [harc, Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero]
    constructor
    · intro hv; left; exact hb.trans (congrArg twoArcBondLeft hv.symm)
    · rintro (h | h | h | h)
      · have horig := congrArg Bond.origin h; simpa using horig.symm
      · exfalso
        have ha := congrArg Bond.arc h
        rw [harc, twoArcBondRight_arc hn] at ha; omega
      · exfalso
        have ha := congrArg Bond.arc h
        rw [harc, twoArcBondRight_arc hn] at ha; omega
      · exfalso
        have ha := congrArg Bond.arc h
        rw [harc, twoArcBondRight_arc hn] at ha; omega
  · have harc : b.arc = 3 := by conv_lhs => rw [hb, twoArcBondRight_arc hn]
    rw [harc]
    constructor
    · intro hlt
      have hcases : (v - b.origin).val = 0 ∨ (v - b.origin).val = 1 ∨
          (v - b.origin).val = 2 := by omega
      rcases hcases with h0 | h1v | h2v
      · right; left
        have hv : v = b.origin := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
        exact hb.trans (congrArg twoArcBondRight hv.symm)
      · right; right; left
        have hv : v - b.origin = 1 := by
          rw [← ZMod.natCast_zmod_val (v - b.origin), h1v, Nat.cast_one]
        have horig : b.origin = v - 1 := by rw [← hv]; abel
        exact hb.trans (congrArg twoArcBondRight horig)
      · right; right; right
        have hv : v - b.origin = 2 := by
          rw [← ZMod.natCast_zmod_val (v - b.origin), h2v, Nat.cast_ofNat]
        have horig : b.origin = v - 2 := by rw [← hv]; abel
        exact hb.trans (congrArg twoArcBondRight horig)
    · rintro (h | h | h | h)
      · exfalso
        have ha := congrArg Bond.arc h
        rw [harc, twoArcBondLeft_arc h1] at ha; omega
      · have horig : b.origin = v := congrArg Bond.origin h
        rw [horig, sub_self, ZMod.val_zero]; omega
      · have horig : b.origin = v - 1 := congrArg Bond.origin h
        have hsub : v - b.origin = (1 : ℕ) := by rw [horig]; push_cast; abel
        rw [hsub, ZMod.val_natCast_of_lt h1]; omega
      · have horig : b.origin = v - 2 := congrArg Bond.origin h
        have hsub : v - b.origin = ((2 : ℕ) : ZMod n) := by rw [horig]; push_cast; abel
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]; omega

end TwoArcCirculantBonds

end Papers.arxiv_2107_13051
