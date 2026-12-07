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

public import PaperLib.Combinatorics.Digraph.Circulant
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Data.List.Chain
import Mathlib.Data.List.ChainOfFn

/-!
# Directed Bonds, Circuits, and Periodic Orbits

Core combinatorial objects from Section 2 of Engelthaler, Hellerman, and Hudgins
(`arXiv:2107.13051v2`) built on `Digraph` and `Digraph.twoArcCirculant`:

- `Bond`: directed edges `(origin, term)` of a digraph `D`, bridged to `D.arcSet`, with `Bond.arc`
  on `ZMod n`.
- `Circuit`: nonempty closed walks on `D`, cyclic rotation, `IsPrimitive`, `minimalPeriod`,
  `walkSum`, and vertex-passing count `passes`.
- `PeriodicOrbit`: rotational equivalence classes of circuits, with `length`, `IsPrimitive`,
  `bonds`, `vertices`, `walkSum`, `passes`, and the fiber identity
  `card_primitiveCircuits_eq_length_mul_card_primitivePeriodicOrbits`.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.Bond`, `Papers.arxiv_2107_13051.Bond.equivArcSet`,
  `Papers.arxiv_2107_13051.Bond.arc`
- `Papers.arxiv_2107_13051.Circuit`, `Papers.arxiv_2107_13051.Circuit.IsPrimitive`,
  `Papers.arxiv_2107_13051.Circuit.walkSum`, `Papers.arxiv_2107_13051.Circuit.passes`
- `Papers.arxiv_2107_13051.PeriodicOrbit`,
  `Papers.arxiv_2107_13051.card_primitiveCircuits_eq_length_mul_card_primitivePeriodicOrbits`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 2, lines 141–293, Figure
  `\label{fig:graph1}`): directed bonds, arcs, circuits, periodic orbits, primitivity, walk sums,
  and vertex passing.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

/-! ### 1. Bonds -/

/-- A directed edge (bond) in a digraph `D` from `origin` to `term`. -/
@[ext]
structure Bond {V : Type*} (D : Digraph V) where
  /-- The origin vertex of the bond. -/
  origin : V
  /-- The terminal vertex of the bond. -/
  term : V
  /-- Adjacency witness in `D`. -/
  adj : D.Adj origin term

namespace Bond

/-- Equivalence between `Bond D` and pairs of adjacent vertices in `D`. -/
@[expose] def equivSubtype {V : Type*} (D : Digraph V) :
    Bond D ≃ { p : V × V // D.Adj p.1 p.2 } where
  toFun b := ⟨(b.origin, b.term), b.adj⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivSubtype_apply {V : Type*} (D : Digraph V) (b : Bond D) :
    equivSubtype D b = ⟨(b.origin, b.term), b.adj⟩ := rfl

@[simp] theorem equivSubtype_symm_apply {V : Type*} (D : Digraph V)
    (p : { p : V × V // D.Adj p.1 p.2 }) :
    (equivSubtype D).symm p = ⟨p.1.1, p.1.2, p.2⟩ := rfl

/-- Canonical equivalence between `Bond D` and the arc set subtype `D.arcSet`. -/
@[expose] def equivArcSet {V : Type*} (D : Digraph V) : Bond D ≃ D.arcSet :=
  equivSubtype D

@[simp] theorem equivArcSet_apply {V : Type*} (D : Digraph V) (b : Bond D) :
    equivArcSet D b = ⟨(b.origin, b.term), b.adj⟩ := rfl

@[simp] theorem equivArcSet_symm_apply {V : Type*} (D : Digraph V) (p : D.arcSet) :
    (equivArcSet D).symm p = ⟨p.1.1, p.1.2, p.2⟩ := rfl

/-- Decidable equality on `Bond D` inherited from `V`. -/
instance instDecidableEq {V : Type*} {D : Digraph V} [DecidableEq V] : DecidableEq (Bond D) :=
  (equivSubtype D).decidableEq

/-- Finiteness of `Bond D` on a finite vertex type with decidable adjacency. -/
instance instFintype {V : Type*} {D : Digraph V} [Fintype V] [DecidableRel D.Adj] :
    Fintype (Bond D) := Fintype.ofEquiv _ (equivSubtype D).symm

/-- The arc of a bond on `ZMod n`, defined as `(b.term - b.origin).val`. -/
@[expose] def arc {n : ℕ} {D : Digraph (ZMod n)} (b : Bond D) : ℕ := (b.term - b.origin).val

lemma arc_def {n : ℕ} {D : Digraph (ZMod n)} (b : Bond D) :
    b.arc = (b.term - b.origin).val := rfl

/-- On a `ZMod n` digraph with `n ≠ 0`, every bond arc is strictly less than `n`. -/
theorem arc_lt {n : ℕ} [NeZero n] {D : Digraph (ZMod n)} (b : Bond D) : b.arc < n :=
  ZMod.val_lt (b.term - b.origin)

/-- On a loopless `ZMod n` digraph, every bond arc is positive. -/
theorem arc_pos {n : ℕ} {D : Digraph (ZMod n)}
    (hD : D.IsLoopless) (b : Bond D) : 0 < b.arc := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have heq : b.origin = b.term := (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
  exact hD b.origin (heq ▸ b.adj)

/-- Adding `(b.arc : ZMod n)` to `b.origin` yields `b.term`. -/
@[simp] theorem origin_add_arc {n : ℕ} [NeZero n] {D : Digraph (ZMod n)} (b : Bond D) :
    b.origin + (b.arc : ZMod n) = b.term := by
  rw [arc_def, ZMod.natCast_zmod_val, add_sub_cancel]

end Bond

/-! ### 2. Circuits -/

/-- A nonempty closed walk (circuit) of length at least `1` in a digraph `D`. -/
@[ext]
structure Circuit {V : Type*} (D : Digraph V) where
  /-- The nonempty sequence of vertices along the circuit. -/
  vertices : List V
  /-- Witness that the circuit has at least one vertex (length at least `1`). -/
  nonempty : vertices ≠ []
  /-- Consecutive vertices in `vertices` are adjacent in `D`. -/
  chain : vertices.IsChain D.Adj
  /-- The closing step from the last vertex back to the head is an arc in `D`. -/
  closed : D.Adj (vertices.getLast nonempty) (vertices.head nonempty)

namespace Circuit
section Basic
variable {V : Type*} {D : Digraph V}

/-- The length (number of bonds) of a circuit. -/
@[expose] def length (c : Circuit D) : ℕ := c.vertices.length

lemma length_def (c : Circuit D) : c.length = c.vertices.length := rfl

/-- Every circuit has positive length. -/
theorem length_pos (c : Circuit D) : 0 < c.length := List.length_pos_of_ne_nil c.nonempty

/-- The origin (initial) vertex of a circuit. -/
@[expose] def origin (c : Circuit D) : V := c.vertices.head c.nonempty

lemma origin_def (c : Circuit D) : c.origin = c.vertices.head c.nonempty := rfl

/-- The `i`-th directed bond of a circuit `c`. -/
@[expose] def bondAt (c : Circuit D) (i : Fin c.length) : Bond D where
  origin := c.vertices[i.1]'i.2
  term := c.vertices[(i.1 + 1) % c.length]'(Nat.mod_lt _ c.length_pos)
  adj := by
    by_cases h : i.1 + 1 < c.length
    · simp only [Nat.mod_eq_of_lt h]
      exact (List.isChain_iff_getElem.mp c.chain) i.1 h
    · have hlen := c.length_def
      have hi : i.1 + 1 = c.length := by have := i.2; omega
      have hmod : (i.1 + 1) % c.length = 0 := by rw [hi, Nat.mod_self]
      have hlast : c.vertices[i.1]'i.2 = c.vertices.getLast c.nonempty := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : c.vertices[(i.1 + 1) % c.length]'(Nat.mod_lt _ c.length_pos) =
          c.vertices.head c.nonempty := by simp only [hmod, List.head_eq_getElem]
      rw [hlast, hhead]; exact c.closed

@[simp] theorem bondAt_origin (c : Circuit D) (i : Fin c.length) :
    (c.bondAt i).origin = c.vertices[i.1]'(c.length_def ▸ i.2) := rfl

@[simp] theorem bondAt_term (c : Circuit D) (i : Fin c.length) :
    (c.bondAt i).term = c.vertices[(i.1 + 1) % c.length]'(Nat.mod_lt _ c.length_pos) := rfl

/-- The ordered list of bonds traversed by a circuit. -/
def bonds (c : Circuit D) : List (Bond D) := List.ofFn c.bondAt

lemma bonds_def (c : Circuit D) : c.bonds = List.ofFn c.bondAt := by rfl

@[simp] theorem length_bonds (c : Circuit D) : c.bonds.length = c.length := by
  simp [bonds_def]

@[simp] theorem getElem_bonds (c : Circuit D) (i : ℕ) (hi : i < c.bonds.length) :
    c.bonds[i]'hi = c.bondAt ⟨i, by simpa using hi⟩ := by
  simp [bonds_def]

/-- Mapping `Bond.origin` over `c.bonds` recovers `c.vertices`. -/
@[simp] theorem map_origin_bonds (c : Circuit D) : c.bonds.map Bond.origin = c.vertices := by
  refine List.ext_getElem (by simp [length_def]) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_map, getElem_bonds, bondAt_origin]

/-- Mapping `Bond.term` over `c.bonds` recovers `c.vertices.rotate 1`. -/
@[simp] theorem map_term_bonds (c : Circuit D) :
    c.bonds.map Bond.term = c.vertices.rotate 1 := by
  rw [bonds_def, List.map_ofFn]
  refine List.ext_getElem (by simp [length_def]) fun i hi1 hi2 ↦ ?_
  have h1 : (List.ofFn (Bond.term ∘ c.bondAt))[i]'hi1 =
      (c.bondAt ⟨i, by simpa using hi1⟩).term := by simp [Function.comp_apply]
  rw [h1, bondAt_term]
  simp [List.getElem_rotate, length_def]

/-- Cyclically rotate a circuit by `k` steps. -/
@[expose] def rotate (c : Circuit D) (k : ℕ) : Circuit D :=
  have hinv : (c.vertices.rotate k).IsChain D.Adj ∧
      D.Adj ((c.vertices.rotate k).getLast (List.rotate_eq_nil_iff.not.mpr c.nonempty))
        ((c.vertices.rotate k).head (List.rotate_eq_nil_iff.not.mpr c.nonempty)) := by
    have hpos : 0 < c.vertices.length := c.length_pos
    have hstep : ∀ (j : ℕ) (hj : j < c.vertices.length), D.Adj (c.vertices[j]'hj)
        (c.vertices[(j + 1) % c.vertices.length]'(Nat.mod_lt _ hpos)) := fun j hj ↦ by
      by_cases hj1 : j + 1 < c.vertices.length
      · simpa [Nat.mod_eq_of_lt hj1] using (List.isChain_iff_getElem.mp c.chain) j hj1
      · have hjeq : j = c.vertices.length - 1 := by omega
        have hmod : (j + 1) % c.vertices.length = 0 := by
          rw [hjeq, Nat.sub_add_cancel hpos, Nat.mod_self]
        have h1 : c.vertices[j]'hj = c.vertices.getLast c.nonempty := by
          rw [List.getLast_eq_getElem]; congr 1
        have h2 : c.vertices[(j + 1) % c.vertices.length]'(Nat.mod_lt _ hpos) =
            c.vertices.head c.nonempty := by simp only [hmod, List.head_eq_getElem]
        rw [h1, h2]; exact c.closed
    refine ⟨List.isChain_iff_getElem.mpr fun i hi ↦ ?_, ?_⟩
    · simp only [List.getElem_rotate]
      have hmod : (i + 1 + k) % c.vertices.length =
          ((i + k) % c.vertices.length + 1) % c.vertices.length := by
        rw [Nat.add_right_comm, Nat.mod_add_mod]
      simpa [hmod] using hstep ((i + k) % c.vertices.length) (Nat.mod_lt _ hpos)
    · rw [List.getLast_eq_getElem, List.head_eq_getElem]
      simp only [List.length_rotate, List.getElem_rotate, zero_add]
      have hmod : k % c.vertices.length =
          ((c.vertices.length - 1 + k) % c.vertices.length + 1) % c.vertices.length := by
        rw [Nat.mod_add_mod, Nat.add_right_comm, Nat.sub_add_cancel hpos, Nat.add_mod_left]
      simpa [hmod] using
        hstep ((c.vertices.length - 1 + k) % c.vertices.length) (Nat.mod_lt _ hpos)
  ⟨c.vertices.rotate k, List.rotate_eq_nil_iff.not.mpr c.nonempty, hinv.1, hinv.2⟩

@[simp] theorem vertices_rotate (c : Circuit D) (k : ℕ) :
    (c.rotate k).vertices = c.vertices.rotate k := rfl

@[simp] theorem length_rotate (c : Circuit D) (k : ℕ) : (c.rotate k).length = c.length := by
  simp [length_def]

@[simp] theorem rotate_zero (c : Circuit D) : c.rotate 0 = c := by ext1; simp

@[simp] theorem rotate_rotate (c : Circuit D) (k m : ℕ) :
    (c.rotate k).rotate m = c.rotate (k + m) := by ext1; simp

@[simp] theorem rotate_length (c : Circuit D) : c.rotate c.length = c := by
  ext1; simp [length_def]

@[simp] theorem rotate_mod (c : Circuit D) (k : ℕ) :
    c.rotate (k % c.length) = c.rotate k := by ext1; simp [length_def]

@[simp] theorem bonds_rotate (c : Circuit D) (k : ℕ) : (c.rotate k).bonds = c.bonds.rotate k := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hi : i < c.length := by simpa using hi1
  have h1 : (c.rotate k).bonds[i]'hi1 =
      (c.rotate k).bondAt ⟨i, by rw [length_rotate]; exact hi⟩ := by simp [bonds_def]
  have h2 : (c.bonds.rotate k)[i]'hi2 =
      c.bondAt ⟨(i + k) % c.length, Nat.mod_lt _ c.length_pos⟩ := by
    simp [bonds_def, List.getElem_rotate]
  rw [h1, h2]; ext1
  · simp only [bondAt_origin]; simp only [vertices_rotate, List.getElem_rotate, length_def]
  · simp only [bondAt_term]
    simp only [vertices_rotate, List.getElem_rotate, List.length_rotate, length_def]
    congr 1; rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

/-- Decidable equality on `Circuit D` inherited from `V`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (Circuit D) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.vertices = c₂.vertices) Circuit.ext_iff.symm

/-- Finiteness of circuits of fixed length `l` on a finite digraph. -/
instance instFintypeOfLengthEq [Fintype V] [DecidableRel D.Adj] (l : ℕ) :
    Fintype { c : Circuit D // c.length = l } :=
  let e : { c : Circuit D // c.length = l } ≃
      { f : Fin l → V // ∃ hl : 0 < l,
        (∀ i : Fin (l - 1), D.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) ∧
          D.Adj (f ⟨l - 1, by omega⟩) (f ⟨0, hl⟩) } :=
    { toFun := fun c ↦
        ⟨fun i ↦ c.1.vertices[i.1]'(by rw [← c.1.length_def, c.2]; exact i.2),
          ⟨c.2 ▸ c.1.length_pos, fun i ↦ (List.isChain_iff_getElem.mp c.1.chain) i.1
              (by rw [← c.1.length_def, c.2]; omega), by
            have hlast := c.1.closed
            rw [List.getLast_eq_getElem, List.head_eq_getElem] at hlast
            simpa [← c.1.length_def, c.2] using hlast⟩⟩
      invFun := fun f ↦
        ⟨{ vertices := List.ofFn f.1
           nonempty := fun h ↦ f.2.1.ne' (by simpa using congrArg List.length h)
           chain := by rw [List.isChain_ofFn]; intro i hi; exact f.2.2.1 ⟨i, by omega⟩
           closed := by
             have hl := f.2.1; rw [List.getLast_eq_getElem, List.head_eq_getElem]
             simpa using f.2.2.2 }, by simp [length_def]⟩
      left_inv := fun c ↦ Subtype.ext <| Circuit.ext <|
        List.ext_getElem (by simp [← c.1.length_def, c.2]) fun i _ _ ↦ by simp
      right_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by simp }
  Fintype.ofEquiv _ e.symm

end Basic

section Primitivity
variable {V : Type*} {D : Digraph V}

/-- A circuit is primitive if no nontrivial rotation `0 < d < c.length` equals itself. -/
@[expose] def IsPrimitive (c : Circuit D) : Prop :=
  ∀ d, 0 < d → d < c.length → c.vertices.rotate d ≠ c.vertices

lemma isPrimitive_def (c : Circuit D) :
    c.IsPrimitive = ∀ d, 0 < d → d < c.length → c.vertices.rotate d ≠ c.vertices := rfl

/-- Decidability of `Circuit.IsPrimitive`. -/
instance instDecidableIsPrimitive [DecidableEq V] (c : Circuit D) : Decidable c.IsPrimitive :=
  decidable_of_iff (∀ d : Fin c.length, 0 < d.1 → c.vertices.rotate d.1 ≠ c.vertices)
    ⟨fun h d hd hlt ↦ h ⟨d, hlt⟩ hd, fun h d hd ↦ h d.1 hd d.2⟩

/-- Finiteness of primitive circuits of fixed length `l` on a finite digraph. -/
instance instFintypePrimitiveOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (l : ℕ) :
    Fintype { c : Circuit D // c.length = l ∧ c.IsPrimitive } :=
  Fintype.ofEquiv { c : { c : Circuit D // c.length = l } // c.1.IsPrimitive }
    { toFun := fun c ↦ ⟨c.1.1, c.1.2, c.2⟩
      invFun := fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem exists_rotate_eq_self (c : Circuit D) :
    ∃ d, 0 < d ∧ c.vertices.rotate d = c.vertices := ⟨c.length, c.length_pos, List.rotate_length _⟩

/-- Minimal positive rotational period of a circuit. -/
noncomputable def minimalPeriod (c : Circuit D) : ℕ := by
  classical exact Nat.find (exists_rotate_eq_self c)

/-- The minimal period of a circuit is positive. -/
theorem minimalPeriod_pos (c : Circuit D) : 0 < c.minimalPeriod := by
  classical exact (Nat.find_spec (exists_rotate_eq_self c)).1

/-- Rotating a circuit by its minimal period fixes it. -/
theorem rotate_minimalPeriod (c : Circuit D) : c.vertices.rotate c.minimalPeriod = c.vertices := by
  classical exact (Nat.find_spec (exists_rotate_eq_self c)).2

/-- The minimal period of a circuit is at most its length. -/
theorem minimalPeriod_le_length (c : Circuit D) : c.minimalPeriod ≤ c.length := by
  classical exact Nat.find_min' _ ⟨c.length_pos, List.rotate_length c.vertices⟩

private lemma minimalPeriod_min (c : Circuit D) {k : ℕ} (hk0 : 0 < k)
    (hk : k < c.minimalPeriod) : c.vertices.rotate k ≠ c.vertices := by
  classical exact fun h ↦ Nat.find_min (exists_rotate_eq_self c) hk ⟨hk0, h⟩

private lemma rotate_minimalPeriod_mul (c : Circuit D) (q : ℕ) :
    c.vertices.rotate (c.minimalPeriod * q) = c.vertices := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, c.rotate_minimalPeriod]

/-- Any rotation leaving `c.vertices` fixed must be a multiple of `c.minimalPeriod`. -/
theorem rotate_eq_self_iff (c : Circuit D) (k : ℕ) :
    c.vertices.rotate k = c.vertices ↔ c.minimalPeriod ∣ k := by
  constructor
  · intro hk
    have hmod : c.vertices.rotate (k % c.minimalPeriod) = c.vertices := by
      calc c.vertices.rotate (k % c.minimalPeriod)
          = (c.vertices.rotate (c.minimalPeriod * (k / c.minimalPeriod))).rotate
              (k % c.minimalPeriod) := by rw [c.rotate_minimalPeriod_mul]
        _ = c.vertices.rotate k := by rw [List.rotate_rotate, Nat.div_add_mod]
        _ = c.vertices := hk
    by_contra hndvd
    exact c.minimalPeriod_min (Nat.pos_of_ne_zero fun hz ↦ hndvd (Nat.dvd_of_mod_eq_zero hz))
      (Nat.mod_lt k c.minimalPeriod_pos) hmod
  · rintro ⟨q, rfl⟩; exact c.rotate_minimalPeriod_mul q

/-- The minimal period divides the length of the circuit. -/
theorem minimalPeriod_dvd_length (c : Circuit D) : c.minimalPeriod ∣ c.length :=
  (c.rotate_eq_self_iff c.length).mp (List.rotate_length c.vertices)

/-- A circuit is primitive if and only if its minimal period equals its length. -/
theorem isPrimitive_iff_minimalPeriod_eq (c : Circuit D) :
    c.IsPrimitive ↔ c.minimalPeriod = c.length := by
  refine ⟨fun h ↦ le_antisymm c.minimalPeriod_le_length (le_of_not_gt fun hlt ↦
      h c.minimalPeriod c.minimalPeriod_pos hlt c.rotate_minimalPeriod),
    fun heq d hd hlt hrot ↦ ?_⟩
  have := Nat.le_of_dvd hd ((c.rotate_eq_self_iff d).mp hrot); omega

private lemma flatten_replicate_getElem {α : Type*} (r : ℕ) (l : List α) (hl : 0 < l.length)
    (i : ℕ) (hi : i < (List.replicate r l).flatten.length) :
    ((List.replicate r l).flatten)[i] = l[i % l.length]'(Nat.mod_lt i hl) := by
  induction r generalizing i with
  | zero => simp at hi
  | succ r ih =>
    revert hi; simp only [List.replicate_succ, List.flatten_cons, List.length_append]; intro hi
    by_cases hil : i < l.length
    · rw [List.getElem_append_left hil]
      congr 1
      exact (Nat.mod_eq_of_lt hil).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hil), ih (i - l.length) (by omega)]
      congr 1; conv_rhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hil), Nat.add_mod_right]

private lemma rotate_flatten_replicate {α : Type*} (r : ℕ) (l : List α) :
    ((List.replicate r l).flatten).rotate l.length = (List.replicate r l).flatten := by
  cases r with
  | zero => simp
  | succ r =>
    rw [List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq]
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.append_assoc] at ih ⊢; rw [ih]

/-- A circuit is primitive iff it is not a nontrivial repetition `r ≥ 2` of a shorter circuit. -/
theorem isPrimitive_iff_not_repeat (c : Circuit D) :
    c.IsPrimitive ↔
      ¬ ∃ (u : Circuit D) (r : ℕ), 2 ≤ r ∧ c.vertices = (List.replicate r u.vertices).flatten := by
  constructor
  · rintro hprim ⟨u, r, hr, heq⟩
    have hlt : u.length < c.length := by
      have : c.length = r * u.length := by simp [length_def, heq]
      rw [this]; exact lt_mul_of_one_lt_left u.length_pos (by omega)
    exact hprim u.length u.length_pos hlt (by rw [heq, u.length_def, rotate_flatten_replicate])
  · intro hno; rw [c.isPrimitive_iff_minimalPeriod_eq]; by_contra hne
    have hle := c.minimalPeriod_le_length; have hlt := lt_of_le_of_ne hle hne
    obtain ⟨r, hr⟩ := c.minimalPeriod_dvd_length
    have hpos := c.minimalPeriod_pos; have hclen := c.length_def
    have hr2 : 2 ≤ r := by
      rcases r with _ | _ | r <;> [have := c.length_pos; skip; omega]
      · rw [hr, Nat.mul_zero] at this; omega
      · rw [hr, Nat.mul_one] at hlt; omega
    set p := c.minimalPeriod
    let uVerts := c.vertices.take p
    have huLen : uVerts.length = p := List.length_take_of_le (by omega)
    have huNe : uVerts ≠ [] := List.ne_nil_of_length_pos (huLen.symm ▸ hpos)
    have huClosed : D.Adj (uVerts.getLast huNe) (uVerts.head huNe) := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      have hgetLast : uVerts[uVerts.length - 1]'(Nat.sub_lt (huLen.symm ▸ hpos) Nat.one_pos) =
          c.vertices[p - 1]'(by omega) := by rw [List.getElem_take]; congr 1; rw [huLen]
      have hhead : uVerts[0]'(huLen.symm ▸ hpos) = c.vertices[0]'c.length_pos := List.getElem_take
      have hadj : D.Adj (c.vertices[p - 1]'(by omega)) (c.vertices[p]'(by omega)) := by
        have hch := (List.isChain_iff_getElem.mp c.chain) (p - 1) (by omega)
        have heq : p - 1 + 1 = p := Nat.sub_add_cancel hpos; convert hch using 2; exact heq.symm
      have hwrap : c.vertices[p]'(by omega) = c.vertices[0]'c.length_pos := by
        have hrot0 := (List.ext_getElem_iff.mp c.rotate_minimalPeriod).2 0
          (by rw [List.length_rotate, ← hclen]; exact c.length_pos) (hclen ▸ c.length_pos)
        rw [List.getElem_rotate] at hrot0
        have hp_mod : (0 + p) % c.vertices.length = p := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hidx : c.vertices[(0 + p) % c.vertices.length]'(Nat.mod_lt _ (hclen ▸ c.length_pos)) =
            c.vertices[p]'(by omega) := by congr 1
        rw [hidx] at hrot0
        exact hrot0
      rw [hgetLast, hhead, ← hwrap]; exact hadj
    apply hno; refine ⟨⟨uVerts, huNe, c.chain.take p, huClosed⟩, r, hr2, ?_⟩
    refine List.ext_getElem (by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      rw [huLen, Nat.mul_comm, ← hr, hclen]) fun i hi1 hi2 ↦ ?_
    rw [flatten_replicate_getElem r uVerts (huLen.symm ▸ hpos) i hi2]
    have htake : uVerts[i % uVerts.length]'(Nat.mod_lt i (huLen.symm ▸ hpos)) =
        c.vertices[i % p]'(Nat.lt_trans (Nat.mod_lt i hpos) (by omega)) := by
      rw [List.getElem_take]; congr 1; rw [huLen]
    rw [htake]
    have hstep : ∀ q j : ℕ, (hj : j + p * q < c.vertices.length) →
        c.vertices[j + p * q]'hj =
          c.vertices[j]'(Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj) := by
      intro q; induction q with
      | zero => intro j _; simp
      | succ q ih =>
        intro j hltq
        have hpq : p * q ≤ p * (q + 1) := Nat.mul_le_mul_left p (Nat.le_succ q)
        have h2 : j + p * q < c.vertices.length := by omega
        have hrotj := (List.ext_getElem_iff.mp c.rotate_minimalPeriod).2 (j + p * q)
          (by rw [List.length_rotate]; exact h2) h2
        rw [List.getElem_rotate] at hrotj
        have hmod_id : (j + p * q + p) % c.vertices.length = j + p * (q + 1) := by
          rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.mod_eq_of_lt hltq
        have hidx : c.vertices[(j + p * q + p) % c.vertices.length]'(Nat.mod_lt _
            (hclen ▸ c.length_pos)) = c.vertices[j + p * (q + 1)]'hltq := by congr 1
        rw [hidx] at hrotj
        exact hrotj.trans (ih j h2)
    have hdecomp : i % p + p * (i / p) = i := Nat.mod_add_div i p
    have hi' : i % p + p * (i / p) < c.vertices.length := by rw [hdecomp]; exact hi1
    have heq_idx : c.vertices[i]'hi1 = c.vertices[i % p + p * (i / p)]'hi' := by
      congr 1; exact hdecomp.symm
    rw [heq_idx]; exact hstep (i / p) (i % p) hi'

/-- Rotating a circuit preserves primitivity. -/
@[simp] theorem isPrimitive_rotate_iff (c : Circuit D) (k : ℕ) :
    (c.rotate k).IsPrimitive ↔ c.IsPrimitive := by
  simp only [IsPrimitive, vertices_rotate, length_rotate, List.rotate_rotate]
  refine forall_congr' fun d ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [Nat.add_comm k d, ← List.rotate_rotate]; exact (List.rotate_injective k).ne_iff

end Primitivity

section WalkSumAndPasses
variable {n : ℕ} {D : Digraph (ZMod n)}

/-- The walk sum of a circuit on `Digraph (ZMod n)`, equal to the sum of its bond arcs. -/
def walkSum (c : Circuit D) : ℕ := (c.bonds.map Bond.arc).sum

lemma walkSum_def (c : Circuit D) : c.walkSum = (c.bonds.map Bond.arc).sum := by rfl

/-- Rotating a circuit preserves its walk sum. -/
@[simp] theorem walkSum_rotate (c : Circuit D) (k : ℕ) : (c.rotate k).walkSum = c.walkSum := by
  rw [walkSum_def, walkSum_def, bonds_rotate, List.map_rotate]; exact (List.rotate_perm _ k).sum_eq

/-- The number of times a circuit passes a vertex `v : ZMod n`. -/
def passes (c : Circuit D) (v : ZMod n) : ℕ :=
  c.bonds.countP (fun b ↦ decide ((v - b.origin).val < b.arc))

lemma passes_def (c : Circuit D) (v : ZMod n) :
    c.passes v = c.bonds.countP (fun b ↦ decide ((v - b.origin).val < b.arc)) := by rfl

/-- Rotating a circuit preserves vertex-passing counts. -/
@[simp] theorem passes_rotate (c : Circuit D) (k : ℕ) (v : ZMod n) :
    (c.rotate k).passes v = c.passes v := by
  rw [passes_def, passes_def, bonds_rotate]; exact (List.rotate_perm _ k).countP_eq _

end WalkSumAndPasses
end Circuit

/-! ### 3. Periodic Orbits -/

/-- Equivalence relation on circuits given by cyclic rotation of vertex lists. -/
@[expose] def circuitSetoid {V : Type*} (D : Digraph V) : Setoid (Circuit D) where
  r c₁ c₂ := c₁.vertices.IsRotated c₂.vertices
  iseqv := ⟨fun c ↦ List.IsRotated.refl c.vertices, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] theorem circuitSetoid_r_iff {V : Type*} {D : Digraph V} (c₁ c₂ : Circuit D) :
    (circuitSetoid D).r c₁ c₂ ↔ c₁.vertices.IsRotated c₂.vertices := Iff.rfl

/-- Decidable equivalence under `circuitSetoid` when vertex equality is decidable. -/
instance instDecidableRelCircuitSetoid {V : Type*} {D : Digraph V} [DecidableEq V] :
    DecidableRel (circuitSetoid D).r :=
  fun c₁ c₂ ↦ List.isRotatedDecidable c₁.vertices c₂.vertices

/-- A periodic orbit in a digraph `D`, defined as a rotational equivalence class of circuits. -/
@[expose] def PeriodicOrbit {V : Type*} (D : Digraph V) : Type _ := Quotient (circuitSetoid D)

namespace PeriodicOrbit
section Basic
variable {V : Type*} {D : Digraph V}

/-- The periodic orbit generated by a circuit `c`. -/
@[expose] def mk (c : Circuit D) : PeriodicOrbit D := Quotient.mk (circuitSetoid D) c

lemma mk_def (c : Circuit D) : mk c = Quotient.mk (circuitSetoid D) c := rfl

/-- Induction principle for `PeriodicOrbit`. -/
theorem ind {motive : PeriodicOrbit D → Prop} (h : ∀ c : Circuit D, motive (mk c))
    (γ : PeriodicOrbit D) : motive γ :=
  Quotient.inductionOn γ h

/-- Two circuits represent the same periodic orbit iff their vertex lists are cyclic rotations. -/
@[simp] theorem mk_eq_mk {c₁ c₂ : Circuit D} :
    mk c₁ = mk c₂ ↔ c₁.vertices.IsRotated c₂.vertices := Quotient.eq (r := circuitSetoid D)

/-- Rotating a circuit does not change its periodic orbit. -/
@[simp] theorem mk_rotate (c : Circuit D) (k : ℕ) : mk (c.rotate k) = mk c :=
  mk_eq_mk.mpr (List.IsRotated.forall c.vertices k)

/-- Decidable equality on `PeriodicOrbit D`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (PeriodicOrbit D) :=
  fun γ₁ γ₂ ↦ Quotient.recOnSubsingleton₂' γ₁ γ₂ fun _ _ ↦ decidable_of_iff' _ Quotient.eq''

/-- The length (number of bonds) of a periodic orbit. -/
@[expose] def length (γ : PeriodicOrbit D) : ℕ :=
  Quotient.liftOn γ Circuit.length fun _ _ h ↦ h.perm.length_eq

@[simp] theorem length_mk (c : Circuit D) : (mk c).length = c.length := rfl

/-- Every periodic orbit has positive length. -/
theorem length_pos (γ : PeriodicOrbit D) : 0 < γ.length :=
  Quotient.inductionOn γ Circuit.length_pos

/-- A periodic orbit is primitive if any representative circuit is primitive. -/
@[expose] def IsPrimitive (γ : PeriodicOrbit D) : Prop :=
  Quotient.liftOn γ Circuit.IsPrimitive fun c₁ c₂ ⟨k, hk⟩ ↦ propext <| by
    have hc : c₂ = c₁.rotate k := Circuit.ext hk.symm; rw [hc, Circuit.isPrimitive_rotate_iff]

@[simp] theorem isPrimitive_mk (c : Circuit D) : (mk c).IsPrimitive ↔ c.IsPrimitive := Iff.rfl

/-- Decidability of `PeriodicOrbit.IsPrimitive`. -/
instance instDecidableIsPrimitive [DecidableEq V] (γ : PeriodicOrbit D) : Decidable γ.IsPrimitive :=
  Quotient.recOnSubsingleton γ fun c ↦ inferInstanceAs (Decidable c.IsPrimitive)

/-- The multiset of bonds appearing in a periodic orbit. -/
def bonds (γ : PeriodicOrbit D) : Multiset (Bond D) :=
  Quotient.liftOn γ (fun c ↦ (c.bonds : Multiset (Bond D))) fun c₁ c₂ ⟨k, hk⟩ ↦
    Multiset.coe_eq_coe.mpr <| by
      have hc : c₂ = c₁.rotate k := Circuit.ext hk.symm
      rw [hc, Circuit.bonds_rotate]; exact (List.rotate_perm c₁.bonds k).symm

@[simp] theorem bonds_mk (c : Circuit D) : (mk c).bonds = (c.bonds : Multiset (Bond D)) := by rfl

/-- The multiset of vertices visited by a periodic orbit. -/
def vertices (γ : PeriodicOrbit D) : Multiset V :=
  Quotient.liftOn γ (fun c ↦ (c.vertices : Multiset V)) fun _ _ h ↦ Multiset.coe_eq_coe.mpr h.perm

@[simp] theorem vertices_mk (c : Circuit D) :
    (mk c).vertices = (c.vertices : Multiset V) := by rfl

/-- Mapping `Bond.origin` over `γ.bonds` yields `γ.vertices`. -/
@[simp] theorem map_origin_bonds (γ : PeriodicOrbit D) : γ.bonds.map Bond.origin = γ.vertices := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [bonds_mk, vertices_mk, Multiset.map_coe, c.map_origin_bonds]

/-- Mapping `Bond.term` over `γ.bonds` yields `γ.vertices`. -/
@[simp] theorem map_term_bonds (γ : PeriodicOrbit D) : γ.bonds.map Bond.term = γ.vertices := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [bonds_mk, vertices_mk, Multiset.map_coe, c.map_term_bonds]
  exact Multiset.coe_eq_coe.mpr (List.rotate_perm c.vertices 1)

/-- The number of bonds in a periodic orbit equals its length. -/
@[simp] theorem card_bonds (γ : PeriodicOrbit D) : γ.bonds.card = γ.length := by
  induction γ using PeriodicOrbit.ind with | h c => simp

/-- The number of vertices (with multiplicity) in a periodic orbit equals its length. -/
@[simp] theorem card_vertices (γ : PeriodicOrbit D) : γ.vertices.card = γ.length := by
  induction γ using PeriodicOrbit.ind with | h c => simp [Circuit.length_def]

/-- Every periodic orbit has a nonempty bond multiset. -/
theorem bonds_ne_zero (γ : PeriodicOrbit D) : γ.bonds ≠ 0 := fun h ↦
  γ.length_pos.ne' (by simpa [γ.card_bonds] using congrArg Multiset.card h)

/-- Finiteness of periodic orbits of fixed length `l` on a finite digraph. -/
instance instFintypeOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (l : ℕ) :
    Fintype { γ : PeriodicOrbit D // γ.length = l } :=
  Fintype.subtype (Finset.univ.image (fun c : { c : Circuit D // c.length = l } ↦ mk c.1))
    fun γ ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
      induction γ using PeriodicOrbit.ind with | h c =>
      exact ⟨fun ⟨_, hc', hmk⟩ ↦ hmk ▸ hc', fun hlen ↦ ⟨c, hlen, rfl⟩⟩

/-- Finiteness of primitive periodic orbits of fixed length `l` on a finite digraph. -/
instance instFintypePrimitiveOfLengthEq [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (l : ℕ) :
    Fintype { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive } :=
  Fintype.ofEquiv { γ : { γ : PeriodicOrbit D // γ.length = l } // γ.1.IsPrimitive }
    { toFun := fun γ ↦ ⟨γ.1.1, γ.1.2, γ.2⟩
      invFun := fun γ ↦ ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Finiteness of periodic orbits of length at most `l` on a finite digraph. -/
instance instFintypeOfLengthLe [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (l : ℕ) :
    Fintype { γ : PeriodicOrbit D // γ.length ≤ l } :=
  let e : { γ : PeriodicOrbit D // γ.length ≤ l } ≃
      Σ k : Fin (l + 1), { γ : PeriodicOrbit D // γ.length = k.1 } :=
    { toFun := fun γ ↦ ⟨⟨γ.1.length, Nat.lt_succ_of_le γ.2⟩, ⟨γ.1, rfl⟩⟩
      invFun := fun q ↦ ⟨q.2.1, q.2.2.symm ▸ Nat.le_of_lt_succ q.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨γ, hlen⟩⟩ ↦
        have h : ∀ {a b : ℕ} (hab : a = b) (γ : PeriodicOrbit D) (ha : γ.length = a)
            (hb : γ.length = b), HEq (⟨γ, ha⟩ : { x : PeriodicOrbit D // x.length = a })
              (⟨γ, hb⟩ : { x : PeriodicOrbit D // x.length = b }) := fun hab _ _ _ ↦ by
          subst hab; rfl
        Sigma.ext (Fin.ext hlen) (h hlen γ rfl hlen) }
  Fintype.ofEquiv _ e.symm

end Basic

section WalkSumAndPasses
variable {n : ℕ} {D : Digraph (ZMod n)}

/-- The walk sum of a periodic orbit on `Digraph (ZMod n)`. -/
def walkSum (γ : PeriodicOrbit D) : ℕ := (γ.bonds.map Bond.arc).sum

lemma walkSum_def (γ : PeriodicOrbit D) : γ.walkSum = (γ.bonds.map Bond.arc).sum := by rfl

@[simp] theorem walkSum_mk (c : Circuit D) : (mk c).walkSum = c.walkSum := by
  simp [walkSum_def, Circuit.walkSum_def]

/-- The number of times a periodic orbit passes vertex `v : ZMod n`. -/
def passes (γ : PeriodicOrbit D) (v : ZMod n) : ℕ :=
  γ.bonds.countP (fun b ↦ decide ((v - b.origin).val < b.arc))

lemma passes_def (γ : PeriodicOrbit D) (v : ZMod n) :
    γ.passes v = γ.bonds.countP (fun b ↦ decide ((v - b.origin).val < b.arc)) := by rfl

@[simp] theorem passes_mk (c : Circuit D) (v : ZMod n) : (mk c).passes v = c.passes v := by
  simp [passes_def, Circuit.passes_def]

end WalkSumAndPasses
end PeriodicOrbit

/-- For `l > 0`, the number of primitive circuits of length `l` equals `l` times the number of
primitive periodic orbits of length `l`. -/
theorem card_primitiveCircuits_eq_length_mul_card_primitivePeriodicOrbits
    {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {l : ℕ} (hl : 0 < l) :
    Fintype.card { c : Circuit D // c.length = l ∧ c.IsPrimitive } =
      l * Fintype.card { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive } := by
  classical
  let proj : { c : Circuit D // c.length = l ∧ c.IsPrimitive } →
      { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive } := fun c ↦ ⟨PeriodicOrbit.mk c.1, c.2⟩
  have hfiber : ∀ γ : { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive },
      Fintype.card { c : { c : Circuit D // c.length = l ∧ c.IsPrimitive } // proj c = γ } = l := by
    intro γ
    obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep γ.1
    have hc₀' : PeriodicOrbit.mk c₀ = γ.1 := hc₀
    have hc₀len : c₀.length = l := by rw [← PeriodicOrbit.length_mk c₀, hc₀']; exact γ.2.1
    have hc₀prim : c₀.IsPrimitive := by rw [← PeriodicOrbit.isPrimitive_mk c₀, hc₀']; exact γ.2.2
    let f : Fin l → { c : { c : Circuit D // c.length = l ∧ c.IsPrimitive } // proj c = γ } :=
      fun k ↦ ⟨⟨c₀.rotate k.1, ⟨by simp [hc₀len], (c₀.isPrimitive_rotate_iff k.1).mpr hc₀prim⟩⟩,
        Subtype.ext (by dsimp only [proj]; rw [PeriodicOrbit.mk_rotate, hc₀'])⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro i j hij
        have hv : c₀.vertices.rotate i.1 = c₀.vertices.rotate j.1 :=
          congrArg (fun x ↦ x.1.1.vertices) hij
        rcases le_total i.1 j.1 with hle | hle
        · have hrot_eq : (c₀.vertices.rotate (j.1 - i.1)).rotate i.1 = c₀.vertices.rotate i.1 := by
            rw [List.rotate_rotate, Nat.sub_add_cancel hle, hv]
          have hrot : c₀.vertices.rotate (j.1 - i.1) = c₀.vertices :=
            List.rotate_injective i.1 hrot_eq
          by_contra hne; exact hc₀prim (j.1 - i.1) (by omega) (by rw [hc₀len]; omega) hrot
        · have hrot_eq : (c₀.vertices.rotate (i.1 - j.1)).rotate j.1 = c₀.vertices.rotate j.1 := by
            rw [List.rotate_rotate, Nat.sub_add_cancel hle, ← hv]
          have hrot : c₀.vertices.rotate (i.1 - j.1) = c₀.vertices :=
            List.rotate_injective j.1 hrot_eq
          by_contra hne; exact hc₀prim (i.1 - j.1) (by omega) (by rw [hc₀len]; omega) hrot
      · rintro ⟨⟨c, hc⟩, hproj⟩
        have hmk_eq : PeriodicOrbit.mk c₀ = PeriodicOrbit.mk c := by
          rw [hc₀']; exact (congrArg Subtype.val hproj).symm
        have hrot : c₀.vertices.IsRotated c.vertices := PeriodicOrbit.mk_eq_mk.mp hmk_eq
        obtain ⟨k, hk_le, hk_eq⟩ := List.isRotated_iff_mod.mp hrot
        rw [← c₀.length_def, hc₀len] at hk_le
        by_cases hk_lt : k < l
        · exact ⟨⟨k, hk_lt⟩, Subtype.ext (Subtype.ext (Circuit.ext hk_eq))⟩
        · refine ⟨⟨0, hl⟩, Subtype.ext (Subtype.ext (Circuit.ext ?_))⟩
          have hkl : k = l := by omega
          change (c₀.rotate 0).vertices = c.vertices
          rw [Circuit.vertices_rotate, List.rotate_zero, ← hk_eq, hkl, ← hc₀len,
            c₀.length_def, List.rotate_length]
    simpa [Fintype.card_fin] using (Fintype.card_of_bijective hbij).symm
  calc Fintype.card { c : Circuit D // c.length = l ∧ c.IsPrimitive }
      = Fintype.card (Σ γ : { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive },
          { c : { c : Circuit D // c.length = l ∧ c.IsPrimitive } // proj c = γ }) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm
    _ = ∑ γ : { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive },
          Fintype.card { c : { c : Circuit D // c.length = l ∧ c.IsPrimitive } // proj c = γ } :=
        Fintype.card_sigma
    _ = l * Fintype.card { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive } := by
        simp [hfiber, mul_comm]

/-- A circuit with nodup bond list is primitive. -/
theorem circuit_isPrimitive_of_nodup_bonds {V : Type*} {D : Digraph V}
    {c : Circuit D} (h : c.bonds.Nodup) : c.IsPrimitive := by
  intro d hd hlt hrot; have hlen := c.length_def
  have hb0 : c.bondAt ⟨0, c.length_pos⟩ = c.bondAt ⟨d, hlt⟩ := by
    ext1
    · have h0q := congrArg (fun l : List V ↦ l[0]?) hrot
      rw [List.getElem?_eq_getElem (by rw [List.length_rotate, ← hlen]; exact c.length_pos),
        List.getElem?_eq_getElem c.length_pos, Option.some.injEq, List.getElem_rotate] at h0q
      have hmod0 : (0 + d) % c.vertices.length = d := by
        rw [zero_add, Nat.mod_eq_of_lt]; omega
      simp only [hmod0] at h0q; exact h0q.symm
    · have h1_lt : 1 % c.length < c.vertices.length := hlen ▸ Nat.mod_lt 1 c.length_pos
      have h1q := congrArg (fun l : List V ↦ l[1 % c.length]?) hrot
      rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; exact h1_lt),
        List.getElem?_eq_getElem h1_lt, Option.some.injEq, List.getElem_rotate] at h1q
      have hmod1 : (1 % c.length + d) % c.vertices.length = (d + 1) % c.length := by
        rw [← hlen, Nat.add_comm, Nat.add_mod_mod]
      simp only [hmod1] at h1q; exact h1q.symm
  have hidx : c.bonds[0]'(by simp [c.length_pos]) = c.bonds[d]'(by simp [hlt]) := by
    simpa [Circuit.bonds_def] using hb0
  have hid : (0 : ℕ) = d := h.getElem_inj_iff.mp hidx
  omega

/-- A periodic orbit with nodup bond multiset is primitive. -/
theorem periodicOrbit_isPrimitive_of_nodup_bonds {V : Type*} {D : Digraph V}
    {γ : PeriodicOrbit D} (h : γ.bonds.Nodup) : γ.IsPrimitive := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.bonds_mk, Multiset.coe_nodup] at h
  exact circuit_isPrimitive_of_nodup_bonds h

end Papers.arxiv_2107_13051
