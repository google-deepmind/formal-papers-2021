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

public import Papers.arxiv_2107_13051.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting Primitive Periodic Orbits on Directed Circulant Graphs

Formalizes Section 3 and Appendix A of Engelthaler, Hellerman, and Hudgins (`arXiv:2107.13051v2`):

- Adjacency-matrix power trace identity (`trace_adjMatrix_pow_eq_sum_primitivePeriodicOrbits`)
  expressing $\mathrm{Tr}(A^l)$ on any finite digraph as
  $\sum_{\omega \mid l} \omega \, PO(\omega)$.
- Primitivity of every circuit and periodic orbit of walk sum $n$ on `Digraph (ZMod n)`
  (`circuit_isPrimitive_of_walkSum_eq` and `periodicOrbit_isPrimitive_of_walkSum_eq`).
- Fixed-origin circuit enumeration by walk sum on `Digraph.twoArcCirculant n a₁ (a₁ + d)`
  (`card_circuits_origin_walkSum_twoArcCirculant`).
- General Möbius inversion formula for primitive periodic orbits of arbitrary positive length $l$
  on `Digraph.twoArcCirculant n a₁ (a₁ + d)` (`card_primitivePeriodicOrbits_twoArcCirculant`).
- Closed-form primitive periodic orbit counts for $C_n^+(1, 2)$
  (`card_primitivePeriodicOrbits_firstFamily`) and $C_n^+(1, 3)$
  (`card_primitivePeriodicOrbits_secondFamily_walkSum_three_mul`,
  `card_primitivePeriodicOrbits_secondFamily_walkSum_eq`, and
  `card_primitivePeriodicOrbits_secondFamily`), plus Appendix A verification witnesses.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.trace_adjMatrix_pow_eq_sum_primitivePeriodicOrbits`
- `Papers.arxiv_2107_13051.circuit_isPrimitive_of_walkSum_eq`,
  `Papers.arxiv_2107_13051.periodicOrbit_isPrimitive_of_walkSum_eq`
- `Papers.arxiv_2107_13051.card_circuits_origin_walkSum_twoArcCirculant`
- `Papers.arxiv_2107_13051.card_primitivePeriodicOrbits_twoArcCirculant`
- `Papers.arxiv_2107_13051.card_primitivePeriodicOrbits_firstFamily`,
  `Papers.arxiv_2107_13051.card_primitivePeriodicOrbits_firstFamily_eq_zero_of_two_mul_lt`
- `Papers.arxiv_2107_13051.card_primitivePeriodicOrbits_secondFamily_walkSum_three_mul`,
  `Papers.arxiv_2107_13051.card_primitivePeriodicOrbits_secondFamily_walkSum_eq`,
  `Papers.arxiv_2107_13051.card_primitivePeriodicOrbits_secondFamily`
- `Papers.arxiv_2107_13051.appendixA_primitivePeriodicOrbit_counts`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 3 & Appendix A):
  - Trace-power identity (lines 352–354): `trace_adjMatrix_pow_eq_sum_primitivePeriodicOrbits`.
  - `\label{thm:numPOfirstfamily}` (lines 364–421): `card_primitivePeriodicOrbits_firstFamily`.
  - `\label{thm:numprimPOfirstfamily}` (lines 391–400): `circuit_isPrimitive_of_walkSum_eq`,
    `periodicOrbit_isPrimitive_of_walkSum_eq`.
  - `\label{thm:numPOsecondfamily}` (lines 429–537): `card_primitivePeriodicOrbits_secondFamily`.
  - `\label{thm:numprimPOsecondfamily}` (lines 506–513):
    `card_primitivePeriodicOrbits_secondFamily_walkSum_three_mul`.
  - `\label{thm:generalPO}` (lines 553–625): `card_primitivePeriodicOrbits_twoArcCirculant`.
  - Appendix A tables and disconnected $C_6^+(2, 4)$ footnote (lines 1258–1404):
    `appendixA_primitivePeriodicOrbit_counts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

/-- Finiteness of circuits of fixed length, origin, and walk sum on a finite `ZMod n` digraph. -/
instance Circuit.instFintypeOriginWalkSumOfLengthEq {n : ℕ} [NeZero n]
    {D : Digraph (ZMod n)} [DecidableRel D.Adj] (l : ℕ) (v : ZMod n) (w : ℕ) :
    Fintype { c : Circuit D // c.length = l ∧ c.origin = v ∧ c.walkSum = w } :=
  Fintype.ofEquiv
    { c : { c : Circuit D // c.length = l } // c.1.origin = v ∧ c.1.walkSum = w }
    { toFun := fun c ↦ ⟨c.1.1, c.1.2, c.2.1, c.2.2⟩,
      invFun := fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2.1, c.2.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Finiteness of primitive periodic orbits of fixed length and walk sum on a finite `ZMod n`
digraph. -/
instance PeriodicOrbit.instFintypePrimitiveWalkSumOfLengthEq {n : ℕ} [NeZero n]
    {D : Digraph (ZMod n)} [DecidableRel D.Adj] (l w : ℕ) :
    Fintype { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive ∧ γ.walkSum = w } :=
  Fintype.ofEquiv
    { γ : { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive } // γ.1.walkSum = w }
    { toFun := fun γ ↦ ⟨γ.1.1, γ.1.2.1, γ.1.2.2, γ.2⟩,
      invFun := fun γ ↦ ⟨⟨γ.1, γ.2.1, γ.2.2.1⟩, γ.2.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-! ### 1. Circuit Repetition and Prefix Extraction -/

section CircuitRepetition

private lemma mod_step_adj {V : Type*} {D : Digraph V} (u : Circuit D) (a : ℕ) :
    D.Adj (u.vertices[a % u.length]'(by rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos))
      (u.vertices[(a + 1) % u.length]'(by
        rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos)) := by
  have hb := (u.bondAt ⟨a % u.length, Nat.mod_lt _ u.length_pos⟩).adj
  rw [Circuit.bondAt_origin, Circuit.bondAt_term] at hb
  have h1 : u.vertices[(a % u.length + 1) % u.length]'(Nat.mod_lt _ u.length_pos) =
      u.vertices[(a + 1) % u.length]'(by
        rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos) := by
    congr 1; exact Nat.mod_add_mod a u.length 1
  rwa [h1] at hb

private def repeatCircuit {V : Type*} {D : Digraph V} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) : Circuit D where
  vertices := List.ofFn fun i : Fin (r * u.length) ↦
    u.vertices[i.1 % u.length]'(by rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos)
  nonempty := fun h ↦
    (Nat.mul_pos hr u.length_pos).ne' (by simpa using congrArg List.length h)
  chain := List.isChain_ofFn.mpr fun i _ ↦ mod_step_adj u i
  closed := by
    have hpos : 0 < r * u.length := Nat.mul_pos hr u.length_pos
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hmod : (r * u.length - 1 + 1) % u.length = 0 % u.length := by
      rw [Nat.sub_add_cancel hpos, Nat.mul_mod_left, Nat.zero_mod]
    have hb := mod_step_adj u (r * u.length - 1)
    have h1 : u.vertices[(r * u.length - 1 + 1) % u.length]'(by
        rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos) =
        u.vertices[0 % u.length]'(by rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos) := by
      congr 1
    rwa [h1] at hb

private lemma repeatCircuit_vertices {V : Type*} {D : Digraph V} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) : (repeatCircuit r hr u).vertices =
      List.ofFn fun i : Fin (r * u.length) ↦
        u.vertices[i.1 % u.length]'(by rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos) := rfl

private lemma repeatCircuit_length {V : Type*} {D : Digraph V} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) : (repeatCircuit r hr u).length = r * u.length := by
  simp [repeatCircuit, Circuit.length_def]

private lemma repeatCircuit_origin {V : Type*} {D : Digraph V} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) : (repeatCircuit r hr u).origin = u.origin := by
  rw [Circuit.origin_def, Circuit.origin_def, List.head_eq_getElem, List.head_eq_getElem]
  simp [repeatCircuit_vertices]

private lemma repeatCircuit_bondAt {V : Type*} {D : Digraph V} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) (i : Fin (repeatCircuit r hr u).length) :
    (repeatCircuit r hr u).bondAt i = u.bondAt ⟨i.1 % u.length, Nat.mod_lt _ u.length_pos⟩ := by
  ext1
  · rw [Circuit.bondAt_origin, Circuit.bondAt_origin]
    simp only [repeatCircuit_vertices, List.getElem_ofFn]
  · rw [Circuit.bondAt_term, Circuit.bondAt_term]
    have hdvd : u.length ∣ (repeatCircuit r hr u).length :=
      (repeatCircuit_length r hr u).symm ▸ dvd_mul_left u.length r
    simp only [repeatCircuit_vertices, List.getElem_ofFn]
    congr 1
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]

private lemma repeatCircuit_rotate_eq_self_iff {V : Type*} {D : Digraph V} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) (k : ℕ) :
    (repeatCircuit r hr u).vertices.rotate k = (repeatCircuit r hr u).vertices ↔
      u.vertices.rotate k = u.vertices := by
  have hdvd : u.length ∣ r * u.length := dvd_mul_left _ _
  constructor
  · intro hrot
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    have hj_lt : j < r * u.length := by
      rw [u.length_def]; exact lt_of_lt_of_le hj2 (Nat.le_mul_of_pos_left _ hr)
    have h := (List.ext_getElem_iff.mp hrot).2 j
      (by simp [repeatCircuit_vertices, hj_lt])
      (by simp [repeatCircuit_vertices, hj_lt])
    simp only [repeatCircuit_vertices, List.getElem_rotate, List.length_ofFn,
      List.getElem_ofFn, Nat.mod_mod_of_dvd _ hdvd] at h
    have hj_mod : j % u.length = j := Nat.mod_eq_of_lt (by rw [u.length_def]; exact hj2)
    have h1 : u.vertices[(j + k) % u.length]'(by
        rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos) = (u.vertices.rotate k)[j]'hj1 := by
      rw [List.getElem_rotate]; congr 1
    have h2 : u.vertices[j % u.length]'(by
        rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos) = u.vertices[j]'hj2 := by
      congr 1
    rwa [h1, h2] at h
  · intro hrot
    refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
    have hi_mod : i % u.vertices.length < u.vertices.length :=
      Nat.mod_lt _ (List.length_pos_of_ne_nil u.nonempty)
    have h := (List.ext_getElem_iff.mp hrot).2 (i % u.vertices.length)
      (by rw [List.length_rotate]; exact hi_mod) hi_mod
    simp only [List.getElem_rotate, Nat.mod_add_mod] at h
    simp only [repeatCircuit_vertices, List.getElem_rotate, List.length_ofFn,
      List.getElem_ofFn, Nat.mod_mod_of_dvd _ hdvd]
    have h1 : u.vertices[(i + k) % u.length]'(by
        rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos) =
        u.vertices[(i + k) % u.vertices.length]'(Nat.mod_lt _
          (List.length_pos_of_ne_nil u.nonempty)) := by congr 1
    have h2 : u.vertices[i % u.length]'(by
        rw [← u.length_def]; exact Nat.mod_lt _ u.length_pos) =
        u.vertices[i % u.vertices.length]'hi_mod := by congr 1
    rw [h1, h2]; exact h

private lemma repeatCircuit_minimalPeriod {V : Type*} {D : Digraph V} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) : (repeatCircuit r hr u).minimalPeriod = u.minimalPeriod :=
  Nat.dvd_antisymm
    (((repeatCircuit r hr u).rotate_eq_self_iff _).mp
      ((repeatCircuit_rotate_eq_self_iff r hr u _).mpr u.rotate_minimalPeriod))
    ((u.rotate_eq_self_iff _).mp
      ((repeatCircuit_rotate_eq_self_iff r hr u _).mp (repeatCircuit r hr u).rotate_minimalPeriod))

private lemma circuit_walkSum_eq_sum_fin {n : ℕ} {D : Digraph (ZMod n)} (c : Circuit D) :
    c.walkSum = ∑ i : Fin c.length, (c.bondAt i).arc := by
  rw [Circuit.walkSum_def, Circuit.bonds_def, List.map_ofFn, List.sum_ofFn]; rfl

private lemma repeatCircuit_walkSum {n : ℕ} {D : Digraph (ZMod n)} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) : (repeatCircuit r hr u).walkSum = r * u.walkSum := by
  rw [circuit_walkSum_eq_sum_fin, circuit_walkSum_eq_sum_fin]
  let e : Fin r × Fin u.length ≃ Fin (repeatCircuit r hr u).length :=
    finProdFinEquiv.trans (finCongr (repeatCircuit_length r hr u).symm)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (q : Fin r) (j : Fin u.length),
      ((repeatCircuit r hr u).bondAt (e (q, j))).arc = (u.bondAt j).arc := fun q j ↦ by
    rw [repeatCircuit_bondAt]; congr 2; ext
    change (j.1 + u.length * q.1) % u.length = j.1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  simp [hterm]

private def takeCircuit {V : Type*} {D : Digraph V} (c : Circuit D) (k : ℕ)
    (hk0 : 0 < k) (hkle : k ≤ c.length) (hrot : c.vertices.rotate k = c.vertices) :
    Circuit D where
  vertices := c.vertices.take k
  nonempty := List.ne_nil_of_length_pos (by rw [List.length_take_of_le hkle]; exact hk0)
  chain := c.chain.take k
  closed := by
    have hkle' : k ≤ c.vertices.length := hkle
    have hlen : (c.vertices.take k).length = k := List.length_take_of_le hkle'
    have hpos_v : 0 < c.vertices.length := List.length_pos_of_ne_nil c.nonempty
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    have hlast : (c.vertices.take k)[(c.vertices.take k).length - 1]'(by omega) =
        c.vertices[k - 1]'(by omega) := by rw [List.getElem_take]; congr 1; omega
    have hhead : (c.vertices.take k)[0]'(by omega) = c.vertices[0]'hpos_v :=
      List.getElem_take
    have h0 := (List.ext_getElem_iff.mp hrot).2 0
      (by rw [List.length_rotate]; exact hpos_v) hpos_v
    rw [List.getElem_rotate, zero_add] at h0
    have hb := mod_step_adj c (k - 1)
    have h1 : c.vertices[(k - 1) % c.length]'(by
        rw [← c.length_def]; exact Nat.mod_lt _ c.length_pos) =
        c.vertices[k - 1]'(by omega) := by
      congr 1; exact Nat.mod_eq_of_lt (by rw [c.length_def]; omega)
    have h2 : c.vertices[(k - 1 + 1) % c.length]'(by
        rw [← c.length_def]; exact Nat.mod_lt _ c.length_pos) =
        c.vertices[k % c.vertices.length]'(Nat.mod_lt _ hpos_v) := by
      congr 1; rw [Nat.sub_add_cancel hk0, c.length_def]
    rw [hlast, hhead, ← h0, ← h1, ← h2]
    exact hb

private lemma takeCircuit_vertices {V : Type*} {D : Digraph V} (c : Circuit D) (k : ℕ)
    (hk0 : 0 < k) (hkle : k ≤ c.length) (hrot : c.vertices.rotate k = c.vertices) :
    (takeCircuit c k hk0 hkle hrot).vertices = c.vertices.take k := rfl

private lemma takeCircuit_length {V : Type*} {D : Digraph V} (c : Circuit D) (k : ℕ)
    (hk0 : 0 < k) (hkle : k ≤ c.length) (hrot : c.vertices.rotate k = c.vertices) :
    (takeCircuit c k hk0 hkle hrot).length = k := by
  rw [Circuit.length_def, takeCircuit_vertices, List.length_take_of_le (c.length_def ▸ hkle)]

private lemma takeCircuit_repeatCircuit {V : Type*} {D : Digraph V} (r : ℕ) (hr : 0 < r)
    (u : Circuit D) {k : ℕ} (hk : k = u.length) (hk0 : 0 < k)
    (hkle : k ≤ (repeatCircuit r hr u).length)
    (hrot : (repeatCircuit r hr u).vertices.rotate k =
      (repeatCircuit r hr u).vertices) :
    takeCircuit (repeatCircuit r hr u) k hk0 hkle hrot = u := by
  subst hk; ext1
  have hlen : (takeCircuit (repeatCircuit r hr u) u.length hk0 hkle hrot).vertices.length =
      u.vertices.length := takeCircuit_length _ _ _ hkle hrot
  refine List.ext_getElem hlen fun i _ hi2 ↦ ?_
  simp only [takeCircuit_vertices, repeatCircuit_vertices, List.getElem_take, List.getElem_ofFn]
  congr 1; rw [u.length_def]; exact Nat.mod_eq_of_lt hi2

private lemma repeatCircuit_takeCircuit {V : Type*} {D : Digraph V} (c : Circuit D)
    {r k : ℕ} (hr : 0 < r) (hk0 : 0 < k) (hrk : r * k = c.length)
    (hrot : c.vertices.rotate k = c.vertices) :
    repeatCircuit r hr (takeCircuit c k hk0 (by rw [← hrk]; exact Nat.le_mul_of_pos_left k hr)
      hrot) = c := by
  have hkle : k ≤ c.length := by rw [← hrk]; exact Nat.le_mul_of_pos_left k hr
  have hpos_v : 0 < c.vertices.length := List.length_pos_of_ne_nil c.nonempty
  have hstep : ∀ q j : ℕ, (hj : j + k * q < c.vertices.length) →
      c.vertices[j + k * q]'hj =
        c.vertices[j]'(lt_of_le_of_lt (Nat.le_add_right _ _) hj) := by
    intro q; induction q with
    | zero => intro j _; simp
    | succ q ih =>
      intro j hj
      have hj' : j + k * q < c.vertices.length := by
        calc j + k * q ≤ j + k * q + k := Nat.le_add_right _ _
          _ = j + k * (q + 1) := by ring
          _ < c.vertices.length := hj
      have hrotj := (List.ext_getElem_iff.mp hrot).2 (j + k * q)
        (by rw [List.length_rotate]; exact hj') hj'
      rw [List.getElem_rotate] at hrotj
      have hidx : c.vertices[(j + k * q + k) % c.vertices.length]'(Nat.mod_lt _ hpos_v) =
          c.vertices[j + k * (q + 1)]'hj := by
        congr 1; rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.mod_eq_of_lt hj
      rw [hidx] at hrotj; exact hrotj.trans (ih j hj')
  ext1
  have hlen : (repeatCircuit r hr (takeCircuit c k hk0 hkle hrot)).vertices.length =
      c.vertices.length := by
    rw [← Circuit.length_def, repeatCircuit_length, takeCircuit_length, hrk, c.length_def]
  refine List.ext_getElem hlen fun i _ hi2 ↦ ?_
  have htl : (takeCircuit c k hk0 hkle hrot).length = k := takeCircuit_length c k hk0 hkle hrot
  simp only [repeatCircuit_vertices, List.getElem_ofFn, takeCircuit_vertices, List.getElem_take]
  have hu_get : c.vertices[i % (takeCircuit c k hk0 hkle hrot).length]'(by
      rw [← c.length_def]; exact lt_of_lt_of_le (by rw [htl]; exact Nat.mod_lt _ hk0) hkle) =
      c.vertices[i % k]'(by
        rw [← c.length_def]; exact lt_of_lt_of_le (Nat.mod_lt _ hk0) hkle) := by
    congr 1; rw [htl]
  rw [hu_get]
  have hdecomp : i % k + k * (i / k) = i := Nat.mod_add_div i k
  have hi' : i % k + k * (i / k) < c.vertices.length := hdecomp.symm ▸ hi2
  have heq_idx : c.vertices[i]'hi2 = c.vertices[i % k + k * (i / k)]'hi' := by
    congr 1; exact hdecomp.symm
  rw [heq_idx]; exact (hstep (i / k) (i % k) hi').symm

end CircuitRepetition

/-! ### 2. Adjacency-Matrix Power Trace Identity -/

section TraceFormula

private abbrev AdjWalk {V : Type*} (D : Digraph V) (k : ℕ) (u v : V) : Type _ :=
  { f : Fin (k + 1) → V //
    f 0 = u ∧ f (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (f i.castSucc) (f i.succ) }

private lemma adjMatrix_pow_apply_eq_card_adjWalk {V : Type*} (D : Digraph V)
    [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (k : ℕ) (u v : V) :
    ((D.adjMatrix ℕ) ^ k) u v = Fintype.card (AdjWalk D k u v) := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with huv
    · subst huv
      refine (Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ u, rfl, rfl, fun i ↦ Fin.elim0 i⟩, ?_⟩).symm
      rintro ⟨f, hf0, _, _⟩; apply Subtype.ext; funext i; dsimp only; rw [Fin.eq_zero i, hf0]
    · symm; rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨f, hf0, hfl, _⟩ ↦ huv (hf0.symm.trans hfl)⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ w : V,
        ((D.adjMatrix ℕ) ^ k) u w * D.adjMatrix ℕ w v =
          Fintype.card { _g : AdjWalk D k u w // D.Adj w v } := fun w ↦ by
      rw [ih w, Digraph.adjMatrix_apply]
      split_ifs with hadj
      · rw [mul_one]
        exact Fintype.card_congr
          ({ toFun := fun g ↦ ⟨g, hadj⟩, invFun := Subtype.val,
             left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl } :
            AdjWalk D k u w ≃ { _g : AdjWalk D k u w // D.Adj w v })
      · rw [mul_zero]; symm; rw [Fintype.card_eq_zero_iff]; exact ⟨fun g ↦ hadj g.2⟩
    simp_rw [hterm, ← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun ⟨w, g, hadj⟩ ↦
          ⟨Fin.snoc (α := fun _ ↦ V) g.1 v, by
            change Fin.snoc (α := fun _ ↦ V) g.1 v (0 : Fin (k + 1)).castSucc = u
            rw [Fin.snoc_castSucc]; exact g.2.1,
            by simp, fun i ↦ by
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · change D.Adj (Fin.snoc (α := fun _ ↦ V) g.1 v (Fin.last k).castSucc)
                  (Fin.snoc (α := fun _ ↦ V) g.1 v (Fin.last (k + 1)))
                rw [Fin.snoc_castSucc, Fin.snoc_last, g.2.2.1]; exact hadj
              · change D.Adj (Fin.snoc (α := fun _ ↦ V) g.1 v j.castSucc.castSucc)
                  (Fin.snoc (α := fun _ ↦ V) g.1 v j.succ.castSucc)
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact g.2.2.2 j⟩
        invFun := fun ⟨f, hf0, hfl, hadj⟩ ↦
          ⟨f (Fin.last k).castSucc,
            ⟨fun j ↦ f j.castSucc, hf0, rfl, fun i ↦ hadj i.castSucc⟩,
            by simpa only [Fin.succ_last, hfl] using hadj (Fin.last k)⟩
        left_inv := fun ⟨w, ⟨g, hg0, hgl, hgadj⟩, hadj⟩ ↦ by
          have hw : Fin.snoc (α := fun _ ↦ V) g v (Fin.last k).castSucc = w := by
            rw [Fin.snoc_castSucc, hgl]
          subst hw; refine Sigma.ext rfl (heq_of_eq ?_); ext j; simp
        right_inv := fun ⟨f, hf0, hfl, hadj⟩ ↦ by
          ext i; refine Fin.lastCases (by simp [hfl]) (fun j ↦ by simp) i }

private lemma trace_adjMatrix_pow_eq_card_circuits {V : Type*} (D : Digraph V)
    [Fintype V] [DecidableEq V] [DecidableRel D.Adj] {l : ℕ} (hl : 0 < l) :
    ((D.adjMatrix ℕ) ^ l).trace = Fintype.card { c : Circuit D // c.length = l } := by
  have hsigma_ext : ∀ {p q : Σ u : V, AdjWalk D l u u}, p.1 = q.1 → p.2.1 = q.2.1 → p = q := by
    rintro ⟨u₁, f₁, _⟩ ⟨u₂, f₂, _⟩ rfl rfl; rfl
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, adjMatrix_pow_apply_eq_card_adjWalk, ← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨u, f, hf0, hfl, hadj⟩ ↦
        ⟨{ vertices := List.ofFn fun i : Fin l ↦ f i.castSucc
           nonempty := fun h ↦ hl.ne' (by simpa using congrArg List.length h)
           chain := List.isChain_ofFn.mpr fun i hi ↦ hadj ⟨i, by omega⟩
           closed := by
             rw [List.getLast_eq_getElem, List.head_eq_getElem]
             simp only [List.length_ofFn, List.getElem_ofFn]
             have hlast := hadj ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩
             have hsucc : (⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ : Fin l).succ = Fin.last l := by
               ext; simp [Nat.sub_add_cancel hl]
             rw [hsucc, hfl, ← hf0] at hlast; exact hlast }, by simp [Circuit.length_def]⟩
      invFun := fun ⟨c, hc⟩ ↦
        let g : Fin l → V := fun i ↦ c.vertices[i.1]'((c.length_def.symm.trans hc) ▸ i.2)
        ⟨g ⟨0, hl⟩, Fin.snoc (α := fun _ ↦ V) g (g ⟨0, hl⟩),
          by rw [show (0 : Fin (l + 1)) = (⟨0, hl⟩ : Fin l).castSucc by rfl, Fin.snoc_castSucc],
          by simp,
          fun i ↦ by
            rw [Fin.snoc_castSucc]
            by_cases hi : i.1 + 1 < l
            · have hcast : i.succ = (⟨i.1 + 1, hi⟩ : Fin l).castSucc := by ext; rfl
              rw [hcast, Fin.snoc_castSucc]
              exact (List.isChain_iff_getElem.mp c.chain) i.1 ((c.length_def.symm.trans hc) ▸ hi)
            · have hlast : i.succ = Fin.last l := by ext; simp; omega
              rw [hlast, Fin.snoc_last]
              have hcl := c.closed
              rw [List.getLast_eq_getElem, List.head_eq_getElem] at hcl
              have heq : c.vertices.length - 1 = i.1 := by rw [← c.length_def]; omega
              simpa [g, heq] using hcl⟩
      left_inv := fun ⟨u, f, hf0, hfl, hadj⟩ ↦
        hsigma_ext (by simp [hf0]) (by
          funext i; exact Fin.lastCases (by simp [hfl, hf0]) (fun j ↦ by simp) i)
      right_inv := fun ⟨c, hc⟩ ↦ by
        ext1; ext1
        refine List.ext_getElem (by simp [← c.length_def, hc]) fun i _ _ ↦ by simp }

/-- For any finite digraph `D` and positive length `l`, the trace of `(D.adjMatrix ℕ) ^ l` equals
`∑ ω ∈ l.divisors, ω * Fintype.card { γ : PeriodicOrbit D // γ.length = ω ∧ γ.IsPrimitive }`. -/
theorem trace_adjMatrix_pow_eq_sum_primitivePeriodicOrbits
    {V : Type*} (D : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {l : ℕ} (hl : 0 < l) :
    ((D.adjMatrix ℕ) ^ l).trace =
      ∑ ω ∈ l.divisors,
        ω * Fintype.card { γ : PeriodicOrbit D // γ.length = ω ∧ γ.IsPrimitive } := by
  classical
  rw [trace_adjMatrix_pow_eq_card_circuits D hl]
  let per : { c : Circuit D // c.length = l } → l.divisors := fun ⟨c, hc⟩ ↦
    ⟨c.minimalPeriod, Nat.mem_divisors.mpr ⟨hc ▸ c.minimalPeriod_dvd_length, hl.ne'⟩⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv per).symm, Fintype.card_sigma,
    ← Finset.sum_coe_sort l.divisors]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rcases ω with ⟨ω, hω_mem⟩
  have hω_dvd : ω ∣ l := (Nat.mem_divisors.mp hω_mem).1
  have hω_pos : 0 < ω := Nat.pos_of_dvd_of_pos hω_dvd hl
  have hr_pos : 0 < l / ω := Nat.div_pos (Nat.le_of_dvd hl hω_dvd) hω_pos
  have hrω : (l / ω) * ω = l := Nat.div_mul_cancel hω_dvd
  have hbij : { c : { c : Circuit D // c.length = l } // per c = ⟨ω, hω_mem⟩ } ≃
      { u : Circuit D // u.length = ω ∧ u.IsPrimitive } :=
    { toFun := fun ⟨⟨c, hc⟩, hper⟩ ↦
        have hmp : c.minimalPeriod = ω := congrArg Subtype.val hper
        have hrot : c.vertices.rotate ω = c.vertices := hmp ▸ c.rotate_minimalPeriod
        have hkle : ω ≤ c.length := hc.symm ▸ Nat.le_of_dvd hl hω_dvd
        let u := takeCircuit c ω hω_pos hkle hrot
        have hulen : u.length = ω := takeCircuit_length c ω hω_pos hkle hrot
        have hrep : repeatCircuit (l / ω) hr_pos u = c :=
          repeatCircuit_takeCircuit c hr_pos hω_pos (hrω.trans hc.symm) hrot
        ⟨u, hulen, u.isPrimitive_iff_minimalPeriod_eq.mpr <| by
          rw [← repeatCircuit_minimalPeriod (l / ω) hr_pos u, hrep, hmp, hulen]⟩
      invFun := fun ⟨u, hulen, huprim⟩ ↦
        ⟨⟨repeatCircuit (l / ω) hr_pos u, by rw [repeatCircuit_length, hulen, hrω]⟩,
          Subtype.ext <| by
            change (repeatCircuit (l / ω) hr_pos u).minimalPeriod = ω
            rw [repeatCircuit_minimalPeriod, u.isPrimitive_iff_minimalPeriod_eq.mp huprim, hulen]⟩
      left_inv := fun ⟨⟨c, hc⟩, hper⟩ ↦ by
        ext1; ext1
        have hmp : c.minimalPeriod = ω := congrArg Subtype.val hper
        exact repeatCircuit_takeCircuit c hr_pos hω_pos (hrω.trans hc.symm)
          (hmp ▸ c.rotate_minimalPeriod)
      right_inv := fun ⟨u, hulen, _⟩ ↦ by
        ext1
        have hkle : ω ≤ (repeatCircuit (l / ω) hr_pos u).length := by
          rw [repeatCircuit_length, hulen]; exact Nat.le_mul_of_pos_left _ hr_pos
        have hrot : (repeatCircuit (l / ω) hr_pos u).vertices.rotate ω =
            (repeatCircuit (l / ω) hr_pos u).vertices :=
          hulen ▸ (repeatCircuit_rotate_eq_self_iff _ hr_pos u u.length).mpr (List.rotate_length _)
        exact takeCircuit_repeatCircuit (l / ω) hr_pos u hulen.symm hω_pos hkle hrot }
  rw [Fintype.card_congr hbij,
    card_primitiveCircuits_eq_length_mul_card_primitivePeriodicOrbits hω_pos]

end TraceFormula

/-! ### 3. Primitivity of Walk-Sum `n` Circuits and Orbits -/

/-- Any circuit of walk sum `n` on a `ZMod n` digraph (`n ≠ 0`) is primitive. -/
theorem circuit_isPrimitive_of_walkSum_eq {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (c : Circuit D) (hw : c.walkSum = n) : c.IsPrimitive := by
  have hn : 0 < n := NeZero.pos n
  rw [c.isPrimitive_iff_minimalPeriod_eq]
  by_contra hne
  have hlt : c.minimalPeriod < c.length := lt_of_le_of_ne c.minimalPeriod_le_length hne
  have hdvd := c.minimalPeriod_dvd_length
  set r := c.length / c.minimalPeriod
  have hr_mul : r * c.minimalPeriod = c.length := Nat.div_mul_cancel hdvd
  have hr2 : 2 ≤ r := by
    have hr0 : r ≠ 0 := fun h0 ↦ c.length_pos.ne' (by rw [← hr_mul, h0, zero_mul])
    have hr1 : r ≠ 1 := fun h1 ↦ hlt.ne (by rw [← hr_mul, h1, one_mul])
    rcases hr_eq : r with _ | _ | _ <;> [exact absurd hr_eq hr0; exact absurd hr_eq hr1; omega]
  have hr_pos : 0 < r := lt_of_lt_of_le (by decide) hr2
  let u := takeCircuit c c.minimalPeriod c.minimalPeriod_pos
    c.minimalPeriod_le_length c.rotate_minimalPeriod
  have hrep : repeatCircuit r hr_pos u = c :=
    repeatCircuit_takeCircuit c hr_pos c.minimalPeriod_pos hr_mul c.rotate_minimalPeriod
  have hws := repeatCircuit_walkSum r hr_pos u
  obtain ⟨m, hm⟩ := circuit_walkSum_mod_eq_zero u
  rw [hrep, hw, hm, ← Nat.mul_assoc] at hws
  have hrm : 1 = r * m := Nat.eq_of_mul_eq_mul_right hn (by simpa using hws)
  rcases m with _ | m
  · simp at hrm
  · have : 2 ≤ r * (m + 1) := le_trans hr2 (Nat.le_mul_of_pos_right r (Nat.succ_pos m))
    omega

/-- Any periodic orbit of walk sum `n` on a `ZMod n` digraph (`n ≠ 0`) is primitive. -/
theorem periodicOrbit_isPrimitive_of_walkSum_eq {n : ℕ} [NeZero n] {D : Digraph (ZMod n)}
    (γ : PeriodicOrbit D) (hw : γ.walkSum = n) : γ.IsPrimitive := by
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.isPrimitive_mk]; rw [PeriodicOrbit.walkSum_mk] at hw
  exact circuit_isPrimitive_of_walkSum_eq c hw

/-! ### 4. Fixed-Origin Circuit Enumeration on `Digraph.twoArcCirculant` -/

section FixedOriginEnumeration

private def twoArcStepLen (a₁ d : ℕ) {l : ℕ} (S : Finset (Fin l)) (j : ℕ) : ℕ :=
  if hj : j < l then if ⟨j, hj⟩ ∈ S then a₁ + d else a₁ else 0

private def twoArcStepPartial (a₁ d : ℕ) {l : ℕ} (S : Finset (Fin l)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, twoArcStepLen a₁ d S j

private lemma twoArcStepPartial_zero (a₁ d : ℕ) {l : ℕ} (S : Finset (Fin l)) :
    twoArcStepPartial a₁ d S 0 = 0 := by simp [twoArcStepPartial]

private lemma twoArcStepPartial_succ (a₁ d : ℕ) {l : ℕ} (S : Finset (Fin l)) {k : ℕ}
    (hk : k < l) :
    twoArcStepPartial a₁ d S (k + 1) =
      twoArcStepPartial a₁ d S k + (if ⟨k, hk⟩ ∈ S then a₁ + d else a₁) := by
  simp [twoArcStepPartial, Finset.sum_range_succ, twoArcStepLen, hk]

private lemma twoArcStepPartial_end (a₁ d : ℕ) {l : ℕ} (S : Finset (Fin l)) :
    twoArcStepPartial a₁ d S l = a₁ * l + d * S.card := by
  rw [twoArcStepPartial, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ i : Fin l, twoArcStepLen a₁ d S i.1 = a₁ + if i ∈ S then d else 0 := fun i ↦ by
    simp only [twoArcStepLen, i.2, ↓reduceDIte]; split_ifs <;> omega
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Fin l)).filter (· ∈ S) = S := by ext i; simp
  rw [hfilt, Finset.sum_const, smul_eq_mul]; ring

private def circuitOfRightSteps {n a₁ d l : ℕ} (hl : 0 < l) (v : ZMod n) (m : ℕ)
    (S : Finset (Fin l)) (hS : a₁ * l + d * S.card = m * n) :
    Circuit (Digraph.twoArcCirculant n a₁ (a₁ + d)) where
  vertices := List.ofFn fun i : Fin l ↦ v + (twoArcStepPartial a₁ d S i.1 : ZMod n)
  nonempty := fun h ↦ hl.ne' (by simpa using congrArg List.length h)
  chain := List.isChain_ofFn.mpr fun i hi ↦ by
    have hil : i < l := by omega
    rw [Digraph.twoArcCirculant_adj_iff, twoArcStepPartial_succ a₁ d S hil, Nat.cast_add]
    have hsub : v + ((twoArcStepPartial a₁ d S i : ZMod n) +
        ((if ⟨i, hil⟩ ∈ S then a₁ + d else a₁ : ℕ) : ZMod n)) -
        (v + (twoArcStepPartial a₁ d S i : ZMod n)) =
        ((if ⟨i, hil⟩ ∈ S then a₁ + d else a₁ : ℕ) : ZMod n) := by abel
    rw [hsub]; split_ifs <;> [exact Or.inr (by push_cast; rfl); exact Or.inl rfl]
  closed := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn, twoArcStepPartial_zero, Nat.cast_zero,
      add_zero, Digraph.twoArcCirculant_adj_iff]
    have hlast : l - 1 < l := Nat.sub_lt hl Nat.one_pos
    have hend : twoArcStepPartial a₁ d S l =
        twoArcStepPartial a₁ d S (l - 1) + (if ⟨l - 1, hlast⟩ ∈ S then a₁ + d else a₁) := by
      simpa only [Nat.sub_add_cancel hl] using twoArcStepPartial_succ a₁ d S hlast
    have hcast0 : (twoArcStepPartial a₁ d S l : ZMod n) = 0 := by
      rw [twoArcStepPartial_end, hS, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [hend, Nat.cast_add] at hcast0
    have hdiff : v - (v + (twoArcStepPartial a₁ d S (l - 1) : ZMod n)) =
        ((if ⟨l - 1, hlast⟩ ∈ S then a₁ + d else a₁ : ℕ) : ZMod n) := by
      calc v - (v + (twoArcStepPartial a₁ d S (l - 1) : ZMod n))
          = -(twoArcStepPartial a₁ d S (l - 1) : ZMod n) := by abel
        _ = _ := neg_eq_iff_add_eq_zero.mpr hcast0
    rw [hdiff]; split_ifs <;> [exact Or.inr (by push_cast; rfl); exact Or.inl rfl]

private lemma circuitOfRightSteps_vertices {n a₁ d l : ℕ} (hl : 0 < l) (v : ZMod n) (m : ℕ)
    (S : Finset (Fin l)) (hS : a₁ * l + d * S.card = m * n) :
    (circuitOfRightSteps hl v m S hS).vertices =
      List.ofFn fun i : Fin l ↦ v + (twoArcStepPartial a₁ d S i.1 : ZMod n) := rfl

private lemma circuitOfRightSteps_bondAt_arc {n a₁ d l : ℕ} (hn : a₁ + d < n)
    (hl : 0 < l) (v : ZMod n) (m : ℕ) (S : Finset (Fin l))
    (hS : a₁ * l + d * S.card = m * n) (i : Fin l) :
    ((circuitOfRightSteps hl v m S hS).bondAt ⟨i.1, by simp [circuitOfRightSteps,
      Circuit.length_def]⟩).arc = if i ∈ S then a₁ + d else a₁ := by
  have : NeZero n := ⟨by omega⟩
  rw [Bond.arc_def, Circuit.bondAt_origin, Circuit.bondAt_term]
  have hcl : (circuitOfRightSteps hl v m S hS).length = l := by
    simp [circuitOfRightSteps, Circuit.length_def]
  simp only [circuitOfRightSteps_vertices, List.getElem_ofFn]
  by_cases hi : i.1 + 1 < l
  · have hmod : (i.1 + 1) % (circuitOfRightSteps hl v m S hS).length = i.1 + 1 := by
      rw [hcl]; exact Nat.mod_eq_of_lt hi
    simp only [hmod, twoArcStepPartial_succ a₁ d S i.2]
    have hsub : v + (((twoArcStepPartial a₁ d S i.1 +
        if i ∈ S then a₁ + d else a₁ : ℕ) : ZMod n)) -
        (v + (twoArcStepPartial a₁ d S i.1 : ZMod n)) =
        ((if i ∈ S then a₁ + d else a₁ : ℕ) : ZMod n) := by push_cast; abel
    rw [hsub]; split_ifs <;> [exact ZMod.val_natCast_of_lt hn; exact ZMod.val_natCast_of_lt
      (by omega)]
  · have hi_eq : i.1 + 1 = l := by omega
    have hmod : (i.1 + 1) % (circuitOfRightSteps hl v m S hS).length = 0 := by
      rw [hcl, hi_eq, Nat.mod_self]
    simp only [hmod, twoArcStepPartial_zero, Nat.cast_zero, add_zero]
    have hend : twoArcStepPartial a₁ d S l =
        twoArcStepPartial a₁ d S i.1 + (if i ∈ S then a₁ + d else a₁) := by
      simpa only [hi_eq] using twoArcStepPartial_succ a₁ d S i.2
    have hcast0 : (twoArcStepPartial a₁ d S l : ZMod n) = 0 := by
      rw [twoArcStepPartial_end, hS, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [hend, Nat.cast_add] at hcast0
    have hdiff : v - (v + (twoArcStepPartial a₁ d S i.1 : ZMod n)) =
        ((if i ∈ S then a₁ + d else a₁ : ℕ) : ZMod n) := by
      calc v - (v + (twoArcStepPartial a₁ d S i.1 : ZMod n))
          = -(twoArcStepPartial a₁ d S i.1 : ZMod n) := by abel
        _ = _ := neg_eq_iff_add_eq_zero.mpr hcast0
    rw [hdiff]; split_ifs <;> [exact ZMod.val_natCast_of_lt hn; exact ZMod.val_natCast_of_lt
      (by omega)]

/-- On `Digraph.twoArcCirculant n a₁ (a₁ + d)` (`0 < a₁`, `0 < d`, `a₁ + d < n`), the number of
circuits of length `l > 0` with origin `v` and walk sum `m * n` equals
`fracChoose (l : ℤ) 1 (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) d`. -/
theorem card_circuits_origin_walkSum_twoArcCirculant
    {n a₁ d l : ℕ} [NeZero n] (ha₁ : 0 < a₁) (hd : 0 < d) (hn : a₁ + d < n) (hl : 0 < l)
    (v : ZMod n) (m : ℕ) :
    Fintype.card { c : Circuit (Digraph.twoArcCirculant n a₁ (a₁ + d)) //
      c.length = l ∧ c.origin = v ∧ c.walkSum = m * n } =
      fracChoose (l : ℤ) 1 (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) d := by
  have ha₁n : a₁ < n := lt_trans (Nat.lt_add_of_pos_right hd) (lt_of_le_of_lt (Nat.le_refl _) hn)
  have hloopless := Digraph.isLoopless_twoArcCirculant ha₁ (Nat.lt_add_of_pos_right hd) hn
  let e : { c : Circuit (Digraph.twoArcCirculant n a₁ (a₁ + d)) //
      c.length = l ∧ c.origin = v ∧ c.walkSum = m * n } ≃
      { S : Finset (Fin l) // a₁ * l + d * S.card = m * n } :=
    { toFun := fun ⟨c, hcl, _, hws⟩ ↦
        let S : Finset (Fin l) := Finset.univ.filter fun i : Fin l ↦
          (c.bondAt ⟨i.1, hcl ▸ i.2⟩).arc = a₁ + d
        ⟨S, by
          have _ := circuit_walkSum_pos hloopless c
          have harc_i : ∀ i : Fin l,
              (c.bondAt ⟨i.1, hcl ▸ i.2⟩).arc = if i ∈ S then a₁ + d else a₁ := fun i ↦ by
            rcases bond_arc_twoArcCirculant ha₁n hn (c.bondAt ⟨i.1, hcl ▸ i.2⟩) with h1 | h2
            · have hni : i ∉ S := by simp [S, h1]; omega
              simp [hni, h1]
            · simp [S, h2]
          have hws' : c.walkSum = ∑ i : Fin l, (c.bondAt ⟨i.1, hcl ▸ i.2⟩).arc := by
            rw [circuit_walkSum_eq_sum_fin, ← (finCongr hcl.symm).sum_comp]
            exact Finset.sum_congr rfl fun i _ ↦ rfl
          rw [← hws, hws', ← twoArcStepPartial_end a₁ d S, twoArcStepPartial,
            ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [twoArcStepLen, i.2, harc_i i]⟩
      invFun := fun ⟨S, hS⟩ ↦
        let c := circuitOfRightSteps hl v m S hS
        have hcl : c.length = l := by simp [c, circuitOfRightSteps, Circuit.length_def]
        ⟨c, hcl, by
          rw [Circuit.origin_def, List.head_eq_getElem]
          simp [c, circuitOfRightSteps, twoArcStepPartial_zero],
          by
            rw [circuit_walkSum_eq_sum_fin,
              ← (finCongr hcl.symm).sum_comp (fun j ↦ (c.bondAt j).arc)]
            have h1 : ∀ i : Fin l,
                (c.bondAt (finCongr hcl.symm i)).arc = twoArcStepLen a₁ d S i.1 := fun i ↦
              (circuitOfRightSteps_bondAt_arc hn hl v m S hS i).trans
                (by simp [twoArcStepLen, i.2])
            simp_rw [h1]
            rw [Fin.sum_univ_eq_sum_range, ← twoArcStepPartial, twoArcStepPartial_end, hS]⟩
      left_inv := fun ⟨c, hcl, horig, _⟩ ↦ by
        ext1; ext1
        let S : Finset (Fin l) := Finset.univ.filter fun i : Fin l ↦
          (c.bondAt ⟨i.1, hcl ▸ i.2⟩).arc = a₁ + d
        have harc_i : ∀ i : Fin l,
            (c.bondAt ⟨i.1, hcl ▸ i.2⟩).arc = if i ∈ S then a₁ + d else a₁ := fun i ↦ by
          rcases bond_arc_twoArcCirculant ha₁n hn (c.bondAt ⟨i.1, hcl ▸ i.2⟩) with h1 | h2
          · have hni : i ∉ S := by simp [S, h1]; omega
            simp [hni, h1]
          · simp [S, h2]
        have hvert : ∀ (k : ℕ) (hk : k < l),
            c.vertices[k]'((c.length_def.symm.trans hcl) ▸ hk) =
              v + (twoArcStepPartial a₁ d S k : ZMod n) := by
          intro k; induction k with
          | zero =>
            intro _
            rw [twoArcStepPartial_zero, Nat.cast_zero, add_zero, ← horig, Circuit.origin_def,
              List.head_eq_getElem]
          | succ k ih =>
            intro hk
            have hstep := Bond.origin_add_arc (c.bondAt ⟨k, hcl ▸ Nat.lt_of_succ_lt hk⟩)
            rw [Circuit.bondAt_origin, Circuit.bondAt_term] at hstep
            have hmod : (k + 1) % c.length = k + 1 := by rw [hcl]; exact Nat.mod_eq_of_lt hk
            have hidx : c.vertices[(k + 1) % c.length]'(Nat.mod_lt _ c.length_pos) =
                c.vertices[k + 1]'((c.length_def.symm.trans hcl) ▸ hk) := by congr 1
            rw [hidx] at hstep
            rw [← hstep, ih (Nat.lt_of_succ_lt hk), harc_i ⟨k, Nat.lt_of_succ_lt hk⟩,
              twoArcStepPartial_succ a₁ d S (Nat.lt_of_succ_lt hk)]
            push_cast; abel
        refine List.ext_getElem (by simp [circuitOfRightSteps, ← c.length_def, hcl])
          fun k _ hk2 ↦ ?_
        have hk : k < l := by rw [← hcl, c.length_def]; exact hk2
        simp only [circuitOfRightSteps_vertices, List.getElem_ofFn]; exact (hvert k hk).symm
      right_inv := fun ⟨S, hS⟩ ↦ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [circuitOfRightSteps_bondAt_arc hn hl v m S hS i]
        split_ifs with hi <;> [simp [hi]; (simp [hi]; omega)] }
  rw [Fintype.card_congr e]
  set X : ℤ := ((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)
  by_cases hvalid : (d : ℤ) ∣ X ∧ 0 ≤ X
  · rcases hvalid with ⟨hdX, hX0⟩
    rw [fracChoose_eq_choose one_ne_zero hd.ne' (one_dvd _) hdX (Int.natCast_nonneg _) hX0,
      Int.toNat_natCast, Nat.div_one]
    set B := X.toNat / d
    have hX_nat : (X.toNat : ℤ) = X := Int.toNat_of_nonneg hX0
    have hdB : d * B = X.toNat :=
      Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp (hX_nat.symm ▸ hdX))
    have hB_eq : a₁ * l + d * B = m * n := Nat.cast_injective (R := ℤ) <| by
      rw [Nat.cast_add, hdB, hX_nat]; dsimp only [X]; ring
    have hcard_iff : ∀ S : Finset (Fin l), a₁ * l + d * S.card = m * n ↔ S.card = B := fun S ↦ by
      rw [← hB_eq, Nat.add_left_cancel_iff]
      exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hd h, fun h ↦ h ▸ rfl⟩
    let epow : { S : Finset (Fin l) // a₁ * l + d * S.card = m * n } ≃
        (Finset.univ : Finset (Fin l)).powersetCard B :=
      { toFun := fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (hcard_iff S).mp hS⟩⟩,
        invFun := fun ⟨S, hS⟩ ↦ ⟨S, (hcard_iff S).mpr (Finset.mem_powersetCard.mp hS).2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr epow, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · have hfc0 : fracChoose (l : ℤ) 1 X d = 0 := by
      rw [fracChoose_def]; split_ifs with h
      exacts [(hvalid ⟨h.2.2.2.1, h.2.2.2.2.2⟩).elim, rfl]
    rw [hfc0, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨S, hS⟩ ↦ hvalid ?_⟩
    have hX_eq : X = (d : ℤ) * (S.card : ℤ) := by
      dsimp only [X]
      have hcast : ((a₁ * l : ℕ) : ℤ) + (d : ℤ) * (S.card : ℤ) = ((m * n : ℕ) : ℤ) := by
        exact_mod_cast hS
      linarith
    exact ⟨⟨S.card, hX_eq⟩, by rw [hX_eq]; positivity⟩

end FixedOriginEnumeration

/-! ### 5. General Möbius Inversion Formula on `Digraph.twoArcCirculant` -/

section GeneralMoebius

private lemma fracChoose_scale_twoArc {n a₁ d l m ω : ℕ} (hd : 0 < d) (hω0 : 0 < ω)
    (hωl : ω ∣ l) (hωm : ω ∣ m) :
    fracChoose ((l / ω : ℕ) : ℤ) 1
        ((((m / ω) * n : ℕ) : ℤ) - ((a₁ * (l / ω) : ℕ) : ℤ)) d =
      fracChoose (l : ℤ) ω (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) (ω * d) := by
  set l' := l / ω; set m' := m / ω
  have hl : l = ω * l' := (Nat.mul_div_cancel' hωl).symm
  have hm : m = ω * m' := (Nat.mul_div_cancel' hωm).symm
  set X' : ℤ := ((m' * n : ℕ) : ℤ) - ((a₁ * l' : ℕ) : ℤ)
  have hX : (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) = (ω : ℤ) * X' := by
    dsimp only [X']; rw [hl, hm]; push_cast; ring
  rw [hX]
  have hω_ne : ω ≠ 0 := hω0.ne'
  have hωd_ne : ω * d ≠ 0 := Nat.mul_ne_zero hω_ne hd.ne'
  have hω_dvd_l : (ω : ℤ) ∣ (l : ℤ) := by rw [hl]; exact ⟨l', by push_cast; ring⟩
  by_cases hvalid : (d : ℤ) ∣ X' ∧ 0 ≤ X'
  · rcases hvalid with ⟨hdX', hX'0⟩
    have hωdX : ((ω * d : ℕ) : ℤ) ∣ (ω : ℤ) * X' := by
      rw [Nat.cast_mul]; exact mul_dvd_mul_left (ω : ℤ) hdX'
    have hωX0 : 0 ≤ (ω : ℤ) * X' := mul_nonneg (Int.natCast_nonneg _) hX'0
    rw [fracChoose_eq_choose one_ne_zero hd.ne' (one_dvd _) hdX' (Int.natCast_nonneg _) hX'0,
      fracChoose_eq_choose hω_ne hωd_ne hω_dvd_l hωdX (Int.natCast_nonneg _) hωX0]
    have htoNat : ((ω : ℤ) * X').toNat = ω * X'.toNat := by
      have h1 : ((ω * X'.toNat : ℕ) : ℤ) = (ω : ℤ) * X' := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hX'0]
      rw [← h1, Int.toNat_natCast]
    rw [Int.toNat_natCast, Nat.div_one, Int.toNat_natCast, htoNat, Nat.mul_div_mul_left _ _ hω0]
  · by_cases hdvd : (d : ℤ) ∣ X'
    · have hneg : X' < 0 := lt_of_not_ge fun h0 ↦ hvalid ⟨hdvd, h0⟩
      rw [fracChoose_of_neg_right hneg,
        fracChoose_of_neg_right (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hω0) hneg)]
    · have hndvd2 : ¬ ((ω * d : ℕ) : ℤ) ∣ (ω : ℤ) * X' := by
        rw [Nat.cast_mul, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hω_ne)]; exact hdvd
      rw [fracChoose_of_not_dvd_right hdvd, fracChoose_of_not_dvd_right hndvd2]

private lemma sum_moebius_divisors_rat (q : ℕ) :
    ∑ ω ∈ q.divisors, (ArithmeticFunction.moebius ω : ℚ) = if q = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℚ ↦ f q)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℚ))
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa using h

/-- General Möbius inversion formula counting primitive periodic orbits of length `l > 0` on
`Digraph.twoArcCirculant n a₁ (a₁ + d)` (`0 < a₁`, `0 < d`, `a₁ + d < n`). -/
theorem card_primitivePeriodicOrbits_twoArcCirculant
    {n a₁ d l : ℕ} [NeZero n] (ha₁ : 0 < a₁) (hd : 0 < d) (hn : a₁ + d < n) (hl : 0 < l) :
    (Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n a₁ (a₁ + d)) //
      γ.length = l ∧ γ.IsPrimitive } : ℚ) =
      ((n : ℚ) / (l : ℚ)) *
        ∑ m ∈ Finset.Icc ⌈((a₁ * l : ℕ) : ℚ) / (n : ℚ)⌉₊
            ⌊(((d + a₁) * l : ℕ) : ℚ) / (n : ℚ)⌋₊,
          ∑ ω ∈ l.divisors with ω ∣ m,
            (ArithmeticFunction.moebius ω : ℚ) *
              (fracChoose (l : ℤ) ω
                (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) (ω * d) : ℚ) := by
  classical
  set D := Digraph.twoArcCirculant n a₁ (a₁ + d)
  have hn_pos : 0 < n := NeZero.pos n
  have hper_m : ∀ (v : ZMod n) (m : ℕ),
      (∑ ω ∈ l.divisors with ω ∣ m,
        (ArithmeticFunction.moebius ω : ℚ) *
          (fracChoose (l : ℤ) ω (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) (ω * d) : ℚ)) =
        (((Finset.univ : Finset { c : Circuit D // c.length = l }).filter
          fun c ↦ c.1.origin = v ∧ c.1.walkSum = m * n ∧ c.1.IsPrimitive).card : ℚ) := by
    intro v m
    let Sm : Finset { c : Circuit D // c.length = l } :=
      Finset.univ.filter fun c ↦ c.1.origin = v ∧ c.1.walkSum = m * n
    have hω_card : ∀ ω ∈ l.divisors.filter (· ∣ m),
        (fracChoose (l : ℤ) ω (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) (ω * d) : ℚ) =
          ∑ c ∈ Sm, if ω ∣ l / c.1.minimalPeriod then (1 : ℚ) else 0 := by
      intro ω hω
      simp only [Finset.mem_filter, Nat.mem_divisors] at hω
      rcases hω with ⟨⟨hωl, _⟩, hωm⟩
      have hω0 : 0 < ω := Nat.pos_of_dvd_of_pos hωl hl
      have hl'_pos : 0 < l / ω := Nat.div_pos (Nat.le_of_dvd hl hωl) hω0
      have hωl' : ω * (l / ω) = l := Nat.mul_div_cancel' hωl
      have hωm' : ω * (m / ω) = m := Nat.mul_div_cancel' hωm
      have hmp_iff : ∀ c : Circuit D, c.length = l → (ω ∣ l / c.minimalPeriod ↔
          c.minimalPeriod ∣ l / ω) := fun c hcl ↦ by
        have hmul : c.minimalPeriod * (l / c.minimalPeriod) = ω * (l / ω) := by
          rw [Nat.mul_div_cancel' (hcl ▸ c.minimalPeriod_dvd_length), hωl']
        constructor
        · rintro ⟨k, hk⟩; refine ⟨k, Nat.eq_of_mul_eq_mul_left hω0 ?_⟩
          calc ω * (l / ω) = c.minimalPeriod * (l / c.minimalPeriod) := hmul.symm
            _ = ω * (c.minimalPeriod * k) := by rw [hk]; ring
        · rintro ⟨k, hk⟩; refine ⟨k, Nat.eq_of_mul_eq_mul_left c.minimalPeriod_pos ?_⟩
          calc c.minimalPeriod * (l / c.minimalPeriod) = ω * (l / ω) := hmul
            _ = c.minimalPeriod * (ω * k) := by rw [hk]; ring
      rw [← fracChoose_scale_twoArc hd hω0 hωl hωm,
        ← card_circuits_origin_walkSum_twoArcCirculant ha₁ hd hn hl'_pos v (m / ω),
        Finset.sum_boole]
      norm_cast
      rw [← Fintype.card_coe (Sm.filter fun c ↦ ω ∣ l / c.1.minimalPeriod)]
      refine Fintype.card_congr
        { toFun := fun ⟨u, hul, huo, huw⟩ ↦
            let c := repeatCircuit ω hω0 u
            have hcl : c.length = l := by rw [repeatCircuit_length, hul, hωl']
            ⟨⟨c, hcl⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [repeatCircuit_origin, huo],
              by rw [repeatCircuit_walkSum, huw, ← Nat.mul_assoc, hωm']⟩,
              (hmp_iff c hcl).mpr (by
                rw [repeatCircuit_minimalPeriod, ← hul]; exact u.minimalPeriod_dvd_length)⟩⟩
          invFun := fun ⟨⟨c, hcl⟩, hmem⟩ ↦
            have h1 := Finset.mem_filter.mp hmem
            have h2 := (Finset.mem_filter.mp h1.1).2
            have hrot := (c.rotate_eq_self_iff (l / ω)).mpr ((hmp_iff c hcl).mp h1.2)
            have hkle : l / ω ≤ c.length := hcl ▸ Nat.div_le_self l ω
            let u := takeCircuit c (l / ω) hl'_pos hkle hrot
            have hrep := repeatCircuit_takeCircuit c hω0 hl'_pos (hωl'.trans hcl.symm) hrot
            ⟨u, takeCircuit_length c (l / ω) hl'_pos hkle hrot,
              by rw [← repeatCircuit_origin ω hω0 u, hrep, h2.1], by
                have hw := repeatCircuit_walkSum ω hω0 u
                rw [hrep, h2.2, ← hωm', Nat.mul_assoc] at hw
                exact (Nat.eq_of_mul_eq_mul_left hω0 hw).symm⟩
          left_inv := fun ⟨u, hul, _, _⟩ ↦ by
            ext1
            have hkle : l / ω ≤ (repeatCircuit ω hω0 u).length := by
              rw [repeatCircuit_length, hul]; exact Nat.le_mul_of_pos_left _ hω0
            have hrot : (repeatCircuit ω hω0 u).vertices.rotate (l / ω) =
                (repeatCircuit ω hω0 u).vertices :=
              hul ▸ (repeatCircuit_rotate_eq_self_iff ω hω0 u u.length).mpr (List.rotate_length _)
            exact takeCircuit_repeatCircuit ω hω0 u hul.symm hl'_pos hkle hrot
          right_inv := fun ⟨⟨c, hcl⟩, hmem⟩ ↦ by
            ext1; ext1
            exact repeatCircuit_takeCircuit c hω0 hl'_pos (hωl'.trans hcl.symm)
              ((c.rotate_eq_self_iff _).mpr ((hmp_iff c hcl).mp (Finset.mem_filter.mp hmem).2)) }
    have hstep1 :
        (∑ ω ∈ l.divisors with ω ∣ m,
          (ArithmeticFunction.moebius ω : ℚ) *
            (fracChoose (l : ℤ) ω (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) (ω * d) : ℚ)) =
          ∑ c ∈ Sm, ∑ ω ∈ l.divisors with ω ∣ m,
            if ω ∣ l / c.1.minimalPeriod then (ArithmeticFunction.moebius ω : ℚ) else 0 := by
      calc _ = ∑ ω ∈ l.divisors with ω ∣ m, ∑ c ∈ Sm,
            (ArithmeticFunction.moebius ω : ℚ) *
              (if ω ∣ l / c.1.minimalPeriod then (1 : ℚ) else 0) :=
            Finset.sum_congr rfl fun ω hω ↦ by rw [hω_card ω hω, Finset.mul_sum]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
            split_ifs <;> simp
    rw [hstep1]
    have hc_moeb : ∀ c ∈ Sm,
        (∑ ω ∈ l.divisors with ω ∣ m,
          if ω ∣ l / c.1.minimalPeriod then (ArithmeticFunction.moebius ω : ℚ) else 0) =
          if c.1.IsPrimitive then 1 else 0 := by
      rintro ⟨c, hcl⟩ hc
      have hc_mem := (Finset.mem_filter.mp hc).2
      set q := l / c.minimalPeriod
      have hmp_dvd_l : c.minimalPeriod ∣ l := hcl ▸ c.minimalPeriod_dvd_length
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hl hmp_dvd_l) c.minimalPeriod_pos
      have hq_mul : q * c.minimalPeriod = l := Nat.div_mul_cancel hmp_dvd_l
      have hq_dvd_m : q ∣ m := by
        let u := takeCircuit c c.minimalPeriod c.minimalPeriod_pos
          c.minimalPeriod_le_length c.rotate_minimalPeriod
        have hrep := repeatCircuit_takeCircuit c hq_pos c.minimalPeriod_pos
          (hq_mul.trans hcl.symm) c.rotate_minimalPeriod
        have hws := repeatCircuit_walkSum q hq_pos u
        obtain ⟨k, hk⟩ := circuit_walkSum_mod_eq_zero u
        rw [hrep, hc_mem.2, hk, ← Nat.mul_assoc] at hws
        exact ⟨k, Nat.eq_of_mul_eq_mul_right hn_pos hws⟩
      rw [← Finset.sum_filter]
      have hdiv_eq : ((l.divisors.filter (· ∣ m)).filter (· ∣ q)) = q.divisors := by
        ext ω; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨_, hωq⟩ ↦ ⟨hωq, hq_pos.ne'⟩, fun ⟨hωq, _⟩ ↦
          ⟨⟨⟨dvd_trans hωq ⟨_, hq_mul.symm⟩, hl.ne'⟩, dvd_trans hωq hq_dvd_m⟩, hωq⟩⟩
      rw [hdiv_eq, sum_moebius_divisors_rat]
      have hq1_iff : q = 1 ↔ c.IsPrimitive := by
        rw [c.isPrimitive_iff_minimalPeriod_eq]
        refine ⟨fun hq1 ↦ ?_, fun hmp ↦ by dsimp only [q]; rw [hmp, hcl, Nat.div_self hl]⟩
        rw [hcl, ← hq_mul, hq1, one_mul]
      simp [hq1_iff]
    rw [Finset.sum_congr rfl hc_moeb, Finset.sum_boole]
    congr 2; ext c; simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  let Mset := Finset.Icc ⌈((a₁ * l : ℕ) : ℚ) / (n : ℚ)⌉₊
    ⌊(((d + a₁) * l : ℕ) : ℚ) / (n : ℚ)⌋₊
  set S_inner : ℚ := ∑ m ∈ Mset, ∑ ω ∈ l.divisors with ω ∣ m,
    (ArithmeticFunction.moebius ω : ℚ) *
      (fracChoose (l : ℤ) ω (((m * n : ℕ) : ℤ) - ((a₁ * l : ℕ) : ℤ)) (ω * d) : ℚ)
  have hsum_v : ∀ v : ZMod n, S_inner =
      (((Finset.univ : Finset { c : Circuit D // c.length = l }).filter
        fun c ↦ c.1.origin = v ∧ c.1.IsPrimitive).card : ℚ) := by
    intro v; dsimp only [S_inner]; simp_rw [hper_m v, ← Nat.cast_sum]; congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext c
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, _, hc1, _, hc3⟩ ↦ ⟨hc1, hc3⟩, fun ⟨horig, hprim⟩ ↦ ?_⟩
      obtain ⟨m, hm⟩ := circuit_walkSum_mod_eq_zero c.1
      refine ⟨m, ?_, horig, hm, hprim⟩
      have hlist_bounds : ∀ L : List (Bond D),
          a₁ * L.length ≤ (L.map Bond.arc).sum ∧ (L.map Bond.arc).sum ≤ (d + a₁) * L.length := by
        intro L; induction L with
        | nil => simp
        | cons b bs ih =>
          rcases ih with ⟨ih1, ih2⟩
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          rcases bond_arc_twoArcCirculant (by omega) hn b with hb | hb <;> rw [hb] <;>
            constructor <;> linarith
      have hbnds := hlist_bounds c.1.bonds
      rw [← Circuit.walkSum_def, c.1.length_bonds, c.2, hm] at hbnds
      have hn_pos_q : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
      rw [Finset.mem_Icc, Nat.ceil_le,
        Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) hn_pos_q.le),
        div_le_iff₀ hn_pos_q, le_div_iff₀ hn_pos_q]
      exact ⟨by exact_mod_cast hbnds.1, by exact_mod_cast hbnds.2⟩
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_left.mpr fun c hc1 hc2 ↦ hne <|
        Nat.eq_of_mul_eq_mul_right hn_pos
          ((Finset.mem_filter.mp hc1).2.2.1.symm.trans (Finset.mem_filter.mp hc2).2.2.1)
  have htotal : (n : ℚ) * S_inner =
      (Fintype.card { c : Circuit D // c.length = l ∧ c.IsPrimitive } : ℚ) := by
    have hcard_zmod : (n : ℚ) * S_inner = ∑ _v : ZMod n, S_inner := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hcard_zmod, Finset.sum_congr rfl fun v _ ↦ hsum_v v, ← Nat.cast_sum]; congr 1
    rw [← Finset.card_biUnion]
    · have heq_set : Finset.univ.biUnion
          (fun v : ZMod n ↦ (Finset.univ : Finset { c : Circuit D // c.length = l }).filter
            fun c ↦ c.1.origin = v ∧ c.1.IsPrimitive) =
          (Finset.univ : Finset { c : Circuit D // c.length = l }).filter (·.1.IsPrimitive) := by
        ext c; simp
      rw [heq_set, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨c, hcl⟩, hmem⟩ ↦ ⟨c, hcl, (Finset.mem_filter.mp hmem).2⟩,
          invFun := fun ⟨c, hcl, hprim⟩ ↦ ⟨⟨c, hcl⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hprim⟩⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun c hc1 hc2 ↦ hne <|
        (Finset.mem_filter.mp hc1).2.1.symm.trans (Finset.mem_filter.mp hc2).2.1
  have hl_ne_q : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  rw [card_primitiveCircuits_eq_length_mul_card_primitivePeriodicOrbits hl, Nat.cast_mul] at htotal
  calc (Fintype.card { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive } : ℚ)
      = ((l : ℚ) * (Fintype.card { γ : PeriodicOrbit D //
          γ.length = l ∧ γ.IsPrimitive } : ℚ)) / (l : ℚ) :=
        (mul_div_cancel_left₀ _ hl_ne_q).symm
    _ = ((n : ℚ) * S_inner) / (l : ℚ) := by rw [← htotal]
    _ = ((n : ℚ) / (l : ℚ)) * S_inner := (div_mul_eq_mul_div _ _ _).symm

end GeneralMoebius

/-! ### 6. First Family `C_n^+(1, 2)` and Second Family `C_n^+(1, 3)` -/

section Families

private lemma ceil_div_eq_one_of_pos_le {n l : ℕ} (hl0 : 0 < l) (hln : l ≤ n) :
    ⌈(l : ℚ) / (n : ℚ)⌉₊ = 1 := by
  have hn0 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hl0 hln)
  exact le_antisymm ((Nat.ceil_le).mpr (by rw [Nat.cast_one, div_le_one hn0]; exact_mod_cast hln))
    (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hl0) hn0)))

private lemma divisors_filter_dvd_one {l : ℕ} (hl0 : 0 < l) :
    l.divisors.filter (· ∣ 1) = {1} := by
  ext ω; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, Finset.mem_singleton]
  exact ⟨And.right, fun h ↦ ⟨⟨h ▸ one_dvd l, hl0.ne'⟩, h⟩⟩

private lemma divisors_filter_dvd_prime {l p : ℕ} (hl0 : 0 < l) (hp : p.Prime) :
    l.divisors.filter (· ∣ p) = if p ∣ l then {1, p} else {1} := by
  ext ω; split_ifs with hpl
  · simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hωp⟩ ↦ (Nat.dvd_prime hp).mp hωp, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨⟨one_dvd l, hl0.ne'⟩, one_dvd p⟩
    · exact ⟨⟨hpl, hl0.ne'⟩, dvd_rfl⟩
  · simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hωl, _⟩, hωp⟩ ↦ ?_, fun h ↦ ⟨⟨h ▸ one_dvd l, hl0.ne'⟩, h ▸ one_dvd p⟩⟩
    rcases (Nat.dvd_prime hp).mp hωp with rfl | rfl <;> [rfl; exact (hpl hωl).elim]

/-- Closed-form count of primitive periodic orbits of length `0 < l ≤ n` on the first family
`C_n^+(1, 2)` (`2 < n`). -/
theorem card_primitivePeriodicOrbits_firstFamily
    {n l : ℕ} [NeZero n] (hn : 2 < n) (hl0 : 0 < l) (hln : l ≤ n) :
    (Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2) //
      γ.length = l ∧ γ.IsPrimitive } : ℚ) =
      if l < n then ((n : ℚ) / (l : ℚ)) * (Nat.choose l (n - l) : ℚ)
      else if Odd n then 2 else 1 := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hgen := card_primitivePeriodicOrbits_twoArcCirculant
    (n := n) (a₁ := 1) (d := 1) (l := l) Nat.one_pos Nat.one_pos hn hl0
  change (Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2) //
    γ.length = l ∧ γ.IsPrimitive } : ℚ) = _ at hgen
  rw [hgen]
  have hceil : ⌈((1 * l : ℕ) : ℚ) / (n : ℚ)⌉₊ = 1 := by
    simpa using ceil_div_eq_one_of_pos_le hl0 hln
  rw [hceil]
  rcases lt_or_eq_of_le hln with hlt | rfl
  · simp only [hlt, ↓reduceIte]
    by_cases h2l : 2 * l < n
    · have hfl : ⌊(((1 + 1) * l : ℕ) : ℚ) / (n : ℚ)⌋₊ = 0 := by
        rw [Nat.floor_eq_zero, div_lt_one hn_pos]; exact_mod_cast h2l
      rw [hfl, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · have hfl : ⌊(((1 + 1) * l : ℕ) : ℚ) / (n : ℚ)⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hn_pos.le), Nat.cast_one,
          le_div_iff₀ hn_pos, one_mul, div_lt_iff₀ hn_pos]
        exact ⟨by exact_mod_cast (show n ≤ (1 + 1) * l by omega),
          by exact_mod_cast (show (1 + 1) * l < 2 * n by omega)⟩
      have hfc : fracChoose (l : ℤ) 1 (((1 * n : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (1 * 1) =
          Nat.choose l (n - l) := by
        have hsub : ((1 * n : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ) = ((n - l : ℕ) : ℤ) := by omega
        rw [hsub, Nat.mul_one, fracChoose_one_one_nat]
      rw [hfl, Finset.Icc_self, Finset.sum_singleton, divisors_filter_dvd_one hl0,
        Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, hfc]
      simp
  · simp only [lt_irrefl, ↓reduceIte]
    have hfl : ⌊(((1 + 1) * l : ℕ) : ℚ) / (l : ℚ)⌋₊ = 2 := by
      rw [show (1 + 1) * l = 2 * l by ring, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_right₀ _ hn_pos.ne']; norm_num
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hfc1 : fracChoose (l : ℤ) 1 (((1 * l : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (1 * 1) = 1 := by
      rw [sub_self, Nat.mul_one, ← Nat.cast_zero, fracChoose_one_one_nat, Nat.choose_zero_right]
    have hfc21 : fracChoose (l : ℤ) 1 (((2 * l : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (1 * 1) = 1 := by
      have hsub : ((2 * l : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ) = (l : ℤ) := by push_cast; ring
      rw [hsub, Nat.mul_one, fracChoose_one_one_nat, Nat.choose_self]
    rw [hfl, div_self hn_pos.ne', one_mul, hIcc, Finset.sum_pair (by decide),
      divisors_filter_dvd_one hl0, divisors_filter_dvd_prime hl0 Nat.prime_two]
    by_cases hodd : Odd l
    · have hnot2 : ¬ 2 ∣ l := fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
      simp only [hodd, hnot2, ↓reduceIte, Finset.sum_singleton,
        ArithmeticFunction.moebius_apply_one, hfc1, hfc21]; norm_num
    · have heven : 2 ∣ l := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      have hfc22 : fracChoose (l : ℤ) 2 (((2 * l : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (2 * 1) = 1 := by
        obtain ⟨k, rfl⟩ := heven
        have hsub : ((2 * (2 * k) : ℕ) : ℤ) - ((1 * (2 * k) : ℕ) : ℤ) = ((k * 2 : ℕ) : ℤ) := by
          push_cast; ring
        have hl_eq : ((2 * k : ℕ) : ℤ) = ((k * 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hsub, hl_eq, Nat.mul_one, fracChoose_mul_nat (by decide) (by decide), Nat.choose_self]
      simp only [hodd, heven, ↓reduceIte]
      rw [Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        ArithmeticFunction.moebius_apply_one,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two, hfc1, hfc21, hfc22]
      norm_num

/-- On `C_n^+(1, 2)` (`2 < n`), there are no primitive periodic orbits of positive length `l`
satisfying `2 * l < n`. -/
theorem card_primitivePeriodicOrbits_firstFamily_eq_zero_of_two_mul_lt
    {n l : ℕ} [NeZero n] (hn : 2 < n) (hl0 : 0 < l) (hlt : 2 * l < n) :
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 2) //
      γ.length = l ∧ γ.IsPrimitive } = 0 := by
  have hln : l < n := by omega
  have hq := card_primitivePeriodicOrbits_firstFamily hn hl0 hln.le
  simp only [hln, ↓reduceIte, Nat.choose_eq_zero_of_lt (by omega : l < n - l),
    Nat.cast_zero, mul_zero] at hq
  exact Nat.cast_eq_zero.mp hq

/-- On `C_n^+(1, 3)` with `3 < n` and `¬ 3 ∣ n`, there is exactly `1` primitive periodic orbit of
length `n` and walk sum `3 * n`. -/
theorem card_primitivePeriodicOrbits_secondFamily_walkSum_three_mul
    {n : ℕ} [NeZero n] (hn : 3 < n) (h3 : ¬ 3 ∣ n) :
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 3) //
      γ.length = n ∧ γ.IsPrimitive ∧ γ.walkSum = 3 * n } = 1 := by
  set D := Digraph.twoArcCirculant n 1 3
  have hcop : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
  let c₀ : Circuit D :=
    { vertices := List.ofFn fun i : Fin n ↦ ((i.1 : ZMod n) * 3)
      nonempty := fun h ↦ (by omega : 0 < n).ne' (by simpa using congrArg List.length h)
      chain := List.isChain_ofFn.mpr fun i _ ↦
        (Digraph.twoArcCirculant_adj_iff n 1 3 _ _).mpr (Or.inr (by push_cast; ring))
      closed := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem]
        simp only [List.length_ofFn, List.getElem_ofFn, Nat.cast_zero, zero_mul]
        rw [Digraph.twoArcCirculant_adj_iff]
        right
        have h1 : ((n - 1 : ℕ) : ZMod n) = -1 := eq_neg_of_add_eq_zero_left <| by
          have : ((n - 1 + 1 : ℕ) : ZMod n) = 0 := by
            rw [Nat.sub_add_cancel (by omega)]; exact ZMod.natCast_self n
          simpa using this
        rw [h1]; ring }
  have hc₀_len : c₀.length = n := by simp [c₀, Circuit.length_def]
  have hc₀_ws : c₀.walkSum = 3 * n := by
    rw [circuit_walkSum_eq_sum_fin]
    have harc : ∀ i : Fin c₀.length, (c₀.bondAt i).arc = 3 := fun i ↦ by
      have hi_lt : i.1 < n := by have := i.2; omega
      rw [Bond.arc_def, Circuit.bondAt_origin, Circuit.bondAt_term]
      by_cases hi : i.1 + 1 < n
      · have hmod : (i.1 + 1) % c₀.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]; dsimp only [c₀]; simp only [List.getElem_ofFn]
        have hsub : ((i.1 + 1 : ℕ) : ZMod n) * 3 - (i.1 : ZMod n) * 3 = (3 : ℕ) := by
          push_cast; ring
        rw [hsub, ZMod.val_natCast_of_lt hn]
      · have hi_eq : i.1 = n - 1 := by omega
        have hmod : (i.1 + 1) % c₀.length = 0 := by
          have : i.1 + 1 = c₀.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod]; dsimp only [c₀]
        simp only [List.getElem_ofFn, Nat.cast_zero, zero_mul, zero_sub]
        have h1 : ((i.1 : ZMod n) * 3) = -(3 : ZMod n) := eq_neg_of_add_eq_zero_left <| by
          have : ((i.1 + 1 : ℕ) : ZMod n) * 3 = 0 := by
            rw [hi_eq, Nat.sub_add_cancel (by omega), ZMod.natCast_self, zero_mul]
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at this; exact this
        rw [h1, neg_neg, show (3 : ZMod n) = ((3 : ℕ) : ZMod n) from Nat.cast_ofNat.symm,
          ZMod.val_natCast_of_lt hn]
    simp_rw [harc]; simp [hc₀_len, mul_comm]
  have hc₀_prim : c₀.IsPrimitive := by
    intro d hd hlt hrot
    have h0 := congrArg (fun l ↦ l[0]?) hrot
    have hd_lt : d < n := by omega
    have h0_lt : 0 < n := by omega
    simp only [c₀, List.getElem?_rotate, zero_add, List.length_ofFn, Nat.mod_eq_of_lt hd_lt,
      List.getElem?_ofFn, hd_lt, h0_lt, ↓reduceDIte, Option.some.injEq, Nat.cast_zero,
      zero_mul] at h0
    have hdvd : n ∣ 3 * d := (ZMod.natCast_eq_zero_iff (3 * d) n).mp
      (by push_cast; rw [mul_comm]; exact h0)
    exact absurd (Nat.le_of_dvd hd (hcop.symm.dvd_of_dvd_mul_left hdvd)) (by omega)
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨PeriodicOrbit.mk c₀, hc₀_len, hc₀_prim, by rw [PeriodicOrbit.walkSum_mk]; exact hc₀_ws⟩, ?_⟩
  rintro ⟨γ, hlen, _, hws⟩
  induction γ using PeriodicOrbit.ind with | h c =>
  rw [PeriodicOrbit.length_mk] at hlen; rw [PeriodicOrbit.walkSum_mk] at hws
  ext1; symm; rw [PeriodicOrbit.mk_eq_mk]
  have hcard_v : Fintype.card { x : Circuit D //
      x.length = n ∧ x.origin = c.origin ∧ x.walkSum = 3 * n } = 1 := by
    have h1 := card_circuits_origin_walkSum_twoArcCirculant
      (n := n) (a₁ := 1) (d := 2) Nat.one_pos (by decide) hn (by omega : 0 < n) c.origin 3
    have hfc : fracChoose (n : ℤ) 1 (((3 * n : ℕ) : ℤ) - ((1 * n : ℕ) : ℤ)) 2 = 1 := by
      have hsub : ((3 * n : ℕ) : ℤ) - ((1 * n : ℕ) : ℤ) = ((n * 2 : ℕ) : ℤ) := by push_cast; ring
      have hn1 : (n : ℤ) = ((n * 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hsub, hn1, fracChoose_mul_nat (by decide) (by decide), Nat.choose_self]
    rw [hfc] at h1; exact h1
  have hsurj : Function.Surjective (fun k : ZMod n ↦ k * 3) := by
    refine (Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_).2
    have hdiff : (x - y) * 3 = 0 := by rw [sub_mul, hxy, sub_self]
    have hdvd : n ∣ 3 * (x - y).val := (ZMod.natCast_eq_zero_iff _ n).mp
      (by rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]; exact hdiff)
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp
      (Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hdvd) (ZMod.val_lt _)))
  obtain ⟨k, hk⟩ := hsurj c.origin
  let ck := c₀.rotate k.val
  have hck_orig : ck.origin = c.origin := by
    rw [Circuit.origin_def, List.head_eq_getElem]
    have hmod : k.val % c₀.vertices.length = k.val :=
      Nat.mod_eq_of_lt (by rw [← c₀.length_def, hc₀_len]; exact ZMod.val_lt k)
    dsimp only [ck]; simp only [Circuit.vertices_rotate, List.getElem_rotate, zero_add, hmod]
    dsimp only [c₀]; simp only [List.getElem_ofFn, ZMod.natCast_zmod_val, hk]
  have heq_sub : (⟨ck, by simp [ck, hc₀_len], hck_orig, by simp [ck, hc₀_ws]⟩ :
      { x : Circuit D // x.length = n ∧ x.origin = c.origin ∧ x.walkSum = 3 * n }) =
      ⟨c, hlen, rfl, hws⟩ := Fintype.card_le_one_iff.mp hcard_v.le _ _
  exact ⟨k.val, congrArg (fun x ↦ x.1.vertices) heq_sub⟩

/-- On `C_n^+(1, 3)` (`3 < n`), `l` times the number of primitive periodic orbits of length `l > 0`
and walk sum `n` equals `n * fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2`. -/
theorem card_primitivePeriodicOrbits_secondFamily_walkSum_eq
    {n l : ℕ} [NeZero n] (hn : 3 < n) (hl : 0 < l) :
    l * Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 3) //
      γ.length = l ∧ γ.IsPrimitive ∧ γ.walkSum = n } =
      n * fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 := by
  classical
  set D := Digraph.twoArcCirculant n 1 3
  let C_ws := { c : { c : Circuit D // c.length = l ∧ c.IsPrimitive } // c.1.walkSum = n }
  let P_ws := { γ : PeriodicOrbit D // γ.length = l ∧ γ.IsPrimitive ∧ γ.walkSum = n }
  let proj : C_ws → P_ws := fun c ↦
    ⟨PeriodicOrbit.mk c.1.1, c.1.2.1, c.1.2.2, by rw [PeriodicOrbit.walkSum_mk]; exact c.2⟩
  have hfiber : ∀ γ : P_ws, Fintype.card { c : C_ws // proj c = γ } = l := fun γ ↦ by
    obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep γ.1
    have hc₀' : PeriodicOrbit.mk c₀ = γ.1 := hc₀
    have hc₀len : c₀.length = l := by rw [← PeriodicOrbit.length_mk c₀, hc₀']; exact γ.2.1
    have hc₀prim : c₀.IsPrimitive := by rw [← PeriodicOrbit.isPrimitive_mk c₀, hc₀']; exact γ.2.2.1
    have hc₀ws : c₀.walkSum = n := by rw [← PeriodicOrbit.walkSum_mk c₀, hc₀']; exact γ.2.2.2
    let f : Fin l → { c : C_ws // proj c = γ } := fun k ↦
      ⟨⟨⟨c₀.rotate k.1, ⟨by simp [hc₀len], (c₀.isPrimitive_rotate_iff k.1).mpr hc₀prim⟩⟩,
        by simp [hc₀ws]⟩, Subtype.ext (by dsimp only [proj]; rw [PeriodicOrbit.mk_rotate, hc₀'])⟩
    refine (Fintype.card_of_bijective (f := f)
      ⟨fun i j hij ↦ ?_, fun ⟨⟨⟨c, _, _⟩, _⟩, hproj⟩ ↦ ?_⟩).symm.trans (Fintype.card_fin l)
    · have hv : c₀.vertices.rotate i.1 = c₀.vertices.rotate j.1 :=
        congrArg (fun x ↦ x.1.1.1.vertices) hij
      rcases le_total i.1 j.1 with hle | hle
      · have hrot0 : (c₀.vertices.rotate (j.1 - i.1)).rotate i.1 = c₀.vertices.rotate i.1 := by
          rw [List.rotate_rotate, Nat.sub_add_cancel hle, ← hv]
        have hrot := List.rotate_injective i.1 hrot0
        by_contra hne; exact hc₀prim (j.1 - i.1) (by omega) (by rw [hc₀len]; omega) hrot
      · have hrot0 : (c₀.vertices.rotate (i.1 - j.1)).rotate j.1 = c₀.vertices.rotate j.1 := by
          rw [List.rotate_rotate, Nat.sub_add_cancel hle, hv]
        have hrot := List.rotate_injective j.1 hrot0
        by_contra hne; exact hc₀prim (i.1 - j.1) (by omega) (by rw [hc₀len]; omega) hrot
    · have hmk_eq : PeriodicOrbit.mk c₀ = PeriodicOrbit.mk c :=
        hc₀'.trans (congrArg Subtype.val hproj).symm
      obtain ⟨k, hk_le, hk_eq⟩ := List.isRotated_iff_mod.mp (PeriodicOrbit.mk_eq_mk.mp hmk_eq)
      rw [← c₀.length_def, hc₀len] at hk_le
      by_cases hk_lt : k < l
      · exact ⟨⟨k, hk_lt⟩, Subtype.ext (Subtype.ext (Subtype.ext (Circuit.ext hk_eq)))⟩
      · refine ⟨⟨0, hl⟩, Subtype.ext (Subtype.ext (Subtype.ext (Circuit.ext ?_)))⟩
        have hkl : k = l := by omega
        change (c₀.rotate 0).vertices = c.vertices
        rw [Circuit.vertices_rotate, List.rotate_zero, ← hk_eq, hkl, ← hc₀len,
          c₀.length_def, List.rotate_length]
  have hcard_C : Fintype.card C_ws = l * Fintype.card P_ws := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm, Fintype.card_sigma]
    simp [hfiber, mul_comm]
  rw [← hcard_C]
  let e_orig : C_ws ≃ Σ v : ZMod n,
      { c : Circuit D // c.length = l ∧ c.origin = v ∧ c.walkSum = 1 * n } :=
    { toFun := fun ⟨⟨c, hcl, _⟩, hws⟩ ↦ ⟨c.origin, ⟨c, hcl, rfl, by rw [one_mul]; exact hws⟩⟩,
      invFun := fun ⟨_, ⟨c, hcl, _, hws⟩⟩ ↦
        ⟨⟨c, hcl, circuit_isPrimitive_of_walkSum_eq c (by simpa using hws)⟩, by simpa using hws⟩,
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨v, ⟨c, hcl, horig, hws⟩⟩ ↦ by cases horig; rfl }
  rw [Fintype.card_congr e_orig, Fintype.card_sigma]
  have hcard_v : ∀ v : ZMod n,
      Fintype.card { c : Circuit D // c.length = l ∧ c.origin = v ∧ c.walkSum = 1 * n } =
        fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 := fun v ↦ by
    have h1 := card_circuits_origin_walkSum_twoArcCirculant
      (n := n) (a₁ := 1) (d := 2) Nat.one_pos (by decide) hn hl v 1
    simpa only [one_mul] using h1
  simp_rw [hcard_v]; simp

private lemma secondFamily_term_two (n l : ℕ) (hl0 : 0 < l) :
    (∑ ω ∈ l.divisors with ω ∣ 2,
      (ArithmeticFunction.moebius ω : ℚ) *
        (fracChoose (l : ℤ) ω (((2 * n : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (ω * 2) : ℚ)) =
      (fracChoose (l : ℤ) 1 (2 * (n : ℤ) - (l : ℤ)) 2 : ℚ) -
        (fracChoose (l : ℤ) 2 (2 * (n : ℤ) - (l : ℤ)) 4 : ℚ) := by
  have hsub : (((2 * n : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) = 2 * (n : ℤ) - (l : ℤ) := by
    push_cast; ring
  rw [hsub, divisors_filter_dvd_prime hl0 Nat.prime_two]
  split_ifs with h2l
  · rw [Finset.sum_pair (by decide), ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]; norm_num; ring
  · rw [Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      fracChoose_of_not_dvd_left (aDen := 2) (by exact_mod_cast h2l)]; norm_num

private lemma fracChoose_eq_zero_of_three_mul_lt {n l m ω : ℕ} (hgt : 3 * l < m * n) :
    fracChoose (l : ℤ) ω (((m * n : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (ω * 2) = 0 := by
  by_contra hne
  rcases fracChoose_pos_iff.mp (Nat.pos_of_ne_zero hne) with ⟨_, _, hdω, hdb, _, hb0, hle⟩
  set X := (((m * n : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ))
  have hX_nat : X.toNat = m * n - l := by
    have : X = ((m * n - l : ℕ) : ℤ) := by dsimp only [X]; omega
    rw [this, Int.toNat_natCast]
  have hω_dvd_l : ω ∣ l := Int.ofNat_dvd.mp hdω
  have h2ω_dvd : (ω * 2) ∣ (m * n - l) := by
    rw [← hX_nat, ← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hb0]; exact hdb
  rw [Int.toNat_natCast, hX_nat] at hle
  have hmul_le := Nat.mul_le_mul_left (ω * 2) hle
  rw [Nat.mul_div_cancel' h2ω_dvd, show ω * 2 * (l / ω) = 2 * (ω * (l / ω)) by ring,
    Nat.mul_div_cancel' hω_dvd_l] at hmul_le
  omega

/-- Closed-form count of primitive periodic orbits of length `0 < l ≤ n` on the second family
`C_n^+(1, 3)` (`3 < n`). -/
theorem card_primitivePeriodicOrbits_secondFamily
    {n l : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l) (hln : l ≤ n) :
    (Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 3) //
      γ.length = l ∧ γ.IsPrimitive } : ℚ) =
      if l < n then
        ((n : ℚ) / (l : ℚ)) *
          ((fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℚ) +
           (fracChoose (l : ℤ) 1 (2 * (n : ℤ) - (l : ℤ)) 2 : ℚ) -
           (fracChoose (l : ℤ) 2 (2 * (n : ℤ) - (l : ℤ)) 4 : ℚ))
      else if 3 ∣ n then
        (fracChoose (l : ℤ) 1 (l : ℤ) 2 : ℚ) -
          (fracChoose (l : ℤ) 2 (l : ℤ) 4 : ℚ) + 1
      else
        (fracChoose (l : ℤ) 1 (l : ℤ) 2 : ℚ) -
          (fracChoose (l : ℤ) 2 (l : ℤ) 4 : ℚ) + 2 := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hgen := card_primitivePeriodicOrbits_twoArcCirculant
    (n := n) (a₁ := 1) (d := 2) (l := l) Nat.one_pos (by decide) hn hl0
  change (Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant n 1 3) //
    γ.length = l ∧ γ.IsPrimitive } : ℚ) = _ at hgen
  rw [hgen]
  have hceil : ⌈((1 * l : ℕ) : ℚ) / (n : ℚ)⌉₊ = 1 := by
    simpa using ceil_div_eq_one_of_pos_le hl0 hln
  rw [hceil]
  rcases lt_or_eq_of_le hln with hlt | rfl
  · simp only [hlt, ↓reduceIte]
    set b := ⌊(((2 + 1) * l : ℕ) : ℚ) / (n : ℚ)⌋₊
    have hb_le : b ≤ 2 := by
      have hlt3 : (((2 + 1) * l : ℕ) : ℚ) / (n : ℚ) < 3 := by
        rw [div_lt_iff₀ hn_pos]; exact_mod_cast (show (2 + 1) * l < 3 * n by omega)
      by_contra hgt
      have hb3 : (3 : ℚ) ≤ (b : ℚ) := by
        rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num]
        exact Nat.cast_le.mpr (by omega)
      have hge3 : (3 : ℚ) ≤ (((2 + 1) * l : ℕ) : ℚ) / (n : ℚ) :=
        le_trans hb3 (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hn_pos.le))
      linarith
    have hsub_set : Finset.Icc 1 b ⊆ ({1, 2} : Finset ℕ) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hzero_outside : ∀ m ∈ ({1, 2} : Finset ℕ), m ∉ Finset.Icc 1 b →
        (∑ ω ∈ l.divisors with ω ∣ m,
          (ArithmeticFunction.moebius ω : ℚ) *
            (fracChoose (l : ℤ) ω (((m * n : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (ω * 2) : ℚ)) = 0 := by
      intro m hm hnot
      have hgt_b : b < m := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rw [Finset.mem_Icc] at hnot; omega
      have hgt_q : (((2 + 1) * l : ℕ) : ℚ) / (n : ℚ) < (m : ℚ) := by
        have hbm : ((b + 1 : ℕ) : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hgt_b
        push_cast at hbm
        exact (Nat.lt_floor_add_one _).trans_le hbm
      rw [div_lt_iff₀ hn_pos] at hgt_q
      have hgt_nat : 3 * l < m * n := by
        have : (2 + 1) * l < m * n := by exact_mod_cast hgt_q
        omega
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      rw [fracChoose_eq_zero_of_three_mul_lt hgt_nat, Nat.cast_zero, mul_zero]
    rw [Finset.sum_subset hsub_set hzero_outside, Finset.sum_pair (by decide),
      secondFamily_term_two n l hl0, divisors_filter_dvd_one hl0, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one]
    have hsub1 : (((1 * n : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) = (n : ℤ) - (l : ℤ) := by
      push_cast; ring
    rw [hsub1, show 1 * 2 = 2 from rfl, Int.cast_one, one_mul]; ring
  · simp only [lt_irrefl, ↓reduceIte]
    have hfl : ⌊(((2 + 1) * l : ℕ) : ℚ) / (l : ℚ)⌋₊ = 3 := by
      rw [show (2 + 1) * l = 3 * l by ring, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_right₀ _ hn_pos.ne']; norm_num
    have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    have hfc1 : fracChoose (l : ℤ) 1 (((1 * l : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (1 * 2) = 1 := by
      rw [sub_self, Nat.one_mul, show (0 : ℤ) = ((0 * 2 : ℕ) : ℤ) by simp,
        show (l : ℤ) = ((l * 1 : ℕ) : ℤ) by simp, fracChoose_mul_nat (by decide) (by decide),
        Nat.choose_zero_right]
    have hfc31 : fracChoose (l : ℤ) 1 (((3 * l : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (1 * 2) = 1 := by
      have hsub : ((3 * l : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ) = ((l * 2 : ℕ) : ℤ) := by push_cast; ring
      have hl1 : (l : ℤ) = ((l * 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hsub, hl1, Nat.one_mul, fracChoose_mul_nat (by decide) (by decide), Nat.choose_self]
    have h2l_sub : 2 * (l : ℤ) - (l : ℤ) = (l : ℤ) := by ring
    rw [hfl, div_self hn_pos.ne', one_mul, hIcc,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      secondFamily_term_two l l hl0, h2l_sub, divisors_filter_dvd_one hl0,
      divisors_filter_dvd_prime hl0 Nat.prime_three]
    split_ifs with h3n
    · have hfc33 : fracChoose (l : ℤ) 3 (((3 * l : ℕ) : ℤ) - ((1 * l : ℕ) : ℤ)) (3 * 2) = 1 := by
        obtain ⟨k, rfl⟩ := h3n
        have hsub : ((3 * (3 * k) : ℕ) : ℤ) - ((1 * (3 * k) : ℕ) : ℤ) = ((k * 6 : ℕ) : ℤ) := by
          push_cast; ring
        have hl3 : ((3 * k : ℕ) : ℤ) = ((k * 3 : ℕ) : ℤ) := by push_cast; ring
        rw [hsub, hl3, show 3 * 2 = 6 by rfl, fracChoose_mul_nat (by decide) (by decide),
          Nat.choose_self]
      rw [Finset.sum_singleton, Finset.sum_pair (by decide), hfc1, hfc31, hfc33,
        ArithmeticFunction.moebius_apply_one,
        ArithmeticFunction.moebius_apply_prime Nat.prime_three]; norm_num; ring
    · rw [Finset.sum_singleton, Finset.sum_singleton, hfc1, hfc31,
        ArithmeticFunction.moebius_apply_one]; norm_num; ring

end Families

/-! ### 7. Appendix A Concrete Verification Witnesses -/

/-- Concrete verification of primitive periodic orbit counts from Appendix A across `C_5^+(1, 2)`
(including `l = 6 > n`), `C_6^+(1, 3)`, `C_7^+(1, 4)`, and disconnected `C_6^+(2, 4)` together
with `¬ (Digraph.twoArcCirculant 6 2 4).IsStronglyConnected`. -/
theorem appendixA_primitivePeriodicOrbit_counts :
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 5 1 2) //
      γ.length = 3 ∧ γ.IsPrimitive } = 5 ∧
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 5 1 2) //
      γ.length = 5 ∧ γ.IsPrimitive } = 2 ∧
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 5 1 2) //
      γ.length = 6 ∧ γ.IsPrimitive } = 10 ∧
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 6 1 3) //
      γ.length = 4 ∧ γ.IsPrimitive } = 6 ∧
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 6 1 3) //
      γ.length = 6 ∧ γ.IsPrimitive } = 21 ∧
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 7 1 4) //
      γ.length = 5 ∧ γ.IsPrimitive } = 14 ∧
    Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 6 2 4) //
      γ.length = 2 ∧ γ.IsPrimitive } = 6 ∧
    ¬ (Digraph.twoArcCirculant 6 2 4).IsStronglyConnected := by
  have hq : ∀ {a b : ℕ}, (a : ℚ) = (b : ℚ) → a = b := fun h ↦ Nat.cast_inj.mp h
  refine ⟨hq ?_, hq ?_, hq ?_, hq ?_, hq ?_, hq ?_, hq ?_, ?_⟩
  · rw [card_primitivePeriodicOrbits_firstFamily (by decide) (by decide) (by decide)]
    norm_num [Nat.choose]
  · rw [card_primitivePeriodicOrbits_firstFamily (by decide) (by decide) (by decide)]
    have hodd : Odd 5 := ⟨2, rfl⟩; simp only [lt_irrefl, ↓reduceIte, hodd]; norm_num
  · have hgen := card_primitivePeriodicOrbits_twoArcCirculant
      (n := 5) (a₁ := 1) (d := 1) (l := 6) (by decide) (by decide) (by decide) (by decide)
    change (Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 5 1 2) //
      γ.length = 6 ∧ γ.IsPrimitive } : ℚ) = _ at hgen; rw [hgen]
    have hIcc : Finset.Icc ⌈((1 * 6 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)⌉₊
        ⌊(((1 + 1) * 6 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)⌋₊ = {2} := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_singleton]
      rw [Nat.ceil_le, Nat.le_floor_iff (by norm_num)]; constructor <;> intro hm
      · have h1' : 1 * 6 ≤ m * 5 := by exact_mod_cast (div_le_iff₀ (by norm_num)).mp hm.1
        have h2' : m * 5 ≤ (1 + 1) * 6 := by exact_mod_cast (le_div_iff₀ (by norm_num)).mp hm.2
        omega
      · subst hm; norm_num
    rw [hIcc, Finset.sum_singleton, divisors_filter_dvd_prime (by decide) Nat.prime_two]
    simp only [show (2 : ℕ) ∣ 6 by decide, ↓reduceIte, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose]
  · rw [card_primitivePeriodicOrbits_secondFamily (by decide) (by decide) (by decide)]
    simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose]
  · rw [card_primitivePeriodicOrbits_secondFamily (by decide) (by decide) (by decide)]
    simp only [show (3 : ℕ) ∣ 6 by decide, lt_irrefl, ↓reduceIte,
      fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose]
  · have hgen := card_primitivePeriodicOrbits_twoArcCirculant
      (n := 7) (a₁ := 1) (d := 3) (l := 5) (by decide) (by decide) (by decide) (by decide)
    change (Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 7 1 4) //
      γ.length = 5 ∧ γ.IsPrimitive } : ℚ) = _ at hgen; rw [hgen]
    have hIcc : Finset.Icc ⌈((1 * 5 : ℕ) : ℚ) / ((7 : ℕ) : ℚ)⌉₊
        ⌊(((3 + 1) * 5 : ℕ) : ℚ) / ((7 : ℕ) : ℚ)⌋₊ = {1, 2} := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      rw [Nat.ceil_le, Nat.le_floor_iff (by norm_num)]; constructor <;> intro hm
      · have h1' : 1 * 5 ≤ m * 7 := by exact_mod_cast (div_le_iff₀ (by norm_num)).mp hm.1
        have h2' : m * 7 ≤ (3 + 1) * 5 := by exact_mod_cast (le_div_iff₀ (by norm_num)).mp hm.2
        omega
      · rcases hm with rfl | rfl <;> norm_num
    rw [hIcc, Finset.sum_pair (by decide), divisors_filter_dvd_one (by decide),
      divisors_filter_dvd_prime (by decide) Nat.prime_two]
    simp only [show ¬ (2 : ℕ) ∣ 5 by decide, ↓reduceIte, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, fracChoose_def, Int.dvd_iff_emod_eq_zero]
    norm_num [Nat.choose]
  · have hgen := card_primitivePeriodicOrbits_twoArcCirculant
      (n := 6) (a₁ := 2) (d := 2) (l := 2) (by decide) (by decide) (by decide) (by decide)
    change (Fintype.card { γ : PeriodicOrbit (Digraph.twoArcCirculant 6 2 4) //
      γ.length = 2 ∧ γ.IsPrimitive } : ℚ) = _ at hgen; rw [hgen]
    have hIcc : Finset.Icc ⌈((2 * 2 : ℕ) : ℚ) / ((6 : ℕ) : ℚ)⌉₊
        ⌊(((2 + 2) * 2 : ℕ) : ℚ) / ((6 : ℕ) : ℚ)⌋₊ = {1} := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_singleton]
      rw [Nat.ceil_le, Nat.le_floor_iff (by norm_num)]; constructor <;> intro hm
      · have h1' : 2 * 2 ≤ m * 6 := by exact_mod_cast (div_le_iff₀ (by norm_num)).mp hm.1
        have h2' : m * 6 ≤ (2 + 2) * 2 := by exact_mod_cast (le_div_iff₀ (by norm_num)).mp hm.2
        omega
      · subst hm; norm_num
    rw [hIcc, Finset.sum_singleton, divisors_filter_dvd_one (by decide), Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, fracChoose_def]
    simp only [Int.dvd_iff_emod_eq_zero]
    norm_num [Nat.choose]
  · intro hsc
    have hstep : ∀ x y : ZMod 6,
        (Digraph.twoArcCirculant 6 2 4).Adj x y → x.val % 2 = 0 → y.val % 2 = 0 := by decide
    have hpar : ∀ u v : ZMod 6,
        Relation.ReflTransGen (Digraph.twoArcCirculant 6 2 4).Adj u v →
          u.val % 2 = 0 → v.val % 2 = 0 := by
      intro u v huv; induction huv with
      | refl => exact id
      | @tail x y _ hxy ih => exact fun hu ↦ hstep x y hxy (ih hu)
    have h01 := hpar 0 1 (hsc 0 1) (by decide)
    revert h01; decide

end Papers.arxiv_2107_13051
