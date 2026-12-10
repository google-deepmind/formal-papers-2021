module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Bohn, Christof Löding, "Constructing
   deterministic $\omega$-automata from examples by an extension of the RPNI algorithm",
   arXiv:2108.03735 (v1), https://arxiv.org/abs/2108.03735. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Mathlib

/-!
# Partial conditions and acceptance conditions (Bohn–Löding, MFCS 2021, Sections 2–3)

`α` stands for the set of transitions `Q × Σ` of a transition system; Section 3 of the
paper never looks inside it, so we keep it abstract.  Infinity sets are `Set α`.

Paper `(H₀, H₁)` (accepting / rejecting) is `(pos, neg)` here.
-/

public section

namespace Papers.arxiv_2108_03735

/-- A partial condition `H = (H₀, H₁)`: some sets of transitions are classified as
positive (`pos`) or negative (`neg`). -/
structure PartialCond (α : Type*) where
  /-- The positively classified sets `H₀`. -/
  pos : Set (Set α)
  /-- The negatively classified sets `H₁`. -/
  neg : Set (Set α)

namespace PartialCond
variable {α : Type*}

/-- `H` is consistent: `H₀ ∩ H₁ = ∅`. -/
@[expose] def Consistent (H : PartialCond α) : Prop := Disjoint H.pos H.neg

/-- An acceptance condition (given by its satisfaction predicate on infinity sets) is
consistent with `H` if it accepts `H₀` and rejects `H₁`. -/
@[expose] def Fits (H : PartialCond α) (sat : Set α → Prop) : Prop :=
  (∀ X ∈ H.pos, sat X) ∧ ∀ X ∈ H.neg, ¬ sat X

/-- Every set classified by `H`. -/
@[expose] def all (H : PartialCond α) : Set (Set α) := H.pos ∪ H.neg

/-- Classification of a set by `H`, `true` = positive. -/
@[expose] def cls (H : PartialCond α) : Bool → Set (Set α)
  | true => H.pos
  | false => H.neg

end PartialCond

/-- Büchi: `X ∩ F ≠ ∅`. -/
@[expose] def BuchiSat {α : Type*} (F : Set α) (X : Set α) : Prop := (X ∩ F).Nonempty

/-- Generalized Büchi: `X ∩ F ≠ ∅` for all `F ∈ B`. -/
@[expose] def GenBuchiSat {α : Type*} (B : Set (Set α)) (X : Set α) : Prop :=
  ∀ F ∈ B, (X ∩ F).Nonempty

/-- Parity: the minimal priority occurring in `X` exists and is even. -/
@[expose] def ParitySat {α : Type*} (κ : α → ℕ) (X : Set α) : Prop :=
  ∃ p ∈ X, Even (κ p) ∧ ∀ q ∈ X, κ p ≤ κ q

/-- Rabin: some pair `(E, F)` has `X ∩ E = ∅` and `X ∩ F ≠ ∅`. -/
@[expose] def RabinSat {α : Type*} (R : Set (Set α × Set α)) (X : Set α) : Prop :=
  ∃ EF ∈ R, Disjoint X EF.1 ∧ (X ∩ EF.2).Nonempty

end Papers.arxiv_2108_03735
