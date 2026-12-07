module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SeparationSystem.Basic
public import PaperLib.Combinatorics.SeparationSystem.SetSeparation
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Tactic.FinCases

/-!
# Errata Witnesses and Intended-Domain Non-Vacuity for `arXiv:2109.08398v2`

Formalizes compiling counterexamples on genuine carriers (`SetSeparation (Fin 2)`) for the two
literal partial-order/lattice typos in Section 2 (`Prelim`) of `arXiv:2109.08398v2`
(`DualityASS.tex`), alongside the repaired lattice identities and concrete intended-domain
non-vacuity witnesses on `completeBipartiteGraph (Fin 4) (Fin 4)`.

## Main declarations

- `Papers.arxiv_2109_08398.literalPrelimLE`,
  `Papers.arxiv_2109_08398.repairedPrelimLE_iff`,
  `Papers.arxiv_2109_08398.erratum_order_literal_fails_refl`,
  `Papers.arxiv_2109_08398.erratum_order_literal_fails_antisymm`: counterexamples on
  `SetSeparation (Fin 2)` refuting the literal condition `A ⊆ C ∧ D ⊆ C` from `Prelim` (line 225).
- `Papers.arxiv_2109_08398.literalPrelimSup`,
  `Papers.arxiv_2109_08398.literalPrelimInf`,
  `Papers.arxiv_2109_08398.erratum_sup_literal_fails_idemp`,
  `Papers.arxiv_2109_08398.erratum_inf_literal_fails_idemp`,
  `Papers.arxiv_2109_08398.erratum_sup_literal_fails_lub`,
  `Papers.arxiv_2109_08398.repaired_sup_inf_idemp`: counterexamples on `SetSeparation (Fin 2)`
  refuting `(A ∪ B, C ∩ D)` and `(A ∩ B, C ∪ D)` from `Prelim` (line 227), together with the
  repaired idempotence lemmas on `SetSeparation V`.
- `Papers.arxiv_2109_08398.k44Graph`,
  `Papers.arxiv_2109_08398.k44_le_completeBipartite`,
  `Papers.arxiv_2109_08398.k44_has_all_deg_pos`: concrete intended-domain bipartite graph
  `K_{4,4}` witness with positive degrees on both vertex classes.

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 2 `Prelim`):
  - Line 225 (`(A, B) ≤ (C, D)` literal `D ⊆ C`): `erratum_order_literal_fails_refl`,
    `erratum_order_literal_fails_antisymm`.
  - Line 227 (supremum `(A ∪ B, C ∩ D)` and infimum `(A ∩ B, C ∪ D)`):
    `erratum_sup_literal_fails_idemp`, `erratum_inf_literal_fails_idemp`,
    `erratum_sup_literal_fails_lub`.
  - Intended-domain witness: `k44Graph`, `k44_le_completeBipartite`, `k44_has_all_deg_pos`.

## Formalization Notes

Documents the two Section 2 typographical discrepancies recorded in
`README.md#formalization-notes` (`arXiv:2109.08398v2`, lines 225 and 227), with counterexamples
on `SetSeparation (Fin 2)` and repaired statements on `SetSeparation V`.
-/

@[expose] public section

namespace Papers.arxiv_2109_08398

open Combinatorics

/-! ### 1. Section 2 (`Prelim`, Line 225): Literal Order Relation `A ⊆ C ∧ D ⊆ C` -/

section OrderErratum

/-- Literal order predicate written in `DualityASS.tex` (`arXiv:2109.08398v2`, line 225):
`r.fst ⊆ s.fst ∧ s.snd ⊆ s.fst` (with typo `D ⊆ C` in place of `D ⊆ B`). -/
def literalPrelimLE {V : Type*} (r s : SetSeparation V) : Prop :=
  r.fst ⊆ s.fst ∧ s.snd ⊆ s.fst

/-- Repaired order relation on `SetSeparation V` (`A ⊆ C ∧ D ⊆ B`), coinciding with `≤`. -/
theorem repairedPrelimLE_iff {V : Type*} (r s : SetSeparation V) :
    r ≤ s ↔ r.fst ⊆ s.fst ∧ s.snd ⊆ r.snd :=
  SetSeparation.le_iff

/-- Concrete separation `({0}, univ)` of `Fin 2`. -/
def fin2SingletonUniv : SetSeparation (Fin 2) where
  fst := {(0 : Fin 2)}
  snd := Set.univ
  union_eq := Set.union_univ _

/-- Concrete separation `({0}, {1})` of `Fin 2`. -/
def fin2PairZeroOne : SetSeparation (Fin 2) where
  fst := {(0 : Fin 2)}
  snd := {(1 : Fin 2)}
  union_eq := by
    ext x
    fin_cases x <;> simp

/-- `literalPrelimLE` fails reflexivity on `SetSeparation (Fin 2)`: `(1 : Fin 2)` lies in
`snd` of `({0}, univ)` but not in `fst`. -/
theorem erratum_order_literal_fails_refl :
    ¬ literalPrelimLE fin2SingletonUniv fin2SingletonUniv := by
  intro h
  have hmem : (1 : Fin 2) ∈ fin2SingletonUniv.fst := h.2 (Set.mem_univ (1 : Fin 2))
  simp [fin2SingletonUniv] at hmem

/-- Pair of distinct separations `(univ, ∅)` and `(univ, {0})` of `Fin 2`. -/
def erratumOrderAntiWitness : SetSeparation (Fin 2) × SetSeparation (Fin 2) :=
  (SetSeparation.univEmpty (Fin 2),
    ⟨Set.univ, {(0 : Fin 2)}, Set.univ_union {(0 : Fin 2)}⟩)

/-- `literalPrelimLE` fails antisymmetry on `erratumOrderAntiWitness`: two distinct separations
mutually satisfy `literalPrelimLE`. -/
theorem erratum_order_literal_fails_antisymm :
    literalPrelimLE erratumOrderAntiWitness.1 erratumOrderAntiWitness.2 ∧
      literalPrelimLE erratumOrderAntiWitness.2 erratumOrderAntiWitness.1 ∧
      erratumOrderAntiWitness.1 ≠ erratumOrderAntiWitness.2 := by
  refine ⟨⟨Set.Subset.rfl, Set.subset_univ _⟩, ⟨Set.Subset.rfl, Set.empty_subset _⟩, ?_⟩
  intro h
  have hsnd : (∅ : Set (Fin 2)) = {(0 : Fin 2)} := congrArg SetSeparation.snd h
  have hmem : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := hsnd.symm ▸ rfl
  exact hmem

end OrderErratum

/-! ### 2. Section 2 (`Prelim`, Line 227): Literal Join `(A ∪ B, C ∩ D)` and Meet
`(A ∩ B, C ∪ D)` -/

section LatticeErratum

/-- Literal supremum pair `(r.fst ∪ r.snd, s.fst ∩ s.snd)` written in `DualityASS.tex`
(`arXiv:2109.08398v2`, line 227). -/
def literalPrelimSup {V : Type*} (r s : SetSeparation V) : Set V × Set V :=
  (r.fst ∪ r.snd, s.fst ∩ s.snd)

/-- Literal infimum pair `(r.fst ∩ r.snd, s.fst ∪ s.snd)` written in `DualityASS.tex`
(`arXiv:2109.08398v2`, line 227). -/
def literalPrelimInf {V : Type*} (r s : SetSeparation V) : Set V × Set V :=
  (r.fst ∩ r.snd, s.fst ∪ s.snd)

/-- On `fin2PairZeroOne = ({0}, {1})`, `literalPrelimSup` fails idempotence. -/
theorem erratum_sup_literal_fails_idemp :
    literalPrelimSup fin2PairZeroOne fin2PairZeroOne ≠
      (fin2PairZeroOne.fst, fin2PairZeroOne.snd) := by
  intro h
  have hfst : fin2PairZeroOne.fst ∪ fin2PairZeroOne.snd = fin2PairZeroOne.fst := congrArg Prod.fst h
  have hmem : (1 : Fin 2) ∈ fin2PairZeroOne.fst := by
    rw [← hfst]
    exact Or.inr rfl
  simp [fin2PairZeroOne] at hmem

/-- On `fin2PairZeroOne = ({0}, {1})`, `literalPrelimInf` fails idempotence. -/
theorem erratum_inf_literal_fails_idemp :
    literalPrelimInf fin2PairZeroOne fin2PairZeroOne ≠
      (fin2PairZeroOne.fst, fin2PairZeroOne.snd) := by
  intro h
  have hfst : fin2PairZeroOne.fst ∩ fin2PairZeroOne.snd = fin2PairZeroOne.fst := congrArg Prod.fst h
  have hmem : (0 : Fin 2) ∈ fin2PairZeroOne.fst ∩ fin2PairZeroOne.snd := by
    rw [hfst]
    exact rfl
  simp [fin2PairZeroOne] at hmem

/-- On `r = ({0}, {1})` and `s = ({0}, univ)`, `literalPrelimSup r s` disagrees with `r ⊔ s`. -/
theorem erratum_sup_literal_fails_lub :
    literalPrelimSup fin2PairZeroOne fin2SingletonUniv ≠
      ((fin2PairZeroOne ⊔ fin2SingletonUniv).fst, (fin2PairZeroOne ⊔ fin2SingletonUniv).snd) := by
  intro h
  have hfst : fin2PairZeroOne.fst ∪ fin2PairZeroOne.snd =
      fin2PairZeroOne.fst ∪ fin2SingletonUniv.fst := congrArg Prod.fst h
  have hmem : (1 : Fin 2) ∈ fin2PairZeroOne.fst ∪ fin2SingletonUniv.fst := by
    rw [← hfst]
    exact Or.inr rfl
  simp [fin2PairZeroOne, fin2SingletonUniv] at hmem

/-- Repaired join and meet idempotence on `SetSeparation V`. -/
theorem repaired_sup_inf_idemp {V : Type*} (r : SetSeparation V) :
    r ⊔ r = r ∧ r ⊓ r = r :=
  ⟨sup_idem r, inf_idem r⟩

end LatticeErratum

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witness on `K_{4,4}` -/

section NonVacuity

/-- The complete bipartite graph `K_{4,4}` viewed as a `SimpleGraph (Fin 4 ⊕ Fin 4)`. -/
def k44Graph : SimpleGraph (Fin 4 ⊕ Fin 4) :=
  completeBipartiteGraph (Fin 4) (Fin 4)

/-- Definitional expansion of `k44Graph`. -/
theorem k44Graph_def : k44Graph = completeBipartiteGraph (Fin 4) (Fin 4) := rfl

@[simp, grind =]
theorem k44Graph_adj (u v : Fin 4 ⊕ Fin 4) :
    k44Graph.Adj u v ↔ (completeBipartiteGraph (Fin 4) (Fin 4)).Adj u v := Iff.rfl

/-- `k44Graph` satisfies the bipartite subgraph witness condition `G ≤ completeBipartiteGraph`. -/
theorem k44_le_completeBipartite :
    k44Graph ≤ completeBipartiteGraph (Fin 4) (Fin 4) :=
  le_rfl

/-- `k44Graph` has no isolated vertices on either side. -/
theorem k44_has_all_deg_pos :
    ∀ v : Fin 4 ⊕ Fin 4, (k44Graph.neighborSet v).Nonempty := by
  rintro (x | y)
  · exact ⟨.inr 0, by simp [k44Graph]⟩
  · exact ⟨.inl 0, by simp [k44Graph]⟩

end NonVacuity

end Papers.arxiv_2109_08398
