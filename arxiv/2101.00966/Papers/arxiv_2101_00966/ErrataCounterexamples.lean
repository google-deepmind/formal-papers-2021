module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00966.CombinatorialFoam
public import Papers.arxiv_2101_00966.CubeWitness
public import Papers.arxiv_2101_00966.EdgeRuptureReactions
public import Papers.arxiv_2101_00966.KineticEquations
public import Papers.arxiv_2101_00966.TenVertSpec

import Mathlib.Algebra.BigOperators.Fin
import all Papers.arxiv_2101_00966.CombinatorialFoam
import all Papers.arxiv_2101_00966.CubeWitness
import all Papers.arxiv_2101_00966.EdgeRupture
import all Papers.arxiv_2101_00966.EdgeRuptureFaces
import all Papers.arxiv_2101_00966.EdgeRuptureReactions
import all Papers.arxiv_2101_00966.KineticEquations
import all Papers.arxiv_2101_00966.SimpleFoam
import all Papers.arxiv_2101_00966.TenVertGeom
import all Papers.arxiv_2101_00966.TenVertSpec

/-!
# Counterexamples and Disproofs of Printed Source Discrepancies (`arXiv:2101.00966v2`)

Formally refutes the six false literal statements / typos in `manuscript.tex` under standard Lean
axioms:

1. `erratum_lemma_one_literal` (`manuscript.tex:559-561`): Lemma 1 literal wording ("two will be
   vertex neighbors, and two will be vertex neighbors").
2. `erratum_def5_interior_literal` (`manuscript.tex:581`): Definition 5 literal wording ("four edge
   neighbors" — impossible since `(edgeNeighbors 𝒢 e).card ≤ 2`).
3. `erratum_def5a_without_disjoint` (`manuscript.tex:585-587`): literal Definition 5(a) omitting
   disjointness (`Disjoint (edgeNeighbors 𝒢 e) (vertexNeighbors 𝒢 e)`), refuted by a 10-vertex
   planar cubic foam (`errataOverlapFoam`) with a bridge + diamond gadget attached to `e = s(0, 3)`.
4. `erratum_def6_literal_closure_fails` (`manuscript.tex:610-615, 721-726`): literal Definition 6
   and Theorem 1 (`closelemma`) without endpoint non-adjacency / outer-length `≥ 3` guards, refuted
   by a 10-vertex planar cubic foam (`errataAdjFoam`) where `e = s(0, 3)` satisfies repaired
   `IsTypicalBoundaryEdge` and all `≥ 4`-side neighbor bounds yet `u₁` and `u₂` are already
   adjacent and `outer` collapses to length `2 < 3`.
5. `erratum_def7_facerepend_reversed` (`manuscript.tex:664`): literal Eq. (`facerepend`) writing
   `f₂' = [v₂, v₁, A₃]` rather than `[v₁, v₂, A₃]` (Figure 3(b)), refuted on `cubeCombFoam` at
   `s(4, 5)` where `(v₂ → v₁)` lies in the `4`-gon `f₃'` while `(v₁ → v₂)` lies in the `3`-gon
   `f₂'`.
6. `erratum_eq_foam2nd_literal` (`manuscript.tex:1120`): literal Eq. (`foam2nd`) with `-126 u₃²`
   instead of `+126 u₃²`, refuted at `u = 1_{3} + 1_{4}`.

## Source correspondence

- `manuscript.tex:556-562`, `580-593`, `610-615`, `664`, `721-726`, `1120`.
-/

public section

namespace Papers.arxiv_2101_00966

open SimpleGraph

/-! ### 1. Concrete 10-Vertex Counterexamples `errataOverlapFoam` and `errataAdjFoam` -/

section ConcreteErrataFoams

private def overlapAdj (a b : Fin 10) : Bool :=
  match a.1, b.1 with
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 9 | 2, 0 | 2, 1 | 2, 9
  | 3, 0 | 3, 4 | 3, 9 | 4, 3 | 4, 5 | 4, 6 | 5, 4 | 5, 7 | 5, 8
  | 6, 4 | 6, 7 | 6, 8 | 7, 5 | 7, 6 | 7, 8 | 8, 5 | 8, 6 | 8, 7
  | 9, 1 | 9, 2 | 9, 3 => true
  | _, _ => false

private def overlapNbr (a : Fin 10) (j : Fin 3) : Fin 10 :=
  match a.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 9
  | 2, 0 => 0 | 2, 1 => 1 | 2, _ => 9
  | 3, 0 => 0 | 3, 1 => 4 | 3, _ => 9
  | 4, 0 => 3 | 4, 1 => 5 | 4, _ => 6
  | 5, 0 => 4 | 5, 1 => 7 | 5, _ => 8
  | 6, 0 => 4 | 6, 1 => 7 | 6, _ => 8
  | 7, 0 => 5 | 7, 1 => 6 | 7, _ => 8
  | 8, 0 => 5 | 8, 1 => 6 | 8, _ => 7
  | _, 0 => 1 | _, 1 => 2 | _, _ => 3

private def overlapCoord (i : Fin 10) : ℕ × ℕ :=
  match i.1 with
  | 0 => (0, 0) | 1 => (0, 12) | 2 => (12, 0) | 3 => (3, 1) | 4 => (2, 2)
  | 5 => (1, 5) | 6 => (3, 5)  | 7 => (2, 7)  | 8 => (2, 4) | _ => (7, 2)

private def overlapEdgePair (k : Fin 15) : Fin 10 × Fin 10 :=
  match k.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 9)
  | 5 => (2, 9) | 6 => (3, 4) | 7 => (3, 9) | 8 => (4, 5) | 9 => (4, 6)
  | 10 => (5, 7) | 11 => (5, 8) | 12 => (6, 7) | 13 => (6, 8) | _ => (7, 8)

private def overlapEdgeIdx (a b : Fin 10) : Fin 15 :=
  match a.1, b.1 with
  | 0, 1 | 1, 0 => 0 | 0, 2 | 2, 0 => 1 | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3 | 1, 9 | 9, 1 => 4 | 2, 9 | 9, 2 => 5
  | 3, 4 | 4, 3 => 6 | 3, 9 | 9, 3 => 7 | 4, 5 | 5, 4 => 8
  | 4, 6 | 6, 4 => 9 | 5, 7 | 7, 5 => 10 | 5, 8 | 8, 5 => 11
  | 6, 7 | 7, 6 => 12 | 6, 8 | 8, 6 => 13 | _, _ => 14

private def overlapDartPair (k : Fin 30) : Fin 10 × Fin 10 :=
  ⟨⟨k.1 / 3, by omega⟩, overlapNbr ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩⟩

private def overlapDartIdx (a b : Fin 10) : Fin 30 :=
  let j : Fin 3 :=
    if b == overlapNbr a 0 then 0 else if b == overlapNbr a 1 then 1 else 2
  ⟨3 * a.1 + j.1, by omega⟩

private def overlapFace30Arr (k : Fin 30) : Fin 30 :=
  match k.1 with
  | 0 => 4  | 1 => 8  | 2 => 10 | 3 => 2  | 4 => 6  | 5 => 28 | 6 => 0  | 7 => 5
  | 8 => 29 | 9 => 1  | 10 => 13 | 11 => 27 | 12 => 11 | 13 => 16 | 14 => 20 | 15 => 14
  | 16 => 22 | 17 => 26 | 18 => 12 | 19 => 23 | 20 => 24 | 21 => 17 | 22 => 18 | 23 => 25
  | 24 => 15 | 25 => 19 | 26 => 21 | 27 => 3 | 28 => 7 | _ => 9

private def overlapFace30InvArr (k : Fin 30) : Fin 30 :=
  match k.1 with
  | 0 => 6  | 1 => 9  | 2 => 3  | 3 => 27 | 4 => 0  | 5 => 7  | 6 => 4  | 7 => 28
  | 8 => 1  | 9 => 29 | 10 => 2 | 11 => 12 | 12 => 18 | 13 => 10 | 14 => 15 | 15 => 24
  | 16 => 13 | 17 => 21 | 18 => 22 | 19 => 25 | 20 => 14 | 21 => 26 | 22 => 16 | 23 => 19
  | 24 => 20 | 25 => 23 | 26 => 17 | 27 => 11 | 28 => 5 | _ => 8

private def overlapFaceOf (k : Fin 30) : Fin 7 :=
  match k.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 0 | 5 => 3 | 6 => 0 | 7 => 3 | 8 => 1 | 9 => 1
  | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 4 | 15 => 4 | 16 => 2 | 17 => 5 | 18 => 2
  | 19 => 6 | 20 => 4 | 21 => 5 | 22 => 2 | 23 => 6 | 24 => 4 | 25 => 6 | 26 => 5 | 27 => 2
  | 28 => 3 | _ => 1

private def overlapFaceRep (a : Fin 7) : Fin 30 :=
  match a.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 14 | 5 => 17 | _ => 19

private def overlapVertRep (u : Fin 10) : Fin 30 := ⟨3 * u.1, by omega⟩

private def overlapParent (i : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 4 | 6 => 4 | 7 => 5 | 8 => 5 | _ => 1

private def overlapDepth (i : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4 | 8 => 4 | _ => 2

private def overlapSpec : TenVertSpec where
  adjFin := overlapAdj
  nbrFin := overlapNbr
  coordFin := overlapCoord
  edgePair := overlapEdgePair
  edgeIdx := overlapEdgeIdx
  dartPair := overlapDartPair
  dartIdx := overlapDartIdx
  face30 := overlapFace30Arr
  face30Inv := overlapFace30InvArr
  faceOf := overlapFaceOf
  faceRep := overlapFaceRep
  vertRep := overlapVertRep
  parent := overlapParent
  depth := overlapDepth
  adj_symm := by decide
  adj_irrefl := by decide
  adj_outer := by decide
  nbr_adj := by decide
  nbr_inj := by decide
  idx_nbr := by decide
  hparent := by decide
  coord_outer := by decide
  coord_bound := by decide
  coord_inj := by decide
  edge_symm := by decide
  edge_pair_adj := by decide
  pt_not_on_straight := by decide
  seg_sep_straight := by decide
  dart_adj := by decide
  pair_idx := by decide
  idx_pair := by decide
  face_left := by decide
  face_right := by decide
  rot_fst := by decide
  rot_cyc := by decide
  rot_rep_fst := by decide
  face_inv := by decide
  face_cyc := by decide
  face_rep_of := by decide
  outer_face_eq := by decide
  angle_cw := by decide

/-- Concrete 10-vertex planar cubic foam witnessing overlap between `edgeNeighbors` and
`vertexNeighbors` on `s(0, 3)`. -/
noncomputable def errataOverlapFoam : CombinatorialFoam := overlapSpec.toCombinatorialFoam

private def adjFoamAdj (a b : Fin 10) : Bool :=
  match a.1, b.1 with
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 4 | 2, 0 | 2, 1 | 2, 5
  | 3, 0 | 3, 6 | 3, 9 | 4, 1 | 4, 6 | 4, 7 | 5, 2 | 5, 8 | 5, 9
  | 6, 3 | 6, 4 | 6, 7 | 7, 4 | 7, 6 | 7, 8 | 8, 5 | 8, 7 | 8, 9
  | 9, 3 | 9, 5 | 9, 8 => true
  | _, _ => false

private def adjFoamNbr (a : Fin 10) (j : Fin 3) : Fin 10 :=
  match a.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, _ => 5
  | 3, 0 => 0 | 3, 1 => 6 | 3, _ => 9
  | 4, 0 => 1 | 4, 1 => 6 | 4, _ => 7
  | 5, 0 => 2 | 5, 1 => 8 | 5, _ => 9
  | 6, 0 => 3 | 6, 1 => 4 | 6, _ => 7
  | 7, 0 => 4 | 7, 1 => 6 | 7, _ => 8
  | 8, 0 => 5 | 8, 1 => 7 | 8, _ => 9
  | _, 0 => 3 | _, 1 => 5 | _, _ => 8

private def adjFoamCoord (i : Fin 10) : ℕ × ℕ :=
  match i.1 with
  | 0 => (0, 0) | 1 => (0, 12) | 2 => (12, 0) | 3 => (1, 1) | 4 => (1, 7)
  | 5 => (7, 1) | 6 => (2, 4)  | 7 => (3, 5)  | 8 => (5, 3) | _ => (4, 2)

private def adjFoamEdgePair (k : Fin 15) : Fin 10 × Fin 10 :=
  match k.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 4)
  | 5 => (2, 5) | 6 => (3, 6) | 7 => (3, 9) | 8 => (4, 6) | 9 => (4, 7)
  | 10 => (5, 8) | 11 => (5, 9) | 12 => (6, 7) | 13 => (7, 8) | _ => (8, 9)

private def adjFoamEdgeIdx (a b : Fin 10) : Fin 15 :=
  match a.1, b.1 with
  | 0, 1 | 1, 0 => 0 | 0, 2 | 2, 0 => 1 | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3 | 1, 4 | 4, 1 => 4 | 2, 5 | 5, 2 => 5
  | 3, 6 | 6, 3 => 6 | 3, 9 | 9, 3 => 7 | 4, 6 | 6, 4 => 8
  | 4, 7 | 7, 4 => 9 | 5, 8 | 8, 5 => 10 | 5, 9 | 9, 5 => 11
  | 6, 7 | 7, 6 => 12 | 7, 8 | 8, 7 => 13 | _, _ => 14

private def adjFoamDartPair (k : Fin 30) : Fin 10 × Fin 10 :=
  ⟨⟨k.1 / 3, by omega⟩, adjFoamNbr ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩⟩

private def adjFoamDartIdx (a b : Fin 10) : Fin 30 :=
  let j : Fin 3 :=
    if b == adjFoamNbr a 0 then 0 else if b == adjFoamNbr a 1 then 1 else 2
  ⟨3 * a.1 + j.1, by omega⟩

private def adjFoamFace30Arr (k : Fin 30) : Fin 30 :=
  match k.1 with
  | 0 => 4  | 1 => 8  | 2 => 10 | 3 => 2  | 4 => 6  | 5 => 14 | 6 => 0  | 7 => 5
  | 8 => 17 | 9 => 1  | 10 => 19 | 11 => 29 | 12 => 3 | 13 => 20 | 14 => 23 | 15 => 7
  | 16 => 26 | 17 => 27 | 18 => 11 | 19 => 12 | 20 => 21 | 21 => 13 | 22 => 18 | 23 => 24
  | 24 => 15 | 25 => 22 | 26 => 28 | 27 => 9 | 28 => 16 | _ => 25

private def adjFoamFace30InvArr (k : Fin 30) : Fin 30 :=
  match k.1 with
  | 0 => 6  | 1 => 9  | 2 => 3  | 3 => 12 | 4 => 0  | 5 => 7  | 6 => 4  | 7 => 15
  | 8 => 1  | 9 => 27 | 10 => 2 | 11 => 18 | 12 => 19 | 13 => 21 | 14 => 5 | 15 => 24
  | 16 => 28 | 17 => 8 | 18 => 22 | 19 => 10 | 20 => 13 | 21 => 20 | 22 => 25 | 23 => 14
  | 24 => 23 | 25 => 29 | 26 => 16 | 27 => 17 | 28 => 26 | _ => 11

private def adjFoamFaceOf (k : Fin 30) : Fin 7 :=
  match k.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 0 | 5 => 3 | 6 => 0 | 7 => 3 | 8 => 1 | 9 => 1
  | 10 => 2 | 11 => 4 | 12 => 2 | 13 => 5 | 14 => 3 | 15 => 3 | 16 => 6 | 17 => 1 | 18 => 4
  | 19 => 2 | 20 => 5 | 21 => 5 | 22 => 4 | 23 => 3 | 24 => 3 | 25 => 4 | 26 => 6 | 27 => 1
  | 28 => 6 | _ => 4

private def adjFoamFaceRep (a : Fin 7) : Fin 30 :=
  match a.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 11 | 5 => 13 | _ => 16

private def adjFoamParent (i : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5 | _ => 3

private def adjFoamDepth (i : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 3 | 8 => 3 | _ => 2

private def adjSpec : TenVertSpec where
  adjFin := adjFoamAdj
  nbrFin := adjFoamNbr
  coordFin := adjFoamCoord
  edgePair := adjFoamEdgePair
  edgeIdx := adjFoamEdgeIdx
  dartPair := adjFoamDartPair
  dartIdx := adjFoamDartIdx
  face30 := adjFoamFace30Arr
  face30Inv := adjFoamFace30InvArr
  faceOf := adjFoamFaceOf
  faceRep := adjFoamFaceRep
  vertRep := overlapVertRep
  parent := adjFoamParent
  depth := adjFoamDepth
  adj_symm := by decide
  adj_irrefl := by decide
  adj_outer := by decide
  nbr_adj := by decide
  nbr_inj := by decide
  idx_nbr := by decide
  hparent := by decide
  coord_outer := by decide
  coord_bound := by decide
  coord_inj := by decide
  edge_symm := by decide
  edge_pair_adj := by decide
  pt_not_on_straight := by decide
  seg_sep_straight := by decide
  dart_adj := by decide
  pair_idx := by decide
  idx_pair := by decide
  face_left := by decide
  face_right := by decide
  rot_fst := by decide
  rot_cyc := by decide
  rot_rep_fst := by decide
  face_inv := by decide
  face_cyc := by decide
  face_rep_of := by decide
  outer_face_eq := by decide
  angle_cw := by decide

/-- Concrete 10-vertex planar cubic foam where `s(0, 3)` satisfies literal Definition 6 yet
fails simple-graph and outer-cycle closure (`¬ IsRupturable`). -/
noncomputable def errataAdjFoam : CombinatorialFoam := adjSpec.toCombinatorialFoam

/-- Membership helper for `errataOverlapFoam.verts`. -/
theorem mem_errataOverlapFoam_verts {n : ℕ} (hn : n < 10) : n ∈ errataOverlapFoam.verts :=
  overlapSpec.mem_toCombinatorialFoam_verts hn

/-- Membership helper for `errataAdjFoam.verts`. -/
theorem mem_errataAdjFoam_verts {n : ℕ} (hn : n < 10) : n ∈ errataAdjFoam.verts :=
  adjSpec.mem_toCombinatorialFoam_verts hn

end ConcreteErrataFoams

/-! ### 2. Six Source-Errata Disproof Theorems (Standard Lean Axioms) -/

section ErrataDisproofs

/-- **Erratum 1 (`arXiv:2101.00966v2`, `manuscript.tex:559-561`, Lemma 1)**:
The literal printed claim that if an edge `e` has `4` distinct neighbors then "two will be vertex
neighbors, and two will be vertex neighbors" (all `4` vertex neighbors) is false in every
combinatorial foam `(vertexNeighbors 𝒢 e).card ≤ 2`. Witnessed non-vacuously by `cubeCombFoam`
at `e = s(4, 5)`, which has `(allNeighbors).card = 4`, `(edgeNeighbors).card = 2`, and
`(vertexNeighbors).card = 2 ≠ 4`. -/
theorem erratum_lemma_one_literal :
    (∀ (𝒢 : CombinatorialFoam) (d : 𝒢.G.Dart),
      let e := s(d.fst, d.snd)
      (allNeighbors 𝒢 e).card = 4 →
        (vertexNeighbors 𝒢 e).card ≠ 4 ∧
        (edgeNeighbors 𝒢 e).card = 2 ∧
        (vertexNeighbors 𝒢 e).card = 2) ∧
    (∃ e : Sym2 cubeCombFoam.verts,
      (allNeighbors cubeCombFoam e).card = 4 ∧
      (edgeNeighbors cubeCombFoam e).card = 2 ∧
      (vertexNeighbors cubeCombFoam e).card = 2 ∧
      (vertexNeighbors cubeCombFoam e).card ≠ 4) := by
  refine ⟨fun 𝒢 d h4 ↦ ?_, ?_⟩
  · have h := lemma_one_neighbors 𝒢 (d := d)
    rcases h.2.2.2 h4 with ⟨he2, hv2, _⟩
    exact ⟨by omega, he2, hv2⟩
  · obtain ⟨⟨d, hd, _, _, h4⟩, _⟩ := cube_interior_edge_rupturable
    have h := (lemma_one_neighbors cubeCombFoam (d := d)).2.2.2 (hd ▸ h4)
    refine ⟨s(d.fst, d.snd), hd ▸ h4, h.1, h.2.1, by omega⟩

/-- **Erratum 2 (`arXiv:2101.00966v2`, `manuscript.tex:581`, Definition 5)**:
The literal printed definition of a typical interior edge ("An edge with four edge neighbors")
is universally false for every edge in every combinatorial foam (`(edgeNeighbors 𝒢 e).card ≤ 2`),
whereas `cubeCombFoam` edge `s(4, 5)` satisfies the repaired `IsTypicalInteriorEdge` with
`(edgeNeighbors).card = 2`. -/
theorem erratum_def5_interior_literal :
    (∀ (𝒢 : CombinatorialFoam) (d : 𝒢.G.Dart),
      (edgeNeighbors 𝒢 s(d.fst, d.snd)).card ≠ 4) ∧
    (∃ e : Sym2 cubeCombFoam.verts,
      IsTypicalInteriorEdge cubeCombFoam e ∧
      (edgeNeighbors cubeCombFoam e).card = 2 ∧
      (edgeNeighbors cubeCombFoam e).card ≠ 4) := by
  refine ⟨fun 𝒢 d ↦ ?_, ?_⟩
  · have h := (lemma_one_neighbors 𝒢 (d := d)).1
    omega
  · obtain ⟨htyp, _⟩ := cube_interior_edge_rupturable
    rcases htyp with ⟨d, hd, hnb1, hnb2, h4⟩
    have h := (lemma_one_neighbors cubeCombFoam (d := d)).2.2.2 (hd ▸ h4)
    exact ⟨s(d.fst, d.snd), ⟨d, rfl, hnb1, hnb2, hd ▸ h4⟩, h.1, by omega⟩

private lemma erratum_def5a_aux :
    let v0 : overlapSpec.toCombinatorialFoam.verts := overlapSpec.tv 0
    let v3 : overlapSpec.toCombinatorialFoam.verts := overlapSpec.tv 3
    let e : Sym2 overlapSpec.toCombinatorialFoam.verts := s(v0, v3)
    e ∈ overlapSpec.toCombinatorialFoam.G.edgeSet ∧
    overlapSpec.toCombinatorialFoam.isBoundaryVertex v0 ∧
    ¬ overlapSpec.toCombinatorialFoam.isBoundaryVertex v3 ∧
    (edgeNeighbors overlapSpec.toCombinatorialFoam e).card = 2 ∧
    (vertexNeighbors overlapSpec.toCombinatorialFoam e).card = 1 ∧
    ¬ Disjoint (edgeNeighbors overlapSpec.toCombinatorialFoam e)
        (vertexNeighbors overlapSpec.toCombinatorialFoam e) ∧
    (allNeighbors overlapSpec.toCombinatorialFoam e).card = 2 ∧
    ¬ IsTypicalBoundaryEdge overlapSpec.toCombinatorialFoam e ∧
    ¬ IsTypicalEdge overlapSpec.toCombinatorialFoam e := by
  classical
  let v0 : overlapSpec.toCombinatorialFoam.verts := overlapSpec.tv 0
  let v3 : overlapSpec.toCombinatorialFoam.verts := overlapSpec.tv 3
  let e : Sym2 overlapSpec.toCombinatorialFoam.verts := s(v0, v3)
  let d := overlapSpec.sd 2
  have hadj : overlapSpec.toCombinatorialFoam.G.Adj v0 v3 := overlapSpec.adj_tv (by decide)
  have hp2 : overlapSpec.dartPair 2 = (0, 3) := by decide
  have hd_eq : s(d.fst, d.snd) = e := by simp [d, e, v0, v3, hp2]
  have hEdge : edgeNeighbors overlapSpec.toCombinatorialFoam e =
      {overlapSpec.sface 2, overlapSpec.sface 9} := by
    have hp := overlapSpec.edgeNeighbors_pair 2 (by decide) (by decide)
    have hsym : overlapSpec.symm30 2 = 9 := by rw [TenVertSpec.symm30_apply]; decide
    rw [← hd_eq, ← hsym]; exact hp
  have hEdgeCard : (edgeNeighbors overlapSpec.toCombinatorialFoam e).card = 2 := by
    rw [hEdge, Finset.card_pair]
    exact overlapSpec.sface_ne (by decide)
  have hVmem : overlapSpec.sface 12 ∈ vertexNeighbors overlapSpec.toCombinatorialFoam e := by
    rw [← hd_eq]
    refine overlapSpec.mem_vertexNeighbors30 2 12 (by decide) ?_
      (by decide) (by decide) (by decide) (by decide)
    have hp12 : overlapSpec.dartPair 12 = (4, 3) := by decide
    simp [hp12, hp2]
  have hVert : vertexNeighbors overlapSpec.toCombinatorialFoam e = {overlapSpec.sface 12} := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr hVmem)
    rw [← hd_eq] at hx
    rcases overlapSpec.vertexNeighbors_subset 2 hx with rfl | rfl
    · rw [show overlapSpec.symm30 (overlapSpec.rot30 2) = 6 by
        rw [TenVertSpec.rot30_apply, TenVertSpec.symm30_apply, TenVertSpec.symm30_apply]; decide]
        at hx
      exact ((overlapSpec.sface_mem_innerFaces_iff 6).not.mpr (by decide)
        ((mem_vertexNeighbors_iff _ _ _).mp hx).1).elim
    · rw [show overlapSpec.symm30 (overlapSpec.rot30 (overlapSpec.symm30 2)) = 12 by
        rw [TenVertSpec.rot30_apply, TenVertSpec.symm30_apply, TenVertSpec.symm30_apply,
          TenVertSpec.symm30_apply]; decide]
      exact Finset.mem_singleton_self _
  have hVertCard : (vertexNeighbors overlapSpec.toCombinatorialFoam e).card = 1 := by
    rw [hVert, Finset.card_singleton]
  have hSame : overlapSpec.sface 12 = overlapSpec.sface 2 :=
    overlapSpec.sface_eq_iff.mpr (by decide)
  have hNotDisj : ¬ Disjoint (edgeNeighbors overlapSpec.toCombinatorialFoam e)
      (vertexNeighbors overlapSpec.toCombinatorialFoam e) := by
    rw [hEdge, hVert, hSame, Finset.disjoint_singleton_right]
    simp
  have hAllCard : (allNeighbors overlapSpec.toCombinatorialFoam e).card = 2 := by
    rw [allNeighbors_eq_union, hEdge, hVert, hSame,
      show ({overlapSpec.sface 2, overlapSpec.sface 9} ∪
          {overlapSpec.sface 2} : Finset _) =
        {overlapSpec.sface 2, overlapSpec.sface 9} by ext x; simp,
      Finset.card_pair]
    exact overlapSpec.sface_ne (by decide)
  have hbd0 : overlapSpec.toCombinatorialFoam.isBoundaryVertex v0 := by
    rw [overlapSpec.isBoundaryVertex_iff]; decide
  have hbd3 : ¬ overlapSpec.toCombinatorialFoam.isBoundaryVertex v3 := by
    rw [overlapSpec.isBoundaryVertex_iff]; decide
  have hNotTypBdry : ¬ IsTypicalBoundaryEdge overlapSpec.toCombinatorialFoam e := by
    rintro ⟨d', hd', hcases⟩
    rcases hcases with ⟨_, _, _, hdisj⟩ | ⟨hb1, hb2, _⟩
    · exact hNotDisj hdisj
    · rcases Sym2.eq_iff.mp (hd'.trans hd_eq) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hbd3 (h2 ▸ hb2)
      · exact hbd3 (h1 ▸ hb1)
  have hNotTyp : ¬ IsTypicalEdge overlapSpec.toCombinatorialFoam e := by
    rintro (⟨d', hd', hb1, hb2, _⟩ | hbdry)
    · have hm : v0 ∈ s(d'.fst, d'.snd) := by
        rw [hd']; exact Sym2.mem_mk_left v0 v3
      rcases Sym2.mem_iff.mp hm with h | h
      · rw [← h] at hb1; exact hb1 hbd0
      · rw [← h] at hb2; exact hb2 hbd0
    · exact hNotTypBdry hbdry
  exact ⟨hadj, hbd0, hbd3, hEdgeCard, hVertCard, hNotDisj, hAllCard, hNotTypBdry, hNotTyp⟩

/-- **Erratum 3 (`arXiv:2101.00966v2`, `manuscript.tex:585-587`, Definition 5(a))**:
Literal Definition 5(a) without disjointness admits `e = s(0, 3)` in `errataOverlapFoam`, which
has exactly one endpoint on `∂S` (`0 ∈ ∂S`, `3 ∉ ∂S`), `(edgeNeighbors).card = 2`, and
`(vertexNeighbors).card = 1`, **yet** its vertex neighbor coincides with an edge neighbor
(`¬ Disjoint`, `(allNeighbors).card = 2`), so it fails repaired `IsTypicalBoundaryEdge` and
`IsTypicalEdge`. -/
theorem erratum_def5a_without_disjoint :
    let v0 : errataOverlapFoam.verts := ⟨0, mem_errataOverlapFoam_verts (by decide)⟩
    let v3 : errataOverlapFoam.verts := ⟨3, mem_errataOverlapFoam_verts (by decide)⟩
    let e : Sym2 errataOverlapFoam.verts := s(v0, v3)
    e ∈ errataOverlapFoam.G.edgeSet ∧
    errataOverlapFoam.isBoundaryVertex v0 ∧
    ¬ errataOverlapFoam.isBoundaryVertex v3 ∧
    (edgeNeighbors errataOverlapFoam e).card = 2 ∧
    (vertexNeighbors errataOverlapFoam e).card = 1 ∧
    ¬ Disjoint (edgeNeighbors errataOverlapFoam e) (vertexNeighbors errataOverlapFoam e) ∧
    (allNeighbors errataOverlapFoam e).card = 2 ∧
    ¬ IsTypicalBoundaryEdge errataOverlapFoam e ∧
    ¬ IsTypicalEdge errataOverlapFoam e :=
  erratum_def5a_aux

private lemma erratum_def6_aux :
    let v0 : adjSpec.toCombinatorialFoam.verts := adjSpec.tv 0
    let v3 : adjSpec.toCombinatorialFoam.verts := adjSpec.tv 3
    let e : Sym2 adjSpec.toCombinatorialFoam.verts := s(v0, v3)
    let d : adjSpec.toCombinatorialFoam.G.Dart := adjSpec.sd 2
    d.fst = v0 ∧
    d.snd = v3 ∧
    e ∈ adjSpec.toCombinatorialFoam.G.edgeSet ∧
    IsTypicalBoundaryEdge adjSpec.toCombinatorialFoam e ∧
    (∀ f ∈ vertexNeighbors adjSpec.toCombinatorialFoam e,
      4 ≤ faceSize adjSpec.toCombinatorialFoam.M f) ∧
    (∃ f ∈ edgeNeighbors adjSpec.toCombinatorialFoam e,
      4 ≤ faceSize adjSpec.toCombinatorialFoam.M f) ∧
    adjSpec.toCombinatorialFoam.G.Adj (u1OfDart adjSpec.toCombinatorialFoam.M d)
      (u2OfDart adjSpec.toCombinatorialFoam.M d) ∧
    (adjSpec.toCombinatorialFoam.outer.filter fun v ↦ v ≠ d.fst ∧ v ≠ d.snd).length = 2 ∧
    ¬ IsRupturable adjSpec.toCombinatorialFoam e := by
  classical
  let v0 : adjSpec.toCombinatorialFoam.verts := adjSpec.tv 0
  let v3 : adjSpec.toCombinatorialFoam.verts := adjSpec.tv 3
  let e : Sym2 adjSpec.toCombinatorialFoam.verts := s(v0, v3)
  let d : adjSpec.toCombinatorialFoam.G.Dart := adjSpec.sd 2
  have hadj : adjSpec.toCombinatorialFoam.G.Adj v0 v3 := adjSpec.adj_tv (by decide)
  have hp2 : adjSpec.dartPair 2 = (0, 3) := by decide
  have hf_eq : d.fst = v0 := by simp [d, v0, hp2]
  have hs_eq : d.snd = v3 := by simp [d, v3, hp2]
  have hd_eq : s(d.fst, d.snd) = e := by rw [hf_eq, hs_eq]
  have hEdge : edgeNeighbors adjSpec.toCombinatorialFoam e =
      {adjSpec.sface 2, adjSpec.sface 9} := by
    have hp := adjSpec.edgeNeighbors_pair 2 (by decide) (by decide)
    have hsym : adjSpec.symm30 2 = 9 := by rw [TenVertSpec.symm30_apply]; decide
    rw [← hd_eq, ← hsym]; exact hp
  have hEdgeCard : (edgeNeighbors adjSpec.toCombinatorialFoam e).card = 2 := by
    rw [hEdge, Finset.card_pair]; exact adjSpec.sface_ne (by decide)
  have hVmem : adjSpec.sface 18 ∈ vertexNeighbors adjSpec.toCombinatorialFoam e := by
    rw [← hd_eq]
    refine adjSpec.mem_vertexNeighbors30 2 18 (by decide) ?_
      (by decide) (by decide) (by decide) (by decide)
    have hp18 : adjSpec.dartPair 18 = (6, 3) := by decide
    simp [hp18, hp2]
  have hVert : vertexNeighbors adjSpec.toCombinatorialFoam e = {adjSpec.sface 18} := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr hVmem)
    rw [← hd_eq] at hx
    rcases adjSpec.vertexNeighbors_subset 2 hx with rfl | rfl
    · rw [show adjSpec.symm30 (adjSpec.rot30 2) = 6 by
        rw [TenVertSpec.rot30_apply, TenVertSpec.symm30_apply, TenVertSpec.symm30_apply]; decide]
        at hx
      exact ((adjSpec.sface_mem_innerFaces_iff 6).not.mpr (by decide)
        ((mem_vertexNeighbors_iff _ _ _).mp hx).1).elim
    · rw [show adjSpec.symm30 (adjSpec.rot30 (adjSpec.symm30 2)) = 18 by
        rw [TenVertSpec.rot30_apply, TenVertSpec.symm30_apply, TenVertSpec.symm30_apply,
          TenVertSpec.symm30_apply]; decide]
      exact Finset.mem_singleton_self _
  have hDisj : Disjoint (edgeNeighbors adjSpec.toCombinatorialFoam e)
      (vertexNeighbors adjSpec.toCombinatorialFoam e) := by
    rw [hEdge, hVert, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨adjSpec.sface_ne (by decide), adjSpec.sface_ne (by decide)⟩
  have hbd0 : adjSpec.toCombinatorialFoam.isBoundaryVertex v0 := by
    rw [adjSpec.isBoundaryVertex_iff]; decide
  have hbd3 : ¬ adjSpec.toCombinatorialFoam.isBoundaryVertex v3 := by
    rw [adjSpec.isBoundaryVertex_iff]; decide
  have hTyp : IsTypicalBoundaryEdge adjSpec.toCombinatorialFoam e := by
    refine ⟨d, hd_eq, Or.inl ⟨?_, hEdgeCard, by rw [hVert, Finset.card_singleton], hDisj⟩⟩
    change adjSpec.toCombinatorialFoam.isBoundaryVertex v0 ≠
      adjSpec.toCombinatorialFoam.isBoundaryVertex v3
    simp [hbd0, hbd3]
  have hVert4 : ∀ f ∈ vertexNeighbors adjSpec.toCombinatorialFoam e,
      4 ≤ faceSize adjSpec.toCombinatorialFoam.M f := by
    intro f hf
    rw [hVert, Finset.mem_singleton] at hf
    subst hf
    rw [adjSpec.sfaceSize 18]
    decide
  have hEdge4 : ∃ f ∈ edgeNeighbors adjSpec.toCombinatorialFoam e,
      4 ≤ faceSize adjSpec.toCombinatorialFoam.M f := by
    refine ⟨adjSpec.sface 2, hEdge ▸ Finset.mem_insert_self _ _, ?_⟩
    rw [adjSpec.sfaceSize 2]
    decide
  have hu1 : u1OfDart adjSpec.toCombinatorialFoam.M d = adjSpec.tv 1 := by
    rw [u1OfDart_def, adjSpec.sd_rotInv]
    have h0 : adjSpec.rot30⁻¹ 2 = 0 := by
      rw [TenVertSpec.rot30_inv_eq, TenVertSpec.symm30_apply]; decide
    have hp0 : adjSpec.dartPair 0 = (0, 1) := by decide
    rw [h0, TenVertSpec.sd_snd, hp0]
  have hu2 : u2OfDart adjSpec.toCombinatorialFoam.M d = adjSpec.tv 2 := by
    rw [u2OfDart_def, adjSpec.sd_rot]
    have h1 : adjSpec.rot30 2 = 1 := by
      rw [TenVertSpec.rot30_apply, TenVertSpec.symm30_apply]; decide
    have hp1 : adjSpec.dartPair 1 = (0, 2) := by decide
    rw [h1, TenVertSpec.sd_snd, hp1]
  have hadj12 : adjSpec.toCombinatorialFoam.G.Adj (u1OfDart adjSpec.toCombinatorialFoam.M d)
      (u2OfDart adjSpec.toCombinatorialFoam.M d) := by
    rw [hu1, hu2]; exact adjSpec.adj_tv (by decide)
  have hfilt :
      (adjSpec.toCombinatorialFoam.outer.filter fun v ↦ v ≠ d.fst ∧ v ≠ d.snd).length = 2 := by
    rw [adjSpec.outer_eq, hf_eq, hs_eq]
    have h01 : adjSpec.tv 0 ≠ adjSpec.tv 1 := fun h ↦ by cases adjSpec.tv_inj h
    have h03 : adjSpec.tv 0 ≠ adjSpec.tv 3 := fun h ↦ by cases adjSpec.tv_inj h
    have h10 : adjSpec.tv 1 ≠ adjSpec.tv 0 := h01.symm
    have h13 : adjSpec.tv 1 ≠ adjSpec.tv 3 := fun h ↦ by cases adjSpec.tv_inj h
    have h20 : adjSpec.tv 2 ≠ adjSpec.tv 0 := fun h ↦ by cases adjSpec.tv_inj h
    have h23 : adjSpec.tv 2 ≠ adjSpec.tv 3 := fun h ↦ by cases adjSpec.tv_inj h
    simp [v0, v3, h03, h10, h13, h20, h23]
  have hNotRup : ¬ IsRupturable adjSpec.toCombinatorialFoam e := fun hrup ↦
    ((hrup.2.2.2 d hd_eq).1) hadj12
  exact ⟨hf_eq, hs_eq, hadj, hTyp, hVert4, hEdge4, hadj12, hfilt, hNotRup⟩

/-- **Erratum 4 (`arXiv:2101.00966v2`, `manuscript.tex:610-615, 721-726`, Def. 6 & Thm. 1)**:
On `errataAdjFoam`, edge `e = s(0, 3)` satisfies repaired `IsTypicalBoundaryEdge` (hence
`IsTypicalEdge`), every vertex neighbor has `≥ 4` sides (`5`), and an edge neighbor has `≥ 4`
sides (`5`), fulfilling every condition of literal Definition 6; **yet** `u₁ = 1` and `u₂ = 2` are
already adjacent (`G.Adj 1 2`) and removing `0 ∈ ∂S` leaves only `2 < 3` outer vertices, so
`¬ IsRupturable errataAdjFoam e`. -/
theorem erratum_def6_literal_closure_fails :
    let v0 : errataAdjFoam.verts := ⟨0, mem_errataAdjFoam_verts (by decide)⟩
    let v3 : errataAdjFoam.verts := ⟨3, mem_errataAdjFoam_verts (by decide)⟩
    let e : Sym2 errataAdjFoam.verts := s(v0, v3)
    ∃ d : errataAdjFoam.G.Dart,
      d.fst = v0 ∧
      d.snd = v3 ∧
      e ∈ errataAdjFoam.G.edgeSet ∧
      IsTypicalBoundaryEdge errataAdjFoam e ∧
      (∀ f ∈ vertexNeighbors errataAdjFoam e, 4 ≤ faceSize errataAdjFoam.M f) ∧
      (∃ f ∈ edgeNeighbors errataAdjFoam e, 4 ≤ faceSize errataAdjFoam.M f) ∧
      errataAdjFoam.G.Adj (u1OfDart errataAdjFoam.M d) (u2OfDart errataAdjFoam.M d) ∧
      (errataAdjFoam.outer.filter fun v ↦ v ≠ d.fst ∧ v ≠ d.snd).length = 2 ∧
      ¬ IsRupturable errataAdjFoam e :=
  ⟨adjSpec.sd 2, erratum_def6_aux⟩

/-- **Erratum 5 (`arXiv:2101.00966v2`, `manuscript.tex:664`, Eq. `facerepend` vs. Figure 3(b))**:
Literal Eq. (`facerepend`) reverses `[v₁, v₂, A₃]` to `[v₂, v₁, A₃]`, placing dart `(v₂ → v₁)` in
`f₂'`. On `edgeRupture cubeCombFoam s(4, 5)` (`d = (4 → 5)`), dart `dv12 = (v₁ → v₂)` belongs to
the `3`-gon `f₂'`, whereas `dv21 = (v₂ → v₁)` belongs to the `4`-gon `f₃'` together with
`du12 = (u₁ → u₂)` and does **not** lie in `f₂'`. -/
theorem erratum_def7_facerepend_reversed :
    let v4 : cubeCombFoam.verts := ⟨4, mem_cubeCombFoam_verts (by decide)⟩
    let v5 : cubeCombFoam.verts := ⟨5, mem_cubeCombFoam_verts (by decide)⟩
    ∃ d : cubeCombFoam.G.Dart,
      d.fst = v4 ∧
      d.snd = v5 ∧
      let 𝒢' := edgeRupture cubeCombFoam s(d.fst, d.snd)
      ∃ dv12 dv21 du12 : 𝒢'.G.Dart,
        dv12.fst.1 = (v1OfDart cubeCombFoam.M d).1 ∧
        dv12.snd.1 = (v2OfDart cubeCombFoam.M d).1 ∧
        dv21 = dv12.symm ∧
        du12.fst.1 = (u1OfDart cubeCombFoam.M d).1 ∧
        du12.snd.1 = (u2OfDart cubeCombFoam.M d).1 ∧
        𝒢'.M.SameFace dv21 du12 ∧
        ¬ 𝒢'.M.SameFace dv12 dv21 ∧
        faceSize 𝒢'.M (Quotient.mk _ dv12) = 3 ∧
        faceSize 𝒢'.M (Quotient.mk _ dv21) = 4 ∧
        faceSize 𝒢'.M (Quotient.mk _ du12) = 4 ∧
        faceSize 𝒢'.M (Quotient.mk _ dv12) ≠ faceSize 𝒢'.M (Quotient.mk _ du12) := by
  let v4 : cubeCombFoam.verts := ⟨4, mem_cubeCombFoam_verts (by decide)⟩
  let v5 : cubeCombFoam.verts := ⟨5, mem_cubeCombFoam_verts (by decide)⟩
  have htyp := cube_interior_edge_rupturable.1
  have hrup_e : IsRupturable cubeCombFoam s(v4, v5) := cube_interior_edge_rupturable.2
  have hadj45 : cubeCombFoam.G.Adj v4 v5 := by
    rcases htyp with ⟨d', hd', _⟩
    dsimp only [v4, v5]
    rcases Sym2.eq_iff.mp hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact d'.adj
    · rw [← h2, ← h1]; exact d'.adj.symm
  let d : cubeCombFoam.G.Dart := ⟨(v4, v5), hadj45⟩
  have hrup : IsRupturable cubeCombFoam s(d.fst, d.snd) := hrup_e
  have hnb : ¬ cubeCombFoam.isBoundaryVertex d.snd := by
    rcases htyp with ⟨d', hd', hb1, hb2, _⟩
    rcases Sym2.mem_iff.mp (hd' ▸ Sym2.mem_mk_right v4 v5) with eq1 | eq2
    · exact fun hb ↦ hb1 (eq1 ▸ hb)
    · exact fun hb ↦ hb2 (eq2 ▸ hb)
  obtain ⟨dv12, dv21, du12, hf1, hs1, hsym, hu1, hu2, hsame, hnsame, hf3_eq, hf2_eq⟩ :=
    edgeRupture_fig3b_darts hrup
  let S : RuptureSite := ⟨cubeCombFoam, d, hrup⟩
  have hd_in : Quotient.mk _ d ∈ cubeCombFoam.innerFaces :=
    (CombinatorialFoam.mem_innerFaces_iff _ _).mpr S.d_not_outerFace
  have hds_in : Quotient.mk _ d.symm ∈ cubeCombFoam.innerFaces :=
    (CombinatorialFoam.mem_innerFaces_iff _ _).mpr S.d_symm_not_outerFace
  let dv1 : cubeCombFoam.G.Dart := ⟨(v1OfDart cubeCombFoam.M d, d.snd), (adj_v1OfDart _ d).symm⟩
  have hdv1_in : Quotient.mk _ dv1 ∈ cubeCombFoam.innerFaces := by
    rw [CombinatorialFoam.mem_innerFaces_iff]
    change Quotient.mk _ S.yv1.1 ≠ cubeCombFoam.outerFace
    rw [ne_eq, S.f2_eq_outerFace_iff]
    exact (cubeCombFoam.isBoundaryVertex_def _).not.mp hnb
  have hs_d : faceSize cubeCombFoam.M (Quotient.mk _ d) = 4 := cube_faceSize_eq_four _ hd_in
  have hs_ds : faceSize cubeCombFoam.M (Quotient.mk _ d.symm) = 4 := cube_faceSize_eq_four _ hds_in
  have hs_v1 : faceSize cubeCombFoam.M (Quotient.mk _ dv1) = 4 := cube_faceSize_eq_four _ hdv1_in
  have hf2_eq' := hf2_eq hnb
  change faceSize (edgeRupture cubeCombFoam s(d.fst, d.snd)).M (Quotient.mk _ dv12) + 1 =
    faceSize cubeCombFoam.M (Quotient.mk _ dv1) at hf2_eq'
  have hsz2 : faceSize (edgeRupture cubeCombFoam s(d.fst, d.snd)).M (Quotient.mk _ dv12) = 3 := by
    omega
  have hsz3_u : faceSize (edgeRupture cubeCombFoam s(d.fst, d.snd)).M (Quotient.mk _ du12) = 4 := by
    omega
  have hsz3_v : faceSize (edgeRupture cubeCombFoam s(d.fst, d.snd)).M (Quotient.mk _ dv21) = 4 := by
    have hq : (Quotient.mk (Equiv.Perm.SameCycle.setoid
        (edgeRupture cubeCombFoam s(d.fst, d.snd)).M.facePerm) dv21) =
        Quotient.mk _ du12 := Quotient.sound hsame
    rw [hq]; exact hsz3_u
  exact ⟨d, rfl, rfl, dv12, dv21, du12, hf1, hs1, hsym, hu1, hu2, hsame, hnsame, hsz2, hsz3_v,
    hsz3_u, by omega⟩

/-- **Erratum 6 (`arXiv:2101.00966v2`, `manuscript.tex:1120`, Eq. `foam2nd`)**:
The literal printed `- 126 u₃²` in Eq. (`foam2nd`) disagrees with the true coefficient `+ 126 u₃²`
of `foam1nd`: for `u = 1_{3} + 1_{4}`, all kinetic assumptions hold (`0 ≤ u`, finite second moment,
`0 < sideSum u = 7`, `3 u₃ = 3 < 7`), yet `foam1nd u ≠ literalFoam2ndRHS (moment1 u) (moment2 u)`
`(u 3)` (`exactFoam2ndRHS 7 25 1 - literalFoam2ndRHS 7 25 1 = 63 / 10`). -/
theorem erratum_eq_foam2nd_literal :
    let u : ℕ → ℝ := fun n ↦ if n = 3 ∨ n = 4 then 1 else 0
    (∀ k, 3 ≤ k → 0 ≤ u k) ∧
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * u k) ∧
    0 < sideSum u ∧
    3 * u 3 < sideSum u ∧
    moment1 u = 7 ∧
    moment2 u = 25 ∧
    foam1nd u = exactFoam2ndRHS (moment1 u) (moment2 u) (u 3) ∧
    foam1nd u ≠ literalFoam2ndRHS (moment1 u) (moment2 u) (u 3) := by
  let u : ℕ → ℝ := fun n ↦ if n = 3 ∨ n = 4 then 1 else 0
  have hu : ∀ k, 3 ≤ k → 0 ≤ u k := fun k _ ↦ by
    dsimp [u]; split_ifs <;> norm_num
  have hsupp : ∀ {f : ℕ → ℝ}, (∀ k, 5 ≤ k → f k = 0) →
      Summable f ∧ (∑' k : ℕ, f k) = ∑ k ∈ Finset.range 5, f k := fun h0 ↦
    ⟨summable_of_ne_finset_zero (s := Finset.range 5) fun k hk ↦
        h0 k (by simpa [Finset.mem_range] using hk),
      tsum_eq_sum fun k hk ↦ h0 k (by simpa [Finset.mem_range] using hk)⟩
  have hsum2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * u k) :=
    (hsupp fun k hk ↦ by dsimp [u]; split_ifs <;> [omega; ring]).1
  have hm1 : moment1 u = 7 := by
    rw [moment1_def, (hsupp fun k hk ↦ by dsimp [u]; split_ifs <;> first | omega | ring).2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [u]; norm_num
  have hm2 : moment2 u = 25 := by
    rw [moment2_def, (hsupp fun k hk ↦ by dsimp [u]; split_ifs <;> first | omega | ring).2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [u]; norm_num
  have hS : 0 < sideSum u := by rw [← moment1_eq_sideSum, hm1]; norm_num
  have hu3 : u 3 = 1 := by simp [u]
  have h3u : 3 * u 3 < sideSum u := by rw [← moment1_eq_sideSum, hm1, hu3]; norm_num
  have hex : foam1nd u = exactFoam2ndRHS (moment1 u) (moment2 u) (u 3) :=
    foam1nd_eq_exactFoam2ndRHS hu hsum2 hS h3u
  have hne : exactFoam2ndRHS (moment1 u) (moment2 u) (u 3) ≠
      literalFoam2ndRHS (moment1 u) (moment2 u) (u 3) := by
    rw [hm1, hm2, hu3, exactFoam2ndRHS_def, literalFoam2ndRHS_def]
    norm_num
  exact ⟨hu, hsum2, hS, h3u, hm1, hm2, hex, hex ▸ hne⟩

end ErrataDisproofs

end Papers.arxiv_2101_00966
