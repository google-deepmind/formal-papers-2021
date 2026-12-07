module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Probability.Percolation.PlanarDuality
public import PaperLib.Probability.SpinGlassConformalKPZ.HexLattice
public import Papers.arxiv_2107_11706.StarElimination

/-!
# Infinite Planar Regular Lattices: Square, Hexagonal, and Triangular

This module formalizes the exact total difference chromatic numbers of the three planar regular
infinite tilings from Section 3 ("Total difference labeling of infinite graphs") of Benson-Tilsen,
Brock, Faunce, Kumar, Stein, and Zelinsky, *Total Difference Chromatic Numbers of Regular Infinite
Graphs* (`arXiv:2107.11706v3`), under standard Lean axioms:

1. **Infinite square lattice $\Omega_S$ (`Combinatorics.Grid.gridGraphZ2` and
   `intLatticeGraph 2`)**: The periodic $8$-total difference vertex labeling
   `squareLatticeLabeling`, exact evaluations `totalDiffChromaticNumber_gridGraphZ2` and
   `totalDiffChromaticNumber_intLatticeGraph_two` ($\chi_{td}(\Omega_S) = 8$, bridged via
   `Combinatorics.Grid.gridGraphZ2IsoIntLatticeTwo`), and the $4$-regular star-elimination
   terminal-cardinality witness `exists_starEliminationSeq_and_hasTotalDiffLabeling_gridGraphZ2`.
2. **Infinite hexagonal lattice $\Omega_H$ (`brickworkGraphZ2` and
   `ProbabilityTheory.hexGraph`)**: The planar brickwork spanning subgraph `brickworkGraphZ2` of
   `gridGraphZ2`, explicit graph isomorphism `hexGraphIsoBrickwork` with the Voronoi dual
   hexagonal lattice `ProbabilityTheory.hexGraph`, the periodic $7$-total difference vertex
   labeling `hexBrickworkLabeling`, and exact evaluations
   `totalDiffChromaticNumber_brickworkGraphZ2` and `totalDiffChromaticNumber_hexGraph`
   ($\chi_{td}(\Omega_H) = 7$).
3. **Infinite triangular lattice $\Omega_T$ (`triangularLatticeGraph`)**: Spanning-subgraph
   inclusion `gridGraphZ2_le_triangularLatticeGraph`, the periodic modulus-$9$ $12$-total
   difference vertex labeling `triangularLatticeLabeling` using `{1, 2, 3, 7, 8, 9, 10, 11, 12}`,
   exact evaluation `totalDiffChromaticNumber_triangularLatticeGraph`
   ($\chi_{td}(\Omega_T) = 12$), and the finite $6 \times 4$ patch double witness
   `hasLabelDouble_triangularPatchLabeling` alongside
   `not_isTotalDiffVertexLabeling_triangularPatchLabeling` and the label-$7$ obstruction showing
   no $12$-total difference labeling of $\Omega_T$ can realize `{1, 2, 3, 4, 5, 7, 9, 10, 11, 12}`
   at a degree-$6$ vertex (`not_isTotalDiffVertexLabeling_eq_seven_of_subset`).

## Main declarations

- **Square lattice**: `squareLatticeLabeling`, `squareLatticeLabeling_def`,
  `isTotalDiffVertexLabeling_squareLatticeLabeling`, `totalDiffChromaticNumber_gridGraphZ2`,
  `totalDiffChromaticNumber_intLatticeGraph_two`,
  `exists_starEliminationSeq_and_hasTotalDiffLabeling_gridGraphZ2`.
- **Hexagonal lattice**: `brickworkGraphZ2`, `brickworkGraphZ2_def`, `brickworkGraphZ2_adj`,
  `brickworkGraphZ2_le_gridGraphZ2`, `hexGraphIsoBrickwork`, `hexGraphIsoBrickwork_def`,
  `hexGraphIsoBrickwork_apply_false`, `hexGraphIsoBrickwork_apply_true`,
  `hexGraphIsoBrickwork_symm_apply`, `hexBrickworkLabeling`, `hexBrickworkLabeling_def`,
  `isTotalDiffVertexLabeling_hexBrickworkLabeling`, `totalDiffChromaticNumber_brickworkGraphZ2`,
  `totalDiffChromaticNumber_hexGraph`.
- **Triangular lattice**: `gridGraphZ2_le_triangularLatticeGraph`, `triangularLatticeLabeling`,
  `triangularLatticeLabeling_def`, `isTotalDiffVertexLabeling_triangularLatticeLabeling`,
  `totalDiffChromaticNumber_triangularLatticeGraph`, `triangularPatchLabeling`,
  `triangularPatchLabeling_def`, `hasLabelDouble_triangularPatchLabeling`,
  `not_isTotalDiffVertexLabeling_triangularPatchLabeling`,
  `not_isTotalDiffVertexLabeling_eq_seven_of_subset`.

## Source correspondence

Corresponds to the planar-lattice part of Section 3 ("Total difference labeling of infinite
graphs", lines 429–1084, together with the terminal-cardinality note on line 426) of
`arXiv:2107.11706v3` (`main.tex`):
- Line 426 (star-elimination terminal condition):
  `exists_starEliminationSeq_and_hasTotalDiffLabeling_gridGraphZ2`.
- Theorem 8 (`\label{Square lattice TDL is 8}`, lines 434–578, Figure 6):
  `squareLatticeLabeling`, `isTotalDiffVertexLabeling_squareLatticeLabeling`,
  `totalDiffChromaticNumber_gridGraphZ2`, `totalDiffChromaticNumber_intLatticeGraph_two`.
- Theorem 9 (lines 583–827, Figures 7 and 9): `brickworkGraphZ2`,
  `brickworkGraphZ2_le_gridGraphZ2`, `hexGraphIsoBrickwork`, `hexBrickworkLabeling`,
  `isTotalDiffVertexLabeling_hexBrickworkLabeling`, `totalDiffChromaticNumber_brickworkGraphZ2`,
  `totalDiffChromaticNumber_hexGraph`.
- Theorem 10 (lines 831–1084, Figures 10 and 12):
  `gridGraphZ2_le_triangularLatticeGraph`, `triangularLatticeLabeling`,
  `isTotalDiffVertexLabeling_triangularLatticeLabeling`,
  `totalDiffChromaticNumber_triangularLatticeGraph`, `triangularPatchLabeling`,
  `hasLabelDouble_triangularPatchLabeling`,
  `not_isTotalDiffVertexLabeling_triangularPatchLabeling`,
  `not_isTotalDiffVertexLabeling_eq_seven_of_subset`.

## Formalization Notes

- **Star-elimination terminal-set cardinality (line 426)**: Line 426 states that the existence of
  a star-elimination sequence for `(k, n)` precludes a `k`-regular `n`-total difference labeling
  without repeating the terminal condition `|S_m| ≤ k` from line 370. At `k = 4, n = 8`,
  `[Finset.Icc 1 8, (Finset.Icc 1 8).erase 4]` is a valid star-elimination sequence ending at
  cardinality `7 > 4`, whereas the `4`-regular square lattice `Combinatorics.Grid.gridGraphZ2`
  admits a proper `8`-total difference labeling
  (`exists_starEliminationSeq_and_hasTotalDiffLabeling_gridGraphZ2`).
- **Triangular-lattice finite patch illustration (Figure 12, lines 994–1083)**: In the `6 × 4`
  subgraph depicted in Figure 12, row `2` begins with `5` at `(0, 2)` and row `3` begins with
  `10` at `(0, 3)` across a vertical edge (`10 = 2 * 5`, witnessed by
  `hasLabelDouble_triangularPatchLabeling`). Moreover, the label `7` only admits five distinct
  differences `{2, 3, 4, 5, 6}` against `{1, 2, 3, 4, 5, 7, 9, 10, 11, 12}` and thus cannot
  appear at any degree-`6` vertex (`not_isTotalDiffVertexLabeling_eq_seven_of_subset`).
  Theorem 10 ($\chi_{td}(\Omega_T) = 12$) holds unconditionally via the periodic `9`-label
  construction `triangularLatticeLabeling` on `(x + 2 * y) % 9` using
  `{1, 2, 3, 7, 8, 9, 10, 11, 12}`.
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### Local-State Helper for Periodic Regular Graph Labelings -/

section LocalStateHelper

private lemma isTotalDiffVertexLabeling_of_local_state {V S : Type*} {G : SimpleGraph V}
    {d k : ℕ} {f : V → ℕ} (state : V → S) (labelOf : S → ℕ) (nbr : V → Fin d → V)
    (shift : S → Fin d → S) (hf : ∀ v, f v = labelOf (state v))
    (hnbr : ∀ v w, G.Adj v w → ∃ i : Fin d, nbr v i = w)
    (hshift : ∀ v (i : Fin d), state (nbr v i) = shift (state v) i)
    (hIcc : ∀ s : S, labelOf s ∈ Set.Icc 1 k)
    (hedge : ∀ (s : S) (i : Fin d),
      labelOf (shift s i) ≠ labelOf s ∧
        labelOf (shift s i) ≠ 2 * labelOf s ∧
        labelOf s ≠ 2 * labelOf (shift s i))
    (hpath : ∀ (s : S) (i j : Fin d), i ≠ j →
      Nat.dist (labelOf (shift s i)) (labelOf s) ≠
        Nat.dist (labelOf s) (labelOf (shift s j))) :
    IsTotalDiffVertexLabeling G k f := by
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  refine ⟨fun v ↦ hf v ▸ hIcc (state v), ?_, ?_⟩
  · intro u v huv
    obtain ⟨i, rfl⟩ := hnbr v u huv.symm
    rw [hf (nbr v i), hf v, hshift v i]
    exact hedge (state v) i
  · intro u v w huv hvw huw
    obtain ⟨i, rfl⟩ := hnbr v u huv.symm
    obtain ⟨j, rfl⟩ := hnbr v w hvw
    have hij : i ≠ j := fun h ↦ huw (congrArg (nbr v) h)
    rw [hf (nbr v i), hf v, hf (nbr v j), hshift v i, hshift v j]
    exact hpath (state v) i j hij

end LocalStateHelper

/-! ### 1. Infinite Square Lattice $\Omega_S$ -/

section SquareLattice

/-- Periodic `8`-total difference vertex labeling of the infinite square lattice `ℤ × ℤ` using
the six labels `{1, 2, 3, 6, 7, 8}` with period `(3, 6)`: even rows cycle through `[2, 3, 7]` and
odd rows cycle through `[8, 1, 6]`, shifting horizontally by `1` every two rows. -/
def squareLatticeLabeling (p : ℤ × ℤ) : ℕ :=
  let r := (p.1 + p.2 / 2) % 3
  if p.2 % 2 = 0 then
    match r with
    | 0 => 2
    | 1 => 3
    | _ => 7
  else
    match r with
    | 0 => 8
    | 1 => 1
    | _ => 6

/-- Definitional expansion of `squareLatticeLabeling`. -/
lemma squareLatticeLabeling_def (p : ℤ × ℤ) :
    squareLatticeLabeling p =
      let r := (p.1 + p.2 / 2) % 3
      if p.2 % 2 = 0 then
        match r with
        | 0 => 2
        | 1 => 3
        | _ => 7
      else
        match r with
        | 0 => 8
        | 1 => 1
        | _ => 6 := by rfl

private def sqState (p : ℤ × ℤ) : Fin 3 × Fin 2 :=
  (⟨((p.1 + p.2 / 2) % 3).toNat, by omega⟩, ⟨(p.2 % 2).toNat, by omega⟩)

private def sqLabelOf (s : Fin 3 × Fin 2) : ℕ :=
  if s.2.val = 0 then ![2, 3, 7] s.1 else ![8, 1, 6] s.1

private def sqNbr (p : ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (p.1 + 1, p.2)
  | ⟨1, _⟩ => (p.1 - 1, p.2)
  | ⟨2, _⟩ => (p.1, p.2 + 1)
  | ⟨3, _⟩ => (p.1, p.2 - 1)

private def sqShift (s : Fin 3 × Fin 2) : Fin 4 → Fin 3 × Fin 2
  | ⟨0, _⟩ => (⟨(s.1.val + 1) % 3, by omega⟩, s.2)
  | ⟨1, _⟩ => (⟨(s.1.val + 2) % 3, by omega⟩, s.2)
  | ⟨2, _⟩ =>
      if s.2.val = 0 then (s.1, ⟨1, by decide⟩)
      else (⟨(s.1.val + 1) % 3, by omega⟩, ⟨0, by decide⟩)
  | ⟨3, _⟩ =>
      if s.2.val = 0 then (⟨(s.1.val + 2) % 3, by omega⟩, ⟨1, by decide⟩)
      else (s.1, ⟨0, by decide⟩)

private lemma squareLatticeLabeling_eq_sqLabelOf (p : ℤ × ℤ) :
    squareLatticeLabeling p = sqLabelOf (sqState p) := by
  rw [squareLatticeLabeling_def]
  rcases (show (p.1 + p.2 / 2) % 3 = 0 ∨ (p.1 + p.2 / 2) % 3 = 1 ∨
      (p.1 + p.2 / 2) % 3 = 2 by omega) with hr0 | hr1 | hr2
  · rcases (show p.2 % 2 = 0 ∨ p.2 % 2 = 1 by omega) with hy0 | hy1
    · simp [sqState, sqLabelOf, hr0, hy0]
    · simp [sqState, sqLabelOf, hr0, hy1]
  · rcases (show p.2 % 2 = 0 ∨ p.2 % 2 = 1 by omega) with hy0 | hy1
    · simp [sqState, sqLabelOf, hr1, hy0]
    · simp [sqState, sqLabelOf, hr1, hy1]
  · rcases (show p.2 % 2 = 0 ∨ p.2 % 2 = 1 by omega) with hy0 | hy1
    · simp [sqState, sqLabelOf, hr2, hy0]
    · simp [sqState, sqLabelOf, hr2, hy1]

private lemma sqState_sqNbr (p : ℤ × ℤ) (i : Fin 4) :
    sqState (sqNbr p i) = sqShift (sqState p) i := by
  fin_cases i
  · refine Prod.ext (Fin.ext ?_) rfl; dsimp only [sqState, sqNbr, sqShift]; omega
  · refine Prod.ext (Fin.ext ?_) rfl; dsimp only [sqState, sqNbr, sqShift]; omega
  · rcases (show p.2 % 2 = 0 ∨ p.2 % 2 = 1 by omega) with hy0 | hy1
    · have ht : (p.2 % 2).toNat = 0 := by omega
      simp only [sqState, sqNbr, sqShift, ht, ↓reduceIte]
      ext <;> (dsimp only; omega)
    · have ht : (p.2 % 2).toNat = 1 := by omega
      simp only [sqState, sqNbr, sqShift, ht, Nat.one_ne_zero, ↓reduceIte]
      ext <;> (dsimp only; omega)
  · rcases (show p.2 % 2 = 0 ∨ p.2 % 2 = 1 by omega) with hy0 | hy1
    · have ht : (p.2 % 2).toNat = 0 := by omega
      simp only [sqState, sqNbr, sqShift, ht, ↓reduceIte]
      ext <;> (dsimp only; omega)
    · have ht : (p.2 % 2).toNat = 1 := by omega
      simp only [sqState, sqNbr, sqShift, ht, Nat.one_ne_zero, ↓reduceIte]
      ext <;> (dsimp only; omega)

/-- `squareLatticeLabeling` is a proper `8`-total difference vertex labeling of
`Combinatorics.Grid.gridGraphZ2`. -/
theorem isTotalDiffVertexLabeling_squareLatticeLabeling :
    IsTotalDiffVertexLabeling Combinatorics.Grid.gridGraphZ2 8 squareLatticeLabeling := by
  refine isTotalDiffVertexLabeling_of_local_state sqState sqLabelOf sqNbr sqShift
    squareLatticeLabeling_eq_sqLabelOf (fun v w hadj ↦ ?_) sqState_sqNbr
    (by decide) (by decide) (by decide)
  rcases Combinatorics.Grid.mem_gridNeighbors_iff.mp
      (Combinatorics.Grid.mem_gridNeighbors.mpr hadj) with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

/-- The total difference chromatic number of the infinite planar square lattice
`Combinatorics.Grid.gridGraphZ2` is `8`. -/
theorem totalDiffChromaticNumber_gridGraphZ2 :
    totalDiffChromaticNumber Combinatorics.Grid.gridGraphZ2 = 8 := by
  apply le_antisymm
  · exact totalDiffChromaticNumber_le_coe_iff.mpr
      (hasTotalDiffLabeling_iff_vertex.mpr
        ⟨squareLatticeLabeling, isTotalDiffVertexLabeling_squareLatticeLabeling⟩)
  · exact eight_le_totalDiffChromaticNumber_of_isRegularOfDegree_four
      Combinatorics.Grid.isRegularOfDegree_gridGraphZ2

/-- The total difference chromatic number of the `2`-dimensional integer lattice graph
`SimpleGraph.intLatticeGraph 2` is `8`. -/
theorem totalDiffChromaticNumber_intLatticeGraph_two :
    totalDiffChromaticNumber (intLatticeGraph 2) = 8 :=
  (totalDiffChromaticNumber_eq_of_iso Combinatorics.Grid.gridGraphZ2IsoIntLatticeTwo.symm).trans
    totalDiffChromaticNumber_gridGraphZ2

/-- The `4`-regular planar square grid `Combinatorics.Grid.gridGraphZ2` admits a proper `8`-total
difference labeling even though there exists a nonempty `(4, 8)` star-elimination sequence whose
terminal label set has cardinality strictly greater than `4`. -/
theorem exists_starEliminationSeq_and_hasTotalDiffLabeling_gridGraphZ2 :
    Combinatorics.Grid.gridGraphZ2.IsRegularOfDegree 4 ∧
      HasTotalDiffLabeling Combinatorics.Grid.gridGraphZ2 8 ∧
      ∃ S : List (Finset ℕ),
        IsStarEliminationSeq 4 8 S ∧ ∃ h : S ≠ [], 4 < (S.getLast h).card :=
  ⟨Combinatorics.Grid.isRegularOfDegree_gridGraphZ2,
    totalDiffChromaticNumber_le_coe_iff.mp totalDiffChromaticNumber_gridGraphZ2.le,
    [Finset.Icc 1 8, (Finset.Icc 1 8).erase 4],
    isStarEliminationSeq_four_eight_partial,
    List.cons_ne_nil _ _,
    by decide⟩

end SquareLattice

/-! ### 2. Infinite Hexagonal Lattice $\Omega_H$ and Brickwork Subgraph -/

section HexagonalLattice

/-- The `3`-regular planar brickwork graph on `ℤ × ℤ`, formed as a spanning subgraph of
`Combinatorics.Grid.gridGraphZ2` by keeping all horizontal unit edges and alternating vertical
unit edges according to the parity of `x + y`. -/
def brickworkGraphZ2 : SimpleGraph (ℤ × ℤ) where
  Adj u v :=
    (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ v.1 = u.1 - 1)) ∨
      (u.1 = v.1 ∧ ((Even (u.1 + u.2) ∧ v.2 = u.2 + 1) ∨ (Odd (u.1 + u.2) ∧ v.2 = u.2 - 1)))
  symm := ⟨fun u v h ↦ by
    simp only [Int.even_iff, Int.odd_iff] at h ⊢
    omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional expansion of `brickworkGraphZ2`. -/
lemma brickworkGraphZ2_def :
    brickworkGraphZ2 =
      { Adj := fun u v ↦
          (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ v.1 = u.1 - 1)) ∨
            (u.1 = v.1 ∧
              ((Even (u.1 + u.2) ∧ v.2 = u.2 + 1) ∨ (Odd (u.1 + u.2) ∧ v.2 = u.2 - 1)))
        symm := ⟨fun u v h ↦ by
          simp only [Int.even_iff, Int.odd_iff] at h ⊢
          omega⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := by rfl

@[simp, grind =]
theorem brickworkGraphZ2_adj {u v : ℤ × ℤ} :
    brickworkGraphZ2.Adj u v ↔
      (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ v.1 = u.1 - 1)) ∨
        (u.1 = v.1 ∧
          ((Even (u.1 + u.2) ∧ v.2 = u.2 + 1) ∨ (Odd (u.1 + u.2) ∧ v.2 = u.2 - 1))) := by rfl

/-- Decidable adjacency on `brickworkGraphZ2`. -/
instance instDecidableRelBrickworkGraphZ2Adj : DecidableRel brickworkGraphZ2.Adj :=
  fun u v ↦ decidable_of_iff
    ((u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ v.1 = u.1 - 1)) ∨
      (u.1 = v.1 ∧ (((u.1 + u.2) % 2 = 0 ∧ v.2 = u.2 + 1) ∨
        ((u.1 + u.2) % 2 = 1 ∧ v.2 = u.2 - 1))))
    (by
      rw [brickworkGraphZ2_adj]
      simp only [Int.even_iff, Int.odd_iff])

/-- `brickworkGraphZ2` is a spanning subgraph of `Combinatorics.Grid.gridGraphZ2`. -/
theorem brickworkGraphZ2_le_gridGraphZ2 :
    brickworkGraphZ2 ≤ Combinatorics.Grid.gridGraphZ2 := by
  intro u v hadj
  rw [brickworkGraphZ2_adj] at hadj
  rw [Combinatorics.Grid.gridGraphZ2_adj]
  omega

/-- Explicit graph isomorphism between the Voronoi dual hexagonal lattice
`ProbabilityTheory.hexGraph` on `(ℤ × ℤ) × Bool` and the planar brickwork graph
`brickworkGraphZ2` on `ℤ × ℤ`. -/
def hexGraphIsoBrickwork : ProbabilityTheory.hexGraph ≃g brickworkGraphZ2 where
  toFun
    | ((m, n), false) => (2 * m - n, n)
    | ((m, n), true) => (2 * m - n + 1, n)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then (((p.1 + p.2) / 2, p.2), false)
    else (((p.1 + p.2 - 1) / 2, p.2), true)
  left_inv := by
    rintro ⟨⟨m, n⟩, b⟩
    cases b <;> dsimp only
    · have h0 : (2 * m - n + n) % 2 = 0 := by omega
      simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true]
      omega
    · have h1 : (2 * m - n + 1 + n) % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceIte, Prod.mk.injEq, and_true]
      omega
  right_inv := by
    rintro ⟨x, y⟩
    dsimp only
    split_ifs with h <;> (simp only [Prod.mk.injEq, and_true]; omega)
  map_rel_iff' {z w} := by
    constructor
    · rcases z with ⟨⟨m₁, n₁⟩, b₁⟩
      rcases w with ⟨⟨m₂, n₂⟩, b₂⟩
      cases b₁ <;> cases b₂ <;>
        simp only [Equiv.coe_fn_mk, brickworkGraphZ2_adj, Int.even_iff, Int.odd_iff,
          ProbabilityTheory.hexGraph_adj] <;>
        intro hadj
      · change (n₁ = n₂ ∧ (2 * m₂ - n₂ = 2 * m₁ - n₁ + 1 ∨
            2 * m₂ - n₂ = 2 * m₁ - n₁ - 1)) ∨
            (2 * m₁ - n₁ = 2 * m₂ - n₂ ∧
              (((2 * m₁ - n₁ + n₁) % 2 = 0 ∧ n₂ = n₁ + 1) ∨
               ((2 * m₁ - n₁ + n₁) % 2 = 1 ∧ n₂ = n₁ - 1))) at hadj
        omega
      · change (n₁ = n₂ ∧ (2 * m₂ - n₂ + 1 = 2 * m₁ - n₁ + 1 ∨
            2 * m₂ - n₂ + 1 = 2 * m₁ - n₁ - 1)) ∨
            (2 * m₁ - n₁ = 2 * m₂ - n₂ + 1 ∧
              (((2 * m₁ - n₁ + n₁) % 2 = 0 ∧ n₂ = n₁ + 1) ∨
               ((2 * m₁ - n₁ + n₁) % 2 = 1 ∧ n₂ = n₁ - 1))) at hadj
        rcases hadj with ⟨hn, hm | hm⟩ | ⟨hm, ⟨_, hn⟩ | ⟨hodd, _⟩⟩
        · refine ⟨0, ?_⟩
          simp only [ProbabilityTheory.hexNeighbor_false_zero, Prod.mk.injEq, and_true]
          exact ⟨by omega, by omega⟩
        · refine ⟨2, ?_⟩
          simp only [ProbabilityTheory.hexNeighbor_false_two, Prod.mk_add_mk, Prod.mk.injEq,
            and_true]
          exact ⟨by omega, by omega⟩
        · refine ⟨1, ?_⟩
          simp only [ProbabilityTheory.hexNeighbor_false_one, Prod.mk_add_mk, Prod.mk.injEq,
            and_true]
          exact ⟨by omega, by omega⟩
        · exfalso; omega
      · change (n₁ = n₂ ∧ (2 * m₂ - n₂ = 2 * m₁ - n₁ + 1 + 1 ∨
            2 * m₂ - n₂ = 2 * m₁ - n₁ + 1 - 1)) ∨
            (2 * m₁ - n₁ + 1 = 2 * m₂ - n₂ ∧
              (((2 * m₁ - n₁ + 1 + n₁) % 2 = 0 ∧ n₂ = n₁ + 1) ∨
               ((2 * m₁ - n₁ + 1 + n₁) % 2 = 1 ∧ n₂ = n₁ - 1))) at hadj
        rcases hadj with ⟨hn, hm | hm⟩ | ⟨hm, ⟨hev, _⟩ | ⟨_, hn⟩⟩
        · refine ⟨0, ?_⟩
          simp only [ProbabilityTheory.hexNeighbor_true_zero, Prod.mk_add_mk, Prod.mk.injEq,
            and_true]
          exact ⟨by omega, by omega⟩
        · refine ⟨1, ?_⟩
          simp only [ProbabilityTheory.hexNeighbor_true_one, Prod.mk.injEq, and_true]
          exact ⟨by omega, by omega⟩
        · exfalso; omega
        · refine ⟨2, ?_⟩
          simp only [ProbabilityTheory.hexNeighbor_true_two, Prod.mk_add_mk, Prod.mk.injEq,
            and_true]
          exact ⟨by omega, by omega⟩
      · change (n₁ = n₂ ∧ (2 * m₂ - n₂ + 1 = 2 * m₁ - n₁ + 1 + 1 ∨
            2 * m₂ - n₂ + 1 = 2 * m₁ - n₁ + 1 - 1)) ∨
            (2 * m₁ - n₁ + 1 = 2 * m₂ - n₂ + 1 ∧
              (((2 * m₁ - n₁ + 1 + n₁) % 2 = 0 ∧ n₂ = n₁ + 1) ∨
               ((2 * m₁ - n₁ + 1 + n₁) % 2 = 1 ∧ n₂ = n₁ - 1))) at hadj
        exfalso; omega
    · rw [ProbabilityTheory.hexGraph_adj]
      rintro ⟨j, rfl⟩
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
        rcases j with ⟨_ | _ | _ | k, hk⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · omega
      rcases z with ⟨⟨m, n⟩, b⟩
      cases b <;> rcases hj with rfl | rfl | rfl
      · simp only [Equiv.coe_fn_mk, ProbabilityTheory.hexNeighbor_false_zero,
          brickworkGraphZ2_adj, Int.even_iff, Int.odd_iff]
        left; exact ⟨trivial, Or.inl trivial⟩
      · simp only [Equiv.coe_fn_mk, ProbabilityTheory.hexNeighbor_false_one, Prod.mk_add_mk,
          brickworkGraphZ2_adj, Int.even_iff, Int.odd_iff]
        right; refine ⟨by ring, Or.inl ⟨by omega, trivial⟩⟩
      · simp only [Equiv.coe_fn_mk, ProbabilityTheory.hexNeighbor_false_two, Prod.mk_add_mk,
          brickworkGraphZ2_adj, Int.even_iff, Int.odd_iff]
        left; exact ⟨by omega, Or.inr (by ring)⟩
      · simp only [Equiv.coe_fn_mk, ProbabilityTheory.hexNeighbor_true_zero, Prod.mk_add_mk,
          brickworkGraphZ2_adj, Int.even_iff, Int.odd_iff]
        left; exact ⟨by omega, Or.inl (by ring)⟩
      · simp only [Equiv.coe_fn_mk, ProbabilityTheory.hexNeighbor_true_one,
          brickworkGraphZ2_adj, Int.even_iff, Int.odd_iff]
        left; exact ⟨trivial, Or.inr (by ring)⟩
      · simp only [Equiv.coe_fn_mk, ProbabilityTheory.hexNeighbor_true_two, Prod.mk_add_mk,
          brickworkGraphZ2_adj, Int.even_iff, Int.odd_iff]
        right; refine ⟨by ring, Or.inr ⟨by omega, by omega⟩⟩

/-- Definitional expansion of the forward map of `hexGraphIsoBrickwork`. -/
lemma hexGraphIsoBrickwork_def (z : ProbabilityTheory.HexVertex) :
    hexGraphIsoBrickwork z =
      match z with
      | ((m, n), false) => (2 * m - n, n)
      | ((m, n), true) => (2 * m - n + 1, n) := by rfl

@[simp, grind =]
theorem hexGraphIsoBrickwork_apply_false (m n : ℤ) :
    hexGraphIsoBrickwork ((m, n), false) = (2 * m - n, n) := by rfl

@[simp, grind =]
theorem hexGraphIsoBrickwork_apply_true (m n : ℤ) :
    hexGraphIsoBrickwork ((m, n), true) = (2 * m - n + 1, n) := by rfl

@[simp, grind =]
theorem hexGraphIsoBrickwork_symm_apply (p : ℤ × ℤ) :
    hexGraphIsoBrickwork.symm p =
      if (p.1 + p.2) % 2 = 0 then (((p.1 + p.2) / 2, p.2), false)
      else (((p.1 + p.2 - 1) / 2, p.2), true) := by rfl

/-- Periodic `7`-total difference vertex labeling of `brickworkGraphZ2` with period `(6, 2)`,
assigning `[4, 6, 2, 7, 5, 1]` on even rows and `[3, 1, 5, 3, 2, 7]` on odd rows. -/
def hexBrickworkLabeling (p : ℤ × ℤ) : ℕ :=
  if p.2 % 2 = 0 then ![4, 6, 2, 7, 5, 1] ⟨(p.1 % 6).toNat, by omega⟩
  else ![3, 1, 5, 3, 2, 7] ⟨(p.1 % 6).toNat, by omega⟩

/-- Definitional expansion of `hexBrickworkLabeling`. -/
lemma hexBrickworkLabeling_def (p : ℤ × ℤ) :
    hexBrickworkLabeling p =
      if p.2 % 2 = 0 then ![4, 6, 2, 7, 5, 1] ⟨(p.1 % 6).toNat, by omega⟩
      else ![3, 1, 5, 3, 2, 7] ⟨(p.1 % 6).toNat, by omega⟩ := by rfl

private def hexState (p : ℤ × ℤ) : Fin 6 × Fin 2 :=
  (⟨(p.1 % 6).toNat, by omega⟩, ⟨(p.2 % 2).toNat, by omega⟩)

private def hexLabelOf (s : Fin 6 × Fin 2) : ℕ :=
  if s.2.val = 0 then ![4, 6, 2, 7, 5, 1] s.1 else ![3, 1, 5, 3, 2, 7] s.1

private def hexNbr (p : ℤ × ℤ) : Fin 3 → ℤ × ℤ
  | ⟨0, _⟩ => (p.1 + 1, p.2)
  | ⟨1, _⟩ => (p.1 - 1, p.2)
  | ⟨2, _⟩ => (p.1, if (p.1 + p.2) % 2 = 0 then p.2 + 1 else p.2 - 1)

private def hexShift (s : Fin 6 × Fin 2) : Fin 3 → Fin 6 × Fin 2
  | ⟨0, _⟩ => (⟨(s.1.val + 1) % 6, by omega⟩, s.2)
  | ⟨1, _⟩ => (⟨(s.1.val + 5) % 6, by omega⟩, s.2)
  | ⟨2, _⟩ => (s.1, ⟨(s.2.val + 1) % 2, by omega⟩)

private lemma hexBrickworkLabeling_eq_hexLabelOf (p : ℤ × ℤ) :
    hexBrickworkLabeling p = hexLabelOf (hexState p) := by
  rw [hexBrickworkLabeling_def]
  rcases (show p.2 % 2 = 0 ∨ p.2 % 2 = 1 by omega) with hy0 | hy1
  · simp [hexState, hexLabelOf, hy0]
  · simp [hexState, hexLabelOf, hy1]

private lemma hexState_hexNbr (p : ℤ × ℤ) (i : Fin 3) :
    hexState (hexNbr p i) = hexShift (hexState p) i := by
  fin_cases i
  · refine Prod.ext (Fin.ext ?_) rfl; dsimp only [hexState, hexNbr, hexShift]; omega
  · refine Prod.ext (Fin.ext ?_) rfl; dsimp only [hexState, hexNbr, hexShift]; omega
  · dsimp only [hexState, hexNbr, hexShift]
    split_ifs <;> (refine Prod.ext rfl (Fin.ext ?_); dsimp only; omega)

/-- `hexBrickworkLabeling` is a proper `7`-total difference vertex labeling of
`brickworkGraphZ2`. -/
theorem isTotalDiffVertexLabeling_hexBrickworkLabeling :
    IsTotalDiffVertexLabeling brickworkGraphZ2 7 hexBrickworkLabeling := by
  refine isTotalDiffVertexLabeling_of_local_state hexState hexLabelOf hexNbr hexShift
    hexBrickworkLabeling_eq_hexLabelOf (fun v w hadj ↦ ?_) hexState_hexNbr
    (by decide) (by decide) (by decide)
  rw [brickworkGraphZ2_adj] at hadj
  simp only [Int.even_iff, Int.odd_iff] at hadj
  rcases hadj with ⟨hw2, hw1 | hw1⟩ | ⟨hw1, ⟨hev, hw2⟩ | ⟨_, hw2⟩⟩
  · exact ⟨0, Prod.ext hw1.symm hw2⟩
  · exact ⟨1, Prod.ext hw1.symm hw2⟩
  · refine ⟨2, Prod.ext hw1 ?_⟩
    simp only [hexNbr, hev, ↓reduceIte, hw2]
  · have hne0 : (v.1 + v.2) % 2 ≠ 0 := by omega
    refine ⟨2, Prod.ext hw1 ?_⟩
    simp only [hexNbr, hne0, ↓reduceIte, hw2]

/-- The total difference chromatic number of the planar brickwork graph
`brickworkGraphZ2` is `7`. -/
theorem totalDiffChromaticNumber_brickworkGraphZ2 :
    totalDiffChromaticNumber brickworkGraphZ2 = 7 := by
  apply le_antisymm
  · exact totalDiffChromaticNumber_le_coe_iff.mpr
      (hasTotalDiffLabeling_iff_vertex.mpr
        ⟨hexBrickworkLabeling, isTotalDiffVertexLabeling_hexBrickworkLabeling⟩)
  · refine seven_le_totalDiffChromaticNumber_of_neighbors_three fun u ↦ ?_
    let v₃ : ℤ × ℤ := (u.1, if (u.1 + u.2) % 2 = 0 then u.2 + 1 else u.2 - 1)
    refine ⟨{(u.1 + 1, u.2), (u.1 - 1, u.2), v₃}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Prod.ext_iff, v₃]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, v₃]; omega
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [brickworkGraphZ2_adj]
      simp only [Int.even_iff, Int.odd_iff]
      rcases hw with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · dsimp only [v₃]
        split_ifs with hev
        · exact Or.inr ⟨rfl, Or.inl ⟨hev, rfl⟩⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩

/-- The total difference chromatic number of the infinite hexagonal lattice
`ProbabilityTheory.hexGraph` is `7`. -/
theorem totalDiffChromaticNumber_hexGraph :
    totalDiffChromaticNumber ProbabilityTheory.hexGraph = 7 :=
  (totalDiffChromaticNumber_eq_of_iso hexGraphIsoBrickwork).trans
    totalDiffChromaticNumber_brickworkGraphZ2

end HexagonalLattice

/-! ### 3. Infinite Triangular Lattice $\Omega_T$ and Finite Patch Discrepancy Witness -/

section TriangularLattice

/-- The planar square grid `Combinatorics.Grid.gridGraphZ2` is a spanning subgraph of the planar
triangular lattice `SimpleGraph.triangularLatticeGraph`. -/
theorem gridGraphZ2_le_triangularLatticeGraph :
    Combinatorics.Grid.gridGraphZ2 ≤ triangularLatticeGraph := by
  intro p q hadj
  rw [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
    Combinatorics.Grid.triangularNorm_def]
  rcases Combinatorics.Grid.gridGraphZ2_adj_iff.mp hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;>
    (simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]; omega)

/-- Periodic `12`-total difference vertex labeling of `SimpleGraph.triangularLatticeGraph` indexed
by `(x + 2 * y) % 9` through `[1, 3, 12, 11, 8, 2, 7, 10, 9]`. -/
def triangularLatticeLabeling (p : ℤ × ℤ) : ℕ :=
  ![1, 3, 12, 11, 8, 2, 7, 10, 9] ⟨((p.1 + 2 * p.2) % 9).toNat, by omega⟩

/-- Definitional expansion of `triangularLatticeLabeling`. -/
lemma triangularLatticeLabeling_def (p : ℤ × ℤ) :
    triangularLatticeLabeling p =
      ![1, 3, 12, 11, 8, 2, 7, 10, 9] ⟨((p.1 + 2 * p.2) % 9).toNat, by omega⟩ := by rfl

private def triState (p : ℤ × ℤ) : Fin 9 :=
  ⟨((p.1 + 2 * p.2) % 9).toNat, by omega⟩

private def triLabelOf (s : Fin 9) : ℕ :=
  ![1, 3, 12, 11, 8, 2, 7, 10, 9] s

private def triNbr (p : ℤ × ℤ) : Fin 6 → ℤ × ℤ
  | ⟨0, _⟩ => (p.1 + 1, p.2)
  | ⟨1, _⟩ => (p.1 - 1, p.2)
  | ⟨2, _⟩ => (p.1, p.2 + 1)
  | ⟨3, _⟩ => (p.1, p.2 - 1)
  | ⟨4, _⟩ => (p.1 + 1, p.2 + 1)
  | ⟨5, _⟩ => (p.1 - 1, p.2 - 1)

private def triShift (s : Fin 9) : Fin 6 → Fin 9
  | ⟨0, _⟩ => ⟨(s.val + 1) % 9, by omega⟩
  | ⟨1, _⟩ => ⟨(s.val + 8) % 9, by omega⟩
  | ⟨2, _⟩ => ⟨(s.val + 2) % 9, by omega⟩
  | ⟨3, _⟩ => ⟨(s.val + 7) % 9, by omega⟩
  | ⟨4, _⟩ => ⟨(s.val + 3) % 9, by omega⟩
  | ⟨5, _⟩ => ⟨(s.val + 6) % 9, by omega⟩

private lemma triState_triNbr (p : ℤ × ℤ) (i : Fin 6) :
    triState (triNbr p i) = triShift (triState p) i := by
  fin_cases i <;> (ext; simp only [triState, triNbr, triShift]; omega)

/-- `triangularLatticeLabeling` is a proper `12`-total difference vertex labeling of
`SimpleGraph.triangularLatticeGraph`. -/
theorem isTotalDiffVertexLabeling_triangularLatticeLabeling :
    IsTotalDiffVertexLabeling triangularLatticeGraph 12 triangularLatticeLabeling := by
  refine isTotalDiffVertexLabeling_of_local_state triState triLabelOf triNbr triShift
    (fun _ ↦ rfl) (fun v w hadj ↦ ?_) triState_triNbr (by decide) (by decide)
    (fun s ↦ by fin_cases s <;> decide)
  have hmem := mem_triangularNeighbors.mpr hadj
  rw [triangularNeighbors_def] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- The total difference chromatic number of the infinite planar triangular lattice
`SimpleGraph.triangularLatticeGraph` is `12`. -/
theorem totalDiffChromaticNumber_triangularLatticeGraph :
    totalDiffChromaticNumber triangularLatticeGraph = 12 := by
  apply le_antisymm
  · exact totalDiffChromaticNumber_le_coe_iff.mpr
      (hasTotalDiffLabeling_iff_vertex.mpr
        ⟨triangularLatticeLabeling, isTotalDiffVertexLabeling_triangularLatticeLabeling⟩)
  · exact twelve_le_totalDiffChromaticNumber_of_isRegularOfDegree_six
      isRegularOfDegree_triangularLatticeGraph

/-- The literal `6 × 4` finite vertex patch labeling with rows `[1, 4, 5, 2, 3, 1]`,
`[7, 10, 9, 11, 12, 7]`, `[5, 2, 3, 1, 4, 5]`, and `[10, 9, 11, 12, 7, 10]`. -/
def triangularPatchLabeling (p : Fin 6 × Fin 4) : ℕ :=
  match p.2 with
  | ⟨0, _⟩ => ![1, 4, 5, 2, 3, 1] p.1
  | ⟨1, _⟩ => ![7, 10, 9, 11, 12, 7] p.1
  | ⟨2, _⟩ => ![5, 2, 3, 1, 4, 5] p.1
  | ⟨3, _⟩ => ![10, 9, 11, 12, 7, 10] p.1

/-- Definitional expansion of `triangularPatchLabeling`. -/
lemma triangularPatchLabeling_def (p : Fin 6 × Fin 4) :
    triangularPatchLabeling p =
      match p.2 with
      | ⟨0, _⟩ => ![1, 4, 5, 2, 3, 1] p.1
      | ⟨1, _⟩ => ![7, 10, 9, 11, 12, 7] p.1
      | ⟨2, _⟩ => ![5, 2, 3, 1, 4, 5] p.1
      | ⟨3, _⟩ => ![10, 9, 11, 12, 7, 10] p.1 := by rfl

/-- On the `6 × 4` induced subgraph of `SimpleGraph.triangularLatticeGraph` via
`(i, j) ↦ ((i : ℤ), (j : ℤ))`, `triangularPatchLabeling` exhibits an adjacent label double
(`10 = 2 * 5` between `(0, 3)` and `(0, 2)`). -/
theorem hasLabelDouble_triangularPatchLabeling :
    HasLabelDouble
      (triangularLatticeGraph.comap fun p : Fin 6 × Fin 4 ↦ ((p.1 : ℤ), (p.2 : ℤ)))
      triangularPatchLabeling := by
  rw [hasLabelDouble_iff]
  exact ⟨(0, 3), (0, 2), by decide, by decide⟩

/-- Because of the adjacent double between `(0, 3)` and `(0, 2)`, `triangularPatchLabeling` is
not a proper `k`-total difference vertex labeling on the `6 × 4` induced triangular-lattice patch
for any `k : ℕ`. -/
theorem not_isTotalDiffVertexLabeling_triangularPatchLabeling (k : ℕ) :
    ¬ IsTotalDiffVertexLabeling
        (triangularLatticeGraph.comap fun p : Fin 6 × Fin 4 ↦ ((p.1 : ℤ), (p.2 : ℤ)))
        k triangularPatchLabeling :=
  fun hf ↦ (isTotalDiffVertexLabeling_iff.mp hf).2.2.1 hasLabelDouble_triangularPatchLabeling

/-- Any proper `k`-total difference vertex labeling of `SimpleGraph.triangularLatticeGraph` taking
values exclusively in `{1, 2, 3, 4, 5, 7, 9, 10, 11, 12}` cannot assign label `7` to any vertex,
because only five distinct edge differences `{2, 3, 4, 5, 6}` arise from `7` within that set,
whereas each vertex has `6` neighbors receiving pairwise distinct incident edge differences. -/
theorem not_isTotalDiffVertexLabeling_eq_seven_of_subset {k : ℕ} {f : ℤ × ℤ → ℕ}
    (hf : IsTotalDiffVertexLabeling triangularLatticeGraph k f)
    (hsub : ∀ p : ℤ × ℤ, f p ∈ ({1, 2, 3, 4, 5, 7, 9, 10, 11, 12} : Finset ℕ)) (v : ℤ × ℤ) :
    f v ≠ 7 := by
  intro hv7
  let N : Finset (ℤ × ℤ) := triangularNeighbors v
  let diffs : Finset ℕ := N.image fun w ↦ Nat.dist (f w) 7
  have hsub_diffs : diffs ⊆ ({2, 3, 4, 5, 6} : Finset ℕ) := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hadj : triangularLatticeGraph.Adj v w := mem_triangularNeighbors.mp hw
    have hne : f w ≠ 7 := (hv7 ▸ (isTotalDiffVertexLabeling_iff.mp hf).2.1 hadj).symm
    have hw_mem := hsub w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem ⊢
    rcases hw_mem with h | h | h | h | h | h | h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · exact absurd h hne
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
  have hinj : Set.InjOn (fun w ↦ Nat.dist (f w) 7) (N : Set (ℤ × ℤ)) := by
    intro u hu w hw hEq
    by_contra huw
    have huv : triangularLatticeGraph.Adj u v := (mem_triangularNeighbors.mp hu).symm
    have hvw : triangularLatticeGraph.Adj v w := mem_triangularNeighbors.mp hw
    have hdist := (isTotalDiffVertexLabeling_iff_dist_ne.mp hf).2.2 huv hvw huw
    rw [hv7, Nat.dist_comm 7 (f w)] at hdist
    exact hdist hEq
  have hcard6 : diffs.card = 6 := by
    rw [Finset.card_image_of_injOn hinj, card_triangularNeighbors]
  have hle5 : diffs.card ≤ 5 :=
    (Finset.card_le_card hsub_diffs).trans (by decide)
  omega

end TriangularLattice

end Papers.arxiv_2107_11706
