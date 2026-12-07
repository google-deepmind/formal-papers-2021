module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.DistributedGrid2D
public import Papers.arxiv_2111_09295.RectGridMerge

import Mathlib.Tactic

/-!
# Algorithm 2: Distributed `ProcessLowerStars` on a 2D Digital Image (`SecRef{PA}`)

This module formalizes Algorithm 2 (*Distributed `ProcessLowerStars` on a 2D Digital Image*,
`stubbornly.tex`, lines 835–887) of Douglas Lenseth and Boris
Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn geometric parallelization"*,
`arXiv:2111.09295v2`, under standard Lean axioms. Counterexamples to the two typographical slips
in the unedited Loop 3 and Loop 4 pseudocode are proved in
`Papers.arxiv-2111.09295.DistributedGridErrata`.

## Main declarations

- **Preprocessing computations (`stubbornly.tex`, lines 850–861)**:
  `alg2Patch`, `alg2HorizOverlap`, `alg2VertOverlap`, `alg2CornerOverlap`,
  `alg2HorizOverlapNbhd`, `alg2CornerOverlapNbhd10`, `alg2VertOverlapNbhd01`,
  `alg2CornerOverlapNbhd01`, and `alg2CornerOverlapNbhd11`.
- **Repaired Loops 1–4 and exactness theorems (`stubbornly.tex`, lines 864–885)**:
  `alg2Loop1`, `alg2Loop2`, `alg2Loop3`, `alg2Loop4`, `distributedProcessLowerStars`,
  `distributedProcessLowerStarsCritical`, `alg2Loop1_eq`, `alg2Loop2_eq`, `alg2Loop3_eq`,
  `alg2Loop4_eq`, `distributedProcessLowerStars_eq`, and `distributedProcessLowerStarsCritical_eq`.

## Source correspondence

- Preprocessing and Loops 1–4 (`stubbornly.tex`, lines 835–887):
  `distributedProcessLowerStars`, `distributedProcessLowerStarsCritical`,
  `distributedProcessLowerStars_eq`, `distributedProcessLowerStarsCritical_eq`.

## Formalization Notes

- **Algorithm 2, Loop 3 (`stubbornly.tex`, line 878)**: the unedited update subtracts
  `V_{i,j}^\cap[1, 0] \ V_{i,j}^\cap[1, 1]` instead of `V_{i,j}^\cap[0, 1] \ V_{i,j}^\cap[1, 1]`,
  leaving `V_{i,j}^\cap[0, 1]` (line 859) unused (`not_distributedProcessLowerStars_raw_loop3` in
  `DistributedGridErrata.lean`).
- **Algorithm 2, Loop 4 (`stubbornly.tex`, line 883)**: the unedited update writes
  `V'_{j+1} = (V'_{m,j} ∪ V'_{m,j+1}) \ ...` instead of accumulating `(V'_j ∪ V'_{m,j+1}) \ ...`
  from `V'_1 = V'_{m,1}` (`not_distributedProcessLowerStars_raw_loop4` in
  `DistributedGridErrata.lean`).
-/

public section

namespace Papers.arxiv_2111_09295

section Algorithm2Definitions

/-- Preprocessed vector field `V_{i, j} = processLowerStars P_{i, j} g` on enlarged patch
`P_{i, j} = P_{i, j}^\#[1, 1]`. -/
noncomputable def alg2Patch (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (i j : ℕ) :
    Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars (enlargedPatch G i j) g

/-- Preprocessed vector field `V_{i, j}^{i + 1}` on `P_{i, j} ⊓ P_{i + 1, j}`. -/
noncomputable def alg2HorizOverlap (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (i j : ℕ) :
    Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars (enlargedPatch G i j ⊓ enlargedPatch G (i + 1) j) g

/-- Preprocessed vector field `V_{i, j}^{j + 1}` on `P_{i, j} ⊓ P_{i, j + 1}`. -/
noncomputable def alg2VertOverlap (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (i j : ℕ) :
    Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars (enlargedPatch G i j ⊓ enlargedPatch G i (j + 1)) g

/-- Preprocessed vector field `V_{i, j}^\cap` on the four-patch corner intersection
`(P_{i, j} ⊓ P_{i, j + 1}) ⊓ (P_{i + 1, j} ⊓ P_{i + 1, j + 1})`. -/
noncomputable def alg2CornerOverlap (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (i j : ℕ) :
    Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars
    ((enlargedPatch G i j ⊓ enlargedPatch G i (j + 1)) ⊓
      (enlargedPatch G (i + 1) j ⊓ enlargedPatch G (i + 1) (j + 1))) g

/-- Preprocessed vector field `V_{i, j}^{i + 1}[1, 0]` on `P_{i, j}^*[1, 0] ⊓ P_{i + 1, j}[1, 0]`.
-/
noncomputable def alg2HorizOverlapNbhd (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ)
    (i j : ℕ) : Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars
    (rectNbhd (gridComplex G) (horizStripPrefix G i j) 1 0 ⊓
      rectNbhd (gridComplex G) (enlargedPatch G (i + 1) j) 1 0) g

/-- Preprocessed vector field `V_{i, j}^\cap[1, 0]` on
`(P_{i, j} ⊓ P_{i, j + 1})^*[1, 0] ⊓ (P_{i + 1, j} ⊓ P_{i + 1, j + 1})[1, 0]`. -/
noncomputable def alg2CornerOverlapNbhd10 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ)
    (i j : ℕ) : Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars
    (rectNbhd (gridComplex G) (stripInterPrefix G i j) 1 0 ⊓
      rectNbhd (gridComplex G) (enlargedPatch G (i + 1) j ⊓ enlargedPatch G (i + 1) (j + 1)) 1 0)
    g

/-- Preprocessed vector field `V_{i, j}^{j + 1}[0, 1]` on `P_{i, j}[0, 1] ⊓ P_{i, j + 1}[0, 1]`.
-/
noncomputable def alg2VertOverlapNbhd01 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ)
    (i j : ℕ) : Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars
    (rectNbhd (gridComplex G) (enlargedPatch G i j) 0 1 ⊓
      rectNbhd (gridComplex G) (enlargedPatch G i (j + 1)) 0 1) g

/-- Preprocessed vector field `V_{i, j}^\cap[0, 1]` on
`(P_{i, j}[0, 1] ⊓ P_{i, j + 1}[0, 1]) ⊓ (P_{i + 1, j}[0, 1] ⊓ P_{i + 1, j + 1}[0, 1])`. -/
noncomputable def alg2CornerOverlapNbhd01 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ)
    (i j : ℕ) : Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars
    ((rectNbhd (gridComplex G) (enlargedPatch G i j) 0 1 ⊓
        rectNbhd (gridComplex G) (enlargedPatch G i (j + 1)) 0 1) ⊓
      (rectNbhd (gridComplex G) (enlargedPatch G (i + 1) j) 0 1 ⊓
        rectNbhd (gridComplex G) (enlargedPatch G (i + 1) (j + 1)) 0 1)) g

/-- Preprocessed vector field `V_{i, j}^\cap[1, 1]` on
`(P_{i, j}[0, 1] ⊓ P_{i, j + 1}[0, 1])^*[1, 0] ⊓`
`(P_{i + 1, j}[0, 1] ⊓ P_{i + 1, j + 1}[0, 1])[1, 0]`. -/
noncomputable def alg2CornerOverlapNbhd11 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ)
    (i j : ℕ) : Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  processLowerStars
    (rectNbhd (gridComplex G) (vertEnlargedStripInterPrefix G i j) 1 0 ⊓
      rectNbhd (gridComplex G)
        (rectNbhd (gridComplex G) (enlargedPatch G (i + 1) j) 0 1 ⊓
          rectNbhd (gridComplex G) (enlargedPatch G (i + 1) (j + 1)) 0 1) 1 0) g

/-- Loop 1 of Algorithm 2: horizontal merging along row `j` up to column `i`. -/
noncomputable def alg2Loop1 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    ℕ → ℕ → Set (CubicalCellPair (ℕ ⊕ ℕ))
  | 0, j => alg2Patch G g 0 j
  | i + 1, j =>
      (alg2Loop1 G g i j ∪ alg2Patch G g (i + 1) j) \
        (alg2HorizOverlap G g i j \ alg2HorizOverlapNbhd G g i j)

/-- Loop 2 of Algorithm 2: horizontal merging along the strip intersection `j` and `j + 1`. -/
noncomputable def alg2Loop2 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    ℕ → ℕ → Set (CubicalCellPair (ℕ ⊕ ℕ))
  | 0, j => alg2VertOverlap G g 0 j
  | i + 1, j =>
      (alg2Loop2 G g i j ∪ alg2VertOverlap G g (i + 1) j) \
        (alg2CornerOverlap G g i j \ alg2CornerOverlapNbhd10 G g i j)

/-- Repaired Loop 3 of Algorithm 2: horizontal merging along the vertically `[0, 1]`-enlarged
strip intersection, subtracting `V_{i, j}^\cap[0, 1] \ V_{i, j}^\cap[1, 1]` rather than
`V_{i, j}^\cap[1, 0] \ V_{i, j}^\cap[1, 1]`. -/
noncomputable def alg2Loop3 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    ℕ → ℕ → Set (CubicalCellPair (ℕ ⊕ ℕ))
  | 0, j => alg2VertOverlapNbhd01 G g 0 j
  | i + 1, j =>
      (alg2Loop3 G g i j ∪ alg2VertOverlapNbhd01 G g (i + 1) j) \
        (alg2CornerOverlapNbhd01 G g i j \ alg2CornerOverlapNbhd11 G g i j)

/-- Repaired Loop 4 of Algorithm 2: vertical merging across horizontal strips `0, ..., j`,
accumulating `V'_j` rather than overwriting with `V'_{m, j}`. -/
noncomputable def alg2Loop4 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    ℕ → Set (CubicalCellPair (ℕ ⊕ ℕ))
  | 0 => alg2Loop1 G g (G.m - 1) 0
  | j + 1 =>
      (alg2Loop4 G g j ∪ alg2Loop1 G g (G.m - 1) (j + 1)) \
        (alg2Loop2 G g (G.m - 1) j \ alg2Loop3 G g (G.m - 1) j)

/-- Discrete vector field output `V` of Algorithm 2 on `gridComplex G`. -/
noncomputable def distributedProcessLowerStars (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    Set (CubicalCellPair (ℕ ⊕ ℕ)) :=
  alg2Loop4 G g (G.ℓ - 1)

/-- Critical cell set output `C` of Algorithm 2 on `gridComplex G`. -/
noncomputable def distributedProcessLowerStarsCritical (G : GridSubdivision)
    (g : (ℕ ⊕ ℕ → Bool) → ℝ) : Set (Subcube (ℕ ⊕ ℕ)) :=
  (gridComplex G).cells \
    {σ : Subcube (ℕ ⊕ ℕ) | ∃ p ∈ distributedProcessLowerStars G g, σ = p.face ∨ σ = p.coface}

/-- Definitional unfolding of `alg2CornerOverlapNbhd10`. -/
theorem alg2CornerOverlapNbhd10_def (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (i j : ℕ) :
    alg2CornerOverlapNbhd10 G g i j =
      processLowerStars
        (rectNbhd (gridComplex G) (stripInterPrefix G i j) 1 0 ⊓
          rectNbhd (gridComplex G) (enlargedPatch G (i + 1) j ⊓ enlargedPatch G (i + 1) (j + 1))
            1 0)
        g := by rfl

/-- Definitional unfolding of `alg2CornerOverlapNbhd11`. -/
theorem alg2CornerOverlapNbhd11_def (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (i j : ℕ) :
    alg2CornerOverlapNbhd11 G g i j =
      processLowerStars
        (rectNbhd (gridComplex G) (vertEnlargedStripInterPrefix G i j) 1 0 ⊓
          rectNbhd (gridComplex G)
            (rectNbhd (gridComplex G) (enlargedPatch G (i + 1) j) 0 1 ⊓
              rectNbhd (gridComplex G) (enlargedPatch G (i + 1) (j + 1)) 0 1)
            1 0)
        g := by rfl

end Algorithm2Definitions

section Algorithm2Correctness

private theorem processLowerStars_grid_horiz_step (G : GridSubdivision)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (gridComplex G).vertexSet)
    {i e f : ℕ} (hi : i + 1 < G.m) (he : G.ys 0 ≤ e) (hef : e ≤ f) (hf : f ≤ G.ys G.ℓ) :
    processLowerStars (rectComplex (G.xs 0) (patchHiX G (i + 1)) e f) g =
      (processLowerStars (rectComplex (G.xs 0) (patchHiX G i) e f) g ∪
        processLowerStars (rectComplex (patchLoX G (i + 1)) (patchHiX G (i + 1)) e f) g) \
      (processLowerStars
          (rectComplex (patchLoX G i) (patchHiX G i) e f ⊓
            rectComplex (patchLoX G (i + 1)) (patchHiX G (i + 1)) e f) g \
        processLowerStars
          (rectNbhd (gridComplex G) (rectComplex (G.xs 0) (patchHiX G i) e f) 1 0 ⊓
            rectNbhd (gridComplex G)
              (rectComplex (patchLoX G (i + 1)) (patchHiX G (i + 1)) e f) 1 0) g) := by
  have hx0i := G.xs_step_le (Nat.zero_le i) (by omega)
  have hx0i1 := G.xs_step_le (Nat.zero_le (i + 1)) (by omega)
  have hxi := G.hxs i (by omega)
  have hxi1 := G.hxs (i + 1) hi
  have hxi2m := G.xs_step_le (show i + 1 + 1 ≤ G.m by omega) le_rfl
  have hlo_i : patchLoX G i ≤ G.xs i := by simp only [patchLoX_def]; omega
  have hlo_i1 : patchLoX G (i + 1) = G.xs (i + 1) - 1 :=
    patchLoX_of_pos G (i := i + 1) (Nat.zero_lt_succ i) (by omega)
  have hhi_i : patchHiX G i = G.xs (i + 1) + 1 := patchHiX_of_lt G (i := i) hi
  have hhi_i1_le : patchHiX G (i + 1) ≤ G.xs G.m := by rw [patchHiX_def]; exact min_le_left _ _
  have hhi_i1_ge : G.xs (i + 1 + 1) ≤ patchHiX G (i + 1) := by simp only [patchHiX_def]; omega
  have hab : G.xs 0 < patchLoX G (i + 1) := by omega
  have hbc : patchLoX G (i + 1) < patchHiX G i := by omega
  have hcd : patchHiX G i < patchHiX G (i + 1) := by omega
  have hK : rectComplex (G.xs 0) (patchHiX G (i + 1)) e f ≤ gridComplex G := by
    rw [gridComplex_def]
    exact rectComplex_mono le_rfl hhi_i1_le he hf
  have hgK : Set.InjOn g (rectComplex (G.xs 0) (patchHiX G (i + 1)) e f).vertexSet :=
    hg.mono (CubicalComplex.vertexSet_mono hK)
  have hmerge := processLowerStars_rect_merge_horiz hab hbc hcd hef hgK
  have hinter :
      rectComplex (G.xs 0) (patchHiX G i) e f ⊓
        rectComplex (patchLoX G (i + 1)) (patchHiX G (i + 1)) e f =
      rectComplex (patchLoX G i) (patchHiX G i) e f ⊓
        rectComplex (patchLoX G (i + 1)) (patchHiX G (i + 1)) e f := by
    rw [rectComplex_inf, rectComplex_inf]
    congr 1; omega
  have hnbhd :
      rectNbhd (rectComplex (G.xs 0) (patchHiX G (i + 1)) e f)
        (rectComplex (G.xs 0) (patchHiX G i) e f ⊓
          rectComplex (patchLoX G (i + 1)) (patchHiX G (i + 1)) e f) 1 0 =
      rectNbhd (gridComplex G) (rectComplex (G.xs 0) (patchHiX G i) e f) 1 0 ⊓
        rectNbhd (gridComplex G)
          (rectComplex (patchLoX G (i + 1)) (patchHiX G (i + 1)) e f) 1 0 := by
    rw [rectComplex_inf, max_eq_right hab.le, min_eq_left hcd.le, max_self, min_self,
      gridComplex_def, rectNbhd_rectComplex hab.le hbc.le hcd.le le_rfl hef le_rfl 1 0,
      rectNbhd_rectComplex le_rfl (hab.le.trans hbc.le) (hcd.le.trans hhi_i1_le) he hef hf 1 0,
      rectNbhd_rectComplex hab.le (hbc.le.trans hcd.le) hhi_i1_le he hef hf 1 0,
      rectComplex_inf]
    congr 1 <;> omega
  rw [← hinter, ← hnbhd]
  exact hmerge

/-- **Exactness of Loop 1 (`alg2Loop1_eq`)**: after column step `i`, `alg2Loop1 G g i j` equals
`processLowerStars (horizStripPrefix G i j) g`. -/
theorem alg2Loop1_eq (G : GridSubdivision) {g : (ℕ ⊕ ℕ → Bool) → ℝ}
    (hg : Set.InjOn g (gridComplex G).vertexSet) {i j : ℕ} (hi : i < G.m) (hj : j < G.ℓ) :
    alg2Loop1 G g i j = processLowerStars (horizStripPrefix G i j) g := by
  induction i with
  | zero =>
    rw [alg2Loop1, alg2Patch, horizStripPrefix_eq G hi hj, enlargedPatch_eq G hi hj, patchLoX_zero]
  | succ i ih =>
    have hys0 := G.ys_step_le (Nat.zero_le j) (by omega)
    have hysj := G.hys j hj
    have hysℓ := G.ys_step_le (show j + 1 ≤ G.ℓ by omega) le_rfl
    have hlo_le : G.ys 0 ≤ patchLoY G j := by simp only [patchLoY_def]; omega
    have hhi_le : patchHiY G j ≤ G.ys G.ℓ := by rw [patchHiY_def]; exact min_le_left _ _
    have hlohi : patchLoY G j ≤ patchHiY G j := by simp only [patchLoY_def, patchHiY_def]; omega
    rw [alg2Loop1, ih (by omega), alg2Patch, alg2HorizOverlap, alg2HorizOverlapNbhd,
      horizStripPrefix_eq G (i := i + 1) hi hj, horizStripPrefix_eq G (i := i) (by omega) hj,
      enlargedPatch_eq G (i := i + 1) hi hj, enlargedPatch_eq G (i := i) (by omega) hj]
    exact (processLowerStars_grid_horiz_step G hg hi hlo_le hlohi hhi_le).symm

/-- **Exactness of Loop 2 (`alg2Loop2_eq`)**: after column step `i`, `alg2Loop2 G g i j` equals
`processLowerStars (stripInterPrefix G i j) g`. -/
theorem alg2Loop2_eq (G : GridSubdivision) {g : (ℕ ⊕ ℕ → Bool) → ℝ}
    (hg : Set.InjOn g (gridComplex G).vertexSet) {i j : ℕ} (hi : i < G.m) (hj : j + 1 < G.ℓ) :
    alg2Loop2 G g i j = processLowerStars (stripInterPrefix G i j) g := by
  induction i with
  | zero =>
    rw [alg2Loop2, alg2VertOverlap, stripInterPrefix_eq G hi hj,
      enlargedPatch_vert_inter_eq G hi hj, patchLoX_zero]
  | succ i ih =>
    have hys0 := G.ys_step_le (Nat.zero_le j) (by omega)
    have hysj := G.hys j (by omega)
    have hysj1 := G.hys (j + 1) hj
    have hysℓ := G.ys_step_le (show j + 1 + 1 ≤ G.ℓ by omega) le_rfl
    rw [alg2Loop2, ih (by omega), alg2VertOverlap, alg2CornerOverlap, alg2CornerOverlapNbhd10,
      stripInterPrefix_eq G (i := i + 1) hi hj, stripInterPrefix_eq G (i := i) (by omega) hj,
      enlargedPatch_vert_inter_eq G (i := i + 1) hi hj,
      enlargedPatch_vert_inter_eq G (i := i) (by omega) hj]
    exact (processLowerStars_grid_horiz_step G hg hi (by omega) (by omega) (by omega)).symm

/-- **Exactness of Repaired Loop 3 (`alg2Loop3_eq`)**: after column step `i`, `alg2Loop3 G g i j`
equals `processLowerStars (vertEnlargedStripInterPrefix G i j) g`. -/
theorem alg2Loop3_eq (G : GridSubdivision) {g : (ℕ ⊕ ℕ → Bool) → ℝ}
    (hg : Set.InjOn g (gridComplex G).vertexSet) {i j : ℕ} (hi : i < G.m) (hj : j + 1 < G.ℓ) :
    alg2Loop3 G g i j = processLowerStars (vertEnlargedStripInterPrefix G i j) g := by
  induction i with
  | zero =>
    rw [alg2Loop3, alg2VertOverlapNbhd01, vertEnlargedStripInterPrefix_eq G hi hj,
      enlargedPatch_vertNbhd_inter_eq G hi hj, patchLoX_zero]
  | succ i ih =>
    have hys0 := G.ys_step_le (Nat.zero_le j) (by omega)
    have hysj := G.hys j (by omega)
    have hysj1 := G.hys (j + 1) hj
    have hysℓ := G.ys_step_le (show j + 1 + 1 ≤ G.ℓ by omega) le_rfl
    rw [alg2Loop3, ih (by omega), alg2VertOverlapNbhd01, alg2CornerOverlapNbhd01,
      alg2CornerOverlapNbhd11, vertEnlargedStripInterPrefix_eq G (i := i + 1) hi hj,
      vertEnlargedStripInterPrefix_eq G (i := i) (by omega) hj,
      enlargedPatch_vertNbhd_inter_eq G (i := i + 1) hi hj,
      enlargedPatch_vertNbhd_inter_eq G (i := i) (by omega) hj]
    exact (processLowerStars_grid_horiz_step G hg hi (by omega) (by omega) (by omega)).symm

/-- **Exactness of Repaired Loop 4 (`alg2Loop4_eq`)**: after row step `j`, `alg2Loop4 G g j`
equals `processLowerStars (vertStripPrefix G j) g`. -/
theorem alg2Loop4_eq (G : GridSubdivision) {g : (ℕ ⊕ ℕ → Bool) → ℝ}
    (hg : Set.InjOn g (gridComplex G).vertexSet) {j : ℕ} (hj : j < G.ℓ) :
    alg2Loop4 G g j = processLowerStars (vertStripPrefix G j) g := by
  induction j with
  | zero =>
    have hm := G.hm
    rw [alg2Loop4, alg2Loop1_eq G hg (by omega) hj, horizStripPrefix_eq G (by omega) hj,
      patchHiX_last, vertStripPrefix_eq G hj, patchLoY_zero]
  | succ j ih =>
    have hm := G.hm
    have hxs0 := G.xs_step_le (Nat.zero_le G.m) le_rfl
    have hys0 := G.ys_step_le (Nat.zero_le j) (by omega)
    have hys0j1 := G.ys_step_le (Nat.zero_le (j + 1)) (by omega)
    have hysj := G.hys j (by omega)
    have hysj1 := G.hys (j + 1) hj
    have hysℓ := G.ys_step_le (show j + 1 + 1 ≤ G.ℓ by omega) le_rfl
    have hlo_j1 : patchLoY G (j + 1) = G.ys (j + 1) - 1 :=
      patchLoY_of_pos G (j := j + 1) (Nat.zero_lt_succ j) (by omega)
    have hhi_j : patchHiY G j = G.ys (j + 1) + 1 := patchHiY_of_lt G (j := j) hj
    have hhi_j1_le : patchHiY G (j + 1) ≤ G.ys G.ℓ := by rw [patchHiY_def]; exact min_le_left _ _
    have hhi_j1_ge : G.ys (j + 1 + 1) ≤ patchHiY G (j + 1) := by simp only [patchHiY_def]; omega
    have had : G.xs 0 ≤ G.xs G.m := by omega
    have he : G.ys 0 < patchLoY G (j + 1) := by omega
    have hef1 : patchLoY G (j + 1) < patchHiY G j := by omega
    have hf : patchHiY G j < patchHiY G (j + 1) := by omega
    have hK : rectComplex (G.xs 0) (G.xs G.m) (G.ys 0) (patchHiY G (j + 1)) ≤ gridComplex G := by
      rw [gridComplex_def]
      exact rectComplex_mono le_rfl le_rfl le_rfl hhi_j1_le
    have hgK : Set.InjOn g
        (rectComplex (G.xs 0) (G.xs G.m) (G.ys 0) (patchHiY G (j + 1))).vertexSet :=
      hg.mono (CubicalComplex.vertexSet_mono hK)
    have hmerge := processLowerStars_rect_merge_vert had he hef1 hf hgK
    have hinter :
        rectComplex (G.xs 0) (G.xs G.m) (G.ys 0) (patchHiY G j) ⊓
          rectComplex (G.xs 0) (G.xs G.m) (patchLoY G (j + 1)) (patchHiY G (j + 1)) =
        stripInterPrefix G (G.m - 1) j := by
      rw [stripInterPrefix_eq G (by omega) hj, patchHiX_last, rectComplex_inf]
      congr 1 <;> omega
    have hnbhd :
        rectNbhd (rectComplex (G.xs 0) (G.xs G.m) (G.ys 0) (patchHiY G (j + 1)))
          (rectComplex (G.xs 0) (G.xs G.m) (G.ys 0) (patchHiY G j) ⊓
            rectComplex (G.xs 0) (G.xs G.m) (patchLoY G (j + 1)) (patchHiY G (j + 1))) 0 1 =
        vertEnlargedStripInterPrefix G (G.m - 1) j := by
      rw [rectComplex_inf, max_self, min_self, max_eq_right he.le, min_eq_left hf.le,
        rectNbhd_rectComplex le_rfl had le_rfl he.le hef1.le hf.le 0 1,
        vertEnlargedStripInterPrefix_eq G (by omega) hj, patchHiX_last]
      congr 1 <;> omega
    rw [alg2Loop4, ih (by omega), alg2Loop1_eq G hg (by omega) hj,
      alg2Loop2_eq G hg (by omega) hj, alg2Loop3_eq G hg (by omega) hj,
      vertStripPrefix_eq G (j := j) (by omega), vertStripPrefix_eq G (j := j + 1) hj,
      horizStripPrefix_eq G (by omega) hj, patchHiX_last, ← hinter, ← hnbhd]
    exact hmerge.symm

/-- **Correctness of Algorithm 2 (`distributedProcessLowerStars_eq`)**: on any grid subdivision `G`
and grayscale vertex function `g` injective on `(gridComplex G).vertexSet`, the repaired Algorithm 2
exactly reproduces `processLowerStars (gridComplex G) g`. -/
theorem distributedProcessLowerStars_eq (G : GridSubdivision) {g : (ℕ ⊕ ℕ → Bool) → ℝ}
    (hg : Set.InjOn g (gridComplex G).vertexSet) :
    distributedProcessLowerStars G g = processLowerStars (gridComplex G) g := by
  have hℓ := G.hℓ
  rw [distributedProcessLowerStars, alg2Loop4_eq G hg (by omega), vertStripPrefix_last]

/-- **Critical-Cell Exactness of Algorithm 2**: under the same hypotheses, Algorithm 2 recovers the
exact `ProcessLowerStars` critical cell set `processLowerStarsCritical (gridComplex G) g`. -/
theorem distributedProcessLowerStarsCritical_eq (G : GridSubdivision) {g : (ℕ ⊕ ℕ → Bool) → ℝ}
    (hg : Set.InjOn g (gridComplex G).vertexSet) :
    distributedProcessLowerStarsCritical G g = processLowerStarsCritical (gridComplex G) g := by
  have hfin : (gridComplex G).cells.Finite := by
    rw [gridComplex_def]; exact rectComplex_cells_finite _ _ _ _
  have hpart := processLowerStars_partition hfin hg
  rw [distributedProcessLowerStarsCritical, distributedProcessLowerStars_eq G hg]
  ext σ
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_exists, not_and, not_or]
  constructor
  · rintro ⟨hσK, hnot⟩
    rcases hpart.1 σ hσK with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | hcrit
    · exact ((hnot p hp).1 rfl).elim
    · exact ((hnot p hp).2 rfl).elim
    · exact hcrit
  · intro hcrit
    exact hpart.2.2.2.2.2 σ hcrit

end Algorithm2Correctness

end Papers.arxiv_2111_09295
