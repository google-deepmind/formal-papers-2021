# Every Tetrahedron has a 3-vertex Quasigeodesic

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Joseph O'Rourke, *"Every Tetrahedron has a 3-vertex Quasigeodesic"* (`arXiv:2109.07444v2`), in Lean 4 (`v4.36.0`).

## Formalization Notes

The following minor statement discrepancies were noted when formalizing Joseph O'Rourke, *"Every Tetrahedron has a 3-vertex Quasigeodesic"* (`arXiv:2109.07444v2`, `Q3.tex`). Both items are benign exposition or display-rounding artifacts and do not affect the validity of the paper's theorems or proofs.

### 1. Case 3b Cyclic Symmetry and Angle Ordering (`Q3.tex`, lines 354–357 and 396–404)

- **Source statement**: In Section 4, Case 3b (`3 vertices, double inside`), after fixing face $A$ to fail at vertex $b$ and faces $B, C, D$ to fail at vertices $d, b, c$ respectively, the text states: *"Assume without loss of generality that $bA \le cA \le dA$."*
- **Note**: Permuting the three vertices $(b, c, d)$ of face $A$ while preserving the directed 3-cycle $(B \to d,\; C \to b,\; D \to c)$ (the unused assignment $A \to b$ is shifted under nontrivial cyclic permutations) acts via the cyclic group $C_3$ rather than the full symmetric group $S_3$. Consequently, one can choose the cyclic relabeling so that $dA = \max(bA, cA, dA)$ (ensuring $bA \le dA$ and $cA \le dA$), which is the sole ordering inequality actually used in the proof ($bA + 2\,cA \le bA + cA + dA = 1$, lines 422–423), whereas the full chain $bA \le cA \le dA$ cannot always be realized simultaneously. For example, $(bA, cA, dA) = (0.3\pi, 0.1\pi, 0.6\pi)$ has $bA > cA$ and is not carried to $bA \le cA \le dA$ by any cyclic shift.
- **Formalization resolution**: In `Papers/arxiv_2109_07444/CaseAnalysis.lean`, `AngleConfig.case3b_three_vertices_double_inside` proves the contradiction directly for every cyclic permutation without assuming $bA \le cA \le dA$.

### 2. Rounded Degree Sum in the Section 3 Example (`Q3.tex`, line 229)

- **Source statement**: For the tetrahedron $a = (0,0,0)$, $b = (1,0,0)$, $c = (4.91, 3.24, 0)$, $d = (-3.54, 1.98, 4.58)$ in Section 3 (Figure 2), the text writes: $aC + aD = 125^\circ + 33^\circ = 159^\circ < \pi$.
- **Note**: In integer arithmetic $125 + 33 = 158$, reflecting individually rounded degree displays ($aC \approx 125.35^\circ$, $aD \approx 33.42^\circ$, whose sum is $\approx 158.77^\circ$). The strict inequality $aC + aD < \pi$ holds as stated.
- **Formalization resolution**: In `Papers/arxiv_2109_07444/Examples.lean`, `oneQ3Tetrahedron_faceB_quasigeodesic` proves `exteriorAngle oneQ3Tetrahedron 1 0 ≤ Real.pi` directly from the exact rational vertex coordinates.

## Source & Attribution

- **Title**: *Every Tetrahedron has a 3-vertex Quasigeodesic*
- **Author**: Joseph O'Rourke
- **Copyright**: Copyright © 2021 Joseph O'Rourke (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2109.07444 (`arXiv:2109.07444v2`, submitted 2021-09-15, updated 2022-02-09, `math.MG`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided by the author without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2109_07444.lean`, `Papers/arxiv_2109_07444/*.lean`) and accompanying documentation (`README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, lemmas, case analysis, main theorem, and explicit tetrahedron examples of the preprint into Lean 4. No endorsement by or affiliation with Joseph O'Rourke is implied.

## Mathematical Scope

All definitions, intermediate lemmas, case splits, the main theorem, and both explicit numerical examples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- Euclidean tetrahedra in an arbitrary real inner-product affine space are represented canonically via Mathlib's `Affine.Simplex ℝ P 3` (`Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic`), with unoriented Euclidean angles `EuclideanGeometry.angle` (`Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine`).
- Every formalizable result in `Q3.tex` (`arXiv:2109.07444v2`) is formalized:
  - **Sections 1–2**: Interior face angles `faceAngle`, vertex angle-defect curvature `vertexCurvature`, discrete Gauss–Bonnet total curvature `∑ v, vertexCurvature T v = 4 * Real.pi`, face-failure predicate `FaceFailsAt`, and 3-vertex face-boundary quasigeodesic characterization `IsFaceBoundaryQuasigeodesic`.
  - **Section 3**: Strict spherical triangle inequality among the three face angles incident to a vertex (Lemma 1), curvature bound `vertexCurvature T v < Real.pi` at any vertex where a face fails (Lemma 2), and the explicit example tetrahedron (Figure 2) whose face `B = cda` is the unique face with a 3-vertex quasigeodesic boundary.
  - **Section 4**: Complete linear-inequality infeasibility proof across all failure patterns (`Case 1` on 4 vertices, `Case 2a` (`3 + 1`) and `Case 2b` (`2 + 2`) on 2 vertices, `Case 3a` (`double outside`) and `Case 3b` (`double inside`) on 3 vertices, plus the flat/degenerate triangle-equality regime).
  - **Section 5**: Main theorem (Theorem 1) that every Euclidean tetrahedron has at least one face whose boundary is a simple, closed 3-vertex quasigeodesic, together with supplementary verification of the second explicit tetrahedron (commented out in `Q3.tex`, lines 455–462, of `arXiv:2109.07444v2`) whose face `B = cda` has a 3-vertex quasigeodesic boundary while none of its six edges supports a single-opposite-edge-crossing edge+chord 2-vertex quasigeodesic (as tested by `IsEdgeTwoVertexQuasigeodesic`, rather than ruling out arbitrary multi-crossing 2-vertex curves). (Open Problem 18.13 mentioned in the closing paragraph is noted as future work in the preprint and is not claimed as a theorem.)

## Module Structure & Main Declarations

- `Papers/arxiv_2109_07444.lean`: root umbrella module re-exporting all submodules under `namespace Papers.arxiv_2109_07444`.
- `Papers/arxiv_2109_07444/Angles.lean`:
  - `faceAngle`: interior angle of face `f` at vertex `v` (`v ≠ f`).
  - `faceAngle_add_faceAngle_add_faceAngle_eq_pi`: sum of the three interior angles of a triangular face equals `π`.
  - `faceAngle_lt_faceAngle_add_faceAngle`: strict triangle inequality among the three face angles incident to a vertex of a nondegenerate tetrahedron (Lemma 1).
  - `vertexCurvature` and `sum_vertexCurvature_eq_four_pi`: angle-defect curvature `2π - ∑_{f ≠ v} α(v, f)` and discrete Gauss–Bonnet identity `∑_v ω(v) = 4π`.
  - `FaceFailsAt` and `IsFaceBoundaryQuasigeodesic`: face failure at a vertex and the 3-vertex face-boundary quasigeodesic predicate.
  - `vertexCurvature_lt_pi_of_faceFailsAt`: curvature bound `ω(v) < π` at any vertex where a face fails (Lemma 2).
- `Papers/arxiv_2109_07444/CaseAnalysis.lean`:
  - `AngleConfig`: linear system of 12 positive face angles satisfying the four face angle-sum equalities `= π` and the weak vertex triangle inequalities `≤` (covering both nondegenerate and flat tetrahedra).
  - `AngleConfig.case1_four_vertices`, `AngleConfig.case2_two_vertices`, `AngleConfig.case2a_three_plus_one`, `AngleConfig.case2b_two_plus_two`, `AngleConfig.case3a_three_vertices_double_outside`, `AngleConfig.case3b_three_vertices_double_inside`, and `AngleConfig.not_forall_exists_failsAt`: infeasibility of all four faces failing simultaneously.
  - `exists_faceBoundaryQuasigeodesic` and `exists_face_forall_exteriorAngle_le_pi`: every Euclidean tetrahedron has at least one face whose boundary is a 3-vertex quasigeodesic (Theorem 1).
- `Papers/arxiv_2109_07444/Examples.lean`:
  - `oneQ3Tetrahedron`, `oneQ3Tetrahedron_faceB_quasigeodesic`, `oneQ3Tetrahedron_faceA_fails`, `oneQ3Tetrahedron_faceC_fails`, `oneQ3Tetrahedron_faceD_fails`, and `oneQ3Tetrahedron_unique_quasigeodesic_face`: formal verification of the Section 3 example (Figure 2).
- `Papers/arxiv_2109_07444/TwoVertexExample.lean`:
  - `IsEdgeTwoVertexQuasigeodesic`: planar-development characterization of a single-opposite-edge-crossing edge+chord 2-vertex quasigeodesic containing an edge `uv` of a tetrahedron (testing edge+chord curves crossing the opposite edge once, rather than ruling out arbitrary multi-crossing 2-vertex curves).
  - `noTwoVertexQGTetrahedron`, `noTwoVertexQGTetrahedron_faceB_quasigeodesic`, and `noTwoVertexQGTetrahedron_not_isEdgeTwoVertexQuasigeodesic`: formal verification of the Section 5 example (commented out in `Q3.tex`, lines 455–462, of `arXiv:2109.07444v2`) showing that face `B = cda` has a 3-vertex quasigeodesic boundary and none of its six edges satisfies `IsEdgeTwoVertexQuasigeodesic`.
