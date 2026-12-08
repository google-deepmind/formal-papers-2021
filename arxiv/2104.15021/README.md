# Formalizing the Face Lattice of Polyhedra (`arXiv:2104.15021v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Formalizing the Face Lattice of Polyhedra* by Xavier Allamigeon,
Ricardo D. Katz, and Pierre-Yves Strub, proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with no extra axioms, no megatheorems, and no open-conjecture
hypotheses.

## Source & Attribution

- **Title**: *Formalizing the Face Lattice of Polyhedra*
- **Author(s)**: Xavier Allamigeon, Ricardo D. Katz, Pierre-Yves Strub
- **Copyright**: Copyright © 2021 Xavier Allamigeon, Ricardo D. Katz, Pierre-Yves Strub (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.15021 (`arXiv:2104.15021v4`);
  DOI: https://doi.org/10.46298/lmcs-18(2:10)2022; Logical Methods in Computer Science, Volume 18,
  Issue 2 (May 18, 2022) lmcs:7436
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All results across Sections 1–5 of `journalR.tex` (`arXiv:2104.15021v4`)
are proved unconditionally over an arbitrary linearly ordered field
`[Field R] [LinearOrder R] [IsStrictOrderedRing R]` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with `ℝ`-bridges to `TauCeti.IsConvexPolyhedron`,
`Bornology.IsBounded`, `IsExposed ℝ`, `AffineSubspace`, `affineSpan ℝ`, `Set.extremePoints ℝ`,
`IsAtomistic`, `IsCoatomistic`, `GradeMinOrder ℕ`, and `SimpleGraph.IsVertexConnected`.

One minor omitted hypothesis in `Lemma graded` (`journalR.tex:732–735`) is documented with a
machine-checked `2`-dimensional slab counterexample (`not_graded_pdim_slab_fin2`) and sharp repairs
(`graded_of_ne_bot`, `graded_of_isPointed`, `graded_of_isBounded`, and `graded_faceRank` /
`instGradeMinOrderFaceLattice`) in `## Formalization Notes` below. In addition,
`Instantiations.lean` provides concrete `2`-dimensional hypercube joint-hypothesis witnesses for
gradedness, facets, atomicity, coatomicity, the diamond property, and Balinski's theorem, as well as
the `1`-dimensional pointed unbounded half-line `halfLine1` showing that boundedness cannot be
relaxed to pointedness in `isAtomistic_faceLattice` or `isCoatomistic_faceLattice`.

## Formalization Notes

- **`Lemma graded` (`journalR.tex:732–735`, `arXiv:2104.15021v4`)**: As stated in Section 4.1 for
  arbitrary (possibly unpointed) polyhedra `P : Polyhedron R n` and `Q = ⊥`, the intermediate-face
  statement `Q ≤ Q' → pdim Q + 1 < pdim Q' → ∃ F ∈ faceSet P, Q < F ∧ F < Q'` does not hold when `P`
  has a nontrivial lineality space. The proof outline (`journalR.tex:737`) reduces to nonempty `Q`,
  omitting either `Q ≠ ⊥`, pointedness (`linealitySpace P = ⊥` / `IsBoundedPoly P`), or the shift by
  `Module.finrank R (linealitySpace P)` in the rank function.
  - **Counterexample**: For `n = 2`, `R = ℝ`, `slabPoly2 := {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}`,
    and its left boundary face `slabLine0 := {x : Fin 2 → ℝ | x 0 = 0}`, we have
    `⊥ ∈ faceSet slabPoly2`, `slabLine0 ∈ faceSet slabPoly2`, `⊥ ≤ slabLine0`, and
    `pdim ⊥ + 1 = 1 < 2 = pdim slabLine0`, yet `slabLine0` has no nonempty proper face, so no
    `F ∈ faceSet slabPoly2` satisfies `⊥ < F < slabLine0`. Formalized under standard Lean axioms as
    `Papers.arxiv_2104_15021.not_graded_pdim_slab_fin2` and
    `Papers.arxiv_2104_15021.not_graded_pdim` in `Papers/arxiv_2104_15021/FaceLattice.lean`.
  - **Sharp formal repairs** (in `Papers/arxiv_2104_15021/FaceLattice.lean`, with all downstream
    results proved unconditionally):
    1. `Papers.arxiv_2104_15021.graded_of_ne_bot`: holds for every polyhedron `P` when `Q ≠ ⊥`.
    2. `Papers.arxiv_2104_15021.graded_of_isPointed` / `graded_of_isBounded`: holds with `pdim`
       (including at `Q = ⊥`) for every pointed or bounded polyhedron `P`.
    3. `Papers.arxiv_2104_15021.graded_faceRank` and `instGradeMinOrderFaceLattice`: with the
       universal rank `faceRank P F := if F = ⊥ then 0 else pdim F - finrank (linealitySpace P)`
       (which agrees with `pdim` on pointed and bounded polyhedra), `FaceLattice P` is a
       `GradeMinOrder ℕ` for every polyhedron `P`.

- **Coq/MathComp `bool`/`reflect` predicates and canonical-structure casts (`journalR.tex:172–186`,
  `341–386`, `794–796`)**: In the source Coq/MathComp development, `HPoly` membership, `poly_subset`,
  `poly_equiv`, and finite-set predicates are stated using `bool` with `reflect` lemmas, and
  coercions into `{poly base}` use Coq `Canonical` structures with `Phantom` casts
  (`Q %:poly_base`). In Lean 4, `polySubset`, `polyEquiv`, `IsFaceSet`, and `HasBase` are
  formulated idiomatically as `Prop` predicates with `↔` characterizations (`poly_subsetP`,
  `poly_subsetPn`, `poly_equivP`), while computable `Decidable` / Fourier–Motzkin `Bool` decision
  procedures are provided via `HPoly.instDecidableMemToSet` (`Defs.lean`), `polySubsetBool`,
  `polyEquivBool`, `poly_subset_boolP`, `poly_subset_boolPn`, `poly_equiv_boolP`,
  `instDecidablePolySubset`, and `instDecidablePolyEquiv` (`Operations.lean`). Ambient base
  membership in `PolyBase base := { Q : Polyhedron R n // HasBase base Q }` is constructed via
  explicit `HasBase` closure lemmas (`hasBase_bot`, `hasBase_polyOfBase`, `hasBase_polyOfBaseEq`,
  `HasBase.inf`, `argmin_baseP` in `Faces.lean`, and `hasBase_slice` in `Intervals.lean`),
  preserving all mathematical statements equivalently.

## Module Map

| Module | Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2104_15021/Defs.lean` | §1.1, §1.2 | `HPoly`, `polySubset`, `polyEquiv`, `Polyhedron`, `quotientHPolyEquivPolyhedron`, `LRel`, `hs`, `hp`, `polyOfBase`, `polyOfBaseEq`, `pt`, `IsBoundedPoly`, `CompactPoly`, `Polyhedron.isConvexPolyhedron` |
| `Papers/arxiv_2104_15021/LPDuality.lean` | §1.2 | `hpoly_farkas_affine`, `hpoly_weak_duality`, `hpoly_strong_duality_of_optimal`, `hpoly_isOptimal_iff_complementary_slackness`, `hpoly_strong_duality_of_feasible`, `polyhedron_exists_optimal_of_bddBelow`, `polyOfBase_farkas_affine`, `polyOfBase_strong_duality_of_optimal`, `polyOfBase_isOptimal_iff_complementary_slackness`, `exists_hpoly_strong_duality_witness_fin2` |
| `Papers/arxiv_2104_15021/Operations.lean` | §1.2, §4.2 | `proj0`, `proj0P`, `polyOfBaseNonemptyBool`, `polySubsetBool`, `polyEquivBool`, `poly_subset_boolP`, `poly_equiv_boolP`, `mapPoly`, `in_map_polyP`, `conv`, `in_convP`, `coe_conv`, `compact_conv`, `segm`, `separation` |
| `Papers/arxiv_2104_15021/Faces.lean` | §2.1–2.3 | `argmin`, `IsFaceSet`, `IsFace`, `isFaceSet_real_iff_isExposed`, `face_characterization`, `face_of_face`, `HasBase`, `PolyBase`, `pbFaceSet`, `argmin_baseP`, `pb_faceP`, `sigmaPolyBaseSetoid`, `quotientSigmaPolyBaseEquivPolyhedron`, `faceSet`, `face_set_morph`, `polybW`, `face_set_polyI` |
| `Papers/arxiv_2104_15021/Dimension.lean` | §3.1–3.3, §4.1 | `active`, `in_active`, `affineOfSubmodule`, `in_affineP`, `affineToPoly`, `pbHull`, `hull`, `relintPt`, `relint_ptP`, `pb_hullP`, `hullE`, `hullP`, `hull_eq_affineSpan`, `face_hullI`, `adim`, `pdim`, `hull_line`, `dim_segm`, `dim2P`, `dim_pt`, `dim1P`, `dim_hp`, `NonRedundant`, `non_redundant_baseW`, `activeU1`, `dim_facet`, `IsFacet`, `facetP` |
| `Papers/arxiv_2104_15021/Vertices.lean` | §4, §4.2, §4.3 | `FaceLattice`, `faceSublatticeOrderIso`, `isExtreme_of_mem_faceSet`, `vertexSet`, `in_vertex_setP`, `coe_vertexSet_eq_extremePoints`, `conv_vertex_set`, `face_set_segm`, `atomisticP`, `face_atomistic`, `isAtomistic_faceLattice` |
| `Papers/arxiv_2104_15021/FaceLattice.lean` | §4.1–4.2 | `pdim_strictMono_on_faceSet`, `face_dim1`, `graded_of_ne_bot`, `slabPoly2`, `not_graded_pdim_slab_fin2`, `linealitySpace`, `IsPointed`, `graded_of_isPointed`, `faceRank`, `graded_faceRank`, `instGradeMinOrderFaceLattice`, `nonempty_face_eq_inf_facets`, `face_coatomistic`, `isCoatomistic_faceLattice` |
| `Papers/arxiv_2104_15021/Intervals.lean` | §4.3 | `slice`, `hasBase_slice`, `vertexFigureOrderIso`, `pdim_slice_vertexFigure`, `closed_by_interval_r`, `closed_by_interval`, `diamond` |
| `Papers/arxiv_2104_15021/Balinski.lean` | §5.1–5.4 | `adj`, `vertexGraph`, `improve`, `adj_argmin`, `improve_path`, `connected_graph`, `subset_hp`, `balinski`, `isVertexConnected_vertexGraph`, `unitCube`, `isVertexConnected_unitCube` |
| `Papers/arxiv_2104_15021/Instantiations.lean` | §4.2–4.3, §5.4 | `isBoundedPoly_iff_exists_conv`, `zero_mem_vertexSet_unitCube`, `single_one_mem_vertexSet_unitCube`, `unitCube_fin2_diamond_witness`, `unitCube_fin2_graded_and_facet_witness`, `unitCube_fin2_balinski_witness`, `halfLine1`, `not_isAtomistic_faceLattice_halfLine1`, `not_isCoatomistic_faceLattice_halfLine1` |

## Related formalizations

- **Companion Rocq/Coq/HOL4/HOL-Light formalization (Xavier Allamigeon, Ricardo D. Katz, Pierre-Yves Strub)** ([https://github.com/Coq-Polyhedra/Coq-Polyhedra](https://github.com/Coq-Polyhedra/Coq-Polyhedra)) — Original Rocq/Coq/HOL4/HOL-Light formalization referenced in arXiv:2104.15021; this Lean 4 package is an independent AI-generated formalization from the paper.
