# Fundamental Theorem of Projective Geometry over Semirings (`arXiv:2108.01918`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ayush Kumar Tewari, *Fundamental Theorem of Projective Geometry over
Semirings* (`arXiv:2108.01918`, submitted 2021-08-04).

All definitions, lemmas, propositions, theorems, corollaries, examples, and counterexamples
are proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms or megatheorems.

## Formalization Context

Every compiled definition, lemma, theorem, corollary, and example across Sections 2–5 of
`fund_thm_trop_proj.tex` is formalized on canonical shared carriers (`Mathlib`,
`PaperLib.Algebra.Tropical.Semiring`, `PaperLib.Algebra.Semimodule.Boolean`,
`PaperLib.LinearAlgebra.Projectivization.*`, and
`PaperLib.LinearAlgebra.Projectivization.Semifield`).

Four mathematical discrepancies in the compiled preprint (`thm:rank` over principal ideal
semidomains, non-semifield linear semirings in `thm:tropicalfund`, the kernel description in
`thm:alternatefund_trop`, and the claim that $\operatorname{Aut}(\mathbb{TP}^2)$ consists only of
coordinate permutations), together with explicit non-degeneracy and scope hypotheses in
Sections 3–4, are documented with formal counterexamples and adjusted formulations in
[Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2108_01918/SemiringLinearAlgebra.lean`: Section 2 semiring linear algebra
  (`IsSemidomain`, `IsSemimoduleLinIndep`, `IsSemimoduleBasis`, `IsFreeSet`, `IsFreeBasis`,
  `IsSemiLinearSemiring`, `IsPrincipalIdealSemidomain`, `IsLinearSemiring`), Tan (2014) Theorem 4.3
  (`thm_fingenbas_tfae`, `thm_fingenbas_card_eq`), tropical semiring instances, PID repair
  (`thm_rank_pid_of_basis`, `thm_rank_pid`) and tropical counterexamples
  (`counterexample_thm_rank_not_fg`, `counterexample_thm_rank_basis_four`) for `thm:rank`, tropical
  lines and coaxiality (`TropicalLine`, `CoaxialPoints`, `CoaxialLines`, `IsStableTropicalLine`,
  `tropical_incidence_dichotomy`), and semiring semi-linear maps and collineations
  (`SemiringSemilinearEquiv`, `IsSemiringCollineation`).
- `Papers/arxiv_2108_01918/ClassicalFTPG.lean`: Section 3 classical Fundamental Theorem of Projective
  Geometry (`thm_classfund`, `thm_classfund_unique`, `thm_classfund_smul`) and its projective group
  formulation (`thmAlternatefund`).
- `Papers/arxiv_2108_01918/SemifieldFTPG.lean`: Section 3 extreme-point characterization,
  subtraction-free 10-lemma proof chain (`lem1_span_image`, `lem1_span_image_iff`,
  `lem1_span_image_iff_of_basis` through `lem10_semilinearEquiv_induces`),
  the Fundamental Theorem of Projective Geometry over commutative semifields (`thm_tropicalfund`,
  `thm_tropicalfund_smul`, `thm_tropicalfund_unique`, instantiated on $\mathbb{TP}^2$ in
  `thm_tropicalfund_tropical_plane`), and the group isomorphism
  $\operatorname{Aut}(\mathbb{P}(R^n)) \simeq^* \pi'(R^n) / R^\times$ (`thmAlternatefundTrop`).
- `Papers/arxiv_2108_01918/SemifieldFTPGExamples.lean`: Section 3 Example $\mathbb{TP}^2$ and
  componentwise $-\log$ bijection (`negLogPiEquiv`, `negLogProjectivizationEquiv`), plus the formal
  counterexample witnesses for Section 3 formalization notes 2–4 (`erratum1_twoLocalizedInt_witness`,
  `erratum2_maxTropicalScaleTwoAut_ne_one`, `diagFirstCollineation_injective`,
  `erratum3_fixes_basis_ne_one`).
- `Papers/arxiv_2108_01918/TropicalConvexity.lean`: Section 3 tropical convexity over
  $\mathrm{MaxTropical}(\mathrm{WithBot}\,\mathbb{R})$ (`IsTropicallyConvex`, `tropicalConvexHull`,
  `IsTropicalPolytope`, `IsProjectiveTropicalPolytope`), finitary tropical convexity over
  $\mathbb{FT} = (\mathbb{R}, \max, +)$, and a direct proof of Izhakian–Johnson–Kambites (2018)
  Theorem 5.4 (`thm_finite_trop`) with explicit non-vacuity witness in $\mathbb{FT}^3$.
- `Papers/arxiv_2108_01918/TropicalProjectivity.lean`: Section 4 classical perspectivities and
  projectivities in $\mathbb{P}(K^3)$ (`thm_axiom_ax1`, `thm_uniq_proj`), and tropical pencils,
  reduced pencils, compatibility, tropical perspectivities and projectivities, verification of
  Figures 5 and 6 (`fig_trop_perspec_isTropicalPerspectivity`,
  `fig_perspectivity_isTropicalProjectivity`), uniqueness up to coaxial equivalence
  (`thm_uniq_proj_trop_reduced`, `thm_uniq_proj_trop`, `thm_uniq_proj_trop_sameRay`), and the
  non-vacuity witness `nonvacuity_thm_uniq_proj_trop`.
- `Papers/arxiv_2108_01918/CrossRatios.lean`: Section 5 classical cross-ratios and invariance under
  scaling, $\mathrm{GL}_2$, and perspectivities (`detFinTwo_eq_det_cols`, `classicalCrossRatio`,
  `classicalCrossRatio_scale_invariant`, `classicalCrossRatio_matrix_invariant`,
  `classicalCrossRatio_perspectivity_invariant`), tropical determinants and candidate tropical
  cross-ratio (`tropDet`, `tropCrossRatio`, `tropCrossRatio_scale_invariant`,
  `tropBracket_tropMulVec`, `tropCrossRatio_not_matrix_invariant`), ordered blueprints and
  bluefields (`OrderedSemiring`, `OrderedBlueprint`, `OrderedBluefield`), and valuation lattices
  (`TropicalLatticePoint`, `IsValuationLattice`, `ValuationLatticeAdjacent`,
  `exists_adjacent_not_equiv_lattices`).

### Shared Library Foundation

- `PaperLib/LinearAlgebra/Projectivization/Semifield.lean`: Paper-independent projectivization
  `Projectivization.SemifieldProjectivization R M` for semimodules over commutative semifields, the
  field-vs.-zero-sum-free dichotomy, collinearity and collineations, semilinear maps, and the
  canonical equivalence `Projectivization.SemifieldProjectivization K V ≃ ℙ K V` over fields.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source of Ayush
Kumar Tewari, *Fundamental Theorem of Projective Geometry over Semirings* (`arXiv:2108.01918`,
`fund_thm_trop_proj.tex`). Each item below is backed by a formal
counterexample and an adjusted formulation proved under standard Lean axioms in `Papers/arxiv_2108_01918/`.

### 1. Subsemimodule rank theorem over principal ideal semidomains (`thm:rank`)

- **Location**: `fund_thm_trop_proj.tex:464-466` (proof at lines `468-518`), `arXiv:2108.01918`.
- **Source statement**: For any principal ideal semidomain $R$, any free and finitely generated
  $R$-semimodule $F$, and any subsemimodule $E \subseteq F$, $E$ is free and finitely generated with
  $\operatorname{rank}(E) \le \operatorname{rank}(F)$.
- **Note**: The proof uses subtraction ($z - r u \in E_C$, line `502`), which is unavailable
  in semirings without additive inverses. Over the tropical semiring
  $\mathbb{T} = (\mathbb{R} \cup \{-\infty\}, \max, +)$ — which is itself verified in the paper to
  be a principal ideal semidomain and a linear semiring — both conclusions fail:
  1. The subsemimodule $E = \{v \in \mathbb{T}^2 : v = 0 \lor v_1 < v_0\} \le \mathbb{T}^2$ is not
     finitely generated.
  2. There exists a finitely generated subsemimodule $E \le \mathbb{T}^3$ admitting a linearly
     independent generating set of cardinality $4 > 3$ and admitting no free basis at all.
- **Formal counterexamples**:
  - `Papers.arxiv_2108_01918.counterexample_thm_rank_not_fg`
  - `Papers.arxiv_2108_01918.counterexample_thm_rank_basis_four`
    (in `Papers/arxiv_2108_01918/SemiringLinearAlgebra.lean`).
- **Formalization**: Over any principal ideal domain (`[CommRing R] [IsDomain R]
  [IsPrincipalIdealRing R]`), every submodule $E$ of a finitely generated free $R$-module $F$ of
  rank $n$ is free and finitely generated of rank $m \le n$:
  `Papers.arxiv_2108_01918.thm_rank_pid_of_basis` and `Papers.arxiv_2108_01918.thm_rank_pid`.
  Note that Section 3's main theorem operates directly on free semimodules with explicit finite
  bases and does not depend on `thm:rank`.

### 2. Linear semirings vs. commutative semifields in `thm:tropicalfund`

- **Location**: `fund_thm_trop_proj.tex:752-754` (and proof Lemma 4 at lines `818-845`),
  `arXiv:2108.01918`.
- **Source statement**: The Fundamental Theorem of Projective Geometry over semirings is stated for
  free, finitely generated semimodules of equal rank $n \ge 3$ over *linear semirings* $R, R'$
  (defined in Section 2 as semi-linear principal ideal semidomains), and the proof of Lemma 4 forms
  differences $v_i - v_j$ (lines `821-840`).
- **Note**:
  1. For non-semifield linear semirings, the statement fails. Any discrete valuation ring $R$ — for
     example $R = \mathbb{Z}_{(2)}$ (`TwoLocalizedInt`) — and its fraction field
     $K = \operatorname{Frac}(R)$ are both linear semirings and are not semiring-isomorphic, yet the
     nonzero-scalar projective space of $R^3$ is bijectively and collinearity-preservingly
     equivalent to $\mathbb{P}(K^3)$ (and $R^3$ admits strictly nested rank-$1$ free submodules
     $\langle \pi e_0 \rangle < \langle e_0 \rangle$).
  2. In zero-sum-free semifields such as $\mathbb{T}$, differences $v_i - v_j$ do not exist, so the
     classical intersection argument in Lemma 4 must be replaced by a subtraction-free argument.
- **Formal counterexample**:
  - `Papers.arxiv_2108_01918.erratum1_twoLocalizedInt_witness` (generalized in
    `isLinearSemiring_of_isDiscreteValuationRing`,
    `isEmpty_ringEquiv_fractionRing_of_isDiscreteValuationRing`,
    `nonzeroScalarProjectivizationEquivFractionRing_collinear_iff`, and
    `exists_strictly_nested_rankOne_submodules_of_isDiscreteValuationRing` in
    `Papers/arxiv_2108_01918/SemifieldFTPGExamples.lean`).
- **Formalization**: Over any commutative semifields $R, R'$ (`[Semifield R] [Semifield R']`, which
  includes all fields as well as all zero-sum-free commutative semifields such as $\mathbb{T}$ and
  $\mathbb{B}$), every one-way collineation $\sigma : \mathbb{P}(V) \simeq \mathbb{P}(V')$ between
  free semimodules of equal rank $n \ge 3$ is induced by a semiring isomorphism $\mu : R \simeq+* R'$
  and a semiring semi-linear equivalence $e : V \simeqₛₗ[\mu] V'$, unique up to scaling by a unit
  $\alpha \in R^\times$. All ten proof lemmas are established subtraction-free in
  `Papers/arxiv_2108_01918/SemifieldFTPG.lean`:
  `Papers.arxiv_2108_01918.thm_tropicalfund`, `Papers.arxiv_2108_01918.thm_tropicalfund_smul`,
  and `Papers.arxiv_2108_01918.thm_tropicalfund_unique`.

### 3. Kernel of $\pi'(V) \to \operatorname{Aut}(\mathbb{P}(V))$ in `thm:alternatefund_trop`

- **Location**: `fund_thm_trop_proj.tex:978-982`, `arXiv:2108.01918`.
- **Source statement**: Following Theorem `thm:alternatefund_trop`
  ($\operatorname{Aut}(\overline{V}) = P\pi'(V)$), line `982` describes $P\pi'(V)$ as "the quotient
  of $\pi'(V)$ with the group of automorphisms of $R$."
- **Note**: Non-identity semiring automorphisms of $R$ lifted componentwise to $V = R^n$ do
  not act trivially on $\mathbb{P}(V)$. Over $\mathbb{T} = \mathrm{MaxTropical}(\mathrm{WithBot}\,
  \mathbb{R})$ in rank $3$, the componentwise lift of the semiring automorphism $x \mapsto 2x$ maps
  $[0 : 1 : -\infty]$ to $[0 : 2 : -\infty] \neq [0 : 1 : -\infty]$, so it induces a non-identity
  collineation on $\mathbb{TP}^2$. The true kernel of $\pi'(V) \to \operatorname{Aut}(\mathbb{P}(V))$
  is the normal subgroup $R^\times$ of unit scalar homotheties, matching the classical quotient
  $P\pi(V) = \pi(V) / k^\times$.
- **Formal counterexample**:
  - `Papers.arxiv_2108_01918.erratum2_maxTropicalScaleTwoAut_ne_one` (in
    `Papers/arxiv_2108_01918/SemifieldFTPGExamples.lean`).
- **Formalization**: `Papers.arxiv_2108_01918.ker_toSemifieldCollineationAut` proves
  $\ker(\pi'(V) \to \operatorname{Aut}(\mathbb{P}(V))) = R^\times$ for rank $n \ge 2$, and
  `Papers.arxiv_2108_01918.thmAlternatefundTrop` establishes
  $\operatorname{Aut}(\mathbb{P}(R^n)) \simeq^* \pi'(R^n) / R^\times$ for every commutative
  semifield $R$ and $n \ge 3$.

### 4. Automorphisms of $\mathbb{TP}^2$ beyond coordinate permutations

- **Location**: `fund_thm_trop_proj.tex:1063` (following Example $\mathbb{TP}^2$, lines
  `1009-1059`), `arXiv:2108.01918`.
- **Source statement**: Line `1063` states that "all the automorphisms of this space
  [$\mathbb{TP}^2$] are just permutations of the coordinate directions."
- **Note**: In addition to coordinate permutations and positive real rescalings from
  $\operatorname{Aut}(\mathbb{T}) \cong \mathbb{R}_{>0}$, diagonal coordinate scalings
  $[x_0 : x_1 : x_2] \mapsto [u \odot x_0 : x_1 : x_2]$ ($u \in \mathbb{T}^\times \cong \mathbb{R}$)
  yield an uncountable subgroup of collineations in $\operatorname{Aut}(\mathbb{TP}^2)$ that fix all
  three coordinate basis points $e_0^{\mathrm{trop}}, e_1^{\mathrm{trop}}, e_2^{\mathrm{trop}}$
  pointwise yet act non-trivially on $\mathbb{TP}^2$.
- **Formal counterexamples**:
  - `Papers.arxiv_2108_01918.diagFirstCollineation_fixes_basis`
  - `Papers.arxiv_2108_01918.diagFirstCollineation_injective`
  - `Papers.arxiv_2108_01918.erratum3_fixes_basis_ne_one`
    (in `Papers/arxiv_2108_01918/SemifieldFTPGExamples.lean`).
- **Formalization**: The full automorphism group of $\mathbb{TP}^2$ is given by
  `Papers.arxiv_2108_01918.thmAlternatefundTrop` applied to $R = \mathrm{MaxTropical}
  (\mathrm{WithBot}\,\mathbb{R})$ and $n = 3$, namely $P\pi'(\mathbb{T}^3) = \pi'(\mathbb{T}^3) /
  \mathbb{T}^\times$.

### 5. Explicit non-degeneracy and scope hypotheses

- **Classical FTPG (`thm:classfund`, `thm:alternatefund`)** (`fund_thm_trop_proj.tex:746-748`,
  `972-974`): Formalized over commutative fields (`[Field k] [Field k']`) and finite equal
  dimension (`[FiniteDimensional k V]`), matching the standing commutativity convention at
  `fund_thm_trop_proj.tex:388` and `PaperLib.LinearAlgebra.Projectivization.Collineation`.
- **Tan's basis cardinality theorem (`thm:fingenbas`) and `thm:finite_trop`**
  (`fund_thm_trop_proj.tex:428-436`, `997-1003`): Stated with the explicit non-degeneracy
  typeclasses `[Nontrivial R]` (so $\{1\}$ spans a nontrivial rank-1 module) and `[NeZero n]`
  ($n \ge 1$ for projective $n$-polytopes in $\mathbb{FT}^n$).
- **Tropical projectivity uniqueness (`thm:uniq_proj_trop`)** (`fund_thm_trop_proj.tex:1251-1253`,
  proof at lines `1256-1284`): Formalizing a three-point reduced tropical pencil
  $l(\overline{A}, \overline{B}, \overline{C})$ requires one representative on each of the three
  open half-rays (`P₁.ptsDiag.Nonempty`, `P₁.ptsNegX.Nonempty`, `P₁.ptsNegY.Nonempty`, i.e.,
  $p, q, r \ge 1$). Lifting the unique reduced-pencil ray permutation $\sigma$ to a bijection
  `P₁.allPoints ≃ P₂.allPoints` mapping each ray $r$ onto $\sigma(r)$ and extending
  $R_1(r) \mapsto R_2(\sigma(r))$ requires matching ray cardinalities
  `(P₁.ptsOnRay r).card = (P₂.ptsOnRay (σ r)).card`, which holds automatically from
  `CompatibleTropicalPencils` in the same-ray case $\sigma = 1$ constructed in the proof
  (`fund_thm_trop_proj.tex:1283`; `Papers.arxiv_2108_01918.thm_uniq_proj_trop_sameRay`).

## Source & Attribution

- **Title**: *Fundamental Theorem of Projective Geometry over Semirings*
- **Author(s)**: Ayush Kumar Tewari
- **Copyright**: Copyright © 2021 Ayush Kumar Tewari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01918 (`arXiv:2108.01918v1`); arXiv math.AG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
