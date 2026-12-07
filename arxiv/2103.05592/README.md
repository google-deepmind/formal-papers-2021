# One-Sided $k$-Orthogonal Matrices Over Finite Semi-Local Rings And Their Codes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Virgilio P. Sison and Charles R. Repizo,
*One-Sided $k$-Orthogonal Matrices Over Finite Semi-Local Rings And Their Codes*
(`arXiv:2103.05592v2`).

## Formalization Notes

The notes below record four discrepancies between printed statements in the compiled LaTeX source `main.tex` (`arXiv:2103.05592v2`) and their mathematically exact forms, together with the repaired Lean statements and compiling counterexamples in [`Errata.lean`](Papers/arxiv_2103_05592/Errata.lean).

---

### 1. Converse to the Group Theorem for $O_n(k, R)$ (`main.tex:202-205`)

- **Source location**: Section 3.1, Proposition at `main.tex:202-205` (`arXiv:2103.05592v2`).
- **Printed statement**: *"Let $R$ be any commutative ring with unity $1 \neq 0$. If $O_n(k, R)$ is a group, then $k = 1$."*
- **Note**: The proof implicitly assumes that $O_n(k, R)$ is a *subgroup of $GL_n(R)$* (so that its identity element is the ambient identity $I_n$). As an abstract multiplicative semigroup, $O_n(k, R)$ can form a group with identity $k I_n \neq I_n$ even when $k \neq 1$:
  - Over $\mathbb{F}_3 = \mathbb{Z}_3$ with $n = 2$ and $k = 0 \neq 1$, $O_2(0, \mathbb{Z}_3) = \{0_2\}$ has cardinality $1$ and is a trivial multiplicative group.
  - Over the finite semi-local ring $\mathbb{Z}_6$ with $n = 2$ and $k = 3 \neq 1$, $O_2(3, \mathbb{Z}_6) = \{3 I_2, 3 J_2\}$ has cardinality $2$ and is isomorphic as a multiplicative semigroup to $\mathbb{Z}_2$ (`Multiplicative (ZMod 2)`), with group identity $3 I_2 \neq I_2$.
- **Amended formalization**:
  - `Papers.arxiv_2103_05592.eq_one_of_one_mem_twoSidedKOrthogonalSet` (`KOrthogonalSemigroups.lean`): if $I_n \in O_n(k, R)$ (for nonempty index type $\iota$), then $k = 1$.
  - `Papers.arxiv_2103_05592.eq_one_of_exists_isUnit_mem_twoSidedKOrthogonalSet` (`KOrthogonalSemigroups.lean`): if $k$ is idempotent and $O_n(k, R)$ contains an invertible matrix (for nonempty $\iota$), then $k = 1$.
  - `Papers.arxiv_2103_05592.eq_one_of_twoSidedKOrthogonalSet_eq_subgroup_gl` (`KOrthogonalSemigroups.lean`): if $O_n(k, R)$ equals the underlying matrix set of a subgroup of $GL_n(R)$ (the implicit assumption in the paper's proof), then $k = 1$.
- **Compiling counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2103_05592.erratum1_zero_zmod3`
  - `Papers.arxiv_2103_05592.erratum1ZMod6MulEquiv`
  - `Papers.arxiv_2103_05592.erratum1_three_zmod6`

---

### 2. Residue-Field Decompositions of $GL_n(R)$ and $O_n(R)$ for Finite Semi-Local Rings (`main.tex:55-58`, `211-218`)

- **Source location**: Section 2.1 (`main.tex:55-58`) and Section 3.2, Corollary 3.19 (Eq. (5), Eq. (6)) at `main.tex:211-218` (`arXiv:2103.05592v2`).
- **Printed statement**: Claims that for any finite semi-local ring $R$ with maximal ideals $I_1, \dots, I_m$ ($m \ge 2$) and residue fields $R / I_j \cong \mathbb{F}_{q_j}$,
  $$GL_n(R) \cong \prod_{j=1}^m GL_n(\mathbb{F}_{q_j}), \qquad O_n(R) \cong \prod_{j=1}^m O_n(\mathbb{F}_{q_j}),$$
  with corresponding product cardinality formulas.
- **Note**: By Han's (2006) matrix Chinese Remainder Theorem (Theorem 2.1), the quotient by the intersection of the maximal ideals is $R / (I_1 \cap \cdots \cap I_m) = R / \mathrm{Jac}(R)$, which is isomorphic to $R$ if and only if the Jacobson radical vanishes ($\mathrm{Jac}(R) = 0$, i.e., $R$ is reduced/semisimple). When $\mathrm{Jac}(R) \neq 0$, the canonical projection $R \to \prod_{j=1}^m R / I_j$ has nontrivial kernel.
  - Concrete counterexample: $R = \mathbb{Z}_4 \times \mathbb{Z}_2$ is a finite commutative semi-local ring with $m = 2$ maximal ideals ($2\mathbb{Z}_4 \times \mathbb{Z}_2$ and $\mathbb{Z}_4 \times \{0\}$), both having residue field $\mathbb{F}_2$, and $\mathrm{Jac}(R) = 2\mathbb{Z}_4 \times \{0\} \neq 0$. For $n = 2$:
    $$|GL_2(\mathbb{Z}_4 \times \mathbb{Z}_2)| = 96 \cdot 6 = 576 \neq 36 = |GL_2(\mathbb{F}_2) \times GL_2(\mathbb{F}_2)|,$$
    $$|O_2(\mathbb{Z}_4 \times \mathbb{Z}_2)| = 16 \cdot 2 = 32 \neq 4 = |O_2(\mathbb{F}_2) \times O_2(\mathbb{F}_2)|.$$
  - All concrete rings examined in Section 3.2 of the paper ($\mathcal{R}_2$, $\mathbb{Z}_6$, $\mathbb{F}_{2^r} + v\mathbb{F}_{2^r}$, and $\mathbb{F}_{p^r} + v\mathbb{F}_{p^r}$ for odd $p$) have $\mathrm{Jac}(R) = 0$, so all examples and Tables 2–5 in the paper remain unaffected.
- **Amended formalization (`SemilocalProducts.lean`)**:
  - `Papers.arxiv_2103_05592.glQuotientJacobsonMulEquiv` and `Papers.arxiv_2103_05592.orthogonalGroupQuotientJacobsonMulEquiv`: hold over $R / \mathrm{Jac}(R)$ for every commutative semi-local ring $R$.
  - `Papers.arxiv_2103_05592.glSemilocalMulEquivOfJacobsonEqBot`, `Papers.arxiv_2103_05592.natCard_gl_semilocal_of_jacobson_eq_bot`, `Papers.arxiv_2103_05592.orthogonalGroupSemilocalMulEquivOfJacobsonEqBot`, and `Papers.arxiv_2103_05592.natCard_orthogonalGroup_semilocal_of_jacobson_eq_bot`: hold directly over $R$ under the explicit hypothesis `Ring.jacobson R = ⊥`.
- **Compiling counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2103_05592.isSemilocalRing_zmod4_prod_zmod2`
  - `Papers.arxiv_2103_05592.natCard_maximalSpectrum_zmod4_prod_zmod2`
  - `Papers.arxiv_2103_05592.jacobson_zmod4_prod_zmod2_ne_bot`
  - `Papers.arxiv_2103_05592.residueField_zmod4_prod_zmod2_equiv`
  - `Papers.arxiv_2103_05592.erratum2_zmod4_prod_zmod2`
  - `Papers.arxiv_2103_05592.erratum2_prod_residueField_ne`

---

### 3. Residue-Field Decompositions of $LO_n(k, R)$ and $RO_n(k, R)$ (`main.tex:226-233`, `256`)

- **Source location**: Section 3.2, Corollary 3.22 (Eq. (7)) at `main.tex:226-233` and Example 3.26 at `main.tex:255-257` (`arXiv:2103.05592v2`).
- **Printed statement**: Claims that for any finite semi-local ring $R$ and idempotent $k \neq 1$,
  $$LO_n(k, R) \cong \prod_{j=1}^m LO_n(a_j, \mathbb{F}_{q_j})$$
  (and analogously for $RO_n(k, R)$), with the matching product cardinality formula.
- **Note**: For the same reason as Item 2, the isomorphism requires $\mathrm{Jac}(R) = 0$ (otherwise it describes $LO_n(\bar{k}, R / \mathrm{Jac}(R))$).
  - Concrete counterexample: for $R = \mathbb{Z}_4 \times \mathbb{Z}_2$ and idempotent $k = (0, 0) \neq 1$ (projecting to $(0, 0) \in \mathbb{F}_2 \times \mathbb{F}_2$),
    $$|LO_2((0, 0), \mathbb{Z}_4 \times \mathbb{Z}_2)| = 16 \cdot 4 = 64 \neq 16 = |LO_2(0, \mathbb{F}_2) \times LO_2(0, \mathbb{F}_2)|.$$
  - Ordering note in Example 3.26 (`main.tex:255-257`): the displayed ring isomorphism $a + vb \mapsto (a - b, a + b)$ yields $LO_n(a - b, \mathbb{F}_{p^r}) \times LO_n(a + b, \mathbb{F}_{p^r})$ (`leftKOrthogonalQuadraticUnitSquareMulEquiv`), whereas the displayed semigroup equation swaps the two factors to $LO_n(a + b, \mathbb{F}_{p^r}) \times LO_n(a - b, \mathbb{F}_{p^r})$ (`leftKOrthogonalQuadraticUnitSquareDisplayMulEquiv`, related by swapping factors via `Equiv.prodComm`). Both factor orders are formalized.
- **Amended formalization (`SemilocalProducts.lean`)**:
  - `Papers.arxiv_2103_05592.leftKOrthogonalQuotientJacobsonMulEquiv`, `Papers.arxiv_2103_05592.rightKOrthogonalQuotientJacobsonMulEquiv`, `Papers.arxiv_2103_05592.twoSidedKOrthogonalQuotientJacobsonMulEquiv` over $R / \mathrm{Jac}(R)$.
  - `Papers.arxiv_2103_05592.leftKOrthogonalSemilocalMulEquivOfJacobsonEqBot`, `Papers.arxiv_2103_05592.rightKOrthogonalSemilocalMulEquivOfJacobsonEqBot`, `Papers.arxiv_2103_05592.twoSidedKOrthogonalSemilocalMulEquivOfJacobsonEqBot`, `Papers.arxiv_2103_05592.natCard_leftKOrthogonal_semilocal_of_jacobson_eq_bot`, `Papers.arxiv_2103_05592.natCard_rightKOrthogonal_semilocal_of_jacobson_eq_bot`, and `Papers.arxiv_2103_05592.natCard_twoSidedKOrthogonal_semilocal_of_jacobson_eq_bot` under `Ring.jacobson R = ⊥`.
  - `Papers.arxiv_2103_05592.leftKOrthogonalQuadraticUnitSquareMulEquiv` and `Papers.arxiv_2103_05592.leftKOrthogonalQuadraticUnitSquareDisplayMulEquiv`.
- **Compiling counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2103_05592.erratum3_leftKOrthogonal_zmod4_prod_zmod2`
  - `Papers.arxiv_2103_05592.erratum3_prod_residueField_ne`

---

### 4. Fourth Listed Matrix of $O_2(1 + v, \mathcal{R}_2)$ (`main.tex:181`)

- **Source location**: Section 3.1, Example 3.14 at `main.tex:181` (`arXiv:2103.05592v2`).
- **Printed statement**: Lists the fourth matrix of $O_2(1 + v, \mathcal{R}_2)$ as $\begin{bmatrix} 1 + v & 1 \\ 1 & 1 + v \end{bmatrix}$.
- **Note**: In $\mathcal{R}_2 = \mathbb{F}_2 + v\mathbb{F}_2$ ($v^2 = v$, characteristic $2$), $(1 + v)^2 + 1^2 = (1 + v) + 1 = v \neq 1 + v$, so $\begin{bmatrix} 1 + v & 1 \\ 1 & 1 + v \end{bmatrix}$ lies in $O_2(v, \mathcal{R}_2)$ (correctly listed on line 180) and not in $O_2(1 + v, \mathcal{R}_2)$. The missing fourth element of $O_2(1 + v, \mathcal{R}_2)$ is $\begin{bmatrix} v & 1 \\ 1 & v \end{bmatrix}$ (which satisfies $v^2 + 1^2 = 1 + v$ and already appears in the paper's own enumeration of $LO_2(1 + v, \mathcal{R}_2)$ at `main.tex:129`).
- **Amended formalization & witness (`KOrthogonalSemigroups.lean`, `Errata.lean`)**:
  - `Papers.arxiv_2103_05592.twoSidedKOrthogonalSet_r2_one_add_v_eq` (`KOrthogonalSemigroups.lean`)
  - `Papers.arxiv_2103_05592.erratum4_r2_one_add_v` and `Papers.arxiv_2103_05592.erratum4_twoSidedKOrthogonalSet_r2_one_add_v_eq` (`Errata.lean`)

## Source & Attribution

- **Title**: *One-Sided $k$-Orthogonal Matrices Over Finite Semi-Local Rings And Their Codes*
- **Author(s)**: Virgilio P. Sison, Charles R. Repizo
- **Copyright**: Copyright © 2021 Virgilio P. Sison, Charles R. Repizo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05592 (`arXiv:2103.05592v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, examples, and cardinality tables (Tables 1–5) from the compiled source `main.tex` (`arXiv:2103.05592v2`) are formalized and proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with no additional axioms or external postulates.

Four statements in `arXiv:2103.05592v2` require mild qualification or correction relative to their printed wording:
1. The converse to the group theorem (`main.tex:202-205`) requires $I_n \in O_n(k, R)$ (or a unit in $O_n(k, R)$ for idempotent $k$), since $O_2(0, \mathbb{F}_3)$ and $O_2(3, \mathbb{Z}_6)$ form groups with $k \neq 1$.
2. The residue-field product decompositions of $GL_n(R)$ and $O_n(R)$ (`main.tex:55-58`, `main.tex:211-218`) hold over $R / \mathrm{Jac}(R)$ for every commutative semi-local ring $R$, and over $R$ itself when $\mathrm{Jac}(R) = 0$.
3. The residue-field product decompositions of $LO_n(k, R)$ and $RO_n(k, R)$ (`main.tex:226-233`) likewise hold over $R / \mathrm{Jac}(R)$ in general and over $R$ when $\mathrm{Jac}(R) = 0$.
4. In the explicit list of $O_2(1 + v, \mathcal{R}_2)$ (`main.tex:181`), the fourth matrix is $\begin{bmatrix} v & 1 \\ 1 & v \end{bmatrix}$ rather than the repeated $\begin{bmatrix} 1 + v & 1 \\ 1 & 1 + v \end{bmatrix} \in O_2(v, \mathcal{R}_2)$.

Detailed notes and compiling Lean counterexamples for each item are recorded in `## Formalization Notes` and [`Papers/arxiv_2103_05592/Errata.lean`](Papers/arxiv_2103_05592/Errata.lean).

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2103_05592`, built directly on canonical shared carriers (`Matrix.orthogonalGroup`, `Matrix.GeneralLinearGroup`, `QuadraticAlgebra`, `BooleanRing`, `IsIdempotentElem`, `DihedralGroup`, `IsKleinFour`, `IsSemilocalRing`, `TauCeti.LinearCode`, `TauCeti.GLOrthogonal`, `Submodule.euclideanDual`, `Submodule.IsSelfOrthogonal`, `Submodule.IsSelfDual`, `Submodule.IsLCD`, `Set.hammingMinDist`, and `ProbabilityTheory.torusLeeDist`):

- **[`Papers/arxiv_2103_05592/`](Papers/arxiv_2103_05592/)**: standalone module directory for this paper.
- **[`Defs.lean`](Papers/arxiv_2103_05592/Defs.lean)**: one-sided and two-sided $k$-orthogonal, antiorthogonal, self-orthogonal, right row-antiorthogonal, and row right self-orthogonal matrix predicates; subsemigroups $LO_n(k, R)$, $RO_n(k, R)$, and $O_n(k, R)$; ideal congruence `matrixRingCon`; Han's (2006) CRT ring isomorphism `hanMatrixQuotientEquiv` and `hanGLQuotientEquiv`.
- **[`Transport.lean`](Papers/arxiv_2103_05592/Transport.lean)**: ring-homomorphism and ring-equivalence transport, indexed and binary product splittings of $LO_n$, $RO_n$, $O_n$, and $GL_n$, the Boolean ring $\mathcal{R}_2 = \mathbb{F}_2 + v\mathbb{F}_2$, and quadratic splittings `splitIdempotentRingEquiv` and `splitUnitSquareRingEquiv`.
- **[`KOrthogonalSemigroups.lean`](Papers/arxiv_2103_05592/KOrthogonalSemigroups.lean)**: Section 2.1 determinant remarks and Section 3.1 results — scalar stability (Proposition 3.6), non-monoid property, Example 3.9 ($|O_2(1, \mathbb{Z}_6)| = 16$, non-normality in $GL_2(\mathbb{Z}_6)$ of order $288$), disjointness partition, transpose bijection (Eq. (4), Theorem 3.12), Table 1, classification of $O_2(k, \mathcal{R}_2)$ (Proposition 3.13) and `IsKleinFour`, Theorem 3.16 and Corollary 3.17 ($LO_n(1, R) = RO_n(1, R) = O_n(R)$), and the qualified converse (Proposition 3.18).
- **[`SemilocalProducts.lean`](Papers/arxiv_2103_05592/SemilocalProducts.lean)**: Section 2.2 ring properties ($\mathcal{R}_2$, $\mathbb{Z}_6$, local finite chain rings $\mathbb{Z}_{p^r}$, idempotent count $2^{\omega(n)}$ in $\mathbb{Z}_n$), formula Eq. (2) for $|GL_n(\mathbb{F}_q)|$, Section 3.2 CRT decompositions over $R / \mathrm{Jac}(R)$ and reduced semi-local rings ($\mathrm{Jac}(R) = 0$), $O_2(1, \mathbb{Z}_6) \cong \mathbb{Z}_2 \times D_4$, and splittings for $\mathcal{R}_2$, $\mathbb{Z}_6$, $\mathbb{F}_{2^r} + v\mathbb{F}_{2^r}$, and $\mathbb{F}_{p^r} + v\mathbb{F}_{p^r}$ (Examples 3.23, 3.24, 3.25, 3.26).
- **[`CardinalityTables.lean`](Papers/arxiv_2103_05592/CardinalityTables.lean)**: exact cardinalities for all 16 rows across Tables 2–5 ($2 \times 2$ and $3 \times 3$ matrices over $\mathcal{R}_2$ and $\mathbb{Z}_6$).
- **[`CodingDefs.lean`](Papers/arxiv_2103_05592/CodingDefs.lean)**: row-generated linear codes over commutative rings (`rowCode`), minimal generator matrices, leading-systematic generator matrices and codes (`leadingSystematicMatrix`, `leadingSystematicCode`), Lee weight and minimum Lee distance over $\mathbb{Z}_4$ (bridged to `ProbabilityTheory.torusLeeDist`), and the rate-$4/8$ octacode $\mathcal{O}_8$.
- **[`OrthogonalCodes.lean`](Papers/arxiv_2103_05592/OrthogonalCodes.lean)**: Section 2.3, Section 3.3, and Section 4 coding results — equivalence of left and right antiorthogonality, characteristic-$2$ coincidence with orthogonality, leading-systematic self-dual iff square antiorthogonal, weakly self-dual iff right row-antiorthogonal, row-deletion and non-extendability counterexamples, octacode $\mathcal{O}_8$ and deleted rate-$3/7$ code (self-dual / weakly self-dual, Lee distance $6$, Hamming distance $4$), row right self-orthogonal criterion, LCD criterion from right row self-orthogonal $A$, and odd-order antiorthogonal nonexistence over $\mathbb{F}_3$ and $\mathbb{Z}_6$.
- **[`Errata.lean`](Papers/arxiv_2103_05592/Errata.lean)**: compiling counterexamples on canonical carriers for the four statement discrepancies in `arXiv:2103.05592v2`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_05592'
lake exe axioms --module 'Papers.arxiv_2103_05592'
```
