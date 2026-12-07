# Rota–Baxter $C^{\ast}$-Algebras (`arXiv:2109.07572v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhonghua Li and Shukun Wang, *"Rota-Baxter $C^{\ast}$-algebras"* (`arXiv:2109.07572v1`, 16 September 2021), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all sections, definitions, examples, lemmas, propositions, theorems, and corollaries of `arXiv:2109.07572v1`:

- **Section 2.1 (`Papers/arxiv_2109_07572/Basic.lean`)**: Bundled unital and non-unital Rota–Baxter $C^{\ast}$-algebras, Rota–Baxter $C^{\ast}$-subalgebras, and Rota–Baxter $\ast$-homomorphisms; the Volterra integral operator $T(f)(x) = \int_0^x f(s)\,ds$ on $C([0,1], \mathbb{C})$ as a nontrivial weight-$0$ Rota–Baxter operator; and the proof that the inverse of any bijective weight-$0$ Rota–Baxter operator is a derivation, which vanishes identically on commutative $C^{\ast}$-algebras (via Gelfand duality and minimal unitization), hence no nontrivial commutative $C^{\ast}$-algebra admits an invertible weight-$0$ Rota–Baxter operator.
- **Section 2.2 (`Papers/arxiv_2109_07572/Symmetric.lean`)**: Symmetric Rota–Baxter operators $P(a^{\ast}) = P(a)^{\ast}$, symmetry of the Volterra operator, the bijection between symmetric Rota–Baxter operators of real weight on a commutative $C^{\ast}$-algebra $A$ and $\mathbb{R}$-linear Rota–Baxter operators on the self-adjoint part $A_{\mathrm{sa}}$ (`selfAdjoint A`), and the equivalence between bounded idempotent symmetric weight-$-1$ Rota–Baxter operators on $A$ and linear direct-sum decompositions $A = A_1 \oplus A_2$ (`IsCompl`) of closed $\ast$-subalgebras, illustrated on $\mathbb{C} \times \mathbb{C}$.
- **Section 3.1 (`Papers/arxiv_2109_07572/HilbertProjection.lean` & `Papers/arxiv_2109_07572/IrreducibleMatching.lean`)**: Left multiplication by a star projection $p \in B(\mathcal{H})$ as a weight-$-1$ Rota–Baxter operator; the matching relation $P(a)(f(h)) = f(P(a)(h)) + f(a(f(h))) + w f(a(h))$; $2 \times 2$ block-matrix characterizations (`matchesProjOn_iff_block`); restriction $\Phi$ and upper-triangular extension $\Psi$ between weight-$-1$ Rota–Baxter operators on $B(p\mathcal{H}) \times B(p^{\perp}\mathcal{H})$ and weight-$-1$ Rota–Baxter operators on $B(\mathcal{H})$ matching $p$, together with the $\mathbb{C}^2$ counterexample to $\Psi \circ \Phi = \mathrm{id}$ and the sharp equivalence characterizing the image of $\Psi$; block-diagonal reduction for symmetric matching operators on $\ast$-subalgebras; topological irreducibility of $\ast$-representations; and Example 3.12 connecting non-pure states to nontrivial symmetric matching projections via the GNS construction.
- **Section 3.2 (`Papers/arxiv_2109_07572/Representations.lean`)**: Rota–Baxter $\ast$-representations $\{\pi, \mathcal{H}, f\}$ for general (not necessarily unital) $C^{\ast}$-algebras and $\ast$-homomorphisms (plus unital specializations), Rota–Baxter $\ast$-homomorphism properties of block-diagonal embeddings and direct products, and the equivalence between factorwise Rota–Baxter $\ast$-representations $\{\pi_i, \mathcal{H}_i, \mathrm{id}_{\mathcal{H}_i}\}$ ($i = 1, 2$) and direct-sum Rota–Baxter $\ast$-representations $\{\pi, \mathcal{H}_1 \oplus_2 \mathcal{H}_2, p\}$.
- **Section 4 (`Papers/arxiv_2109_07572/Quasidiagonal.lean`)**: Block diagonal and quasidiagonal operators on Hilbert spaces characterized via symmetric and quasi-symmetric sequences of weight-$-1$ Rota–Baxter operators matching an increasing strong-operator-convergent sequence of finite-rank star projections on $C^{\ast}(d)$.

## Module Map

| Source Section (`arXiv:2109.07572v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2.1 (Defs. 2.1–2.2, Ex. 2.3, Prop. 2.4) | [`Basic.lean`](Papers/arxiv_2109_07572/Basic.lean) | `RotaBaxterCStarAlgebra`, `volterraOp`, `isRotaBaxterOperator_volterraOp`, `commCStarAlgebra_derivation_eq_zero`, `not_bijective_of_isRotaBaxterOperator_zero_comm` |
| Section 2.2 (Def. 2.5, Ex. 2.6, Prop. 2.7, Thm. 2.8) | [`Symmetric.lean`](Papers/arxiv_2109_07572/Symmetric.lean) | `IsSymmetricOp`, `SymmetricRotaBaxterOperator`, `isSymmetricOp_volterraOp`, `symmetricRotaBaxterEquivSelfAdjoint`, `isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum` |
| Section 3.1 (Ex. 3.1, Def. 3.2, Lem. 3.3, Cor. 3.4, Prop. 3.5, Thm. 3.6, Lem. 3.8, Cor. 3.9, Prop. 3.10, Cor. 3.11) | [`HilbertProjection.lean`](Papers/arxiv_2109_07572/HilbertProjection.lean) | `leftMulProjOp`, `MatchesOpOn`, `matchesProjOn_iff_block`, `matchingProjToProd`, `prodToMatchingProj`, `matchingProjRotaBaxterEquivProd`, `upperTriangularBlockOperator`, `subalgebra_le_blockDiag_of_isSymmetric_matchesProjOn`, `isTopologicallyIrreducible_iff_no_symmetric_matchingProj` |
| Section 3.1 (Thm. 3.6 sharpness, Ex. 3.12) | [`IrreducibleMatching.lean`](Papers/arxiv_2109_07572/IrreducibleMatching.lean) | `strictUpperExtensionOperator`, `prodToMatchingProj_matchingProjToProd_ne`, `gns_isPureState_iff_no_symmetric_matchingProj`, `exists_symmetric_matchingProj_of_not_pureState`, `halfSumStateProdComplex` |
| Section 3.2 (Def. 3.13, Lems. 3.14–3.15, Thm. 3.16) | [`Representations.lean`](Papers/arxiv_2109_07572/Representations.lean) | `IsRotaBaxterStarRep`, `RotaBaxterStarRep`, `isRotaBaxterStarRep_iff_pointwise`, `blockDiagEmbed_isRotaBaxterStarAlgHom`, `nonUnitalStarAlgHomProd_isRotaBaxterNonUnitalStarAlgHom`, `starAlgHomProd_isRotaBaxterStarAlgHom`, `rotaBaxterStarRep_prod_iff_exists_factors`, `rotaBaxterUnitalStarRep_prod_iff_exists_factors` |
| Section 4 (Defs. 4.1 & 4.3, Props. 4.2 & 4.4) | [`Quasidiagonal.lean`](Papers/arxiv_2109_07572/Quasidiagonal.lean) | `IsBlockDiagonal`, `isBlockDiagonal_iff_exists_symmetric_rotaBaxter`, `IsQuasidiagonal`, `IsQuasiSymmetricRotaBaxterSeq`, `isQuasidiagonal_iff_exists_quasiSymmetric_rotaBaxter` |

## Formalization Notes

### 1. Theorem 3.6 (Section 3.1): Right-Invertibility of Extension $\Psi$

- **Source location**: `main.tex` (`arXiv:2109.07572v1`, Section 3.1, Theorem 3.6).
- **Note**: Let $\mathcal{H}$ be a Hilbert space, $p \in B(\mathcal{H})$ a star projection, $\mathcal{H}_1 = p\mathcal{H}$, and $\mathcal{H}_2 = p^{\perp}\mathcal{H}$. Theorem 3.6 states that there is a bijective correspondence between weight-$-1$ Rota–Baxter operators $P'$ on $B(\mathcal{H}_1) \oplus B(\mathcal{H}_2)$ and weight-$-1$ Rota–Baxter operators $P$ on $B(\mathcal{H})$ matching $p$ on $B(\mathcal{H})$, given by the restriction map
  $$\Phi(P)(a_1, a_2) = (P(\mathrm{diag}(a_1, a_2))_{11},\; P(\mathrm{diag}(a_1, a_2))_{22})$$
  and the upper-triangular extension map
  $$\Psi(P')\begin{bmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{bmatrix} = \begin{bmatrix} P'(a_{11}, a_{22})_1 & a_{12} \\ 0 & P'(a_{11}, a_{22})_2 \end{bmatrix}.$$
  While $\Phi$ and $\Psi$ are well-defined and $\Phi \circ \Psi = \mathrm{id}$ holds unconditionally, $\Psi \circ \Phi = \mathrm{id}$ does not hold whenever $p \neq 0$ and $p \neq 1$: a weight-$-1$ Rota–Baxter operator $P$ on $B(\mathcal{H})$ matching $p$ can have nontrivial off-diagonal dependence in its $(1,1)$- or $(2,2)$-block (for example, $P(a)_{11} = a_{11} + c\, a_{21}$ for $c \neq 0$), which $\Phi$ forgets because $\Phi(P)$ evaluates $P$ only on block-diagonal operators $\mathrm{diag}(a_1, a_2)$.
- **Formalized counterexample**: In [`Papers/arxiv_2109_07572/IrreducibleMatching.lean`](Papers/arxiv_2109_07572/IrreducibleMatching.lean), on $\mathcal{H}_2 = \mathbb{C}^2$ with the rank-$1$ orthogonal projection $p = \mathrm{diag}(1, 0)$ (`rankOneProjH2`), the operator
  $$P\begin{bmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{bmatrix} = \begin{bmatrix} a_{11} + a_{21} & a_{12} \\ 0 & a_{22} \end{bmatrix}$$
  (`strictUpperExtensionOperator`) is proved to be a weight-$-1$ Rota–Baxter operator on $B(\mathbb{C}^2)$ matching $p$ on $B(\mathbb{C}^2)$, and `prodToMatchingProj_matchingProjToProd_ne` proves $\Psi(\Phi(P)) \neq P$.
- **Formalized statement**: In [`Papers/arxiv_2109_07572/HilbertProjection.lean`](Papers/arxiv_2109_07572/HilbertProjection.lean), `matchingProjToProd_prodToMatchingProj` proves $\Phi \circ \Psi = \mathrm{id}$ on all weight-$-1$ Rota–Baxter operators on $B(p\mathcal{H}) \times B(p^{\perp}\mathcal{H})$, and `matchingProjRotaBaxterEquivProd` establishes the exact bijection between weight-$-1$ Rota–Baxter operators on $B(p\mathcal{H}) \times B(p^{\perp}\mathcal{H})$ and weight-$-1$ Rota–Baxter operators $P$ on $B(\mathcal{H})$ matching $p$ that are invariant on off-diagonal blocks ($P(a_{12}) = a_{12}$ and $P(a_{21}) = 0$, equivalently $P(a) = P(a_{11} + a_{22}) + a_{12}$).

### 2. Proposition 2.4 (Section 2.1): Nontriviality Hypothesis

- **Source location**: `main.tex` (`arXiv:2109.07572v1`, Section 2.1, Proposition 2.4).
- **Note**: Proposition 2.4 asserts that a commutative $C^{\ast}$-algebra $A$ admits no invertible Rota–Baxter operator of weight $0$. On the zero algebra $A = \{0\}$, however, the zero operator $P = 0$ is trivially a bijective Rota–Baxter operator of weight $0$ (whose inverse $0$ is a derivation). The proof in the paper invokes the contradiction that an invertible derivation cannot vanish identically, implicitly assuming $A \neq \{0\}$.
- **Formalized statement**: In [`Papers/arxiv_2109_07572/Basic.lean`](Papers/arxiv_2109_07572/Basic.lean), `commCStarAlgebra_derivation_eq_zero` and `nonUnitalCommCStarAlgebra_derivation_eq_zero` show unconditionally that every $\mathbb{C}$-linear derivation on a commutative $C^{\ast}$-algebra vanishes, while `not_bijective_of_isRotaBaxterOperator_zero_comm` and `not_bijective_of_isRotaBaxterOperator_zero_unitalComm` explicitly require `[Nontrivial A]`.

### 3. Theorem 3.16 (Section 3.2): Non-Unital Generality and Canonical Extension $P'$

- **Source location**: `main.tex` (`arXiv:2109.07572v1`, Section 3.2, Theorem 3.16).
- **Note**: Theorem 3.16 states $\mathcal{A}_i$ is a $C^{\ast}$-subalgebra of $B(\mathcal{H}_i)$ and refers to $P'$ as "the unique" Rota–Baxter operator of weight $-1$ on $B(\mathcal{H})$ corresponding to $P'_1 \oplus P'_2$ via Theorem 3.6. As noted in Note 1 above, the upper-triangular extension $\Psi(P'_1 \times P'_2)$ is a right inverse to $\Phi$ rather than the unique operator matching $p$ with restriction $P'_1 \times P'_2$.
- **Formalized statement**: In [`Papers/arxiv_2109_07572/Representations.lean`](Papers/arxiv_2109_07572/Representations.lean), `rotaBaxterStarRep_prod_iff_exists_factors` states the equivalence for arbitrary (not necessarily unital) $C^{\ast}$-algebras $A_1, A_2$ and $\ast$-representations (subsuming all $C^{\ast}$-subalgebras of $B(\mathcal{H}_i)$), using the canonical upper-triangular extension `prodL2MatchingOpLinear H₁ H₂ P'₁.toLinearMap P'₂.toLinearMap`, together with the unital specialization `rotaBaxterUnitalStarRep_prod_iff_exists_factors`.

## Source & Attribution

- **Title**: *Rota-Baxter $C^{\ast}$-algebras*
- **Author(s)**: Zhonghua Li, Shukun Wang
- **Copyright**: Copyright © 2021 Zhonghua Li, Shukun Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.07572 (`arXiv:2109.07572v1`); arXiv math.OA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
