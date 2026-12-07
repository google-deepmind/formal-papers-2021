# Absolute Compatibility and Poincaré Sphere

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Anil Kumar Karn, *"Absolute compatibility and poincaré sphere"* (`arXiv:2110.13108v1`).

## Source & Attribution

- **Title**: *Absolute compatibility and poincaré sphere*
- **Author(s)**: Anil Kumar Karn
- **Copyright**: Copyright © 2021 Anil Kumar Karn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13108 (`arXiv:2110.13108v1`, 25 October 2021); arXiv math.OA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, corollaries, and geometric realizations in Sections 1–4 of `arXiv:2110.13108v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One introductory remark in Section 1 (`main.tex:79`) concerning unitary polar factors of general strict elements holds for abelian (and projection-finite) von Neumann algebras—the setting used throughout Sections 2–3—while on general infinite von Neumann algebras a strict element admits an isometric polar factor ($u^* u = 1$) that need not be surjective; see [Formalization Notes](#formalization-notes) below for the exact statement and counterexample on $\mathcal{B}(\ell^2(\mathbb{N}))$.

## Module Overview

| Module | Source Section (`main.tex`) | Contents |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2110_13108/Basic.lean) | Section 1 (lines 66–88, 95) | Algebraic orthogonality (`IsOrthogonalPair`), Jordan product (`jordanProd`), absolute compatibility (`IsAbsolutelyCompatible`), characterization of $ab = 0$, projection compatibility, and convex combinations of projections. |
| [`ProjectionLattice.lean`](Papers/arxiv_2110_13108/ProjectionLattice.lean) | Sections 1–2 (lines 71–76, 134) | Abelian generation criteria (`isAbelian_adjoin_of_pairwise_commute`) and von Neumann projection-lattice operations $s(a)$, $n(a)$, and $r(a)$. |
| [`StrictElements.lean`](Papers/arxiv_2110_13108/StrictElements.lean) | Section 1 (lines 77–79, 87, 95, 131) | Strict elements (`IsStrict`), kernel characterizations, isometric and abelian-unitary polar factorizations, counterexample on $\mathcal{B}(\ell^2(\mathbb{N}))$, non-strictness when $p \wedge q \ne 0$, halving projections (`IsHalvingProjection`), and corner von Neumann algebras $p\mathcal{M}p$. |
| [`MatrixTwo.lean`](Papers/arxiv_2110_13108/MatrixTwo.lean) | Sections 1–3 infrastructure | $2 \times 2$ block operators (`mkMatrixTwo`) on $\ell^2_2(K)$, $M_2(\mathcal{M})$ (`matrixVNA`), center and generation criteria for $M_2(\mathcal{M})$, and $2 \times 2$ block Loewner positivity inequalities. |
| [`HalvingBlock.lean`](Papers/arxiv_2110_13108/HalvingBlock.lean) | Section 1, Theorem 1.1 (lines 90–101) | $2 \times 2$ block construction for commuting strict pairs (`isStrict_and_isAbsolutelyCompatible_mkMatrixTwo_sq`, Theorem 1.1) and spatial unitary equivalences induced by halving partial isometries. |
| [`Decomposition.lean`](Papers/arxiv_2110_13108/Decomposition.lean) | Section 1, Theorem 1.2 (lines 94–101) | Halving-projection block decomposition of strict absolutely compatible pairs (`exists_halving_decomposition_of_isAbsolutelyCompatible`, Theorem 1.2). |
| [`GeneratedAlgebra.lean`](Papers/arxiv_2110_13108/GeneratedAlgebra.lean) | Section 2, Theorem 2.1 (lines 127–151) | Unital $*$-isomorphism $W^*(a, b) \simeq_{\star a} M_2(\mathcal{M}_0)$ for an abelian von Neumann algebra $\mathcal{M}_0$ (`exists_abelian_matrixVNA_starAlgEquiv_adjoin`, Theorem 2.1). |
| [`StrictUnitaries.lean`](Papers/arxiv_2110_13108/StrictUnitaries.lean) | Section 2 (lines 153–164) | Strict unitaries (`IsStrictUnitary`), strict projections (`IsStrictProjection`), entrywise strictness Remark, and outer-product characterization (Proposition 2.3). |
| [`StrictProjections.lean`](Papers/arxiv_2110_13108/StrictProjections.lean) | Section 2 (lines 165–187) | Polar parametrizations of strict unitaries (Lemma 2.4) and strict projections (Corollary 2.5) and pivotal conjugation $U^* P_0 U$ (Lemma 2.6). |
| [`MainDecomposition.lean`](Papers/arxiv_2110_13108/MainDecomposition.lean) | Sections 1 & 3 (lines 105–121, 192–239) | Operator convex combinations of strict projections (Theorem 1.3) and strict-projection representation of strict absolutely compatible pairs (Theorem 1.4), both stated in Section 1 and proved in Section 3. |
| [`MainCorollary.lean`](Papers/arxiv_2110_13108/MainCorollary.lean) | Section 3 (lines 240–256) | Real strict-projection equivalence (Corollary 3.1) and unconditional infinite-dimensional non-abelian joint non-vacuity witness. |
| [`MatrixTwoStrict.lean`](Papers/arxiv_2110_13108/MatrixTwoStrict.lean) | Section 4 (lines 259–267) | Characterizations of strict elements in $\mathbb{C}$, strict unitaries and strict projections in $\mathbb{M}_2$, unitary conjugacy of rank-one projections to $P_0$, and Theorem 4.1. |
| [`BlochSphere.lean`](Papers/arxiv_2110_13108/BlochSphere.lean) | Section 4 (lines 268–277) | Real affine identification of rank-one projections $\mathcal{P}_2$ with the Poincaré sphere $\mathcal{B}_d$ and of $\mathcal{S}$ with $\mathcal{B}^o \setminus \{(\tfrac{1}{2}, 0, 0)\}$, center remark $\tfrac{1}{2}I_2$, and prolate-spheroid locus. |
| [`PivotalSphere.lean`](Papers/arxiv_2110_13108/PivotalSphere.lean) | Section 4 (lines 278–317, Figure 1) | Pivotal Poincaré spheres $P_\lambda$, Thales and chord geometry (Figure 1), internal tangency, coplanarity/parallelism, geometric properties (1)–(6), and bundled bijections. |

## Formalization Notes

### Section 1, Line 79 — Polar Factorization of General Strict Elements

- **Source location**: `main.tex` (`arXiv:2110.13108v1`, `main.tex:79`):
  > *"We say that $a$ is strict, if $\vert a \vert$ is strict in the above said sense. Note that in this case, we can find a unitary $u \in \mathcal{M}$ such that $a = u \vert a \vert$."*

- **Mathematical observation**: When $a \in \mathcal{M}$ is strict in a von Neumann algebra $\mathcal{M}$ (meaning $|a| \le 1$, $s(|a|) = 0$, and $n(|a|) = 0$), we have $\ker a = \ker |a| = \{0\}$, so the canonical polar factor $u \in \mathcal{M}$ satisfies $u^* u = 1$ (that is, $u$ is an isometry in $\mathcal{M}$) and $a = u |a|$. On abelian (or, more generally, projection-finite) von Neumann algebras—the setting in which polar unitaries are invoked in Section 2 (`Proposition 2.3`, `main.tex:161`, and `Lemma 2.4`, `main.tex:174`)—every isometry in $\mathcal{M}$ is automatically unitary ($u u^* = 1$). On general infinite von Neumann algebras, however, a strict element can have proper closed range, in which case no unitary $u \in \mathcal{M}$ can satisfy $a = u |a|$.

- **Lean counterexample & sharp statements (`Papers/arxiv_2110_13108/StrictElements.lean`)**:
  - **General isometric polar factorization**: `Papers.arxiv_2110_13108.IsStrict.exists_isometry_mul_abs` proves that for any strict element $a \in \mathcal{M}$ in an arbitrary von Neumann algebra $\mathcal{M}$, there exists an isometry $u \in \mathcal{M}$ ($u^* u = 1$) with $a = u |a|$.
  - **Abelian unitary polar factorization**: `Papers.arxiv_2110_13108.IsAbelian.exists_unitary_mul_abs_of_isStrict` proves that when $\mathcal{M}$ is abelian, there exists a unitary $u \in \mathrm{unitary}(\mathcal{M})$ with $a = u |a|$.
  - **Counterexample on $\mathcal{B}(\ell^2(\mathbb{N}))$**: `Papers.arxiv_2110_13108.not_forall_exists_unitary_mul_abs_of_isStrict` constructs $\mathcal{M} = \top \subseteq \mathcal{B}(\ell^2(\mathbb{N}))$ and $a = \tfrac{1}{2} S$, where $S$ is the unilateral right shift on $\ell^2(\mathbb{N})$. Here $|a| = \tfrac{1}{2} \cdot 1$ is strict in $\mathcal{M}$, whereas any $u \in \mathcal{B}(\ell^2(\mathbb{N}))$ satisfying $a = u |a|$ must equal $S$, which is non-surjective ($S S^* \ne 1$) and hence not unitary.
