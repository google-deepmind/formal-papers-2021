# Dilation of stochastic matrices by coarse graining

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical statement discrepancies identified while formalizing Heinz-Jürgen Schmidt, *"Dilation of stochastic matrices by coarse graining"* (`arXiv:2106.03513v1`, compiled source `DSM_6.tex`, lines 1–1298). Each entry cites the exact compiled source location, states the mathematical discrepancy, exhibits a machine-checked Lean 4 counterexample on canonical mathematical objects, and gives the sharp amended statement proved in the formalization.

---

### 1. Strict Entropy Decrease Under Proper Coarse Graining (Proposition 1)

- **Source location**: `DSM_6.tex` (`arXiv:2106.03513v1`), Section 2.2, Proposition 1, Eq. (16) (lines 272–301).
- **Note**: Proposition 1 states that for any proper coarse graining $\mathcal{D} = \biguplus_{n \in \mathcal{N}} \mathcal{D}_n$ (where at least one block $\mathcal{D}_n$ has cardinality $\ge 2$), the strict entropy inequality
  $$H(X \boldsymbol{\pi}) < H(\boldsymbol{\pi})$$
  holds for *all* $\boldsymbol{\pi} \in \Delta(d)$. In Eq. (19) of the proof (lines 296–300), the inequality $\bigl(\sum_{\nu \in \mathcal{D}_n} \pi_\nu\bigr) \log \bigl(\sum_{\mu \in \mathcal{D}_n} \pi_\mu\bigr) \ge \sum_{\nu \in \mathcal{D}_n} \pi_\nu \log \pi_\nu$ is strict if and only if at least two distinct elements $\nu \neq \mu$ inside the same block $\mathcal{D}_n$ both carry strictly positive weight $\pi_\nu > 0$ and $\pi_\mu > 0$. Consequently, $H(X \boldsymbol{\pi}) = H(\boldsymbol{\pi})$ whenever the coarse-graining projection map is injective on the support $\{\nu \in \mathcal{D} \mid \pi_\nu > 0\}$—for instance at any Dirac vertex $\boldsymbol{\pi} = \mathbf{e}_\nu$, and even at distributions whose coarse-grained image $X \boldsymbol{\pi}$ lies in the open interior $\mathring{\Delta}(N)$ (such as $\boldsymbol{\pi} = (\tfrac{1}{2}, 0, \tfrac{1}{2})$ under $\{1,2\} \uplus \{3\}$).
- **Counterexample**: [`counterexample_prop_PS`](Papers/arxiv_2106_03513/UniformCoarseGraining.lean) constructs the proper coarse graining $\pi : \mathrm{Fin}\,3 \to \mathrm{Fin}\,2$ sending $0 \mapsto 0$, $1 \mapsto 0$, $2 \mapsto 1$ (so $\lvert \pi^{-1}(0) \rvert = 2 > 1$) and proves both:
  1. For $\mathbf{p} = \mathrm{single}\,0 \in \Delta(3)$, $H(X \mathbf{p}) = H(\mathbf{p}) = 0$, so $\neg (H(X \mathbf{p}) < H(\mathbf{p}))$.
  2. For $\mathbf{q} = \tfrac{1}{2}\,\mathrm{single}\,0 + \tfrac{1}{2}\,\mathrm{single}\,2 \in \Delta(3)$, the coarse-grained distribution $X \mathbf{q} = (\tfrac{1}{2}, \tfrac{1}{2})$ lies in $\mathring{\Delta}(2)$, yet $H(X \mathbf{q}) = H(\mathbf{q}) = \log 2$, so $\neg (H(X \mathbf{q}) < H(\mathbf{q}))$.
- **Amended statements**:
  - [`simplexEntropy_coarseProj_le`](Papers/arxiv_2106_03513/UniformCoarseGraining.lean): $H(X \mathbf{p}) \le H(\mathbf{p})$ for all $\mathbf{p} \in \Delta(\delta)$.
  - [`simplexEntropy_coarseProj_lt_iff`](Papers/arxiv_2106_03513/UniformCoarseGraining.lean): $H(X \mathbf{p}) < H(\mathbf{p})$ if and only if there exist $\nu \neq \mu$ in $\delta$ with $\pi(\nu) = \pi(\mu)$, $0 < p_\nu$, and $0 < p_\mu$.
  - [`simplexEntropy_coarseProj_lt_of_interior`](Papers/arxiv_2106_03513/UniformCoarseGraining.lean): $H(X \mathbf{p}) < H(\mathbf{p})$ for every $\mathbf{p} \in \mathring{\Delta}(\delta)$ when $\pi$ is a proper coarse graining.

---

### 2. Existence of Uniform Coarse-Graining Dilations (Theorem 1)

- **Source location**: `DSM_6.tex` (`arXiv:2106.03513v1`), Section 2.3, Theorem 1 (lines 411–454).
- **Note**: Theorem 1 states that *every* stochastic $N \times N$-matrix $T$ possessing a fixed point $\mathbf{p} \in \Delta(N)$ with rational components admits a dilation by uniform coarse graining. In the proof (line 416), the components $p_n$ are written as $p_n = d_n / d$ with $d_n \in \mathbb{N}$ and $d_n > 0$ for all $n \in \mathcal{N}$, and the uniform right inverse $Y_{\nu n} = \frac{1}{d_n}\chi^{(n)}_\nu$ requires dividing by $d_n$. When $\mathbf{p}$ lies on the boundary of $\Delta(N)$ so that $p_n = 0$ for some $n$, one cannot choose $d_n > 0$ (and if $\mathcal{D}_n = \emptyset$, the coarse-graining projection map $X : \Delta(d) \to \Delta(N)$ is not surjective and admits no right inverse $Y$ with $X Y = \mathbbm{1}$).
- **Counterexample**: [`counterexample_theorem_T1`](Papers/arxiv_2106_03513/UniformCoarseGraining.lean) exhibits the $2 \times 2$ left-stochastic matrix
  $$T = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$$
  and proves that $\mathbf{p} = (1, 0) \in \Delta(2)$ is a rational fixed point of $T$, yet $T$ admits no dilation by uniform coarse graining (`¬ IsUniformCoarseGrainingDilation T`), because any uniform coarse graining induces an interior rational fixed point $\mathbf{q}$ with $q_n = d_n / d > 0$, whereas the unique fixed point of $T$ is $(1, 0)$. (By contrast, [`exists_coarseGrainingDilation`](Papers/arxiv_2106_03513/ComparisonAndEntropy.lean) shows that $T$ still admits a general coarse-graining and environmental dilation.)
- **Formalized statement**: [`exists_uniformCoarseGrainingDilation_iff`](Papers/arxiv_2106_03513/UniformCoarseGraining.lean) proves that for any left-stochastic matrix $T$ on a nonempty finite type $\iota$, `IsUniformCoarseGrainingDilation T` holds if and only if $T$ possesses an *interior* rational fixed point $\mathbf{p} \in \mathring{\Delta}(\iota)$ with $\mathbf{p} \in \mathbb{Q}^\iota$.

---

### 3. Kraus Representation of a Stochastic Matrix via $\widetilde{A}_i \lvert n\rangle = \sqrt{T_{in}} \lvert i\rangle$ (Eq. (51))

- **Source location**: `DSM_6.tex` (`arXiv:2106.03513v1`), Section 3.2, Eqs. (51)–(54) (lines 600–614).
- **Note**: Given a left-stochastic $N \times N$-matrix $T$, Eq. (51) defines operators $\widetilde{A}_i : \mathcal{H} \to \mathcal{H}$ ($i \in \mathcal{N}$) by
  $$\widetilde{A}_i \lvert n\rangle := \sqrt{T_{in}} \lvert i\rangle \quad \text{for all } n, i \in \mathcal{N},$$
  and claims that $\widetilde{B} = L \widetilde{A} L$ is an operation realizing $T$ via Eq. (48). While $\sum_i \lvert \langle m \mid \widetilde{A}_i \mid n \rangle \rvert^2 = T_{mn}$ holds on computational basis states, the operator $\widetilde{A}_i^\ast \widetilde{A}_i = \sum_{n, m} \sqrt{T_{in} T_{im}} \lvert n\rangle\langle m\rvert$ has off-diagonal rank-one terms $\lvert n\rangle\langle m\rvert$ whenever row $i$ of $T$ has two strictly positive entries. Consequently, $\sum_i \widetilde{A}_i^\ast \widetilde{A}_i \neq \mathbbm{1}$ in general, and $\widetilde{A}$ violates even the trace-non-increasing condition $\mathrm{Tr}\,\widetilde{A}(\rho) \le 1$ (Eq. (38)) on coherent density operators $\rho$.
- **Counterexample**: [`counterexample_eq_T2B`](Papers/arxiv_2106_03513/QuantumOperationsAndDilation.lean) takes $N = 2$ and the uniform bi-stochastic matrix $T_{mn} = \tfrac{1}{2}$ for all $m, n \in \mathrm{Fin}\,2$. For the candidate operators `paperCandidateKrausOp T`, it proves:
  1. `¬ IsTracePreservingKraus (paperCandidateKrausOp T)`,
  2. For the pure coherent density operator $\rho = \lvert \psi\rangle\langle\psi\rvert$ with $\psi = \tfrac{1}{\sqrt{2}}(\lvert 0\rangle + \lvert 1\rangle)$, $\mathrm{Tr}\,\rho = 1$ and $\rho \ge 0$, yet $\mathrm{Re}\,\mathrm{Tr}(\widetilde{A}(\rho)) = 2 > 1$, so `¬ IsQuantumOperation (paperCandidateKrausOp T)`.
- **Amended construction and theorems**: Indexing Kraus operators by cyclic shifts $k \in \mathrm{Fin}\,N$ and setting
  $$\widetilde{A}_k \lvert n\rangle := \sqrt{T_{n + k, n}} \lvert n + k\rangle$$
  ([`cyclicShiftKrausOp`](Papers/arxiv_2106_03513/QuantumOperationsAndDilation.lean)) maps distinct computational basis states $\lvert n\rangle \neq \lvert m\rangle$ to orthogonal states $\lvert n + k\rangle \neq \lvert m + k\rangle$, eliminating all off-diagonal terms in $\widetilde{A}_k^\ast \widetilde{A}_k$. [`isTracePreservingKraus_cyclicShiftKrausOp`](Papers/arxiv_2106_03513/QuantumOperationsAndDilation.lean) proves $\sum_k \widetilde{A}_k^\ast \widetilde{A}_k = \mathbbm{1}$, and [`krausStochasticMatrix_cyclicShiftKrausOp`](Papers/arxiv_2106_03513/QuantumOperationsAndDilation.lean) proves $\sum_k \lvert \langle m \mid \widetilde{A}_k \mid n \rangle \rvert^2 = T_{mn}$.

---

### 4. Facial Property of the Fixed-Point Set $F(T) \subseteq D(T)$ (Section 4)

- **Source location**: `DSM_6.tex` (`arXiv:2106.03513v1`), Section 4, line 854.
- **Note**: Line 854 states unconditionally that for a stochastic matrix $T$, the convex set $F(T) := \{\mathbf{p} \in \Delta(N) \mid \mathbf{p} = T(\mathbf{p})\}$ of fixed points of $T$ is a face of the entropy-decreasing set $D(T) := \{\mathbf{p} \in \Delta(N) \mid H(T\mathbf{p}) \le H(\mathbf{p})\}$. However, when $T$ is a non-identity permutation matrix (or has zero diagonal entries allowing periodic orbits), $T$ preserves Shannon entropy on all of $\Delta(N)$ so $D(T) = \Delta(N)$, whereas $F(T)$ can be a strict interior subset of $\Delta(N)$ rather than an extreme face.
- **Counterexample**: [`counterexample_fixedPointsVec_face`](Papers/arxiv_2106_03513/ComparisonAndEntropy.lean) takes the $2 \times 2$ swap matrix
  $$T = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$$
  and proves that $T$ is bi-stochastic (hence left-stochastic), while `¬ IsExtreme ℝ (entropyDecreaseVec T) (fixedPointsVec T)`: the unique fixed point $\mathbf{p} = (\tfrac{1}{2}, \tfrac{1}{2}) \in F(T)$ is the midpoint of $\mathbf{x} = (1, 0)$ and $\mathbf{y} = (0, 1)$, both of which satisfy $H(T \mathbf{x}) = H(\mathbf{y}) = 0 = H(\mathbf{x})$ and thus belong to $D(T)$, yet $\mathbf{x}, \mathbf{y} \notin F(T)$.
- **Amended theorems**: Under the additional hypothesis that all diagonal entries of $T$ are strictly positive ($T_{ii} > 0$ for all $i \in \iota$), strict convexity of the relative-entropy summand $(u, v) \mapsto u \log(u / v)$ on diagonal pairs forces any nontrivial convex combination in $D(T)$ that lands in $F(T)$ to have both endpoints in $F(T)$. This is proved in vector form as [`isExtreme_fixedPointsVec_of_diag_pos`](Papers/arxiv_2106_03513/ComparisonAndEntropy.lean) and in simplex form as [`isExtreme_fixedPointsSimplex_of_diag_pos`](Papers/arxiv_2106_03513/ComparisonAndEntropy.lean) (and instantiated for the Maxwell's demon matrix in [`isExtreme_fixedPointsVec_maxwellDemon`](Papers/arxiv_2106_03513/Examples.lean)).

---

### 5. Sinkhorn Right-Scaling Entry $D^{(2)}_{11}$ for $2 \times 2$ Stochastic Matrices (Eq. (84))

- **Source location**: `DSM_6.tex` (`arXiv:2106.03513v1`), Section 5.1, Eq. (84) (line 901).
- **Note**: For $T = \begin{pmatrix} 1 - b & a \\ b & 1 - a \end{pmatrix}$ with $0 < a, b < 1$ and $D^{(1)} = \mathrm{diag}\!\left(\sqrt{\frac{1-a}{1-b}}, \sqrt{\frac{a}{b}}\right)$, Eq. (84) writes
  $$D^{(2)}_{11} = \sqrt{\frac{1-a}{1-b}}\,\frac{1}{\sqrt{(1-a)(1-b)}+\sqrt{ab}}.$$
  Because $(D^{(1)} T)_{11} = \sqrt{(1-a)(1-b)}$ and $(D^{(1)} T)_{21} = \sqrt{ab}$, multiplying on the right by $D^{(2)}_{11}$ introduces an extraneous factor $\sqrt{\frac{1-a}{1-b}}$ in the first column of $D^{(1)} T D^{(2)}$.
- **Counterexample**: [`counterexample_sinkhorn_D2_11`](Papers/arxiv_2106_03513/Examples.lean) evaluates `paperSinkhornRight a b` (Eq. (84)) at $a = \tfrac{1}{2}, b = \tfrac{1}{5}$ ($0 < a, b < 1$) and proves that while the target parameter in Eq. (87) is $p = \tfrac{1}{3}$ (so $1 - p = \tfrac{2}{3}$), the matrix $S = D^{(1)} T D^{(2)}$ satisfies
  $$S_{11} = \frac{\sqrt{10}}{6} \neq \frac{2}{3} \quad \text{and} \quad S_{11} + S_{21} = \frac{\sqrt{10}}{4} \neq 1,$$
  so $S$ fails to be bi-stochastic.
- **Amended definition and theorem**: Omitting the extraneous factor $\sqrt{\frac{1-a}{1-b}}$ gives
  $$D^{(2)}_{11} = \frac{1}{\sqrt{(1-a)(1-b)} + \sqrt{ab}}$$
  ([`sinkhornRight`](Papers/arxiv_2106_03513/Examples.lean)). [`sinkhorn_eq_target`](Papers/arxiv_2106_03513/Examples.lean) proves $D^{(1)} T D^{(2)} = \begin{pmatrix} 1 - p & p \\ p & 1 - p \end{pmatrix}$ for all $0 < a, b < 1$, and [`isBiStochastic_sinkhornTarget`](Papers/arxiv_2106_03513/Examples.lean) confirms that the resulting matrix is bi-stochastic.

## Source & Attribution

- **Title**: *Dilation of stochastic matrices by coarse graining*
- **Author(s)**: Heinz-Jürgen Schmidt
- **Copyright**: Copyright © 2021 Heinz-Jürgen Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03513 (`arXiv:2106.03513v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Heinz-Jürgen Schmidt, *"Dilation of stochastic matrices by coarse graining"* (`arXiv:2106.03513v1`, compiled source `DSM_6.tex`, lines 1–1298, together with figures `FIGGR.eps.png` and `FIGG4.eps.png`) in Lean 4 using standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all definitions, propositions, theorems, figures, and worked examples in `arXiv:2106.03513v1`:
1. Left-, right-, and bi-stochastic matrices, probability simplices $\Delta(N)$ and their open interiors $\mathring{\Delta}(N)$, affine simplex maps, fixed-point theorems, invariant-subspace decompositions, and Shannon entropy.
2. Uniform coarse graining via finite partitions $\mathcal{D} = \biguplus_{n \in \mathcal{N}} \mathcal{D}_n$, coarse-graining projections $X$, strict entropy decrease under support non-injectivity, uniform right inverses $Y$, and the characterization of stochastic matrices admitting a uniform coarse-graining dilation.
3. Finite-dimensional quantum operations (Kraus operator-sum representations), Lüders operations, Heisenberg dual operations and POVM effects, realization of stochastic matrices via rank-one basis projections, unitary Stinespring-type dilations via partial trace, and environmental, unistochastic, and direct standard dilations.
4. General dilations by coarse graining $T = X S Y$, subsumption of both uniform coarse-graining dilations and environmental dilations, bi-stochastic entropy monotonicity via the Birkhoff–von Neumann theorem, second-law entropy balance for environmental dilations, convexity of the entropy-decreasing set $D(T)$, and the extreme-face theorem for $F(T) \subseteq D(T)$.
5. Explicit $4 \times 4$ standard dilations and Sinkhorn diagonal scaling for general $2 \times 2$ stochastic matrices, and the four-state classical Maxwell's demon model with its $16 \times 16$ standard dilation and joint entropy balance.

Five mathematical statement discrepancies in `arXiv:2106.03513v1` were identified during formalization; each is disproved by a compiling Lean counterexample on canonical mathematical objects and paired with a sharp amended theorem in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source correspondence (`DSM_6.tex`, `arXiv:2106.03513v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2106_03513/Defs.lean) | Section 2.1, Eqs. (1)–(7); Section 2.2, Eq. (17) | `IsLeftStochastic`, `IsRightStochastic`, `IsBiStochastic`, `card_eq_of_isBiStochastic`, `interiorSimplex`, `unitSumHyperplane`, `leftStochasticEquivAffineMap`, `exists_fixedPoint_of_isLeftStochastic`, `existsUnique_fixedPoint_of_isIrreducible`, `exists_adaptedOrthonormalBasis`, `simplexEntropy`, `vecEntropy`, `simplexEntropy_concavity` |
| [UniformCoarseGraining.lean](Papers/arxiv_2106_03513/UniformCoarseGraining.lean) | Sections 2.2–2.3, Eqs. (8)–(36), Prop. 1, Fig. 1, Thm. 1 | `coarseChar`, `blockCard`, `IsProperCoarseGraining`, `coarseProjMatrix`, `coarseProjMap`, `simplexEntropy_coarseProj_le`, `simplexEntropy_coarseProj_lt_iff`, `simplexEntropy_coarseProj_lt_of_interior`, `counterexample_prop_PS`, `figGRMap`, `uniformSectionMatrix`, `uniformSectionMap`, `coarseGrainedMatrix`, `IsUniformCoarseGrainingDilation`, `exists_uniformCoarseGrainingDilation_iff`, `counterexample_theorem_T1` |
| [QuantumOperationsAndDilation.lean](Papers/arxiv_2106_03513/QuantumOperationsAndDilation.lean) | Section 3 (Sections 3.1–3.3), Eqs. (37)–(75), Defs. 1–2, Thm. 2 | `krausMap`, `IsQuantumOperation`, `IsTracePreservingKraus`, `ludersMap`, `dualKrausMap`, `krausEffects`, `basisProj`, `krausStochasticMatrix`, `paperCandidateKrausOp`, `counterexample_eq_T2B`, `cyclicShiftKrausOp`, `isTracePreservingKraus_cyclicShiftKrausOp`, `krausStochasticMatrix_cyclicShiftKrausOp`, `partialTraceSnd`, `exists_unitary_dilation_of_kraus`, `IsEnvDilation`, `IsStandardDilation`, `IsUnistochastic`, `exists_standardDilation_unistochastic`, `directStandardDilation`, `isStandardDilation_directStandardDilation` |
| [ComparisonAndEntropy.lean](Papers/arxiv_2106_03513/ComparisonAndEntropy.lean) | Section 4, Eqs. (76)–(79), Def. 3, Prop. 2 | `IsCoarseGrainingDilation`, `isCoarseGrainingDilation_of_uniform`, `isCoarseGrainingDilation_of_envDilation`, `exists_coarseGrainingDilation`, `exists_eq_sum_perm_of_isBiStochastic`, `simplexEntropy_le_apply_of_isBiStochastic`, `productSimplex`, `simplexEntropy_le_add_marginals`, `entropy_balance_of_isEnvDilation`, `entropyDecreaseVec`, `fixedPointsVec`, `entropyDecreaseSimplex`, `fixedPointsSimplex`, `convex_entropyDecreaseSimplex`, `isExtreme_fixedPointsVec_of_diag_pos`, `isExtreme_fixedPointsSimplex_of_diag_pos`, `counterexample_fixedPointsVec_face` |
| [Examples.lean](Papers/arxiv_2106_03513/Examples.lean) | Section 5 (Sections 5.1–5.2), Eqs. (80)–(91), Fig. 2 | `finTwoStochasticMatrix`, `finTwoStandardDilation`, `finTwoBlockMatrix`, `finTwoBlockMatrix_eq_reindex`, `sinkhornLeft`, `paperSinkhornRight`, `counterexample_sinkhorn_D2_11`, `sinkhornRight`, `sinkhornTarget`, `sinkhorn_eq_target`, `maxwellDemonMatrix`, `mem_fixedPointsVec_maxwellDemon_iff`, `isExtreme_fixedPointsVec_maxwellDemon`, `maxwell_vertices_geometry`, `tendsto_maxwellDemonMatrix_pow_mulVec`, `maxwell_object_entropy_chain`, `maxwellBlockMatrix`, `maxwellBlockMatrix_eq_reindex`, `simplexEntropy_maxwellJointOut`, `maxwell_entropy_balance` |

## Verification

To build and verify the complete formalization and all companion modules:

```bash
lake build
```
