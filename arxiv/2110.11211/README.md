# Formalization of `arxiv-2110.11211`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Michael Griebel, Marc Alexander Schweitzer, and Lukas Troska, *"A dimension-oblivious domain
> decomposition method based on space-filling curves"*, SIAM Journal on Scientific Computing 45(3),
> 2023 (`arXiv:2110.11211v3`, DOI: https://doi.org/10.1137/21m1454481).

All definitions, lemmas, propositions, and theorems in Sections 2–4 of `arXiv:2110.11211v3` are
proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0`
`sorry`s, `0` megatheorems, and `0` assumed open-conjecture hypotheses.

## Formalization Notes

Source: M. Griebel, M. A. Schweitzer, and L. Troska, *"A dimension-oblivious domain decomposition
method based on space-filling curves"*, SIAM J. Sci. Comput. 45(3), 2023 (`arXiv:2110.11211v3`,
the source archive).

All core definitions, lemmas, and theorems in Sections 2–4 of `arXiv:2110.11211v3` hold without
extra repair hypotheses. Two arithmetic slips in numerical evaluations in `intro.tex` and
`experiments.tex` are recorded below alongside their exact general identities and compiling Lean 4
counterexamples under standard Lean axioms.

---

### Note 1 — Table 1 (`d = 6`, `L = 20`) Total Subdomain Count (`arXiv:2110.11211v3`)

1. **Exact source location**: `intro.tex` (`arXiv:2110.11211v3`),
   lines 50–66 (``, specifically line 64, column `d = 6` at `L = 20` from lines 53 and
   55).
2. **Mathematical explanation and counterexample**: Line 50 gives the total number of subdomain
   problems across all combination-technique subproblems at level $L$ in dimension $d$ as
   $$\frac{\hat{P}}{(d - 1)!} \sum_{k=0}^{d-1} \left(2^{d - 1 - k} \prod_{i=1}^{d-1} (L + d - 1 - k - i)\right) = \hat{P} \sum_{i=0}^{d-1} \binom{L + d - 2 - i}{d - 1} 2^{d - 1 - i}.$$
   For $L = 20$, Table 1 (``, line 64) prints $1 \cdot \hat{P}$, $59 \cdot \hat{P}$,
   $1{,}391 \cdot \hat{P}$, $20{,}889 \cdot \hat{P}$, and $237{,}706 \cdot \hat{P}$ for
   $d = 1, 2, 3, 4, 5$, and prints $1{,}754{,}744 \cdot \hat{P}$ for $d = 6$. Evaluating the
   formula at $d = 6, L = 20$ gives
   $$(32 \cdot 42504 + 16 \cdot 33649 + 8 \cdot 26334 + 4 \cdot 20349 + 2 \cdot 15504 + 1 \cdot 11628)\hat{P} = 2{,}233{,}216 \cdot \hat{P} \neq 1{,}754{,}744 \cdot \hat{P}$$
   for every $\hat{P} \ge 1$ (including $\hat{P} = 2^{10}$ on line 53). The value
   $1{,}754{,}744 \cdot \hat{P}$ corresponds to the evaluation at $d = 6, L = 19$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2110_11211.totalSubdomains_six_twenty_ne_table_claim` (together with
   `Papers.arxiv_2110_11211.totalSubdomains_six_nineteen`) in
   `Papers/arxiv_2110_11211/CombinationMethod.lean`.
4. **Exact general theorem alongside numerical evaluations**:
   `Papers.arxiv_2110_11211.totalSubdomains_cast_rat_eq_falling_factorial`,
   `Papers.arxiv_2110_11211.totalSubdomains_eq_sum_choose`, and
   `Papers.arxiv_2110_11211.totalSubdomains_twenty_values` in
   `Papers/arxiv_2110_11211/CombinationMethod.lean`.

---

### Note 2 — Section 4.3 Layer-`0` Processor Exponent under `P̂ = 2^{L - 8}` (`arXiv:2110.11211v3`)

1. **Exact source location**: `experiments.tex`
   (`arXiv:2110.11211v3`), line 250 (``, referencing
   `\eqref{Pchoice}` and $\hat{P} = 2^{L - 8}$ from line 238).
2. **Mathematical explanation and counterexample**: With $\hat{P} = 2^{L - 8}$ (line 238) and
   $P = \hat{P} \cdot 2^{d - 1 - i} = 2^{L - 8 + d - 1 - i}$ (line 238, `\eqref{Pchoice}`), the
   number of processors per subproblem on the first combination layer ($i = 0$) for $d \ge 1$ and
   $L \ge 8$ is $P = 2^{L + d - 9}$. Line 250 writes `"P = 2^{L + d - 1}, i.e. where L + d yields
   the same value"`, omitting the $-8$ exponent offset from $\hat{P} = 2^{L - 8}$. For example, at
   $d = 2, L = 15$ ($L_{\max, 2} = 17 - 2 = 15$), $\hat{P} = 2^7 = 128$ and
   $P = 128 \cdot 2^1 = 256 \neq 2^{16} = 65{,}536$. The qualitative observation that layer-$0$
   processor counts depend only on $L + d$ holds unchanged since
   $2^{L_1 + d_1 - 9} = 2^{L_2 + d_2 - 9} \iff L_1 + d_1 = L_2 + d_2$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2110_11211.layerProcessors_zero_ne_claim` and
   `Papers.arxiv_2110_11211.layerProcessors_zero_ne_unshifted` in
   `Papers/arxiv_2110_11211/ScalingBenchmarks.lean`.
4. **Exact general theorem**:
   `Papers.arxiv_2110_11211.layerProcessors_zero_eq` and
   `Papers.arxiv_2110_11211.layerProcessors_zero_eq_iff` in
   `Papers/arxiv_2110_11211/ScalingBenchmarks.lean`.

## Source & Attribution

- **Title**: *A Dimension-Oblivious Domain Decomposition Method Based on Space-Filling Curves*
- **Author(s)**: Michael Griebel, Marc A. Schweitzer, Lukas Troska
- **Copyright**: Copyright © 2023 Michael Griebel, Marc A. Schweitzer, Lukas Troska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11211 (`arXiv:2110.11211v3`); DOI: https://doi.org/10.1137/21m1454481; SIAM Journal on Scientific Computing 45(3), 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Architecture

### Reusable Shared Foundations (`PaperLib/`)

1. **Multidimensional Discrete and Continuous Hilbert Space-Filling Curves**
   (`PaperLib.Analysis.HilbertCurve.GrayCode`, `PaperLib.Analysis.HilbertCurve.Discrete`,
   `PaperLib.Analysis.HilbertCurve.Continuous`):
   - Binary-reflected Gray codes `Nat.grayCode` / `Nat.grayCodeEquiv` and Hamilton–Butz hypercube
     orientation frames `Nat.hilbertOrientEquiv` with unit Hamming steps and inter-subcube face
     gluing.
   - Level-$n$ discrete $d$-dimensional Hilbert curves `HilbertCurve.hilbertDiscrete` /
     `HilbertCurve.hilbertDiscreteEquiv`, dyadic subcube nesting, and $\ell^1$-lattice Hamiltonian
     adjacency.
   - Continuous $d$-dimensional Hilbert curve `HilbertCurve.hilbertCurve` on
     `EuclideanSpace ℝ (Fin d)`, uniform Cauchy convergence, space-filling surjectivity onto
     $[0, 1]^d$, Zumbusch's $1/d$-Hölder locality bound with constant $2\sqrt{d + 3}$, pigeonhole
     optimality of exponent $1/d$, and nowhere differentiability on $[0, 1]$ for $d \ge 2$.
2. **Anisotropic Multidimensional Finite-Difference Dirichlet Laplacians**
   (`PaperLib.NumericalAnalysis.FiniteDifference.MultidimLaplacian`):
   - Anisotropic $d$-dimensional finite-difference Dirichlet Laplacian
     `Matrix.multidimDirichletLaplacian`, tensor-product DST-I orthogonal involution
     `Matrix.multidimDstOne`, closed-form eigenvalues `Matrix.multidimDirichletEig`, positive
     definiteness, reaction-shift conditioning monotonicity, and anisotropic $(m_0, 1, \dots, 1)$
     single-point tail reduction.
3. **Weighted, Deflated, and Balanced Two-Level Schwarz Preconditioners**
   (`PaperLib.NumericalAnalysis.LinearAlgebra.BalancedSchwarz`):
   - Weighted one-level additive Schwarz operators `Matrix.weightedAdditiveSchwarzPrecondInv`,
     algebraic partitions of unity `Matrix.IsAlgebraicPartitionOfUnity`, and Nicolaides coarse
     restrictions `Matrix.nicolaidesCoarseRestriction`.
   - Coarse Galerkin inverse `Matrix.galerkinCoarseInv`, oblique deflation projector
     `Matrix.coarseDeflationProj`, additive, deflated, and Mandel balanced two-level Schwarz
     operators (`Matrix.twoLevelAdditiveSchwarzInv`, `Matrix.twoLevelDeflatedSchwarzInv`,
     `Matrix.balancedSchwarzPrecondInv`), $A$-orthogonal coarse/fine splitting, fine-scaling
     Rayleigh-ratio invariance, optimal minimax Richardson damping `Matrix.optimalRichardsonDamping`,
     and Jacobi diagonal congruence pre-scaling `Matrix.diagPreScale`.

### Paper Modules (`Papers/arxiv_2110_11211/`, `namespace Papers.arxiv_2110_11211`)

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `CombinationMethod.lean` | `intro.tex` §2 (`\eqref{eq:combi}`, `\eqref{DOFct}`, `\eqref{Pchoice}`, Table 1 ``), `method.tex` `\eqref{dof}`, `experiments.tex` §4.3 | Anisotropic combination layers, stars-and-bars subproblem counts, inclusion–exclusion exactness on hierarchical surpluses, boundary & interior DOF layer bounds, $(d, i)$-independent load $2^L / \hat{P}$ and per-core load ratio bounds, $256$-core level cap $L \le 17 - d$, falling-factorial total subdomain polynomial, and Table 1 evaluations + $d = 6$ comparison. |
| `SFCPartition.lean` | `method.tex` §3.3 (`\eqref{dof}`, `\eqref{sloc}`, `\eqref{restr}`, ``) | Anisotropic interior grid carrier `AnisoInteriorGrid`, discrete Hilbert comparison `hilbertGridLt` & sorted bijection `hilbertGridEquiv`, balanced 1D blocks `balancedBlock`, disjoint subdomains `sfcDisjointSubdomain`, and $q$-per-subdomain algebraic coarse restriction `sfcCoarseRestriction` with row orthogonality and constant reproduction. |
| `SFCOverlap.lean` | `method.tex` §§3.3–3.4 (`\eqref{enlarge}`, ``, ``) | Cyclic processor shifts `sfcCyclicShift`, fractional boundary slices, enlarged overlapping subdomains `sfcOverlapSubdomain` (at general $\gamma$ and $\gamma \in \{0, 1/2, 1, 2\}$), uniform $n + 1$ overlap multiplicity at $\gamma = n / 2$ ($n \le P - 1$) for every SFC bijection, fault-tolerant covering under $\le n$ processor failures, and $\gamma = 1/4$ non-uniformity witness. |
| `PreconditionerWeights.lean` | `method.tex` §§3.1, 3.3–3.4 (`\eqref{AS2a}`, `\eqref{AS2}`, `\eqref{csm}`, `\eqref{pum}`, `\eqref{Di}`, `\eqref{omegai}`, ``) | Subdomain restrictions & local/coarse Galerkin subproblems, $q = 1$ Nicolaides coarse bridge, partition-of-unity multiplicity weights $D_i$ and scalar weights $\omega_i$, Lemma 3.1 ($D_i = \omega_i I = \frac{1}{2\gamma + 1} I$ at $\gamma = n / 2$), and loss of partition of unity for $\omega_i$ at $\gamma = 1/4$. |
| `TwoLevelSchwarz.lean` | `method.tex` §§3.1, 3.3–3.4 (`\eqref{bala}`, `\eqref{w1levprec}`, `\eqref{addSW}`, `\eqref{balSW}`, ``), `experiments.tex` §4.1 | Unweighted, $D_i$-weighted, and $\omega_i$-weighted one- and two-level additive, deflated, and balanced SFC Schwarz operators, parallel Bank–Holst action formulas, symmetry & positive definiteness, constant unit-eigenvalue reproduction, half-integer fine-level rescaling & balanced Rayleigh condition-ratio equivalence across weightings, and $\gamma = 1/4$ non-symmetry counterexample. |
| `ConvergenceTheory.lean` | `method.tex` §§3.2–3.3 (`\eqref{redrate}`, ``), `experiments.tex` §4.1 | Symmetrized preconditioned operator $A^{1/2} M A^{1/2}$, damped Richardson contraction & optimal minimax damping $\xi^* = 2/(\lambda_{\min} + \lambda_{\max})$, Preconditioned Conjugate Gradient (`Matrix.pcgIterate`) sharp and standard Chebyshev contraction in `A.energyNorm`, Hilbert $1/d$-Hölder partition locality & exponent optimality, and end-to-end anisotropic model-problem convergence with a 2D joint witness. |
| `ModelProblem.lean` | `method.tex` §3.3 (`\eqref{dof}`), `experiments.tex` §§4.1–4.2 | Anisotropic FD Dirichlet stiffness matrix `modelStiffnessMatrix` & DST-I diagonalization, diagonal pre-scaling `preScaledModelMatrix` with energy-norm equivalence, unit-energy normalization, and extreme anisotropic $(L_0, 1, \dots, 1)$ reaction-shift reduction $-\partial_{x_1}^2 + 8(D - 1)I$ with strict conditioning improvement. |
| `ScalingBenchmarks.lean` | `experiments.tex` §§4.1–4.3 (`\eqref{eqn:poisson:dim}`) | Weak and strong scaling coarse-to-fine DOF ratios, isotropic multi-dimensional weak-scaling discretization identity, layer-$0$ processor invariance under $\hat{P} = 2^{L - 8}$ (+ exponent-shift comparison), smooth manufactured Poisson solution $u(x) = \lVert x \rVert_2 \prod_i \sin(\pi x_i)$, and concrete 2D benchmark witness. |

## Verification

- **Axioms**: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); `0` `sorry`s,
  `0` megatheorems, `0` assumed open-conjecture hypotheses.
- **Formalization notes**: see `## Formalization Notes`.
