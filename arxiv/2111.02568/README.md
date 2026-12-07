# Formalization of *Equilibria in Kuramoto Oscillator Networks: An Algebraic Approach* (`arxiv-2111.02568`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, examples, and proofs in:

> Tung T. Nguyen, Roberto C. Budzinski, Jacqueline Đoàn, Federico W. Pasini, Ján Mináč, and
> Lyle E. Muller, *Equilibria in Kuramoto oscillator networks: An algebraic approach*,
> `arXiv:2111.02568v2`.

## Formalization Notes

Source: Tung T. Nguyen, Roberto C. Budzinski, Jacqueline Đoàn, Federico W. Pasini, Ján Mináč, and
Lyle E. Muller, *Equilibria in Kuramoto oscillator networks: An algebraic approach*,
`arXiv:2111.02568v2` (`main_final.tex`).

### 1. Nonzero-Coupling Hypothesis ($\varepsilon \neq 0$) in the Sine-Sum Equilibrium Equivalence and Complete-Graph Classification

- **Source location** (`arXiv:2111.02568v2`, `main_final.tex`):
  - Section 2, lines 246–247:
    > "In the context of the original Kuramoto model Eq. (2.1) (note that we have set $\omega = 0$),
    > $\bm{\theta}_0 = (\theta_1, \theta_2, \ldots, \theta_N)$ is an equilibrium point if and only
    > if for all $1 \le i \le N$, $\sum_{j=1}^N a_{ij} \sin(\theta_j - \theta_i) = 0$."
  - Section 3.1, Proposition 5 (unlabeled proposition), lines 420–427:
    > "The point $\bm{\theta}_0 = (\theta_1, \ldots, \theta_N)$ is an equilibrium point of the KM
    > -- Eq. (2.1) -- if and only if $\bm{\theta}_0$ satisfies one of the following conditions:
    > (1) The $\theta_i$s differ by integer multiples of $\pi$.
    > (2) $\sum_{i=1}^N e^{\mathrm{i}\theta_i} = 0$."
- **Mathematical observation**:
  In Eq. (2.1) with $\omega = 0$, the vector field is
  $f_i(\bm{\theta}) = \varepsilon \sum_{j=1}^N a_{ij} \sin(\theta_j - \theta_i)$. When the coupling
  strength is $\varepsilon = 0$, $f(\bm{\theta}_0) = \bm{0}$ holds for every phase configuration
  $\bm{\theta}_0 \in \mathbb{R}^N$. On the $2$-vertex complete graph $K_2$ with
  $\bm{\theta}_0 = (0, \pi / 2)$ and $\varepsilon = 0$, $\bm{\theta}_0$ is an equilibrium point of
  Eq. (2.1), whereas the sine sum at node $1$ equals $\sin(\pi / 2 - 0) = 1 \neq 0$, the phase
  difference $\pi / 2$ is not an integer multiple of $\pi$, and
  $e^{\mathrm{i} \cdot 0} + e^{\mathrm{i}\pi / 2} = 1 + \mathrm{i} \neq 0$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2111_02568.erratum_kuramotoField_zero_coupling_counterexample` (`Defs.lean`)
  - `Papers.arxiv_2111_02568.erratum_completeGraph_classification_zero_coupling_counterexample`
    (`CirculantComplete.lean`)
- **Formalized statements**:
  - Sufficiency holds unconditionally for all $\varepsilon \in \mathbb{R}$:
    `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_of_sum_sin_eq_zero`,
    `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_completeGraph_of_forall_sub_eq_int_mul_pi`,
    and `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_completeGraph_of_sum_eq_zero`.
  - The $\varepsilon$-free sine-sum characterization on $K_N$ holds unconditionally:
    `Papers.arxiv_2111_02568.forall_sum_adjMatrix_completeGraph_sin_eq_zero_iff`
    (`CirculantComplete.lean`).
  - Full bidirectional equilibrium equivalences hold under `hε : ε ≠ 0`:
    `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_iff_of_ne_zero` (`Defs.lean`) and
    `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_completeGraph_iff_of_ne_zero`
    (`CirculantComplete.lean`).

### 2. Constant Term $c_0$ Written in Place of $d_0$ in Proposition 11(2)

- **Source location** (`arXiv:2111.02568v2`, `main_final.tex`,
  Section 6, Proposition 11, part 2, line 680):
  > "2. Similarly, $\bm{z}_j$ is an eigenvector associated with the eigenvalue
  > $\lambda_j^{\bm{D}} = c_0 + d_{k_2 - 1}\omega_{k_2}^j + d_{k_2 - 2}\omega_{k_2}^{2j} + \dots
  > + d_1\omega_{k_2}^{(k_2 - 1)j}$."
- **Mathematical observation**:
  For $\bm{A} = \begin{pmatrix} \bm{C} & [\alpha]_{k_1, k_2} \\ [\beta]_{k_2, k_1} & \bm{D}
  \end{pmatrix}$ and $\bm{z}_j = \bm{0}_{k_1} \ast \bm{v}_{j, k_2}$ ($1 \le j \le k_2 - 1$), the
  first $k_1$ coordinates of $\bm{A}\bm{z}_j$ vanish because $\sum_{m=0}^{k_2 - 1} \omega_{k_2}^{mj}
  = 0$, while the last $k_2$ coordinates equal $\bm{D}\bm{v}_{j, k_2}$. By the Circulant
  Diagonalization Theorem applied to $\bm{D} = \mathrm{circ}(d_0, \dots, d_{k_2 - 1})$, the
  constant term of $\lambda_j^{\bm{D}}$ is $d_0$ rather than $c_0$. Taking $k_1 = k_2 = 2$,
  $c = (1, 0)$ ($\bm{C} = I_2$), $d = (0, 0)$ ($\bm{D} = 0$), $\alpha = \beta = 0$, and $j = 1$,
  the printed expression in line 680 evaluates to $c_0 + d_1\omega_2^1 = 1$, whereas
  $\bm{A}\bm{z}_1 = \bm{0} \neq 1 \cdot \bm{z}_1$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2111_02568.erratum_circulantJoinMatrix_c0_typo_counterexample`
    (`Multilayer.lean`)
- **Formalized statements**:
  - `Papers.arxiv_2111_02568.circulantJoinMatrix_mulVec_append_zero_left` and
    `Papers.arxiv_2111_02568.hasEigenvector_circulantJoinMatrix_append_zero_left`
    (`Multilayer.lean`), proving that $\bm{z}_j$ is a nonzero eigenvector of $\bm{A}$ with
    eigenvalue `Matrix.circulantEigenvalue (fun r ↦ (d r : ℂ)) (omegaRoot k₂) j` (whose $r = 0$
    summand is $d_0$).

### 3. Additional Conventions and Design Notes

- **Principal-branch argument convention in Definitions 1 & 3 (`main_final.tex`, lines 223–228 and
  490–494)**:
  Because the single-valued principal branch `Complex.arg` takes values in $(-\pi, \pi]$ (sending
  $e^{-\mathrm{i}\pi} = -1$ to $+\pi$) and totalizes `Complex.arg 0 = 0`,
  `IsAnalyticalEquilibrium` and `IsPhaseLagAnalyticalEquilibrium` require trajectory coordinates
  $x_i(t)$ to remain nonzero and compare $\arg(x_i(t)) = \arg(e^{\mathrm{i}\theta_{0,i}})$ for
  arbitrary $\bm{\theta}_0 : V \to \mathbb{R}$ (accommodating twisted states in $[0, 2\pi)$ without
  domain narrowing), reducing verbatim to $\arg(x_i(t)) = \theta_{0,i}$ whenever
  $\theta_{0,i} \in (-\pi, \pi]$ (`isAnalyticalEquilibrium_iff_arg_eq_of_mem_Ioc`,
  `isPhaseLagAnalyticalEquilibrium_iff_arg_eq_of_mem_Ioc`). Moreover, in the complex phase ODE
  Eq. (2.2), it is the real part $\bm{\theta}_{\mathrm{re}}(t) = \bm{\theta}_0$ (rather than the
  full complex vector $\bm{\theta}(t) = \bm{\theta}_0 - \mathrm{i}\varepsilon\lambda t$) that
  remains constant, as proved in `hasDerivAt_analyticalKuramotoField_of_mulVec_phaseVec` and
  `hasDerivAt_phaseLagAnalyticalKuramotoField_of_mulVec_phaseVec`.
- **Domain of $\arg(\lambda)$ in Proposition 7 (`main_final.tex`, line 514)**:
  Proposition 7 (`isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec`) is formalized
  unconditionally for arbitrary $\mu \in \mathbb{C}$ (including $\mu = 0$) under the primary
  reality hypothesis $(\mu e^{-\mathrm{i}\phi}).\mathrm{im} = 0$. Because $\arg(0)$ is classically
  undefined, the bidirectional reformulation $-\phi + \arg(\mu) \in \pi\mathbb{Z}$ is stated under
  `hμ : μ ≠ 0` in `im_mul_exp_neg_I_mul_eq_zero_iff` (with reverse sufficiency holding for all
  $\mu \in \mathbb{C}$ in `im_mul_exp_neg_I_mul_eq_zero_of_exists_int_mul_pi`, and the `4`-cycle
  $\mu = 0$ mode documented in `zero_eigenvalue_phaseLag_arg_witness`).
- **Orthonormal basis synthesis and non-degenerate twisted planes in Section 7 (`main_final.tex`,
  line 746)**:
  For symmetric adjacency matrices, $A' = U D U^T$ is formalized with orthonormal columns
  `Uᵀ * U = 1` in `spectral_design_mul_diagonal_mul_transpose` and realized on every
  non-half-turn twisted mode `(2 * j : Fin n) ≠ 0` via `exists_orthogonal_matrix_twistedState`
  (with sharpness when remaining columns are not orthogonalized shown in
  `naive_unorthogonalized_vdvt_counterexample`), and the projector-based spectral modification
  `spectrallyModifiedMatrix` is proved for arbitrary real matrices whenever `(2 * j : Fin n) ≠ 0`
  (excluding the degenerate half-turn mode where $\sin(\bm{\theta}^{(j)}) \equiv 0$).

## Source & Attribution

- **Title**: *Equilibria in Kuramoto oscillator networks: An algebraic approach*
- **Author(s)**: Tung T. Nguyen, Roberto C. Budzinski, Jacqueline Đoàn, Federico W. Pasini, Ján Mináč, and Lyle E. Muller
- **Copyright**: Copyright © 2023 Tung T. Nguyen, Roberto C. Budzinski, Jacqueline Đoàn, Federico W. Pasini, Ján Mináč, and Lyle E. Muller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02568v2 (`arXiv:2111.02568v2`); DOI: https://doi.org/10.1137/21m1457321; *SIAM Journal on Applied Dynamical Systems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Namespace isolation**: All declarations in `Papers/arxiv_2111_02568/` reside inside `namespace Papers.arxiv_2111_02568` and are exported via [`Papers/arxiv_2111_02568.lean`](Papers/arxiv_2111_02568/).
- **Numerical simulation figures**: All mathematical statements, explicit finite-network examples, multilayer ring-join constructions, and spectral design procedures across Sections 2–7 are formalized under standard Lean axioms; floating-point Expokit/Euler integration plots (Appendix) are empirical illustrations rather than separate mathematical theorems.

## Shared Mathematical Carriers

- [`PaperLib/LinearAlgebra/Matrix/GroupCirculant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/GroupCirculant.lean): develops `Matrix.groupCirculant` over arbitrary multiplicative groups $G$ (not necessarily abelian), transpose and Hermitian inversion criteria, group-algebra convolution and the injective regular representation `Matrix.groupCirculantAlgHom : MonoidAlgebra R G →ₐ[R] Matrix G G R`, cyclic reindexing to `Matrix.rowCirculant` and `Matrix.circulant`, `1`-dimensional character eigenvectors (`Matrix.hasEigenvector_groupCirculant_units`), Lagrange's root-of-unity relation, and non-abelian $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ witnesses.
- Reuses `Mathlib.Analysis.Normed.Algebra.MatrixExponential`, `TauCeti.Analysis.Normed.Algebra.MatrixExponential`, `Mathlib.LinearAlgebra.Matrix.Circulant`, `Mathlib.Combinatorics.SimpleGraph.AdjMatrix`, `Mathlib.Analysis.InnerProductSpace.PiL2`, `PaperLib.LinearAlgebra.Diagonalizable.Circulant` (`Matrix.fourierMode`, `Matrix.circulantEigenvalue`), `PaperLib.Dynamics.Kuramoto.Network` (`Dynamics.kuramotoNetworkRHS`, `Dynamics.IsCoRotatingEquilibrium`), `PaperLib.Dynamics.PhaseReduction.PeriodicAverage` (`Dynamics.kuramotoMeanField`, `Dynamics.kuramotoOrderParam`), and `PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic` (`SimpleGraph.binomialRandomMeasure`).

## Module Overview (`Papers/arxiv_2111_02568/`)

| Module | Source sections | Main results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2111_02568/Defs.lean) | Section 2 | Matrix-exponential eigenvector action (`exp_mulVec_of_mulVec_eq_smul`, Lemma 1), autonomous equilibria (`IsEquilibriumPoint`, Def. 2), homogeneous and rotating-frame Kuramoto dynamics (`kuramotoField`, `hasDerivAt_kuramotoField_rotating_frame_iff`), complexified analytical Kuramoto ODE and closed-form trajectories (`analyticalKuramotoField`, `analyticalTrajectory`, `IsAnalyticalEquilibrium`, Def. 1), real-eigenvalue equilibrium theorems (`isAnalyticalEquilibrium_of_mulVec_phaseVec`, Prop. 1; `isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec`, Prop. 2), and uniform phase-shift invariance (Rem. 3) |
| [`CirculantComplete.lean`](Papers/arxiv_2111_02568/CirculantComplete.lean) | Sections 3 & 3.1 | Twisted states (`twistedState`), column-circulant eigenvalues via `Matrix.circulantEigenvalue` and symmetric eigenvalue reality, symmetric circulant twisted-state equilibria (Prop. 3), bridge to `Dynamics.kuramotoNetworkRHS` and `Dynamics.IsCoRotatingEquilibrium`, complete-graph $\lambda = -1$ unit-circle zero-sum equilibria (`isAnalyticalEquilibrium_completeGraph_of_sum_eq_zero`, Prop. 4), and exhaustive complete-graph equilibrium classification (`isEquilibriumPoint_kuramotoField_completeGraph_iff_of_ne_zero`, Prop. 5) |
| [`PhaseLag.lean`](Papers/arxiv_2111_02568/PhaseLag.lean) | Section 4 | Uniform, heterogeneous, and analytical phase-lag Kuramoto models (`phaseLagKuramotoField`, `heterogeneousPhaseLagKuramotoField`, `phaseLagAnalyticalKuramotoField`, `IsPhaseLagAnalyticalEquilibrium`, Def. 3), phase-lag eigenvector equilibrium theorems (`isPhaseLagAnalyticalEquilibrium_of_mulVec_phaseVec`, Prop. 6; `isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec`, Prop. 7; `isEquilibriumPoint_heterogeneousPhaseLagKuramotoField`, Prop. 8 & Rem. 4), and argument-reality equivalence (`im_mul_exp_neg_I_mul_eq_zero_iff`) with the $4$-cycle $\mu = 0$ sharpness witness |
| [`GeneralizedCirculant.lean`](Papers/arxiv_2111_02568/GeneralizedCirculant.lean) | Section 4 Ex. 1 & Section 5 | Non-symmetric $4 \times 4$ phase-lag circulant network (`example1Matrix`, `example1Phases`, Ex. 1), cyclic recovery of `Matrix.circulant` and `Matrix.rowCirculant` (Def. 4 & Rem. 5), `1`-dimensional character eigenvectors (`hasEigenvector_groupCirculant_char`, Prop. 9), $(2\pi / \lvert G \rvert)\mathbb{Z}$ argument quantization (`exists_int_arg_char_eq_mul_two_pi_div_card`), unconditional phase-lag equilibria on real $G$-circulant networks (`isEquilibriumPoint_phaseLagKuramotoField_groupCirculant`, `isPhaseLagAnalyticalEquilibrium_groupCirculant`, Prop. 10), and $S_3$ / $\mathrm{Multiplicative}(\mathrm{Fin}\,4)$ witnesses |
| [`Multilayer.lean`](Papers/arxiv_2111_02568/Multilayer.lean) | Section 6 | Two-layer block-circulant join matrices (`circulantJoinMatrix`), padded twisted-state eigenvectors (`hasEigenvector_circulantJoinMatrix_append_zero_right`, `hasEigenvector_circulantJoinMatrix_append_zero_left`, Prop. 11), multilayer twisted-state equilibria (`multilayerTwistedState`, Prop. 12), $d$-layer joins (`dLayerCirculantMatrix`, `dLayerTwistedState`, Rem. 6), vanishing Kuramoto order parameter $R = 0$, and the asymmetric $10$-node ring-join witness |
| [`RandomNetworks.lean`](Papers/arxiv_2111_02568/RandomNetworks.lean) | Section 7 | Shared real-eigenvalue $\cos$/$\sin$ criterion (`map_ofReal_mulVec_phaseVec_eq_smul_iff`), orthonormal spectral synthesis `U * Matrix.diagonal d * Uᵀ` (`spectral_design_mul_diagonal_mul_transpose`, `exists_orthogonal_matrix_twistedState`), canonical twisted-plane projector modification (`twistedPlaneProj`, `spectrallyModifiedMatrix`), and Erdős–Rényi random-network design witnesses on `SimpleGraph.binomialRandomMeasure` |

See `## Formalization Notes` for statement discrepancies, compiling counterexamples, and formalization notes.
