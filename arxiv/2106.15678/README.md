# Data-Driven Operator Theoretic Methods for Phase Space Learning and Analysis (`arXiv:2106.15678v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Data-Driven Operator Theoretic Methods for Phase Space Learning and
Analysis* by Sai Pushpak Nandanoori, Subhrajit Sinha, and Enoch Yeung (`arXiv:2106.15678v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2106_15678`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing the compiled TeX source
(`JNLS_draft.tex`) of Sai Pushpak Nandanoori, Subhrajit Sinha, and Enoch Yeung, *Data-Driven
Operator Theoretic Methods for Phase Space Learning and Analysis* (`arXiv:2106.15678v1`). All
results and counterexamples below are proved under standard Lean axioms inside
`namespace Papers.arxiv_2106_15678`.

### 1. Assumption 3 / Eq. (5) (`Sections/global_phase_space.tex:26-45`)

- **Compiled statement**: Given an invariant subset $M_p \subseteq \mathcal{M}$ with compact
  closure and finite initial prediction error $\mathcal{E}_p(\Psi_p, n) < \infty$, Assumption 3
  states that $\lim_{n \to \infty} \mathcal{E}_p(\Psi_p, n) \le \varepsilon_p$ for a finite
  steady-state prediction-error bound $\varepsilon_p \ge 0$.
- **Note**: Compact closure of $M_p$ and continuity of $\Psi_p$ ensure that
  $\mathcal{E}_p(\Psi_p, k)$ is finite for each fixed $k \in \mathbb{N}$
  (`bddAbove_koopmanPredError_image`), but do not prevent $\mathcal{E}_p(\Psi_p, k)$ from diverging
  as $k \to \infty$ when the local Koopman approximation matrix $\mathcal{K}_p$ is not uniformly
  power-bounded ($\sup_{k \ge 0} \|\mathcal{K}_p^k\| < \infty$).
- **Counterexample**: `Papers.arxiv_2106_15678.assumption3_unbounded_dmd_counterexample`
  (`PhaseSpaceDiscovery.lean`) considers the compact positively $T$-invariant interval
  $M = [0, 1] \subset \mathbb{R}$ under the smooth polynomial map $T(x) = x(2 - x)$ and the
  single-snapshot DMD dictionary $\Psi = \mathrm{id}$ at $x_{pr} = [1/2]$, which produces the exact
  least-squares DMD matrix $\mathcal{K} = \mathrm{dmdOperator}\; x_{pr}\; (T \circ x_{pr}) = [3/2]$.
  Evaluating at the fixed point $x_1 = 1 \in M$ yields
  $\mathcal{E}_M(\mathrm{id}, k) \ge (3/2)^k - 1 \to +\infty$ as $k \to \infty$.
- **Formalized statement**: `Papers.arxiv_2106_15678.exists_koopmanPredError_steadyState_bound`
  (`PhaseSpaceDiscovery.lean`) proves that adding uniform operator-norm power-boundedness
  $\exists C \ge 0,\; \forall k \in \mathbb{N},\; \|\mathcal{K}^k\| \le C$ yields a finite
  steady-state bound $\varepsilon = R + C R$ dominating $\mathcal{E}_M(\Psi, k)$ for all $k$ and
  every limit $L$ of $\mathcal{E}_M(\Psi, k)$ as $k \to \infty$.

### 2. Proposition 7 (`Sections/global_phase_space.tex:148-156`)

- **Compiled statement**: Let $M_p \subset \mathcal{M}$ be the smallest invariant subspace of
  $\mathcal{M}$ with local Koopman operator $\mathcal{K}_p$, and let $M_q$ satisfy
  $M_p \subset M_q \subseteq \mathcal{M}$ with local Koopman operator $\mathcal{K}_q$. Proposition 7
  asserts that the geometric multiplicity $\|\cdot\|_\rho$ of the eigenvalue $\lambda = 1$ always
  satisfies $\|\mathcal{K}_q\|_\rho \ge \|\mathcal{K}_p\|_\rho$, so $\|\mathcal{K}_q\|_\rho -
  \|\mathcal{K}_p\|_\rho \ge 0$.
- **Discrepancy for uncoupled finite-dimensional least-squares operators**: In
  `Sections/DMD_methods.tex:138`, $\mathcal{K}$ denotes the finite-dimensional least-squares
  EDMD/DMD operator $\mathcal{K} = Y_{pr}^\dagger Y_{fw}$. When $\mathcal{K}_p$ and $\mathcal{K}_q$
  are computed independently via least squares on a fixed dictionary whose span is not
  Koopman-invariant on $M_q$, adding spatial snapshots from $M_q \setminus M_p$ can perturb the
  eigenvalue $\lambda = 1$ off $1$ and decrease its geometric multiplicity.
- **Counterexample**: `Papers.arxiv_2106_15678.prop_discovery_unconstrained_dmd_counterexample`
  (`PhaseSpaceDiscovery.lean`) considers the smooth polynomial system
  $T(x_1, x_2) = (x_1^3, x_2^3)$ on $\mathbb{R}^2$, the minimal nonempty compact positively
  $T$-invariant singleton $M_p = \{(1, 0)\}$, and the compact positively $T$-invariant square
  $M_q = [0, 1]^2 \supset M_p$ with the DMD identity dictionary $\Psi = \mathrm{id}$. On $M_p$,
  $\mathcal{K}_p = \mathrm{dmdOperator}\; x_{pr,p}\; (T \circ x_{pr,p})$ is exact
  (`IsKoopmanInvariantOn`) and has $\dim \ker(\mathcal{K}_p - I) = 1$, whereas on snapshots
  $\{(1, 0), (1/2, 0), (0, 1/2)\} \subset M_q$ one obtains
  $\mathcal{K}_q = \mathrm{diag}(17/20, 1/4)$ with $\dim \ker(\mathcal{K}_q - I) = 0 < 1$.
- **Amended theorems**: In `PhaseSpaceDiscovery.lean`, unit-eigenspace monotonicity is proved:
  1. unconditionally for the exact Koopman composition operator on positively $T$-invariant subsets
     $M_p \subseteq M_q$ via orbit-entry extension (`unitEigenspaceExtend`,
     `discreteKoopmanLinearMap_unitEigenspace_rank_le`,
     `discreteKoopmanLinearMap_unitEigenspace_finrank_le`), with strict $+1$ multiplicity increase
     whenever $M_q$ contains a nonempty positively $T$-invariant subset disjoint from $M_p$
     (`discreteKoopmanLinearMap_unitEigenspace_finrank_succ_le_of_disjoint_invariant`); and
  2. for finite-dimensional Koopman matrices $\mathcal{K}_p, \mathcal{K}_q$ intertwined by an
     injective linear observable-space embedding $\mathcal{K}_q \circ L = L \circ \mathcal{K}_p$
     (`matrix_eigenspace_finrank_le_of_intertwine`), including block-diagonal stitched updates.

### 3. Lemma 8 (`Sections/global_phase_space.tex:182-202`)

- **Compiled statement**: Given $v$ linearly independent Koopman eigenfunctions $\phi_1, \dots,
  \phi_v$ associated with eigenvalue $\mu$, Lemma 8 states that their supports
  $\mathrm{supp}(\phi_i)$ form at most $v$ distinct positively $T$-invariant subsets of $\mathcal{M}$.
- **Discrepancy at $\mu = 0$**: Positive invariance of $\mathrm{supp}(\phi) = \{x \mid \phi(x) \neq 0\}$
  requires $\phi(T(x)) = \mu \phi(x) \neq 0$ whenever $\phi(x) \neq 0$, which holds over any
  semiring without zero divisors when $\mu \neq 0$, but fails when $\mu = 0$: if $\mu = 0$, then
  $\phi(T(x)) = 0$ everywhere, so $T$ maps $\mathrm{supp}(\phi)$ into its complement.
- **Counterexample**: `Papers.arxiv_2106_15678.not_isPositivelyInvariant_support_zero_eigenvalue`
  (`PhaseSpaceDiscovery.lean`) exhibits the constant map $T(x) = 1$ on $\mathrm{Fin}\; 2$ and
  $\phi = [1, 0]$, which satisfies $U_T \phi = 0 \cdot \phi$ while $\mathrm{supp}(\phi) = \{0\}$
  is not positively $T$-invariant ($T(0) = 1 \notin \{0\}$).
- **Formalized statement**: `Papers.arxiv_2106_15678.isPositivelyInvariant_support_of_discreteKoopmanLinearMap_smul`,
  `Papers.arxiv_2106_15678.exists_finset_invariant_supports_card_le`, and
  `Papers.arxiv_2106_15678.linearIndependent_and_card_supports_eq_of_pairwise_disjoint`
  (`PhaseSpaceDiscovery.lean`) establish the invariant-support results under the necessary
  nonzero-eigenvalue guard $\mu \neq 0$.

### 4. Theorem 11 (`Sections/global_phase_space.tex:310-314`)

- **Compiled statement**: For a $G$-equivariant system $T$, an invariant set $\mathcal{M}_p$ with
  local Koopman matrix $\mathcal{K}_p \in \mathbb{R}^{n_p \times n_p}$ on dictionary $\Psi_p$,
  $g \in G$ with $g \cdot \mathcal{M}_p \subset \mathcal{M}_q$, and local Koopman matrix
  $\mathcal{K}_q$ on $\mathcal{M}_q$ with dictionary $\Psi_q = \Psi_p$, Theorem 11 states
  $\mathcal{K}_p = \gamma \mathcal{K}_q \gamma^{-1}$, where $g \mapsto \gamma \in \Gamma$ is an
  $n_p$-dimensional matrix representation of $G$ in $\mathbb{R}^{n_p}$.
- **Discrepancies**:
  1. *Omitted $\Gamma$-equivariance of the dictionary $\Psi_p$*: Theorem 11 assumes $\Psi_q = \Psi_p$
     without stating that $\Psi_p$ transforms equivariantly under $\Gamma$, namely
     $\Psi_p(g \cdot x) = \gamma \Psi_p(x)$ (which holds automatically for the DMD state dictionary
     $\Psi(x) = x$ under linear group actions, as noted in `Sections/Simulations.tex:113, 241`, and
     together with $\mathrm{span}(\Psi_p(\mathcal{M}_p)) = \mathbb{R}^{n_p}$ or unitary EDMD
     snapshot transformation makes the matrix identity unique). Without $\Gamma$-equivariance of
     $\Psi_p$, $\mathcal{K}_p$ and $\mathcal{K}_q$ need not even be similar matrices.
  2. *Conjugation order for non-involutive group elements*: Under $\Psi_p(g \cdot x) = \gamma
     \Psi_p(x)$, $g \cdot \mathcal{M}_p \subseteq \mathcal{M}_q$, and $\Psi_p(T(y)) = \mathcal{K}_q
     \Psi_p(y)$ on $\mathcal{M}_q$, equivariance gives
     $\gamma \Psi_p(T(x)) = \Psi_p(T(g \cdot x)) = \mathcal{K}_q \gamma \Psi_p(x)$ for $x \in
     \mathcal{M}_p$, hence $\mathcal{K}_p = \gamma^{-1} \mathcal{K}_q \gamma$ (equivalently
     $\mathcal{K}_q = \gamma \mathcal{K}_p \gamma^{-1}$). In Section 6
     (`Sections/Simulations.tex:122, 252`), the authors write $\mathcal{K}_{\mathrm{left}} =
     \gamma^{-1} \mathcal{K}_{\mathrm{right}} \gamma$ and use reflective involutions satisfying
     $\gamma^2 = I$, where $\gamma^{-1} = \gamma$; for group elements of order $\ge 3$,
     $\gamma^{-1} \mathcal{K}_q \gamma$ and $\gamma \mathcal{K}_q \gamma^{-1}$ differ in general.
- **Counterexamples**:
  1. `Papers.arxiv_2106_15678.theorem10_counterexample_nonEquivariant_dictionary`
     (`PhaseSpaceStitching.lean`): on the compact invariant square $[-1, 1]^2 \subset \mathbb{R}^2$
     under the coordinate-swap $\mathbb{Z}/2\mathbb{Z}$-equivariant map $T(x) = \frac{1}{2} x$,
     compact swap-related subsets $\mathcal{M}_p = [-1, 1] \times \{0\}$ and $\mathcal{M}_q = \{0\}
     \times [-1, 1]$ with smooth polynomial dictionary $\Psi(x_1, x_2) = x_1 + x_2^2$ admit unique
     exact local Koopman matrices $\mathcal{K}_p = [1/2]$ and $\mathcal{K}_q = [1/4]$, which satisfy
     $\mathcal{K}_p \neq \gamma \mathcal{K}_q \gamma^{-1}$ and $\mathcal{K}_p \neq \gamma^{-1}
     \mathcal{K}_q \gamma$ for every $\gamma \in \mathrm{GL}_1(\mathbb{R})$.
  2. `Papers.arxiv_2106_15678.theorem10_counterexample_conjugation_order`
     (`PhaseSpaceStitching.lean`): on the compact invariant manifold $S^2 \times [-1, 1]^3 \subset
     \mathbb{R}^6$ under the smooth polynomial $S_3$-equivariant map
     $T(z, x)_i = (z_i, \frac{1}{2} z_i^2 x_i)$ with order-$3$ cyclic permutation $g$, the linear
     dictionary $\Psi(z, x) = x$ is strictly $\Gamma$-equivariant and spans $\mathbb{R}^3$ on both
     $\mathcal{M}_p = \{(2/3, 1/3, 2/3)\} \times [-1, 1]^3$ and $\mathcal{M}_q = g \cdot
     \mathcal{M}_p$, and the unique local Koopman matrices satisfy
     $\mathcal{K}_p = \gamma^{-1} \mathcal{K}_q \gamma$ while $\mathcal{K}_p \neq \gamma
     \mathcal{K}_q \gamma^{-1}$.
- **Amended theorems**: `PhaseSpaceStitching.lean` proves local Koopman invariance of
  $\gamma^{-1} \mathcal{K}_q \gamma$ (`isKoopmanInvariantOn_inv_mul_conj_of_equivariant`), matrix
  uniqueness $\mathcal{K}_p = \gamma^{-1} \mathcal{K}_q \gamma$ under observable spanning
  (`eq_inv_mul_conj_of_equivariant`), the involution specialization $\gamma^2 = I \implies
  \mathcal{K}_p = \gamma \mathcal{K}_q \gamma^{-1}$ (`eq_mul_inv_conj_of_equivariant_involution`),
  and unitary/orthogonal snapshot-EDMD conjugation (`edmdSnapshotOperator_equivariant_conj`,
  `edmdSnapshotOperator_equivariant_conj_real`).

### 5. Subsection 6.1 / Eq. (8): Toggle-Switch Parameters and Symmetry (`Sections/Simulations.tex:30, 36, 110`)

- **Compiled statement**: In Subsection 6.1 (`Sections/Simulations.tex:30, 36`), the authors
  select $(\alpha_1, \alpha_2, \kappa_1, \kappa_2, \beta, \gamma) = (1, 1, 0.5, 0.5, 3.55, 3.53)$,
  state that the system admits two stable equilibria at $(2, 0.16)$ and $(0.16, 2)$, and treat
  $\{x_1 > x_2\}$ and $\{x_1 < x_2\}$ as reflectively symmetric across $x_1 = x_2$
  (`Sections/Simulations.tex:110`).
- **Discrepancies**:
  1. *Symmetry breaking when $\beta \neq \gamma$*: Coordinate-swap equivariance
     $T(x_2, x_1) = (T_2(x), T_1(x))$ across $x_1 = x_2$ requires $\alpha_1 = \alpha_2$,
     $\kappa_1 = \kappa_2$, and $\beta = \gamma$ (`toggleSwitchField_swap`). With
     $\beta = 3.55 \neq 3.53 = \gamma$, exact $\mathbb{Z}/2\mathbb{Z}$ swap equivariance fails.
  2. *Approximate vs. exact equilibria*: At $(1, 1, 0.5, 0.5, 3.55, 3.53)$, $(2, 0.16)$ is a
     numerical approximation rather than an exact zero of the vector field
     ($1 / (1 + 0.16^{3.55}) - 1 < 0$).
- **Verification**: `Papers.arxiv_2106_15678.toggleSwitchField_paper_params_not_symmetric`
  (`Examples.lean`) proves both that `toggleSwitchField 1 1 (1/2) (1/2) (355/100) (353/100)` does
  not commute with `toggleSwitchSwap` (witnessed at `(2, 0)`) and that
  `toggleSwitchField 1 1 (1/2) (1/2) (355/100) (353/100) ![2, 16/100] ≠ 0`.
- **Formalized analytical specialization**: In `Examples.lean`, exact $\mathbb{Z}/2\mathbb{Z}$ swap
  equivariance (`toggleSwitchField_swap`), existence and uniqueness of the positive symmetric
  equilibrium (`toggleSwitchField_existsUnique_symmetric_equilibrium`), and separatrix invariance
  (`toggleSwitchField_quadratic_separatrix_invariance`) are proved symbolically for general
  positive symmetric parameters, while exact rational bistable equilibria $(2, 1/2)$ and $(1/2, 2)$,
  Hurwitz Jacobians, and nonlinear local exponential decay (`toggleSwitchField_bistable_equilibria`,
  `toggleSwitchJacobian_hurwitz`, `toggleSwitchField_localExpDecay`) are proved for the symmetric
  Hill-2 specialization $(\alpha_1, \alpha_2, \kappa_1, \kappa_2, \beta, \gamma) =
  (5/2, 5/2, 1, 1, 2, 2)$.

## Source & Attribution

- **Title**: *Data-Driven Operator Theoretic Methods for Phase Space Learning and Analysis*
- **Author(s)**: Sai Pushpak Nandanoori, Subhrajit Sinha, Enoch Yeung
- **Copyright**: Copyright © 2021 Sai Pushpak Nandanoori, Subhrajit Sinha, Enoch Yeung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15678v1 (`arXiv:2106.15678v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, definition, algorithm, and analytical dynamical-systems case
study in the compiled preprint (`JNLS_draft.tex`, `arXiv:2106.15678v1`) is formalized under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero open-conjecture hypotheses.

- **Empirical simulation scope boundary**: Numerical experiments in Section 6 (`k`-means center
  selection on 81 sampled trajectories, 30-center Gaussian radial-basis approximations, and phase
  portrait / spectrum figures) are empirical illustrations rather than mathematical theorems. In
  `Examples.lean`, all three analytical nonlinear ODE/flow systems of Section 6 are proved
  symbolically, and in Subsection 6.3 (`tcPsi_edmdSnapshotOperator_sample_eq_koopmanMatrix`) the
  exact Moore–Penrose EDMD matrix is computed directly from trajectory snapshots; in Subsections 6.1
  and 6.2 (where the preprint omits $\Delta t$ and the trajectory snapshot grids),
  `toggleSwitchDmdRight`/`Left` and `heartSystemDmdRight`/`Left` record the 4-decimal empirical DMD
  matrices reported in `Simulations.tex:116, 122, 244, 252` and verify their exact reflective
  conjugation and `Matrix.blockDiagonal'` structure.
- **Statement discrepancies**: Five compiled claims require refined hypotheses or parameter
  clarifications—Assumption 3 (uniform power-boundedness of $\mathcal{K}$ for steady-state error
  boundedness), Proposition 7 (uncoupled least-squares DMD multiplicity monotonicity), Lemma 8
  (nonzero-eigenvalue guard $\mu \neq 0$ for invariant supports), Theorem 11
  ($\Gamma$-equivariance of $\Psi_p$ and conjugation order $\mathcal{K}_p = \gamma^{-1}
  \mathcal{K}_q \gamma$), and Subsection 6.1 (asymmetry of $(\beta, \gamma) = (3.55, 3.53)$ and
  non-exactness of $(2, 0.16)$, alongside the exact symmetric Hill-2 specialization
  $(5/2, 5/2, 1, 1, 2, 2)$). All amended theorems and compiling genuine-carrier counterexamples
  are proved in `PhaseSpaceDiscovery.lean`, `PhaseSpaceStitching.lean`, and `Examples.lean` and
  documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2106_15678.lean` — Top-level umbrella module exporting `Papers.arxiv_2106_15678`.
- `Papers/arxiv_2106_15678/Defs.lean` — Sections 2 and 3 + shared Section 4 definitions:
  - Positively invariant subsets (`IsPositivelyInvariant`, `isPositivelyInvariant_iff_mapsTo`) and
    power/positivity API for `Dynamics.Semigroup.discreteKoopmanLinearMap` and
    `ContinuousMap.compRightAlgHom` (`discreteKoopmanLinearMap_pow_apply`,
    `discreteKoopmanLinearMap_nonneg`).
  - Snapshot matrices, matrix Moore–Penrose pseudoinverses (`matrixMoorePenrose`), EDMD and DMD
    operators (`edmdOperator`, `edmdSnapshotOperator`, `dmdOperator`), Frobenius Pythagorean
    optimality (`edmdOperator_frobenius_pythagoras`, `edmdOperator_frobenius_sq_le`), and minimum
    Frobenius-norm optimality (`edmdOperator_norm_le_of_isMinimizer`).
  - Finite and infinite Koopman mode expansions (`IsKoopmanModeExpansion`,
    `IsKoopmanModeExpansion.iterate_eq_tsum`), equilibrium and periodic-orbit Koopman identities,
    and state-inclusive projection recovery (`stateProjection_koopman_pow_eq_iterate`).
  - Local multi-step Koopman prediction error (`koopmanPredError`, `koopmanPredErrorENNReal`),
    Koopman-invariant dictionaries (`IsKoopmanInvariantOn`), and stitched observables
    (`stitchedObservable`).
- `Papers/arxiv_2106_15678/PhaseSpaceDiscovery.lean` — Subsections 4.1 and 4.2:
  - Compact-closure finiteness and power-bounded steady-state bounds for `koopmanPredError`
    (`exists_koopmanPredError_steadyState_bound`), unbounded-DMD counterexample
    (`assumption3_unbounded_dmd_counterexample`, Assumption 3), and exact zero multi-step error
    under `IsKoopmanInvariantOn` (Assumption 4).
  - Spatial prediction-error monotonicity and update dichotomy (`koopmanPredError_le_of_isKoopmanInvariantOn`,
    `koopmanPredError_eq_zero_or_lt_of_isKoopmanInvariantOn`, Lemma 5).
  - Unit-eigenspace monotonicity and strict $+1$ discovery growth on positively invariant subsets
    (`unitEigenspaceExtend`, `discreteKoopmanLinearMap_unitEigenspace_rank_le`,
    `discreteKoopmanLinearMap_unitEigenspace_finrank_succ_le_of_disjoint_invariant`,
    `matrix_eigenspace_finrank_le_of_intertwine`), plus the uncoupled DMD counterexample
    (`prop_discovery_unconstrained_dmd_counterexample`, Proposition 7).
  - Ergodic simplicity and finite ergodic-partition eigenspace bounds on $L^2(\mu)$
    (`ergodic_koopman_eigenspace_finrank_le_one`, `ergodic_partition_eigenspace_finrank_le`,
    `unit_eigenspace_finrank_eq_of_ergodic_partition`) and linearly independent eigenvectors and
    nonzero-eigenvalue invariant-support bounds (`exists_linearIndependent_eigenvectors_of_am_eq_gm`,
    `isPositivelyInvariant_support_of_discreteKoopmanLinearMap_smul`,
    `exists_finset_invariant_supports_card_le`, Lemma 8).
- `Papers/arxiv_2106_15678/PhaseSpaceStitching.lean` — Subsections 4.3 and 4.4:
  - Global Koopman invariance and prediction-error bounds for `Matrix.blockDiagonal'` across
    pairwise disjoint invariant sets (`isKoopmanInvariantOn_stitched`,
    `koopmanPredErrorENNReal_stitched`, `koopmanPredError_stitched_le`), block-reindexing order
    independence (`blockDiagonal'_comp_equiv`), and characteristic-polynomial, eigenspace, and
    diagonalizability decompositions.
  - Equivariant local Koopman conjugation $\mathcal{K}_p = \gamma^{-1} \mathcal{K}_q \gamma$ for
    `MulAction.IsEquivariant` systems, involution specialization $\gamma^2 = I$, unitary/orthogonal
    EDMD conjugation, global symmetry stitching (`equivariantStitchedKoopman`, Algorithm 1), and
    the two Theorem 11 counterexamples.
- `Papers/arxiv_2106_15678/TopologicalConjugacy.lean` — Section 5:
  - Topological conjugacy `T₁ = h ∘ T₂ ∘ h⁻¹` (Definition 12), order isomorphism of positively
    invariant subsets, and attractor/fixed-point/periodic-point transport.
  - Observable pullback equivalences (`LinearEquiv.funCongrLeft`, `pullbackContinuousAlgEquiv`),
    exact basis matrix representation equality $\mathbb{U}_\Psi = \mathbb{U}_\Theta$
    (`toMatrix_discreteKoopmanLinearMap_restrict_eq_pullbackBasis`), and EDMD invariance
    (`edmdSnapshotOperator_comp_homeomorph`, Theorem 13).
  - Bijection of Koopman eigenvalues, eigenfunctions, and geometric multiplicities
    (`eigenspaceEquivOfTopologicalConjugacy`, Proposition 14) and invariance and uniqueness of
    Koopman modes (`isKoopmanModeExpansion_conjugacy_iff`,
    `koopmanModes_unique_of_linearIndependent`, Proposition 15).
- `Papers/arxiv_2106_15678/Examples.lean` — Section 6 analytical nonlinear case studies:
  - `ℤ/2ℤ`-equivariant genetic toggle switch: positive symmetric equilibrium, asymmetry and
    non-exactness of `(2, 16/100)` for `(1, 1, 0.5, 0.5, 3.55, 3.53)`
    (`toggleSwitchField_paper_params_not_symmetric`), exact Hill-2 bistability and local exponential
    decay around $(2, 1/2)$ and $(1/2, 2)$ for `(5/2, 5/2, 1, 1, 2, 2)`, separatrix invariance,
    and reflective conjugation of the reported 4-decimal DMD matrices.
  - Bilinear-quadratic planar system $\dot{x}_1 = x_1 - x_1 x_2$, $\dot{x}_2 = x_1^2 - 2 x_2$:
    complete equilibrium classification $\{(0, 0), (\pm\sqrt{2}, 1)\}$, saddle instability at
    $(0, 0)$, Hurwitz nonlinear local exponential decay around $(\pm\sqrt{2}, 1)$, invariant
    half-planes, and reflective conjugation of the reported 4-decimal DMD matrices.
  - Topologically conjugate planar nonlinear flows via the parabolic homeomorphism
    $h(y_1, y_2) = (y_1, y_2 - y_1^2)$: exact ODE flow conjugacy, 3D dictionaries $\Theta$ and
    $\Psi = \Theta \circ h^{-1}$, closed-form Moore–Penrose EDMD recovery (`edmdSnapshotOperator`),
    unique Koopman modes, and disjoint half-plane stitching.
