# Entropy Stable Discontinuous Galerkin Methods for Balance Laws in Non-Conservative Form (`arXiv:2110.15920v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Waruszewski, Kozdon, Wilcox, Gibson, and Giraldo (`arXiv:2110.15920v2`, 2022-07-25 revision; *Journal of Computational Physics* 468 (2022), 111507).

## Formalization Notes

**Paper**: Maciej Waruszewski, Jeremy E. Kozdon, Lucas C. Wilcox, Thomas H. Gibson, and Francis X. Giraldo, *Entropy Stable Discontinuous Galerkin Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with Gravity*, `arXiv:2110.15920v2` (2022-07-25 revision; *Journal of Computational Physics* 468 (2022), 111507; compiled TeX source `blesdg.tex`).

All theoretical results of the paper hold after accounting for five minor index, sign, and factor-of-2 typographical discrepancies in the compiled manuscript. Each discrepancy is documented below alongside its machine-checked counterexample on genuine domain carriers and its amended Lean statement.

---

### 1. Transposed Indices in Curvilinear Metric Tensor and Nanson Surface Normal

- **Compiled location**: `blesdg.tex`, Section 4.1 (Eq. (22), l. 644), Section 4.2 (Eq. (37), l. 850), and Section 4.4 (Eq. (53), l. 1246).
- **Compiled text**: Line 644 writes the physical-to-reference outward normal relation as
  $$J^f n_i = \sum_{k=1}^d J^v \frac{\partial \xi_i}{\partial x_k} \hat{n}_k \hat{J}^f_k,$$
  and lines 850 and 1246 define the metric components as $G_{jk} = J^v \frac{\partial \xi_j}{\partial x_k}$, while line 880 (Eq. (40)) pairs this definition with the continuous geometric conservation law $\sum_{k=1}^d \frac{\partial}{\partial \xi_k}\!\left(J \frac{\partial \xi_k}{\partial x_j}\right) = 0$.
- **Note**: For a smooth coordinate map $x(\xi)$ with Jacobian matrix $F_{ik} = \partial x_i / \partial \xi_k$ and $J^v = \det F > 0$, the cofactor (Piola) tensor is $(\mathrm{cof}\, F)_{jk} = (\det F)(F^{-1})_{kj} = J^v \frac{\partial \xi_k}{\partial x_j}$, not $J^v \frac{\partial \xi_j}{\partial x_k}$. With the transposed index order, both Nanson's surface-normal identity and the divergence-free metric identity fail on non-symmetric coordinate transformations.
- **Formal counterexamples** (`Papers/arxiv_2110_15920/CurvilinearMetrics.lean`):
  - `Papers.arxiv_2110_15920.erratum_transposed_metric_gcl`: on the smooth invertible 3D diffeomorphism $\xi \mapsto (\xi_1(1 + \xi_2), \xi_2, \xi_3)$ over $\{\xi \in \mathbb{R}^3 \mid 1 + \xi_2 > 0\}$ ($J^v = 1 + \xi_2 > 0$), the cofactor metric `geomMetric` satisfies $\sum_k \partial_{\xi_k} G_{jk} = 0$ for all $j$, whereas `transposedMetric` has $\xi$-divergence $1 \ne 0$ at $j = 2$.
  - `Papers.arxiv_2110_15920.erratum_transposed_nanson_linearShear`: on the volume-preserving 3D linear shear $\xi \mapsto (\xi_1 + \xi_2, \xi_2, \xi_3)$ ($J^v = 1$) at reference face normal $\hat{n} = (1, 0, 0)^T$ and reference face tangent $v = (0, 1, 0)^T$, `geomMetric` produces a physical normal orthogonal to $F v$, whereas `transposedMetric` yields inner product $1 \ne 0$.
- **Amended formalization**: `Papers.arxiv_2110_15920.geomMetric`, `nanson_normal_eq`, `sum_fderiv_geomMetric_invMap_eq_zero`, and `ref_var_form_volume_eq` (`CurvilinearMetrics.lean`, `VariationalLGL.lean`).

---

### 2. Reversed Inequality Sign in the Dissipative Surface Entropy Shuffle

- **Compiled location**: `blesdg.tex`, Section 4.5, Eq. (61b) (ll. 1411–1426).
- **Compiled text**:
  $$\sum_{i=1}^d n_i(x)\Bigl(\beta^T(p, y)\mathcal{D}^*_i(p, y, q, x) - \beta^T(q, x)\mathcal{D}^*_i(q, x, p, y)\Bigr) \le \sum_{i=1}^d n_i(x)\bigl(\zeta_i(q, x) - \zeta_i(p, y)\bigr).$$
- **Note**: Subtracting a positive semidefinite dissipation term $-\frac{1}{2} H_n (\beta(q,x) - \beta(p,y))$ (Appendix A, Eq. (A.1), l. 2314) from an entropy-conservative normal flux adds $+\frac{1}{2}\llbracket \beta \rrbracket^T H_n \llbracket \beta \rrbracket \ge 0$ to the left-hand side, so the dissipative surface shuffle requires $\ge$ rather than $\le$ (matching the sign actually needed after multiplying by $-1$ in Eq. (71), ll. 1695–1705).
- **Formal counterexample** (`Papers/arxiv_2110_15920/MatrixDissipation.lean`):
  - `Papers.arxiv_2110_15920.erratum_reversed_surface_shuffle`: on two explicit admissible 3D atmospheric states ($\gamma = 7/5$, $\rho = 1 > 0$, $p = 1 > 0$, geopotential $\phi(x) = 9.81 x_3$, unit normal $n = (1, 0, 0)^T$, and nonzero entropy-variable jump), the normal entropy-flux jump is $0$ while the paired matrix-dissipation surface contraction equals $+10/7 > 0$, giving a counterexample to $\le$.
- **Amended formalization**: `NumericalAnalysis.SummationByParts.IsDissipativeShuffle` and `IsNormalDissipativeShuffle` (`PaperLib/NumericalAnalysis/SummationByParts/FluctuationFlux.lean`), `isNormalDissipativeShuffle_atmosMatrixDissFlux` (`AtmosEntropyStableDG.lean`), and `deriv_elementDiscreteEntropy_le_paper` (`DiscreteEntropyDG.lean`).

---

### 3. Extra Component Sum $\sum_{\alpha=1}^{N_c}$ in the Periodic Multi-Element Entropy Inequality

- **Compiled location**: `blesdg.tex`, Section 4.5, Theorem 5, Eq. (72) (ll. 1735–1742).
- **Compiled text**:
  $$\sum_{K \in \mathcal{T}} \sum_{\alpha=1}^{N_c} \mathbf{1}^T J^{v,K} W^{v,K} \frac{d\eta(q^{v,K})}{dt} \le \sum_{K \in \mathcal{T}} \mathbf{1}^T J^{v,K} W^{v,K} \Pi(\tilde{q}^{v,K}, x^{v,K}).$$
- **Note**: In Lemma 4 (Eq. (65), ll. 1489–1494), the left-hand side is $\mathbf{1}^T J^v W^v \frac{d\eta(q^v)}{dt}$ with no outer sum over $\alpha \in \{1, \dots, N_c\}$, because $\eta$ is already scalar-valued. Retaining $\sum_{\alpha=1}^{N_c}$ on the multi-element left-hand side multiplies the true total discrete entropy rate by $N_c$, which exceeds the right-hand side whenever $N_c \ge 2$ and total volume entropy production is strictly positive.
- **Formal counterexample** (`Papers/arxiv_2110_15920/DiscreteEntropyDG.lean`):
  - `Papers.arxiv_2110_15920.erratum_periodic_entropy_stray_sum_alpha`: on a 2-element periodic mesh with $N_c = 2$ using the skew-hybridized operator `midpointSkewHybridOp`, an entropy-conservative flux, and positive source production $\Pi \equiv 1$, all hypotheses of Lemma 4 hold and the true total discrete entropy derivative equals the right-hand side $4$, whereas including $\sum_{\alpha=1}^{2}$ yields $8 > 4$.
- **Amended formalization**: `hasDerivAt_totalElementDiscreteEntropy_periodic_ec` and `deriv_totalElementDiscreteEntropy_periodic_es_le` (`DiscreteEntropyDG.lean`), together with `hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_ec` (`AtmosECFlux.lean`) and `deriv_totalElementDiscreteEntropy_atmos_periodic_es_le` (`AtmosEntropyStableDG.lean`).

---

### 4. Eigenvector Transpose, Acoustic Velocity Average, and Shear Signs in Appendix A

- **Compiled location**: `blesdg.tex`, Appendix A (Eq. (A.2) and the componentwise matrix-dissipation action equations, ll. 2320, 2377–2378, 2386, 2395, 2402).
- **Compiled text**:
  1. Line 2320 (Eq. (A.2)) writes $H_n = R_n^T |\Lambda_n| T_n R_n$, where the columns of $R_n$ (Eq. (A.3), ll. 2327–2335) are the right conservative eigenvectors.
  2. Lines 2395 and 2402 write $(\llbracket u \rrbracket \mp c^* n) \cdot \llbracket \beta \rrbracket_{\rho u}$ with the velocity jump $\llbracket u \rrbracket$ in the acoustic wave weights $w_1$ and $w_3$.
  3. Lines 2377–2378 and 2386 write minus signs in the tangential shear terms: $|u_n| p^* T(\llbracket \beta \rrbracket_{\rho u} - \{\!\{u\}\!\}\llbracket \beta \rrbracket_{\rho e})$ and $|u_n| p^*(T\{\!\{u\}\!\} \cdot \llbracket \beta \rrbracket_{\rho u} - \|T\{\!\{u\}\!\}\|_2^2 \llbracket \beta \rrbracket_{\rho e})$.
- **Note**:
  1. Because $R_n$ maps wave-strength coordinates into conservative state components, contracting entropy jumps $\llbracket \beta \rrbracket$ requires $H_n = R_n |\Lambda_n| T_n R_n^T$.
  2. Row 1 and Row 5 of $R_n^T$ contain the arithmetic velocity average $\{\!\{u\}\!\} \mp c^* n$ (matching ll. 2331–2333 and 2374–2376), not the jump $\llbracket u \rrbracket$.
  3. Columns 3 and 4 of $R_n$ (ll. 2331–2334) have momentum entries $m, \ell$ and energy entries $m \cdot \{\!\{u\}\!\}, \ell \cdot \{\!\{u\}\!\}$ with a plus sign (reflecting $\beta_5 = -2b$), so $R_n |\Lambda_n| T_n R_n^T \llbracket \beta \rrbracket$ has $+$ signs on the $\llbracket \beta \rrbracket_{\rho e}$ tangential shear terms.
- **Formal counterexample** (`Papers/arxiv_2110_15920/MatrixDissipation.lean`):
  - `Papers.arxiv_2110_15920.erratum_appendixA_printed_formulas`: on explicit admissible 3D atmospheric state pairs ($\gamma = 7/5$, $\rho > 0$, $p > 0$, $\phi(x) = 9.81 x_3$, orthonormal frame $n = e_1, m = e_2, \ell = e_3$), verifies that $R_n^T |\Lambda_n| T_n R_n \llbracket \beta \rrbracket \ne R_n |\Lambda_n| T_n R_n^T \llbracket \beta \rrbracket$, that $\llbracket u \rrbracket$ in $w_1, w_3$ yields negative quadratic form $-40/7 < 0$ on a zero-shear acoustic jump, and that the minus signs in the shear terms yield strictly negative quadratic form on a pure temperature/tangential-shear jump.
- **Amended formalization**: `atmosWaveWeight1`, `atmosWaveWeight3`, `atmosMatrixDissAction`, `atmosMatrixDissMatrix` (`AtmosFluxDefs.lean`), and `atmosRightEigenvectors_factorization`, `posSemidef_atmosMatrixDissMatrix` (`MatrixDissipation.lean`).

---

### 5. Factor of 2 in Intermediate Isothermal $b$ and $p^*$ Expressions in Appendix B

- **Compiled location**: `blesdg.tex`, Appendix B (intermediate isothermal $b$, $p^*$, and hydrostatic momentum-balance equations, ll. 2477, 2482, and 2500–2501).
- **Compiled text**: Line 2477 writes $b = \rho / 2p = 1 / R_d T_0$ under $p = \rho R_d T_0$; line 2482 writes $p^* = \frac{R_d T_0}{2} \{\!\{\rho\}\!\}$; and lines 2500–2501 write $\frac{R_d T_0}{2}\{\!\{\rho\}\!\} - \frac{R_d T_0}{2}\llbracket \rho \rrbracket - p^- = R_d T_0 \rho^- - p^- = 0$.
- **Note**: Substituting $p = \rho R_d T_0$ into $b = \rho / (2p)$ (Section 3.2, l. 578) gives $b = \frac{1}{2 R_d T_0}$, and substituting into $p^* = \frac{\{\!\{\rho\}\!\}}{2\{\!\{b\}\!\}}$ (Section 4.6, Eq. (73b), l. 1764) gives $p^* = R_d T_0 \{\!\{\rho\}\!\}$. A compensating factor-of-2 omission when simplifying $\frac{R_d T_0}{2}\{\!\{\rho\}\!\} - \frac{R_d T_0}{2}\llbracket \rho \rrbracket$ to $R_d T_0 \rho^-$ at ll. 2500–2501 (since $\{\!\{\rho\}\!\} - \frac{1}{2}\llbracket \rho \rrbracket = \rho^-$) cancels the earlier slip, so the final hydrostatic cancellation $(p^* + \frac{1}{2}\hat{\rho}\llbracket \phi \rrbracket) - p^- = R_d T_0 \{\!\{\rho\}\!\} - \frac{R_d T_0}{2}\llbracket \rho \rrbracket - p^- = 0$ and well-balancedness $\mathcal{D}_3 = 0$ hold as stated.
- **Formal counterexamples** (`Papers/arxiv_2110_15920/WellBalanced.lean`):
  - `Papers.arxiv_2110_15920.erratum_isothermal_invTemp_factor_two` and `erratum_isothermal_pstar_factor_two` (and terrestrial parameter specialization in `witness_isothermal_wellBalanced_nonvacuity`).
- **Amended formalization**: `atmosInvTemp_isothermal`, `atmosPressureStar_isothermal`, `isothermal_momentum_balance_cancel`, `atmosECFlux_isothermal_eq_zero`, and `fluctDGRHS_isothermal_eq_zero` (`WellBalanced.lean`).

## Source & Attribution

- **Title**: *Entropy Stable Discontinuous Galerkin Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with Gravity*
- **Author(s)**: Maciej Waruszewski, Jeremy E. Kozdon, Lucas C. Wilcox, Thomas H. Gibson, Francis X. Giraldo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.15920v2 (`arXiv:2110.15920v2`, 2022-07-25 revision); DOI: https://doi.org/10.1016/j.jcp.2022.111507 (*Journal of Computational Physics* 468 (2022), 111507)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, remark, assumption, and appendix derivation in Sections 2–4 and Appendices A–B of `blesdg.tex` (`arXiv:2110.15920v2`) is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved conjecture hypotheses. Section 5 of the paper presents empirical numerical experiments and convergence plots (Sod shock tube under gravity, rising thermal bubble, channel gravity wave, and spherical baroclinic instability) and contains no mathematical theorems.

Minor typographical discrepancies in five compiled display equations—along with machine-checked counterexamples and adjusted formulations—are documented in `## Formalization Notes`.

## Architecture & Module Map

Paper-independent summation-by-parts and fluctuation flux-differencing operators live in `PaperLib/NumericalAnalysis/SummationByParts/`, while all paper-specific PDE, atmospheric Euler, curvilinear DG, matrix-dissipation, and hydrostatic well-balancedness results live inside `namespace Papers.arxiv_2110_15920` and are exported by [`Papers/arxiv_2110_15920.lean`](Papers/arxiv_2110_15920/):

### Shared `PaperLib` Infrastructure

- `PaperLib/NumericalAnalysis/SummationByParts/SkewHybrid.lean`: Quadrature volume mass matrix $M^v$, $L^2$ projection $P^v$ ($P^v V^v = I$), Chan's skew-hybridized summation-by-parts operator $Q_i$, unconditional generalized SBP identity $Q_i + Q_i^T = \mathrm{diag}(0, B^f_i)$, discrete integration by parts, constant-exactness characterization, and discrete geometric conservation law (`IsDiscreteGCL`).
- `PaperLib/NumericalAnalysis/SummationByParts/FluctuationFlux.lean`: Castro–Renac fluctuation-form two-point numerical fluxes $\mathcal{D}_i(p, y, q, x)$, conservative and Renac reductions, Fréchet local consistency ($2 D_x \mathcal{D}_i|_{y=x} = A_i D_x h_i$) and antisymmetric pairing derivative identities, conservative and normal-dissipative entropy shuffles, Tadmor equivalence, and matrix-dissipation sufficiency (`isNormalDissipativeShuffle_of_matrixDiss`).
- `PaperLib/NumericalAnalysis/SummationByParts/FluctuationDG.lean`: Hadamard volume flux-differencing operator, left-slot gauge cancellation, skew-hybridized volume entropy contraction, mass-projection duality, semi-discrete right-hand side `fluctDGRHS`, single-element entropy balance and inequality, and closed/periodic multi-element semi-discrete entropy conservation and stability.

### Paper Modules (`Papers/arxiv_2110_15920/`)

- [`ContinuousBalanceLaw.lean`](Papers/arxiv_2110_15920/ContinuousBalanceLaw.lean) (Sections 2 & 3.1): Non-conservative balance law formulation $\partial_t q + \sum_i A_i(q, x)\partial_{x_i} h_i(q, x) = g(q, x)$, conservation-law specialization, entropy variables $\beta = \partial\eta/\partial q$, entropy-flux compatibility, spatial entropy residual, companion balance law for classical and Lipschitz a.e. solutions, and box divergence entropy balance integral.
- [`DistributionalEntropy.lean`](Papers/arxiv_2110_15920/DistributionalEntropy.lean) (Section 3.1): Distributional entropy admissibility against nonnegative $C^1_c$ test functions, classical-to-distributional implication, pointwise recovery for smooth solutions, and box integral entropy inequality.
- [`AtmosphericEuler.lean`](Papers/arxiv_2110_15920/AtmosphericEuler.lean) (Section 2): 3D rotating, gravitating compressible dry atmospheric Euler equations, ideal-gas pressure with geopotential $\phi$, Levi–Civita Coriolis cross-product source (including 1D/2D vanishing), and equivalence with the $5 \times 6$ non-conservative balance-law embedding $(A_k, h_k, g)$.
- [`AtmosphericEntropy.lean`](Papers/arxiv_2110_15920/AtmosphericEntropy.lean) (Section 3.2): Convex mathematical entropy $\eta = -\rho s / (\gamma - 1)$, geopotential-shifted Tadmor convexity bridge (`strictConvexOn_atmosEntropy`), Fréchet gradient identity for $\beta_1, \dots, \beta_5$, and explicit bijective state recovery (`atmosEntropyVarsEquiv`) on $\{\rho > 0,\, p > 0\} \simeq \{\beta_5 < 0\}$.
- [`AtmosphericConservation.lean`](Papers/arxiv_2110_15920/AtmosphericConservation.lean) (Section 3.2): Atmospheric entropy-flux compatibility, exact cancellation of the spatial geopotential entropy residual, skew-symmetric vanishing of Coriolis entropy production ($\Pi = \beta^T g = 0$), and classical/integral companion entropy conservation.
- [`CurvilinearMetrics.lean`](Papers/arxiv_2110_15920/CurvilinearMetrics.lean) (Sections 4.1–4.3): Contravariant cofactor metric tensor `geomMetric`, 3D Piola geometric conservation law $\sum_k \partial_{\xi_k} G_{jk} = 0$, Nanson surface-normal identity, transposed-index counterexamples, and coordinate partial-derivative fluctuation consistency lemmas (Lemma 2, Theorem 3, and Renac reduction).
- [`VariationalLGL.lean`](Papers/arxiv_2110_15920/VariationalLGL.lean) (Sections 4.1 & 4.4): Equivalence of strong-derivative and fluctuation DG variational forms on general measurable elements, nonlinear curvilinear reference-element volume/surface pullback (`integral_curvilinear_pullback`, `ref_var_form_volume_eq`), and collocated Legendre–Gauss–Lobatto spectral-element operator reduction (Remark 1, including shared corner/edge face nodes on multi-dimensional elements).
- [`DiscreteEntropyDG.lean`](Papers/arxiv_2110_15920/DiscreteEntropyDG.lean) (Section 4.5): Single-element semi-discrete entropy inequality (Lemma 4), periodic multi-element entropy conservation and stability (Theorem 5), stray-component-sum counterexample, and joint non-vacuity witness.
- [`AtmosFluxDefs.lean`](Papers/arxiv_2110_15920/AtmosFluxDefs.lean) (Section 4.6 & Appendix A): Two-point arithmetic average, jump, logarithmic-mean identities, Chandrashekar–Renac atmospheric EC flux (`atmosFluctA`, `atmosFluctH`, `atmosECFlux`), and Winters-style acoustic/entropy/shear matrix-dissipation operators (`atmosRightEigenvectors`, `atmosMatrixDissAction`, `atmosMatrixDissMatrix`, `atmosMatrixDissFlux`).
- [`AtmosECFlux.lean`](Papers/arxiv_2110_15920/AtmosECFlux.lean) (Section 4.6): Realization of `atmosECFlux` in fluctuation form, matrix/flux/fluctuation consistency, conservative entropy shuffle proof (`isConservativeShuffle_atmosECFlux`), left-slot Hadamard gauge invariance (`fluctDGRHS_atmosECFlux_eq_core`), and periodic 3D atmospheric DG exact entropy conservation.
- [`MatrixDissipation.lean`](Papers/arxiv_2110_15920/MatrixDissipation.lean) (Section 4.5 & Appendix A): Tangential projector completeness for arbitrary 3D orthonormal frames $(n, m, \ell)$, basis-independent eigenvector factorization $R_n |\Lambda_n| T_n R_n^T = H_n$, symmetry, positive semidefiniteness, normal-flip swap invariance, interface jump dissipation, and Appendix A / surface-shuffle counterexamples.
- [`WellBalanced.lean`](Papers/arxiv_2110_15920/WellBalanced.lean) (Appendix B): Stationary vertical hydrostatic reduction $\partial_z p = -\rho g$, analytic isothermal profile, spatially constant entropy variables, two-point logarithmic-mean balance cancellation, vanishing of both `atmosECFlux` and `atmosMatrixDissFlux`, exact `L^2` entropy-projection preservation, and semi-discrete DG well-balancedness (`fluctDGRHS_isothermal_eq_zero`).
- [`AtmosEntropyStableDG.lean`](Papers/arxiv_2110_15920/AtmosEntropyStableDG.lean) (Synthesis): Normal dissipative entropy shuffle `isNormalDissipativeShuffle_atmosMatrixDissFlux`, exact quadratic periodic dissipation identity `hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_es`, single-element and periodic multi-element 3D atmospheric DG entropy stability `deriv_totalElementDiscreteEntropy_atmos_periodic_es_le`, and coupled 3D periodic skew-hybridized DG non-vacuity witness (`witness_atmos_periodic_dg_ec_and_es`).
