# Formalization of arXiv:2102.01857v2

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization under standard Lean axioms of:

> Andrew Giuliani, *A two-dimensional stabilized discontinuous Galerkin method on curvilinear embedded boundary grids*, `arXiv:2102.01857v2` (`main.tex` and `supplementary_materials.pdf`).

All paper-specific declarations are isolated in `namespace Papers.arxiv_2102_01857`.

## Formalization Notes

All formalization notes and minor typographical clarifications identified in
the source archive (*A two-dimensional stabilized discontinuous Galerkin method on
curvilinear embedded boundary grids*, Andrew Giuliani, `arXiv:2102.01857v2`) are documented below,
each with its exact source location, mathematical explanation, compiling Lean 4 counterexample
under all remaining original hypotheses, and sharp amended theorem(s).

---

### 1. Duplicate $|K_{r,s}|$ Weight Factor in the Discrete Weighted Neighborhood Inner Product (Section 4.3, line 666)

1. **Source location**:
   - `main.tex` (`arXiv:2102.01857v2`), Section 4.3, Eq. (4.7), lines 666–668.
2. **Counterexample explanation**:
   Equation (4.7) writes
   $$
   \langle f, g \rangle_{\hat{K}_{i,j}} = \frac{1}{|\hat{K}_{i,j}|} \sum_{(r,s) \in M_{i,j}} \frac{|K_{r,s}|}{N_{r,s}} \sum_{q=0}^{N^{\mathrm{vol}}_{i,j}} w_{r,s,q} f(x_{r,s,q}, y_{r,s,q}) g(x_{r,s,q}, y_{r,s,q}),
   $$
   where line 668 specifies $\sum_q w_{r,s,q} = |K_{r,s}|$ and $w_{r,s,q} > 0$, while $|\hat{K}_{i,j}| = \sum_{(r,s) \in M_{i,j}} |K_{r,s}| / N_{r,s}$ (line 651). Because each cell quadrature sum $\sum_q w_{r,s,q} f g$ already approximates $\int_{K_{r,s}} f g \, dx\,dy$ with $\sum_q w_{r,s,q} = |K_{r,s}|$, the factor $|K_{r,s}|$ in the numerator of $|K_{r,s}| / N_{r,s}$ is duplicated. Evaluating $\langle 1, 1 \rangle_{\hat{K}_{i,j}}$ with the literal formula yields
   $$
   \frac{\sum_{(r,s) \in M_{i,j}} |K_{r,s}|^2 / N_{r,s}}{\sum_{(r,s) \in M_{i,j}} |K_{r,s}| / N_{r,s}} \ne 1
   $$
   whenever the cell volumes are not all equal to $1$ (failing both quadrature consistency with Eq. (4.5) and unit normalization $\langle 1, 1 \rangle_{\hat{K}_{i,j}} = 1$). On the concrete two-cell mesh (`Fin 2`) with $M_0 = \{0, 1\}$, $M_1 = \{1\}$, $N_0 = 1$, $N_1 = 2$, $|K_0| = 1/4$, $|K_1| = 1$, and positive weights summing to $|K_r|$, the literal formula gives $\langle 1, 1 \rangle_{\hat{K}_0} = 3/4 \ne 1$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2102_01857/SrdCore.lean`):
   - `Papers.arxiv_2102_01857.literalDiscreteWeightedNghdInner`
   - `Papers.arxiv_2102_01857.literal_eq_wL2_disc` (exhibits `M`, `vol`, `w`, `pts` with `IsMergingCover M`, `SatisfiesVolumeThreshold M vol 1 1`, `∀ r, 0 < vol r`, `vol 0 ≠ 1`, `∀ r q, 0 < w r q`, `∀ r, ∑ q, w r q = vol r`, `discreteWeightedNghdInner M vol w pts 0 1 1 = 1`, and `literalDiscreteWeightedNghdInner M vol w pts 0 1 1 ≠ 1`).
4. **Sharp amended theorems** (`Papers/arxiv_2102_01857/SrdCore.lean`, `BasisGeneration.lean`):
   Replacing $|K_{r,s}| / N_{r,s}$ in Eq. (4.7) by $1 / N_{r,s}$ (`discreteWeightedNghdInner`) restores unit normalization, single-cell overlap-count cancellation, and exact quadrature consistency with Eq. (4.5):
   - `Papers.arxiv_2102_01857.discreteWeightedNghdInner_one_one`
   - `Papers.arxiv_2102_01857.discreteWeightedNghdInner_of_singleton`
   - `Papers.arxiv_2102_01857.discreteWeightedNghdInner_eq_weightedNghdInner`
   - `Papers.arxiv_2102_01857.sum_nghdNormWeights_eq_discreteWeightedNghdInner` (`BasisGeneration.lean`)

---

### 2. Missing $|K_{i,j}|^{-1}$ Normalization in Cut-Cell Vandermonde–QR Weight Matrix $W_{i,j}$ (Section 4.2, lines 589–604)

1. **Source location**:
   - `main.tex` (`arXiv:2102.01857v2`), Section 4.2, Eq. (4.2) (line 537) and Steps 2–3 (lines 589–604).
2. **Counterexample explanation**:
   Equation (4.2) defines the cell inner product with volume normalization $|K_{i,j}|^{-1}$:
   $$
   \langle f, g \rangle_{K_{i,j}} = \frac{1}{|K_{i,j}|} \sum_{q=0}^{N^{\mathrm{vol}}_{i,j}} w_{i,j,q} f(x_{i,j,q}, y_{i,j,q}) g(x_{i,j,q}, y_{i,j,q}), \qquad \sum_q w_{i,j,q} = |K_{i,j}|,
   $$
   so that $\langle \varphi_{i,j,k}, \varphi_{i,j,l} \rangle_{K_{i,j}} = \delta_{k,l}$ and $\varphi_{i,j,0} = 1$ (Section 2.2, lines 182–188). However, Step 2 (lines 589–593) forms $W_{i,j} = \mathrm{diag}(w_{i,j,q})$ without dividing by $|K_{i,j}|$ and computes $W_{i,j}^{1/2} V_{i,j} = Q_{i,j} R_{i,j}$ and $W_{i,j}^{-1/2} Q_{i,j}$. Because $\Phi_{\mathrm{lit}} = W_{i,j}^{-1/2} Q_{i,j}$ satisfies $\Phi_{\mathrm{lit}}^T W_{i,j} \Phi_{\mathrm{lit}} = I$ rather than $\Phi_{\mathrm{lit}}^T (|K_{i,j}|^{-1} W_{i,j}) \Phi_{\mathrm{lit}} = I$, every literal mode violates unit normalization whenever $|K_{i,j}| \ne 1$:
   $$
   \langle \varphi_k, \varphi_l \rangle_{K_{i,j}} = |K_{i,j}|^{-1} \delta_{k,l}, \qquad R_{0,0} = \sqrt{|K_{i,j}|}, \qquad \varphi_0 = |K_{i,j}|^{-1/2} \ne 1.
   $$
   Concretely, on a 2D cut-cell triangle of area $|K| = 1/4$ with $3$ non-collinear interior nodes `(1/6, 1/6), (2/3, 1/6), (1/6, 2/3)`, positive weights `1/12` summing to `1/4`, and `unitSqBasis` ($P_1$), the literal QR factorization satisfies all hypotheses yet produces $\langle \varphi_0, \varphi_0 \rangle_K = 4 \ne 1$ and $\varphi_0 = 2 \ne 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2102_01857/BasisGeneration.lean`):
   - `Papers.arxiv_2102_01857.literal_unnormalized_qr_norm_eq_inv_vol` (general theorem showing $\langle \Phi_{\mathrm{lit},\cdot k}, \Phi_{\mathrm{lit},\cdot l} \rangle_K = |K|^{-1} \delta_{k,l}$, $R_{k_0, k_0} = \sqrt{|K|}$, and $\Phi_{\mathrm{lit}}(q, k_0) = |K|^{-1/2} \ne 1$ whenever $|K| \ne 1$).
   - `Papers.arxiv_2102_01857.literal_ccbasis_unnormalized_W_counterexample` (concrete 2D cut-cell triangle witness of area $1/4$).
4. **Sharp amended theorem** (`Papers/arxiv_2102_01857/BasisGeneration.lean`):
   Replacing $W_{i,j}$ with the volume-normalized weight matrix $\tilde{W}_{i,j} = |K_{i,j}|^{-1} W_{i,j}$ (`cellNormWeights`) yields exact discrete $L^2$-orthonormality $\langle \varphi_k, \varphi_l \rangle_{K_{i,j}} = \delta_{k,l}$, exact constant mode $\varphi_0(x, y) = 1$ everywhere on $\mathbb{R}^2$, surface Vandermonde recovery, gradient chain rules, and exact span preservation:
   - `Papers.arxiv_2102_01857.exists_cutCell_qrBasis`

---

### 3. Streamline Parameter $k^4$ vs. Flow Speed $q^4$ in Ringleb Isotach Circle Equation (Section 6.2, line 1025)

1. **Source location**:
   - `main.tex` (`arXiv:2102.01857v2`), Section 6.2 (Ringleb flow), displayed equation at line 1025.
2. **Counterexample explanation**:
   From the Ringleb hodograph parametric equations (lines 1043–1046),
   $$
   x(k, q) - \frac{J}{2} - s_x = \frac{1}{2\rho}\left(\frac{1}{q^2} - \frac{2}{k^2}\right), \qquad
   y(k, q) - s_y = \frac{1}{k q \rho} \sqrt{1 - \frac{q^2}{k^2}},
   $$
   with $0 < q \le k$, squaring and summing eliminates $k$ identically:
   $$
   \left(x - \frac{J}{2} - s_x\right)^2 + (y - s_y)^2 = \frac{1}{4\rho^2}\left(\frac{1}{q^4} - \frac{4}{k^2 q^2} + \frac{4}{k^4}\right) + \frac{1}{k^2 q^2 \rho^2}\left(1 - \frac{q^2}{k^2}\right) = \frac{1}{4\rho^2 q^4}.
   $$
   This is the classical Ringleb **isotach circle** of radius $1/(2\rho q^2)$ centered at $(J/2 + s_x, s_y)$. Line 1025 misprints the right-hand side denominator as $4\rho^2 k^4$ instead of $4\rho^2 q^4$, which fails whenever $q < k$ (almost everywhere on the Ringleb channel, where $0.5 \le q$ and $0.7 \le k \le 1.2$). At the channel corner $(\gamma, s_x, s_y, k, c) = (7/5, 3/2, 0, 6/5, \sqrt{19/20})$, we have $q = 1/2 < 6/5 = k$, so $(x - J/2 - s_x)^2 + (y - s_y)^2 = (4 \rho^2 (1/2)^4)^{-1} \ne (4 \rho^2 (6/5)^4)^{-1}$. (In contrast, the expression for $k$ on line 1031 uses $q$ and is correct.)
3. **Compiling Lean counterexample** (`Papers/arxiv_2102_01857/Benchmarks.lean`):
   - `Papers.arxiv_2102_01857.ringleb_literal_isotach_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv_2102_01857/Benchmarks.lean`):
   - `Papers.arxiv_2102_01857.ringleb_isotach_circle` (proves $(x - J/2 - s_x)^2 + (y - s_y)^2 = (4\rho^2 q^4)^{-1}$ for all $\gamma > 1$, $c \in (0, 1)$, and $q \le k$).
   - `Papers.arxiv_2102_01857.ringleb_streamline_k_eq` (verifies exact recovery of $k$ from line 1031).

---

### 4. Minor Typographical Notes (Non-Counterexample)

The following minor notational typos in `main.tex` (`arXiv:2102.01857v2`) do not affect the underlying mathematical statements:

1. **Eq. (3.9) (`main.tex` line 397)**: prints $\hat{q}_{i,k}$ instead of $\hat{q}_{-1,k}$ inside the expansion of $\hat{Q}_{-1}(x)$; Eq. (3.10) on lines 402–403 gives the intended $\hat{q}_{-1,k}$.
2. **Eq. (4.7) (`main.tex` line 666)**: evaluates $f, g$ at $(r_{r,s,q}, s_{r,s,q})$ instead of $(x_{r,s,q}, y_{r,s,q})$ and writes upper limit $N^{\mathrm{vol}}_{i,j}$ instead of $N^{\mathrm{vol}}_{r,s}$ (line 668 clarifies $(w_{r,s,q}, x_{r,s,q}, y_{r,s,q})$).
3. **Section 5 unnumbered displays (`main.tex` lines 711, 719)**: writes $\hat{\varphi}_{i,k}(x, y)$ instead of $\hat{\varphi}_{i,j,k}(x, y)$ in $\hat{Q}_{i,j}$, and $\hat{c}_{i,j,k} \varphi_{i,j,k}$ instead of $\hat{c}_{r,s,k} \varphi_{r,s,k}$ in $\hat{U}_{r,s}$.
4. **Section 6.2 & 6.3 pressure symbol (`main.tex` lines 1138, 1174, 1179)**: uses lowercase $p$ for pressure in quiescent/Mach-10 boundary states where uppercase $P$ denotes pressure elsewhere (`p` is also polynomial degree).

## Source & Attribution

- **Title**: *A two-dimensional stabilized discontinuous Galerkin method on curvilinear embedded boundary grids*
- **Author(s)**: Andrew Giuliani
- **Copyright**: Copyright © 2021 Andrew Giuliani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01857 (`arXiv:2102.01857v2`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

Built on `Mathlib`, `TauCeti` (`TauCeti.Analysis.SpecialFunctions.Erf`), and reusable `PaperLib` modules (`PaperLib.NumericalAnalysis.DiscontinuousGalerkin.ModalBasis`, `PaperLib.Analysis.Approximation.LegendreProjection`, `PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`, `PaperLib.Analysis.CompressibleEuler.EntropyPair`, `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyFlux`, `PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter`).

All mathematical definitions, algebraic and analytical claims, exact benchmark solutions, error metrics, limiters, and formalization notes counterexamples/repairs in `main.tex` and `supplementary_materials.pdf` are formally proved; the empirical convergence-rate tables and simulation plots in §6 and Supplementary §S1 (produced by the author's Python/MATLAB solvers) are numerical observations rather than mathematical theorems.

| Module | Scope & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2102_01857/SrdCore.lean` | Core SRD combinatorics (`IsMergingCover`, `overlapSet`, `overlapCount`, `SatisfiesVolumeThreshold`, `centralTile2D`), continuous/discrete overlap-weighted inner products (Note 1 counterexample + repair), modal DG projections, bundled linear maps, weighted Pythagoras best-$L^2$ optimality (linear-functional and continuous Bochner/Lebesgue measure forms: `srdNghdErrSq_pythagoras`, `srdNghdPoly_best_approx`, `srdNghdErrSq_pythagoras_measure`, `srdNghdPoly_best_approx_measure`), and vector-valued systems (`main.tex` §§4.1–4.3, §5). |
| `Papers/arxiv_2102_01857/ConservationExactness.lean` | §5 Claim 1 ($p$-exactness across abstract, `MvPolynomial.restrictTotalDegree (Fin 2) ℝ p`, `Polynomial.degreeLE ℝ p`, discrete, continuous measure, and system settings), Claim 2 (conservation `(S1)`–`(S8)`, semidiscrete DG mass-matrix diagonality and flux grounding `dgSemidiscrete_massMatrix_diag` / `dgVolumeFlux_zero_of_const_mode` / `dgSurfaceFlux_sum_zero_of_antisymm`, and conservative forward-Euler DG / SSP-RK coupling), Supp. §S2 monotonicity dichotomy ($p=0$ pure SRD monotonicity vs. non-monotonicity of $p=0$ Euler+SRD on `ℝ` and $p=1$ pure SRD), and Supp. §S3 Algorithm S3.1 (`srdRefineLoopS31_eq_srdRefineCoeff`). |
| `Papers/arxiv_2102_01857/OneDimSrd.lean` | §§2.1–2.3 curved boundary chord-fraction root existence, circular arclength equispacing, Bassi–Rebay degree rule, and Gauss–Legendre edge quadrature; §2.2 & §6 CFL background-grid independence vs. unstabilized collapse; §3 7-cell nonuniform model grid, FV-SRD and standalone FV conservation (`fvRecombine1D_conservation`), $p=0$ collapse, single-cell cancellation, explicit $\hat{K}_{-1}$ and $\hat{K}_1$ formulas, `cellLegendreBasis` orthonormality (`normalizedL2Inner_cellLegendreBasis`), and Fig. 3.2 weighted non-orthogonality; Supp. §S1 periodic advection test and random-pair / two-small-cells grids. |
| `Papers/arxiv_2102_01857/BasisGeneration.lean` | §2.2 modal dimensions, unnormalized constant-mode blowup (`unnormalized_const_mode_blowup`, `tendsto_unnormalized_const_mode_atTop`), and affine $P_1$-invariance; §4.2 cut-cell Vandermonde–QR basis generation (`exists_cutCell_qrBasis`) and Note 2 unnormalized $W_{i,j}$ failure + 2D triangle counterexample; §4.3 merging-neighborhood QR basis generation (`exists_nghd_qrBasis`, `exists_global_nghd_qrBasis`); flagship end-to-end joint 2D cut-cell intended-domain witness (`joint_2d_cutCell_srd_witness`). |
| `Papers/arxiv_2102_01857/Benchmarks.lean` | §6 discrete $L_1$/$L_\infty$ and FV comparison errors, stopping criterion (`10⁻¹³`); §6.1 solid body rotation (`TauCeti.Real.erf` pulse, period $T=5$, PDE satisfaction); §6.2 reflecting slip-wall flux and Ringleb hodograph (`hasDerivAt_ringlebJ`, isentropic entropy, Bernoulli, Note 3 `ringleb_isotach_circle` + counterexample); §6.3 5-obstacle pressure pulse ($\mathbb{Z}_5$ symmetry, global admissibility); §6.4 Double Mach Reflection Mach-10 Rankine–Hugoniot jump + MC, Barth–Jespersen, and Zhang–Shu Euler limiters. |
| `Papers/arxiv_2102_01857.lean` | Umbrella module re-exporting all paper modules. |
| `## Formalization Notes` | Documentation of Formalization notes 1–3 (source locations, counterexamples, and sharp amended theorems) and minor typographical notes. |
