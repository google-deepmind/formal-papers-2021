# Multipoint Correlation Functions at Phase Separation (`arXiv:2104.05073v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Alessio Squarcini, *"Multipoint
correlation functions at phase separation. Exact results from field theory"*, `arXiv:2104.05073v1`
(*JHEP* 11 (2021) 096). All results are proved in `namespace Papers.arxiv_2104_05073` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Formalization Notes

This file records the mathematical discrepancies identified during the Lean 4 formalization of
Alessio Squarcini, *"Multipoint correlation functions at phase separation. Exact results from field
theory"*, `arXiv:2104.05073v1` (`multipoint.tex`). Every item below
is accompanied by a compiling genuine-carrier counterexample and a proved adjusted formulation inside
`namespace Papers.arxiv_2104_05073`.

---

### 1. Sec. 2.2, Lemma `lemma` (`multipoint.tex`, lines 899–902)

- **Printed statement**: "The block function $\mathcal{B}_{p,n}$ vanishes when at least one of its
  argument is sent to $-\infty$, e.g.,
  $\lim_{x_n \to -\infty} \mathcal{B}_{p,n}(x_1,\dots,x_n \mid \mathsf{R}_{1\dots n}) = 0$."
- **Issue**: While this holds for $p = n$ (since $\mathcal{B}_{n,n} = \Phi_n$), for any
  $0 \le p < n$ the $\binom{n-1}{p}$ summands in $\mathcal{B}_{p,n}$ that do not depend on $x_n$
  remain unchanged, so
  $\lim_{x_n \to -\infty} \mathcal{B}_{p,n}(x_1,\dots,x_n \mid \mathsf{R}_{1\dots n}) =
  \mathcal{B}_{p,n-1}(x_1,\dots,x_{n-1} \mid \mathsf{R}_{1\dots n-1})$, which is strictly positive
  in general (including for $1 \le p < n$). Notice that Theorem `thm_clustering` itself only uses
  the $p = n$ limit and the $x_n \to +\infty$ limits, so clustering holds without modification.
- **Formalization**: `tendsto_blockFun_self_atBot` ($p = n$) and `tendsto_blockFun_atBot` (general
  $p$, used in `tendsto_clusterPoly_atBot`) in `ClusterFunctions.lean`.
- **Lean counterexamples**: `blockFun_zero_not_tendsto_zero_atBot` ($p = 0$) and
  `blockFun_one_two_not_tendsto_zero_atBot` ($p = 1, n = 2$ on `StripConfig 2`) in
  `ErrataCounterexamples.lean`.

### 2. Sec. 3.2, Unnumbered Display for $[G_2^{\mathrm{CP}}]_1$ (`multipoint.tex`, line 1610)

- **Printed formula**:
  $[G_2^{\mathrm{CP}}(\bm{x}_1,\bm{x}_2)]_1 = (2mR)^{-1/2} \bigl[ c_{ab}^{(\sigma_1)}
  \widehat{\sigma}_2 \partial_{\eta_1} + c_{ab}^{(\sigma_2)} \widehat{\sigma}_1 \partial_{\eta_2}
  \bigr] \mathcal{G}_2(\bm{x}_1,\bm{x}_2)$.
- **Issue**: Both terms omit the minus sign inherited from
  $I_{k,2} = -c_{ab}^{(\sigma_k)} \widehat{\langle\sigma_{3-k}\rangle}$ in `(29012021_1117)`
  (line 1577); the minus sign is already correctly included later in `(08042021_0954)` (lines
  1624–1625) and in the unnumbered display on line 1894.
- **Formalization**: `spinConnectedSubleading_two_eq_deriv_eta` and `spinConnectedSubleading_two` in
  `SubleadingCorrections.lean`.
- **Lean counterexample**: `spinConnectedSubleading_two_ne_unsigned_eta_sum` in
  `SubleadingCorrections.lean`.

### 3. Sec. 3.4, Unnumbered Interface Pair Correlator (`multipoint.tex`, line 1948)

- **Printed formula**:
  $\langle \sigma(0,y)\sigma(0,-y)\rangle_{ab} =
  \bigl(\frac{\langle\sigma\rangle_a + \langle\sigma\rangle_b}{2}\bigr)^2 +
  \bigl(\frac{\langle\sigma\rangle_a - \langle\sigma\rangle_b}{2}\bigr)^2 \sin^{-1}(\rho_{12}^2)$.
- **Issue**: The second term omits the prefactor $2/\pi$ multiplying $\sin^{-1}(\rho_{12}^2)$, which
  arises from $\mathcal{G}_2(\bm{x}_1,\bm{x}_3) = \frac{2}{\pi}\sin^{-1}(\rho_{12}^2)$ in
  Appendix B.1 (line 2553) and from the limit $x \to \mp\infty$ of `(29012021_1804)`.
- **Formalization**: `interfacePairCorrelator_eq` (and `tendsto_tripletCorrelator_atBot` /
  `tendsto_tripletCorrelator_atTop`) in `TripletCorrelations.lean`.
- **Lean counterexample**: `interfacePairCorrelator_ne_unscaled_arcsin` in
  `TripletCorrelations.lean`.

### 4. Sec. 3.4, Equation `(09042021_1009)` (`multipoint.tex`, line 1969)

- **Printed formula**:
  $[\mathcal{g}_3(0,y)]_1 = A_{ab}^{(\sigma)}\sqrt{\frac{2m}{\pi R}} \bigl[
  \bigl(\frac{\langle\sigma\rangle_a + \langle\sigma\rangle_b}{2}\bigr)^2 (1 + \frac{2}{\kappa}) +
  \frac{(\langle\sigma\rangle_a - \langle\sigma\rangle_b)^2}{2\pi\kappa}\tan^{-1}\rho_{12}\bigr]$.
- **Issue**: Specializing `(08042021_2254)` (lines 2587–2588) to $y_1 = y, y_2 = 0, y_3 = -y$ gives
  $\kappa_1 = \kappa_3 = \kappa$ and $J_1 = J_3 = \rho_{12}$, so the two equal boundary terms add:
  $\frac{1}{2\pi}(\frac{\tan^{-1}\rho_{12}}{\kappa} + \frac{\tan^{-1}\rho_{12}}{\kappa}) =
  \frac{\tan^{-1}\rho_{12}}{\pi\kappa}$. Thus the denominator in `(09042021_1009)` should be
  $\pi\kappa$ rather than $2\pi\kappa$ (as is correctly used later in `(09042021_1021)` at line
  2035).
- **Formalization**: `probSubleadingCorrelator_symmetricTriplet_zero` in
  `TripletCollinearAndPotts.lean`.
- **Lean counterexample**: `probSubleadingCorrelator_symmetricTriplet_zero_ne_halved` in
  `TripletCollinearAndPotts.lean`.

### 5. Sec. 3.4, Potts Triplet Formulas `(29012021_1239)` and `(29012021_1254)` (`multipoint.tex`, lines 2009–2012, 2019–2020)

- **Printed formulas**:
  - In `(29012021_1239)` (lines 2009–2012), the displayed right-hand side carries the opposite
    overall sign on all four terms relative to substituting
    $\langle\sigma_c\rangle_a = \frac{q\delta_{ac}-1}{q-1}M$ into `(29012021_1804)`. Specifically,
    since $\langle\sigma_c\rangle_a - \langle\sigma_c\rangle_b = \frac{qM}{q-1}(\delta_{ac}-\delta_{bc})$
    and $\langle\sigma_c\rangle_a + \langle\sigma_c\rangle_b = \frac{M}{q-1}[q(\delta_{ac}+\delta_{bc})-2]$,
    the leading `-` signs in `(29012021_1804)` make the $\mathcal{Y}$ and $\operatorname{erf}$ terms
    negative (not positive) and the $\mathcal{K}$ and constant terms positive (not negative).
  - In the boundary-color specialization $c = b \ne a$ of `(29012021_1254)` (lines 2019–2020), where
    $\delta_{ac} - \delta_{bc} = -1$, the $q^2(q-2)\mathcal{K}(\eta,\tau)$ and $(q-2)^3$ terms are
    printed with `-` signs instead of `+` signs; in particular, at $x = 0$ and $q = 3$, the printed
    `(29012021_1254)` evaluates to $-\frac{M^3}{64}(9\mathcal{K}(0,\tau) + 1) < 0$, whereas the
    exact specialization gives $+\frac{M^3}{64}(9\mathcal{K}(0,\tau) + 1) > 0$.
- **Lean repairs**: `tripletCorrelator_potts` and `tripletCorrelator_potts_boundary` in
  `TripletCollinearAndPotts.lean`.
- **Lean counterexamples**: `tripletCorrelator_potts_ne_negated` and
  `tripletCorrelator_potts_boundary_ne_alt_signs` in `TripletCollinearAndPotts.lean`.

### 6. Sec. 4.1, Equation `(11042021_1928)` (`multipoint.tex`, line 2085)

- **Printed formula**:
  $\langle\sigma(x,y)\rangle_{-+} = M\operatorname{erf}(\chi) + \frac{M}{mR}\bigl[\frac{2}{3} +
  4f_2(1+\tau^2)\bigr]\chi\mathrm{e}^{-\chi^2} + \mathcal{O}(R^{-2})$.
- **Issue**: From `(A008)` (line 2072) and `(A007b)` (line 2079), the $\chi\mathrm{e}^{-\chi^2}$
  contributions in both $\Lbag Q_1\Rbag$ and $A_1(y)\partial_x P_1(x,y)$ (line 2096) carry the
  prefactor $\frac{1}{\sqrt{\pi}\kappa^2}$ (where $\kappa = \sqrt{1-\tau^2}$), which is omitted
  in `(11042021_1928)`. The $O(R^{-1})$ term should read
  $\frac{M}{\sqrt{\pi}\kappa^2 mR}\bigl[\frac{2}{3} + 4f_2(1+\tau^2)\bigr]\chi\mathrm{e}^{-\chi^2}$.
- **Formalization**: `isingMagOrderInvR`, `isingMagOrderInvR_eq_spectral`, and
  `isingMagOrderInvR_eq_prob` in `IsingMagnetization.lean`.
- **Lean counterexample**: `isingMagOrderInvR_ne_omitted_prefactor` in
  `ErrataCounterexamples.lean`.

### 7. Appendix A: Precision Matrix Index Bound, `N_n`, `(30012021_0947)`, `(30012021_0950)`, and Normalization Check (`multipoint.tex`, lines 2414, 2471, 2477–2478, 2485, 2504)

- **Printed formulas**:
  1. Line 2414 writes $(\mathsf{B})_{ij} = 0$ for $j \ge i + 1$, colliding with line 2413
     ($(\mathsf{B})_{ij} = -2^{-1}(\tau_i - \tau_j)^{-1}$ for $j = i + 1$); the zero branch applies
     for $j \ge i + 2$.
  2. Line 2471 prints
     $N_n = \frac{1}{(2\pi)^{n/2}\sqrt{\det\mathsf{R}}} \prod_{j=1}^n (\sqrt{2}\kappa_j)$, and lines
     2477–2478 (`(30012021_0947)`) and line 2485 (`(30012021_0950)`) likewise place $\kappa_j$ in
     the numerator ($\prod_{j=1}^n \sqrt{2}\kappa_j$ and $\prod_{j=1}^n \sqrt{2}\kappa_j/\lambda$).
     Because $(\det\mathsf{R})^{-1/2}$ already carries $\prod_{j=1}^n \kappa_j$ in the numerator,
     both $N_n$ and the Jacobian $u_j = \sqrt{2} x_j / (\lambda\kappa_j)$ require
     $\prod_{j=1}^n (\sqrt{2}/\kappa_j)$ in `N_n` and $\prod_{j=1}^n \frac{\sqrt{2}}{\lambda\kappa_j}$
     in $P_n$ (as printed in the main text). With $\kappa_j$ in the numerator, integrating the
     printed $P_n$ over $\mathbb{R}^n$ yields $\prod_{j=1}^n \kappa_j^2 \neq 1$ whenever any
     $y_j \ne 0$, contradicting the normalization integral at line 2504.
  3. Line 2477 (`(30012021_0947)`) prints $\mathrm{e}^{-\bm{\chi}^T\cdot\mathsf{R}\cdot\bm{\chi}}$
     instead of $\mathrm{e}^{-\bm{\chi}^T\cdot\mathsf{R}^{-1}\cdot\bm{\chi}}$ (since
     $B_n = \bm{\chi}^T \mathsf{U}\mathsf{B}\mathsf{U}\bm{\chi} = \bm{\chi}^T\mathsf{R}^{-1}\bm{\chi}$).
- **Lean repairs**: `precisionMatrixB` and `precisionMatrixB_mul_inv` in `StripGeometry.lean`;
  `passageProb`, `passageProb_eq_normFactor_exp`, `spectralFunctional_one_eq_passageProb`, and
  `integral_passageProb_eq_one` in `StripKernel.lean`; `normFactorN_eq_det_corrMatrix` and
  `passageProb_eq_prod_div_kappa_mul_gaussianPDF` in `ErrataCounterexamples.lean`.
- **Lean counterexamples**: `precisionMatrixB_superdiag_ne_zero`,
  `precisionMatrixB_zeroed_superdiag_mul_inv_ne_one`, `normFactorN_ne_kappa_num`,
  `chi_mulVec_corrMatrix_ne_quadFormB`, `spectralFunctional_one_ne_exp_chi_corrMatrix`,
  `passageProb_ne_kappa_num`, `spectralFunctional_one_ne_kappa_num`, and
  `integral_printedPassageProb_ne_one` in `ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *Multipoint correlation functions at phase separation. Exact results from field theory*
- **Author(s)**: Alessio Squarcini
- **Copyright**: Copyright © 2021 Alessio Squarcini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.05073 (`arXiv:2104.05073v1`); DOI: https://doi.org/10.1007/JHEP11(2021)096; arXiv hep-th (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes, under standard Lean axioms with zero custom axioms and zero
`sorry` placeholders, all mathematical theorems, definitions, identities, limits, derivatives, and
explicit low-dimensional / model-specific evaluations in `arXiv:2104.05073v1`
(`multipoint.tex`, Sections 2–4 and Appendices A–B):

* **Strip geometry, Gaussian bridge matrices & passage probabilities**: partition function & surface
  tension limit `Σ_{ab} = m`, `StripConfig n`, tridiagonal precision matrix `precisionMatrixB`,
  explicit inverse `invPrecisionMatrixB`, determinant, positive definiteness, Brownian-bridge
  correlation matrix `bridgeCorrMatrix` with Markov property, Gaussian evaluation of the `(n+1)`-fold
  rapidity functional `spectralFunctional`, identification with `passageProb`, heat-kernel ratio
  (`brownianHeatKernel`), Brownian bridge covariance (`brownianBridge`), normalization, and
  marginalization.
* **Cluster functions, clustering & `R → ∞` phase averaging**: multivariate Gaussian CDFs, block
  functions `blockFun`, `n`-body cluster polynomials `clusterPoly`, sign-indicator integrals, sharp
  `x_j → ±∞` limits, all-ones orthant matrix limits, low-dimensional `arcsin`/`erf`/`owensT`
  identities, full `n`-point spin correlator `spinCorrelator`, Theorem `clusteringGn`, and the
  `R → ∞` limit `(⟨σ⟩_a^n + ⟨σ⟩_b^n) / 2`.
* **Principal-value rapidity integrals & `O(R⁻¹/²)` probabilistic matching**: unrescaled coordinate
  propagator scaling, `n`-pole & `(n-1)`-pole principal-value limits (`Real.sineIntegral`), mixed
  horizontal partial derivatives `mixedPartialX`, `O(R⁻¹/²)` connected and full spin corrections,
  circle and diamond block diagrams, sharp-profile matching `A_{ab}^{(σ_k)} = c_{ab}^{(σ_k)} / m`,
  and exact `n = 1, 2, 3` explicit expressions.
* **Triplet correlations & Ising / Potts specializations**: symmetric triplet `g_3(x, y)` via `𝒴`,
  `𝒦`, `erf`, and `owensT`, repaired interface pair correlator, `τ = 1/3` reduction, collinear
  leading and `O(R⁻¹/²)` formulas, `y ≪ R` power-law bound, transverse `x`-derivative, Ising, and
  `q`-state Potts boundary and non-boundary specializations (`q → 2` continuity limit).
* **Order `R⁻¹` corrections, probabilistic breakdown & stress-tensor correlators**: low-rapidity
  Ising form-factor expansion (`Complex.coth`), `O(R⁻¹)` Ising magnetization `isingMagOrderInvR` and
  `A_1(τ) ∂_x P_1` matching, `O(R⁻¹)` parallel pair correlator breakdown iff `M ≠ 0` and `f_2 ≠ 0`,
  and leading/subleading stress-tensor trace & mixed spin/stress-tensor correlators.
* **Formalization notes counterexamples**: explicit genuine-carrier disproofs on `StripConfig` for all
  mathematical discrepancies identified in `arXiv:2104.05073v1` (documented in `## Formalization Notes`).

Note on physical context: the non-perturbative 2D Euclidean QFT boundary-state / multi-kink
operator formalism (`|B_{ab}⟩`, `|K_{ab}(θ)⟩`) in Sec. 2.0 and Sec. 4.3 motivates the concrete
integral kernels, form-factor Laurent expansions, and finite-size series analyzed in the paper;
the formalization takes those explicit spectral kernels, form-factor expansions, and Brownian-bridge
functionals as its starting mathematical objects and proves all mathematical consequences rigorously
under standard Lean axioms.

## Module Map

Root umbrella module: `Papers/arxiv_2104_05073.lean` (exports all 16 leaf modules below).

| Module | Contents & Theorems | Source Correspondence (`arXiv:2104.05073v1`) |
| --- | --- | --- |
| `StripGeometry.lean` | Strip scales, `StripConfig`, `tauAug`, `deltaTau`, `precisionMatrixB`, `invPrecisionMatrixB`, inverse/det/PosDef | Sec. 2 (`(05)`–`(2008)`), Sec. 2.1, App. A (`(30012021_0936)`) |
| `ClusterFunctions.lean` | `gaussianCDF`, `blockFun`, `clusterPoly`, `residualPoly`, sign-indicator expectations, sharp `x_j → ±∞` limits | Sec. 2.2 (`def_block_functions`, `thm_cluster_functions`, `lemma`, `thm_clustering`) |
| `OrthantAndLowDim.lean` | All-ones matrix `𝕁_n`, orthant continuity, bivariate/trivariate Gaussian orthants (`arcsin`, `erf`, `owensT`) | Sec. 2.5 (`(10042021_0935)`–`(10042021_1021)`), App. B.1 |
| `StripKernel.lean` | `bridgeCorrMatrix`, Markov property, `spectralFunctional`, `quadFormB`, `normFactorN`, `passageProb`, heat-kernel & Brownian-bridge covariance, unit normalization, marginalization, `stripClusterFun` | Sec. 2.1, Sec. 2.2, Sec. 2.5, App. A (`(30012021_0848)`–`(30012021_0950)`) |
| `PrincipalValueBridge.lean` | `coordPropagatorU` scaling, orthant integral representation, Gaussian domination, `mixedPartialX`, single-coordinate derivatives | Sec. 2 (`(12)`), Sec. 2.1, Sec. 3.1–3.3 |
| `SpinCorrelators.lean` | Subset restrictions, `spinConnectedCorrelator`, `spinCorrelator`, `n = 1, 2, 3` formulas, Theorem `clusteringGn`, `R → ∞` phase average, subleading & probabilistic definitions | Sec. 2.1, Sec. 2.3–2.5 (`(29012021_1001)`–`(10042021_0935)`), Sec. 3.1–3.3 |
| `IsingMagnetization.lean` | Rapidity Gaussian moments, `isingFormFactor` Laurent bound, `Q_{-1}`/`Q_1`, `isingMagOrderInvR`, `A_1(τ) ∂_x P_1` matching | Sec. 4.1 (`(A008)`–`(11042021_1928)`) |
| `IsingPairBreakdown.lean` | `isingPairKernelINeg2`/`I0`, parallel pair geometry, `B(η, τ)` & `E(η, τ)` identities, `O(R⁻¹)` breakdown iff `M ≠ 0` and `f_2 ≠ 0` | Sec. 4.2 (`(12012021_1658)`, `(12012021_1703)`) |
| `StressTensorCorrelators.lean` | `stressConnectedCorrelator`, `stressCorrelatorSubleading`, `mixedSpinStressLeading` | Sec. 4.3 (`(18012021_1500)`, `(30012021_1618)`, `(30012021_1614)`) |
| `RapidityPrincipalValue.lean` | `pvClusterIntegral`, `pvSubleadingIntegral`, `Real.sineIntegral` evaluations, `ε → 0⁺` principal-value limits | Sec. 2.1 (`(14012021_1631)`, `(05012021_1653)`), Sec. 3.1 (`(07012021_0909)`), Sec. 3.3 |
| `SubleadingCorrections.lean` | `mixedPartialX` on `spinCorrelator`, `O(R⁻¹/²)` `spinConnectedSubleading` & `spinCorrelatorSubleading` (`n = 1, 2, 3`), `n = 2` clustering limits, repaired `(1610)` sign | Sec. 3.1 (`(29012021_1117)`), Sec. 3.2 (`(08042021_1125)`–`(08042021_1121)`) |
| `ProbabilisticMatching.lean` | `circleBlockDiagram`, `diamondBlockDiagram`, leading & `O(R⁻¹/²)` probabilistic matching, mixed partials on subleading correlators | Sec. 3.3 (`(29012021_1613)`–`(08042021_0949)`) |
| `TripletSpecialFunctions.lean` | `tripletCorrRho`, `tripletRatioR`, `tripletFunY`, `tripletFunK`, Owen `T` derivative & Gaussian integral identities | Sec. 3.4 (L1908–1935), App. B.1 |
| `TripletCorrelations.lean` | `tripletCorrelator`, repaired `interfacePairCorrelator`, `τ = 1/3` reduction, collinear formula, `y ≪ R` asymptotics, `∂_x g_3` | Sec. 3.4 (`(29012021_1804)`–`(08042021_1153)`), App. B.1–B.2 |
| `TripletCollinearAndPotts.lean` | Collinear `O(R⁻¹/²)` formula, repaired `(09042021_1009)`, Ising & `q`-state Potts formulas (repaired `(29012021_1239)`/`(29012021_1254)`), `q → 2` limit, collinear Potts `O(R⁻¹/²)` | Sec. 3.4 (`(09042021_1009)`–`(09042021_1021)`), App. B.2 (`(08042021_2254)`) |
| `ErrataCounterexamples.lean` | Genuine-carrier counterexamples & amended identities for Lemma `lemma`, `(11042021_1928)`, and App. A formulas | Sec. 2.2, Sec. 4.1, App. A |
