# Non-Iterative Domain Decomposition for the Helmholtz Equation Using the Method of Difference Potentials (`arXiv:2103.12172`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Evan North, Semyon Tsynkov, and Eli Turkel, *"Non-iterative domain decomposition for the Helmholtz equation using the method of difference potentials"* (`arXiv:2103.12172v1`). All definitions and theorems live inside `namespace Papers.arxiv_2103_12172` and verify under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Non-iterative domain decomposition for the Helmholtz equation using the method of difference potentials*
- **Author(s)**: Evan North, Semyon Tsynkov, Eli Turkel
- **Copyright**: Copyright © 2021 Evan North, Semyon Tsynkov, Eli Turkel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12172 (`arXiv:2103.12172v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical formulations, finite-difference schemes, discrete potential operators, linear system constructions, asymptotic complexity bounds, analytical scattering benchmarks, and convergence results of `arXiv:2103.12172v1` under standard Lean axioms:

- **Continuous domain decomposition (Section 2)**: two-subdomain Poisson Dirichlet and Lions Robin transmission BVPs (`IsPoissonDirichletSol`, `IsTwoDomainPoissonSol`, `IsLionsPoissonSol`), Fourier sine modal contraction (`abs_lionsModeContraction_lt_one`) and geometric Schwarz convergence (`tendsto_lions_mode_iter`), resonant Dirichlet Helmholtz eigenmodes vs. Després complex Robin transmission subproblems (`p₁ = p₂ = i k`, `IsDespresLeftSubproblemSol.unique`, `IsDespresRightSubproblemSol.unique`), and continuous auxiliary problem uniqueness (`IsContinuousAuxProblemSol.unique`, `IsPaperAuxProblemSol.unique`).
- **Fourth-order compact Helmholtz & Sommerfeld stencils (Sections 3.1–3.2.1)**: nine-point compact operator `compactHelmholtzLHS` and five-point source stencil `compactHelmholtzRHS`, sixth-derivative Taylor remainder `O(h⁴)` consistency (`compactHelmholtz_truncation_isBigO`), fourth-order half-node Sommerfeld boundary operators `sommerfeldRight4` and `sommerfeldLeft4` (`sommerfeldRight4Z_isBigO`, `sommerfeldLeft4Z_isBigO`), DST-I decoupling (`dstOneMatrixC`), discrete Wronskian conservation (`discreteWronskian`), unconditional unique solvability (`horizModeOp_bijective`), and the discrete auxiliary Green operator `auxGreenOp`.
- **Difference potentials, extension, and Reznik convergence (Sections 3.2.2–3.2.3)**: grid sets `SubdomainGridSets`, collar separation (`IsCollaredGridSet`), difference potential `diffPotential` and Calderón boundary projection `calderonProj` (`calderonProj_idem`), discrete generalized Green's formula (`discrete_greens_formula`) and BEP equivalence (`discrete_bep_iff`), five-term Cauchy–Kovalevskaya equation-based extension `extOp = extOpHom + extOpInhom` (`extOp_error_isBigO`), unconditional uniform $\ell^\infty$ stability of `auxGreenOp` (`auxGreenOp_norm_le`), general `(p + 2)`-term Reznik convergence (`reznik_error_bound_of_order`), six-term extension `extOpHom6` yielding unconditional $\mathcal{O}(h^4)$ convergence (`reznik_diffPotential_paperBaseGridSets_fourth_order`), and conditional $\mathcal{O}(h^4)$ corollary for the five-term extension (`reznik_extOp_fourth_order_of_boundary_layer`).
- **Boundary series and multi-subdomain MDP systems (Sections 3.2.4–3.6)**: Chebyshev $L^2(\mathrm{measureT})$ basis `chebyshevSideBasis` and series uniqueness (`eqOn_sum_chebyshevSideBasis_Icc_iff`), base system $Q c = F$ (`subdomainBaseMatrix`, `bep_cauchySeries_iff_subdomainBaseMatrix_mulVec`), two-subdomain block/complete/eliminated systems (`twoDomainCompleteMatrix`, `twoDomainReducedMatrix`, `twoDomainCompleteReducedSolEquiv`), general $N$-subdomain congruent tilings (`SquareTiling`, `twoSquareTiling`, `ductTiling`, `squareGridTiling`, `blockLTiling`), wavenumber-sharing matrix reuse (`tileSubdomainBaseMatrix_eq_of_wavenumber_eq`, `card_distinctTileBaseMatrices_le_wavenumbers`), augmented and eliminated $N$-subdomain systems (`augmentedMultiDomain_iff_reducedMultiDomain`), economy QR least-squares existence and residual bounds (`IsEconomyQR`, `reducedMultiDomain_qr_residual_le`), and asymptotic complexity bounds (`globalFFTCost_le_mdpModelRate`, `mdpModelRate_le_globalDenseLUCost`).
- **Analytical benchmarks and formalization notes (Section 4 & Appendix A)**: `MultiDomainHelmholtzProblem` instantiations for Tables 1–5 and 7–12 (`table1SingleTileBenchmark` through `table12BlockLBenchmark`), piecewise-constant 2-, 4-, and $(N+2)$-subdomain analytical Fresnel scattering (`twoDomain_interface_iff_fresnel`, `existsUnique_scattering_amplitudes`, `existsUnique_table8_scattering`), dyadic self-convergence (`dyadicSelfDiffNorm_le_of_error_bound`), and formal disproofs/counterexamples with sharp repairs recorded in [Formalization Notes](#formalization-notes). Empirical MATLAB runtime timings and tabular floating-point outputs in Tables 1–12 are outside the scope of formal proof.

## Module Map

| Module | Summary |
| --- | --- |
| [`Papers.arxiv_2103_12172`](Papers/arxiv_2103_12172/) | Top-level entry module re-exporting all formalization modules |
| [`TransmissionFoundations`](Papers/arxiv_2103_12172/TransmissionFoundations.lean) | Planar rectangle geometry, Green's identity, Poisson Dirichlet & Lions BVPs |
| [`HelmholtzAuxProblem`](Papers/arxiv_2103_12172/HelmholtzAuxProblem.lean) | Lions modal contraction, Després subproblems, continuous AP uniqueness |
| [`PiecewiseHelmholtz`](Papers/arxiv_2103_12172/PiecewiseHelmholtz.lean) | Analytical 2/4/N-domain Fresnel scattering, smooth bump repair, dyadic convergence |
| [`CompactScheme`](Papers/arxiv_2103_12172/CompactScheme.lean) | Compact 9-point Helmholtz $O(h^4)$ consistency and Sommerfeld boundary stencils |
| [`SommerfeldConsistency`](Papers/arxiv_2103_12172/SommerfeldConsistency.lean) | Printed Sommerfeld disproof witness and repaired $O(h^4)$ consistency |
| [`SquareTilingSystem`](Papers/arxiv_2103_12172/SquareTilingSystem.lean) | Congruent square tilings, economy QR least-squares, complexity sandwich |
| [`DiscreteAuxSolver`](Papers/arxiv_2103_12172/DiscreteAuxSolver.lean) | DST-I decoupling, discrete Wronskian bijectivity, `auxGreenOp` |
| [`CauchyKovalevskayaJets`](Papers/arxiv_2103_12172/CauchyKovalevskayaJets.lean) | Normal Taylor remainder and Cauchy–Kovalevskaya normal derivative jets |
| [`EquationExtension`](Papers/arxiv_2103_12172/EquationExtension.lean) | Four-sided square extension `extOp = extOpHom + extOpInhom`, $O(h^5)$ accuracy |
| [`GridPotentialDefs`](Papers/arxiv_2103_12172/GridPotentialDefs.lean) | Grid sets `SubdomainGridSets`, `diffPotential`, `calderonProj`, base matrix defs |
| [`DifferencePotentials`](Papers/arxiv_2103_12172/DifferencePotentials.lean) | Collar geometry, $P_\gamma^2 = P_\gamma$, generalized Green's formula, BEP equivalence & untruncated-RHS note |
| [`AuxGreenStability`](Papers/arxiv_2103_12172/AuxGreenStability.lean) | Unconditional uniform $\ell^\infty$ stability of `auxGreenOp` via DMP & Wronskian Gronwall |
| [`ReznikConvergence`](Papers/arxiv_2103_12172/ReznikConvergence.lean) | General $(p+2)$-term and sixth-term $\mathcal{O}(h^4)$ Reznik convergence theorems |
| [`BoundarySeriesSystem`](Papers/arxiv_2103_12172/BoundarySeriesSystem.lean) | Chebyshev orthogonal series, base $Q c = F$ equivalence, printed base-matrix disproofs |
| [`TwoDomainMDP`](Papers/arxiv_2103_12172/TwoDomainMDP.lean) | Two-subdomain coupling, Robin/jump series equivalences, bijective elimination |
| [`MultiDomainMDP`](Papers/arxiv_2103_12172/MultiDomainMDP.lean) | $N$-subdomain assembly, wavenumber reuse, elimination, QR/RHS reuse & residuals |
| [`BenchmarkConfigurations`](Papers/arxiv_2103_12172/BenchmarkConfigurations.lean) | Multi-subdomain problem carrier and Tables 1–5, 7–12 benchmark verifications |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2103_12172'
```

## Formalization Notes

This section documents printed typographical slips, notational omissions, boundary-sharpness conditions, and figure-versus-prose discrepancies in Evan North, Semyon Tsynkov, and Eli Turkel, *"Non-iterative domain decomposition for the Helmholtz equation using the method of difference potentials"* (`arXiv:2103.12172v1`, `EvanNorth-elsevier.tex`), together with the formal counterexample theorems, sharpness lemmas, and repaired formulations proved under standard Lean axioms in `Papers.arxiv_2103_12172`.

### 1. Fourth-Order Sommerfeld Auxiliary Boundary Conditions (``, ``)

- **Compiled location**: `EvanNorth-elsevier.tex`, Section 3.2.1 (``), Equations `` and `` (lines 469–481).
- **Printed statement**: The discrete fourth-order Sommerfeld boundary equations at $x = 1.1$ and $x = -1.1$ print $(u_{M,n} - u_{M-1,n}) / h$ inside the $\pm i k (\cdots)$ half-node evaluation term instead of $u_{M - 1/2, n}$ (respectively $(u_{1,n} - u_{0,n}) / h$ instead of $u_{1/2, n}$), and print the higher-order normal/tangential correction weights as $-1/(6h)$, $-k^2 h / 24$, and $1/2$ instead of $+1/(24h)$, $+k^2 h / 24$, and $1/8$ from the cited Britt–Tsynkov–Turkel fourth-order compact Sommerfeld derivation.
- **Disproof & Counterexample**: In `Papers/arxiv_2103_12172/SommerfeldConsistency.lean`, `sommerfeldCounterexample` constructs a smooth ($C^\infty$) function on $\Omega_0 = (-1.1, 1.1)^2$ at wavenumber $k = 13$ that satisfies the continuous homogeneous Dirichlet boundary conditions on $y = \pm 1.1$ (`sommerfeldCounterexample_top_bottom_bc`), the continuous Sommerfeld boundary conditions on $x = \pm 1.1$ (`sommerfeldCounterexample_sommerfeld_bc`), and $(\Delta + k^2) u = 0$ on the outer strips $|x| \ge 3/5 = 0.6$ (`sommerfeldCounterexample_source_zero_outer`). As $h \to 0^+$, `printedSommerfeldRightZ_tendsto_counterexample` proves that the verbatim printed stencil (`printedSommerfeldRightZ`) converges to $169 - 13 i \neq 0$ instead of $0$, and `not_isBigO_printedSommerfeldRightZ_counterexample` rules out both convergence to $0$ and $\mathcal{O}(h^4)$ consistency.
- **Sharp Repair**: Replacing the printed terms by the half-node Britt–Tsynkov–Turkel weights yields `sommerfeldRight4Z` and `sommerfeldLeft4Z` (`Papers/arxiv_2103_12172/CompactScheme.lean`), proved $\mathcal{O}(h^4)$-consistent in `sommerfeldRight4Z_isBigO` and `sommerfeldLeft4Z_isBigO` (`Papers/arxiv_2103_12172/SommerfeldConsistency.lean`) and unconditionally uniquely solvable via DST-I and discrete Wronskian conservation in `auxGreenOp` (`Papers/arxiv_2103_12172/DiscreteAuxSolver.lean`).

### 2. Omitted Interior Restriction in the Discrete BEP and Green's Formula (``, ``)

- **Compiled location**: `EvanNorth-elsevier.tex`, Section 3.2.2 (``), Equations `` (line 555) and `` (line 560).
- **Printed notation**: Whereas `` (line 545) explicitly writes $\mathcal{L}^{(h)} w|_{\mathbb{M}^+}$ to truncate the source input to $\mathbb{M}^+$, equations `` and `` write $P_\gamma \xi_\gamma + \mathrm{Tr}^{(h)} \mathcal{G}^{(h)} g = \xi_\gamma$ and $u = P_{\mathbb{N}^+} \xi_\gamma + \mathcal{G}^{(h)} g$ without writing the restriction $g|_{\mathbb{M}^+}$ explicitly, even though `g` is specified on $\mathbb{M}_0 = \mathbb{M}^+ \cup \mathbb{M}^-$.
- **Formal check & counterexample**: In `Papers/arxiv_2103_12172/DifferencePotentials.lean`, `untruncated_bep_counterexample` (instantiated on the benchmark auxiliary grid `paperBaseGridSets (11 / 10) 64` at $k = 13$ in `untruncated_bep_counterexample_paperBaseGridSets_64`) exhibits an interior-grid source $g : \mathrm{Fin}\,M \times \mathrm{Fin}\,N \to \mathbb{C}$ satisfying $g|_{\mathbb{M}^+} = 0$ such that $u = 0$ ($\xi_\gamma = 0$) solves $(\mathcal{L}^{(h)} u)|_{\mathbb{M}^+} = g|_{\mathbb{M}^+}$ and satisfies the restricted BEP, whereas applying $\mathcal{G}^{(h)}$ to the un-restricted $g$ produces nonzero values in both $P_\gamma 0 + \mathrm{Tr}^{(h)} \mathcal{G}^{(h)} g \neq 0$ and $(P_{\mathbb{N}^+} 0 + \mathcal{G}^{(h)} g)|_{\mathbb{N}^+} \neq 0$.
- **Formalization**: Making the intended restriction `truncInt G.Mplus g` explicit restores exact two-sided BEP equivalence (`discrete_bep_iff`), generalized Green's representation (`discrete_greens_formula`), and unique interior reconstruction (`eq_diffPotential_add_auxGreenOp_of_sol`).

### 3. Omitted Homogeneous Superscript in the Base Matrix Formula (``)

- **Compiled location**: `EvanNorth-elsevier.tex`, Section 3.2.5 (``), Equation `` (lines 707–708).
- **Printed notation**: Immediately after `` (line 698) writes $(P_\gamma - I_\gamma) \mathbf{Ex}^{(H)} \mathbf{\Psi}_j^{(k)}$, Equation `` omits the superscript $^{(H)}$ and prints the columns of $Q$ as $(P_\gamma - I_\gamma) \mathbf{Ex}\, \mathbf{\Psi}_j^{(k)} = (P_\gamma - I_\gamma) (\mathbf{Ex}^{(H)} \mathbf{\Psi}_j^{(k)} + \mathbf{Ex}^{(I)} f)$.
- **Formal check & counterexample**: In `Papers/arxiv_2103_12172/BoundarySeriesSystem.lean`, `printedSubdomainBaseMatrix_mulVec` proves the affine shift identity $(Q_{\mathrm{printed}} - Q) c = (\sum_{\mathrm{idx}} c_{\mathrm{idx}}) \cdot (P_\gamma - I_\gamma)\mathbf{Ex}^{(I)} f$. Both `printedSubdomainBaseMatrix_counterexample` (on `paperBaseGridSets 3 5`, $f \equiv 1$, $k = 1$) and `printedSubdomainBaseMatrix_counterexample_paperBaseGridSets_64` (on `paperBaseGridSets (11 / 10) 64`, $k = 13$, with a $C^\infty$ compactly supported source $f$) show that without the superscript $^{(H)}$ one gets $Q_{\mathrm{printed}} \neq Q$, nonlinear dependence on $f$ ($Q_{\mathrm{printed}}(2f) \neq Q_{\mathrm{printed}}(f)$), and $Q_{\mathrm{printed}} c \neq Q c$ whenever $\sum c \neq 0$.
- **Formalization**: Using the intended homogeneous extension operator $\mathbf{Ex}^{(H)}$ from `` (`subdomainBaseMatrix` in `Papers/arxiv_2103_12172/GridPotentialDefs.lean`) yields the exact BEP equivalence `bep_cauchySeries_iff_subdomainBaseMatrix_mulVec` (`Papers/arxiv_2103_12172/BoundarySeriesSystem.lean`).

### 4. Cutoff Radius in the Smooth Bump Source (``)

- **Compiled location**: `EvanNorth-elsevier.tex`, Section 4.2 (``), Equation `` (line 1143).
- **Printed statement**: The bump source is written as $f(x, y) = \exp(-1 / (1/4 - (x^2 + y^2)))$ for $x^2 + y^2 < 1/2$ and $0$ otherwise. Because the denominator $1/4 - (x^2 + y^2)$ changes sign across $x^2 + y^2 = 1/4 < 1/2$, $f$ diverges to $+\infty$ as $x^2 + y^2 \to (1/4)^+$ inside $(-1, 1)^2$.
- **Disproof & Counterexample**: In `Papers/arxiv_2103_12172/PiecewiseHelmholtz.lean`, `printedBumpSource_unbounded_on_unitSquare` proves $\forall B \in \mathbb{R},\ \exists p \in (-1, 1)^2,\ B < f(p)$, and `not_continuousAt_printedBumpSource_half` and `not_continuousAt_printedBumpSource_inv_sqrt_two` prove discontinuity at $(1/2, 0)$ and $(1/\sqrt{2}, 0)$ inside $(-1, 1)^2$.
- **Sharp Repair**: Changing the cutoff condition from $x^2 + y^2 < 1/2$ to $x^2 + y^2 < 1/4$ yields `repairedBumpSource`, which is proved $C^\infty$, bounded ($0 \le f(p) \le e^{-4}$), and compactly supported inside $(-1, 1)^2$ in `Papers/arxiv_2103_12172/PiecewiseHelmholtz.lean`.

### 5. Two-Subdomain Reflection and Transmission Coefficients (``)

- **Compiled location**: `EvanNorth-elsevier.tex`, Appendix A (``), Equation `` (line 1287).
- **Printed statement**: Solving the linear interface system $1 + R = T$ (``) and $1 - R = (k_2 / k_1) T$ (``) is printed as $R = k_2 / (2 k_1) - 1/2$ and $T = k_2 / (2 k_1) + 1/2$.
- **Disproof & Counterexample**: In `Papers/arxiv_2103_12172/PiecewiseHelmholtz.lean`, `printedCoeffs_not_deriv_cond_of_pos_ne` proves $1 - R \neq (k_2 / k_1) T$ for all $k_1, k_2 > 0$ with $k_1 \neq k_2$, `not_differentiableAt_twoDomainWave_printedCoeffs` proves that `twoDomainWave` with the printed $(R, T)$ fails differentiability at $(0, y)$ for every $y \in \mathbb{R}$, and `benchmark_k5_k13_printedCoeffs_disproof` specializes this failure to the paper's benchmark jump $k_1 = 5$, $k_2 = 13$.
- **Sharp Repair**: Solving the linear system when $k_1 \neq 0$ and $k_1 + k_2 \neq 0$ yields the unique Fresnel coefficients $R = (k_1 - k_2)/(k_1 + k_2)$ and $T = 2 k_1 / (k_1 + k_2)$ (`twoDomain_interface_iff_fresnel`, `contDiff_one_twoDomainWave_iff_fresnel`, and flux conservation `fresnel_flux_conservation` in `Papers/arxiv_2103_12172/PiecewiseHelmholtz.lean`).

### 6. Sharpness of $p_1 + p_2 \neq 0$ for Lions' Robin Transmission Condition (``, ``)

- **Compiled location**: `EvanNorth-elsevier.tex`, Section 2.1 (``), lines 274–293 (``).
- **Printed statement & formalization**: The text states Lions' coupled Robin formulation for *"any pair of constants $(p_1, p_2) \in \mathbb{R}^2$"* without explicitly excluding $p_1 + p_2 = 0$. In `Papers/arxiv_2103_12172/TransmissionFoundations.lean`, `lions_interface_counterexample_of_add_eq_zero` constructs $C^\infty$ harmonic functions $u_1, u_2$ on $\mathbb{R}^2$ satisfying both Robin transmission conditions whose values disagree along the interface $\Sigma$ whenever $p_1 + p_2 = 0$, while `lions_interface_iff` and `isLionsPoissonSol_iff_isTwoDomainPoissonSol` establish equivalence with Cauchy continuity under the sharp condition $p_1 + p_2 \neq 0$.

### 7. Table 11 Wavenumber Profile vs. Prose Reference (``, ``)

- **Compiled location**: `EvanNorth-elsevier.tex`, Section 4.2 (``), line 1196 and Figure `` (`figs/domains/k_profile.png`, line 1213).
- **Discrepancy & formalization**: Line 1196 specifies wavenumbers *"assigned as in Figure~\ref{fig:k_profile}"* and remarks that $Q^{(i,*,*)}$ matrices computed earlier for $k = 5, 13,$ and $20$ can be reused; however, Figure `` assigns the nine distinct values $k = 7, 10, 13$ (bottom row), $15, 18, 20$ (middle row), and $21, 25, 28$ (top row), so $13$ and $20$ appear while $5$ does not (the bottom-left tile has $k = 7$). In `Papers/arxiv_2103_12172/BenchmarkConfigurations.lean`, `table11UniqueSquare3Benchmark` follows Figure `` directly, and `table11UniqueSquare3Benchmark_k_profile_vs_prose` verifies the exact 9-element set `{7, 10, 13, 15, 18, 20, 21, 25, 28}`, membership of `13` and `20`, and non-membership of `5`.
