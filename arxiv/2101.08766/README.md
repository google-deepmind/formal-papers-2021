# Supersymmetries in Non-Equilibrium Langevin Dynamics (`arXiv:2101.08766v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bastien Marguet, Elisabeth Agoritsas, Léonie Canet, and Vivien Lecomte,
*Supersymmetries in non-equilibrium Langevin dynamics* (`arXiv:2101.08766v4`, Physical Review E
104, 044120, 2021), verified **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Supersymmetries in non-equilibrium Langevin dynamics*
- **Author(s)**: Bastien Marguet, Elisabeth Agoritsas, Léonie Canet, Vivien Lecomte
- **Copyright**: Copyright © 2021 Bastien Marguet, Elisabeth Agoritsas, Léonie Canet, Vivien Lecomte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08766 (`arXiv:2101.08766v4`, updated 2021-10-20); DOI: https://doi.org/10.1103/PhysRevE.104.044120; Physical Review E 104, 044120 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All finite-dimensional stationary Fokker–Planck equivalences, supercommutative Grassmann field
calculations, Stratonovich Jacobian trace and time-sliced matrix determinant identities, first-order
$\mathrm{BRST}$ / $\mathrm{PS}_1$ / $\mathrm{PS}_2$ / $\mathrm{PS}_{\mathrm{OM}}$ supersymmetry
invariances, time-reversal dualities ($\mathrm{TR}_{1,2}$), correlated-noise extensions with
symmetric invertible diffusion matrix $D$, and the 1D periodic lattice KPZ stationarity and
discretization analysis are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

In the path-integral sections, Ward identities, Schwinger–Dyson equations, causal modified FDRs
(Eqs. 14–18, 29–30, and Sec. 7), and time-reversal dualities (Eqs. 23–28) are derived directly on
finite-dimensional discrete-time Berezin–Lebesgue Gaussian path integrals (`berezinIntegral`,
`pathIntegral`, and `pathExpectation` on `ComplexGrassmannAlgebra K` over `(h, k) : (Fin K → ℝ) ×
(Fin K → ℝ)`), via Grassmann–Gaussian determinant/adjugate formulas, coordinate integration by parts
(`IsHIBPAdmissible`, `IsKIBPAdmissible`), and block-triangular matrix inversion for causality,
together with unconditional non-vacuity and counterexample witnesses. Algebraic action identities in
[GrassmannActions.lean](Papers/arxiv_2101_08766/GrassmannActions.lean) and
[ActionDualities.lean](Papers/arxiv_2101_08766/ActionDualities.lean) hold over general
supercommutative $\mathbb{R}$-superalgebras. Continuum-space and continuous-time PDE/path-integral
limits beyond finite discrete-time grids (`Fin K`) and periodic lattices (`ZMod L`) are modeled
through their discrete counterparts.

## Module Structure

| Module | Mathematical Content |
| :--- | :--- |
| [FokkerPlanckStationary.lean](Papers/arxiv_2101_08766/FokkerPlanckStationary.lean) | Graham–Eyink decomposition (Eq. 3), stationary Fokker–Planck equivalence (Eq. 4), correlated-noise extension, and 2D rotational Ornstein–Uhlenbeck witness |
| [GrassmannActions.lean](Papers/arxiv_2101_08766/GrassmannActions.lean) | Noises, Fréchet operators, $S_{\mathrm{SUSY}}$, $S_{\mathrm{SUSY}}^\dagger$, $\mathbb{S}_{\mathrm{SUSY}}^\dagger$, $S_{\mathrm{OM}}$, $\mathbb{S}_{\mathrm{OM}}^\dagger$, $S_{\mathrm{MSR}}$, Jacobian trace & block-triangular determinant (Footnotes 3–4), and $\mathrm{BRST}$ / $\mathrm{PS}_{1,2}$ / $\mathrm{PS}_{\mathrm{OM}}$ invariances |
| [ActionDualities.lean](Papers/arxiv_2101_08766/ActionDualities.lean) | Eq. (19) Lagrangian and action bridge linking $S_{\mathrm{SUSY}}^\dagger$ and $\mathbb{S}_{\mathrm{SUSY}}^\dagger$, Eq. (13) $\mathrm{PS}_2$ variation and boundary theorem on $S_{\mathrm{SUSY}}^\dagger$, and self-contained 4D Banach superalgebra witness (`banachGrassmannActionWitness`) |
| [BerezinPathIntegral.lean](Papers/arxiv_2101_08766/BerezinPathIntegral.lean) | Complex Grassmann algebra `ComplexGrassmannAlgebra K`, Berezin top-form integral `berezinIntegral`, Wick determinant/adjugate Gaussian formulas (`berezinIntegral_exp_quadratic`, `berezinIntegral_conjGen_mul_gen_exp_quadratic`), and coordinate super-derivatives (`Superfield`, `AlgDiffAt`, `coordPartialAlg`, `dH`, `dK`, `dPsi`, `dPsiBar`) |
| [DiscreteSusyPathIntegral.lean](Papers/arxiv_2101_08766/DiscreteSusyPathIntegral.lean) | Berezin–Lebesgue integrals (`pathIntegral`, `pathExpectation`), coordinate IBP (`IsHIBPAdmissible`, `IsKIBPAdmissible`), `OddSuperderiv`, forward discrete SUSY weight `corrSusyWeight`, discrete `BRST` derivation `brstDerivDisc`, forward Ward and Schwinger–Dyson identities (`pathExpectation_brst_ward`, `pathExpectation_corrSchwingerDyson`), and forward Grassmann/response causality |
| [DiscreteAdjointPathIntegral.lean](Papers/arxiv_2101_08766/DiscreteAdjointPathIntegral.lean) | Adjoint factorized SUSY weight `corrAdjSusyWeight`, `PS₁` / `PS₂` odd superderivations (`corrPs1DerivDisc`, `corrPs2DerivDisc`), adjoint Ward identities (`pathExpectation_corrPs1_ward`, `pathExpectation_corrPs1_ward_mul_D`, `pathExpectation_corrPs2_ward`), block-triangular Grassmann causality (`adjoint_causal_grassmann_eq_zero`), and causal modified FDRs |
| [DiscreteTimeReversal.lean](Papers/arxiv_2101_08766/DiscreteTimeReversal.lean) | Forward–adjoint Onsager–Machlup bosonic bridge (`omWeight_bridge_bosonic`), exact Gaussian $k$-integration (`omWeight_gaussian_k_integral`, `omWeight_gaussian_k_linear_integral`), Grassmann time-reversal map (`trGrassmannLin`), Gaussian $k$-contour shifts (`tr_contour_shift_cexp`), forward–adjoint weight equivalence (`adjSusyBos_k_integral_eq_susyBos`), Grassmann correlator duality (`tr_berezin_grassmann_correlator`), and Gaussian IBP admissibility criteria |
| [WardIdentitiesTimeReversal.lean](Papers/arxiv_2101_08766/WardIdentitiesTimeReversal.lean) | Grassmann parameter left-cancellation and lifted expectation (`liftGrassmannExpectation`), Berezin–Lebesgue BRST & $\mathrm{PS}_{1,2}$ Ward identities (Eqs. 14–16), Schwinger–Dyson identity, block-triangular inverse causality (Footnote 6), causal modified FDRs (Eqs. 17–18), time-reversal transformations & dualities $\mathrm{TR}_{1,2}$ (Eqs. 23–28), and unconditional $K = 2$ witnesses |
| [CorrelatedNoise.lean](Papers/arxiv_2101_08766/CorrelatedNoise.lean) | Correlated white noise with symmetric invertible matrix $D$, $\mathrm{BRST}$, $\mathrm{PS}_{1,2}$, and $\mathrm{PS}_{\mathrm{OM}}$ invariances (Footnote 7), causal Berezin–Lebesgue modified FDRs (Eqs. 29–30), Schwinger–Dyson identity, and unconditional $K = 3$ witnesses |
| [LatticeKPZ.lean](Papers/arxiv_2101_08766/LatticeKPZ.lean) | 1D periodic lattice KPZ quasi-potential and driving force on `ZMod L`, orthogonality and divergence-freeness proofs, Gibbs stationarity, discrete Berezin–Lebesgue modified FDRs, and naive-discretization and $K = 6$ continuum-Laplacian-scaling counterexamples |
| [GaussianWitnessHelpers.lean](Papers/arxiv_2101_08766/GaussianWitnessHelpers.lean) | Reusable finite-dimensional Gaussian and Berezin integral evaluation lemmas (`diag_k_affine_int`, `fin2` / `fin3` and general `Fin K` integral and admissibility helpers for `IsHIBPAdmissible` / `IsKIBPAdmissible`) |
| [WitnessEvaluators.lean](Papers/arxiv_2101_08766/WitnessEvaluators.lean) | Concrete `Fin 3` correlated-noise evaluators (`fin3_witness_eval_ne_zero`, `fin3_witness_adj_hibp`), diagonal Gaussian moment helpers, and generic `Fin K` Jacobian and unit-adjoint evaluators (`linearInv_poly_cexp_int_and_eq`, `unitAdj_hibp`, `unitAdj_quad_ne_zero`) backing `CorrelatedNoise.lean`, `LatticeKPZ.lean`, and `ExteriorWardHelpers.lean` |
| [ExteriorWardHelpers.lean](Papers/arxiv_2101_08766/ExteriorWardHelpers.lean) | Canonical `realToComplexGrassmann` and `berezinPathFunctional` bridge, plus reusable $K = 2$ and $K = 3$ Gaussian evaluation and admissibility bundles backing `WardIdentitiesTimeReversal.lean` and `CorrelatedNoise.lean` |

## Formalization Notes

Two local statement discrepancies (with counterexamples and sharp repairs) and one implicit
boundary-term assumption made explicit in `KPZ_symmetries_short_8.tex` (`arXiv:2101.08766v4`) are
documented below:
- **Footnote 4 (`KPZ_symmetries_short_8.tex:690`)**: printed $\sum_t \det(\delta_{ij} - \Delta t\,\partial_j f_i[h])$ omits the $1/2$ Stratonovich factor and writes a sum instead of a product (`footnote4_literal_formula_counterexample`, repaired by `det_stratonovichGrassmannMatrix`).
- **Eq. (19) Grassmann boundary term (`KPZ_symmetries_short_8.tex:968–972`)**: the integration by parts $\int_0^{t_{\mathrm{f}}} \bar{\Psi}_i \partial_t \Psi_i\,dt = \int_0^{t_{\mathrm{f}}} \Psi_i \partial_t \bar{\Psi}_i\,dt$ implicitly assumes vanishing or periodic Grassmann boundary conditions; `factorizedAdjointSusyAction_eq_adjointSusyAction_add_sub` explicitly retains `+ ∑ i, (psiBar tf i * ψ tf i - psiBar 0 i * ψ 0 i)`.
- **Continuum KPZ Laplacian FDR (`KPZ_symmetries_short_8.tex:1462`)**: printed $\langle h_1 \partial_x^2 h_2 \rangle = T\langle h_1 \hat{h}_2 \rangle$ omits the $-\nu$ factor from $\partial_i \mathcal{H}[h]$ (`kpz_literal_laplacian_fdr_counterexample`, repaired by `kpz_modified_fdr_potential_of_causal` and `kpz_adjoint_modified_fdr_potential_of_causal`).

The notes below detail each adjustment against the compiled statements in
`KPZ_symmetries_short_8.tex` (`arXiv:2101.08766v4`, Bastien Marguet, Elisabeth Agoritsas, Léonie
Canet, and Vivien Lecomte, *Supersymmetries in non-equilibrium Langevin dynamics*). None affects the
paper's main supersymmetry, time-reversal, or KPZ stationarity results.

1. **Time-discretized Stratonovich Grassmann determinant** (`KPZ_symmetries_short_8.tex:690`,
   Footnote 4, `arXiv:2101.08766v4`):
   - **Compiled statement**: Starting from the block lower-triangular matrix
     $$M_{i,t';j,t} = \delta_{ij}(\delta_{t',t} - \delta_{t',t+\Delta t}) - \Delta t\,\partial_j f_i[h_{t'}]\frac{\delta_{t',t}+\delta_{t',t+\Delta t}}{2}$$
     (lines 677–685), line 690 states
     $$\det M = \sum_t \det(\delta_{ij} - \Delta t\,\partial_j f_i[h]).$$
   - **Discrepancy and repair**: For a block lower-triangular matrix over time slices, the
     determinant is the **product** over time slices of the diagonal block determinants rather than
     their sum, and at $t' = t$ the Stratonovich weight $\frac{\delta_{t',t} + \delta_{t',t+\Delta t}}{2}$
     yields a factor $\frac{1}{2}$ in front of $\Delta t$:
     $$\det M = \prod_{k} \det\!\left(\delta_{ij} - \frac{\Delta t}{2} J_{k,ij}\right).$$
   - **Lean verification**: Refuted in the literal printed form on $N = 2$, $\iota = \mathrm{Fin}\,1$,
     $\Delta t = 1$, $J_k = 1$ (where $\det M = (1 - 1/2)^2 = 1/4$ while the printed sum evaluates to
     $0$) by `Papers.arxiv_2101_08766.footnote4_literal_formula_counterexample` in
     [GrassmannActions.lean](Papers/arxiv_2101_08766/GrassmannActions.lean), and proved in exact form for arbitrary $N$ and
     $\iota$ by `Papers.arxiv_2101_08766.det_stratonovichGrassmannMatrix` under standard Lean
     axioms.

2. **Eq. (19) Grassmann integration-by-parts boundary term** (`KPZ_symmetries_short_8.tex:968–972`,
   Section "Structure of the extended SUSY", `arXiv:2101.08766v4`):
   - **Compiled statement**: In deriving $\mathbb{S}_{\mathrm{SUSY}}^\dagger = S_{\mathrm{SUSY}}^\dagger - \frac{1}{T}[\mathcal{H}[h]]_0^{t_{\mathrm{f}}}$, line 968 writes $\int_t \bar{\Psi}_i \partial_t \Psi_i = \int_t \Psi_i \partial_t \bar{\Psi}_i$ without boundary terms.
   - **Explicit boundary term**: Because $\bar{\Psi}_i$ and $\Psi_i$ anticommute in a supercommutative algebra, $\partial_t(\bar{\Psi}_i \Psi_i) = \bar{\Psi}_i \partial_t \Psi_i + (\partial_t \bar{\Psi}_i)\Psi_i = \bar{\Psi}_i \partial_t \Psi_i - \Psi_i \partial_t \bar{\Psi}_i$. Integrating over $[0, t_{\mathrm{f}}]$ therefore produces the Grassmann boundary difference $+\sum_i (\bar{\Psi}_i(t_{\mathrm{f}})\Psi_i(t_{\mathrm{f}}) - \bar{\Psi}_i(0)\Psi_i(0))$, which vanishes under periodic or homogeneous Grassmann boundary conditions.
   - **Lean verification**: Proved with the exact boundary term retained by
     `Papers.arxiv_2101_08766.factorizedAdjointSusyAction_eq_adjointSusyAction_add_sub` in
     [ActionDualities.lean](Papers/arxiv_2101_08766/ActionDualities.lean) under standard Lean
     axioms.

3. **Continuum KPZ Laplacian modified FDR scaling** (`KPZ_symmetries_short_8.tex:1462`,
   Section "KPZ equation and continuous space", `arXiv:2101.08766v4`):
   - **Compiled statement**: For the 1D KPZ dynamics with quasi-potential
     $\mathcal{H}[h] = \frac{\nu}{2}\sum_i (\nabla_i h)^2$ (line 1405), line 1462 states
     $$\langle h_1 \partial_x^2 h_2 \rangle = T \langle h_1 \hat{h}_2 \rangle \qquad (t_1 > t_2)$$
     as the KPZ specialization of Eq. (18) (line 922).
   - **Discrepancy and repair**: Because $\partial_i \mathcal{H}[h] = \nu (2h_i - h_{i+1} - h_{i-1})
     = -\nu (h_{i+1} - 2h_i + h_{i-1})$ contains the surface-tension factor $-\nu$, substituting
     $\partial_2 \mathcal{H}[h_2]$ into Eq. (18) yields
     $$\langle h_1 (-\nu \partial_x^2 h_2) \rangle = T \langle h_1 \hat{h}_2 \rangle \qquad (t_1 > t_2)$$
     (which also pairs consistently with line 1460 so their sum gives the Schwinger–Dyson identity
     for $\partial_t h - \nu \partial_x^2 h - \frac{\lambda}{2}(\partial_x h)^2$).
   - **Lean verification**: Refuted in the unscaled discrete form on an unconditional $K = 6$
     (`Fin 2 × ZMod 3`, $\nu = 2, T = 1$) discrete-time Berezin–Lebesgue Gaussian path-integral
     ensemble (with non-zero partition function $Z \neq 0$, non-zero two-time covariance,
     causal block-triangular adjoint matrix with non-zero determinant, vanishing causal Grassmann
     correlator for non-zero Grassmann fields, and non-zero FDR terms derived via
     `kpz_adjoint_modified_fdr_potential_of_causal`) by
     `Papers.arxiv_2101_08766.kpz_literal_laplacian_fdr_counterexample`, and proved with the exact
     $\nu$ factor by `Papers.arxiv_2101_08766.kpz_modified_fdr_potential_of_causal` and
     `Papers.arxiv_2101_08766.kpz_adjoint_modified_fdr_potential_of_causal` in
     [LatticeKPZ.lean](Papers/arxiv_2101_08766/LatticeKPZ.lean) under standard Lean axioms.
