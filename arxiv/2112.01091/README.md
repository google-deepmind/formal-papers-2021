# arXiv:2112.01091 — Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary Reservoirs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Angèle Bouley and Claudio Landim, *"Thermodynamics of nonequilibrium
driven diffusive systems in mild contact with boundary reservoirs"* (`arXiv:2112.01091v2`,
compiled source `main.tex`, 0 figures), published in *Journal of
Statistical Physics* (2022) under the title *"Thermodynamics of Nonequilibrium Driven Diffusive
Systems in Mild Contact with Boundary Reservoirs"*.

## Source & Attribution

- **Title**: *Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary Reservoirs*
- **Author(s)**: Angèle Bouley, Claudio Landim
- **Copyright**: Copyright © 2022 Angèle Bouley, Claudio Landim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01091 (`arXiv:2112.01091v2`, `arXiv:2112.01091`); DOI: https://doi.org/10.1007/s10955-022-02948-w; Journal of Statistical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Statement discrepancies repaired**: Five local domain or algebraic discrepancies found in
  the compiled `arXiv:2112.01091v2` TeX (KMP `\mathscr{M}^{\mathrm{bd}}` domain, `f_\lambda`
  domain, nearest-neighbor `\mathfrak{A}_\lambda` prefactor, `\delta\mathscr{H}^{\mathrm{bd}}_\lambda / \delta\rho`,
  and zero-range boundary coincidence quotient) are each accompanied by a formal counterexample
  theorem and the repaired theorem in Lean 4; see [Formalization Notes](#formalization-notes).
* **Open problems noted in the source**: Appendix C notes that uniqueness of solutions to the 1D
  KMP auxiliary PDE and a rigorous large deviations derivation for KMP are open, and Appendix D
  notes that rigorous large deviations and an explicit quasi-potential formula remain open for
  non-reversible boundary exclusion. In Lean, the corresponding variational and PDE theorems
  (`solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE`,
  `kmp_solvesHamiltonJacobi_of_solvesKMPAuxPDE`, `renormalizedExcessWork_relaxation_eq_quasiPotential`)
  prove every claim stated in the paper under explicit PDE/trajectory regularity and solution
  hypotheses.

## Module Overview

### Shared Geometric Prerequisite

* [`PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/LipschitzGaussGreen/Identity.lean):
  exact Gauss–Green and scalar–vector Green integration by parts on bounded Lipschitz domains
  `Ω ⊆ EuclideanSpace ℝ (Fin d)`, `μHE[d - 1]` almost-everywhere identification of the reduced
  boundary with `frontier Ω`, and 1D open-interval endpoint specialization.

### Paper Modules (`Papers.arxiv_2112_01091`)

1. [`BoundaryHamiltonian`](Papers/arxiv_2112_01091/BoundaryHamiltonian.lean) (Section 3, eqs. (3.1)–(3.3), (3.8)–(3.9)):
   `DiffusiveMedium`, `IsDiffusiveMedium`, `HasEinsteinRelation`, `bdMomentExt`, `bdMoment`,
   `bdMomentDerivP`, `bdHamiltonian`, `IsEquilibriumBoundary`, and boundary Gâteaux derivatives.
2. [`BulkHamiltonian`](Papers/arxiv_2112_01091/BulkHamiltonian.lean) (Section 3, eqs. (3.4)–(3.7), (3.23)):
   macroscopic current `current` (eq. (3.6)), `bulkHamiltonian`, `hamiltonian`, quadratic-current
   form (eq. (3.23)), and bulk/total Gâteaux derivatives along `F` and `ρ`.
3. [`HamiltonEquations`](Papers/arxiv_2112_01091/HamiltonEquations.lean) (Section 3, eqs. (3.10)–(3.12)):
   `SolvesHamiltonEqs`, `SolvesHydrodynamicEq`, `solvesHamiltonEqs_zero_iff`,
   `IsStationaryProfile`, and `IsAttractorProfile`.
4. [`QuasiPotential`](Papers/arxiv_2112_01091/QuasiPotential.lean) (Section 3, eqs. (3.13)–(3.27)):
   `actionFunctional`, `quasiPotential`, `SolvesHamiltonJacobi`, `eqQuasiPotential`,
   `adjointHamiltonian`, `SolvesAdjointHydrodynamicEq`, `symmCurrent`, `antiSymmCurrent`, and the
   boundary current pairing relation (eq. (3.27)).
5. [`QuasiPotentialFormula`](Papers/arxiv_2112_01091/QuasiPotentialFormula.lean) (Section 4, eqs. (4.1)–(4.5), Remark 4.1):
   `HasScalarDiffusivity`, `SolvesAuxQuasiPotentialPDE`, `SolvesAuxQuasiPotentialPDEDiv`,
   `solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE`, `HasBoundaryCoincidenceRelation`, autonomous
   bulk reductions, and mild-contact current orthogonality (eq. (4.5)).
6. [`ClausiusInequality`](Papers/arxiv_2112_01091/ClausiusInequality.lean) (Section 5, eqs. (5.1)–(5.7)):
   `freeEnergyFunctional`, `workFunctional`, `bdTaylorFunctional`, `HasQuadraticBoundaryTaylor`,
   work-dissipation balance (eq. (5.7)), and finite-horizon Clausius inequality (eq. (5.2)).
7. [`EquilibriumTransformations`](Papers/arxiv_2112_01091/EquilibriumTransformations.lean) (Section 6, eqs. (6.1)–(6.3), part 1):
   infinite-horizon `totalWork`, equilibrium dissipation vanishing, work-dissipation balance
   `totalWork_eq_freeEnergy_diff_add_dissipation` (eq. (6.2)), `totalWork_ge_freeEnergy_diff`, and
   strict irreversibility.
8. [`EquilibriumExcessWork`](Papers/arxiv_2112_01091/EquilibriumExcessWork.lean) (Section 6, eqs. (6.4)–(6.5), part 2):
   slow-time rescaling `rescaleTime`, quasi-static limit `tendsto_totalWork_quasiStatic_equilibrium`,
   `excessWork`, and `excessWork_relaxation_eq_eqQuasiPotential` (eq. (6.5)).
9. [`LinearRobinQuasiStatic`](Papers/arxiv_2112_01091/LinearRobinQuasiStatic.lean) (Section 6, witness):
   non-vacuity witness `quasiStatic_equilibrium_nonvacuous` via a spatially inhomogeneous 1D
   linear-Robin cosine-eigenmode protocol on `(0, 1)`.
10. [`NonequilibriumTransformations`](Papers/arxiv_2112_01091/NonequilibriumTransformations.lean) (Section 7, eqs. (7.1)–(7.6)):
    stationary housekeeping dissipation, `renormalizedWork`, `totalRenormalizedWork`, infinite-horizon
    Clausius inequality `clausius_inequality_renormalizedWork`, quasi-static optimality, and
    `renormalizedExcessWork_relaxation_eq_quasiPotential`.
11. [`MicroscopicBoundary`](Papers/arxiv_2112_01091/MicroscopicBoundary.lean) (Section 2, eqs. (2.1)–(2.17)):
    single-site generator `microGenerator`, `expFamilyMeasure`, `meanDensity`, `microBdMoment`,
    Donsker–Varadhan bound, nearest-neighbor/exclusion/zero-range/KMP evaluations, `relFreeEnergy`,
    `microActionTerm`, reversible derivatives, and local domain/algebraic repairs with counterexamples.
12. [`ZeroRangeMicroscopic`](Papers/arxiv_2112_01091/ZeroRangeMicroscopic.lean) (Appendix A, part 1):
    microscopic zero-range generator `zrGen`, `zrProdWeight`, `SolvesZREllipticEq`, product measure
    invariance `zrGen_invariant_of_solvesZREllipticEq`, and Gibbs representation.
13. [`ZeroRangeModel`](Papers/arxiv_2112_01091/ZeroRangeModel.lean) (Appendix A, eqs. (A.1)–(A.8), part 2):
    `zeroRangeMedium`, boundary reversibility, repaired boundary coincidence
    `zr_hasBoundaryCoincidenceRelation` and `zr_coincidence_prefactor_discrepancy_counterexample`,
    `zr_solvesHamiltonJacobi_stationary`, and Poisson nonequilibrium witnesses.
14. [`ExclusionModel`](Papers/arxiv_2112_01091/ExclusionModel.lean) (Appendix B, eqs. (B.1)–(B.4)):
    microscopic exclusion generator `exclGen`, Bernoulli product stationarity, `exclusionMedium`,
    1D auxiliary ODE `SolvesExclAuxODE`, `excl_solvesHamiltonJacobi_of_solvesExclAuxODE`, and
    linear nonequilibrium profile `exclStationaryProfile`.
15. [`KMPMicroscopic`](Papers/arxiv_2112_01091/KMPMicroscopic.lean) (Appendix C, part 1):
    microscopic KMP generator `kmpGen` and product exponential reversibility/stationarity
    (`kmpGen_symmetric`, `kmpGen_stationary`).
16. [`KMPModel`](Papers/arxiv_2112_01091/KMPModel.lean) (Appendix C, eqs. (C.1)–(C.5), Remark 4.2, part 2):
    `kmpMedium`, full `(-ρ⁻¹, τ⁻¹)` boundary moment (eq. (C.3)), refutation
    `kmp_not_hasBoundaryCoincidenceRelation` (Remark 4.2), equivalence between the 1D KMP
    auxiliary PDE and dual PDE, and `kmp_solvesHamiltonJacobi_of_solvesKMPAuxPDE`.
17. [`NonreversibleExclusionModel`](Papers/arxiv_2112_01091/NonreversibleExclusionModel.lean) (Appendix D, eq. (D.1)):
    range-`ℓ` boundary exclusion generator `nonrevExclGen`, explicit `ℓ = 2` non-invariant rate
    `cL_ex`, `nonrevExclMedium`, factorization of two-point boundary moments, and refutation of
    `IsEquilibriumBoundary` and the Clausius boundary Taylor rewrite.

## Verification

```bash
lake build PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
lake exe runLinter --no-build PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
lake exe module-system Papers.arxiv_2112_01091 PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
lake exe axioms --module Papers.arxiv_2112_01091
lake exe axioms --module PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
```

## Formalization Notes

All counterexamples and sharp repaired identities below are compiled and proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) against
`main.tex` (`arXiv:2112.01091v2`).

### 1. Convergence Domain of the KMP Boundary Moment (eq. (C.3))

* **Source location**: `main.tex`, Section 2 (The boundary Hamiltonian subsection) and Appendix C,
  eq. (C.3) (`arXiv:2112.01091v2`).
* **Printed statement**: $\mathscr{M}^{\mathrm{bd}}_{\lambda, \rho} : (0, \tau^{-1}) \to \mathbb{R}$,
  with $\mathscr{M}^{\mathrm{bd}}_{\lambda, \rho}(p) = \infty$ for $p \notin (0, \tau^{-1})$.
* **Discrepancy**: Under $m_{\Xi(\rho)} = \mathrm{Exp}(\rho^{-1})$ and $r_\lambda(\cdot, dy) =
  \mathrm{Exp}(\tau^{-1})(dy)$, the integrand $e^{p(y - x)} = e^{-px} e^{py}$ is product-integrable
  if and only if $-p < \rho^{-1}$ and $p < \tau^{-1}$, i.e., $p \in (-\rho^{-1}, \tau^{-1})$. In
  particular, $p = 0$ and the stationary test point $p = f'(\rho) - \lambda = -\rho^{-1} + \tau^{-1}$
  for $\rho > \tau$ lie inside $(-\rho^{-1}, \tau^{-1})$ and give finite values matching eq. (C.3),
  whereas $(0, \tau^{-1})$ excludes $p \le 0$ and incorrectly predicts $+\infty$ at $p = 0$ and
  $p = -1/2$.
* **Repaired theorems**: `Papers.arxiv_2112_01091.kmp_integrable_exp_sub_iff`,
  `Papers.arxiv_2112_01091.kmp_microBdMoment_eq`,
  `Papers.arxiv_2112_01091.kmp_bdMomentExt_eq_top_iff`
  (`Papers/arxiv_2112_01091/MicroscopicBoundary.lean`); and
  `Papers.arxiv_2112_01091.kmpMedium_integrable_exp_iff`,
  `Papers.arxiv_2112_01091.kmp_bdMoment_eq`,
  `Papers.arxiv_2112_01091.kmpMedium_bdMomentExt_eq_top_iff`
  (`Papers/arxiv_2112_01091/KMPModel.lean`).
* **Counterexample**: `Papers.arxiv_2112_01091.kmp_bdMomentExt_discrepancy_counterexample`
  (`Papers/arxiv_2112_01091/MicroscopicBoundary.lean`), proving that at $\lambda = -1$ ($\tau = 1$)
  and $\rho = 1$, $p = 0$ and $p = -1/2$ lie outside $(0, 1)$ yet satisfy
  $\mathscr{M}^{\mathrm{bd}}_{-1, 1}(p) < \infty$.

### 2. Supremum Domain in the Relative Free Energy `f_\lambda(\rho)`

* **Source location**: `main.tex`, Section 2 (Equilibrium free energy and pressure subsection,
  around eqs. (2.9)–(2.10)) (`arXiv:2112.01091v2`).
* **Printed statement**:
  $$f_\lambda(\rho) := \sup_{\theta \in \Lambda} \big\{ \theta \rho - \log E_{m_\lambda}[e^{\theta \mathfrak{x}}] \big\}.$$
* **Discrepancy**: Using $E_{m_\lambda}[e^{\theta\mathfrak{x}}] = Z(\lambda + \theta) / Z(\lambda)$
  requires $\lambda + \theta \in \Lambda$, not $\theta \in \Lambda$. For the KMP exponential
  family where $\Lambda = (-\infty, 0)$, taking $\sup_{\theta \in (-\infty, 0)}$ gives $0$ at
  $\lambda = -1$, $\rho = 2$, whereas the true Legendre formula
  $f_\lambda(\rho) = [\Xi(\rho) - \lambda]\rho - \log(Z(\Xi(\rho))/Z(\lambda))$ equals
  $1 - \log 2 \ne 0$.
* **Repaired theorems**: `Papers.arxiv_2112_01091.relFreeEnergy`,
  `Papers.arxiv_2112_01091.relFreeEnergy_eq`,
  `Papers.arxiv_2112_01091.hasDerivAt_relFreeEnergy`
  (`Papers/arxiv_2112_01091/MicroscopicBoundary.lean`).
* **Counterexample**: `Papers.arxiv_2112_01091.kmp_relFreeEnergy_domain_counterexample`
  (`Papers/arxiv_2112_01091/MicroscopicBoundary.lean`), proving that for $m_{-1} = \mathrm{Exp}(1)$
  and $\rho = 2$, the unshifted supremum over $\theta \in (-\infty, 0)$ equals $0 \ne 1 - \log 2$.

### 3. Missing Factor `\kappa` in the Nearest-Neighbor Boundary Taylor Functional `\mathfrak{A}_\lambda`

* **Source location**: `main.tex`, Section 2 (The functional $\mathfrak{A}_\lambda$ subsection,
  following eq. (2.12)) (`arXiv:2112.01091v2`).
* **Printed statement**:
  $$\mathfrak{A}_\lambda(\rho, p) = C_\lambda(\rho)[e^p - 1 - p] + A_\lambda(\rho)[e^{-p} - 1 + p].$$
* **Discrepancy**: Equation (2.12) defines $\mathfrak{A}_\lambda$ with the boundary coupling prefactor
  $\kappa$, which is omitted in the nearest-neighbor display immediately following eq. (2.12).
* **Repaired theorem**: `Papers.arxiv_2112_01091.microActionTerm_nearestNeighbor`
  (`Papers/arxiv_2112_01091/MicroscopicBoundary.lean`), including the exact factor $\kappa$.
* **Counterexample**: `Papers.arxiv_2112_01091.nearestNeighbor_taylor_missing_kappa_counterexample`
  (`Papers/arxiv_2112_01091/MicroscopicBoundary.lean`), verifying inequality at
  $\kappa = 2, C = 1, A = 0, p = 1$.

### 4. Extraneous Factor `\mathfrak{x}` in `\delta \mathscr{H}^{\mathrm{bd}}_\lambda / \delta\rho`

* **Source location**: `main.tex`, Section 3 (Properties of the boundary Hamiltonian subsection,
  following eq. (3.9)) (`arXiv:2112.01091v2`).
* **Printed statement**:
  $$\frac{\delta \mathscr{H}^{\mathrm{bd}}_\lambda}{\delta \rho}(\rho, F) =
  \kappa\, \Xi'(\rho) \Big\{ \langle \mathfrak{x} e^{-p\mathfrak{x}}, \mathcal{L}_\lambda e^{p\mathfrak{x}} \rangle_{m_{\Xi(\rho)}}
  - A(\rho) \langle \mathfrak{x} e^{-p\mathfrak{x}}, \mathcal{L}_\lambda e^{p\mathfrak{x}} \rangle_{m_{\Xi(\rho)}} \Big\}.$$
* **Discrepancy**: Differentiating $Z(\Xi(\rho))^{-1}$ produces $-A(\rho) \langle e^{-p\mathfrak{x}},
  \mathcal{L}_\lambda e^{p\mathfrak{x}} \rangle_{m_{\Xi(\rho)}}$ without the factor $\mathfrak{x}$ inside
  the second inner product; with the extra $\mathfrak{x}$, the expression equals
  $\kappa \Xi'(\rho)(1 - A(\rho))\langle \mathfrak{x} e^{-p\mathfrak{x}}, \mathcal{L}_\lambda e^{p\mathfrak{x}} \rangle$,
  which disagrees with the true derivative whenever $\langle e^{-p\mathfrak{x}}, \mathcal{L}_\lambda e^{p\mathfrak{x}} \rangle \ne
  \langle \mathfrak{x} e^{-p\mathfrak{x}}, \mathcal{L}_\lambda e^{p\mathfrak{x}} \rangle$.
* **Repaired theorem**: `Papers.arxiv_2112_01091.hasDerivAt_kappa_mul_microBdMoment_rho`
  (`Papers/arxiv_2112_01091/MicroscopicBoundary.lean`).
* **Counterexample**: `Papers.arxiv_2112_01091.bernoulli_bdDerivRho_discrepancy_counterexample`
  (`Papers/arxiv_2112_01091/MicroscopicBoundary.lean`), proving on a symmetric Bernoulli($1/2$)
  two-state boundary model at $p = \log 2$ that the true derivative is $-3/4$ while the printed
  formula yields $-1/4$.

### 5. Prefactor in the Zero-Range Boundary Coincidence Quotient

* **Source location**: `main.tex`, Appendix A (`arXiv:2112.01091v2`).
* **Printed statement**:
  $$\frac{\Phi(\rho)}{\Phi(\rho) - \Phi(F)}
  \Big\{ e^\lambda \Big[ \frac{\Phi(\rho)}{\Phi(F)} - 1 \Big]
  + \Phi(\rho) \Big[ \frac{\Phi(F)}{\Phi(\rho)} - 1 \Big] \Big\} = e^\lambda - \Phi(F).$$
* **Discrepancy**: Since $d(\rho) = \sigma(\rho) = \Phi(\rho)$ and $\sigma(F) = \Phi(F)$, the
  left-hand side of eq. (4.3) carries the prefactor $\frac{\sigma(F)}{d(\rho) - d(F)} =
  \frac{\Phi(F)}{\Phi(\rho) - \Phi(F)}$, not $\frac{\Phi(\rho)}{\Phi(\rho) - \Phi(F)}$. The printed
  expression evaluates instead to $\frac{\Phi(\rho)}{\Phi(F)} (e^\lambda - \Phi(F))$.
* **Repaired theorems**: `Papers.arxiv_2112_01091.zr_boundary_coincidence_quotient`,
  `Papers.arxiv_2112_01091.zr_hasBoundaryCoincidenceRelation`
  (`Papers/arxiv_2112_01091/ZeroRangeModel.lean`).
* **Counterexample**: `Papers.arxiv_2112_01091.zr_coincidence_prefactor_discrepancy_counterexample`
  (`Papers/arxiv_2112_01091/ZeroRangeModel.lean`), proving on the Poisson zero-range process
  ($\Phi = \mathrm{id}$) at $\rho = 2, F = 1, \lambda = \log 3$ that the printed expression
  evaluates to $4 \ne 2 = e^\lambda - \Phi(F)$.
