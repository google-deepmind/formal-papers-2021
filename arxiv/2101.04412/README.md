# Quantum Confinement in $\alpha$-Grushin Planes (`arXiv:2101.04412v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantum confinement in $\alpha$-Grushin planes*
- **Author(s)**: Eugenio Pozzoli
- **Copyright**: Copyright © 2021 Eugenio Pozzoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04412 (`arXiv:2101.04412v1`); Mathematical Challenges of Zero-Range Physics, Springer-INdAM series vol. 42, page 229-238 (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Eugenio Pozzoli, *Quantum confinement in
$\alpha$-Grushin planes* (`arXiv:2101.04412v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All geometric structures, unbounded operators, and compiled results of Sections 1–4 are formalized
faithfully:

- **Section 1 (Grushin manifolds)**: the smooth warped-product Riemannian manifold
  $M_\alpha = (\mathbb{R}^+ \times \mathbb{R}, \mathrm{d}x^2 + x^{-2\alpha}\,\mathrm{d}y^2)$,
  its Gaussian curvature $K_\alpha(x) = -\alpha(\alpha+1)/x^2$, Riemannian volume measure
  $x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y$, minimal Laplace–Beltrami operator $\Delta_\alpha$ on
  $C_c^\infty(M_\alpha) \subset L^2(M_\alpha)$, unitary gauge transformation $U_\alpha$, partial
  Fourier transform $\mathcal{F}_2$, and unitarily equivalent Schrödinger operator $A_\alpha$.
- **Section 2 (Constant-fiber direct integral scheme)**: fiber operators $A_\alpha(\xi)$ on
  $C_c^\infty(\mathbb{R}^+) \subset L^2(\mathbb{R}^+)$, direct integral operator
  $B_\alpha = \int_\mathbb{R}^\oplus \overline{A_\alpha(\xi)}\,\mathrm{d}\xi$, **Theorem 1**
  (all four parts), and **Theorem 2**.
- **Section 3 (Compactification of $M_\alpha$)**: the cylindrical Riemannian manifold
  $\widetilde{M}_\alpha = (\mathbb{R}^+ \times S^1, g_\alpha)$, minimal Laplace–Beltrami operator
  $\widetilde{\Delta_\alpha}$, unitary decomposition into $\ell^2(\mathbb{Z}; L^2(\mathbb{R}^+))$,
  operators $\widetilde{A_\alpha}$, $\widetilde{A_\alpha(k)}$, $\widetilde{C_\alpha}$,
  $\widetilde{B_\alpha}$, closure equalities
  $\overline{\widetilde{C_\alpha}} = \overline{\widetilde{A_\alpha}} = \widetilde{B_\alpha}$,
  **Lemma 1**, **Remark 1**, and **Theorem 3**.
- **Section 4 (Quantum confinement on $M_\alpha$)**: Weyl limit-point / limit-circle essential
  self-adjointness criterion on $(0, \infty)$ proved directly from first principles in
  `PaperLib.Analysis.Spectral.TitchmarshWeyl`, explicit fundamental solution pairs and Wronskians
  across all four regimes of $(\alpha, \xi)$, five-regime fiber classification, **Theorem 4**
  (for both $A_\alpha$ and $\Delta_\alpha$), the measure-zero $\xi = 0$ phenomenon for
  $\alpha \in (-3, -1)$, and concrete witnesses / domain non-vacuity.

## Module Map

### Paper Modules (`Papers/arxiv-2101.04412/`)

- `Papers/arxiv-2101.04412/Defs.lean`: Section 1 metric matrix $g_\alpha(x)$, volume density
  $\omega_\alpha(x) = x^{-\alpha}$, Gaussian curvature $K_\alpha(x)$, Laplace–Beltrami and fiber
  Sturm–Liouville differential expressions, unitary gauge multiplier $U_\alpha$, intertwining
  identity (`grushinFiberDiffExpr_grushinGaugeMap`), and weighted-to-unweighted $L^2$ equivalence.
- `Papers/arxiv-2101.04412/OperatorSchemes.lean`: Section 2 abstract operator closure and
  double-adjoint steps of Theorem 2 (`isEssentiallySelfAdjoint_iff_isSelfAdjoint_extension`),
  Section 3 finitely-supported algebraic direct sum operator `algDirectSumOp` on
  $\ell^2(\mathbb{Z}; H)$, componentwise deficiency subspace characterization, and Remark 1
  (`ae_eq_zero_of_finite_support_real`).
- `Papers/arxiv-2101.04412/HilbertDeficiency.lean`: cardinal Hilbert dimension `hilbertDim`,
  deficiency indices `hilbertDeficiencyIndexPlus` / `hilbertDeficiencyIndexMinus`, invariance under
  unitary conjugation and closure, and cardinal additivity for algebraic direct sums.
- `Papers/arxiv-2101.04412/FiberSolutions.lean`: Section 4 explicit fundamental solution pairs
  $(\psi_1, \psi_2)$ of the reduced ODE (Equation (6)) and gauge-transformed solutions
  $(\phi_1, \phi_2)$ of the fiber Sturm–Liouville ODE across all four regimes of $(\alpha, \xi)$,
  with exact Wronskians and linear independence on $(0, \infty)$.
- `Papers/arxiv-2101.04412/EndpointClassification.lean`: Section 4 weighted
  $L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ and $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$
  integrability criteria, limit-point / limit-circle classification across all five $\alpha$-regimes,
  continuous-frequency a.e. characterization, and discrete-frequency characterization.
- `Papers/arxiv-2101.04412/GrushinManifold.lean`: smooth warped-product Riemannian manifold
  $M_\alpha$ (`GrushinPlane α`), exact scalar and Gaussian curvature
  (`gaussianCurvature_grushinPlane`), Riemannian volume measure
  (`map_grushinPlaneToHalfPlane_riemannianVolume`), and geometric Laplace–Beltrami formula
  (`laplaceBeltrami_grushinPlane`).
- `Papers/arxiv-2101.04412/GrushinOperators.lean`: $L^2$ spaces on $M_\alpha$, weighted half-plane,
  flat half-plane, and $L^2(\mathbb{R}; L^2(\mathbb{R}^+))$, test-function density, unitary gauge
  isometry $U_\alpha$ (`grushinGaugeEquiv`), and partial Fourier equivalence $\mathcal{F}_2$
  (`grushinPartialFourierEquiv`).
- `Papers/arxiv-2101.04412/GrushinDifferential.lean`: minimal Laplace–Beltrami operator
  $\Delta_\alpha$ (`grushinLaplaceBeltramiOp`), Schrödinger operator $A_\alpha$
  (`grushinSchrodingerOp`), 1D fiber operators $A_\alpha(\xi)$ (`grushinFiberOp`), and direct
  integral operator $B_\alpha$ (`grushinDirectIntegralOp`).
- `Papers/arxiv-2101.04412/GrushinSliceFourier.lean` and
  `Papers/arxiv-2101.04412/GrushinDirectIntegralInclusion.lean`: slicewise partial Fourier
  intertwining, operator inclusion $A_\alpha \le B_\alpha$, formal symmetry, and closability.
- `Papers/arxiv-2101.04412/DirectIntegralScheme.lean`: **Theorem 1**
  (`theorem_1_directIntegral`) and **Theorem 2**
  (`isEssentiallySelfAdjoint_grushinSchrodingerOp_iff`,
  `isEssentiallySelfAdjoint_grushinLaplaceBeltramiOp_iff_ae_fiber`).
- `Papers/arxiv-2101.04412/FiberWeylBridge.lean`: equivalence between Weyl's half-line limit-point
  conditions in `PaperLib.Analysis.Spectral.TitchmarshWeyl` and the Section 4 classification
  (`isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint`).
- `Papers/arxiv-2101.04412/QuantumConfinement.lean`: five-regime fiber essential self-adjointness
  classification, **Theorem 4** (`theorem_4_quantumConfinement`,
  `theorem_4_quantumConfinement_manifold`), measure-zero $\xi = 0$ remark for $\alpha \in (-3, -1)$,
  concrete witnesses for $\alpha \in \{1, 0, -1, -2, -3\}$, and non-vacuity.
- `Papers/arxiv-2101.04412/CylinderManifold.lean`, `Papers/arxiv-2101.04412/CylinderFourier.lean`,
  and `Papers/arxiv-2101.04412/CylinderOperators.lean`: compactified cylinder $\widetilde{M}_\alpha$,
  local Riemannian isometry from $M_\alpha$, volume measure, geometric Laplace–Beltrami operator
  $\widetilde{\Delta_\alpha}$, unitary gauge and circle Fourier decomposition into
  $\ell^2(\mathbb{Z}; L^2(\mathbb{R}^+))$, and operators $\widetilde{A_\alpha}$,
  $\widetilde{A_\alpha(k)}$, $\widetilde{C_\alpha}$, $\widetilde{B_\alpha}$.
- `Papers/arxiv-2101.04412/CylinderConfinement.lean`: closure equalities
  $\overline{\widetilde{C_\alpha}} = \overline{\widetilde{A_\alpha}} = \widetilde{B_\alpha}$,
  **Lemma 1** (`lemma_1_cylDeficiencyIndexPlus`,
  `lemma_1_cylDeficiencyIndexMinus`), **Theorem 3**
  (`theorem_3_cylQuantumConfinement`, `theorem_3_cylQuantumConfinement_manifold`), plane-vs-cylinder
  comparison on $(-3, -1)$, concrete witnesses, and non-vacuity.

### Reusable Library Additions (`PaperLib/Analysis/Spectral/TitchmarshWeyl/`)

- `PaperLib/Analysis/Spectral/TitchmarshWeyl/HalfLineSchrodinger.lean`: minimal 1D Schrödinger
  operator $T_0 = -\mathrm{d}^2/\mathrm{d}x^2 + V$ on $C_c^\infty((0, \infty))$ in
  $L^2((0, \infty))$ and distributional characterization of its deficiency subspaces.
- `PaperLib/Analysis/Spectral/TitchmarshWeyl/HalfLineAlternative.lean`: Weyl limit-point /
  limit-circle alternative at both singular endpoints $0^+$ and $+\infty$ for potentials
  $V \in L^1_{\mathrm{loc}}((0, \infty))$.
- `PaperLib/Analysis/Spectral/TitchmarshWeyl/HalfLineWeyl.lean`: Weyl's essential
  self-adjointness criterion (`TitchmarshWeyl.isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_iff`
  and `TitchmarshWeyl.isEssentiallySelfAdjoint_neg_posHalfLineSchrodingerOp_iff`) proved under
  standard Lean axioms, together with concrete witnesses ($V = 0$ and $V(x) = 3/(4x^2)$).

## Formalization Notes

1. **Gaussian curvature vanishing parameter values (`Quantum_confinement.tex:301`,
   `arXiv:2101.04412v1`)**: The source states that the Gaussian curvature
   $K_\alpha(x) = -\frac{\alpha(\alpha + 1)}{x^2}$ gives a degenerate Riemannian structure at the
   $y$-axis "for every $\alpha$ except for $\alpha = 0, 1$." For $x > 0$, $-\alpha(\alpha + 1)$
   vanishes at $\alpha = 0$ and $\alpha = -1$, whereas $K_1(x) = -2/x^2 \neq 0$. The counterexample
   and exact characterization are formalized in `Papers.arxiv_2101_04412.grushinCurvature_one_ne_zero`
   and `Papers.arxiv_2101_04412.grushinCurvature_eq_zero_iff`.

2. **Individual vs. joint $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ non-membership for the zero
   Fourier mode (`Quantum_confinement.tex:443`, `arXiv:2101.04412v1`)**: For $\xi = 0$ and
   $\alpha \neq -1$, the source states for the two fundamental solutions $\psi_1 = 1$ and
   $\psi_2(x) = x^{1+\alpha}$ that "$\psi_1, \psi_2 \notin L^2((1, \infty), \frac{1}{x^\alpha}\,\mathrm{d}x)$
   for every $\alpha \in \mathbb{R}$." Individually, $\psi_1 \in L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$
   iff $\alpha > 1$ and $\psi_2 \in L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ iff $\alpha < -3$,
   while neither belongs iff $\alpha \in [-3, 1]$. Since $\alpha > 1$ and $\alpha < -3$ are
   disjoint, $\psi_1$ and $\psi_2$ never *both* belong to $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$,
   so $\infty$ is always in the limit-point case as concluded at lines 445–446. The counterexample
   and exact statements are formalized in
   `Papers.arxiv_2101_04412.memWeightedL2NearInfty_const_one_two`,
   `Papers.arxiv_2101_04412.memWeightedL2NearInfty_zero_mode_neither_iff`, and
   `Papers.arxiv_2101_04412.not_memWeightedL2NearInfty_zero_mode_both`.
