# Berry-Chern monopoles and spectral flows (`arXiv:2110.13024v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pierre Delplace, *Berry-Chern monopoles and spectral flows*
(`arXiv:2110.13024v1`). Every mathematical model, calculation, topological index, Fredholm index,
spectral-flow theorem, appendix derivation, and repaired local source discrepancy in
`Berry-Chern_monopoles.tex` is formalized under standard Lean axioms.

## Source & Attribution

- **Title**: *Berry-Chern monopoles and spectral flows*
- **Author(s)**: Pierre Delplace
- **Copyright**: Copyright © 2021 Pierre Delplace (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13024 (`arXiv:2110.13024v1`); arXiv cond-mat.mes-hall (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and documentation are an AI-generated mathematical adaptation of the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Paper Modules (`Papers/arxiv_2110_13024/`)

Exported by `Papers/arxiv_2110_13024.lean` under `namespace Papers.arxiv_2110_13024`:

- `Defs.lean` — Spin-$S$ ($N = 2S$) generators `spinX`, `spinY`, `spinZ`, `spinPlus`, `spinMinus`,
  `spinDot`, Hermite–Schwartz states `hermiteSchwartzC` and `hermiteLpC`, bosonic ladder operators
  `annihilOp`, `createOp`, `scaledAnnihilOp`, `scaledCreateOp`, model Hamiltonians `dirac2DOp`,
  `dirac2DTildeOp`, `polaritonSymbol`, `polaritonOp`, `ezawaDiffOp`, `ezawaDiffAdjOp`, `ezawaOp`,
  `shallowWaterOp`, `shallowWaterU`, `ezawaMap`, spin-$1/2$ gauge spinors, `stateProjector`,
  `berryConnCoeff`, and `berryCurvCoeff`.
- `HermiteLadder.lean` — Canonical commutation relations `[a, a†] = Id`, exact ladder actions on
  `hermiteSchwartzC` and `dilatedHermiteSchwartzC`, and rescaled oscillator conjugation.
- `HermiteSobolev.lean` — Weighted Hermite–Sobolev Hilbert space `HermiteSobolev k` with
  continuous embedding into `L²(ℝ, ℂ)` and bounded bosonic power operators `bosonicAnnihilPow d`,
  `bosonicRightInv d`, and `bosonicCreatePow d`.
- `FredholmIndex.lean` — Exact kernel dimensions, surjectivity, Fredholmness, and Fredholm index
  `index (D^{2 m_S}) = 2 m_S d` (`index_ezawaComplexPow`) together with invariance under compact
  and finite-rank perturbations (`index_ezawaComplexPow_add_compact`).
- `SpinAndBerry.lean` — Full $\mathfrak{su}(2)$ commutation relations, Casimir eigenvalue
  $S(S+1)$, Pauli identification for $S = 1/2$, unitary spin rotations `spinRotU` and
  `spinRotUEuler`, eigenbasis diagonalization of $\mathbf{h}\cdot\hat{\mathbf{S}}$, and the
  intertwiner with `TauCeti.SU2.symPowerModel N`.
- `BerryCurvature.lean` — Cartesian and spherical spin-$1/2$ eigenstates, gauge transformations of
  Berry connection and curvature, gauge invariance of `stateProjector`, Hellmann–Feynman Kubo
  formula `hellmann_feynman_berryCurvCoeff`, zero-sum rule `sum_berryCurvCoeff_eq_zero`, and
  non-degeneracy witnesses.
- `StokesAndMonopole.lean` — Topological obstruction to a global continuous or smooth spin-$1/2$
  eigenstate on $S^2$ (`no_global_continuous_spinHalf_section`,
  `no_global_smooth_spinHalf_section`), hemisphere Stokes calculation giving $\mathcal{C}_\pm = \mp 1$
  (`stokes_spinHalf_chern_eq_neg_one`, `stokes_spinHalf_minus_chern_eq_pos_one`), and general
  spin-$S$ Berry curvature and Chern number $\mathcal{C}_{m_S} = -2 m_S$
  (`spinRotatedEulerState_berryCurvCoeff`, `spinRotatedEulerState_chernNumber_eq`).
- `DegreeAndWeyl.lean` — Smooth normalized sphere maps, Chern number as
  $-2 m_S \deg(\hat{h})$ (`chernNumber_normalizedSphereMap_eq_neg_two_mul_degree`), Cauchy–Riemann
  and Jacobian positivity for the degree-$d$ Ezawa map `ezawaMap d`, regular values and exact
  preimages on $S^2$, Brouwer degree $\deg(\hat{h}_d) = d$ (`ezawaSphereMap_degree_eXSphere`,
  `ezawaSphereMap_degree_eYSphere`), Chern number $\mathcal{C}_{m_S} = -2 m_S d$
  (`ezawa_chernNumber_eq`), Moyal star expansion to first order in $\varepsilon$ with Poisson
  bracket, and McCoy's Weyl-quantization identity (`weylPolyOp_mccoy`,
  `annihilOp_pow_eq_weylQuantizeValue`).
- `DiracWeylPolariton.lean` — Section 2 archetypal two-band models: 2D Dirac fermions with linear
  mass (`dirac2DOp_conj_diracSpinRotMatrix`, `dirac2DTildeOp_bulkState`,
  `dirac2DTildeOp_zeroMode`), 3D Weyl semimetal Landau levels in symmetric gauge
  (`piX_comm_piY`, `weylAnnihilOp_comp_weylCreateOp_sub`, `weyl3DOp_zeroMode`,
  `weyl3DOp_bulkState`), and the polariton-like toy model (`polaritonSymbol_det_eq_zero_iff`,
  `polaritonOp_flatMode_pos`, `polaritonOp_chiralMode_neg`, `polaritonOp_bulkMode_pos`,
  `polaritonOp_bulkMode_neg`).
- `SpectralFlow.lean` — Section 3.4 spectral-flow proof for $\hat{\mathcal{H}}_{\mathrm{op}}$:
  chiral symmetry `chiralParity_conj_ezawaOp`, orthogonal Fock-spin sector decomposition and
  $L^2$-completeness (`fockSpinSectorEquiv`, `sectorState_complete`), exact tridiagonal sector
  Hamiltonians (`ezawaOp_sectorState`), unpaired modes (`ezawaOp_unpairedMode`), continuity and
  Weyl-inequality asymptotics of eigenvalues as $\lambda \to \pm\infty$, and the full
  monopole–index–spectral-flow correspondence
  $\Delta\mathcal{N}_{m_S} = 2 m_S d = \mathrm{ind}(\mathcal{D}^{2 m_S}) = -\mathcal{C}_{m_S}$
  (`spectralFlow_eq_index_and_neg_chern`).
- `ShallowWaterAndErrata.lean` — Appendix A separable Wigner inversion (`wignerSymbol_weylKernel_sep`),
  Appendix B circle winding and sphere-area pullback degree formula
  (`degreeAtRegularValue_sphereNormMap_eq_integralTopForm`), Appendix C equatorial shallow-water
  unitary reduction to the $S = 1, d = 1$ model (`shallowWaterOp_conj_shallowWaterU`), Fredholm
  index $2$ (`shallowWater_fredholmIndex`), exact Kelvin and Yanai eigenstates
  (`shallowWaterOp_kelvinMode`, `shallowWaterOp_yanaiMode`), and standard-Lean-axioms disproofs
  of the Section 2.1–2.2 normalization discrepancies.
- `SourceErrata.lean` — Standard-Lean-axioms disproofs of the remaining minor typographical and
  normalization discrepancies across Sections 2.3–3.4 and Appendices A–C (detailed below in
  `## Formalization Notes`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Analysis/Microlocal/MoyalPolynomial.lean` — Polynomial Moyal star product
  `Analysis.Microlocal.moyalStar`, associativity, Weyl quantization `Analysis.Microlocal.weylPolyOp`
  matching `TauCeti.weylQuantizeValue`, homomorphism law `weylPolyOp_moyalStar`, and McCoy's
  identity `weylPolyOp_linear_pow`.
- `PaperLib/Geometry/Manifold/MappingDegree.lean` — Pullback integral formula for smooth
  mapping degree (`TauCeti.Manifold.Orientation.integralTopForm_mpullback_eq_degreeAtRegularValue_mul`),
  regular-value independence, surjectivity for nonzero degree, and explicit sphere/Fubini–Study
  volume integrals (`Geometry.Manifold.integralTopForm_fubiniStudyForm`,
  `Geometry.Manifold.integralTopForm_sphereAreaForm`,
  `Orientation.integralTopForm_sphereVolumeForm_two`,
  `Orientation.integralTopForm_sphereVolumeForm_one`).

## Notes on Source Figures

- Numerical plots (Haldane tight-binding spectra, polariton band plots, and numerical eigenvalue
  curves in Figures 1–10) illustrate the analytical models; all mathematical definitions,
  eigenvalue formulas, topological invariants, and index identities in the paper are formalized
  analytically.

## Formalization Notes

During formalization of `Berry-Chern_monopoles.tex` (`arXiv:2110.13024v1`), 18 minor local
typographical, sign, or normalization discrepancies were identified. In every case, the
underlying mathematical framework and main theorems remain completely sound under the sharp
correction; each literal compiled expression is disproved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and the repaired theorem and all downstream results are proved.

1. **Section 2.1 — Rescaled 2D Dirac energy at $n = 0$ (prose after Eq. (9), `Berry-Chern_monopoles.tex:248`)**:
   The text writes $\tilde{E}_0^\pm = \pm\sqrt{k_y^2 + 1}$ instead of $\pm\sqrt{\lambda^2 + 1}$ with
   $\lambda = \ell k_y / \sqrt{2}$ (silently setting $\ell^2 = 2$).
   `Papers.arxiv_2110_13024.erratum_L248_dirac_ground_energy_ne` proves the inequality for
   $k_y \ne 0, \ell^2 \ne 2$ and exhibits $c = 1, \beta = 1/4, \hbar = 1, k_y = 1$ ($\ell = 2,
   \lambda = \sqrt{2}$); `Papers.arxiv_2110_13024.dirac2DTildeOp_bulkState` and
   `Papers.arxiv_2110_13024.ezawaOp_one_one_bulkState` prove the exact spectrum
   $\pm\sqrt{\lambda^2 + n + 1}$.
2. **Section 2.2 — Symmetric-gauge 3D Weyl ladder operator (`Berry-Chern_monopoles.tex:332`, footnote 2)**:
   Footnote 2 writes $a = a_y - \mathrm{i} a_x$ at length $\ell_B$, omitting the $1/\sqrt{2}$
   prefactor and the $\sqrt{2}\ell_B$ length rescaling.
   `Papers.arxiv_2110_13024.erratum_L332_weyl_fn2_ccr_fails` proves $[a_{\mathrm{fn2}},
   a_{\mathrm{fn2}}^\dagger] = 2\,\mathrm{Id} \ne \mathrm{Id}$ for all $\hbar, e, B > 0$;
   `Papers.arxiv_2110_13024.weylAnnihilOp_eq_scaledAnnihilOpY_sub_I_mul_X` and
   `Papers.arxiv_2110_13024.weylAnnihilOp_comp_weylCreateOp_sub` prove
   $a_W = \frac{1}{\sqrt{2}}\bigl(a_y(\sqrt{2}\ell_B) - \mathrm{i} a_x(\sqrt{2}\ell_B)\bigr)$
   with $[a_W, a_W^\dagger] = \mathrm{Id}$.
3. **Section 2.3.4 — Cartesian negative-band spin-$1/2$ eigenvector (Eq. (23), `Berry-Chern_monopoles.tex:486`)**:
   The text prints the upper component of $|\psi_-\rangle$ as $\lambda_x + \mathrm{i} \lambda_y$
   instead of $\lambda_x - \mathrm{i} \lambda_y$.
   `Papers.arxiv_2110_13024.pauli_cart_typo_not_eigenvector` refutes the printed vector at
   $h = (0, 1, 0)$, and `Papers.arxiv_2110_13024.pauli_mulVec_spinHalfMinusCart` proves the
   corrected eigenvector identity.
4. **Section 2.3.5 — Practical Berry curvature formula (Eq. (41), `Berry-Chern_monopoles.tex:661`)**:
   The printed numerator ends with $\langle \psi_m | \partial_j H | \psi_m \rangle$ instead of
   $\langle \psi_m | \partial_j H | \psi_n \rangle$.
   `Papers.arxiv_2110_13024.erratum_L661_practical_berry_rhs_typo` evaluates the printed sum at
   $(\theta, \varphi) = (\pi/2, 0)$ for $H = \mathbf{n}\cdot\boldsymbol{\sigma}$, obtaining
   $0 \ne -1/2 = F_{\theta\varphi}$; `Papers.arxiv_2110_13024.hellmann_feynman_berryCurvCoeff`
   proves the exact Kubo formula.
5. **Section 2.3.5 — North-hemisphere gauge phase (Eq. (47), `Berry-Chern_monopoles.tex:692`)**:
   The text states $\chi = \pi$ rather than $\chi = \varphi$ for the north-gauge shift from
   $|\psi_S\rangle$ to $|\psi_N\rangle$. `Papers.arxiv_2110_13024.erratum_L692_north_gauge_chi_pi`
   proves that $\chi = \pi$ leaves $A_\varphi = \cos^2(\theta/2) \ne -\sin^2(\theta/2)$, whereas
   $\chi = \varphi$ yields $A_N = -\sin^2(\theta/2)$ and regularity at $\theta = 0$.
6. **Section 2.3.5 — Sign of the transition-function winding integral (Eq. (57), `Berry-Chern_monopoles.tex:736`)**:
   The text equates $(2\pi)^{-1}\int_0^{2\pi} (A_S - A_N)\,\mathrm{d}\varphi = 1$ with
   $-(2\pi\mathrm{i})^{-1}\int_0^{2\pi} \mathrm{e}^{-\mathrm{i}\varphi}\partial_\varphi(\mathrm{e}^{\mathrm{i}\varphi})\,\mathrm{d}\varphi$.
   `Papers.arxiv_2110_13024.erratum_L736_transition_sign` proves the printed right-hand side
   evaluates to $-1 \ne 1$, while `Papers.arxiv_2110_13024.stokes_spinHalf_chern_eq_neg_one` proves
   $\mathcal{C}_+ = -1$.
7. **Section 2.4.3 — Polariton symbol dispersion (`Berry-Chern_monopoles.tex:888`)**:
   The text prints $|2\gamma|^2$ under the square root instead of $|\gamma|^2$.
   `Papers.arxiv_2110_13024.erratum_L888_polariton_two_gamma` proves that for $\gamma \ne 0$ the
   printed frequency fails $\det(H_{\text{pol}} - \omega I) = 0$;
   `Papers.arxiv_2110_13024.polaritonSymbol_det_eq_zero_iff` proves the exact roots with
   $|\gamma|^2$.
8. **Section 2.4.3 — Polariton chiral/flat mode sign assignment (`Berry-Chern_monopoles.tex:889, 894`)**:
   The text swaps which sign of $\pm\beta y$ hosts the flat mode $\omega = \Omega$ vs. the chiral
   mode $\omega = c k_x$. `Papers.arxiv_2110_13024.erratum_L889_L894_polariton_sign_swap` proves
   that for $\beta > 0$, $+1$ hosts $(0, \phi_0)$ and $-1$ hosts $(\phi_0, 0)$, matching
   `Papers.arxiv_2110_13024.polaritonOp_flatMode_pos` and
   `Papers.arxiv_2110_13024.polaritonOp_chiralMode_neg`.
9. **Section 3.1.2 — Spin rotation matrix vs. Euler rotation (Eqs. (74)–(75), `Berry-Chern_monopoles.tex:1040–1041`)**:
   The text writes $U(\theta,\varphi) = \mathrm{e}^{-\mathrm{i}\varphi S_z}\mathrm{e}^{-\mathrm{i}\theta S_y}\mathrm{e}^{\mathrm{i}\varphi S_z}$
   (Eq. (72)) in $U^\dagger(\partial_\theta H)U = S_x$ and
   $U^\dagger(\partial_\varphi H)U = \sin\theta\,S_y$ (Eqs. (74)–(75)).
   `Papers.arxiv_2110_13024.erratum_L1040_spinRotU_vs_euler` refutes this at $(\theta,\varphi) =
   (0,\pi/2)$ and proves both identities identically for the 2-factor Euler rotation
   $V(\theta,\varphi) = \mathrm{e}^{-\mathrm{i}\varphi S_z}\mathrm{e}^{-\mathrm{i}\theta S_y}$;
   `Papers.arxiv_2110_13024.spinRotatedEulerState_chernNumber_eq` proves $\mathcal{C}_{m_S} = -2 m_S$.
10. **Section 3.3.1 — Sign of $h_y$ and preimage angles $\theta_p$ (Eqs. (102)–(103), `Berry-Chern_monopoles.tex:1324, 1328`)**:
    Under $\lambda_1 - \mathrm{i}\lambda_2 = r\mathrm{e}^{\mathrm{i}\theta}$ (`L1321`), the text
    prints $h_y = +2 r^d \sin(d\theta)$ and $\theta_p = \frac{\pi}{2d} + \frac{2\pi p}{d}$.
    `Papers.arxiv_2110_13024.erratum_L1324_L1328_ezawa_hy_and_thetap` proves
    $h_y = -2 r^d \sin(d\theta)$ and shows those $\theta_p$ map to $(0, -2, 0)$;
    `Papers.arxiv_2110_13024.ezawaSphereMap_preimage_eYSphere_iff` and
    `Papers.arxiv_2110_13024.ezawaSphereMap_degree_eYSphere` prove the exact preimages
    $-\frac{\pi}{2d} + \frac{2\pi p}{d}$ and $\deg(\hat{h}_d) = d$.
11. **Section 3.3.2 — Prefactor of $\mathcal{D}^{2 m_S}$ and $(\mathcal{D}^\dagger)^{2 m_S}$ (Eqs. (112)–(113), `Berry-Chern_monopoles.tex:1440, 1442`)**:
    The printed prefactor omits the accumulated spin-ladder factor and uses a length-$d$ product
    instead of the $2 m_S d$-fold bosonic ladder product for $d \ge 2$.
    `Papers.arxiv_2110_13024.erratum_L1440_L1442_prefactor` exhibits $(N, d) = (2, 1)$ and $(1, 2)$;
    `Papers.arxiv_2110_13024.index_ezawaComplexPow` proves the exact Fredholm index $2 m_S d$.
12. **Section 3.4 — Last off-diagonal entry $\gamma_{-S}$ of $H_n^{(2S+1)}$ (Eq. (122), `Berry-Chern_monopoles.tex:1576`)**:
    The bottom off-diagonal coupling is indexed as $\gamma_{-S}$, which vanishes identically, whereas
    the actual $(N-1, N)$ coupling is $\gamma_{-S+1}$.
    `Papers.arxiv_2110_13024.erratum_L1576_matrix_gamma_index` proves $\gamma_{-S} = 0$ and checks
    $(N, d, n) = (1, 1, 0)$ ($1 \ne 0$); `Papers.arxiv_2110_13024.ezawaOp_sectorState` proves the
    exact tridiagonal action.
13. **Section 3.4 — Number of zero components in unpaired ansatz (Eq. (130), `Berry-Chern_monopoles.tex:1667, 1685, 1694`)**:
    The text writes $2S - 1$ zero components instead of $2S$ for the $\tilde{E} = S\lambda$ modes.
    `Papers.arxiv_2110_13024.erratum_L1667_L1685_L1694_anzatz_index` proves there are $N = 2S$
    zero components ($N \ne N - 1$ for $N \ge 1$), and
    `Papers.arxiv_2110_13024.spectralFlow_eq_index_and_neg_chern` proves
    $\Delta\mathcal{N}_{m_S} = 2 m_S d$.
14. **Appendix A — Weyl transform integration variable (Eq. (131), `Berry-Chern_monopoles.tex:1827`)**:
    The integrand prints $\sigma\bigl(\frac{x+x'}{2}, p\bigr)$ with free $p$ instead of the integration
    variable $\xi$. `Papers.arxiv_2110_13024.erratum_L1827_weyl_transform_xi` proves a
    constant-in-$\xi$ symbol $\sigma \equiv p$ quantizes to scalar multiplication by $p \ne \hat{p}$;
    `Analysis.Microlocal.weylPolyOp_eq_weylQuantizeValue` proves exact agreement with
    `TauCeti.weylQuantizeValue` using $\xi$.
15. **Appendix A — Wigner inverse transform kernel evaluation (Eq. (136), `Berry-Chern_monopoles.tex:1846`)**:
    In the derivation of the inverse Wigner transform, the printed kernel substitution collapses
    diagonally as $\Sigma\bigl(\frac{x+x'}{2}, x - \frac{x-x'}{2}\bigr) =
    \Sigma\bigl(\frac{x+x'}{2}, \frac{x+x'}{2}\bigr)$ instead of preserving the off-diagonal
    difference $x - x'$.
    `Papers.arxiv_2110_13024.wignerTransform_l1846_counterexample` refutes this collapsed kernel
    formula on the symbol $\sigma(x, p) = \varphi_0(x)\,\varphi_1(p)$
    (`hermiteSchwartzC 0 q.1 * hermiteSchwartzC 1 q.2`) at $(0, 1)$, and
    `Papers.arxiv_2110_13024.wignerSymbol_weylKernel_sep` proves exact separable inversion.
16. **Appendix A — McCoy induction step (Eq. (151), `Berry-Chern_monopoles.tex:1909`)**:
    The $(1, 1)$ Moyal term omits the factor $\mathrm{i}\varepsilon/2$.
    `Papers.arxiv_2110_13024.erratum_L1909_mccoy_induction_term` proves the discrepancy
    $\mathrm{i}/2 - 1 \ne 0$ at $\varepsilon = \alpha = \beta = 1, m = 2$;
    `Papers.arxiv_2110_13024.moyalStar_linear_pow_right_step` and
    `Papers.arxiv_2110_13024.weylPolyOp_mccoy` prove the repaired induction step and McCoy's
    identity.
17. **Appendix B — Differential-form sign, wedge order, and factor $1/2$ (`Berry-Chern_monopoles.tex:1953, 1958, 2014, 2022`)**:
    The text prints $(-1)^{n+1}$ instead of $(-1)^{i-1}$ (`L1953`), $y\,\mathrm{d}z \wedge
    \mathrm{d}y$ instead of $y\,\mathrm{d}z \wedge \mathrm{d}x$ (`L1958`), $h_z\,\mathrm{d}h_y \wedge
    \mathrm{d}h_x$ instead of $h_z\,\mathrm{d}h_x \wedge \mathrm{d}h_y$ (`L2014`), and omits $1/2$
    in the unrestricted $(\alpha, \beta)$ sum (`L2022`).
    `Papers.arxiv_2110_13024.erratum_L1953_L1958_L2014_L2022_forms` disproves all four printed
    expressions, and `Papers.arxiv_2110_13024.degreeAtRegularValue_sphereNormMap_eq_integralTopForm`
    proves the exact Brouwer degree integral formula.
18. **Appendix C — Equatorial shallow-water rotated operator and Kelvin/Yanai modes (`Berry-Chern_monopoles.tex:2070, 2077, 2090, 2129, 2137`)**:
    The text omits $\mathrm{i}/\sqrt{2}$ in the $(0, 1)$ entry of $U H_{\text{SW}} U^\dagger$ (`L2070`),
    prints $\alpha = L / R$ instead of $\sqrt{L / R}$ (`L2077`), omits $1/\sqrt{2}$ in the spin-1
    ladder rewriting (`L2090`), and prints antisymmetric $\delta u = -\delta h$ signs in the Kelvin
    (`L2129`) and Yanai (`L2137`) vectors.
    `Papers.arxiv_2110_13024.erratum_AppendixC_shallowWater` disproves all five printed formulas,
    and `Papers.arxiv_2110_13024.shallowWaterOp_conj_shallowWaterU`,
    `Papers.arxiv_2110_13024.shallowWater_fredholmIndex`,
    `Papers.arxiv_2110_13024.shallowWaterOp_kelvinMode`, and
    `Papers.arxiv_2110_13024.shallowWaterOp_yanaiMode` prove the exact unitary reduction, index
    $2$, and Kelvin/Yanai eigenstates.
