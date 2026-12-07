# Hitting Distribution of a Correlated Planar Brownian Motion in a Disk

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Manfred Marvin Marchione and Enzo Orsingher**, *Hitting distribution of a
correlated planar Brownian motion in a disk*, `arXiv:2109.00144v3` (2021).

## Formalization Notes

The notes below record statement-level discrepancies identified while formalizing Manfred Marvin
Marchione and Enzo Orsingher, *Hitting distribution of a correlated planar Brownian motion in a
disk*, `arXiv:2109.00144v3` (DOI: `10.3390/math10040536`, licensed under CC BY 4.0; see
`Papers/arxiv_2109_00144/README.md` for full source and attribution details). Routine formalization
hypotheses (such as $R > 0$, $\rho \in (-1, 1) \setminus \{0\}$ for a non-degenerate canonical
ellipse $0 < b < a$, and continuity/$2\pi$-periodicity of the boundary function $h$) are stated
explicitly in the Lean signatures without being treated as formalization notes.

---

### 1. Section 4, Theorem 3 (``, `MarchioneOrsingherManuscript.tex` lines 280–283, `arXiv:2109.00144v3`)

- **Source statement (`MarchioneOrsingherManuscript.tex`, lines 280–283)**:
  In Theorem 3 (``), the solution of the elliptic-coordinate Dirichlet problem
  `` on $(0, \hat{\eta}) \times [0, 2\pi]$ ($\hat{\eta} = -\log q$) is
  printed as
  $$g(\eta, \varphi) = \int_0^{2\pi} h(\tau) \left[ \frac{1}{2\pi} + \frac{1}{\pi}
    \sum_{k=1}^{+\infty} \left( \frac{\sinh \eta}{\sinh \hat{\eta}} \cos k\varphi \cos k\tau +
    \frac{\cosh \eta}{\cosh \hat{\eta}} \sin k\varphi \sin k\tau \right) \right] d\tau.$$
  (In addition, line 269 `` writes $g(\eta, \theta) = h(\varphi)$ for
  $\eta = \hat{\eta}$, where the second argument on the left-hand side is $\varphi$, as written on
  line 297 ``.)
- **Note**:
  In the proof immediately following Theorem 3 (``, line 295, and
  ``, line 299), separation of variables and the interfocal symmetry
  conditions $g(0, -\varphi) = g(0, \varphi)$ and
  $\partial_\eta g(\eta, -\varphi)|_{\eta = 0} = -\partial_\eta g(\eta, \varphi)|_{\eta = 0}$ yield
  $$g(\eta, \varphi) = \frac{A_0}{2} + \sum_{k=1}^{+\infty}
    \left[ A_k \cosh(k\eta) \cos(k\varphi) + D_k \sinh(k\eta) \sin(k\varphi) \right]$$
  with
  $$A_k = \frac{1}{\pi \cosh(k\hat{\eta})} \int_0^{2\pi} h(\tau) \cos(k\tau)\, d\tau, \qquad
    D_k = \frac{1}{\pi \sinh(k\hat{\eta})} \int_0^{2\pi} h(\tau) \sin(k\tau)\, d\tau.$$
  Substituting `` into `` gives
  $\frac{\cosh(k\eta)}{\cosh(k\hat{\eta})} \cos(k\varphi)\cos(k\tau) +
  \frac{\sinh(k\eta)}{\sinh(k\hat{\eta})} \sin(k\varphi)\sin(k\tau)$, whereas the display in
  `` (lines 281–282) interchanges $\sinh$ and $\cosh$ between the cosine and sine
  terms and omits the mode index $k$ inside the hyperbolic arguments. Without the factor $k$ and
  with $\sinh$/$\cosh$ swapped:
  1. For smooth $2\pi$-periodic boundary data $h(\tau) = \cos(2\tau)$ on genuine correlated-disk
     parameters $R = 1$, $\rho = 3/5$ ($\hat{\eta} = \mathrm{ellipticHatEta}(a, b) > 0$),
     integrating $h$ mode-by-mode against the printed expression produces
     $g_{\mathrm{ms}}(\eta, \varphi) = (\sinh \eta / \sinh \hat{\eta}) \cos(2\varphi)$, which gives
     $(\partial_\eta^2 + \partial_\varphi^2) g_{\mathrm{ms}}(\hat{\eta}/2, 0) =
     -3 \sinh(\hat{\eta}/2) / \sinh \hat{\eta} \neq 0$ (violating ``) and
     $\partial_\eta g_{\mathrm{ms}}(\eta, 0)|_{\eta = 0} = 1 / \sinh \hat{\eta} \neq 0$ (violating
     oddness in $\varphi$, ``).
  2. At $\varphi = 0$, $\tau = 0$, $\eta \in (0, \hat{\eta})$, the printed kernel series reduces to
     the non-zero constant summand $\sinh \eta / \sinh \hat{\eta}$ for every $k \ge 1$ and does not
     converge.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2109_00144.erratum_ellipticthm_counterexample`
    (`Papers/arxiv_2109_00144/EllipticPoisson.lean`)
  - `Papers.arxiv_2109_00144.erratum_ellipticthm_counterexample_correlated`
    (`Papers/arxiv_2109_00144/EllipticPoisson.lean`)
- **Amended statements in Lean**:
  - `Papers.arxiv_2109_00144.ellipticKernel`,
    `Papers.arxiv_2109_00144.ellipticPoissonIntegral`,
    `Papers.arxiv_2109_00144.ellipticPoissonIntegral_eq_fourier_series`,
    `Papers.arxiv_2109_00144.ellipticPoissonIntegral_pde`,
    `Papers.arxiv_2109_00144.elliptic_dirichlet_solution`, and
    `Papers.arxiv_2109_00144.ellipticKernel_eq_ghizzetti_series`
    (`Papers/arxiv_2109_00144/EllipticPoisson.lean`), proving that the kernel matching the proof's
    derivation solves all four conditions of `` and coincides identically
    with the Ghizzetti annulus kernel under $r = q e^\eta$, $\theta = \varphi$.

---

### 2. Section 5, Angular Inversion Formula (``, `MarchioneOrsingherManuscript.tex` line 332, `arXiv:2109.00144v3`)

- **Source statement (`MarchioneOrsingherManuscript.tex`, line 332)**:
  For $(w, z)$ given by Ghizzetti's transformation (``, line 141, with
  $0 \le \theta \le 2\pi$ and $q \le r \le 1$), Equation `` writes
  $$\sin \theta = \sqrt{\frac{-(w^2 + z^2) + (a^2 - b^2) +
    \sqrt{(w^2 + z^2 - a^2 + b^2)^2 + 4(a^2 - b^2) z^2}}{2(a^2 - b^2)}}.$$
- **Note**:
  Because the outer principal square root is always nonnegative, the right-hand side equals
  $|\sin \theta|$ rather than $\sin \theta$. On the lower half of the annulus
  $\theta \in (\pi, 2\pi)$ (where $z < 0$ for $r > q$), $\sin \theta < 0$ while the right-hand side
  is strictly positive. In particular, at $R = 1$, $\rho = 3/5$, $r = 1 \in [q, 1]$, and
  $\theta = 3\pi/2 \in [0, 2\pi]$, $\sin(3\pi/2) = -1$ whereas the square-root expression evaluates
  to $+1$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2109_00144.erratum_thetafinal_counterexample`
    (`Papers/arxiv_2109_00144/CoordinateInversion.lean`)
  - `Papers.arxiv_2109_00144.erratum_thetafinal_counterexample_correlated`
    (`Papers/arxiv_2109_00144/CoordinateInversion.lean`)
- **Amended statements in Lean**:
  - `Papers.arxiv_2109_00144.ghizzettiInvSinAbs_ghizzettiMap`
    (`Papers/arxiv_2109_00144/CoordinateInversion.lean`): proves that the square-root expression
    equals $|\sin \theta|$ for all $r \ge q$ and $\theta \in \mathbb{R}$.
  - `Papers.arxiv_2109_00144.sin_eq_sign_z_mul_ghizzettiInvSinAbs`
    (`Papers/arxiv_2109_00144/CoordinateInversion.lean`): proves the exact signed recovery
    $\sin \theta = \mathrm{sign}(z) \cdot \mathrm{ghizzettiInvSinAbs}(a, b, w, z)$ on the non-focal
    annulus $r > q$.

## Source & Attribution

- **Title**: *Hitting distribution of a correlated planar Brownian motion in a disk*
- **Author(s)**: Manfred Marvin Marchione, Enzo Orsingher
- **Copyright**: Copyright © 2021 Manfred Marvin Marchione, Enzo Orsingher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00144 (`arXiv:2109.00144v3`); DOI: https://doi.org/10.3390/math10040536; arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, theorems, coordinate inversions, and probabilistic
exit-distribution formulas in Sections 1–5 of `arXiv:2109.00144v3` are formalized inside
`namespace Papers.arxiv_2109_00144` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or external megatheorems and zero
open-conjecture hypotheses.

Two statement-level discrepancies in the source manuscript — the swapped $\sinh$/$\cosh$ factors
and omitted harmonic index $k$ in the display of Theorem 3 (``), and the
unsigned principal square root in the angular inversion formula (``) — are
documented alongside compiling counterexamples and sharp amended theorems in
`## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2109.00144v3`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Sections 1–2 (``, ``, ``, ``, ``, ``) | [`CholeskyTransform.lean`](Papers/arxiv_2109_00144/CholeskyTransform.lean) | Canonical ellipse $E$ with semi-axes $a = R/\sqrt{1 - \|\rho\|}$ and $b = R/\sqrt{1 + \|\rho\|}$; Cholesky-rotation factorization $T(\rho) = M(\rho)N(\rho)$ (`choleskyMatrix_eq_mul`) with rotation angle $\alpha = \mathrm{sgn}(\rho)\arctan\sqrt{(1-\|\rho\|)/(1+\|\rho\|)}$; pullback of $\partial_x^2 + 2\rho\partial_{xy} + \partial_y^2$ to the planar Laplacian (`correlatedLaplacian_eq_laplacian_comp_choleskyLinearMap`); Dirichlet uniqueness (`eqOn_of_correlatedLaplacian_eq_zero`); Brownian decorrelation (`IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM`) and exit-time invariance (`firstExitTime_ball_eq_firstExitTime_canonicalEllipse`). |
| Section 3, Part 1 (``, ``, ``, ``, ``) | [`GhizzettiMap.lean`](Papers/arxiv_2109_00144/GhizzettiMap.lean) | Ghizzetti annulus map $(r, \theta) \mapsto (w, z)$ with inner radius $q = \sqrt{(a-b)/(a+b)}$ and rescaled Joukowsky bijection (`joukowskyMap_bijOn_annulus`); confocal ellipses and hyperbolas (`ghizzettiVec_mem_confocal_ellipse`, `ghizzetti_mem_hyperbola`); polar-annulus Laplacian pullback (`polarLaplacian_comp_ghizzettiVec`) and transformed Kolmogorov PDE (`kolmogorov_pde_comp_ghizzettiVec`); interfocal evenness and odd radial slope (`ghizzetti_focal_even`, `ghizzetti_focal_deriv_odd`); focal-crossing jump discontinuity of Euclidean distance $2q\sin\theta_0$ (`ghizzetti_focal_jump_discontinuity`). |
| Section 3, Part 2 (``, ``, ``–``, ``, ``) | [`GhizzettiPoisson.lean`](Papers/arxiv_2109_00144/GhizzettiPoisson.lean) | Classical planar Poisson kernel and Fourier cosine expansion (`classicalPoissonKernel_eq_poissonKernel`, `hasSum_classicalPoissonKernel`); separated angular and Euler–Cauchy radial ODEs (`angular_ode_solution`, `radial_ode_solution`); Ghizzetti-Poisson kernel `ghizzettiKernel` and alternating series of reflected image Poisson kernels (`ghizzettiKernel_eq_classicalPoissonKernel_series`); full solution of the annulus boundary-value problem with continuous boundary extension (`continuousOn_ghizzettiPoissonExt`, `ghizzetti_dirichlet_solution`). |
| Section 4, Part 1 (``, ``, ``, ``) | [`EllipticCoordinates.lean`](Papers/arxiv_2109_00144/EllipticCoordinates.lean) | Elliptic coordinate chart $(w, z) = (\sqrt{a^2-b^2}\cosh\eta\cos\varphi, \sqrt{a^2-b^2}\sinh\eta\sin\varphi)$ with boundary parameter $\hat{\eta} = -\log q$; correspondence with the Ghizzetti map (`ellipticVec_eq_ghizzettiVec`, `ellipticVec_eq_ghizzettiVec_iff`); elliptic Laplacian pullback (`ellipticLaplacian_comp_ellipticVec`); separated ODEs and normalized elliptic harmonic modes (`ellipticCosMode`, `ellipticSinMode`). |
| Section 4, Part 2 & Section 5 Equivalence (``, ``, ``–``, ``) | [`EllipticPoisson.lean`](Papers/arxiv_2109_00144/EllipticPoisson.lean) | Repaired elliptic Dirichlet kernel `ellipticKernel` and integral `ellipticPoissonIntegral`; solution of all four conditions of `` with continuous boundary extension (`continuousOn_ellipticPoissonExt`, `elliptic_dirichlet_solution`); exact mode-by-mode and kernel identity with the Ghizzetti annulus series under $r = q e^\eta$, $\theta = \varphi$ (`cosh_ratio_eq_ghizzetti_coeff`, `sinh_ratio_eq_ghizzetti_coeff`, `ellipticKernel_eq_ghizzetti_series`); counterexamples to the swapped/unscaled display in `` (`erratum_ellipticthm_counterexample`, `erratum_ellipticthm_counterexample_correlated`). |
| Section 5 (``–``) | [`CoordinateInversion.lean`](Papers/arxiv_2109_00144/CoordinateInversion.lean) | Closed-form coordinate inversions `ghizzettiInvM` ($m = A^2 r^2 + B^2/r^2$), `ghizzettiInvR` ($r(w, z)$, including negative-branch exclusion `< q^2` along the vertical semiaxis in `ghizzetti_neg_root_lt_q_sq_on_y_axis`), `ghizzettiInvSinAbs` ($\|\sin\theta\|$, signed recovery `sin_eq_sign_z_mul_ghizzettiInvSinAbs`, and counterexamples `erratum_thetafinal_counterexample`, `erratum_thetafinal_counterexample_correlated`), and `ellipticInvSinhSq` ($\sinh^2\eta$); radial identity $r = q e^\eta$ (`ghizzettiInvR_elliptic_eq`) and full coordinate equivalence (`ghizzettiMap_eq_elliptic_iff`, `ghizzettiMap_eq_elliptic_full_iff`). |
| Global Cartesian Dirichlet Synthesis (``, ``) | [`EllipseDirichlet.lean`](Papers/arxiv_2109_00144/EllipseDirichlet.lean) | Rescaled Chebyshev-Joukowsky polynomial realization of the annulus modes (`chebyshev_joukowsky_modes_ghizzettiVec`); global interior harmonicity across the interfocal segment (`harmonicOnNhd_ellipseDirichletSolution`) and boundary continuity (`continuousOn_ellipseDirichletSolution`) on $\overline{E}$; classical $C^2(C_R) \cap C(\overline{C_R})$ existence, integral representation, and uniqueness for the correlated Dirichlet problem on the disk (`diskCorrelatedSolution_solves_dirichlet`). |
| Probabilistic Hitting Distribution (``, ``) | [`HittingDistribution.lean`](Papers/arxiv_2109_00144/HittingDistribution.lean) | Harmonic optional stopping on `canonicalEllipse R ρ` (`IsIndepBrownian.integral_stopped_canonicalEllipse_eq`); Dynkin exit expectation $\mathbb{E}[g(x_0 + B(\tau_{C_R}))] = \mathrm{diskCorrelatedSolution}(R, \rho, g, x_0)$ (`IsCorrelatedBrownian.integral_stopped_ball_eq_diskCorrelatedSolution`); positivity and unit normalization of `ghizzettiKernel` (`ghizzettiKernel_nonneg`, `integral_ghizzettiKernel_eq_one`); exit-place law identification with `diskHittingMeasure` (`IsCorrelatedBrownian.map_stopped_firstExitTime_ball_eq_diskHittingMeasure`), Borel hitting-probability formula (`IsCorrelatedBrownian.probReal_stopped_ball_mem_eq_integral`), and canonical Wiener-space non-vacuity witness (`exists_correlated_disk_hitting_witness`). |

## Verification

Build and verify the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2109_00144'
lake exe axioms --module 'Papers.arxiv_2109_00144'
```
