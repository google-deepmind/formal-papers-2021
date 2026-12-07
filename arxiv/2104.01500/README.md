# Formalization of `arXiv:2104.01500v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nelson Faustino, *On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations* (`arXiv:2104.01500v2`, DOI `10.1002/mma.7714`). All declarations lie in `namespace Papers.arxiv_2104_01500` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations*
- **Author(s)**: Nelson Faustino
- **Copyright**: Copyright © 2021 Nelson Faustino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01500 (`arXiv:2104.01500`); DOI: https://doi.org/10.1002/mma.7714; Mathematical Methods in the Applied Sciences (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

- **`Papers/arxiv_2104_01500/Defs.lean`**: Negative-definite Euclidean Clifford algebra $\mathcal{C}\ell_{0,n}$ (`cliffordForm`, `RealClifford`), exterior algebra isomorphism, complexification $\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$ (`ComplexClifford`) with canonical Hilbert-space inner product $[\Psi^\dagger \Phi]_0$, Hermitian $\dagger$-conjugation (`dagConj`), Dirac operator $\mathbf{D}$ with $\mathbf{D}^2 = -\Delta$ (`diracSchwartz`, `diracDist`), and the paper's $(2\pi)^{-n}$-normalized Fourier transforms (`paperFourier`, `paperFourierInv`).
- **`Papers/arxiv_2104_01500/LevyKernel.lean`**: Order-skewness admissibility (`IsAdmissibleOrderSkewness`), fractional heat / Lévy symbol and kernel (`levySymbol`, `levyKernel`, `levyKernelDist`), distributional initial convergence to $\delta$, imaginary-boundary non-$L^1/L^2$ counterexample, and sharp $L^p$ regularity on $\mathrm{Re}(\tau) > 0$.
- **`Papers/arxiv_2104_01500/RieszHilbert.lean`**: Fractional Laplacian $(-\Delta)^{\alpha/2}$, Riesz–Hilbert multiplier and operator (`rieszHilbertSymbol`, `rieszHilbertFun`, `rieszHilbertL2`, `rieszHilbertLp`), sharp Dirac sign identity $\mathbf{D} = -(-\Delta)^{1/2}\mathcal{H}$, **Lemma 1** (`fracRieszHilbertLp_eq_polar`, `norm_fracRieszHilbertLp_le`, `norm_fracRieszHilbertL2_apply`), and complementary Clifford spectral projections $\chi_\pm(\xi)$ (`rieszProjPos`, `rieszProjNeg`, `rieszProjOpPlus`, `rieszProjOpMinus`).
- **`Papers/arxiv_2104_01500/MellinBarnes.lean`**: Bochner radial Fourier–Bessel inversion (`fourierInversion_radial_eq_besselJ`, `levyKernel_eq_sphericalBessel`), $n = 1$ cosine integral specialization, multiplicative Mellin convolution factorization, Euler and Weber–Schafheitlin Mellin evaluations, vertical Stirling bounds, and the Mellin–Barnes contour integral representation (`levyKernel_eq_mellinBarnes`).
- **`Papers/arxiv_2104_01500/MellinWright.lean`**: Residue limits at the left-half-plane poles $s = -n - 2k$, closed ${}_1\Psi_1$ Fox–Wright series (`levyKernel_eq_foxWright11`, `levyKernel_eq_tsum_residues`, `levyKernel_skewTime_eq_foxWright11`), refutation of the leftover $\tau^{-2/\alpha}$ typo, and $\alpha = 2$ Gaussian heat kernel specialization.
- **`Papers/arxiv_2104_01500/DiracCauchy.lean`**: Fundamental solution symbol and kernel (`spaceFracDiracSymbol`, `spaceFracDiracKernel`, `spaceFracDiracDist`), **Theorem 1** across the full closed admissibility range in $\mathcal{S}'$ (`levyKernelProjPlusDist`, `levyKernelProjMinusDist`, `spaceFracDiracDist_eq_add_levyKernelProjDist`) as well as pointwise and Bochner $L^p$ on $|\theta| < 1$ (`spaceFracDiracKernel_eq_rieszHilbert_levyKernel`, `spaceFracDiracKernel_ae_eq_rieszProjOp_lp`, `spaceFracDiracDist_eq_lpToTemperedDistribution_rieszProjOp`), verification of the Cauchy evolution PDE and initial condition both pointwise on $|\theta| < 1$ and in $\mathcal{S}'$ across the full closed range (`hasDerivAt_spaceFracDiracKernel_time`, `tendsto_spaceFracDiracKernel_schwartz_zero`, `spaceFracDiracDist_zero_time`, `tendsto_spaceFracDiracDist_schwartz_zero`, `hasDerivAt_spaceFracDiracDist_time`), and polyharmonic specialization at $\theta = 0, \alpha = 2m$.
- **`Papers/arxiv_2104_01500/SingularIntegral.lean`**: Explicit Riesz kernels (`rieszKernel_stdBasisVec_apply`), left- and right-multiplying truncated Clifford singular integrals (`rieszHilbertTruncatedLeft`, `rieszHilbertTruncatedRight`), Stein–Weiss pointwise principal-value convergence (`tendsto_rieszHilbertTruncatedLeft`), $n = 2$ non-commutativity counterexample for right multiplication (`exists_schwartz_rieszHilbertTruncatedRight_ne_left`), and the principal-value representation of $\Phi_\alpha(x, t; \theta)$ (`spaceFracDiracKernel_eq_pv_singular_integral`).
- **`Papers/arxiv_2104_01500/FundamentalSolutions.lean`**: **Theorem 2, Statements 1 & 2** (`spaceFracDiracKernel_eq_pv_foxWright11`, `spaceFracDiracKernel_eq_pv_tsum`, `spaceFracDiracKernel_theta_zero_eq_foxWright11`, `spaceFracDiracKernel_theta_zero_eq_tsum`), higher-order polyharmonic heat and odd-order Dirac / generalized Airy specializations, and the joint non-vacuity domain witness (`exists_joint_domain_witness_main_theorems`).

## Supporting PaperLib Contributions

Paper-independent analytic prerequisites developed for this formalization in `PaperLib/`:

- **`PaperLib.Analysis.SpecialFunctions.FoxWright`** (`PaperLib/Analysis/SpecialFunctions/FoxWright.lean`): specialized ${}_1\Psi_1$ Fox–Wright function, Stirling asymptotics for linearly shifted Gamma factors, global entirety for $\beta - \alpha > -1$, and critical-boundary divergence at $\beta - \alpha = -1$.
- **`PaperLib.Analysis.Fourier.WeberBessel`** (`PaperLib/Analysis/Fourier/WeberBessel.lean`): half-integer Bessel identities, ladder derivative, global two-scale bound on $|J_\nu|$, Bochner radial Fourier–Bessel inversion on finite-dimensional inner product spaces, and convergent/improper Weber–Schafheitlin integrals.
- **`PaperLib.Analysis.Fourier.RieszPrincipalValue`** (`PaperLib/Analysis/Fourier/RieszPrincipalValue.lean`): Stein–Weiss desingularized kernel integrals and pointwise principal-value convergence of directional Riesz transforms for $C^1$ functions in $L^1 \cap L^2$ with $\mathcal{F}f \in L^1$.

## Scope

All compiled definitions, theorems, lemmas, and remarks in `arXiv:2104.01500v2` (with source discrepancies documented and addressed in [Formalization Notes](#formalization-notes)) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open conjectures. Because the paper's Remark 2 and higher-order Airy / odd-Dirac remarks (Remarks 3 and 8) state pointwise/distributional reductions and heuristic resemblance to symmetric Lévy stable signed functions $g_{2m}$ and generalized Airy functions rather than proving asymptotic formulas from cited external references, those remarks are verified by the exact algebraic, series, and distributional identities (`spaceFracDiracDist_two_mul_nat_theta_zero`, `spaceFracDiracKernel_two_mul_nat_theta_zero_eq_foxWright11`, `spaceFracDiracDist_two_mul_nat_add_one_pm_pair_dirac`, `spaceFracDiracDist_two_mul_nat_add_one_pm_scalarPart`).

## Formalization Notes

During formalization of `ToKlaus_NelsonFaustino_arXiv.tex` (`arXiv:2104.01500v2`), several
mathematical refinements, sign/convention adjustments, and minor typographical corrections were
identified and verified in `Papers/arxiv_2104_01500/`. Each entry below distinguishes between
minor notational or typographical slips and the boundary obstruction on $\mathrm{Re}(\tau) = 0$,
and records the corresponding Lean 4 counterexample (where applicable) and sharp repair.

1. **Clifford norm vs. full product $\Psi^\dagger \Psi$ (`Preliminaries`, Section 2.2, Eqs. (13)–(14), line 329)**
   - *Source claim*: Section 2.2 states that $\|\Psi(x, t)\|^2 = \Psi(x, t)^\dagger \Psi(x, t)$ is
     a positive-definite real-valued scalar defining the Bochner norm on
     $L^p(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$.
   - *Counterexample*: `Papers.arxiv_2104_01500.exists_dagConj_mul_self_not_mem_real_scalars`
     (`Defs.lean`) shows that for $n = 1$ and $\Psi = 1 + i\mathbf{e}_1 \neq 0$,
     $\Psi^\dagger \Psi = 2 + 2i\mathbf{e}_1 \notin \mathbb{R}$.
   - *Sharp repair*: Take the real part of the scalar trace ($[\cdot]_0$):
     $\|\Psi\|^2 = \mathrm{Re}([\Psi^\dagger \Psi]_0) = \sum_J |\psi_J|^2$
     (`norm_sq_eq_scalarPart_dagConj_mul_self`, `norm_sq_eq_re_scalarPart_dagConj_mul_self`, and
     `norm_sq_eq_sum_multivectorBasis_repr` in `Defs.lean`).

2. **`L^p` membership of $K_{\alpha,n}(\cdot, \tau)$ on the imaginary-time boundary $\mathrm{Re}(\tau) = 0$ (Section 2.2, Remark 4, line 363; Section 4.1, Remark 7, line 654)**
   - *Source claim*: Remark 4 asserts that for $\mathrm{Re}(\tau) \ge 0$,
     $e^{-\tau |\xi|^\alpha} \in \mathcal{S}'$ implies $K_{\alpha,n}(\cdot, \tau) \in L^p(\mathbb{R}^n)$
     for all $1 \le p < \infty$, and Remark 7 infers
     $\frac{1}{2}(I \pm \mathcal{H}) K_{\alpha,n}(\cdot, t e^{\pm i\pi\theta/2}) \in L^p(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$
     for $1 < p < \infty$ across the full closed admissibility range $|\theta| \le 1$.
   - *Counterexample*: `Papers.arxiv_2104_01500.exists_admissible_skewTime_not_memLp_one_two`
     (`LevyKernel.lean`) proves that for the admissible parameters $m = 1, \alpha = 3, \theta = 1,
     t = 1, n = 1$ (giving $\tau = i$ with $\mathrm{Re}(\tau) = 0$), the symbol
     $\xi \mapsto e^{-i|\xi|^3}$ satisfies $|e^{-i|\xi|^3}| = 1 \notin L^2(\mathbb{R})$ and
     does not vanish at infinity, so it cannot be the Fourier transform of any $L^1$ or $L^2$
     function.
   - *Sharp repair*: On $\mathrm{Re}(\tau) \ge 0$, $K_{\alpha,n}(\cdot, \tau)$ is a tempered
     distribution (`levyKernelDist` in `LevyKernel.lean`, with projections
     `levyKernelProjPlusDist` / `levyKernelProjMinusDist` and `spaceFracDiracDist` in
     `DiracCauchy.lean`); **Theorem 1** (`spaceFracDiracDist_eq_add_levyKernelProjDist`) and the
     Cauchy problem (`spaceFracDiracDist_zero_time`, `tendsto_spaceFracDiracDist_schwartz_zero`,
     `hasDerivAt_spaceFracDiracDist_time`) hold in $\mathcal{S}'$ across the full closed
     admissibility range $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$ (including $|\theta| = 1$),
     while Bochner $L^p$ and pointwise representations hold on the open right half-plane
     $\mathrm{Re}(\tau) > 0$ (i.e., $t > 0$ and $|\theta| < 1$) for $2 \le p \le \infty$ when
     $\alpha > 0$ (`memLp_levyKernel_of_two_le`) and for all $1 \le p \le \infty$ when
     $\alpha > 1$ (`memLp_levyKernel`, `memLp_spaceFracDiracKernel`,
     `spaceFracDiracDist_eq_lpToTemperedDistribution_rieszProjOp`).

3. **Fourier sign of the Dirac operator and $\pm i \mathbf{D}^{2m+1}$ correspondence (`Preliminaries`, Section 2.3, Eq. (16), lines 375–381; Section 4.1, Remark 8, lines 661–662)**
   - *Source claim*: Under $(\mathcal{F}\varphi)(\xi) = \int_{\mathbb{R}^n} \varphi(x) e^{-i\langle x, \xi \rangle}\,dx$
     (Eq. (1)) and $\mathbf{D} = \sum_{j=1}^n \mathbf{e}_j \partial_{x_j}$ (Eq. (11)), Section 2.3
     writes $\mathcal{F}(\mathbf{D}\Psi)(\xi) = -i\xi \mathcal{F}\Psi(\xi)$ and hence
     $\mathbf{D} = (-\Delta)^{1/2} \mathcal{H}$ (Eq. (16)), and Section 4.1 (Remark 8) matches
     $\pm i \mathbf{D}^{2m+1}$ to $(-\Delta)^{(2m+1)/2}\exp(\pm \frac{i\pi}{2}\mathcal{H})$.
   - *Counterexample*: Integrating $\int_{\mathbb{R}^n} e^{-i\langle x, \xi \rangle}\partial_{x_j}\Psi(x)\,dx$
     by parts yields $+i\xi_j \mathcal{F}\Psi(\xi)$, so $\mathcal{F}(\mathbf{D}\Psi)(\xi) = +i\xi \mathcal{F}\Psi(\xi)$.
     Both `exists_gaussian_dirac_fourier_sign_discrepancy` and
     `exists_schwartz_integrable_rieszHilbert_dirac_sign_discrepancy` (`RieszHilbert.lean`) exhibit
     $n = 1$ Schwartz functions falsifying $\mathcal{F}(\mathbf{D}\Psi) = (-i\xi)\mathcal{F}\Psi$
     and $\mathbf{D}\Psi = (-\Delta)^{1/2}\mathcal{H}\Psi$.
   - *Sharp repair*: $\mathbf{D} = -(-\Delta)^{1/2}\mathcal{H}$ on Schwartz space
     (`diracSchwartz_eq_neg_fracLaplacianFromL2_rieszHilbertL2`), and consequently
     $\pm i\mathbf{D}^{2m+1} = -(-\Delta)^{(2m+1)/2}\exp(\pm \frac{i\pi}{2}\mathcal{H})$
     (equivalently $(-\Delta)^{(2m+1)/2}\exp(\mp \frac{i\pi}{2}\mathcal{H})$, pairing
     $\partial_t \mp i\mathbf{D}^{2m+1}$ in Eq. (7) with $\theta = \pm 1$;
     `smul_I_diracSchwartz_iterate_odd_eq` in `RieszHilbert.lean` and
     `spaceFracDiracDist_two_mul_nat_add_one_pm_pair_dirac` in `FundamentalSolutions.lean`). Note
     that Lemma 1, Theorem 1, and Theorem 2 are stated directly in terms of $(-\Delta)^{\alpha/2}$
     and $\mathcal{H} = \mathcal{F}^{-1}\frac{-i\xi}{|\xi|}\mathcal{F}$ and remain valid as stated.

4. **Left vs. right Clifford multiplication in the singular integral for $\mathcal{H}\Psi$ (Section 4.2, Eq. (37), line 704)**
   - *Source claim*: Using $\mathcal{H} = \sum_{j=1}^n \mathbf{e}_j R_j$ (Eq. (34)), Eq. (37) writes
     $(\mathcal{H}\Psi)(x) = \frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}} P.V.\!\int_{\mathbb{R}^n} \Psi(x - y)\frac{y}{|y|^{n+1}}\,dy$
     with $y = \sum_{j=1}^n y_j \mathbf{e}_j$ on the right of $\Psi(x - y)$.
   - *Counterexample*: `exists_schwartz_rieszHilbertTruncatedRight_ne_left` (`SingularIntegral.lean`)
     constructs $\Psi \in \mathcal{S}(\mathbb{R}^2; \mathbb{C} \otimes \mathcal{C}\ell_{0,2})$
     valued in $\mathbb{C}\mathbf{e}_2$ whose right-multiplying singular integral converges as
     $\varepsilon \to 0^+$ to a limit strictly distinct from $(\mathcal{H}\Psi)(0)$ (the
     $\mathbf{e}_1\mathbf{e}_2$ bivector component changes sign).
   - *Sharp repair*: For general Clifford-valued functions $\Psi$, $\mathcal{H}\Psi$ is the
     principal value of the left-multiplying integral
     $\frac{\Gamma((n+1)/2)}{\pi^{(n+1)/2}} P.V.\!\int_{\mathbb{R}^n} \frac{y}{|y|^{n+1}}\Psi(x - y)\,dy$
     (`tendsto_rieszHilbertTruncatedLeft` in `SingularIntegral.lean`). On the scalar-valued
     kernel $K_{\alpha,n}$ in Theorem 2 (Eq. (38)), left and right Clifford multiplication coincide
     (`rieszHilbertTruncatedRight_algebraMap`).

5. **Typographical $\tau^{-2/\alpha}$ in place of $t^{-2/\alpha}$ (Theorem 2 Statement 1, line 236; Remark 5, lines 564–565; Section 4.2, line 732)**
   - *Source claim*: After substituting $\tau = t e^{i\pi\theta/2}$ into Eq. (28), the factor
     $t^{-2/\alpha}$ is typeset three times as $\tau^{-2/\alpha}$ alongside $e^{-i\pi\theta/\alpha}$.
   - *Counterexample*: `exists_admissible_skewTime_typo_ne_levyKernel` (`MellinWright.lean`) proves
     that at $m = 1, \alpha = 3, \theta = 1/2, t = 1, n = 1$, keeping $\tau^{-2/\alpha}$ instead
     of $t^{-2/\alpha}$ produces the wrong complex phase and disagrees with $K_{3,1}(x, \tau)$ on
     non-origin points $x \neq 0$.
   - *Sharp repair*: Replace the leftover $\tau^{-2/\alpha}$ with $t^{-2/\alpha}$ throughout Remark 5
     and Theorem 2 (`levyKernel_skewTime_eq_foxWright11`, `levyKernel_skewTime_eq_tsum`,
     `spaceFracDiracKernel_eq_pv_foxWright11`, `spaceFracDiracKernel_eq_pv_tsum`,
     `spaceFracDiracKernel_theta_zero_eq_foxWright11`).

6. **Plancherel $(2\pi)^{-n}$ normalization and $\mathcal{S}'$ domain slip (`Preliminaries`, Section 2.2, lines 356–360)**
   - *Source claim*: Following the $L^2$ pairing in Eq. (15) under the Fourier normalization
     $(\mathcal{F}\varphi)(\xi) = \int_{\mathbb{R}^n} \varphi(x)e^{-i\langle x, \xi \rangle}\,dx$
     (Eq. (1)), Section 2.2 displays $\langle \mathcal{F}\Psi, \mathcal{F}\Phi \rangle_{L^2} = \langle \Psi, \Phi \rangle_{L^2}$
     without $(2\pi)^{-n}$ (line 357), and states at line 360 that the continuous linear functionals
     $\Psi \mapsto \langle \Psi, \Phi \rangle_{L^2}$ induced by $L^p$ functions define elements of
     $\mathcal{S}(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$.
   - *Clarification and repair*: Under Eqs. (1)–(2), Plancherel's identity carries the factor
     $(2\pi)^{-n}$ on the frequency side,
     $(2\pi)^{-n} \langle \mathcal{F}\Psi, \mathcal{F}\Phi \rangle_{L^2} = \langle \Psi, \Phi \rangle_{L^2}$
     (`plancherel_paperFourier_schwartz` and `cliffordL2Pairing_paperFourier_schwartz` in
     `Defs.lean`), and $L^p$ functions embed as continuous linear functionals in the tempered
     distribution space $\mathcal{S}'(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$
     rather than $\mathcal{S}(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$
     (`lpToTemperedDistribution`, `paperFourierDist`, and `paperFourierInvDist` in `Defs.lean`).

7. **Real scaling exponent $\gamma \in \mathbb{R} \setminus \{0\}$ in the Mellin scaling identity (Section 3.1, line 483)**
   - *Source claim*: Section 3.1 states the Mellin scaling property
     $\mathcal{M}\{\rho^\beta \phi(\kappa \rho^\gamma)\}(s) = \frac{1}{|\gamma|}\kappa^{-\frac{s+\beta}{\gamma}} \mathcal{M}\{\phi\}(\frac{s+\beta}{\gamma})$
     for parameters $\beta \in \mathbb{C}$, $\gamma \in \mathbb{C} \setminus \{0\}$, and $\kappa > 0$.
   - *Clarification and repair*: For a profile $\phi$ defined on $(0, \infty)$, the real
     change of variables $u = \kappa \rho^\gamma$ preserving $(0, \infty)$ with Jacobian
     $|\gamma|^{-1}$ requires $\gamma \in \mathbb{R} \setminus \{0\}$ (if
     $\gamma \in \mathbb{C} \setminus \mathbb{R}$, $\kappa \rho^\gamma$ leaves $\mathbb{R}_{>0}$).
     In `MellinBarnes.lean`, `mellin_cpow_mul_comp_mul_rpow` restricts the exponent to
     $\gamma \in \mathbb{R} \setminus \{0\}$, which covers the paper's application $\gamma = -\alpha < 0$.
