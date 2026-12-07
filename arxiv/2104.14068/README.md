# Fast and accurate solvers for simulating Janus particle suspensions in Stokes flow (`arXiv:2104.14068v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, spectral theorems, layer-potential jump relations, boundary integral discretizations, variational and hydrodynamic coupling identities, and analytical solutions of `arXiv:2104.14068v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file documents mathematical statement discrepancies observed in the compiled LaTeX source of `arXiv:2104.14068v1` (*Fast and accurate solvers for simulating Janus particle suspensions in Stokes flow*) when formalizing the paper under standard Lean axioms. Every item below has a corresponding compiling genuine-carrier counterexample under the paper's standing assumptions in `Papers/arxiv_2104_14068/Errata.lean`.

1. **Stokeslet kernel denominator (`background.tex:140`)**
   - *Written statement*: Equation (9a) prints $G(\boldsymbol{x},\boldsymbol{y}) = \frac{1}{8\pi}\left(\frac{I}{\|\boldsymbol{x}-\boldsymbol{y}\|} + \frac{(\boldsymbol{x}-\boldsymbol{y})\otimes(\boldsymbol{x}-\boldsymbol{y})}{\|\boldsymbol{x}\|^3}\right)$, with $\|\boldsymbol{x}\|^3$ in the second denominator.
   - *Discrepancy & repair*: When $\boldsymbol{y} \neq 0$, $\|\boldsymbol{x}\|^3$ breaks translation invariance and disagrees with the 3D Stokeslet fundamental solution (which uses $\|\boldsymbol{x}-\boldsymbol{y}\|^3$). `stokesletKernel` (`Defs.lean`, proved equal to `TauCeti.PDE.stokesletVel` in `stokesletKernel_apply_eq_stokesletVel`) uses $\|\boldsymbol{x}-\boldsymbol{y}\|^3$.
   - *Formal counterexample*: `paperStokesletKernelErr` and `paperStokesletKernelErr_counterexample` (`Errata.lean`).

2. **Smooth spherical quadrature azimuthal nodes (`Discretization.tex:21`)**
   - *Written statement*: The azimuthal nodes are written as $\left\{\phi_k = \frac{2\pi}{2p+2}\right\}_{k=0}^{2p+1}$, omitting the index factor $k$.
   - *Discrepancy & repair*: Evaluating all $2p+2$ quadrature points at the single meridian $\phi_0 = \frac{2\pi}{2p+2}$ fails to integrate periodic functions of azimuth, even for $f(\boldsymbol{x}) = x_0$. `sphericalAzimuthNode` (`Discretization.lean`) uses $\phi_k = \frac{2\pi k}{2p+2}$, yielding exact integration on low-degree spherical polynomial-trigonometric products (`sphericalQuad_exact_poly_trig`).
   - *Formal counterexample*: `paperSphericalQuadErr` and `paperSphericalQuadErr_coord0_counterexample` (`Errata.lean`), showing `sphereIntegral 0 1 (fun x ↦ x 0) = 0` while `0 < paperSphericalQuadErr 2 0 1 (fun x ↦ x 0)`.

3. **Truncated spherical harmonic expansion lower summation index (`Discretization.tex:49, 57`, ``, ``)**
   - *Written statement*: Equations `\eqref{eq:truncatedsph}` and `\eqref{eq:neval_example}` write $\sum_{n=0}^p \sum_{m=0}^n \dots Y_n^m(\theta,\phi)$, starting the inner sum at $m = 0$ instead of $m = -n$ (contrast `background.tex:186`, ``).
   - *Discrepancy & repair*: Omitting negative orders $m < 0$ annihilates harmonic components such as $Y_1^{-1}$. `truncatedSHT`, `truncatedSHTSolid`, `unitSLC_truncatedSHT_on_sphere`, and `unitSLC_truncatedSHT_outer` (`Discretization.lean`) sum over $-n \le m \le n$.
   - *Formal counterexample*: `paperTruncatedSHTErr` and `paperTruncatedSHTErr_counterexample` (`Errata.lean`), proving `paperTruncatedSHTErr` vanishes identically for the $Y_1^{-1}$ mode whereas `unitSLC` is nonzero at $(\pi/2, 0)$.

4. **Sign in the hydrophobic energy boundary identity (`amphiphillic.tex:12`, ``)**
   - *Written statement*: Equation `\eqref{eq:Ifunc}` writes $E[\phi] = \int_{\Omega_\infty} |\nabla\phi|^2 + \frac{1}{\rho^2}\phi^2\,dV = \int_\Gamma \phi \frac{\partial\phi}{\partial\nu}\,d\Gamma$ where $\nu$ is the particle-outward normal (`background.tex:65`, pointing out of particle $\Omega_i$ into the fluid $\Omega_\infty$).
   - *Discrepancy & repair*: Because particle-outward $\nu$ points inward into $\Omega_\infty$, Green's identity for decaying exterior solutions of $-\rho^2 \Delta\phi + \phi = 0$ gives $E[\phi] = -\int_\Gamma \phi \frac{\partial\phi}{\partial\nu}\,d\Gamma$ (with an additional outer-boundary term $+\int_{\Gamma_\infty} \phi \partial_r \phi\,d\Gamma_\infty$ on bounded domains). `hydrophobicEnergyOn_eq_surfaceIntegral_of_definingFunction` and `hydrophobicEnergyOn_exteriorDomain_some` (`Amphiphilic.lean`) formalize the Green identity with outward-normal signs intact.
   - *Formal counterexample*: `amphiphillic_eq12_sign_counterexample` (`Errata.lean`), evaluating the decaying screened-Laplace solution $\phi(\boldsymbol{x}) = e^{1 - \|\boldsymbol{x}\|} / \|\boldsymbol{x}\|$ ($\rho = 1$) outside the unit sphere and proving $0 < E_{\Omega_\infty}[\phi]$ while $\int_{S^2} \phi \frac{\partial\phi}{\partial\nu}\,dS = -8\pi < 0$.

5. **Bipolar transmission BIE row signs and relative permittivity factors (`Bipolar.tex:73-74, 90-91`, ``)**
   - *Written statement*: Using the interior/exterior potential representation `(63)–(64)` (``), `Bipolar.tex:73-74` writes $-(\mathcal{E}-Q)$ in row 1 and omits $\varepsilon$ from $\mathcal{S}'_0, \mathcal{D}'_0$ while writing $-(\partial_\nu\mathcal{E} - \varepsilon\partial_\nu Q)$ in row 2; `Bipolar.tex:90-91` (``) places $\mathcal{E}-Q$ and $\varepsilon(\partial_\nu\mathcal{E} - \partial_\nu Q)$ on the right-hand side.
   - *Discrepancy & repair*: Matching $[[\phi]]_\Gamma = \phi^+ - \phi^- = 0$ and $[[\varepsilon\partial_\nu\phi]]_\Gamma = \partial_\nu\phi^+ - \varepsilon\partial_\nu\phi^- = 0$ across $\Gamma$ using $[[\mathcal{S}_\lambda]] = 0$, $[[\mathcal{D}_\lambda]] = \mu$, $[[\mathcal{S}'_\lambda]] = -\psi$, and $[[\mathcal{D}'_\lambda]] = 0$ requires:
     - Row 1 right-hand side $Q - \mathcal{E}$ (`(DL_λ - DL_0)[μ] + μ + (SL_λ - SL_0)[ψ] = Q - ℰ`);
     - Row 2 right-hand side $\varepsilon \partial_\nu Q - \partial_\nu \mathcal{E}$ (`(DL'_λ - ε DL'_0)[μ] - ((1+ε)/2) ψ + (SL'_λ - ε SL'_0)[ψ] = ε ∂_ν Q - ∂_ν ℰ`).
     `IsBipolarBIE` and `isBipolarBIE_solves_transmissionBVP` (`Bipolar.lean`) formalize and prove soundness of the repaired system.
   - *Formal counterexample*: `IsBipolarBIEWrittenEq73_74`, `IsBipolarBIEWrittenEq90_91`, and `bipolar_written_BIE_counterexamples` (`Errata.lean`), constructing smooth solutions of both written systems whose reconstructed `bipolarPotential` violates $[[\phi]]_\Gamma = 0$ and (for `(90)–(91)`) violates $[[\varepsilon\partial_\nu\phi]]_\Gamma = 0$.

6. **Phoretic concentration compatibility condition, shell flux sign, and torque cross-product order (`phoretic.tex:18, 102, 146`, ``)**
   - *Written statements*:
     - `phoretic.tex:18` asserts $\int_{\Gamma_\infty} A_\infty = \sum_{k=1}^M \int_{\Gamma_k} A_k\,dS_k = 0$.
     - `phoretic.tex:146` prescribes $\frac{dC}{d\nu} = +\frac{1}{4\pi R_\infty^2}\sum_{k=1}^M \int_{\Gamma_k} A_k$ on $\Gamma_\infty$.
     - `phoretic.tex:102` writes $\int_{\Gamma_k} \boldsymbol{\mu} \times (\boldsymbol{x} - \boldsymbol{c}^k)\,dS_k = \boldsymbol{T}_k$, reversed relative to $(\boldsymbol{x}^k - \boldsymbol{c}^k)\times\boldsymbol{f}$ in `phoretic.tex:37` and $(\boldsymbol{y}-\boldsymbol{c}_k)\times\boldsymbol{\mu}(\boldsymbol{y})$ in `phoretic.tex:94`.
   - *Discrepancy & repair*: Under the boundary signs in `phoretic.tex:13-14` ($dC/dn = A_\infty$ along the shell outward normal and $dC/dn = -A_k$ along the particle-outward normal), Gauss's theorem for harmonic $C$ in a confined shell gives $\int_{\Gamma_\infty} A_\infty\,dS + \sum_{k=1}^M \int_{\Gamma_k} A_k\,dS = 0$ (`phoretic_annulus_compatibility` in `PhoreticBIE.lean`), requiring $A_\infty = -(4\pi R_\infty^2)^{-1} \sum_{k=1}^M \int_{\Gamma_k} A_k\,dS$ (`confiningShell_mean_flux` in `PhoreticBIE.lean`). Neither integral need vanish individually; in particular, the paper's own Saturn particle (`phoretic.tex:127`) has nonzero flux $\frac{8\pi}{3} R^2 a$ (`saturnActivity_nonzero_flux` in `SaturnSwimmer.lean`), and reversing the shell flux sign gives total boundary flux $+2\sum_k \int_{\Gamma_k} A_k$. Likewise $\boldsymbol{\mu}\times(\boldsymbol{x}-\boldsymbol{c}^k) = -(\boldsymbol{x}-\boldsymbol{c}^k)\times\boldsymbol{\mu}$; `stokesBIE_H` (`PhoreticBIE.lean`) repairs the torque integrand to `(x - c k) × μ x`.
   - *Formal counterexample*: `phoretic_written_errata_counterexamples` (`Errata.lean`).

7. **Overall sign of the normal-derivative layer kernels $\mathcal{S}'_\lambda$ and $\mathcal{D}'_\lambda$ (`Appendix.tex:100, 105-106`)**
   - *Written statements*: `Appendix.tex:100` (`\SL'_\lambda`) and `Appendix.tex:105-106` (`\DL'_\lambda`) are written with the overall sign opposite to $\partial_{\nu_x} G_\lambda(\boldsymbol{x},\boldsymbol{y})$ and $\partial_{\nu_x}\partial_{\nu_y} G_\lambda(\boldsymbol{x},\boldsymbol{y})$.
   - *Discrepancy & repair*: Because $G_\lambda(\boldsymbol{x},\boldsymbol{y}) = \frac{e^{-\lambda\|\boldsymbol{x}-\boldsymbol{y}\|}}{4\pi\|\boldsymbol{x}-\boldsymbol{y}\|}$ strictly decreases with $\|\boldsymbol{x}-\boldsymbol{y}\|$, its outward radial derivative carries a leading minus sign (`screenedSL'Kernel` and `screenedDL'Kernel` in `Defs.lean`, verified against `fderiv` in `fderiv_sphereSL` and `fderiv_sphereDL` in `LayerSpectra.lean` and against the exterior/interior jump signs in `Discretization.tex:78-84` and `Appendix.tex:117-119`).
   - *Formal counterexample*: `paperSL'KernelErr`, `paperDL'KernelErr`, and `appendixB_written_kernels_counterexample` (`Errata.lean`).

8. **Appendix D nondimensionalized stress tensors $T_H$ and $T_E$ (`Appendix.tex:157, 178`)**
   - *Written statements*: `Appendix.tex:157` writes $T_H = \left(\lambda^2\phi^2 I + 2(\|\nabla\phi\|^2 - \nabla\phi\otimes\nabla\phi)\right)$ (omitting $\frac{1}{2}$ and $I$ inside the parentheses compared with `amphiphillic.tex:52`, ``). `Appendix.tex:178` writes $T_E = \epsilon_0 \|\boldsymbol{E}_0\|^2 \left(\nabla\phi'\times\nabla\phi' - \frac{\|\nabla\phi'\|^2}{2}\right)$ (writing a cross product $\times$ in place of $\nabla\phi'\otimes\nabla\phi'$ and omitting $I$ compared with `background.tex:54`, ``).
   - *Discrepancy & repair*: Omitting $\frac{1}{2}$ breaks the divergence-free identity $\nabla\cdot T_H = 0$ on solutions of $\Delta\phi - \lambda^2\phi = 0$ (`divVec_amphiphilicStressTensor_eq_zero` in `Amphiphilic.lean`), while $\nabla\phi'\times\nabla\phi' = 0$ identically removes the rank-one Maxwell stress contribution (`bipolarMaxwellStress_nondim` in `Bipolar.lean`).
   - *Formal counterexample*: `paperTHErr` and `appendixD_stress_tensors_counterexamples` (`Errata.lean`).

9. **Phoretic Stokes BIE double-layer jump signs (`phoretic.tex:108-109`, ``)**
   - *Written statement*: Equations `\eqref{StokesBIEsystem_Phoretic}` write $-\frac{1}{2} I + \mathcal{D}_\infty + \mathcal{V}_\infty$ in row 1 (on $\Gamma_\infty$) and $+\frac{1}{2} I + \sum_{k=1}^M(\mathcal{D}_k + \mathcal{V}_k)$ in row 2 (on $\Gamma_k$).
   - *Discrepancy & repair*: Using outward-from-ball normals ($\boldsymbol{n}_\infty = R_\infty^{-1}\boldsymbol{y}$ on $\Gamma_\infty$, $\boldsymbol{n}_k = r_k^{-1}(\boldsymbol{y}-\boldsymbol{c}_k)$ on $\Gamma_k$) and the stresslet kernel $T(\boldsymbol{x},\boldsymbol{y})\boldsymbol{a}\cdot\boldsymbol{b} = -\frac{3}{4\pi}\frac{((\boldsymbol{x}-\boldsymbol{y})\cdot\boldsymbol{a})((\boldsymbol{x}-\boldsymbol{y})\cdot\boldsymbol{b})}{\|\boldsymbol{x}-\boldsymbol{y}\|^5}(\boldsymbol{x}-\boldsymbol{y})$, the fluid-side limits from $\Omega_\infty$ are $+\frac{1}{2}\boldsymbol{\mu}_\infty + \mathcal{D}_\infty$ approaching $\Gamma_\infty$ from inside $B(0, R_\infty)$ and $-\frac{1}{2}\boldsymbol{\mu}_{RB} + \mathcal{D}_k$ approaching $\Gamma_k$ from outside $B(\boldsymbol{c}_k, r_k)$ (`tendsto_shellStokesDL_nhdsLT` in `StokesJumps.lean`, `tendsto_stokesDL_nhdsGT` in `StokesJumps.lean`). Keeping the written $\mp\frac{1}{2} I$ signs instead evaluates the non-fluid limits and creates a spurious nonzero rigid-translation nullspace at zero slip velocity, force, and torque. `phoreticStokesBIEOp` and `StokesBIEsystem_Phoretic` (`PhoreticBIE.lean`) use $+\frac{1}{2} I$ in row 1 and $-\frac{1}{2} I$ in row 2, proved sound in `stokesBIEsystem_Phoretic_solves_interior` (`StokesBIE.lean`).
   - *Formal counterexample*: `phoreticStokesBIEOpWrittenErr`, `StokesBIEsystem_PhoreticWrittenErr`, and `phoreticStokesBIE_written_nullspace_counterexample` (`Errata.lean`), constructing an admissible single-sphere suspension ($M = 1, \boldsymbol{c}_0 = 0, r_0 = \frac{1}{2}, R_\infty = 1$) where $(\boldsymbol{\mu}_\infty \equiv \boldsymbol{e}_2, \boldsymbol{\mu}_{RB} = 0, \boldsymbol{v}_0 = \boldsymbol{e}_2 \neq 0, \boldsymbol{\omega}_0 = 0)$ satisfies `StokesBIEsystem_PhoreticWrittenErr` with $\boldsymbol{u}_{\text{slip}} = \boldsymbol{F} = \boldsymbol{T} = 0$ and refutes `StokesBIEsystem_Phoretic`.

## Source & Attribution

- **Title**: *Fast and accurate solvers for simulating Janus particle suspensions in Stokes flow*
- **Author(s)**: Ryan Kohl, Eduardo Corona, Vani Cheruvu, Shravan Veerapaneni
- **Copyright**: Copyright © 2021 Ryan Kohl, Eduardo Corona, Vani Cheruvu, Shravan Veerapaneni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14068 (`arXiv:2104.14068v1`); arXiv physics.flu-dyn (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all mathematical definitions, boundary integral formulations, spectral theorems (`lemma:spectra`, `thm:LayerSpec`, Appendix B derivative spectra, Appendix C scaling `lemma:scaling`), unit-sphere and multi-particle jump relations, Section 3 quadrature/SHT/LCP/validation geometry, Section 4 amphiphilic energy minimization and divergence-free stress tensor `T_J`, Section 5 bipolar transmission BVP/BIE and dielectric-sphere solution, Section 6 phoretic concentration/Stokes slip BIE, Stokes double-layer jumps, Power–Miranda soundness of `StokesBIEsystem_Phoretic`, and exact Saturn swimmer velocity `(4 / 45) a m e_3`, Appendix D nondimensionalizations, joint domain non-vacuity witnesses, and genuine-carrier counterexamples for all 9 compiled formalization notes.
- **Computational experiments outside proof scope**: Empirical ODE time-integration trajectories, FMM/FFT runtime scaling plots, and many-particle simulation visualizations in Sections 3–6 are computational experiments outside formal proof scope, while their underlying analytical equations, discretizations, and validation geometries are formalized.

## Module Map

- `Papers/arxiv_2104_14068.lean`: Root export module importing all 26 paper submodules.
- `Papers/arxiv_2104_14068/Defs.lean`: Suspension geometry (`IsParticleSuspension`, domains, outward normals), spherical integration, screened Laplace Green's function and layer operators, Maxwell stress tensor, Stokes mobility system and kernels, spherical harmonics, and modified spherical Bessel functions.
- `Papers/arxiv_2104_14068/SphericalBessel.lean`: Modified spherical Bessel smoothness, explicit `n = 0` forms, spherical Bessel ODE, Wronskian `-π / (2 λ²)`, asymptotics, fundamental-system uniqueness, `2 × 2` jump systems, and Appendix C scaling (`lemma:scaling`).
- `Papers/arxiv_2104_14068/LayerSpectra.lean`: Off-surface smoothness, screened Laplace PDE `(Δ - λ²) φ = 0`, far-field decay, and off-surface `fderiv`/`laplacian` identities.
- `Papers/arxiv_2104_14068/LayerEigenvalues.lean`: Funk–Hecke radial reduction of `unitSL`/`unitDL` to `slRad`/`dlRad` and single-term `i_n`/`k_n` forms via ODE uniqueness.
- `Papers/arxiv_2104_14068/LayerDerivatives.lean`: Exact `λ = 0` radial eigenvalues and dominated-convergence radial jump limits at `r = 1`.
- `Papers/arxiv_2104_14068/SpectralTheorems.lean`: Unconditional proofs of `lemma:spectra`, `thm:LayerSpec`, Appendix B derivative spectra, and complex harmonic lifts (`sphereSLC`, `sphereDLC`, `sphereSL'C`, `sphereDL'C`).
- `Papers/arxiv_2104_14068/SurfaceJumps.lean`: Continuous-density `unitSL` continuity and `unitDL` exterior/interior jumps on `S²`.
- `Papers/arxiv_2104_14068/NormalJumps.lean`: `unitSL'` normal-derivative jumps and `[∂_ν DL_λ] = 0` continuity on `S²` for `C²` densities.
- `Papers/arxiv_2104_14068/BoundaryJumps.lean`: General-sphere and multi-particle layer jumps, Hadamard finite-part `particlesHadDL'`, and exterior Dirichlet BIE soundness (`eq:DirichletBd`).
- `Papers/arxiv_2104_14068/Discretization.lean`: Section 3 Gauss–Legendre/trapezoidal quadrature (`eq:SLSC`), far/near fields, truncated SHT evaluation (`eq:truncatedsph`, `eq:neval_example`), surface gradient decomposition (`eqn:grad_pot`), collision LCP uniqueness (`IsCollisionLCP`), and three-sphere validation geometry (`fig:BIE_validation`).
- `Papers/arxiv_2104_14068/Amphiphilic.lean`: Section 4 amphiphilic energy minimization (`eq:Ifunc`, `eq:hydrophilic_dirichlet`), BIE, divergence-free stress tensor `T_J` (`eqn:Amphi_Tensor`), and Appendix D.1 nondimensionalization.
- `Papers/arxiv_2104_14068/PhoreticBIE.lean`: Section 6.1–6.2 chemical concentration Neumann BVP (`eq:concentration`), concentric-annulus compatibility theorem, tangential slip, and repaired `3 × 3` Stokes slip BIE (`StokesBIEsystem_Phoretic`).
- `Papers/arxiv_2104_14068/StokesSymmetries.lean`: Orthogonal invariance and radius scaling of `sphereStokesDL` and `sphereStokesDLPress`.
- `Papers/arxiv_2104_14068/StokesEvaluations.lean`: Analytical evaluation of `sphereStokesDL` on constant translations and rigid-body rotations.
- `Papers/arxiv_2104_14068/StokesJumps.lean`: Fluid-side double-layer jump relations on `Γ_∞` (`𝓝[<] 1`) and `Γ_k` (`𝓝[>] 1`).
- `Papers/arxiv_2104_14068/StokesPDE.lean`: Homogeneous Stokes PDE satisfaction for stresslets, rotlets, and `phoreticStokesAnsatz`.
- `Papers/arxiv_2104_14068/LorentzReciprocity.lean`: Lorentz reciprocal identity and Anderson's phoretic swimming velocity theorem (`anderson_swimming_velocity`).
- `Papers/arxiv_2104_14068/StokesMoments.lean`: Spherical cross-product moments and double-layer self-flux identity (`-(1/2) ∫`).
- `Papers/arxiv_2104_14068/StokesBalance.lean`: Smooth-domain Gauss–Green conservation laws for Stokes flux, force, and torque.
- `Papers/arxiv_2104_14068/StokesKernels.lean`: Cauchy normal stress, flux, force, and torque of Stokeslets, rotlets, stresslets, and `particleCompletionV`.
- `Papers/arxiv_2104_14068/StokesEnclosing.lean`: Enclosing-sphere flux, force, and torque conservation laws for `sphereStokesDL`.
- `Papers/arxiv_2104_14068/StokesBIE.lean`: Power–Miranda shell completion elimination and soundness of `StokesBIEsystem_Phoretic` (`stokesBIEsystem_Phoretic_solves_interior`).
- `Papers/arxiv_2104_14068/SaturnSwimmer.lean`: Section 6.3 Saturn particle (`saturnlabels`), nonzero total flux, exact swimming velocity `(4 / 45) a m e_3` (`andersonVelocity_saturn`), and Appendix D.3 nondimensionalization.
- `Papers/arxiv_2104_14068/Bipolar.lean`: Section 5 confining-shell BIE, repaired `2 × 2` bipolar transmission BIE (`eq:BIEbimetallic`), analytical dielectric-sphere solution, and Appendix D.2 / Section 5.2 nondimensionalization.
- `Papers/arxiv_2104_14068/NonVacuity.lean`: Joint non-vacuity witnesses verifying simultaneous satisfiability across all suspension, PDE, BIE, Stokes mobility, phoretic Stokes slip, variational, phoretic/Saturn, and collision LCP formulations on non-degenerate 3D domains.
- `## Formalization Notes` & `Papers/arxiv_2104_14068/Errata.lean`: Documentation and compiling genuine-carrier counterexamples for all 9 compiled mathematical statement discrepancies in `arXiv:2104.14068v1`.
