# Stability in Integrable Nonlocal Nonlinear Equations (`arXiv:2112.12206v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julia Cen, Francisco Correa, Andreas Fring, and Takanobu Taira,
*Stability in integrable nonlocal nonlinear equations* (`arXiv:2112.12206v1`).

## Formalization Notes

Formalization notes for Julia Cen, Francisco Correa, Andreas Fring, and Takanobu Taira,
*Stability in integrable nonlocal nonlinear equations*, `arXiv:2112.12206v1`
(`NonlocalStability.tex`).

1. **Duplicated time factor in parity-conjugate ansatz (`NonlocalStability.tex`, Section 2.1, line 129)**
   - **Printed formula**:
     $$q_0^\ast(-x, t) = \mu e^{-i t \alpha \mu^2 t} u[\mu z(x, t)]$$
     and similarly $\sigma^\ast(-x, t) = -i a e^{-i t \alpha \mu^2 t} \omega \psi[\mu z(x, t)]$,
     which contain a duplicated factor of $t$ in the phase exponent $-i t \alpha \mu^2 t$.
   - **Note**: For $q_0(x, t) = \mu e^{i \alpha \mu^2 t} u[\mu z(x, t)]$ with
     $z(x, t) = x - i \delta \mu^2 t$, $\alpha, \delta, \mu \in \mathbb{R}$, and Schwarz-symmetric
     $u$ ($u(\xi^\ast) = u(\xi)^\ast$), complex parity conjugation gives
     $$q_0^\ast(-x, t) = \mu e^{-i \alpha \mu^2 t} u[\mu z(x, t)].$$
   - **Formalization & counterexample**: `parityConj_ansatz_on` and `parityConj_ansatz` in
     `Papers/arxiv_2112_12206/HirotaHamiltonian.lean` establish the corrected identity with
     exponent $-i \alpha \mu^2 t$, and `errata_line129_counterexample` proves that at
     $u(\xi) = 1$, $\alpha = \pi / 2$, $\mu = 1$, $x = 0$, $t = 2$, the actual parity conjugate
     equals $-1$ whereas the printed expression evaluates to $1$.

2. **Coordinate shift in the nonstandard-to-standard soliton conversion (`NonlocalStability.tex`, Section 2.2.2, line 233)**
   - **Printed formula**:
     $$i q_{\mathrm{nonst,s}}^{(1)}\!\left[\mu \to i\mu,\, x \to x - i\pi / (2\mu)\right] = q_{\mathrm{st,s}}^{(1)}.$$
   - **Note**: Substituting $\mu \mapsto i\mu$ into the argument
     $\mu(x - i \delta \mu^2 t)$ already multiplies $x$ by $i\mu$, so shifting $x$ by the purely
     imaginary increment $-i\pi/(2\mu)$ shifts the argument by $i\mu(-i\pi/(2\mu)) = +\pi/2$
     (giving $\cosh(i\mu x + \pi/2)$ in the denominator) rather than by $\pm i\pi/2$
     (which converts $\cosh$ into $\pm i\sinh$). Using the real coordinate shift
     $x \mapsto x + \pi / (2\mu)$ yields
     $i\mu(x + \pi/(2\mu) - i\delta(i\mu)^2 t) = i\mu(x + i\delta\mu^2 t) + i\pi/2$, and since
     $\operatorname{sech}(i w + i\pi/2) = -\operatorname{csc}(w)$, one obtains
     $$i q_{\mathrm{nonst,s}}^{(1)}\!\left[\mu \to i\mu,\, x \to x + \pi / (2\mu)\right] = q_{\mathrm{st,s}}^{(1)}.$$
   - **Formalization & counterexample**: `nonstToSt_conversion` in
     `Papers/arxiv_2112_12206/HirotaOscillatory.lean` proves the identity under
     $x \mapsto x + \pi / (2\mu)$ for all $\mu \neq 0$, and `errata_line233_counterexample`
     proves that at $\alpha = 0$, $\delta = 0$, $\mu = 1$, $x = \pi / 2$, $t = 0$, the printed
     left-hand side has real part $0$ while the right-hand side equals $1$.

## Source & Attribution

- **Title**: *Stability in integrable nonlocal nonlinear equations*
- **Author(s)**: Julia Cen, Francisco Correa, Andreas Fring, Takanobu Taira
- **Copyright**: Copyright © 2021 Julia Cen, Francisco Correa, Andreas Fring, Takanobu Taira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12206 (`arXiv:2112.12206v1`); DOI: https://doi.org/10.1016/j.physleta.2022.128060; arXiv nlin.SI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, differential/variational reductions, exact soliton solutions,
linearized stability analyses, perturbation non-solution proofs, conserved nonlocal charges,
energies, regime transitions, and parameter witnesses from Sections 2–4 and Figures 1–4 of
`NonlocalStability.tex` (`arXiv:2112.12206v1`) are formalized
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2112_12206`.

## Modules

- **`Papers/arxiv_2112_12206.lean`**: Root umbrella module importing all paper modules below.
- **`Papers/arxiv_2112_12206/HirotaHamiltonian.lean`** (Sections 2 & 2.1):
  Nonlocal Hirota PDE with parity-conjugated fields (`hirotaResidual`, `IsHirotaSol`), nonlocal
  nonlinear Schrödinger reduction (`δ = 0`), conserved nonlocal charges (`chargeDensity0`..`3`,
  `nonlocalCharge0`..`3`), complex parity-invariant Hamiltonian density (`hirotaHamDensity`) and
  energy reality (`hirotaEnergy_im_eq_zero`), third-order Euler–Lagrange variations
  (`eulerLagrange_parityConj_hirotaHam`, `eulerLagrange_field_hirotaHam`), linearized perturbation
  PDE (`hirotaLinResidual`, `IsHirotaLinSol`), characteristic coordinates `(z, \bar{z})`,
  Wronskian identity (`deriv_aux1_add_aux2`), and reductions to Sturm–Liouville and cubic NLS
  spectral problems (`isHirotaLinSol_of_sturmLiouville`, `isHirotaLinSol_of_cubicNLS`).
- **`Papers/arxiv_2112_12206/HirotaOneSolitons.lean`** (Section 2.2 intro):
  Tau functions (`tauFunc`), general standard and nonstandard one-solitons (`hirotaOneSolitonSt`,
  `hirotaOneSolitonNonst`), inverse-scattering parameter correspondence with Li and Tian
  (`liTianOneSoliton_eq_hirotaOneSolitonNonst`), simplified one-solitons (`hirotaOneSolitonStSimp`,
  `hirotaOneSolitonNonstSimp`), rogue-wave blow-up times `t_s = (4n + 1)π / (2 δ μ³)`, and global
  smoothness in the nonlocal NLS limit (`δ = 0`).
- **`Papers/arxiv_2112_12206/HirotaRogueWave.lean`** (Section 2.2.1 & Figure 1):
  Nonstandard odd and even perturbations (`nonstPertOdd`, `nonstPertEven`), linearized PDE
  solvability, spatial localization as `x → ±∞`, genuine-perturbation proofs
  (`not_isHirotaSol_add_nonstPertOdd`, `not_isHirotaSol_add_nonstPertEven`), nonlocal charges
  `I₀ = 2|μ|`, `I₁ = 0`, `I₂ = -2|μ|³`, unperturbed and perturbed energies `E(q₀)`, `E(q₀ + σ_o)`,
  `E(q₀ + σ_e)`, and Figure 1 witnesses (`fig1_blowup_time_witness`,
  `fig1_regular_time_witnesses`).
- **`Papers/arxiv_2112_12206/HirotaOscillatory.lean`** (Section 2.2.2, part 1):
  Repaired parameter/coordinate conversion `x ↦ x + π / (2 μ)` (`nonstToSt_conversion`),
  counterexample to the printed imaginary shift (`errata_line233_counterexample`), standard
  oscillatory one-soliton and odd/even perturbations (`oscOneSoliton`, `oscPertOdd`,
  `oscPertEven`), nonlinear and linearized PDE solutions, and genuine-perturbation proofs.
- **`Papers/arxiv_2112_12206/HirotaOscillatoryEnergy.lean`** (Section 2.2.2, part 2 & Figure 2):
  Spatial `2 π / μ`-periodicity and `π / μ`-modulus-periodicity, synchronous temporal decay
  as `t → ±∞`, vanishing periodic nonlocal charges and Hamiltonian energy on `[-π / μ, π / μ]`,
  and Figure 2 witnesses (`fig2_witness_at_times`, `fig2_decay_and_genuine_perturbations`).
- **`Papers/arxiv_2112_12206/AliceBobKdV.lean`** (Section 3, Sections 3.1.1 & 3.1.2):
  Standard KdV equation and one-soliton perturbation, Alice–Bob $\mathcal{PT}$-symmetric field
  decomposition, $\mathcal{PT}$-invariant ambiguity splitting into Type I and Type II AB-KdV
  systems, Type I Hamiltonian structure (`abKdvHamDensity`), travelling-wave Sturm–Liouville
  reduction (`abKdvSturmLiouville`), universal instability of Type I AB-KdV (`typeIPertWave`,
  `tendsto_abs_typeIPertWave`), and Type II AB-KdV oscillatory, hyperbolic, and kink/anti-kink
  soliton families (`typeIIConstOscA`, `typeIIConstHypA`, `typeIIKinkA`).
- **`Papers/arxiv_2112_12206/AliceBobKdVRegimes.lean`** (Section 3.1.2 & Figure 3):
  Critical threshold $\alpha_c = \sqrt{3 c}$ separating subcritical oscillatory (`α² < 3c`) and
  supercritical divergent (`3c < α²`) regimes, midpoint invariance `(a + b) / 2 = u`, and
  Figure 3 panel (a) and (b) witnesses.
- **`Papers/arxiv_2112_12206/AliceBobBoussinesq.lean`** (Section 4, part 1):
  Standard Boussinesq equation (`boussinesqResidual`), nonlocal Alice–Bob $\mathcal{PT}$
  reduction (`abBoussinesqResidual`), exact perturbation expansion (`abBoussinesqResidual_add_smul`),
  and directional-derivative linear stability via $\sigma = c_1 u_x + c_2 u_t$
  (`isABBoussinesqSol_of_directional_deriv`).
- **`Papers/arxiv_2112_12206/AliceBobBoussinesqSolitons.lean`** (Section 4, part 2 & Figure 4):
  Boussinesq one-soliton (`boussinesqOneSoliton`) and exact Alice–Bob Boussinesq soliton pair
  (`abBoussinesqSolitonA`, `abBoussinesqSolitonB`), subcritical real (`0 ≤ α² + δ`) and
  supercritical complex (`α² + δ < 0`) regimes, spatial and temporal asymptotic decay, and
  Figure 4 panel (a) and (b) witnesses.
- **`PaperLib/Analysis/SpecialFunctions/HyperbolicSecant.lean`**:
  Supporting library module defining real and complex `sech`, `csch`, and `csc`, their zero loci,
  Pythagorean and imaginary-axis shift identities, nonlinear soliton and Pöschl–Teller
  Sturm–Liouville differential identities, shifted-line improper integrals, and off-real
  periodic integrals.
