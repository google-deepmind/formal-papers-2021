# Pattern Formation in a Spatially-Extended Model of Pacemaker Dynamics in Smooth Muscle Cells

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved under standard Lean axioms, of the mathematical model, single-cell
equilibrium and stability analysis, linear stability and absence of Turing instability, travelling-wave
ODE reduction and Jacobian spectral analysis, and concrete parameter regimes from
`arXiv:2111.00168v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled source
`BMB_II.tex` (`arXiv:2111.00168v1`) and the Lean 4 formalization
(proved under standard Lean axioms).

### 1. Equilibrium Multiplicity Under $\psi$-Variation at Baseline $\bar{v}_1$ (Section 3, Figure 2(c) / Fig. 3.1c)

- **Source statement (`BMB_II.tex`, lines 189–193)**: The caption of Figure 2 (referred to in the
  text as Figure 3.1) states that in each one-parameter bifurcation diagram all parameters except
  the varied parameter are fixed at the baseline values of Section 2 ($\bar{v}_1 = -0.2813$,
  `baselineParams`), and Section 3 (discussing Figure 2(c) / Fig. 3.1c) states that under variation
  of $\psi > 0$, *"The system has three equilibria for all values of $\psi > 0$."*
- **Note**: Because the potassium gating reaction is
  $g(V, N) = \lambda(V)(N_\infty(V) - N)$ with $\lambda(V) = \psi \cosh((V - \bar{v}_3)/(2\bar{v}_4)) > 0$
  for all $\psi > 0$, the single-cell equilibrium equations $f(V, N) = 0, g(V, N) = 0$ reduce to
  $N = N_\infty(V)$ and $I_{\mathrm{ss}}(V) := f(V, N_\infty(V)) = 0$, which is completely
  independent of $\psi > 0$ (`MorrisLecarParams.isSingleCellEquilibrium_withPsi_iff`). At the
  Section 2 baseline value $\bar{v}_1 = -0.2813$, $I_{\mathrm{ss}}(V) > 0$ for all $V \le -0.28$,
  $I_{\mathrm{ss}}'(V) < 0$ on $[-0.28, 0]$, and $I_{\mathrm{ss}}(V) < 0$ for all $V \ge 0$, so
  `baselineParams.withPsi psi` possesses a **unique** single-cell equilibrium for every $\psi > 0$.
  Note that the caption of Figure 6 (the Section 5 $\psi$-sweep spatiotemporal plots, `BMB_II.tex`,
  line 442) likewise states that all other parameters are fixed at the Section 2 values rather than
  specifying a shifted $\bar{v}_1$. A representative post-SNIC calcium half-activation value where
  three equilibria do exist for all $\psi > 0$ is $\bar{v}_1 = -0.24$ (`fig51eParams`), taken from
  Figure 3(e) (Fig. 5.1e in the text, `BMB_II.tex`, line 327).
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2111_00168/SingleCell.lean`)**:
  - Counterexample at baseline $\bar{v}_1 = -0.2813$:
    `existsUnique_isSingleCellEquilibrium_baselineParams_withPsi` proves
    `∀ {psi : ℝ}, 0 < psi → ∃! u : ℝ × ℝ, (baselineParams.withPsi psi).IsSingleCellEquilibrium u.1 u.2`.
  - Adjusted formulation at $\bar{v}_1 = -0.24$:
    `exists_three_equilibria_fig51eParams_withPsi` proves that for every $\psi > 0$,
    `fig51eParams.withPsi psi` has three strictly ordered equilibria $(V_1, N_1)$, $(V_2, N_2)$,
    $(V_3, N_3)$ with $V_1 \in (-0.80, -0.68)$, $V_2 \in (-0.68, -0.40)$, and
    $V_3 \in (-0.40, 0)$.

### 2. Complex-Conjugate Dispersion Eigenvalues When $T^2 - 4\Delta < 0$ (Section 4, Eq. (4.5))

- **Source statement (`BMB_II.tex`, lines 245, 258–265)**: For the plane-wave perturbation ansatz
  $(V_0, N_0)(X, \tau) = \boldsymbol{\beta} e^{\lambda \tau + i k X}$, the text writes
  $\lambda = \frac{T}{2} \pm \frac{\sqrt{T^2 - 4\Delta}}{2}$ and concludes *"all must have
  $\lambda < 0$"* and *"Therefore $T < 0$ and $\Delta > 0$, thus $\lambda < 0$ for any $D > 0$."*
- **Note**: While $T < 0$ and $\Delta > 0$ hold for every wave number
  $k \in \mathbb{R}$ when $D \ge 0$ and $\psi > 0$, the discriminant $T^2 - 4\Delta$ can be
  strictly negative at small or moderate wave numbers. When $T^2 - 4\Delta < 0$, no real eigenvalue
  $\lambda \in \mathbb{R}$ exists; instead, the dispersion roots are complex conjugates with
  strictly negative real part $\mathrm{Re}(\lambda) = T/2 < 0$ and nonzero imaginary part
  $\mathrm{Im}(\lambda) = \pm \sqrt{4\Delta - T^2}/2 \neq 0$.
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2111_00168/LinearStability.lean`)**:
  - Counterexample & focus/node witness:
    `no_real_eigenvalue_and_exists_complex_of_dispersionDisc_neg` proves that whenever
    $T^2 - 4\Delta < 0$, no real $r \in \mathbb{R}$ satisfies
    `(homogeneousModeMatrix p Vstar Nstar D k (r : ℂ)).mulVec β = 0` for $\beta \neq 0$, and
    constructs explicit complex-conjugate eigenvectors with $\mathrm{Re}(\lambda) = T/2 < 0$ and
    $\mathrm{Im}(\lambda) \neq 0$. Theorem `exists_biophysical_focus_and_node_dispersion`
    exhibits a concrete biophysical parameter set (`focusNodeWitnessParams`, $\bar{v}_{\mathrm{Ca}} = 1$)
    with a linearly stable equilibrium $(0, 1/2)$ having $T^2 - 4\Delta < 0$ at $(D, k) = (1, 1/2)$
    and $T^2 - 4\Delta > 0$ at $(D, k) = (1, 2)$.
  - Sharp general statement:
    `re_neg_of_homogeneousModeMatrix_mulVec_eq_zero` proves $\mathrm{Re}(\lambda) < 0$ for all
    $k \in \mathbb{R}$, and `real_eigenvalues_of_dispersionDisc_nonneg` proves the guarded real
    quadratic root formula $\lambda = T/2 \pm \sqrt{T^2 - 4\Delta}/2 < 0$ under $T^2 - 4\Delta \ge 0$.

### 3. Stable and Unstable Manifold Dimensions of the Travelling-Wave ODE (Section 6.1, Eq. (6.3))

- **Source statement (`BMB_II.tex`, lines 647, 666)**: In the forward travelling-wave coordinate
  $\zeta = X - c\tau$ with $D > 0$ and $c > 0$, Section 6.1 states for the pulse regime ($\psi = 0.1$)
  that *"For the travelling wave ODEs (6.3) this equilibrium has a one-dimensional unstable
  manifold"*, and for the front regime ($\psi = 0.5$) that *"As equilibria of (6.3) these have
  one-dimensional stable manifolds. Consequently we solved (6.3) backwards in time from an initial
  point near the upper equilibrium..."*
- **Note**: At any linearly stable single-cell equilibrium $(V_\pm, N_\pm)$
  ($f_V + g_N < 0$ and $f_V g_N - f_N g_V > 0$) with $D > 0$ and $c > 0$, the characteristic cubic
  Eq. (A.6) satisfies $P_1 = (g_N + f_V)/D < 0$ and
  $P_0 = (f_V g_N - f_N g_V)/(cD) > 0$. By Routh–Hurwitz sign analysis, the monic cubic
  $\lambda^3 + P_2 \lambda^2 + P_1 \lambda + P_0$ has **one** negative real root and **two** roots
  with strictly positive real part. Thus in forward $\zeta = X - c\tau$ ($c > 0$), each linearly
  stable equilibrium has a **1D stable manifold** and a **2D unstable manifold**, whereas in
  backward $\zeta$ (equivalently $c < 0$) it has a **2D stable manifold** and a **1D unstable
  manifold** (which is why integrating backward in $\zeta$ from near the upper equilibrium
  tracks its 1D unstable manifold in backward $\zeta$).
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2111_00168/TravellingWave.lean`, `Regimes.lean`)**:
  - General spectral theorem: `travellingWaveJacobian_stable_one_neg_two_pos` proves that for every
    $D > 0$, $c > 0$, and linearly stable single-cell equilibrium $(V, N)$, `travellingWaveJacobian`
    has exact stable eigenvalue count `1` (a unique negative real eigenvalue with explicit real
    eigenvector) and unstable eigenvalue count `2`, while `travellingWaveJacobian_neg_speed_two_neg_one_pos`
    proves the `(2, 1)` count for $c < 0$.
  - Concrete regime instantiation: `pulseParams_travellingWave_hyperbolicity` and
    `frontParams_travellingWave_heteroclinic_spectra` (`Regimes.lean`) instantiate these exact
    `(1, 2)` forward and `(2, 1)` backward eigenvalue counts at `simDiffusivity = 0.0001` and
    the paper's wave speeds `pulseWaveSpeed = 0.006116` and `frontWaveSpeed = 0.0043`.

## Source & Attribution

- **Title**: *Pattern Formation in a Spatially-Extended Model of Pacemaker Dynamics in Smooth Muscle Cells*
- **Author(s)**: H. O. Fatoyinbo, R. G. Brown, D. J. W. Simpson, B. van Brunt
- **Copyright**: Copyright © 2021 H. O. Fatoyinbo, R. G. Brown, D. J. W. Simpson, B. van Brunt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00168 (`arXiv:2111.00168v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, and theorems in `Papers.arxiv_2111_00168` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Nondimensionalised Morris–Lecar Reaction–Diffusion System (`Model.lean`)**:
   - Biophysical parameter structure `MorrisLecarParams`, steady-state channel fractions
     $M_\infty(V)$, $N_\infty(V)$, potassium opening rate $\lambda(V)$, ionic currents $f(V, N)$ and
     $g(V, N)$, explicit partial derivatives $(f_V, f_N, g_V, g_N)$, and Fréchet Jacobian.
   - Classical reaction–diffusion PDE predicates `IsReactionDiffusionSolOn` (on $[-L, L]$ with
     homogeneous Neumann no-flux boundary conditions) and `IsWholeLineRDSol` (on $\mathbb{R}$),
     Gaussian and linear initial perturbations, and exact spatial coordinate rescaling
     $X \mapsto \sqrt{D_1 / D_2}\,X$ across positive diffusivities.
2. **Single-Cell ($D = 0$) Dynamics & Multiplicity (`SingleCell.lean`)**:
   - Bidirectional embedding of diffusionless single-cell trajectories as spatially homogeneous
     reaction–diffusion solutions, $\psi$-invariance of single-cell equilibria, a priori reversal
     potential bounds, universal existence of equilibria, positive invariance of the gating
     interval $[0, 1]$, nonlinear local asymptotic stability via planar indirect Lyapunov theory,
     and Chetaev saddle instability.
   - Rigorous rational Taylor enclosures proving equilibrium uniqueness of `baselineParams.withPsi psi`
     ($\bar{v}_1 = -0.2813$), three strictly ordered equilibria of `fig51eParams.withPsi psi`
     ($\bar{v}_1 = -0.24$), a stable focus at $\bar{v}_1 = -0.325$, a lower-branch stable node at
     $(\bar{v}_1, \psi) = (-0.24, 0.1)$, and bistable outer equilibria with a middle dissipative
     saddle at $(\bar{v}_1, \psi) = (-0.24, 0.5)$.
3. **Linear Stability & Absence of Turing Instability (`LinearStability.lean`)**:
   - Real and complexified linearized reaction–diffusion PDEs around $(V^*, N^*)$, first-order
     Fréchet remainder bounds, plane-wave dispersion equivalence, bounded-domain Neumann cosine
     standing-wave modes on $[-L, L]$, universal trace negativity ($T < 0$) and determinant
     positivity ($\Delta > 0$) for all $k \in \mathbb{R}$ when $D \ge 0$ and $\psi > 0$,
     exponential decay of all plane-wave and standing-wave modes (`not_hasTuringInstability`), and
     the guarded real quadratic formula ($T^2 - 4\Delta \ge 0$) vs. complex-conjugate focus regime
     ($T^2 - 4\Delta < 0$).
4. **Travelling-Wave ODE & Linearization (`TravellingWave.lean`)**:
   - Moving-frame coordinate $\zeta = X - c\tau$, equivalence between `IsWholeLineRDSol` and
     `IsMovingFrameRDSol`, stationary wave reduction `IsStationaryWaveCurve`, bijection with the
     $3\mathrm{D}$ first-order travelling-wave ODE `IsTravellingWaveODESol`, spatial reflection
     symmetry $c \leftrightarrow -c$, asymptotic equilibrium necessity as $\zeta \to \pm\infty$,
     homoclinic pulses `IsTravellingPulseSol` and heteroclinic fronts `IsTravellingFrontSol`,
     explicit $3 \times 3$ Fréchet Jacobian `travellingWaveJacobian`, characteristic cubic
     $\lambda^3 + P_2 \lambda^2 + P_1 \lambda + P_0 = 0$, and hyperbolic eigenvalue counts.
5. **Concrete Regimes & Spectral Synthesis (`Regimes.lean`)**:
   - Rational Taylor enclosures for the $\bar{v}_3$-sweep stable equilibria (`fig53aParams` at
     $\bar{v}_3 = -0.3462$ and `fig53fParams` at $\bar{v}_3 = -0.05565$), symmetry/decay/rescaling
     properties of the simulation initial conditions ($D = 0.0001$, $A_0 = 0.3$, $\sigma = 0.1$,
     $\varepsilon = 0.025$), and end-to-end travelling-wave Jacobian eigenvalue counts at
     $c = 0.006116$ (`pulseParams`) and $c = 0.0043$ (`frontParams`).

*Scope note*: The paper's numerical `AUTO-07P` continuation curves (Section 3, Figure 2 / Fig. 3.1),
method-of-lines PDE simulations (Section 5, 7 figures, compiled Figures 3–9), and numerical shooting
profiles (Section 6, 4 figures, compiled Figures 10–13) are formalized through their exact analytical
equations, rigorous rational Taylor enclosures of equilibria and spectra, and linear/hyperbolic
stability theorems rather than floating-point numerical integration. See `## Formalization Notes`
for three mathematical statement discrepancies resolved during formalization.

## Module Map

| File | Summary |
|:--- |:--- |
| `Papers/arxiv_2111_00168/Model.lean` | Nondimensionalised Morris–Lecar RD model, channel calculus, Jacobian, PDE definitions, and diffusivity rescaling |
| `Papers/arxiv_2111_00168/SingleCell.lean` | Single-cell ($D = 0$) ODE embedding, biophysical bounds, Lyapunov/Chetaev stability, and $\bar{v}_1$/$\psi$ multiplicity enclosures |
| `Papers/arxiv_2111_00168/LinearStability.lean` | Linearized RD PDE, plane-wave and Neumann standing-wave dispersion, absence of Turing instability, and discriminant regimes |
| `Papers/arxiv_2111_00168/TravellingWave.lean` | Moving-frame PDE, $3\mathrm{D}$ travelling-wave ODE, pulses and fronts, $3 \times 3$ Jacobian, characteristic cubic, and hyperbolic root counts |
| `Papers/arxiv_2111_00168/Regimes.lean` | $\bar{v}_3$-sweep stability proofs, simulation perturbation/rescaling theorems, and pulse/front travelling-wave spectral synthesis |
