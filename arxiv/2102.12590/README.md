# Lean 4 Formalization of `arXiv:2102.12590v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Jamilu Hassan, Salim Messaoudi, Toufic
Arwadi, and Mohammad Hindi, *Theoretical and numerical study of the decay in a viscoelastic Bresse
System* (`arXiv:2102.12590v1`, `math.AP`), strictly inside `namespace Papers.arxiv_2102_12590`
and depending only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Theoretical and numerical study of the decay in a viscoelastic Bresse System*
- **Author(s)**: Jamilu Hassan, Salim Messaoudi, Toufic Arwadi, Mohammad Hindi (typeset on the
  source manuscript title page as Jamilu Hashim Hassan, Salim A. Messaoudi, Toufic El-Arwadi,
  Mohamad El Hindi)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.12590 (`arXiv:2102.12590v1`); arXiv math.AP
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, proposition, lemma, corollary, and counterexample in
  `Papers/arxiv-2102.12590` relies solely on **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`). Upstream moving-boundary Leibniz differentiation uses the standard-axiom leaf
  `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`.
- **Mathematical coverage**: All compiled definitions, weak/strong well-posedness results
  (Theorem 2.1), energy dissipation and memory inequalities (Lemmas 2.1–2.5, Corollaries 2.1 and
  5.1, Lemmas 5.1–5.3), multiplier estimates (Lemmas 3.1–3.6), equal-speed decay (Theorem 4.1,
  Remarks 4.1–4.2, Example 4.1), unequal-speed decay (Theorem 5.1, Examples 5.1–5.2), joint
  non-vacuity witnesses (`equalSpeed_decay_nonvacuous_witness`, `unequalSpeed_decay_nonvacuous_witness`),
  and the Section 6.1 finite-element / implicit-Euler scheme (`discreteEnergy_nonneg`,
  `existsUnique_implicitEulerStep_femP1`, `exists_implicitEulerStep_femP1_discreteEnergy_pos`) are
  formalized in Lean 4. Section 6.2 (`main.tex:1043-1163`, Figures 1–13) reports numerical plots
  from executing the discrete scheme on benchmark parameters rather than deductive theorems.
- **Source discrepancies**: Six typographical/algebraic discrepancies in `arXiv:2102.12590v1` are
  verified with formal counterexample theorems and repaired in `Papers.arxiv_2102_12590`; see
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Main Contents | Source Reference |
| --- | --- | --- |
| `Papers.arxiv_2102_12590` (`Papers/arxiv-2102.12590.lean`) | Public re-export of all 24 submodules | `arXiv:2102.12590v1` |
| `Defs.lean` | `BresseParams`, wave speeds, spatial-mean shift, `(A1)` and `(A2)` | Sec. 1–2 (`main.tex:240-470`) |
| `Spaces.lean` | `SpaceL2`, `MeanZeroL2`, `SpaceH1`, `DirichletH1`, `MeanZeroH1`, `SpaceH2`, `DirichletH2`, `NeumannH2`, `MeanZeroNeumannH2`, integration by parts | Sec. 2 (`main.tex:420-430`) |
| `Solutions.lean` | `memoryConv`, `dtL2`, `dtH1`, `dttL2`, `IsWeakSolution`, `IsStrongSolution`, `energy`, `energyStar`, `energyDeriv` | Sec. 1–2, 5 (`main.tex:290-445,820-836`) |
| `Preliminaries.lean` | Lemma 2.1 (`l1s2`), spatial-mean ODEs, PDE shift invariance, `errata_meanZeroCoeff4_printed_counterexample` | Sec. 2 (`main.tex:359-420`) |
| `Coercivity.lean` | Poincaré inequalities (`DirichletH1`, `MeanZeroH1`), antiderivative `primH1`, small-`l` energy coercivity | Sec. 2–3 (`main.tex:420-465`) |
| `MemoryInequalities.lean` | Lemma 2.3 (`l3s2`), general Hölder memory inequality (`l4s2`/`l6s2`), Lemma 2.5 (`l8s2`) | Sec. 2 (`main.tex:447-469`) |
| `FourierModes.lean` | Sine/cosine Hilbert bases, `sinModeH1/H2`, `cosModeH1/H2`, eigenvalue and `H^1`/`H^2` norm identities | Sec. 2 (`main.tex:427-439`) |
| `Existence.lean` | 6D Volterra modal ODEs, single-mode strong solutions, mode energy dissipation | Sec. 2 (`t1s2`, `main.tex:427-439`) |
| `GalerkinModal.lean` | Modal series expansions, uniqueness of weak solutions, Galerkin truncations | Sec. 2 (`t1s2`, `main.tex:427-439`) |
| `EnergyDissipation.lean` | Global existence of strong solutions (`exists_strongSolution`) | Sec. 2 (`t1s2`, `main.tex:427-439`) |
| `WeakWellPosedness.lean` | `exists_unique_weakSolution` (Theorem 2.1), `exists_galerkin_strongSolution_approx` | Sec. 2 (`t1s2`, `main.tex:427-439`) |
| `EnergyBalance.lean` | `hasDerivWithinAt_energy_strong` (Lemma 2.2), monotonicity of energy | Sec. 2 (`l2s2`, `main.tex:440-445`) |
| `Multipliers.lean` | Lemma 2.4 (`l4s2`), Corollary 2.1 (`c1s2`), multipliers `I₁`–`I₆`, Lemma 3.1 (`l1s3`) | Sec. 2–3 (`main.tex:450-513`) |
| `MultipliersErratum.lean` | `errata_multiplierI1_printed_counterexample` (`δ ≤ 1` in (3.1)) | Sec. 3 (`l1s3`, `main.tex:484`) |
| `MultipliersUpper.lean` | Lemmas 3.2–3.6 (`l2s3`–`l6s3`), `errata_multiplierI6_printed_counterexample`, `errata_multiplierI6_deriv_printed_counterexample`, `errata_multiplierI6_eps0_printed_counterexample` | Sec. 3 (`main.tex:516-637`) |
| `Lyapunov.lean` | `lyapunovL`, `lyapunovSmallLThreshold`, `lyapunovL_equiv_energy`, `lyapunovL_deriv_general`, `lyapunovL_deriv_equalWaveSpeeds` | Sec. 4 (`main.tex:646-783`) |
| `EqualSpeedDecayCore.lean` | Linear and nonlinear differential-inequality decay engines | Sec. 4 (`main.tex:730-783`) |
| `EqualSpeedDecay.lean` | Theorem 4.1 (`equalSpeed_decay`), Remarks 4.1–4.2, Example 4.1, `equalSpeed_decay_nonvacuous_witness` | Sec. 4 (`t1s4`, `r1s4`, `ex1s4`, `main.tex:646-793`) |
| `SecondOrderEnergy.lean` | Differentiated system `(P_*)`, Lemmas 5.1–5.2, Corollary 5.1, Lemma 5.3 (both per-solution and uniform-constant forms) | Sec. 5 (`l5s2`, `l6s2`, `c2s2`, `l1s5`, `main.tex:805-904`) |
| `SecondOrderErratum.lean` | `errata_corollary51_rho_counterexample` (`2 / ρ₁` vs `2 / ρ₂`) | Sec. 5 (`c2s2`, `main.tex:870`) |
| `UnequalSpeedGalerkin.lean` | Single-mode and Galerkin solutions of `(P_*)`, uniform initial bound `galerkin_initial_energyStar_le` | Sec. 5 (`t1s5`, `main.tex:930-964`) |
| `UnequalSpeedApprox.lean` | `unequalSpeed_decay_strong_uniform`, Galerkin limit `unequalSpeed_decay_of_strongSolution` | Sec. 5 (`t1s5`, `main.tex:930-964`) |
| `DifferentSpeedDecay.lean` | Theorem 5.1 (`unequalSpeed_decay`), Examples 5.1–5.2, `unequalSpeed_decay_nonvacuous_witness` | Sec. 5 (`t1s5`, `main.tex:930-975`) |
| `DiscreteScheme.lean` | Uniform partition, `P₁` FEM subspace `femSubspaceP1`, implicit Euler step existence/uniqueness, discrete energy `discreteEnergy_nonneg` | Sec. 6.1 (`main.tex:990-1042`) |

## Formalization Notes

The following discrepancies in the compiled TeX of Jamilu Hassan, Salim Messaoudi, Toufic
Arwadi, and Mohammad Hindi, *Theoretical and numerical study of the decay in a viscoelastic Bresse
System* (`arXiv:2102.12590v1`, `main.tex`), were identified
during formalization, verified via explicit counterexample theorems under standard Lean axioms in
`namespace Papers.arxiv_2102_12590`, and repaired so that all downstream lemmas and main decay
theorems hold unconditionally as formalized.

### 1. Sign of the second term in `a₄` (`main.tex:400`)

- **Source location**: `main.tex:400` (`arXiv:2102.12590v1`, Section 2).
- **Printed formula**:
  $$a_4 = \left(1 - \frac{k_1}{\rho_2 a_0^2}\right)\int_0^L \psi_0(x)\,dx + \frac{l k_1}{\rho_2 a_0^2}\int_0^L w_0(x)\,dx.$$
- **Discrepancy**: With the `+` sign on the second term, the shifted shear angle $\widetilde\psi(x, 0)$
  fails to have zero spatial mean $\int_0^L \widetilde\psi(x, t)\,dx = 0$ (`main.tex:411`). Evaluating
  at unit parameters $(L, l, k_1, k_2, k_3, \rho_1, \rho_2) = (1, 1, 1, 1, 1, 1, 1)$ and initial data
  $(\psi_0, \psi_1, w_0, w_1) = (0, 0, 1, 0)$ yields $\int_0^L \widetilde\psi_{\mathrm{printed}}(x, 0)\,dx = -1 \ne 0$.
- **Formal counterexample**: `Papers.arxiv_2102_12590.errata_meanZeroCoeff4_printed_counterexample`
  (`Papers/arxiv-2102.12590/Preliminaries.lean`).
- **Repair**: Using `- \frac{l k_1}{\rho_2 a_0^2}\int_0^L w_0(x)\,dx` in
  `Papers.arxiv_2102_12590.BresseParams.meanZeroCoeff4` (`Papers/arxiv-2102.12590/Defs.lean`)
  gives $\int_0^L \widetilde\psi(x, t)\,dx = 0$ and $\int_0^L \widetilde w(x, t)\,dx = 0$ for all $t$
  (`integral_shiftPsi_eq_zero`, `integral_shiftW_eq_zero`, `shift_pde_invariance`).

### 2. Undefined coefficient `b` in multiplier `I₆` (`main.tex:603`)

- **Source location**: Lemma 3.6 (`main.tex:603`, `arXiv:2102.12590v1`, Section 3).
- **Printed formula**:
  $$I_6(t) := \rho_2\int_0^L \psi_t(\varphi_x + \psi + l w)\,dx + \frac{b\rho_1}{k_1}\int_0^L \varphi_t\psi_x\,dx - \frac{\rho_1}{k_1}\int_0^L \varphi_t\int_0^t g(t-s)\psi_x(s)\,ds\,dx.$$
- **Discrepancy**: The symbol $b$ is undefined in the paper and must equal $k_2$ for the cross-term
  cancellation yielding (3.6) (`main.tex:606-608`, `615-617`, `624-626`) to hold. For any
  $b \neq k_2$, the functional value differs from the repaired $I_6$.
- **Formal counterexample**: `Papers.arxiv_2102_12590.errata_multiplierI6_printed_counterexample`
  (`Papers/arxiv-2102.12590/MultipliersUpper.lean`).
- **Repair**: Setting $b = k_2$ in `Papers.arxiv_2102_12590.multiplierI6`
  (`Papers/arxiv-2102.12590/Multipliers.lean`) yields Lemma 3.6 (`multiplierI6_deriv_le`,
  `Papers/arxiv-2102.12590/MultipliersUpper.lean`) and all Section 4–5 Lyapunov estimates.

### 3. Spatial vs. time derivative in the proof of Lemma 3.6 (`main.tex:617`)

- **Source location**: Proof of Lemma 3.6 (`main.tex:617`, `arXiv:2102.12590v1`, Section 3).
- **Printed formula**: The intermediate derivative identity writes
  $\left(\frac{k_2 \rho_1}{k_1} - \rho_2\right)\int_0^L \varphi_x \psi_{xt}\,dx$ rather than
  $\left(\frac{k_2 \rho_1}{k_1} - \rho_2\right)\int_0^L \varphi_t \psi_{xt}\,dx$.
- **Discrepancy**: Unlike the statement (3.6) (`main.tex:608`, which correctly contains
  $\varphi_t \psi_{xt}$), integrating by parts on $\varphi_t \psi_x$ in $I_6'(t)$ produces
  $\varphi_t \psi_{xt}$, which is orthogonal to $\varphi_x \psi_{xt}$ for suitable profiles (e.g.,
  $\varphi_t(x) = x(1-x) \in H^1_0(0,1)$ and $\psi_{xt}(x) = x(1-x)$) whenever
  $k_2\rho_1 / k_1 \neq \rho_2$.
- **Formal counterexample**:
  `Papers.arxiv_2102_12590.errata_multiplierI6_deriv_printed_counterexample`
  (`Papers/arxiv-2102.12590/MultipliersUpper.lean`).
- **Repair**: Using $\varphi_t\psi_{xt}$ matches (3.6) (`main.tex:608`) and proves
  `Papers.arxiv_2102_12590.multiplierI6_deriv_le`.

### 4. Density factor `2 / ρ₁` instead of `2 / ρ₂` in Corollary 5.1 (`main.tex:870`)

- **Source location**: Proof of Corollary 5.1 ((5.5), `main.tex:870`,
  `arXiv:2102.12590v1`, Section 5).
- **Printed inequality**:
  $$\int_0^L (\psi_{tt}^2 + \psi_{0xx}^2)\,dx \le \frac{2}{\rho_1} E_*(t) + \int_0^L \psi_{0xx}^2\,dx.$$
- **Discrepancy**: In the second-order energy $E_*(t)$ (`main.tex:828`), the kinetic term of
  $\psi_{tt}$ carries coefficient $\frac{1}{2}\rho_2$, not $\frac{1}{2}\rho_1$, so
  $\|\psi_{tt}\|_{L^2}^2 \le \frac{2}{\rho_2} E_*(t)$. Whenever $\rho_1 > \rho_2$ (e.g.,
  $\rho_1 = 2, \rho_2 = 1$, which also satisfies the unequal wave-speed hypothesis
  $\rho_1 / k_1 \neq \rho_2 / k_2$), the printed inequality with $2 / \rho_1$ fails.
- **Formal counterexample**: `Papers.arxiv_2102_12590.errata_corollary51_rho_counterexample`
  (`Papers/arxiv-2102.12590/SecondOrderErratum.lean`).
- **Repair**: Replacing $2 / \rho_1$ by $2 / \rho_2$ yields (5.5) and proves Corollary 5.1
  (`xi_mul_memoryConv_dtH1_le` and `xi_mul_memoryConv_dtH1_le_uniform` in
  `Papers/arxiv-2102.12590/SecondOrderEnergy.lean`).

### 5. Omitted upper bound `ε₀ ≤ 1` in Lemma 3.6 (`main.tex:602`)

- **Source location**: Lemma 3.6 ((3.6), `main.tex:602`, `arXiv:2102.12590v1`,
  Section 3).
- **Printed statement**: Claims (3.6) holds `\forall \varepsilon_0 > 0` (together with
  `\varepsilon_1, \varepsilon_2, \delta > 0`) for a constant `c > 0` independent of `\varepsilon_0`.
- **Discrepancy**: In `I₆'(t)`, the diagonal kinetic term $\rho_2\|\psi_t(t)\|_{L^2}^2$ has a fixed
  positive coefficient $\rho_2 > 0$, while the printed right-hand side controls $\|\psi_t(t)\|_{L^2}^2$
  only through $\frac{c}{\varepsilon_0}\|\psi_t(t)\|_{L^2}^2$. For any $(P, g)$ satisfying `(A1)`, the
  single `n = 0` Fourier mode with $\psi_1 = \cos\text{-mode}_0$ and all other initial components
  zero satisfies $I_6'(0) = \rho_2 > 0$ at $t = 0$, whereas the printed right-hand side collapses to
  $\frac{c}{\varepsilon_0} < \rho_2$ whenever $\varepsilon_0 > \max(1, c / \rho_2)$.
- **Formal counterexample**:
  `Papers.arxiv_2102_12590.errata_multiplierI6_eps0_printed_counterexample`
  (`Papers/arxiv-2102.12590/MultipliersUpper.lean`).
- **Repair**: Restricting to $0 < \varepsilon_0 \le 1$ in `Papers.arxiv_2102_12590.multiplierI6_deriv_le`
  (`Papers/arxiv-2102.12590/MultipliersUpper.lean`, matching the small-$\varepsilon_0$ choice used in
  Sections 4–5) gives $\rho_2 \le \frac{c}{\varepsilon_0}$ for $c \ge \rho_2 + (l\rho_2)^2 / 4$ and
  proves Lemma 3.6 and all downstream Lyapunov decay estimates.

### 6. Omitted upper bound `δ ≤ 1` in Lemma 3.1 (`main.tex:484`)

- **Source location**: Lemma 3.1 ((3.1), `main.tex:484`, `arXiv:2102.12590v1`,
  Section 3).
- **Printed statement**: Claims (3.1) holds `\forall \delta > 0` for a constant `c > 0`
  independent of `\delta`.
- **Discrepancy**: Differentiating `I₁(t)` produces the positive quadratic memory term
  $\|M_g(t)\|_{L^2}^2 = \|\int_0^t g(t - s)(\psi_x(t) - \psi_x(s))\,ds\|_{L^2}^2$ with coefficient $1$
  independent of $\delta$. Absorbing $\|M_g(t)\|_{L^2}^2 \le g_0 \cdot (g * \psi_x)(t)$ into
  $\frac{c}{\delta}\int_0^t g(t - s)\|\psi_x(t) - \psi_x(s)\|_{L^2}^2\,ds$ requires
  $g_0 \le c / \delta$, which fails for large $\delta > 1$. On the explicit `(A1)`–`(A2)` system
  $(L, l, k_1, k_2, k_3, \rho_1, \rho_2) = (\pi, 1/2, 1, 1, 1, 1, 1)$ with $g(t) = \frac{1}{2}e^{-t}$
  ($\xi \equiv 1, p = 1$), a single `n = 0` Fourier mode constructed via a non-singular $4 \times 4$
  initial-data system at $t_1 = 10^{-11}$ satisfies
  $\psi(t_1) = \psi_t(t_1) = \varphi_x(t_1) + \psi(t_1) + l w(t_1) = 0$ while
  $I_1'(t_1) = \|M_g(t_1)\|_{L^2}^2 > 0$, contradicting (3.1) for large $\delta > 1$.
- **Formal counterexample**:
  `Papers.arxiv_2102_12590.errata_multiplierI1_printed_counterexample`
  (`Papers/arxiv-2102.12590/MultipliersErratum.lean`).
- **Repair**: Restricting to $0 < \delta \le 1$ in `Papers.arxiv_2102_12590.multiplierI1_deriv_le`
  (`Papers/arxiv-2102.12590/Multipliers.lean`, matching the small-$\delta$ regime applied in
  Sections 4–5) bounds $\|M_g(t)\|_{L^2}^2$ by $\frac{g_0}{\delta}$ times the memory integral and
  proves Lemma 3.1 and all downstream decay estimates.

### Minor typographical notes (statement-consistent)

- **Lemma 5.3 proof (`main.tex:889`)**: The first term in (5.7) prints
  $\frac{\rho_1 k_2}{k_2} - \rho_2$ instead of $\frac{\rho_1 k_2}{k_1} - \rho_2$; the lemma statement
  (5.6) (`main.tex:884`) and the second term on `main.tex:890` both print the correct
  $\frac{\rho_1 k_2}{k_1} - \rho_2$, which is proved in `coupling_inner_dt_phi_deriv_dt_psi_le`
  (`Papers/arxiv-2102.12590/SecondOrderEnergy.lean`).
- **Theorem 5.1 (`main.tex:933`, Section 5)**: As stated explicitly in `main.tex:933`, the smallness
  constraint on curvature $l$ (`P.l ≤ lyapunovSmallLThreshold P g`, matching Theorem 4.1) is included
  in `Papers.arxiv_2102_12590.unequalSpeed_decay`.
