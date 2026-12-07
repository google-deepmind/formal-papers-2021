# Blow-up of solutions to semilinear wave equations with a time-dependent strong damping (`arXiv:2111.01433v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ahmad Z. Fino and Mohamed Ali Hamza, *Blow-up of solutions to semilinear wave equations with a time-dependent strong damping* (`arXiv:2111.01433v1`).

## Source & Attribution

- **Title**: *Blow-up of solutions to semilinear wave equations with a time-dependent strong damping*
- **Author(s)**: Ahmad Z. Fino, Mohamed Ali Hamza
- **Copyright**: Copyright © 2021 Ahmad Z. Fino, Mohamed Ali Hamza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.01433 (`arXiv:2111.01433v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

We formalize the Cauchy problem for the semilinear strongly damped wave equation on $\mathbb{R}^n$ ($n \ge 1$) with time-dependent damping exponent $\beta \in \mathbb{R}$ and supercritical power nonlinearity $p > 1$:

$$u_{tt} - \Delta u - (1 + t)^{-\beta} \Delta u_t = |u|^p, \qquad (u(0), u_t(0)) = (u_0, u_1) \in H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n).$$

All definitions, propositions, remarks, and the main finite-time blow-up theorem are formalized in Lean 4 under standard Lean axioms:

1. **Exponents & Canonical Sobolev Spaces (`Defs.lean`)**: The standing well-posedness exponent condition `IsAdmissibleExponent` ($1 < p$ for $n = 1, 2$; $1 < p \le n / (n - 2)$ for $n \ge 3$), the generalized Kato blow-up exponent condition `IsBlowUpExponent`, comparison with the Strauss exponent `straussExponent`, and the Hilbert-Sobolev spaces `H1Space n`, `H2Space n`, and `L2Space n` on `EuclideanSpace ℝ (Fin n)`.
2. **Frequency-Wise `2 × 2` ODE Propagator (`FourierODE.lean`)**: Construction of the non-autonomous fundamental matrix `odePropagator β ω t s` via Dyson series, cocycle laws, frequency-wise energy dissipation identities, and uniform symbol bounds across all $0 \le s \le t$, $\omega \ge 0$, and $\beta \in \mathbb{R}$.
3. **Fourier Multipliers & Sobolev Characterizations (`FourierSobolev.lean`)**: Real-preserving $L^2$ Fourier multipliers (`realEvenMultiplier`, `realRadialMultiplier`) and Plancherel characterizations of $\nabla u$ in $H^1(\mathbb{R}^n)$ and $\Delta u$ in $H^2(\mathbb{R}^n)$.
4. **Linear Homogeneous Propagator (`LinearHomogeneous.lean`, `LinearStrong.lean`)**: Strong solutions in $C^1([0, \infty); H^2(\mathbb{R}^n)) \cap C^2([0, \infty); L^2(\mathbb{R}^n))$, energy decay and linear $L^2$ growth estimates, unique continuous extension `linearPropagator` to $H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$, and the Duhamel kernel `duhamelKernel`.
5. **Linear Inhomogeneous & Semilinear Local Well-Posedness (`PowerNonlinearity.lean`, `LinearInhomogeneous.lean`, `LocalExistence.lean`)**: Gagliardo–Nirenberg embedding $H^1(\mathbb{R}^n) \hookrightarrow L^{2p}(\mathbb{R}^n)$, local Lipschitz continuity of $u \mapsto |u|^p$ from $H^1(\mathbb{R}^n)$ to $L^2(\mathbb{R}^n)$, Duhamel mild solutions, Banach fixed-point local existence, maximal lifespan $T_{\max} \in (0, \infty]$, and the blow-up alternative ($\|u(t)\|_{H^1} + \|u_t(t)\|_{L^2} \to \infty$ as $t \to T_{\max}^-$ when $T_{\max} < \infty$).
6. **Weak Formulation, Mild-to-Weak Equivalence & Finite-Time Blow-Up (`WeakSolution.lean`, `MildToWeak.lean`, `BlowUp.lean`)**: Weak solutions on $(0, T) \times \mathbb{R}^n$, smooth radial-temporal cutoff test functions $\psi(t, x) = \psi_1(x)^\ell \psi_2(t)^\eta$, equivalence from global mild solutions to global weak solutions, and the test-function proof of finite-time blow-up (`not_exists_globalMildSolution` and `blowUp_maximalMildSolution`) in both subcritical and critical generalized Kato regimes for $\beta \ge -1$ and $\beta < -1$ whenever $(u_0, u_1) \in (L^1 \cap H^1) \times (L^1 \cap L^2)$ satisfies $\int_{\mathbb{R}^n} u_1(x)\,dx > 0$.

## Module Map

- `Papers/arxiv_2111_01433/Defs.lean` — Admissible/Kato/Strauss exponents and canonical Sobolev spaces (`H1Space`, `H2Space`, `L2Space`).
- `Papers/arxiv_2111_01433/FourierODE.lean` — Non-autonomous `2 × 2` Fourier-mode ODE propagator and energy bounds.
- `Papers/arxiv_2111_01433/FourierSobolev.lean` — Real-even Fourier multipliers and Plancherel characterizations of $H^1$ and $H^2$.
- `Papers/arxiv_2111_01433/LinearHomogeneous.lean` — Two-parameter linear homogeneous propagator on $H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$.
- `Papers/arxiv_2111_01433/LinearStrong.lean` — $H^2$ strong solutions, energy identity, and unique continuous extension.
- `Papers/arxiv_2111_01433/PowerNonlinearity.lean` — Gagliardo–Nirenberg embedding $H^1 \hookrightarrow L^{2p}$ and local Lipschitz estimates for $|u|^p$.
- `Papers/arxiv_2111_01433/LinearInhomogeneous.lean` — Inhomogeneous Duhamel mild solutions, energy bounds, and semilinear mild formulation.
- `Papers/arxiv_2111_01433/LocalExistence.lean` — Uniqueness, Banach fixed-point local existence, maximal lifespan, and blow-up alternative.
- `Papers/arxiv_2111_01433/WeakSolution.lean` — Weak formulation and smooth radial-temporal cutoff test functions.
- `Papers/arxiv_2111_01433/MildToWeakDuhamel.lean` — Measurable space-time representatives and strong $H^2$ Duhamel regularity.
- `Papers/arxiv_2111_01433/MildToWeak.lean` — Equivalence from global mild solutions to global weak solutions.
- `Papers/arxiv_2111_01433/BlowUpEstimates.lean` — Cutoff derivative bounds and space-time comparison profiles.
- `Papers/arxiv_2111_01433/BlowUp.lean` — Finite-time blow-up in the subcritical and critical generalized Kato regimes.

## Formalization Notes

- **Test-function regularity (`WeakSolution.lean`)**: Definition 4 (and Remark 5) of the source preprint states $\psi \in C^2([0, T] \times \mathbb{R}^n)$ with compact support, which is not sufficient for the third-order mixed derivative $\Delta \psi_t$ appearing in the weak formulation. In the formalization, `IsWeakTestFun` strengthens this regularity requirement to compactly supported $\psi \in C^3(\mathbb{R} \times \mathbb{R}^n)$ (`ContDiff ℝ 3`), ensuring $\Delta \psi_t$ is well-defined and continuous while remaining satisfied by all smooth cutoff test functions used in the blow-up proof.
