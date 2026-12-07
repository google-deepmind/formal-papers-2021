# Relativistic Formulation of Curl Force, Relativistic Kapitza Equation and Trapping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Partha Guha and Sudip Garai**, *"Relativistic formulation of curl force, relativistic Kapitza equation and trapping"*, [`arXiv:2110.09853v1`](https://arxiv.org/abs/2110.09853) (`math-ph`).

## Overview & Scope

All formalizable analytic derivations, Euler–Lagrange equations, Hamiltonian formulations, first integrals, non-relativistic limits (`c → +∞`), time-rescaling identities, and formalization notes counterexamples from `arXiv:2110.09853v1` are formalized inside `namespace Papers.arxiv_2110_09853` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

The qualitative numerical phase-space trajectories displayed in Figures 1–3 of the source preprint are illustrative numerical plots rather than formal theorem statements and lie outside the scope of this analytic formalization.

## Module Structure & Source Correspondence

| Paper Section (`curl_rel_trap_v7.tex`, `arXiv:2110.09853v1`) | Lean Module | Key Declarations |
|---|---|---|
| **Section 1** (Liouville divergence & classical Kapitza equations) | [`LinearCurlAndSaddles.lean`](Papers/arxiv_2110_09853/LinearCurlAndSaddles.lean) | `phaseSpaceDivergence_eq_zero`, `kapitzaLagrangian`, `IsClassicalKapitzaSolution`, `eulerLagrange_kapitzaLagrangian` |
| **Section 2** (Berry–Shukla quadratic curl forces & planar curl) | [`LinearCurlAndSaddles.lean`](Papers/arxiv_2110_09853/LinearCurlAndSaddles.lean) | `quadraticPotential`, `berryShuklaHamiltonian`, `berryShuklaForce`, `planarCurl_berryShuklaForce`, `planarCurl_berryShuklaForce_ne_zero_iff`, `berryShuklaHamiltonian_kapitzaSpec` |
| **Section 2.1** (Rotating saddle potential & equations of motion) | [`LinearCurlAndSaddles.lean`](Papers/arxiv_2110_09853/LinearCurlAndSaddles.lean) | `saddlePotential`, `rotationMatrix`, `rotatedSaddlePotential`, `rotatedSaddlePotential_eq_trig`, `rotatingSaddleLagrangian`, `eulerLagrange_rotatingSaddleLagrangian` |
| **Section 2.1.1** (Cubic monkey saddle generalized Kapitza equations) | [`LinearCurlAndSaddles.lean`](Papers/arxiv_2110_09853/LinearCurlAndSaddles.lean) | `monkeySaddleRe`, `monkeySaddleIm`, `monkeySaddlePotential`, `monkeySaddleLagrangian`, `eulerLagrange_monkeySaddleLagrangian` |
| **Section 3.1** (line 364: classical Kapitza energy & Fradkin integrals) | [`LinearCurlAndSaddles.lean`](Papers/arxiv_2110_09853/LinearCurlAndSaddles.lean) | `kapitzaHamiltonian`, `kapitzaFradkinInvariant`, `deriv_kapitzaHamiltonian_eq_zero`, `deriv_kapitzaFradkinInvariant_eq_zero` |
| **Section 3** (Relativistic Lagrangian & Goldstein semi-relativistic limit) | [`RelativisticKapitza.lean`](Papers/arxiv_2110_09853/RelativisticKapitza.lean) | `nonRelativisticLagrangian`, `relativisticParticleLagrangian`, `relativisticLorentzGamma`, `one_sub_two_lagrangian_div_eq`, `binomialApproxLagrangian`, `goldsteinSemiRelativisticLagrangian`, `tendsto_binomialApprox_sub_goldstein_atTop` |
| **Section 3.1** (**Lemma 3.1** & **Proposition 3.1**: Relativistic Kapitza Equations) | [`RelativisticKapitza.lean`](Papers/arxiv_2110_09853/RelativisticKapitza.lean) | `kapitzaGamma`, `kapitzaGammaX`, `kapitzaGammaY`, `IsSubluminalKapitzaVel`, `kapitza_coupling_det_eq`, `eulerLagrange_relativisticPotential_iff`, `eulerLagrange_relativisticKapitza_iff`, `IsRelativisticKapitzaSolution`, `relativisticKapitza_iff_eulerLagrange` |
| **Section 3.1** (**Corollary 3.1**: non-relativistic limit `c → +∞`) | [`RelativisticKapitza.lean`](Papers/arxiv_2110_09853/RelativisticKapitza.lean) | `tendsto_relativisticKapitza_rhs_atTop` |
| **Section 3.1** (**Proposition 3.2**: Hamiltonian formulation & energy conservation) | [`RelativisticKapitza.lean`](Papers/arxiv_2110_09853/RelativisticKapitza.lean) | `relKapitzaMomentumX`, `relKapitzaMomentumY`, `kapitzaGammaMom`, `relativisticKapitzaCanonicalHamiltonian`, `relativisticKapitza_iff_hamiltonian`, `legendreEnergy_relativisticKapitza_eq`, `deriv_relativisticKapitzaEnergy_eq_zero` |
| **Section 3.2** (Relativistic rotating saddle & non-relativistic limit) | [`RotatingAndFlappingSaddles.lean`](Papers/arxiv_2110_09853/RotatingAndFlappingSaddles.lean) | `relativisticRotatingSaddleLagrangian`, `IsRelativisticRotatingSaddleSolution`, `isRelativisticRotatingSaddleSolution_iff_kapitza`, `tendsto_relativisticRotatingSaddle_rhs_atTop` |
| **Section 3.2** (Relativistic monkey saddle & rotating monkey saddle) | [`RotatingAndFlappingSaddles.lean`](Papers/arxiv_2110_09853/RotatingAndFlappingSaddles.lean) | `IsRelativisticMonkeySaddleSolution`, `eulerLagrange_relativisticMonkeySaddle_iff`, `IsRelativisticRotatingMonkeySaddleSolution` |
| **Section 3.3** (Nonlinear flapping saddle & Mathieu specialization) | [`RotatingAndFlappingSaddles.lean`](Papers/arxiv_2110_09853/RotatingAndFlappingSaddles.lean) | `nonlinearFlappingPotential`, `partialFst_nonlinearFlappingPotential`, `partialSnd_nonlinearFlappingPotential`, `mathieuSpecialization_flapping` |
| **Section 3.3** (Generalized flapping-and-spinning saddle & `τ = ω t` rescaling) | [`RotatingAndFlappingSaddles.lean`](Papers/arxiv_2110_09853/RotatingAndFlappingSaddles.lean) | `generalizedFlappingPotential`, `relativisticFlappingLagrangian`, `flappingPolyProfileG`, `flappingPolyProfileF`, `IsRelativisticFlappingSaddleSolution`, `isRelativisticFlappingSaddleSolution_id_iff`, `timeRescale_second_deriv`, `isRelativisticFlappingSaddleSolution_timeRescale_iff` |
| **Formalization notes counterexamples** | [`ErrataNotes.lean`](Papers/arxiv_2110_09853/ErrataNotes.lean) | `erratum_corollary3_1_counterexample`, `deriv_effectiveKapitzaHamiltonian_px`, `erratum_proposition3_2_counterexample`, `erratum_rotatingSaddle_limit_counterexample`, `erratum_nonlinearFlapping_counterexample`, `erratum_flappingCoupling_counterexample` |

Lean modules: `Papers/arxiv_2110_09853/*.lean` (`LinearCurlAndSaddles.lean`, `RelativisticKapitza.lean`, `RotatingAndFlappingSaddles.lean`, `ErrataNotes.lean`). Details of typographical sign and differentiation discrepancies in the compiled source are documented in `## Formalization Notes`.

## Formalization Notes

All items below refer to the compiled LaTeX source `curl_rel_trap_v7.tex` of Partha Guha and Sudip Garai, *Relativistic formulation of curl force, relativistic Kapitza equation and trapping* (`arXiv:2110.09853v1`). Compiling Lean 4 counterexamples on genuine carriers satisfying all standing and local assumptions of the paper are formalized in [`ErrataNotes.lean`](Papers/arxiv_2110_09853/ErrataNotes.lean).

### 1. Sign of the `k y` term in Corollary 3.1 (`arXiv:2110.09853v1`, Section 3.1, Eq. (3.11), line 340)

* **Source statement**: In the non-relativistic limit (`c → +∞`), Corollary 3.1 prints the second equation as
  $$\ddot{y} - ky + bx = 0.$$
* **Note**: In Proposition 3.1 (Eq. (3.9), line 319), the relativistic `y`-equation is
  $$\ddot{y} = \frac{\dot{x}\dot{y}}{\Gamma c^2}(kx + by) + \frac{1}{\Gamma\Gamma_y^2}(-ky + bx),$$
  whose right-hand side converges as `c → +∞` to `-ky + bx`, yielding `\ddot{y} + ky - bx = 0` (matching Section 2.1, Eq. (2.10) at `ω = 0`, and the Euler–Lagrange equation of `L = \frac{1}{2}(\dot{x}^2 - \dot{y}^2) - \frac{1}{2}k(x^2 - y^2) - bxy`).
* **Counterexample and formalization**: For `k = 1, b = 0`, the genuine `C^2` solution `(x(t), y(t)) = (0, \cos t)` of `IsClassicalKapitzaSolution` satisfies `\ddot{y}(0) - k y(0) + b x(0) = -2 ≠ 0` (`erratum_corollary3_1_counterexample` in [`ErrataNotes.lean`](Papers/arxiv_2110_09853/ErrataNotes.lean)). The sharp limit `\ddot{x} \to -(kx + by)`, `\ddot{y} \to -ky + bx` is proved in `tendsto_relativisticKapitza_rhs_atTop` in [`RelativisticKapitza.lean`](Papers/arxiv_2110_09853/RelativisticKapitza.lean).

### 2. Momentum dependence of `\Gamma(p_x, p_y)` in Proposition 3.2 (`arXiv:2110.09853v1`, Section 3.1, lines 345–357)

* **Source statement**: Proposition 3.2 writes
  $$H = \frac{p_x^2 - p_y^2}{2\Gamma} + U(x, y)$$
  and states `\dot{x} = \partial H / \partial p_x = p_x / \Gamma` and `\dot{y} = \partial H / \partial p_y = -p_y / \Gamma`.
* **Note**: On canonical phase space `(x, y, p_x, p_y)`, `\Gamma = \sqrt{1 + p_x^2/c^2 - p_y^2/c^2}` depends on `p_x` and `p_y`. Differentiating `H_{\mathrm{eff}}(x, y, p_x, p_y) = (p_x^2 - p_y^2)/(2\Gamma) + U(x, y)` with respect to `p_x` yields
  $$\frac{\partial H_{\mathrm{eff}}}{\partial p_x} = \frac{p_x}{\Gamma}\left(1 - \frac{p_x^2 - p_y^2}{2c^2\Gamma^2}\right),$$
  which equals `p_x / \Gamma` only if `\Gamma` is held fixed during differentiation. The canonical Legendre transform `H_{\mathrm{can}} = p_x \dot{x} + p_y \dot{y} - L` of `L = -c^2/\Gamma - U(x, y)` is instead `H_{\mathrm{can}} = c^2 \Gamma + U(x, y)`.
* **Counterexample and formalization**: At the admissible relativistic momentum state `(c, p_x, p_y) = (1, 1, 0)` (`\Gamma = \sqrt{2}`), `\partial_{p_x} H_{\mathrm{eff}} = \frac{3}{4\sqrt{2}} \neq \frac{1}{\sqrt{2}} = p_x / \Gamma`, whereas `\partial_{p_x} H_{\mathrm{can}} = \frac{1}{\sqrt{2}}` (`deriv_effectiveKapitzaHamiltonian_px` and `erratum_proposition3_2_counterexample` in [`ErrataNotes.lean`](Papers/arxiv_2110_09853/ErrataNotes.lean)). The exact canonical Hamiltonian formulation and conservation law `d H_{\mathrm{can}}/dt = 0` are proved in `relativisticKapitza_iff_hamiltonian` and `deriv_relativisticKapitzaEnergy_eq_zero` in [`RelativisticKapitza.lean`](Papers/arxiv_2110_09853/RelativisticKapitza.lean).

### 3. Sign of `\Lambda y \sin(2\omega t)` in the non-relativistic rotating saddle limit (`arXiv:2110.09853v1`, Section 3.2, line 431)

* **Source statement**: Line 431 writes the non-relativistic limit of the rotating saddle `x`-equation as
  $$\ddot{x} + \Lambda x\cos(2\omega t) - \Lambda y\sin(2\omega t) = 0.$$
* **Note**: In Eq. (3.16) (lines 377–379), the restoring term is `-\frac{1}{\Gamma\Gamma_x^2}\Lambda(x\cos(2\Gamma\omega t) + y\sin(2\Gamma\omega t))`, which converges as `c → +∞` to `-\Lambda(x\cos(2\omega t) + y\sin(2\omega t))`, yielding `\ddot{x} + \Lambda x\cos(2\omega t) + \Lambda y\sin(2\omega t) = 0` (matching Section 2.1, Eq. (2.10)).
* **Counterexample and formalization**: At `\Lambda = 1, \omega = \pi/4, t = 1, x = 0, y = 1`, the true limit is `-1` while the printed expression gives `+1` (`erratum_rotatingSaddle_limit_counterexample` in [`ErrataNotes.lean`](Papers/arxiv_2110_09853/ErrataNotes.lean)). The exact `c → +∞` limit is proved in `tendsto_relativisticRotatingSaddle_rhs_atTop` in [`RotatingAndFlappingSaddles.lean`](Papers/arxiv_2110_09853/RotatingAndFlappingSaddles.lean).

### 4. Chain-rule derivative `g'` and sign of `\ddot{y}` in the nonlinear flapping potential (`arXiv:2110.09853v1`, Section 3.3, line 497)

* **Source statement**: For `\mathcal{U}(x, y, t) = A_{\mathrm{RF}}\cos(\omega t)g(\frac{1}{2}(x^2 - y^2))` (line 492), line 497 writes Newton's equations as
  $$\ddot{x} = -A_{\mathrm{RF}}\cos(\omega t)\,x\,g\!\left(\frac{1}{2}(x^2 - y^2)\right), \qquad \ddot{y} = -A_{\mathrm{RF}}\,y\cos(\omega t)\,g\!\left(\frac{1}{2}(x^2 - y^2)\right).$$
* **Note**: Differentiating `\mathcal{U}(x, y, t)` with respect to `x` and `y` via the chain rule yields `g'(\frac{1}{2}(x^2 - y^2))` in place of `g(\frac{1}{2}(x^2 - y^2))` and the opposite sign `+\partial_y\mathcal{U} \mapsto -\partial_y\mathcal{U} = +A_{\mathrm{RF}}\cos(\omega t)\,y\,g'(\frac{1}{2}(x^2 - y^2))` in the `y`-equation.
* **Counterexample and formalization**: Evaluated at `(x, y) = (1, 0)` for `g(u) = u^2` (`A_{\mathrm{RF}} = 1, \omega = 0, t = 0`), `-\partial_x \mathcal{U}(1, 0, 0) = -1 \neq -1/4`, and at `(x, y) = (0, 1)` for `g = \mathrm{id}`, `-\partial_y \mathcal{U}(0, 1, 0) = 1 \neq -1/2` (`erratum_nonlinearFlapping_counterexample` in [`ErrataNotes.lean`](Papers/arxiv_2110_09853/ErrataNotes.lean)). Exact chain-rule partial derivatives and the linear Mathieu specialization are proved in `partialFst_nonlinearFlappingPotential`, `partialSnd_nonlinearFlappingPotential`, and `mathieuSpecialization_flapping` in [`RotatingAndFlappingSaddles.lean`](Papers/arxiv_2110_09853/RotatingAndFlappingSaddles.lean).

### 5. Missing `\Lambda = 2A` prefactor on the second bracket of Eqs. (3.25)–(3.26) (`arXiv:2110.09853v1`, Section 3.3, lines 547–559)

* **Source statement**: Eqs. (3.25)–(3.26) include the coupling factor `\Lambda` on the first bracket while omitting `\Lambda` from the second bracket.
* **Note**: When `g = \mathrm{id}`, `f = \mathrm{id}`, and `\Lambda = 2A`, `\hat{\mathcal{U}}(x, y, t) = A((x^2 - y^2)\cos(2\omega t) + 2xy\sin(2\omega t))` reduces to the rotating saddle potential (`generalizedFlappingPotential_id_eq_rotatedSaddle`), whose Eqs. (3.16)–(3.17) carry the common prefactor `\Lambda` on both brackets.
* **Counterexample and formalization**: At `c = 1, \Lambda = 2, \omega = 0, t = 0, (x, y) = (1, 0)` with `g = f = \mathrm{id}`, `relRotatingSaddleRhsX` equals `-2`, whereas the second bracket without `\Lambda` evaluates to `-1` (`erratum_flappingCoupling_counterexample` in [`ErrataNotes.lean`](Papers/arxiv_2110_09853/ErrataNotes.lean)). Both the consistent system (`IsRelativisticFlappingSaddleSolution`) and the literal printed system (`IsRelativisticFlappingSaddlePrintedSolution`) are formalized in [`RotatingAndFlappingSaddles.lean`](Papers/arxiv_2110_09853/RotatingAndFlappingSaddles.lean).

## Source & Attribution

* **Title**: *Relativistic formulation of curl force, relativistic Kapitza equation and trapping*
* **Authors / Creators**: Partha Guha, Sudip Garai
* **Source & Version**: [`arXiv:2110.09853v1`](https://arxiv.org/abs/2110.09853) (`https://arxiv.org/abs/2110.09853`)
* **Copyright**: Copyright © 2021 Partha Guha, Sudip Garai (retained under the source license)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modification / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2110_09853/*.lean`) and accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint.
* **Non-Endorsement**: Neither the original authors nor arXiv endorse this formalization.
