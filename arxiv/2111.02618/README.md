# Schwarz–Pick Lemma for Harmonic and Hyperbolic Harmonic Functions (`arXiv:2111.02618v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adel Khalfallah, Bojana Purtić, and Miodrag Mateljević, *"Schwarz-Pick
Lemma for Harmonic and Hyperbolic Harmonic Functions"* (`arXiv:2111.02618v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions*
- **Author(s)**: Adel Khalfallah, Bojana Purtić, Miodrag Mateljević
- **Copyright**: Copyright © 2021 Adel Khalfallah, Bojana Purtić, Miodrag Mateljević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02618 (`arXiv:2111.02618v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All original mathematical definitions, intermediate lemmas, propositions, theorems, corollaries,
open-question resolutions, and counterexamples in `main.tex` (`arXiv:2111.02618v1`)—together with
the cited Borgwardt and Alzer volume-ratio bounds, the Khalfallah–Mateljević–Mhamdi origin
estimates (Theorem C and Corollary 1), and the $n = 3, x = 0$ case of Remark 1 used in the
proofs—are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Quoted background literature statements in Sections 1–2 (Theorem A, Theorem B away from
$n = 3, x = 0$, Colonna's and Kalaj–Vuorinen's planar harmonic Schwarz–Pick estimates, and
Theorem D) appear as motivating literature context and are not formalized:

- **Unit-ball volume ratios & spherical cap angle inequalities (`CapAngleInequalities.lean`)**:
  Borgwardt and Alzer sharp bounds on $\omega_*(n) = \omega_{n-1}/\omega_n$ and
  $\sigma_*(n) = \sigma_{n-1}/\sigma_n$, exact formulas for $(\sin \gamma_a)^{n-1}$ in dimensions
  $n = 2, 3$, monotonicity of $a + \cos \gamma(a)$ on $[0, 1]$, and the sharp inequalities
  $1 - a^2 \le (\sin \gamma_a)^{n-1} \le \frac{n-1}{4\sigma_*(n)}(1 - a^2)$ for $n \ge 4$ and
  $a \in [-1, 1]$ with exact equality characterizations.
- **Disproof of Liu's conjecture & refutation of the closing question
  (`LiuConjectureCounterexample.lean`)**:
  sharp origin gradient bounds for generalized $(\alpha, \beta)$-Poisson integrals, harmonic
  functions, and hyperbolic harmonic functions on $\mathbb{B}^n$; asymptotic limit
  $\lim_{\gamma \to 0^+} C_n(\gamma) = 1$; explicit spherical-cap Poisson extremal counterexamples
  disproving Liu's conjecture for all $n \ge 4$; and refutation of the closing question for all
  $n \ge 3$.
- **Higher-dimensional ($n \ge 3$) Schwarz–Pick inequalities & Poincaré contraction
  (`SchwarzPickInequalities.lean`, `PoincareContraction.lean`)**:
  sharp origin gradient bounds $|\nabla h(0)| \le \beta(1 - |h(0)|^2)$ for generalized
  $(\alpha, \beta)$-Poisson integrals, $|\nabla h(0)| \le \frac{n}{2}(1 - h(0)^2)$ for bounded
  harmonic functions, and $|\nabla h(0)| \le (n - 1)(1 - h(0)^2)$ for bounded hyperbolic harmonic
  functions (with strictness for $n \ge 4$); full-ball gradient bounds
  $|\nabla h(x)| \le \frac{n}{2}\frac{1 - h(x)^2}{1 - |x|}$ (harmonic) and
  $|\nabla h(x)| \le (n - 1)\frac{1 - h(x)^2}{1 - |x|^2}$ (hyperbolic harmonic); and the
  $(n - 1)$-Lipschitz Poincaré-ball distance contraction
  $d_{h_2}(h(x_1), h(x_2)) \le (n - 1)\, d_{h_n}(x_1, x_2)$.
- **Three-dimensional harmonic Schwarz–Pick theory
  (`ThreeDimHarmonic.lean`, `ThreeDimSliceKernel.lean`, `ThreeDimSliceBounds.lean`,
  `ThreeDimCapBound.lean`, `ThreeDimSchwarzPick.lean`)**:
  origin ($|\nabla u(0)| \le \frac{3}{2}(1 - u(0)^2)$) and inscribed-ball gradient bounds,
  sharp radial-derivative bounds
  $\frac{-3 - |x|u(x)}{1 - |x|^2}\frac{1 - u(x)^2}{2} \le D_r u(x) \le \frac{3 - |x|u(x)}{1 - |x|^2}\frac{1 - u(x)^2}{2}$,
  radial-integration distortion bound, spherical slice kernel monotonicity, pointwise lower bound
  $\frac{1}{2}\Phi_3(x, t) > \frac{3}{8}$, and one-dimensional spherical-cap extremal inequality,
  full-gradient bound $|\nabla u(x)| \le 2\frac{1 - u(x)^2}{1 - |x|^2}$, and $2$-Lipschitz
  Poincaré-ball contraction $d_{h_2}(u(x_1), u(x_2)) \le 2\, d_{h_3}(x_1, x_2)$ on $\mathbb{B}^3$.
- **Vector-valued harmonic and hyperbolic harmonic maps (`VectorSchwarzPick.lean`)**:
  differential operator-norm bounds $|Dh(x)| \le \frac{n}{2}\frac{1}{1 - |x|}$ (harmonic) and
  $|Dh(x)| \le (n - 1)\frac{1}{1 - |x|^2}$ (hyperbolic harmonic), identification of the
  modulus-gradient norm $|\nabla |h|(x)|$ with $\|\nabla(|h|)(x)\|$ for $h(x) \ne 0$ and with
  $|Dh(x)|$ for $h(x) = 0$, and full-ball modulus-gradient Schwarz–Pick inequalities
  $|\nabla |h|(x)| \le \frac{n}{2}\frac{1 - |h(x)|^2}{1 - |x|}$ and
  $|\nabla |h|(x)| \le (n - 1)\frac{1 - |h(x)|^2}{1 - |x|^2}$ (with strictness for $n \ge 4$).

## Formalization Notes

- **Optimality domain in cited Theorem 3.1 (Alzer, `CapAngleInequalities.lean`)**: The two-sided
  inequality $\sqrt{(n + A)/(2\pi)} \le \omega_*(n) \le \sqrt{(n + B)/(2\pi)}$ with $A = 1/2$ and
  $B = \pi/2 - 1$ holds for all $n \ge 2$ (`alzer_unitBallVolumeRatio_bounds`), and the lower
  constant $A = 1/2$ is best possible over $n \ge 2$ (`alzer_lower_const_best_possible`). For the
  upper constant, $B = \pi/2 - 1$ is best possible over $n \ge 1$ with equality at $n = 1$
  (`alzer_upper_const_best_possible_of_one_le`), whereas restricted to $n \ge 2$ the sharp upper
  constant is $8/\pi - 2 < \pi/2 - 1$ with equality at $n = 2$
  (`alzer_refined_upper_const_best_possible_of_two_le`). This does not affect any downstream
  results in the paper.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2111_02618/CapAngleInequalities.lean` | Volume-ratio bounds and $(\sin \gamma_a)^{n-1}$ inequalities |
| `Papers/arxiv_2111_02618/LiuConjectureCounterexample.lean` | Extremal Poisson functions and disproof of Liu's conjecture ($n \ge 4$) |
| `Papers/arxiv_2111_02618/PoincareContraction.lean` | Radial-geodesic integration to Poincaré-ball contraction |
| `Papers/arxiv_2111_02618/SchwarzPickInequalities.lean` | Higher-dimensional ($n \ge 3$) scalar Schwarz–Pick inequalities |
| `Papers/arxiv_2111_02618/ThreeDimHarmonic.lean` | Three-dimensional radial-derivative Schwarz–Pick theorem |
| `Papers/arxiv_2111_02618/ThreeDimSliceKernel.lean` | Three-dimensional slice kernel $\Phi_3(x, t)$ identities and monotonicity |
| `Papers/arxiv_2111_02618/ThreeDimSliceBounds.lean` | Rotation-averaged pointwise and integral slice-kernel bounds |
| `Papers/arxiv_2111_02618/ThreeDimCapBound.lean` | One-dimensional spherical-cap extremal inequality `cap_bound_one_dim_three` |
| `Papers/arxiv_2111_02618/ThreeDimSchwarzPick.lean` | Three-dimensional full-gradient Schwarz–Pick and $2$-Lipschitz contraction |
| `Papers/arxiv_2111_02618/VectorSchwarzPick.lean` | Vector-valued differential and modulus-gradient Schwarz–Pick bounds |
