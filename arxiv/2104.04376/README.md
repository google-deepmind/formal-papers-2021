# Formalization of *Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter* (`arXiv:2104.04376v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Stefan Bilbao's technical report *Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter* (`arXiv:2104.04376v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter*
- **Author**: Stefan Bilbao (Acoustics and Audio Group, University of Edinburgh; Technical Report AAG2021a, March 19, 2021)
- **Copyright**: Copyright © 2021 Stefan Bilbao (retained under the source license)
- **Source**: [arXiv:2104.04376](https://arxiv.org/abs/2104.04376) (`https://arxiv.org/abs/2104.04376`, arXiv submission 2021-04-09; staged LaTeX source `arxiv_techreport_vcf.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2104_04376.lean`, `Papers/arxiv_2104_04376/*.lean`, and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, claims, and proofs of the preprint into Lean 4, together with formal counterexamples and sharp endpoint repairs documented under `## Formalization Notes` below. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope and Mathematical Carriers

- **Mathematical carriers**: State vectors live in the canonical 4-dimensional Euclidean space `EuclideanSpace ℝ (Fin 4)`, matrices in `Matrix (Fin 4) (Fin 4) ℝ`, ODE flows in `Flow ℝ (EuclideanSpace ℝ (Fin 4))` via `TauCeti.flowOfLipschitz`, and stability/convergence results connect directly to `ODE.IsLyapunovStable`, `ODE.IsLocallyAsymptoticallyStable`, `ODE.IsGloballyAsymptoticallyStableIn`, and trajectories `x : ℝ → EuclideanSpace ℝ (Fin 4)` satisfying `HasDerivAt x (moogVCF ω₀ r (x t)) t`. All declarations live inside `namespace Papers.arxiv_2104_04376`.
- **Removable-singularity and endpoint precision**:
  - In Section 3, the scalar quotient $g(w_4) = d^4 \frac{\tanh(w_4 / d^3)}{\tanh(\alpha^4 w_4 / d^3)}$ has a removable $0/0$ singularity at $w_4 = 0$ and is formalized via its continuous extension $g(0) = d^4 / \alpha^4$ (`Papers.arxiv_2104_04376.nlG`), preserving continuity and the exact range bounds between $d^4$ and $d^4 / \alpha^4$ everywhere on $\mathbb{R}$.
  - At the upper resonance endpoint $r = 1$ ($\alpha = \sqrt{2}$), the strict inequality $\lambda_{\mathbf{G}, \max} < 2/d$ and strict Lyapunov descent `(C3)'` do not hold (see `## Formalization Notes` below); we prove strict `(C3)'` stability and global asymptotic stability on $0 < r < 1$, non-strict `(C3)` stability on $0 < r \le 1$, global asymptotic stability and global convergence at $r = 1$ via LaSalle's invariance principle, and global asymptotic stability at $r = 0$ via a complementary triangular Lyapunov function (`Papers.arxiv_2104_04376.moogZeroLyapunov`), establishing global asymptotic stability and global convergence across the entire closed range $\omega_0 > 0$, $0 \le r \le 1$ (`Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_full_range`, `Papers.arxiv_2104_04376.moogVCF_tendsto_zero_full_range`).

## Source-to-Module Mapping

| Source Section | Content | Lean Module |
| :--- | :--- | :--- |
| Root Umbrella | Public re-export of all 7 modules in `namespace Papers.arxiv_2104_04376` | [`../arxiv-2104.04376.lean`](Papers/arxiv_2104_04376/) |
| Section 1 (``, lines 54–93) | Autonomous nonlinear Moog VCF `\eqref{MoogVCF}`, parameter $\alpha(r) = \sqrt{2}\,r^{1/4}$, global Lipschitz flow `moogVCFFlow`, and Lyapunov conditions `(C1)`–`(C4)` | [`Defs.lean`](Papers/arxiv_2104_04376/Defs.lean) |
| Section 1 (``, lines 76–90) | Orbital monotonicity, Lyapunov stability under `(C1)`–`(C3)`, local asymptotic stability under `(C1)`–`(C3)'`, and global asymptotic stability under `(C3)'` + `(C4)` and `(C3)` + `(C4)` + LaSalle invariance | [`LyapunovStability.lean`](Papers/arxiv_2104_04376/LyapunovStability.lean) |
| Section 2 (`Linearised System`, lines 94–115) | Fréchet derivative at $0$, Jacobian matrix $\mathbf{A}$, characteristic polynomial, complex eigenvalues, spectral abscissa $\max_k \mathrm{Re}(\lambda_k)$, Hurwitz stability on $0 \le r < 1$, non-Hurwitz threshold at $r = 1$, and exponential decay | [`LinearizedSpectrum.lean`](Papers/arxiv_2104_04376/LinearizedSpectrum.lean) |
| Section 2 (`Linearised System`, lines 117–125) | Natural capacitor energy $V(\mathbf{x}) = \frac{1}{2}\mathbf{x}^T\mathbf{x}$, symmetric part $\mathbf{A}_s$, dissipation identity, and sharp thresholds `(C3)' ↔ r < 5/12` and `(C3) ↔ r ≤ 5/12` | [`LinearizedEnergy.lean`](Papers/arxiv_2104_04376/LinearizedEnergy.lean) |
| Section 2 (`Linearised System`, lines 127–152) | Diagonal scaling $\mathbf{D} = \mathrm{diag}(1,\alpha,\alpha^2,\alpha^3)$, scaled system $\mathbf{B}$, similarity $\mathbf{D}\mathbf{A} = \mathbf{B}\mathbf{D}$, scaled energy recovering `(C3)' ↔ r < 1` and `(C3) ↔ r ≤ 1` for $0 < r$, uniform boundedness on $0 \le r \le 1$, and oscillatory mode at $r = 1$ | [`LinearizedScaling.lean`](Papers/arxiv_2104_04376/LinearizedScaling.lean) |
| Section 3 (`Nonlinear Moog VCF`, lines 153–203) | General diagonal scaling $\mathbf{D}_d$, factorization $\dot{\mathbf{w}} = \omega_0 \mathbf{Q}\mathbf{z}$, continuous ratio $g(w_4)$ bounds, nonlinear Lyapunov function `\eqref{Lyapunov_def}` (`moogLyapunovW` / `moogLyapunov`), `(C1)`, `(C2)`, `(C4)`, exact gradient, and time derivative | [`NonlinearLyapunov.lean`](Papers/arxiv_2104_04376/NonlinearLyapunov.lean) |
| Section 3 (`Nonlinear Moog VCF`, lines 204–243) | Matrix $\mathbf{G}(f)$ and $\lambda_{\mathbf{G},\max}$, spectral equivalences for $-\mathbf{Q}_s$, scaling $d = \max(1,\alpha)$ (Cases I & II), stability and GAS on $0 \le r < 1$, LaSalle GAS at $r = 1$, zero-resonance GAS at $r = 0$, full-range GAS and convergence on $0 \le r \le 1$, endpoint counterexamples, and non-vacuity flow witnesses | [`NonlinearStability.lean`](Papers/arxiv_2104_04376/NonlinearStability.lean) |

## Formalization Notes

### Strict inequality in `\eqref{cond}` and `(C3)'` at the upper endpoint $\alpha = \sqrt{2}$ ($r = 1$)

- **Source location**: Section 3.1, `\eqref{cond}` (lines 220–224), Case II (lines 229–234), and conclusion (lines 236–243) of `arxiv_techreport_vcf.tex` (`arXiv:2104.04376v1`).
- **Mathematical observation**:
  In `\eqref{cond}`, the report seeks a scaling $d(\alpha)$ satisfying the strict inequality $\lambda_{\mathbf{G}, \max} < 2/d$ for all $0 < \alpha \le \sqrt{2}$ to establish condition `(C3)'` ($\dot{V} < 0$ for $\mathbf{x} \neq \mathbf{0}$). In Case II ($1 < \alpha \le \sqrt{2}$), setting $d = \alpha$ gives $f \le 0$ and $\lambda_{\mathbf{G}, \max} = \sqrt{2} \le 2/\alpha$. At the upper resonance endpoint $\alpha = \sqrt{2}$ ($r = 1$), $d = \max(1, \alpha) = \sqrt{2}$ yields equality $\lambda_{\mathbf{G}, \max} = \sqrt{2} = 2/d$, so the strict inequality $\lambda_{\mathbf{G}, \max} < 2/d$ fails. In fact, no scaling $d > 0$ satisfies $\lambda_{\mathbf{G}, \max}(f(0)) < 2/d$ at $\alpha = \sqrt{2}$, since $\det(\frac{2}{d}I_4 - \mathbf{G}(f(0))) = -\frac{2}{d^2}(d^2 - 2)^2 \le 0$. Likewise, `(C3)'` fails for $V$ at $r = 1$ for every $\omega_0 > 0$: along $x_4 = 0$ (where $g(0) = 1$, $f(0) = 0$) and $\tanh(x_1) = \tanh(x_2) = 2\tanh(x_3)$, $\mathbf{z}$ lies in the kernel $(1, \sqrt{2}, 1, 0)^T$ of $\mathbf{Q}_s$ and gives $\dot{V} = 0$.
- **Lean counterexamples** (`Papers/arxiv_2104_04376/NonlinearStability.lean`):
  - `Papers.arxiv_2104_04376.not_lambdaGMax_lt_two_div_at_sqrt_two`: proves that for `d = bilbaoScale (Real.sqrt 2) = Real.sqrt 2` and every `w4 : ℝ`, `¬ (lambdaGMax (nlF d (nlG (Real.sqrt 2) d w4)) < 2 / d)`.
  - `Papers.arxiv_2104_04376.not_exists_pos_lambdaGMax_lt_two_div_at_sqrt_two`: proves that for every `d > 0`, `¬ (∀ w4 : ℝ, lambdaGMax (nlF d (nlG (Real.sqrt 2) d w4)) < 2 / d)`.
  - `Papers.arxiv_2104_04376.not_isLyapunovC3Prime_moogLyapunov_at_one`: proves for every `ω₀ : ℝ` (including all `ω₀ > 0`) that `Papers.arxiv_2104_04376.moogLyapunov (moogAlpha 1) (bilbaoScale (moogAlpha 1))` fails `IsLyapunovC3Prime (moogVCF ω₀ 1)`, explicitly witnessed by `x = WithLp.toLp 2 ![Real.artanh (1 / 2), Real.artanh (1 / 2), Real.artanh (1 / 4), 0] ≠ 0`, where `(fderiv ℝ V x) (moogVCF ω₀ 1 x) = 0`.
- **Sharp endpoint repairs** (`Papers/arxiv_2104_04376/NonlinearStability.lean`):
  1. On $0 < \alpha < \sqrt{2}$ ($0 < r < 1$), the strict bound $\lambda_{\mathbf{G}, \max} < 2/d$ (`Papers.arxiv_2104_04376.bilbaoCond_caseI`, `Papers.arxiv_2104_04376.bilbaoCond_caseII_strict`) and strict descent `(C3)'` (`Papers.arxiv_2104_04376.moogLyapunov_isLyapunovC3Prime_of_lt_one`) hold, yielding global asymptotic stability (`Papers.arxiv_2104_04376.moogVCF_globallyAsymptoticallyStable_of_pos_lt_one`, `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_of_pos_lt_one`).
  2. On $0 < \alpha \le \sqrt{2}$ ($0 < r \le 1$), the non-strict bound $\lambda_{\mathbf{G}, \max} \le 2/d$ (`Papers.arxiv_2104_04376.bilbaoCond_le_of_le_sqrt_two`) and non-strict descent `(C3)` (`Papers.arxiv_2104_04376.moogLyapunov_isLyapunovC3_of_le_one`) hold, yielding Lyapunov stability (`Papers.arxiv_2104_04376.moogVCF_lyapunovStable_of_pos_le_one`, `Papers.arxiv_2104_04376.isLyapunovStable_moogVCF_of_pos_le_one`), while LaSalle's invariance principle yields global convergence $\mathbf{x}(t) \to \mathbf{0}$ and global asymptotic stability at $r = 1$ (`Papers.arxiv_2104_04376.moogVCF_tendsto_zero_at_r_one`, `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_at_r_one`) and across the entire closed range $0 \le r \le 1$ (`Papers.arxiv_2104_04376.moogVCF_tendsto_zero_full_range`, `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_full_range`).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2104_04376'
```
