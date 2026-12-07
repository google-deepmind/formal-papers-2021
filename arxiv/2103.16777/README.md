# A Simple Model for Ultradiscrete Hopf Bifurcation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint *"A simple model for ultradiscrete Hopf bifurcation"* by Shousuke Ohmori and Yoshihiro Yamazaki (`arXiv:2103.16777v1`).

## Overview and Scope

Ohmori and Yamazaki study the two-dimensional piecewise-linear max-plus difference system
$$X_{n+1} = Y_n + \max(0, 2 X_n), \qquad Y_{n+1} = B - \max(0, 2 X_n)$$
on $\mathbb{R}^2$ with real bifurcation parameter $B \in \mathbb{R}$, partitioning the phase plane into Region I ($X_n > 0$) and Region II ($X_n \le 0$, subdivided into $\mathrm{II}_1$ with $Y_n \le 0$ and $\mathrm{II}_2$ with $Y_n > 0$):

- **Subcritical regime ($B \le 0$)**: $\bar{x}_{II} = (B, B)$ is the unique fixed point. Every initial condition reaches $\bar{x}_{II}$ in at most $2$, $6$, or $7$ iterations from $\mathrm{II}_1$, $\mathrm{I}$, and $\mathrm{II}_2$ respectively, making $\bar{x}_{II}$ globally asymptotically stable on $\mathbb{R}^2$. States in $\mathrm{II}_1$ remain in Region II throughout relaxation, whereas every perturbation into $\mathrm{II}_2$ makes an excitable excursion through Region I before relaxing back to $\bar{x}_{II}$ (illustrated at $B = -1$).
- **Supercritical regime ($B > 0$)**: $\bar{x}_I = (B, -B)$ is the unique fixed point and acts as an unstable clockwise spiral focus with characteristic roots $1 \pm i$. Every trajectory starting away from $\bar{x}_I$ hits the invariant line $l_B = \{(x, B) : x \in \mathbb{R}\}$ in finite time, where a six-branch return map governs the long-term dynamics: there exist exactly two clockwise $7$-periodic limit cycles $\mathcal{C}$ and $\mathcal{C}_s$, every trajectory on $l_B$ except $(B/15, B)$ and $(17B/15, B)$ is absorbed into the locally superattracting cycle $\mathcal{C}$, and the two exceptional points are absorbed into the unstable cycle $\mathcal{C}_s$.
- **Normal-form derivation from continuous oscillators**: Via tropical discretization (whose $\Delta t \to 0$ derivative recovers the continuous ODEs) and the $\varepsilon \to 0^+$ ultradiscrete log-sum-exp and product limits of Eq. (0), the normal form is derived both from the continuous Sel'kov model (for $A = 0$ and $T \ge \max\{0, -A, Y_n - B, -(X_n + Y_n)\}$) and, after repairing the threshold inequality and separating the positive step weights, from the continuous Lengyel chlorine dioxide–iodine–malonic acid model at $(R, S) = (0, B)$ under the reflection conjugacy $(X_n, Y_n) \mapsto (X_n, -Y_n)$, which reverses orientation to produce counterclockwise limit cycles. Both continuous oscillators are also verified to admit Hopf bifurcation spectra with purely imaginary conjugate eigenvalues and nonzero transversality derivatives.

## Source & Attribution

- **Title**: *A simple model for ultradiscrete Hopf bifurcation*
- **Author(s)**: Shousuke Ohmori, Yoshihiro Yamazaki
- **Copyright**: Copyright © 2021 Shousuke Ohmori, Yoshihiro Yamazaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16777 (`arXiv:2103.16777v1`); arXiv nlin.CD (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Organization

| Source Section / Equations / Figures | Lean Module | Main Formalized Contents |
| :--- | :--- | :--- |
| Section 2, Eqs. (2-1a)–(2-1z), Eqs. (2-2a)–(2-2b), Fig. 1(a)–(c) | `Papers/arxiv_2103_16777/Model.lean` | Evolution map `ultradiscreteHopfStep`, orbits `ultradiscreteHopfOrbit`, regions `regionI`, `regionII`, `regionII₁`, `regionII₂`, line `lineB`, piecewise matrix representations `regionIMatrix`, `regionIIMatrix` (complete characteristic root classification `1 ± i` and `0`, clockwise spiral norm expansion `regionIAffine_spiral_norm_sq` and `regionIAffine_clockwise`, instability `not_isDiscreteLyapunovStable_regionIAffine`, 4-step spiral scaling, 8-step spiral witness, 2-step nilpotent absorption, and `regionIIAffine` global asymptotic stability), and complete fixed-point classification (`isFixedPt_iff_of_nonpos`, `isFixedPt_iff_of_pos`) |
| Section 2, Case (i)(a)–(c), Figs. 2–4 | `Papers/arxiv_2103_16777/SubcriticalExcitability.lean` | Subcritical ($B \le 0$) 2-step absorption from $\mathrm{II}_1$, 4-step flowchart from $\mathrm{I}$ to $\mathrm{II}_1$ (`regionI_flowchart_branches`, `regionI_enters_regionII₁_within_four`), 6- and 7-step absorption, global asymptotic stability (`isDiscreteGloballyAsymptoticallyStable_fixedPtII_of_nonpos`), general excitability dichotomy (`orbit_mem_regionII_of_mem_regionII₁`, `excitability_dichotomy_of_nonpos`), and $B = -1$ excitability witnesses (`excitability_subthreshold_witness`, `excitability_suprathreshold_witness`) |
| Section 2, Case (ii), Fig. 5(a)–(b) | `Papers/arxiv_2103_16777/LimitCycles.lean` | Supercritical ($B > 0$) instability of $\bar{x}_I$ (`not_isDiscreteLyapunovStable_fixedPtI_of_pos`), finite-time entry onto $l_B$ (`exists_mem_lineB_of_ne_fixedPtI`, `exists_mem_lineB_iff_of_pos`), clockwise 7-periodic cycles `cycleCPt` ($\mathcal{C}$) and `cycleCsPt` ($\mathcal{C}_s$) (`cycleCPt_clockwise`, `cycleCsPt_clockwise`), return map and exact `iff` basin partition on $l_B$ (`absorbsToC_lineB_iff`, `absorbsToCs_lineB_iff`), global dichotomy (`global_absorption_dichotomy_of_pos`), periodic-orbit uniqueness (`periodicPt_mem_fixedPtI_or_cycles`), dead-beat superattraction of $\mathcal{C}$ (`local_superattraction_cycleC`, `isDiscreteLocallyAsymptoticallyStable_iterate_seven_cycleCPt`), instability of $\mathcal{C}_s$ (`cycleCs_unstable_perturbation`, `not_isDiscreteLyapunovStable_iterate_seven_cycleCsPt`), and $B = 1$ witnesses (`limitCycles_unit_witnesses`) |
| Section 3, Eq. (0), Sel'kov Eqs. (3-1a)–(3-4b), Lengyel Eqs. (4-1a)–(4-4b) | `Papers/arxiv_2103_16777/UltradiscreteLimit.lean` | Log-sum-exp and product ultradiscrete limits (`tendsto_mul_log_sum_exp`, `tendsto_mul_log_prod_exp`), continuous Sel'kov and Lengyel steady states, Jacobians, Hopf spectra, and transversality (`selkov_hopf_purely_imaginary_roots`, `selkov_hopf_transversality`, `lengyel_hopf_purely_imaginary_roots`, `lengyel_hopf_witness`), ODE consistency of tropical discretizations (`selkovTropicalStep_hasDerivAt_zero`, `lengyelTropicalStep_hasDerivAt_zero`), Sel'kov and Lengyel ultradiscrete limits, Section 3 Lengyel counterexamples and sharp repaired reduction (`lengyel_paper_bound_counterexample`, `lengyel_exp_param_inconsistent_of_nonneg`, `lengyel_reduction_forces_nonneg_T`, `lengyelIntermediateUltradiscrete_eq_repaired`), and $Y_n \mapsto -Y_n$ conjugacy (`yNegEquiv`, `lengyelUltradiscreteStep_conj`, `lengyelUltradiscreteStep_iterate_conj`) |
| Sections 2–3 synthesis | `Papers/arxiv_2103_16777/BifurcationSynthesis.lean` | Unified bifurcation theorem across $B \le 0$ and $B > 0$, uniform threshold $T$ existence along bounded trajectories of the Sel'kov and repaired Lengyel models, orientation-reversing counterclockwise Lengyel limit cycles (`yNegEquiv_cross_neg`, `lengyelCycleCPt_counterclockwise`, `lengyelCycleCsPt_counterclockwise`) and stability transitions via $Y_n \mapsto -Y_n$, and intended-domain witnesses |

## Formalization Notes

The Sel'kov model derivation in Section 3(i) of `arXiv:2103.16777v1` (`20210331_arXiv.tex:626–718`) holds as stated. In Section 2 (`20210331_arXiv.tex:388–390, 562–567`), two minor boundary clarifications sharpen the preprint's prose statements, and in Section 3(ii) (Lengyel model ultradiscrete reduction, Eqs. (4-3)–(4-4b), `20210331_arXiv.tex:757–783`), two repairable statement discrepancies are verified by explicit counterexamples under standard Lean axioms and resolved by sharp repaired statements in `Papers/arxiv_2103_16777/UltradiscreteLimit.lean`:

1. **Boundary fixed-point coincidence at $B = 0$ (`20210331_arXiv.tex:388–390`, `arXiv:2103.16777v1`)**:
   - In Section 2(i), the preprint writes that when $B \le 0$, both $\bar{x}_I = (B, -B)$ and $\bar{x}_{II} = (B, B)$ lie in region II and $\bar{x}_{II}$ becomes a fixed point whereas $\bar{x}_I$ does not.
   - At the boundary $B = 0$, $\bar{x}_I = (0, 0) = \bar{x}_{II}$ coincides with $\bar{x}_{II}$ and is the unique fixed point, whereas for $B < 0$, $\bar{x}_I$ is not a fixed point (`Papers.arxiv_2103_16777.isFixedPt_fixedPtI_iff_of_nonpos`, `Papers.arxiv_2103_16777.not_isFixedPt_fixedPtI_of_neg`, `Papers.arxiv_2103_16777.isFixedPt_iff_of_nonpos`).

2. **Equilibrium exclusion for hitting $l_B$ (`20210331_arXiv.tex:562–567`, `arXiv:2103.16777v1`)**:
   - In Section 2(ii) ($B > 0$), the preprint states informally that any trajectory visits a point on $l_B = \{(x, B) : x \in \mathbb{R}\}$ at some iteration step $n$.
   - Because the equilibrium trajectory starting at $\bar{x}_I = (B, -B)$ remains at $(B, -B) \notin l_B$ for all $n$ when $B > 0$, hitting $l_B$ holds precisely for all initial states $p \ne \bar{x}_I$ (`Papers.arxiv_2103_16777.exists_mem_lineB_of_ne_fixedPtI`, `Papers.arxiv_2103_16777.exists_pos_mem_lineB_of_ne_fixedPtI`, `Papers.arxiv_2103_16777.exists_mem_lineB_iff_of_pos`).

3. **Missing denominator dominance bound in the Lengyel ultradiscrete reduction (`20210331_arXiv.tex:771–781`, `arXiv:2103.16777v1`)**:
   - Taking the $\varepsilon \to 0^+$ limit of the tropical Lengyel discretization (Eqs. (4-2a)–(4-2b)) with independent positive step weights $\Delta t_1 = e^{T/\varepsilon}$ and $\Delta t_2 = e^{M/\varepsilon}$ yields the intermediate max-plus map `lengyelIntermediateUltradiscrete` (`tendsto_lengyelTropicalStep_ultradiscrete`):
     $$X_{n+1} = \max(M + X_n, T + R) + \max(0, 2 X_n) - \max(0, 2 X_n, T + Y_n),$$
     $$Y_{n+1} = \max(Y_n, T + X_n) + \max(0, 2 X_n) - \max(0, 2 X_n, T + S + X_n).$$
   - Line 781 of `20210331_arXiv.tex` states that this simplifies to Eqs. (4-4a)–(4-4b) under $T \ge \max\{0, X_n + M - R, Y_n - X_n, |X_n| - S\}$. That bound omits the denominator dominance inequality $\max(0, 2 X_n) - Y_n \le T$ required to reduce $\max(0, 2 X_n, T + Y_n)$ to $T + Y_n$.
   - **Counterexample**: `Papers.arxiv_2103_16777.lengyel_paper_bound_counterexample` proves that at $(R, S, M, T, X_n, Y_n) = (0, 1, -1, 1, 1, -2)$, the stated bound holds ($\max\{0, 0, -3, 0\} = 0 \le 1 = T$), yet the first coordinate of `lengyelIntermediateUltradiscrete` evaluates to $1$ whereas Eq. (4-4a) evaluates to $4$.
   - **Repaired statement**: Adjoining $\max(0, 2 X_n) - Y_n$ to the lower bound,
     $$T \ge \max\{0, X_n + M - R, \max(0, 2 X_n) - Y_n, Y_n - X_n, |X_n| - S\},$$
     restores the exact reduction to Eqs. (4-4a)–(4-4b) (`Papers.arxiv_2103_16777.lengyelIntermediateUltradiscrete_eq_repaired`), and `Papers.arxiv_2103_16777.exists_uniform_lengyel_threshold` establishes a uniform $T$ satisfying this repaired bound along every forward orbit.

4. **Incompatibility of $\Delta t = e^{T/\varepsilon}$ and $1 - \Delta t = e^{M/\varepsilon}$ with $T \ge 0$ (`20210331_arXiv.tex:760,781`, `arXiv:2103.16777v1`)**:
   - Eq. (4-3) simultaneously parameterizes $\Delta t = e^{T/\varepsilon}$ and $1 - \Delta t = e^{M/\varepsilon}$ over $\mathbb{R}$ for $\varepsilon > 0$, while line 781 assumes $T \ge \max\{0, \dots\} \ge 0$. For any $\varepsilon > 0$ and $T \ge 0$, $e^{T/\varepsilon} \ge 1$ forces $1 - \Delta t \le 0 < e^{M/\varepsilon}$ (`Papers.arxiv_2103_16777.lengyel_exp_param_inconsistent_of_nonneg`).
   - Moreover, dropping $0 \le T$ from the threshold cannot restore compatibility: any $(T, X_n, Y_n) \in \mathbb{R}^3$ satisfying both $\max(0, 2 X_n, T + Y_n) = T + Y_n$ and $\max(Y_n, T + X_n) = T + X_n$ automatically satisfies $|X_n|/2 \le T$, hence $T \ge 0$ (`Papers.arxiv_2103_16777.lengyel_reduction_forces_nonneg_T`).
   - **Repaired formulation**: `lengyelTropicalStep` parameterizes the two positive tropical step weights independently as $\Delta t_1 = \exp(T/\varepsilon)$ and $\Delta t_2 = \exp(M/\varepsilon)$ (while recovering the continuous Lengyel vector field as $\Delta t \to 0$ along $\Delta t_1 = \Delta t, \Delta t_2 = 1 - \Delta t$ in `lengyelTropicalStep_hasDerivAt_zero`), yielding the non-vacuous $\varepsilon \to 0^+$ limit in `tendsto_lengyelTropicalStep_ultradiscrete`.

## Building

To compile the full formalization with Lean 4 / Lake:

```bash
lake build
```
