# Skeleton for the One-Dimensional Aggregation Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juan Carlos Cantero and Joan Orobitg, *"Skeleton for the one-dimensional aggregation equation"* (`arXiv:2112.14095`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- In `thm_skeleton_open` (Theorem 2.1), the countable index type of the open intervals is generalized from `ℕ` to any `[Countable ι]`.
- In `thm_skeleton_open_inverse` (Theorem 2.2), distinctness of the target points $\{x_j\}$ is made explicit via `hx_inj : Function.Injective x` (needed for pairwise disjointness of the constructed open intervals), and `[c, d]` is generalized from the minimal enclosing closed interval to any closed interval containing $\{x_j\}$ (`hx_mem : ∀ j, x j ∈ Icc c d`).

## Source & Attribution

- **Title**: *Skeleton for the one-dimensional aggregation equation*
- **Author(s)**: Juan Carlos Cantero, Joan Orobitg
- **Copyright**: Copyright © 2021 Juan Carlos Cantero, Joan Orobitg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14095v2 (`arXiv:2112.14095v2`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All definitions, intermediate calculations, theorems, and remarks in the compiled body of `arXiv:2112.14095` (`main.tex`, Sections 1–3) are formalized in Lean 4 inside `namespace Papers.arxiv_2112_14095` over canonical `Mathlib` measure-theoretic and topological carriers (`MeasureTheory.volume`, `MeasureTheory.Measure ℝ`, `MeasureTheory.FiniteMeasure ℝ`, `BoundedContinuousFunction ℝ ℝ`, `Homeomorph`, `Filter.Tendsto`, `nhdsWithin 1 (Set.Iio 1)`):

- **Kernel, Flow, Velocity Invariance & Weak Evolution ([`Flow.lean`](Papers/arxiv_2112_14095/Flow.lean))**:
  - One-dimensional Newtonian interaction kernel $K(x) = -\frac{1}{2}\mathrm{sign}(x)$ (`interactionKernel`), initial velocity $v_0(\alpha) = (K * \chi_{\Omega_0})(\alpha)$ (`initialVelocity`), straight-line particle flow $X(\alpha, t) = \alpha + v_0(\alpha)t$ (`flowMap`, `flowHomeomorph`), blow-up limit map $X_1(\alpha) = \alpha + v_0(\alpha)$ (`limitFlowMap`), and skeleton $\Omega_1 = X_1(\Omega_0)$ (`skeleton`).
  - Spatial derivative $\frac{\partial X}{\partial \alpha}(\alpha, t) = 1 - t$ on $\Omega_0$ (`hasDerivAt_flowMap_space`), Jacobian change of variables $|X(\Omega_0, t)| = (1 - t)|\Omega_0|$ (`volume_flowMap_image`, `volume_real_patchSet`), velocity invariance along trajectories $v(X(\alpha, t), t) = v_0(\alpha)$ (`patchVelocity_flowMap`), trajectory ODE $\frac{\partial X}{\partial t}(\alpha, t) = v(X(\alpha, t), t)$ (`hasDerivAt_flowMap_time`), and weak continuity equation $\int \varphi_t \rho + \varphi_x \rho v = 0$ (`weak_continuity_equation`).
  - Pushforward representation $\mu_t = (X_t)_{\#}\mu_0$ (`evolvingFiniteMeasure_toMeasure_eq_map`) and weak convergence $\mu_t \overset{w}{\longrightarrow} (X_1)_{\#}\mu_0$ as $t \to 1^-$ (`tendsto_evolvingFiniteMeasure`).
- **Bounded Open Initial Sets ([`OpenSet.lean`](Papers/arxiv_2112_14095/OpenSet.lean))**:
  - **Theorem 2.1** (`thm_skeleton_open`): every point $x \in [\alpha_i, \beta_i]$ of a component interval $(\alpha_i, \beta_i) \subseteq \Omega_0$ collapses to $x_i = \alpha_i + v_0(\alpha_i)$ (`limitFlowMap_eq_limitPoint_of_mem_Icc`, `tendsto_flowMap_limitPoint`), $\Omega_1 = \bigcup_i \{x_i\}$, and $\mu_t \overset{w}{\longrightarrow} \sum_i |I_i|\delta_{x_i}$ (`openSetLimitMeasure`).
  - **Localization** (`skeleton_subset_Icc`): if $\Omega_0 \subseteq [a, b]$ and $|\Omega_0| = 2L$, then $\Omega_1 \subseteq [a + L, b - L]$.
  - **Theorem 2.2** (`thm_skeleton_open_inverse`): for any bounded countable set of distinct points $\{x_j\} \subseteq [c, d]$ and positive weights $c_j > 0$ with $\sum_j c_j = 2L$, the open union $\Omega_0 = \bigcup_i (a_i, b_i) \subseteq [c - L, d + L]$ with $a_i = x_i + \sum_{x_j < x_i} c_j - L$ and $b_i = a_i + c_i$ has skeleton $\Omega_1 = \bigcup_i \{x_i\}$ and weak limit measure $\sum_j c_j \delta_{x_j}$.
  - **Remark 2.3** (`remark_nonuniqueness_open`): replacing $\Omega_0$ by any measurable set $\Omega_0 \subseteq \tilde{\Omega}_0 \subseteq \bigcup_i [\alpha_i, \beta_i]$ leaves $v_0$, $X$, and the weak limit measure unchanged.
- **Compact Null Sets ([`CompactSet.lean`](Papers/arxiv_2112_14095/CompactSet.lean))**:
  - **Theorem 3.1** (`thm_skeleton_compact`): for any nonempty compact Lebesgue null set $K_1 \subset \mathbb{R}$ with minimal enclosing interval $[c, d]$ and any finite Borel measure $\mu_1$ with $\mathrm{supp}(\mu_1) = K_1$ and $\mu_1(K_1) = 2L$, decomposing $[c, d] \setminus K_1 = \bigcup_i (a_{i,1}, b_{i,1})$ into connected components (`ComponentIndex`, `componentLeft`, `componentRight`), shifting by $v_i$ (`componentVelocity`, `shiftedGap`), and forming $K_0 = [c - L, d + L] \setminus \bigcup_i (a_{i,0}, b_{i,0})$ (`reconstructedCompactSet`) produces a compact set $K_0$ with $|K_0| = 2L$, skeleton $X_1(K_0) = K_1$, and weak convergence $\mu_t \overset{w}{\longrightarrow} \mu_1$.
