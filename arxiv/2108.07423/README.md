# Formalization of `arXiv:2108.07423v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled source `pooloscill.tex` (`arXiv:2108.07423v1`, DOI `10.1137/20m1357755`).

### 1. Initial-Condition Shift in the Slow-Flow Formula of Theorem 1

- **Source location**: Theorem 1 (`pooloscill.tex:233-236`), its proof (`pooloscill.tex:283-286`), and the matching reduced-flow displays in Section 4.2.1 (`pooloscill.tex:664-667`) and Section 4.3.1 (`pooloscill.tex:744`).
- **Note**: From the reduced equation $\dot{\Omega} = \lambda(k\pi - \Omega) + O(\epsilon)$ on the $k$-th critical manifold $\Omega + \omega = k\pi$, the text writes
  $$\omega(t) = -\Omega(0) e^{-\lambda t} + O(\epsilon), \qquad \Omega(t) = k\pi + \Omega(0) e^{-\lambda t} + O(\epsilon), \qquad \theta(t) = t.$$
  The integration constant of the linear ODE $\dot{\Omega} = -\lambda(\Omega - k\pi)$ with initial value $\Omega(0)$ is $\Omega(0) - k\pi$ (equivalently $-\omega(0)$ on the critical manifold), rather than $\Omega(0)$. Evaluating the printed formula at $t = 0$ yields $\Omega(0) = k\pi + \Omega(0) + O(\epsilon)$ and $\omega(0) = -\Omega(0) + O(\epsilon)$, which fails for every $k \neq 0$ (and $\theta(t) = t$ corresponds to $\theta(0) = 0$, whereas in general $\theta(t) = \theta(0) + t$).
- **Lean counterexample**: `Papers.arxiv_2108_07423.theorem1_slowFlow_formula_counterexample` (`Papers/arxiv_2108_07423/SingleOscillator.lean`) takes the smooth nonvanishing input $F \equiv 1$, $\lambda = 1$, and branch $k = 1$, and proves that:
  1. the exact singular slow trajectory $\Omega_0(t) = \pi(1 - e^{-t})$, $\omega_0(t) = \pi e^{-t}$ with $\Omega_0(0) = 0$ deviates from both printed expressions by $\pi$ at $t = 0$;
  2. no persisting slow manifold $h$ over $(0, 0)$ admits constants $C \ge 0$ and $\epsilon_1 > 0$ satisfying the printed $O(\epsilon)$ bound at $t = 0$; and
  3. the exact full-ODE trajectory $(\omega(t), \Omega(t), \theta(t)) = (0, \pi, t)$ (valid for every $\epsilon \neq 0$) deviates from both printed expressions by $\pi e^{-t} > 0$ for all $t \in \mathbb{R}$.
- **Formalized statement**: On the $k$-th persisting slow manifold, uniform-in-time Grönwall tracking yields
  $$\Omega(t) = k\pi + (\Omega(0) - k\pi) e^{-\lambda t} + O(\epsilon), \qquad \omega(t) = (k\pi - \Omega(0)) e^{-\lambda t} + O(\epsilon), \qquad \theta(t) = \theta(0) + t,$$
  proved in `Papers.arxiv_2108_07423.singleOsc_slowManifold_theorem` (with analogous repaired tracking in `Papers.arxiv_2108_07423.poolSingle_pi_slowFlow_tracking` and `Papers.arxiv_2108_07423.poolNetwork_pi_slowFlow_tracking`).

### 2. Superscript Index in the General Periodic Lower-Envelope Recurrence

- **Source location**: Eq. (34) (`pooloscill.tex:416`), Section 2.3.2.
- **Note**: Eq. (34) prints
  $$\omega_{n+1}^- = (\pi + \omega_n^+) e^{-\lambda \Delta_{t_i}},$$
  using $\omega_n^+$ on the right-hand side instead of $\omega_n^-$ (compare Eq. (28) at `pooloscill.tex:348`). Composing this literal map with Eq. (33) (`pooloscill.tex:415`) over one period does not produce the period-return map $\hat{\omega}_{n+1}^-$ stated in `pooloscill.tex:426-427`, which is instead obtained by iterating $\omega_{n+1}^- = (\pi + \omega_n^-) e^{-\lambda \Delta_{t_i}}$.
- **Lean counterexample**: `Papers.arxiv_2108_07423.eq_discrete_maps_ti2_typo_counterexample` (`Papers/arxiv_2108_07423/DiscreteMaps.lean`) proves that for every $\lambda > 0$, $\omega_F > 0$, and initial value $\omega_0 \in \mathbb{R}$ on the two-crossing period $t = (\pi/\omega_F, 2\pi/\omega_F)$, evaluating $(\pi + \omega_1^+) e^{-\lambda \Delta_{t_2}}$ differs from `periodMapMinus lam ωF t ω₀` by the strictly positive quantity $\pi e^{-\lambda \pi / \omega_F}(1 - e^{-\lambda \pi / \omega_F})$.
- **Formalized statement**: Using `stepMapMinus` ($\omega_{n+1}^- = (\pi + \omega_n^-) e^{-\lambda \Delta_{t_i}}$), `Papers.arxiv_2108_07423.composeStepMapMinus_eq_periodMapMinus` proves exact equality with the period-return map `periodMapMinus` (`pooloscill.tex:426-427`) for every $N \ge 1$ and arbitrary crossing instants $t_1, \dots, t_N = 2\pi/\omega_F$.

### 3. Sign Convention for $2n\pi$ in the Reduced Flow on $M_{F,0}$

- **Source location**: Section 4.2.2 (`pooloscill.tex:679,682,685,690`).
- **Note**: On the feedback-induced critical manifold $M_{F,0}$, `pooloscill.tex:679` writes
  $$\omega = \pm\arccos\!\left(\frac{I(\theta)}{\alpha}\right) - \Omega + n 2\pi \qquad (n \in \mathbb{Z}),$$
  whereas substituting this branch into $\dot{\Omega} = \lambda \omega$ at `pooloscill.tex:682` (and in the accompanying prose at `pooloscill.tex:685,690`) flips $+n 2\pi$ to $-n 2\pi$, printing $\dot{\Omega} = \lambda \left(\left(\pm\arccos\!\left(\frac{I(\theta)}{\alpha}\right) - n 2\pi\right) - \Omega\right)$ (which differs from $\lambda \omega$ by $4\lambda n \pi$ whenever $\lambda \neq 0$ and $n \neq 0$).
- **Formalized statement**: `Papers.arxiv_2108_07423.poolSingleFGraph` and `Papers.arxiv_2108_07423.poolSingle_F_reduced_flow` (`Papers/arxiv_2108_07423/PoolSingleOscillator.lean`) follow the `+ 2 * n * Real.pi` convention of `pooloscill.tex:679` consistently, yielding $\dot{\Omega} = \lambda ((\pm\arccos(I(\theta)/\alpha) + 2n\pi) - \Omega)$.

## Source & Attribution

- **Title**: *Slow-fast dynamics of strongly coupled adaptive frequency oscillators*
- **Author(s)**: Ludovic Righetti, Jonas Buchli, Auke J. Ijspeert
- **Copyright**: Copyright © 2021 Ludovic Righetti, Jonas Buchli, Auke J. Ijspeert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07423 (`arXiv:2108.07423v1`); DOI: https://doi.org/10.1137/20m1357755; SIAM Journal on Applied Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, lemmas, remarks, and theorems in the compiled LaTeX source (`pooloscill.tex`, Sections 2 and 4), isolated inside `namespace Papers.arxiv_2108_07423` under `Papers/arxiv_2108_07423/`.

- **Standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`): all declarations across all four modules—including the slow-manifold persistence statements of Theorems 1, 2, and 3 (which apply the fully proved finite-dimensional Fenichel geometric singular perturbation theorem `Dynamics.fenichel_slowManifold_persistence` from `PaperLib.Dynamics.SingularPerturbation.Persistence`), coordinate-change and time-rescaling equivalences, Jacobian and complexified-spectrum calculations, critical slow and fast orbit analyses, heteroclinic fast-layer jumps, Section 2.3 discrete maps and convergence lemmas (Lemmas 2.1 and 2.2), Section 4.1 perfect reconstruction (Remark 1), Section 4.3.2 non-hyperbolicity and non-nilpotency of the multi-oscillator zero-error locus, and all formalization notes counterexamples—depend strictly on standard Lean axioms with zero `sorry` and zero custom axioms.
- **Empirical sections outside scope**: Section 3 (numerical evaluations with reduced coupling, Lorenz inputs, aperiodic signals, and frequency-response plots) and Section 4.4 (numerical pool experiments) contain empirical simulations without formal mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Paper Section | Compiled Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §2.1–2.2 | Coordinate change $\Omega = \phi - \omega$, Jacobians, **Theorem 1**, fast heteroclinic orbits | `Papers.arxiv_2108_07423.SingleOscillator` | `phaseOsc_not_isNormallyHyperbolicFast`, `hasDerivAt_phaseOscField_iff_singleOsc`, `singleOsc_fullJacobian_eigenvectors`, `singleOsc_slowManifold_theorem`, `singleOsc_exists_infinitely_many_slowManifolds`, `singleOsc_fastLayer_heteroclinic`, `theorem1_slowFlow_formula_counterexample`, `singleOsc_cosine_intendedDomain_witness` |
| §2.3 | Simple cosine discrete maps, **Lemma 2.1**, general periodic return maps, **Lemma 2.2**, crossing parity, strictly positive inputs | `Papers.arxiv_2108_07423.DiscreteMaps` | `cosineFixed_globally_asymptotically_stable`, `lemma_cosine_fixedPoints`, `composeStepMapPlus_eq_periodMapPlus`, `composeStepMapMinus_eq_periodMapMinus`, `eq_discrete_maps_ti2_typo_counterexample`, `lemma_general_periodic_avg_limit`, `even_signChanges_of_periodic_continuous`, `strictly_positive_input_slow_decay` |
| §4.2 | Single oscillator with feedback, **Theorem 2** ($M_{\pi,\epsilon}^-$, $M_{\pi,\epsilon}^+$, $M_{F,\epsilon}$), critical orbits on $M_{\pi,0}^\pm$ and $M_{F,0}$ | `Papers.arxiv_2108_07423.PoolSingleOscillator` | `hasDerivAt_poolSinglePhaseField_iff_poolSingle`, `poolSingle_fullJacobian_F_eigenvector`, `poolSingle_slowManifold_pi_attracting`, `poolSingle_slowManifold_pi_repelling`, `poolSingle_slowManifold_F_attracting`, `poolSingle_slowManifold_F_repelling`, `poolSingle_exists_infinitely_many_pi`, `poolSingle_exists_infinitely_many_F`, `poolSingle_pi_reduced_alpha_deriv`, `poolSingle_F_reduced_flow`, `poolSingle_cosine_witness` |
| §4.1, §4.3 | General $N$-oscillator pool, **Remark 1**, **Theorem 3** ($M_\pi$ in $\mathbb{R}^{3N+1}$, attracting/repelling/saddle, $O(\epsilon)$-tangent local foliations), §4.3.2 non-hyperbolic zero-error locus | `Papers.arxiv_2108_07423.PoolNetwork` | `pool_perfect_reconstruction_remark`, `hasDerivAt_poolPhaseField_iff_poolNetwork`, `poolNetwork_fderiv_fast_at_pi`, `poolNetwork_slowManifold_theorem`, `poolNetwork_exists_infinitely_many_slowManifolds`, `poolNetwork_errorZero_spectrum`, `poolNetwork_errorZero_eigenvector`, `poolNetwork_errorZero_not_normallyHyperbolic`, `poolNetwork_errorZero_not_nilpotent`, `poolNetwork_threeOsc_witnesses` |

## Statement Notes

Three minor statement discrepancies in the compiled source are documented with compiling counterexamples or sign-convention analyses and amended formulations in `## Formalization Notes`.
