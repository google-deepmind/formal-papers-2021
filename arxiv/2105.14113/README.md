# Formalization of `arXiv:2105.14113v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Weiming Xiang, *"Necessary and Sufficient Conditions for Stability of Discrete-Time Switched Linear Systems with Ranged Dwell Time"* (`arXiv:2105.14113v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Source**: Weiming Xiang, *"Necessary and Sufficient Conditions for Stability of Discrete-Time Switched Linear Systems with Ranged Dwell Time"*, `arXiv:2105.14113v1` (`main.tex`).
- **Multi-mode switching convention in Theorem 2 (`2 ≤ N`)**: Theorem 2 (`theorem2` and `isUniformlyGUAS_imp_exists_conditionB`) includes the explicit hypothesis `2 ≤ N` (together with `1 ≤ τ_min` and `τ_min ≤ τ_max`) to capture the paper's standing multi-mode switching setting in which switching discontinuities exist and `rangedDwellSet` is non-empty (for `N ≤ 1`, no adjacent distinct mode transitions exist and `rangedDwellSet` is empty). Similarly, `L`-switching-cycles explicitly carry `1 ≤ L` to match the paper's 1-based `L ∈ ℕ` convention.

## Source & Attribution

- **Title**: *Necessary and Sufficient Conditions for Stability of Discrete-Time Switched Linear Systems with Ranged Dwell Time*
- **Author(s)**: Weiming Xiang
- **Copyright**: Copyright © 2021 Weiming Xiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14113 (`arXiv:2105.14113v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalizes every definition, lemma, theorem, specialization, and numerical example from the compiled preprint (`main.tex` through `\end{document}`):
  - **System & Ranged Dwell Time (`Defs.lean`)**: Discrete-time switched linear dynamics $x(k+1) = A_{\sigma(k)} x(k)$ on $\mathbb{R}^{n_x}$, ranged dwell-time switching class $\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$, class $\mathcal{K}$ and $\mathcal{KL}$ functions, global uniform asymptotic stability (GUAS, Definition 1), and quadratic form Rayleigh bounds.
  - **$L$-Switching-Cycles (`SwitchingCycle.lean`)**: $L$-switching-cycles $(\mathcal{L}_h, \Gamma_h)$ with adjacent distinct modes $i_{h,\ell} \neq i_{h,\ell+1}$ and dwell times $\tau_{h,\ell} \in [\tau_{\min}, \tau_{\max}]$ (Definition 2), exact combinatorial cardinality $M = N(N-1)^{L-1}d^L$, state transition matrices $\Phi_h$, and trajectory concatenation/realization bridges.
  - **Stability Criteria (`CycleStability.lean`)**: Equivalence between the clock-dependent/step-by-step $L$-switching-cycle Lyapunov criterion (Condition (a)) and the transition-matrix Lyapunov criterion (Condition (b)), together with sufficiency for uniform GUAS over $\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ (Theorem 1).
  - **Necessity & Dwell-Time Specializations (`NecessityAndComparison.lean`)**: Necessity and nonconservativeness for sufficiently large $L$ (Theorem 2), and single-cycle specializations to clock-dependent and mode-dependent dwell-time criteria (Lemmas 1 and 2, Remark 1).
  - **Arbitrary-Switching Reductions (`ArbitrarySwitching.lean`)**: Section III-C reductions to the multi-step method and switched Lyapunov function criterion for arbitrary switching ($\tau_{\min} = \tau_{\max} = 1$), including nonconservativeness for sufficiently large $L$.
  - **Numerical Example & Non-Vacuity (`NumericalExample.lean`)**: Concrete $2 \times 2$ example from Section IV (Table 2) certifying instability for periodic dwell times $\tau \in \{6, 7, 8, 14\}$, conservatism reduction at $\tau = 1$ ($L = 2$ succeeds while Lemmas 1 and 2 fail), and a non-trivial $2 \times 2$ joint satisfiability witness.

## Module Map

- `Papers/arxiv_2105_14113/Defs.lean`: Switched linear system trajectories, ranged dwell-time signals, class $\mathcal{K}$ / $\mathcal{KL}$ functions, GUAS, and matrix Rayleigh bounds.
- `Papers/arxiv_2105_14113/SwitchingCycle.lean`: $L$-switching-cycle structure, cardinality proof $N(N-1)^{L-1}d^L$, state transition matrices, and switching-signal decomposition/realization theorems.
- `Papers/arxiv_2105_14113/CycleStability.lean`: Conditions (a) and (b), their equivalence, and sufficiency for uniform GUAS (Theorem 1).
- `Papers/arxiv_2105_14113/NecessityAndComparison.lean`: Necessity for large $L$ (Theorem 2), Lemmas 1 and 2, and Remark 1.
- `Papers/arxiv_2105_14113/ArbitrarySwitching.lean`: Section III-C multi-step and switched Lyapunov criteria for arbitrary switching ($\tau_{\min} = \tau_{\max} = 1$) and nonconservativeness for large $L$.
- `Papers/arxiv_2105_14113/NumericalExample.lean`: Section IV numerical example (Table 2) and joint satisfiability witness.
- `## Formalization Notes`: Formalization notes on `arXiv:2105.14113v1`.
