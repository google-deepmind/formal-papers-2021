# Toward Trainability of Deep Quantum Neural Networks (`arXiv:2112.15002`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the theoretical results in *Toward Trainability of Deep Quantum Neural Networks* by Kaining Zhang, Min-Hsiu Hsieh, Liu Liu, and Dacheng Tao (`arXiv:2112.15002`).

## Source & Attribution

- **Title**: *Toward Trainability of Deep Quantum Neural Networks*
- **Author(s)**: Kaining Zhang, Min-Hsiu Hsieh, Liu Liu, Dacheng Tao
- **Copyright**: Copyright © 2021 Kaining Zhang, Min-Hsiu Hsieh, Liu Liu, Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15002 (`arXiv:2112.15002v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every mathematical lemma, theorem, and remark compiled in `main.tex` is formalized under `namespace Papers.arxiv_2112_15002` and exported by `Papers/arxiv_2112_15002.lean`:

| Paper Item (`main.tex`) | Description | Lean Declaration (`Papers.arxiv_2112_15002.*`) | Module |
| --- | --- | --- | --- |
| Lemma 1 (`tqnn_params_shifting`, Eq. (2), L157–160, L464–470) | Parameter-shift rule $\partial_{\theta_j} f = f(\theta + \frac{\pi}{4}e_j) - f(\theta - \frac{\pi}{4}e_j)$ | `lemma_parameter_shift_rule` (and `deriv_cost_inl` for CL-QNNs) | `TechnicalLemmas`, `Trainability` |
| Lemma 2 (`tqnn_lemma_wawbwcwd`, L493–502) | Uniform-angle expectation $\mathbb{E}_\theta[\mathrm{Tr}(O W \rho_1 W^\dagger)\mathrm{Tr}(O W \rho_2 W^\dagger)]$ | `lemma_expectation_prod` (and `expectation_trace_mul_trace_of_isHermitian`) | `TechnicalLemmas` |
| Lemma 3 (`tqnn_lemma_w_plus_minus`, L539–547) | Uniform-angle expectation $\mathbb{E}_\theta[(\mathrm{Tr}(O W_+ \rho W_+^\dagger) - \mathrm{Tr}(O W_- \rho W_-^\dagger))^2]$ | `lemma_expectation_shift_sq` (and `expectation_trace_shift_sub_sq_of_isHermitian`) | `TechnicalLemmas` |
| Theorem 1 (`tqnn_appendix_lemma_cost`, Eq. `tqnn_appendix_lemma_cost_equation`, L210–217) | Squared loss lower bound $\mathbb{E}_{\boldsymbol{\theta}}[f(\boldsymbol{\theta})^2] \ge (\mathrm{Tr}[\sigma_{\mathbf{3\mid i}}\rho_{\mathrm{in}}])^2 / 8^{LS}$ | `theorem_cost_sq_lower_bound` (and `theorem_cost_sq_lower_bound_of_isHermitian`) | `ControlledLayer` |
| Remark (L227) | Zero-state trace $\mathrm{Tr}[\sigma_{\mathbf{3\mid i}}(|0\rangle\langle 0|)^{\otimes N}] = 1$ | `trace_zLocalPauli_zeroState_eq_one` | `ControlledLayer` |
| Eq. `tqnn_appendix_lemma_partial_derivative_equation` (L690) | Partial-derivative bound $\mathbb{E}_{\boldsymbol{\theta}}[(\partial f/\partial\theta_{\ell,n}^{(j)})^2] \ge 4(\mathrm{Tr}[\sigma_{\mathbf{3\mid i}}\rho_{\mathrm{in}}])^2 / 8^{LS}$ for $\ell < L$ | `partial_derivative_sq_lower_bound` | `Trainability` |
| Theorem 2 (`tqnn_appendix_theorem`, Eq. `tqnn_appendix_theorem_eq`, L219–225) | Gradient-norm bound $\mathbb{E}_{\boldsymbol{\theta}}\|\nabla_{\boldsymbol{\theta}} f\|^2 \ge \frac{12(L-1)S}{8^{LS}}(\mathrm{Tr}[\sigma_{\mathbf{3\mid i}}\rho_{\mathrm{in}}])^2$ | `theorem_grad_norm_sq_lower_bound` (and `theorem_grad_norm_sq_lower_bound_of_isHermitian`) | `Trainability` |
| Section 4.1 (`tqnn_toy_eq`, L311–315) | Concrete 3-qubit, 2-block ring-CZ CL-QNN witnesses inhabiting all hypotheses with strictly positive bounds | `witness_toyModel_trainability`, `witness_toyModel_pauliX_observable`, `witness_lemmas_nondegenerate` | `Witnesses` |

## Architecture & Upstream Reuse

The formalization builds directly on canonical upstream quantum, measure-theoretic, and analytic carriers:

- **`CslibFrontier`**: `Cslib.Quantum.{pauliX, pauliY, pauliZ}`, `Cslib.Quantum.{pauliX_mul_pauliY, pauliZ_mul_pauliX, pauliZ_mul_pauliY}`, `Cslib.Quantum.{Qubits, Gate, place, blockEmb, ket}`, `Cslib.Quantum.{IsDensityMatrix, pureState, isDensityMatrix_pureState}`.
- **`TauCeti`**: `TauCeti.measurePreserving_piSplitAt` for coordinate-by-coordinate Fubini peeling on the independent uniform product measure `uniformAnglePi`.
- **`Mathlib`**: genuine matrix exponential `NormedSpace.exp` for rotation gates $e^{-i\theta G}$, conditional Lebesgue probability measure `ProbabilityTheory.cond volume (Set.Icc 0 (2 * Real.pi))`, product measure `MeasureTheory.Measure.pi`, `Matrix.unitaryGroup`, `Matrix.IsHermitian`, `EuclideanSpace ℝ`, and `gradient`.

### Modules

- `Papers/arxiv_2112_15002/PauliGates.lean` — `N`-qubit Pauli tensor products, matrix-exponential rotation gates with Euler identity, controlled-Z layers, and tail-block embeddings `I^{⊗ S} ⊗ W'`.
- `Papers/arxiv_2112_15002/TechnicalLemmas.lean` — uniform angle measure on `[0, 2π]`, trigonometric expectations, Heisenberg-picture conjugation, and **Lemmas 1–3**.
- `Papers/arxiv_2112_15002/ControlledLayer.lean` — CL-QNN architecture `ControlledLayerCircuit`, product uniform measure `uniformAnglePi`, universal layer-peeling inequality, **Theorem 1**, and the zero-state trace remark.
- `Papers/arxiv_2112_15002/Trainability.lean` — `C^1` smoothness of `cost`, Euclidean gradient decomposition, CL-QNN parameter-shift rule, shifted rotation layer collapse, Eq. `tqnn_appendix_lemma_partial_derivative_equation`, and **Theorem 2**.
- `Papers/arxiv_2112_15002/Witnesses.lean` — non-degenerate intended-domain joint-hypothesis witnesses based on Section 4.1 (`N = 3, S = 1, L = 2` ring-CZ CL-QNN with parameterized 2-qubit tail unitaries).
- `Papers/arxiv_2112_15002.lean` — top-level public export module.

## Scope & Standing Assumptions

- **Standing domain assumptions**: Following the paper's setup (`main.tex`, Section 3.1), $S \le N$ (`hSN : S ≤ N`) ensures the $S$-local observable acts on the first $S$ of $N$ qubits, and Theorem 1 takes $L \ge 1$ (`hL : 1 ≤ L`, matching $\ell \in \{1, \dots, L\}$; Theorem 2 holds for all $L \in \mathbb{N}$ via real subtraction $(L : \mathbb{R}) - 1$). Arbitrary parameterized tail unitaries $W'_\ell(\boldsymbol{\theta}'_\ell) \in U(2^{N-S})$ are assumed entrywise measurable in Theorem 1 (ensuring Bochner integrability) and entrywise $C^1$ in Theorem 2 (ensuring `gradient` exists everywhere and $\|\nabla_{\boldsymbol{\theta}} f\|^2$ is continuous and integrable on $[0, 2\pi]^P$).
- **Numerical experiments**: Section 4 (`main.tex:260–434`) reports PennyLane numerical simulations (toy model, Ising model, and wine dataset binary classification); these empirical simulations are outside formal proof scope, while the Section 4.1 toy model architecture ($N = 3, S = 1, L = 2$) is instantiated in `Witnesses.lean` to verify joint non-vacuity.
