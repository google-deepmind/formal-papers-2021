# Mitigating Noise-Induced Gradient Vanishing in Variational Quantum Algorithm Training

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Mitigating Noise-Induced Gradient Vanishing in Variational Quantum Algorithm Training* by Anbang Wu, Gushu Li, Yufei Ding, and Yuan Xie (`arXiv:2111.13209`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Mitigating Noise-Induced Gradient Vanishing in Variational Quantum Algorithm Training*
- **Author(s)**: Anbang Wu, Gushu Li, Yufei Ding, Yuan Xie
- **Copyright**: Copyright © 2021 Anbang Wu, Gushu Li, Yufei Ding, Yuan Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13209 (`arXiv:2111.13209v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2111_13209` and are exported via `Papers/arxiv_2111_13209.lean`:

- **`Papers/arxiv_2111_13209/Pauli.lean`**: $n$-qubit Hermitian Pauli strings (`hermPauliString`), Pauli representation (Definition 2.1), observable rank (Definition 2.2), Parseval and unitary-invariance identities, local Pauli channels (Definition 2.3), and commutator Pauli-norm bounds.
- **`Papers/arxiv_2111_13209/NoisyVQC.lean`**: $L$-layer local-Pauli noisy VQCs (`VQCLayer`, `NoisyVQC`), Duhamel integral derivatives (`NoisyVQC.stateDeriv`, Lemma A.1), cost function $C_0$ (Definition 2.4, Proposition 2.1), exponential Pauli decay (Lemma 2.2), and gradient vanishing bounds (Lemma 2.1).
- **`Papers/arxiv_2111_13209/TruncatedCost.lean`**: truncated-subspace observables (`subspaceObs1`, `subspaceObs2`, `tracelessObs`), cost functions $C_1$, $C_2$, $C_{2,\alpha}$, and $C_{2,\alpha,\beta}$ (Definitions 3.1–3.2), Propositions 3.1–3.4, and Theorem 3.1 (`NoisyVQC.mitigating_gradient_vanishing`).
- **`Papers/arxiv_2111_13209/GradientCounterexamples.lean`**: Example 3.1 (`example_measurement_truncation`), compiling counterexamples to the literal constants in Proposition 3.2 and Theorem 3.1, and a non-degenerate joint-hypothesis witness (`mitigating_gradient_vanishing_witness`).
- **`Papers/arxiv_2111_13209/Optimization.lean`**: singularity of $C_2$ (Proposition 3.5), optimization of $C_1$ via $C_2$ and regularized $C_{2,\alpha}$ (Theorem 3.2, with an unregularized VQC counterexample), solution space dimension of $C_1$ (Proposition 3.6), and a Section 3.3 witness (`optimization_results_witness`).

## Upstream Libraries Reused

- **`CslibFrontier`** (`CslibFrontier.Foundations.Quantum.{Pauli,Clifford,PauliTwirl,DensityMatrix}`, `CslibFrontier.Foundations.Data.BitString.Sign`): `pauliX`, `pauliY`, `pauliZ`, `pauliString`, `IsDensityMatrix`, `pureState`, `IsDensityMatrix.conj_unitary`, `isDensityMatrix_pureState`, `signVal`.
- **`TauCeti`** (`TauCeti.Analysis.Matrix.Normed`, `TauCeti.Analysis.Normed.Algebra.MatrixExponential`, `TauCeti.Analysis.SpecialFunctions.Exponential`): operator-normed matrix algebra, `hasFDerivAt_exp`, `expFDeriv_apply_eq_integral`, and interval integrability for Duhamel's formula.
- **`Mathlib`**: `Matrix.IsHermitian` spectral decomposition (`Mathlib.Analysis.Matrix.Spectrum`), `EuclideanSpace`, `HasDerivAt`/`deriv`, `Filter.Tendsto`, and `Module.finrank`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2111_13209` |
| :--- | :--- |
| Definition 2.1 (`main.tex:212-215`) | `hermPauliString`, `pauliCoeff`, `pauliWeight`, `pauli_representation`, `pauli_representation_density` |
| Definition 2.2 (`main.tex:217-219`) | `observableRank` |
| Definition 2.3 (`main.tex:236-240`) | `LocalPauliParams`, `singlePauliChannel`, `localPauliChannel`, `localPauliChannel_isDensityMatrix` |
| Noisy VQC model (`main.tex:226-251`) | `VQCLayer`, `VQCLayer.unitary`, `NoisyVQC`, `NoisyVQC.outputState`, `NoisyVQC.isDensityMatrix_outputState` |
| Definition 2.4 (`main.tex:255-258`) | `NoisyVQC.cost0`, `NoisyVQC.cost0_eq_sum_eigenvalues` |
| Proposition 2.1 (`main.tex:259-262`) | `NoisyVQC.hasDerivAt_cost0`, `NoisyVQC.deriv_cost0_eq_dot` |
| Lemma 2.1 (`lemma:grad_van_pauli`, `main.tex:266-272`) | `NoisyVQC.grad_van_pauli_sharp`, `grad_van_pauli_wang_convention`, `grad_van_pauli_literal_counterexample` |
| Lemma 2.2 (`exp-decay`, `main.tex:277-278`) | `NoisyVQC.exp_decay_abs`, `NoisyVQC.exp_decay`, `exp_decay_counterexample_negative_q` |
| Definition 3.1 (`def:cost1_original`, `main.tex:325-330`) | `measProb`, `cost1Eig`, `cost1State`, `NoisyVQC.cost1` |
| Proposition 3.1 (`prop:cost1_observable`, `main.tex:335-341`) | `subspaceObs1`, `subspaceObs2`, `cost1_eq_trace_ratio`, `NoisyVQC.cost1_eq_cost1Eig` |
| Example 3.1 (`main.tex:345-348`) | `example_measurement_truncation` |
| Proposition 3.2 (`prop:gradc1`, `main.tex:358-362, 664-689`) | `NoisyVQC.deriv_cost1_bound_sharp`, `NoisyVQC.deriv_cost1_bound`, `NoisyVQC.deriv_cost1_bound_of_grad_bound`, `prop_gradc1_literal_counterexample_neg_eigenval`, `prop_gradc1_literal_counterexample_nonneg_eigenval` |
| Proposition 3.3 (`prop:dom_term`, `main.tex:367-371, 691-706`) | `cost1_pauli_formula`, `tendsto_deriv_cost1_zero`, `NoisyVQC.tendsto_deriv_cost1_zero` |
| Definition 3.2 (`main.tex:380-385`) & refinements (`main.tex:443-449`) | `tracelessObs`, `cost2State`, `NoisyVQC.cost2`, `cost2RegState`, `NoisyVQC.cost2Reg`, `cost2PenState`, `NoisyVQC.cost2Pen` |
| Proposition 3.4 (`truncate gradient`, `main.tex:392-397, 714-723`) | `NoisyVQC.hasDerivAt_cost2`, `NoisyVQC.deriv_cost2_eq` |
| Theorem 3.1 (`theo:large_gradient`, `main.tex:403-406, 729-778`) | `NoisyVQC.deriv_cost1_eq_deriv_cost2_add`, `NoisyVQC.mitigating_gradient_vanishing`, `NoisyVQC.mitigating_gradient_vanishing_of_grad_bound`, `mitigating_gradient_vanishing_literal_counterexample`, `mitigating_gradient_vanishing_witness` |
| Proposition 3.5 (`prop:cost2_singular`, `main.tex:415-416, 787-806`) | `cost2ConstrainedMin`, `cost2State_ge_constrainedMin`, `tendsto_cost2ConstrainedMin_atBot`, `tendsto_deriv_cost2ConstrainedMin_atTop`, `cost2_singularity_pureState_path`, `cost2_unbounded_below` |
| Theorem 3.2 (`theo:optimization_scheme`, `main.tex:424-429, 812-821`) | `NoisyVQC.optimizing_cost1_from_stage1_minimizer`, `NoisyVQC.optimizing_cost1_of_cost2_constrainedMin`, `NoisyVQC.optimizing_cost1_with_cost2Reg`, `optimization_scheme_unregularized_counterexample` |
| Proposition 3.6 (`prop:cost1_soldim`, `main.tex:435-437, 825-836`) | `cost1SolutionSubspace`, `cost1Eig_pureState_eq_min_iff`, `finrank_cost1SolutionSubspace`, `finrank_cost1SolutionSubspace_unique_min` |
| Lemma A.1 (`lemma:tl_dr`, `main.tex:650-660`) | `NoisyVQC.trace_stateDeriv` |

## Formalization Notes

During formalization of `arXiv:2111.13209`, five discrepancies between literal statements in `main.tex` and the stated circuit model were identified, verified by compiling counterexample theorems under standard Lean axioms, and paired with sharp repaired theorems (and, where relevant, conditional versions matching the paper's cited conventions):

1. **Sign of the single-qubit noise parameter in Lemma 2.2 (`exp-decay`, `main.tex:264, 277-278`, `arXiv:2111.13209`)**: Defining `q = max{1 - 2q_Y - 2q_Z, 1 - 2q_X - 2q_Z, 1 - 2q_X - 2q_Y}` without requiring the single-qubit Pauli eigenvalues to be nonnegative allows `q < 0` (for example `q_X = q_Y = q_Z = 1/3` gives `q = -1/3`), at which the literal inequality `‖a^L‖_2 ≤ q^L √(2^n - 1)` fails for odd `L`; see `Papers.arxiv_2111_13209.exp_decay_counterexample_negative_q`. The bound holds unconditionally using `LocalPauliParams.contractionParam` (`max{|λ_X|, |λ_Y|, |λ_Z|}`, `NoisyVQC.exp_decay_abs`) and holds verbatim for `noiseParam` under `LocalPauliParams.IsPhysical` (`q_Y + q_Z, q_X + q_Z, q_X + q_Y ≤ 1/2`, `NoisyVQC.exp_decay`).

2. **Generator-scale and noise-layer convention in Lemma 2.1 (`lemma:grad_van_pauli`, `main.tex:231-233, 243-246, 266-272`, `arXiv:2111.13209`)**: Lemma 2.1 cites the constant `√(2^{n+1} - 2) q^{L+1}` from Wang et al. (2021), which uses half-angle gates `exp(-i (θ/2) H)` together with an additional pre-circuit noise channel (`L + 1` noise layers). Under the full-angle definition `U_l(θ_l) = exp(-i ∑_j (θ_{lj} H_{lj} + R_{lj}))` (`equ:uni_def`, `main.tex:232`) and `L` post-layer noise channels (`main.tex:243-246`), the literal `√(2^{n+1} - 2) q^{L+1}` upper bound fails at `n = 1, L = 1, q = 1/2`; see `Papers.arxiv_2111_13209.grad_van_pauli_literal_counterexample`. We prove both the sharp bound `2 √(2^n - 1) N_{lm} ‖η_{lm}‖_∞ q^L` for the paper's stated model (`NoisyVQC.grad_van_pauli_sharp`) and the exact literal `√(2^{n+1} - 2) q^{L+1}` bound under the Wang et al. half-angle and pre-circuit-noise convention (`grad_van_pauli_wang_convention`).

3. **Eigenvalue sign and constant factor in Proposition 3.2 (`prop:gradc1`, `main.tex:358-362, 664-689`, `arXiv:2111.13209`)**: First, bounding `|C_1|` by `max_{i ∈ S} λ_i` rather than `max_{i ∈ S} |λ_i|` yields a negative right-hand side when all eigenvalues in `S` are negative (`Papers.arxiv_2111_13209.prop_gradc1_literal_counterexample_neg_eigenval`, `n = 1, L = 1, λ_0 = -10`). Second, even when all eigenvalues in `S` are nonnegative, inheriting the Lemma 2.1 factor `√(2^{n+1} - 2) q^{L+1}` causes the literal bound to fail for `equ:uni_def` at `n = 2, L = 1, q = 1/10` (`Papers.arxiv_2111_13209.prop_gradc1_literal_counterexample_nonneg_eigenval`). In addition, the triangle-inequality estimate in `main.tex:678` needs only a single factor `1 / k_2` on the second term (since `|C_1| ≤ max_{i ∈ S} |λ_i|` directly). We prove the sharp repaired bound (`NoisyVQC.deriv_cost1_bound_sharp`), the `1 / k_2^2` variant matching the paper's algebra (`NoisyVQC.deriv_cost1_bound`), and the conditional literal bound assuming the Lemma 2.1 input bound (`NoisyVQC.deriv_cost1_bound_of_grad_bound`).

4. **Amplification exponent and general-dimension algebra in Theorem 3.1 (`theo:large_gradient`, `main.tex:403-406, 729-778`, `arXiv:2111.13209`)**: Inheriting the Lemma 2.1 bound `√(2^{n+1} - 2) q^{L+1}` in Case (2) of Appendix B (`main.tex:770`) makes the literal `s / q^{L+1}` lower bound fail under `equ:uni_def` at `n = 2, L = 4, L_0 = 1, ε = 1, q = 10^{-4}`; see `Papers.arxiv_2111_13209.mitigating_gradient_vanishing_literal_counterexample`. Moreover, the intermediate step on `main.tex:739, 747` writes the 3D cross-product identity `a × (w_1 × w_2)`, whereas the Pauli vectors live in `ℝ^{4^n - 1}`; the exact identity holds directly in arbitrary dimension without cross products (`NoisyVQC.deriv_cost1_eq_deriv_cost2_add`). We prove the sharp repaired theorem with `2 √(2^n - 1)` and `s' / q^L` (`NoisyVQC.mitigating_gradient_vanishing`), the conditional literal `s / q^{L+1}` bound given the Lemma 2.1 input bound (`NoisyVQC.mitigating_gradient_vanishing_of_grad_bound`), and a non-degenerate witness (`mitigating_gradient_vanishing_witness`).

5. **Singularity behavior in unregularized Theorem 3.2 (`theo:optimization_scheme`, `main.tex:424-429, 812-821`, `arXiv:2111.13209`)**: As established by Proposition 3.5, unregularized `C_2` diverges to `-∞` as `m = Tr(ρ O_2) → k_2^+` whenever `C_1 < k_1 / k_2`, even when `C_1` is strictly above `C_1^*`. Consequently, a convergent parameter sequence `θ_k → θ^*` on a concrete 2-qubit noiseless `NoisyVQC` can keep `Tr(ρ(θ_k) O_2) > k_2` and drive `C_2(θ_k) → -∞` strictly monotonically while holding `C_1(θ_k) = 1/2` bounded away from `C_1^* = 0`; see `Papers.arxiv_2111_13209.optimization_scheme_unregularized_counterexample`. We formalize both the Stage-1 constrained-minimizer convergence following Appendix C (`NoisyVQC.optimizing_cost1_from_stage1_minimizer`, `NoisyVQC.optimizing_cost1_of_cost2_constrainedMin`) and global convergence `C_1(θ_k) → C_1^*` for the paper's regularized cost function `C_{2,α}` (`main.tex:444`) under `α > 0`, `(k_2 - α) λ_min ≤ k_1`, and `Tr(ρ_k O_2) ≥ k_2` (`NoisyVQC.optimizing_cost1_with_cost2Reg`).

Additional explicit domain hypotheses formalized alongside the paper's statements:
- **Proposition 3.5 (`prop:cost2_singular`)**: assumes a proper nonempty subspace `0 < |S| < 2^n` (so `(k_2, 1]` is nonempty) and non-constant eigenvalues on `S` (`∃ j ∈ S, λ_min < λ_j`, equivalent to `λ_min < k_1 / k_2` used at `main.tex:802`).
- **Proposition 3.6 (`prop:cost1_soldim`)**: proves the general complex dimension `2^n - |S| + |S_min|` (`finrank_cost1SolutionSubspace`), specializing to `2^n - |S| + 1` when the minimum eigenvalue on `S` is non-degenerate (`|S_min| = 1`, matching `main.tex:833`, `finrank_cost1SolutionSubspace_unique_min`).
