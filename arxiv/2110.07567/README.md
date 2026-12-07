# Resource-constrained Federated Edge Learning with Heterogeneous Data (arXiv:2110.07567)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Resource-constrained Federated Edge Learning with Heterogeneous Data: Formulation and Analysis*
- **Author(s)**: Yi Liu, Yuanshao Zhu, James J. Q. Yu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.07567 (`arXiv:2110.07567v1`); arXiv:2110.07567
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical formulation, algorithmic definitions, convergence theorems, and communication complexity analysis of `arXiv:2110.07567` in Lean 4 (`namespace Papers.arxiv_2110_07567`), exported via `Papers/arxiv_2110_07567.lean`. All definitions and proofs use canonical `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` carriers (`EuclideanSpace ℝ (Fin d)`, Loewner-ordered matrices `Matrix (Fin d) (Fin d) ℝ`, `gradient`, `LipschitzWith`, `StrongConvexOn`, `PMF`, `Asymptotics.IsBigO`, `Cslib.MachineLearning.empiricalRisk`) and compile with zero `sorry` under the standard Lean axioms.

## Module Structure

- **`Papers/arxiv_2110_07567/Defs.lean`**: Federated empirical risk (`clientObjective`, `federatedObjective`), distributed Newton step (`distributedNewtonStep`), One-vs-All prediction and FedOVA asynchronous class-wise aggregation (`ovaPredict`, `fedOVAAggregate`, `fedOVARound`), GGN / FIM / diagonalized FIM approximations (`ggnBatchApprox`, `fimBatchApprox`, `diagFimBatchApprox`), BFGS/L-BFGS updates and two-loop recursion (`bfgsHessianStep`, `bfgsInvStep`, `lbfgsHessian`, `lbfgsInv`, `lbfgsTwoLoop`, `lbfgsMemoryWindow`), smoothness/spectral/curvature predicates (`IsSmooth`, `SpectralBounds`, `CurvaturePairCondition`), finite-population mini-batch sampling (`Batch`, `batchGrad`, `fullObjective`, `samplingFactor`, `optGradNoise`), and stochastic trajectory expectations (`pmfExpect`, `pmfExpectVec`, `trajExpect`, `qnIterate`, `fimLBFGSIterate`).
- **`Papers/arxiv_2110_07567/LBFGS.lean`**: Spectral bounds equivalences, BFGS single-step symmetry, positive definiteness, trace bound, Schur-complement determinant identity, Sherman–Morrison–Woodbury inverse identity, two-loop equivalence (`lbfgsTwoLoop_eq_lbfgsInv_mulVec`), **Lemma 1** (`lemma_1_lbfgs_spectral_bounds`), explicit counterexamples to literal **Lemma 2** (`lemma_2_counterexample_neg_curvature`, `lemma_2_counterexample_fim_unbounded`), and repaired **Lemma 2** (`lemma_2_repaired`).
- **`Papers/arxiv_2110_07567/StronglyConvex.lean`**: Descent lemma, Polyak–Łojasiewicz inequality, Baillon–Haddad co-coercivity, exact finite-population sampling-without-replacement unbiasedness (`batchExpect_batchGrad_eq`) and variance identity (`batchExpect_norm_sq_sub_eq`), **Theorem 1** (`theorem_1_strongly_convex`, `theorem_1_strongly_convex_asymptotic`, `theorem_1_fim_lbfgs_end_to_end`), the `κ = Λ / λ` variant without individual component convexity (`theorem_1_without_component_convexity`), and a concrete 2D sharpness witness (`theorem_1_component_convexity_sharp`).
- **`Papers/arxiv_2110_07567/NonConvex.lean`**: **Theorem 2** (`theorem_2_nonconvex`, `theorem_2_nonconvex_asymptotic`) and end-to-end wiring with repaired Lemma 2 (`theorem_2_fim_lbfgs_end_to_end`).
- **`Papers/arxiv_2110_07567/Complexity.lean`**: **Assumption 7** block-diagonal and diagonal GGN Hessian-vector product decompositions (`blockDiag_ggn_mulVec_eq_sum`, `diagonal_ggn_mulVec_eq_sum`), **Theorem 3** (`theorem_3_communication_cost_explicit`, `theorem_3_communication_cost_isBigO`, `theorem_3_stage_composition_isBigO`), FedAvg asymptotic comparison (`fedAvg_communication_cost_le`, `fimLBFGS_isLittleO_fedAvg`), boundary sharpness of `m ≥ 1` (`theorem_3_requires_m_pos`), and a non-degenerate joint-hypothesis non-vacuity witness (`joint_nonvacuity_witness`).

## Paper-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2110_07567`) |
| --- | --- |
| §3.1–3.2, Eqs. (1)–(2) (`main.tex:204-223`) | `clientObjective`, `clientObjective_eq_empiricalRisk`, `federatedObjective`, `federatedObjective_eq_global_average`, `distributedNewtonStep` |
| §3.3, §4.2, Alg. 2, Eq. (11) (`main.tex:233-260, 381-405`) | `ovaPredict`, `ovaPredict_spec`, `fedOVAAggregate`, `fedOVAAggregate_const`, `fedOVARound`, `fedOVARound_indep` |
| §4.1, Eqs. (7)–(9), Alg. 1, Eq. (23) (`main.tex:289-340, 770-776`) | `ggnBatchApprox`, `fimBatchApprox`, `fimBatchApprox_posSemidef`, `diagFimBatchApprox`, `diagFimBatchApprox_posSemidef`, `bfgsHessianStep`, `bfgsInvStep`, `lbfgsHessian`, `lbfgsInv`, `lbfgsTwoLoop`, `lbfgsTwoLoop_eq_lbfgsInv_mulVec` |
| Assumptions 1–2 (`main.tex:420-452`) | `IsSmooth`, `SpectralBounds`, `descent_lemma_of_isSmooth`, `batchExpect_batchGrad_eq`, `batchExpect_norm_sq_sub_eq` |
| **Lemma 1** (`main.tex:454-459`, Proof `main.tex:765-786`) | `lbfgsInv_spectralBounds_explicit`, `lemma_1_lbfgs_spectral_bounds` |
| **Theorem 1** (`main.tex:461-470`, Proof `main.tex:819-860`) | `contraction_factor_mem_Ico`, `theorem_1_strongly_convex`, `theorem_1_strongly_convex_asymptotic`, `theorem_1_fim_lbfgs_end_to_end`, `theorem_1_without_component_convexity`, `theorem_1_component_convexity_sharp` |
| **Lemma 2** (`main.tex:500-505`, Proof `main.tex:788-816`) | `lemma_2_counterexample_neg_curvature`, `lemma_2_counterexample_fim_unbounded`, `lemma_2_repaired` |
| **Theorem 2** (`main.tex:508-520`, Proof `main.tex:863-864`) | `theorem_2_nonconvex`, `theorem_2_nonconvex_asymptotic`, `theorem_2_fim_lbfgs_end_to_end` |
| Assumption 7 & HVP sum (`main.tex:526-537`) | `blockDiag_ggn_mulVec_eq_sum`, `diagonal_ggn_mulVec_eq_sum` |
| **Theorem 3** & FedAvg comparison (`main.tex:540-549`) | `ValidCommParams`, `theorem_3_communication_cost_explicit`, `theorem_3_communication_cost_isBigO`, `theorem_3_stage_composition_isBigO`, `fedAvg_communication_cost_le`, `fimLBFGS_isLittleO_fedAvg`, `theorem_3_requires_m_pos` |
| Non-degenerate joint witness | `joint_nonvacuity_witness` |

## Upstream Reuse

- `Cslib.MachineLearning.empiricalRisk` (`CslibFrontier.MachineLearning.LossMinimization.Basic`)
- `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`)
- `image_le_of_lipschitzWith_hasFDerivAt`, `norm_sq_le_of_lipschitzWith_hasFDerivAt` (`CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv`)
- `ConvexOn.add_inner_le_of_hasGradientAt`, `convexOn_of_forall_add_inner_le`, `StrongConvexOn.add_inner_add_le_of_hasGradientAt` (`CslibFrontier.Foundations.Analysis.Convex.FirstOrder`)
- `StrongConvexOn.add_le_of_isMinOn` (`CslibFrontier.Foundations.Analysis.Convex.Strong`)
- `Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis` (`TauCeti.Analysis.Matrix.Spectrum`)
- `Mathlib.Analysis.Matrix.{Order,PosDef,Spectrum}`, `Mathlib.LinearAlgebra.Matrix.SchurComplement`, `Mathlib.Analysis.Calculus.Gradient.Basic`, `Mathlib.Analysis.Asymptotics.*`

## Formalization Notes

1. **Lemma 2 curvature lower bound (`main.tex:500-505, 800`, `arXiv:2110.07567`)**:
   Assumptions 3–6 impose only an upper bound `ℬ^S ≤ L I` on the stochastic curvature operator without a positive lower curvature bound, whereas the proof (`main.tex:800`) invokes `θ₁ ‖s_t‖² ≤ y_tᵀ s_t`. Without a positive lower curvature bound, the stated two-sided spectral bound `θ₁ I ≤ 𝐇_t ≤ θ₂ I` does not hold in general:
   - `Papers.arxiv_2110_07567.lemma_2_counterexample_neg_curvature` shows on `f(x) = cos(x)` (satisfying Assumptions 3–6 with `Λ = L = 1`) that one BFGS step with the true Hessian at `x = π / 4` produces a strictly negative entry `H₁ 0 0 < 0`, violating `θ₁ I ≤ H₁` for every `θ₁ > 0`.
   - `Papers.arxiv_2110_07567.lemma_2_counterexample_fim_unbounded` shows on `f(x) = 1 - cos(x)` with the positive semidefinite empirical FIM `sin²(x) • 1` that for every `θ₂ > 0` there exist arbitrarily small steps `x` whose BFGS inverse `H₁` exceeds `θ₂ I`.
   - `Papers.arxiv_2110_07567.lemma_2_repaired` proves the sharp repair obtained by restoring the positive curvature pair hypothesis `CurvaturePairCondition lam L` (`0 < lam ≤ L`) matching the condition used in `main.tex:800`, and `Papers.arxiv_2110_07567.theorem_2_fim_lbfgs_end_to_end` wires this repaired bound directly into Theorem 2.

2. **Theorem 1 component convexity vs. `κ = Λ / λ` factor (`main.tex:461-470, 833-847`, `arXiv:2110.07567`)**:
   The displayed theorem statement (`main.tex:462-465`) uses `μ = θ₂² (λ + Λ β(b)) Λ` (without the condition number `κ = Λ / λ`), whereas the proof (`main.tex:833, 839, 847`) carries `κ` through the variance bound `μ_κ = θ₂² (λ + Λ β(b) κ) Λ` and drops `κ` only at the final line (`main.tex:855`).
   - When each component function `f_i` is individually convex and `Λ`-smooth, Baillon–Haddad co-coercivity yields the exact `κ`-free constant `μ = θ₂² (λ + Λ β(b)) Λ` verbatim (`theorem_1_strongly_convex`, `theorem_1_strongly_convex_asymptotic`, `theorem_1_fim_lbfgs_end_to_end`).
   - When the components `f_i` are only `Λ`-smooth (without individual convexity) while the global average `f` is `λ`-strongly convex, `theorem_1_without_component_convexity` proves the exact recurrence with `μ_κ = θ₂² (λ + Λ β(b) κ) Λ`, and `theorem_1_component_convexity_sharp` constructs an explicit 2D non-convex-component instance (`λ = 1/100, Λ = 2, n = 2, b = 1, N = 0`) where one stochastic step strictly exceeds the `κ`-free bound.
   - Standard display slips in the source TeX are also resolved cleanly in the Lean statements: Eq. (13) (`main.tex:430`) and `main.tex:451` omit the square on the norm (and `main.tex:451` reverses the inequality sign), and the theorem display (`main.tex:465`) omits the exponent `t` on `[1 - 2 α (λ θ₁ - α μ)]^t` (which appears as `o^k` in `main.tex:847`).

3. **Theorem 3 positive memory size (`main.tex:321, 540-547`, `arXiv:2110.07567`)**:
   Algorithm 1 specifies memory size `m > 0` (`main.tex:321`), which together with `τ ≥ m² + m` (`main.tex:541`) guarantees `τ ≥ 2` and `log τ ≥ log 2 > 0`. `theorem_3_requires_m_pos` records that at the degenerate boundary `m = 0, τ = 1` the condition `τ ≥ m² + m` holds while `d log τ + m² = 0 < 4 d = fimLBFGSCommCost d 1 0`.
