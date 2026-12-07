# Relativistic Zero-Knowledge Protocol for NP Over the Internet Unconditionally Secure Against Quantum Adversaries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of André Chailloux and Yann Barsamian, *Relativistic zero-knowledge protocol for NP over the internet unconditionally secure against quantum adversaries* (`arXiv:2112.01386`, 2021).

All definitions and theorems live under `namespace Papers.arxiv_2112_01386`, exported via `Papers.arxiv_2112_01386`, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Relativistic zero-knowledge protocol for NP over the internet unconditionally secure against quantum adversaries*
- **Author(s)**: André Chailloux, Yann Barsamian
- **Copyright**: Copyright © 2021 André Chailloux, Yann Barsamian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01386 (`arXiv:2112.01386v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, protocols, security proofs, and concrete parameter bounds in `main.tex` (`Problem 1`, `Sections 2–4`, `Propositions 1–4`, `Lemmas 2–3`, `Theorems 1–3`, `Equations (1)–(2)`, `Equation (C3)`, and `Equations (D2)–(D3)`). Empirical laptop/desktop network-latency benchmarks and timing histograms (`Figures 3–5` and `Appendix E`) are experimental measurements rather than mathematical theorems and are not formalized.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2112_01386.lean` | Umbrella module re-exporting all five submodules. |
| `Papers/arxiv_2112_01386/Defs.lean` | Syndrome Decoding `SD(n, k, w)` (`Problem 1`), the relativistic `𝔽_Q` commitment scheme (`Section 2`), Stern's protocol and `Proposition 1` (3-special soundness, `Appendix B`), the entangled game `G^{\mathrm{rel}}_{\mathrm{Stern}}` (`Figure 1`, `Appendix C`), and space-time timing constraints (`Section 4`, `Equations (1)–(2)`). |
| `Papers/arxiv_2112_01386/ZeroKnowledge.lean` | Perfect completeness and perfect zero-knowledge (single-round adaptive and `R`-round sequential) against arbitrary verifiers (`Section 3`). |
| `Papers/arxiv_2112_01386/ConsecutiveMeasurements.lean` | `Lemma 2` (trigonometric inequality), `Proposition 3` (pure-state consecutive measurement bound), `Lemma 3` (projector-splitting Loewner inequality from [CL17]), and `Proposition 2` (general mixed-state consecutive measurement bound), together with compiling counterexamples and repaired bounds noted below. |
| `Papers/arxiv_2112_01386/GameSoundness.lean` | Winning-set cardinality bounds, `Lemma (Eq. C3)` via quantum no-signaling (`partialTraceLeft`) and 3-special soundness, `Theorem 3` over all finite-dimensional quantum strategies via Naimark dilation, tightness `ω* ≥ 2 / 3`, and `Theorem 1` (plus the `Q ≥ 10^{12} n! 2^{4n}` corollary). |
| `Papers/arxiv_2112_01386/LossTolerance.lean` | `Proposition 4` (additive KL-divergence Chernoff bounds), adaptive loss-tolerance Bellman recursion and `Equations (D2)–(D3)` (`Appendix D`), `Theorem 2` (concrete 100-bit security parameter instantiation at `n = 1704, k = 769, w = 216, R = 340, F = 22, Q ≥ 2^{23209} - 1, p_loss ≤ 1 / 1000`), and unconditional non-degenerate Yes/No instance witnesses. |

## Paper-to-Lean Declaration Map

All declarations live in `namespace Papers.arxiv_2112_01386`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| `Section 2`: `𝔽_Q` commitment (`main.tex:539-552`) | `fqCommit`, `fqCommit_hiding`, `fqCommit_binding` |
| `Problem 1` (`main.tex:557-563`) | `IsSDSolution`, `IsSDYesInstance`, `IsSDNoInstance` |
| `Figure 1` / `Appendix C`: game `G^{\mathrm{rel}}_{\mathrm{Stern}}` (`main.tex:578-598`, `776-791`) | `sternRelAccepts`, `sternRelGame`, `honestAlice`, `honestBob`, `exists_stern_embeddings` |
| `Theorem 1` (`main.tex:602-606`) | `theorem_one`, `theorem_one_concrete_Q` |
| `Section 4`, `Eq. (1)–(2)` (`main.tex:618-626`) | `timing_constraint_phase1`, `timing_constraint_phase2` |
| `Theorem 2` (`main.tex:663-665`, `688-692`) | `concrete_1704_factorial_bound`, `concrete_single_round_soundness_error`, `concrete_optimalCheatProb_le`, `concrete_completenessError_le`, `theorem_two` |
| `Proposition 1` (`main.tex:752-759`) | `stern_three_special_soundness` |
| `Section 3`: completeness & zero-knowledge (`main.tex:602-606`, `720-749`) | `sternRelGame_honest_winProb`, `perfect_zero_knowledge_adaptive`, `perfect_zero_knowledge_one_round`, `perfect_zero_knowledge_sequential` |
| `Theorem 3` (`main.tex:793`, `800-802`) | `theorem_GRS`, `two_thirds_le_sternRelGame_quantumValue` |
| `Appendix C`: winning-set bounds (`main.tex:815-816`) | `card_winningBobSet_c1_le`, `card_winningBobSet_c2_le`, `card_winningBobSet_c3_le`, `card_winningBobSet_c1_mul_c2_le` |
| `Appendix C`, `Eq. (C3)` (`main.tex:858-875`) | `sum_unnormBobState`, `lemma_eq_C3` |
| `Proposition 2` (`main.tex:882-890`, `1019-1039`) | `proposition_hard_missing_third_counterexample`, `proposition_hard_missing_ge_two_thirds_counterexample`, `proposition_hard`, `proposition_hard_max` |
| `Lemma 2` (`main.tex:895-934`) | `trigoIneq_literal_counterexample`, `trigo_ineq_complex`, `trigo_ineq`, `trigo_ineq_min_attained` |
| `Proposition 3` (`main.tex:938-1008`) | `proposition_S_eq_one`, `proposition_S_eq_one_matrix` |
| `Lemma 3` (`main.tex:1012-1015`) | `lemma_from_CL17_scaled`, `lemma_from_CL17` |
| `Appendix D`: loss-tolerance recursion (`main.tex:1044-1051`) | `optimalCheatProb`, `optimalCheatProb_succ_succ`, `optimalCheatProb_eq_binomial_sum` |
| `Proposition 4` (`main.tex:1052-1057`) | `additive_chernoff_upper`, `additive_chernoff_lower`, `binomial_upper_tail_le_of_le` |
| `Appendix D`, `Eq. (D2)–(D3)` (`main.tex:1059-1067`) | `optimalCheatProb_le_eq_D2`, `completenessError`, `completenessError_le_eq_D3` |
| Non-vacuity witnesses (`SD(3, 1, 2)` over `𝔽₅₃` and `𝔽_{1990657}`) | `witness_yes_instance_nonvacuous`, `witness_no_instance_nonvacuous` |

## Upstream Carrier Reuse

The formalization builds directly on canonical upstream carriers rather than redefining them:

- **Two-prover entangled games & Naimark dilation**: `Cslib.PCP.TwoProverGame`, `Cslib.PCP.QuantumStrategy`, `TwoProverGame.quantumValue`, `quantumValue_le`, `quantumWinProb_dilate`, `isProjective_alice_dilate`, `isProjective_bob_dilate` (`CslibFrontier.Computability.PCP.TwoProverGame.{Quantum,Naimark}`).
- **Quantum states, partial trace, & PSD trace inequalities**: `Cslib.Quantum.IsDensityMatrix`, `pureState`, `partialTraceLeft`, `partialTraceRight`, `posSemidef_partialTraceLeft`, `partialTraceLeft_kronecker_one_mul`, `trace_kronecker_one_mul`, `Matrix.PosSemidef.trace_mul_nonneg`, `CFC.sqrt` (`CslibFrontier.Foundations.Quantum.DensityMatrix.*`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`, `Mathlib.Analysis.Matrix.Order`).
- **Coding theory & Hamming weight**: `Cslib.Code.syndrome` (`CslibFrontier.Foundations.Data.Code.ParityCheck`), `hammingNorm` (`Mathlib.InformationTheory.Hamming`), `Equiv.hammingNorm_comp` (`TauCeti.InformationTheory.Hamming`).
- **Probability & concentration**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.pi`, `Cslib.sum_choose_mul_pow_mul_exp` (`Cslib.Probability.PMF`, `CslibFrontier.Probability.{Uniform,Product}`, `CslibFrontier.Foundations.Combinatorics.BinomialTail`), `ProbabilityTheory.iIndepFun.mgf_sum`, `ProbabilityTheory.measure_ge_le_exp_mul_mgf` (`Mathlib.Probability.Moments.Basic`).

## Formalization Notes

Two minor typographical omissions in intermediate statements of `arXiv:2112.01386` are recorded with compiling counterexamples under standard Lean axioms and repaired cleanly without affecting any downstream theorem (`Theorem 1`, `Theorem 2`, or `Theorem 3`):

1. **`Lemma 2` (`main.tex:897`)**: The displayed inequality prints `c_1^2 + c_1^2 - 1` on the right-hand side instead of `c_1^2 + c_2^2 - 1`; the paper's own proof (`main.tex:928, 933`) and application in `Proposition 3` (`main.tex:982`) establish and use `c_1^2 + c_2^2 - 1`. At `α₁ = 0, α₂ = π / 3, y = 0`, the literal right-hand side evaluates to `1` while the left-hand side is `1 / 4` (`Papers.arxiv_2112_01386.trigoIneq_literal_counterexample`). We prove the intended sharp inequality in both complex (`trigo_ineq_complex`, needed over complex Hilbert spaces) and real (`trigo_ineq`, with minimum attainment `trigo_ineq_min_attained`) forms.
2. **`Proposition 2` (`main.tex:884, 889`)**:
   - Line `884` writes `V = ∑_{i=1}^3 \mathrm{tr}(P_i \sigma)` without the `1 / 3` averaging factor used in `main.tex:821` and `Proposition 3` (`main.tex:939`). Without the `1 / 3` factor, taking `P₁ = P₂ = P₃ = 1` on `ℂ¹` yields `V = 3` and `E = 1 < 9 (3 - 2 / 3)^4 / 2` (`Papers.arxiv_2112_01386.proposition_hard_missing_third_counterexample`).
   - Line `889` omits the hypothesis `V ≥ 2 / 3` (which is present in `Proposition 3`, `main.tex:939`). Without `V ≥ 2 / 3`, taking `P₁ = P₂ = P₃ = 0` on `ℂ¹` (with `S₁ = S₂ = S₃ = 1`) yields `V = 0` and `E = 0 < 9 (0 - 2 / 3)^4 / 2 = 8 / 9` (`Papers.arxiv_2112_01386.proposition_hard_missing_ge_two_thirds_counterexample`).
   - We prove both the guarded bound with `V = (1 / 3) ∑ᵢ tr(Pᵢ σ) ≥ 2 / 3` (`Papers.arxiv_2112_01386.proposition_hard`) and the unguarded positive-part bound using `max (V - 2 / 3) 0` (`Papers.arxiv_2112_01386.proposition_hard_max`). The positive-part form directly supports the Jensen step in `Theorem 3` (`main.tex:850-852`, where individual conditional values `V^{B, Y}` may fall below `2 / 3` and the convex function is `x ↦ (max (x - 2 / 3) 0)^4`, printed in `main.tex:852` as `x ↦ x^4 - 2 / 3`).
