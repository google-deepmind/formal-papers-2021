# Quantum Inspired Adaptive Boosting (`arXiv:2102.00949`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, theorems, remarks, and matrix
convergence analysis (Sections 2–4.1) of Bálint Daróczy, Katalin Friedl, László Kabódi, Attila
Pereszlényi, and Dániel Szabó, *"Quantum Inspired Adaptive Boosting"* (`arXiv:2102.00949`), proved
under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantum Inspired Adaptive Boosting*
- **Author(s)**: Bálint Daróczy, Katalin Friedl, László Kabódi, Attila Pereszlényi, Dániel Szabó
- **Copyright**: Copyright © 2021 Bálint Daróczy, Katalin Friedl, László Kabódi, Attila Pereszlényi, Dániel Szabó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00949 (`arXiv:2102.00949v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical content of Sections 2, 3, and 4.1 of `arXiv:2102.00949`
for binary classifiers over an arbitrary feature space `X : Type*` (specializing directly to
`ℝ^d`):

- **Section 2 (Problem description)**: sample correctness $a_{i,h} = 1 - |h(x_i) - y_i|$, empirical
  accuracy $a_h = \frac{1}{N} \sum_{i=1}^N a_{i,h}$, and negation-closure / negation-pairing
  identities.
- **Section 3.1 (Quantum ensemble classifier)**: explicit five-register Hilbert space
  `(X, Y, H, G, Q)` and unitary circuit operators (`LinearIsometryEquiv`) built on `Cslib.Quantum`
  (`CslibFrontier.Foundations.Quantum.Measurement`), exact final state computation,
  post-selection in the $\{|+\rangle, |-\rangle\}$ basis via repeated-trial rejection sampling,
  Theorem 3.1 (``), deferred-measurement equivalence (`main.tex:305-311`), and
  Remark 3.2 (`main.tex:331-337`).
- **Sections 3.2–3.3 (Classical equivalent and constant-time classifiers)**: Algorithm 1
  (``) with uniform $[0, 1]$ threshold testing via `MeasureTheory.volume`,
  Theorem 3.3 (with a counterexample for $g(1/2) = 0$ and the sharp repair under $g(1/2) > 0$),
  Remark 3.4 showing exact distributional equivalence with the quantum classifier for
  $g(a) = \sin^2(\pi a / 2)$, and Algorithm 2 (``) achieving $O(1)$
  expected time with output probability proportional to $a_\theta$.
- **Section 4.1 (Adaptive Stochastic Boosting)**: Algorithm 3 (``), error and
  accuracy matrices $M$ and $M'$, combinatorial interpretations of $M' M$ and $M M'$, symmetry and
  half-Hamming-distance characterization of $M M'$ under negation pairing, compiling
  counterexamples to the unguarded statement of Theorem 4.1, the sharp spectral-gap convergence
  theorem with explicit exponential rate $O((\Lambda_2 / \Lambda)^t)$, unconditional convergence
  for $\ge 3$ distinct sample correctness profiles, and a complete `iff` combinatorial
  characterization when $M M' \ne 0$.

Sections 4.2–4.3 of `arXiv:2102.00949` describe Python/scikit-learn implementations and empirical
ROC/AUC benchmark tables on the Cleveland and Banknote datasets rather than formal theorems, and
are therefore outside the formal proof scope.

## Module Structure

- `Papers/arxiv_2102_00949.lean` — root entry module re-exporting all submodules.
- `Papers/arxiv_2102_00949/Defs.lean` — binary labels, `correctness`, `accuracy`,
  `IsNegationClosed`, `HasNegationPairing`, and negation-sum identities.
- `Papers/arxiv_2102_00949/RejectionSampling.lean` — repeated-trial rejection sampling over
  `PMF (Option α)`, geometric halting-time distribution `trialCountPMF`, and `expectedTrials`.
- `Papers/arxiv_2102_00949/QuantumClassifier.lean` — five-register unitary circuit, Theorem 3.1,
  deferred-measurement equivalence, Remark 3.2, and joint non-vacuity witness.
- `Papers/arxiv_2102_00949/ClassicalClassifiers.lean` — Algorithm 1, Theorem 3.3 (repaired +
  counterexample), Remark 3.4, Algorithm 2, and joint non-vacuity witness.
- `Papers/arxiv_2102_00949/PowerIteration.lean` — `ℓ₁` normalization, spectral projections
  `eigProj`, exact `iff` convergence and exponential rate `O((Λ₂ / Λ)^t)` for symmetric
  nonnegative power iteration, elementary symmetric Perron–Frobenius for matrices with strictly
  positive squares, and geometric moving-average convergence.
- `Papers/arxiv_2102_00949/AdaptiveBoosting.lean` — Algorithm 3, matrices `errorMatrix` (`M`) and
  `accuracyMatrix` (`M'`), sampling-to-matrix bridge, counterexamples to unguarded Theorem 4.1,
  repaired Theorem 4.1 (spectral gap, `≥ 3` profiles, and exact `iff` characterization), and joint
  non-vacuity witness.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2102_00949`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2 (`main.tex:183-196`) | `correctness`, `accuracy`, `IsNegationClosed`, `HasNegationPairing`, `hasNegationPairing_of_injective` |
| Quantum circuit final state (`main.tex:208-292`) | `sampleLoadU`, `labelLoadV`, `evalClassifierU`, `phaseRotU`, `trainingCircuitU`, `trainingCircuitU_initialSuperposition` |
| Deferred measurement equivalence (`main.tex:305-311`) | `deferredOutputState`, `deferred_measurement_equiv` |
| Theorem 3.1 (``, `main.tex:313-329`) | `thm_quant_output_prob`, `thm_quant_postselect_fail_eq_half`, `thm_quant_postselect_fail_le`, `thm_quant_expected_trials`, `thm_quant_expected_time_isBigO`, `thm_quant_classify_prob`, `thm_quant_nonvacuity` |
| Remark 3.2 (`main.tex:331-337`) | `remark_sin_sq_not_proportional` |
| Algorithm 1 & Theorem 3.3 (``, `main.tex:369-409`) | `uniformUnitAcceptProb_eq`, `classicalSingleStep`, `classicalOutputPMF`, `thm_classical_output_prob`, `thm_classical_expected_trials_le`, `thm_classical_expected_time_isBigO`, `thm_classical_classify_prob`, `thm_classical_counterexample_zero_at_half` |
| Remark 3.4 (`main.tex:411-413`) | `quantumWeightFn`, `remark_classical_eq_quantum_step`, `remark_classical_eq_quantum` |
| Algorithm 2 & formula (``, `main.tex:424-442`) | `constantTimeSingleStep`, `constantTimeOutputPMF`, `constantTime_output_prob`, `constantTime_expected_trials`, `constantTime_eq_classical_id`, `thm_classical_nonvacuity` |
| Algorithm 3 & matrix identities (``, `main.tex:464-528`) | `errorMatrix`, `accuracyMatrix`, `accuracyMulError_apply`, `errorMulAccuracy_apply`, `accuracyMulError_not_always_symm`, `errorMulAccuracy_isHermitian`, `two_mul_errorMulAccuracy_eq_hamming`, `pow_accuracyMulError_eq`, `expected_sampling_accuracy_eq_mulVec`, `sampleWeightIter_eq_l1Normalize_pow`, `learnerWeightIter_eq_l1Normalize_pow`, `finalClassifier` |
| Theorem 4.1 (`main.tex:529-533`) | `thm_boosting_counterexample_oscillating`, `thm_boosting_counterexample_zero_matrix`, `thm_boosting_converges_of_spectral_gap`, `thm_boosting_converges_of_three_profiles`, `thm_boosting_converges_iff`, `thm_boosting_nonvacuity` |

## Formalization Notes

1. **Positivity at $1/2$ in Theorem 3.3 (`main.tex:372-402`, `arXiv:2102.00949`)**:
   Algorithm 1 specifies a monotone increasing function $g : [0, 1] \to [0, 1]$ without explicitly
   requiring $g(1/2) > 0$. If $g(1/2) = 0$ — for instance, the continuous surjective monotone
   function $g(a) = \max(0, 2a - 1)$ on a negation-paired dataset where every classifier has
   accuracy $1/2$ — then $\chi = \sum_\theta g(a_\theta) = 0$ and every round rejects with
   probability $1$ (proved in `thm_classical_counterexample_zero_at_half`). Adding the natural
   condition $g(1/2) > 0$ (which holds for $g(a) = \sin^2(\pi a / 2)$ and $g(a) = a$) yields
   $\chi \ge \frac{W}{2} g(1/2) > 0$, expected trial count $\le 2 / g(1/2)$, and $O(N)$ expected
   running time (`thm_classical_expected_trials_le`, `thm_classical_expected_time_isBigO`).

2. **Spectral-gap and non-degeneracy conditions in Section 4.1 and Theorem 4.1
   (`main.tex:524-533`, `arXiv:2102.00949`)**:
   - In `main.tex:525`, the unnormalized denominator in $(M M')^t \underline{v} / \|\underline{v}\|_1$
     is a minor typographical slip for the $\ell_1$-normalized iterate
     $(M M')^t \underline{v} / \|(M M')^t \underline{v}\|_1$ (matching `main.tex:517-518`).
   - More substantively, the convergence statements in `main.tex:525` and Theorem 4.1
     (`main.tex:529-533`) assume only negation closure of the weak-learner family (and
     $M M' \underline{v} \ne 0$). Because $(M M')_{i,i} = 0$ identically and
     $(M M')_{i,j} = \frac{1}{2} d_H(s_i, s_j)$ under negation pairing, the support graph of
     $M M'$ is a complete multipartite graph on the equivalence classes of samples with identical
     correctness profile $s_i \in \{0, 1\}^W$. When there are exactly $2$ distinct correctness
     profiles of unequal sizes, $M M'$ is a weighted complete bipartite matrix whose dominant
     eigenvalues $+\Lambda$ and $-\Lambda$ have equal magnitude and are both non-orthogonal to
     $\underline{p}^{(1)} = (1/N, \dots, 1/N)$. On the concrete 3-sample, 2-classifier
     negation-paired instance $(y = (0, 0, 1),\ h_1 \equiv 0,\ h_2 \equiv 1)$ — where
     $M M' \underline{p}^{(1)} \ne 0$ and all iterates remain strictly positive —
     `thm_boosting_counterexample_oscillating` proves that `sampleWeightIter` alternates between
     $(1/3, 1/3, 1/3)$ and $(1/4, 1/4, 1/2)$, `learnerWeightIter` alternates between $(2/3, 1/3)$
     and $(1/2, 1/2)$, and `aggrWeightIter` also fails to converge. Similarly, if all samples share
     a single correctness profile, `thm_boosting_counterexample_zero_matrix` shows $M M' = 0$.
   - The sharp repair is proved in three complementary forms:
     1. **Exact spectral criterion** (`tendsto_l1Normalize_pow_iff`,
        `thm_boosting_converges_of_spectral_gap`): for any symmetric nonnegative $A \ge 0$ and
        $v \ge 0$ with $A v \ne 0$, the normalized power iterates converge if and only if the
        $-\Lambda$-eigenspace is orthogonal to $v$ (`eigProj hSym (-Λ) v = 0`), in which case
        `sampleWeightIter`, `learnerWeightIter`, and `aggrWeightIter` all converge and
        `learnerWeightIter` enjoys the explicit exponential rate $O((\Lambda_2 / \Lambda)^t)$.
     2. **Combinatorial sufficiency** (`thm_boosting_converges_of_three_profiles`): whenever at
        least $3$ distinct sample correctness profiles occur, $(M M')^2$ is entrywise strictly
        positive (`sq_errorMulAccuracy_pos_of_three_profiles`), so $-\Lambda$ is not an eigenvalue
        (`abs_eigenvalue_lt_of_sq_pos`) and convergence holds unconditionally at exponential rate.
     3. **Complete `iff` classification** (`thm_boosting_converges_iff`): whenever $M M' \ne 0$,
        `learnerWeightIter` converges if and only if either at least $3$ distinct correctness
        profiles occur or exactly $2$ equal-sized profiles occur.

3. **Negation pairing vs. duplicate learners (`main.tex:190, 342, 524`)**:
   The paper treats $\{h_1, \dots, h_W\}$ as a set of $W$ classifiers closed under negation. In the
   indexed formalization `h : Fin W → X → Bool`, we express this via `HasNegationPairing h` (a
   permutation $\sigma$ with $h_{\sigma(\theta)} = \neg h_\theta$), and prove in
   `hasNegationPairing_of_injective` that whenever the classifiers are distinct
   (`Function.Injective h`), set-wise negation closure `IsNegationClosed h` implies
   `HasNegationPairing h`.

## Upstream Reuse

This formalization directly reuses:
- `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.measure`) for quantum
  computational-basis measurement in Section 3.1.
- `CslibFrontier.Probability.Option` (`Cslib.Probability.tsum_option_eq`) for `Option` probability
  normalization in `RejectionSampling.lean`.
- `Mathlib.Analysis.Matrix.Spectrum` (`Matrix.IsHermitian.eigenvectorBasis`, `eigenvalues`,
  `mulVec_eigenvectorBasis`) for the spectral power-iteration analysis in Section 4.1.
- `Cslib.Probability.PMF` (`Cslib.Probability.PMF.uniformOfFintype`) and
  `Mathlib.MeasureTheory.Measure.Lebesgue.Basic` (`MeasureTheory.volume`, `Real.volume_Icc`) for
  the randomized classical classifiers in Sections 3.2–3.3.
