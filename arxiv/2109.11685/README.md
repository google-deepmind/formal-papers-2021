# Formalization of `arXiv:2109.11685`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *From data to reduced-order models via generalized balanced truncation*
by Azka Muji Burohman, Bart Besselink, Jacquelien M. A. Scherpen, and M. Kanat Camlibel
(`arXiv:2109.11685`).

## Formalization Notes

Source: Azka Muji Burohman, Bart Besselink, Jacquelien M. A. Scherpen, and M. Kanat Camlibel,
*From data to reduced-order models via generalized balanced truncation*, `arXiv:2109.11685`
(`root.tex`).

### 1. Literal "Only If" Direction of Proposition 3 (`prop:upper_boundG0`, `root.tex:1126-1136`)

- **Compiled claim (`root.tex:1126-1136`, Appendix F `root.tex:1991-2041`)**:
  Proposition 3 asserts that for a given reduced-order model
  $(\hat{A}_0, \hat{B}_0, \hat{C}_0, \hat{D}_0) \in \hat{\mathbf{\Sigma}}$, the uniform bound
  $\|\hat{\Sigma}_0 - \Sigma\|_{\mathcal{H}_\infty} < \gamma_0$ holds for all
  $\Sigma \in \mathbf{\Sigma}$ **if and only if** there exist $K = K^\top > 0$ and $\delta > 0$
  such that the linear matrix inequality (21) (`e:LMI_0`) holds.
- **Note**:
  The "if" (sufficiency) direction is true and formally proved in
  `Papers.arxiv_2109_11685.aPosteriori_hInftyDist_lt_of_lmi`. However, the literal "only if"
  (necessity) direction is false even under all standing assumptions of the paper (Assumption 1,
  the generalized Slater condition, full row rank of $[X_-; U_-]$, data informativity for
  generalized Lyapunov balancing with strictly decreasing generalized Hankel singular values
  $\sigma_1 > \sigma_2 > 0$, $r < n$, $\Sigma_{\mathrm{true}} \in \mathbf{\Sigma}$, and
  $\hat{\Sigma}_0 \in \hat{\mathbf{\Sigma}}$).
- **Root cause**:
  In Appendix F (`root.tex:1993-2002`), the Bounded Real Lemma is applied system-by-system
  ($\forall \Sigma \in \mathbf{\Sigma},\ \exists K_\Sigma > 0$) and then treated as the
  existence of a **single parameter-independent** storage matrix $K = K^\top > 0$ valid
  simultaneously for all $\Sigma \in \mathbf{\Sigma}$ ($\exists K > 0,\ \forall \Sigma$).
  Moreover, feasibility of the real symmetric LMI (21) with $K > 0$ and $\delta > 0$ implies
  the complexified Bounded Real inequality for every **complex** system satisfying the
  complexified data QMI $J_{\mathbb{C}}^* N J_{\mathbb{C}} \ge 0$, forcing the same
  $\mathcal{H}_\infty$ bound $\gamma_0$ on complex perturbations as well.
- **Counterexample & non-vacuity (proved under standard Lean axioms)**:
  In `Papers/arxiv_2109_11685/Counterexample.lean` (dimensions $n = 2, r = 1, m = 1, p = 1,
  L = 3$ and $\gamma_0 = 2$), `Papers.arxiv_2109_11685.counterexample_nonvacuity` verifies
  that all standing assumptions hold jointly for `(ceData, ceNoise, ceTrueSys, ceSys0, ceP, ceQ,
  ceT, ceSigma)`, while `Papers.arxiv_2109_11685.counterexample_prop3_only_if_false` proves
  that every real explaining system satisfies $\|\hat{\Sigma}_0 - \Sigma\|_{\mathcal{H}_\infty} < 2$
  (uniformly bounded by $1.96$, i.e., $196 / 100$), yet no $K = K^\top > 0$ and $\delta > 0$ satisfy LMI (21) at
  $\gamma_0 = 2$ (witnessed by a complex system in the complexified QMI whose difference transfer
  function at $z = i$ has norm $5/2 > 2$).
- **Adjusted formulation (proved in `Papers/arxiv_2109_11685/ErrorBounds.lean`)**:
  `Papers.arxiv_2109_11685.aPosterioriLMI_iff_forall_boundedReal_posDef` establishes the exact
  equivalence actually proved in Appendix F: for a fixed $K = K^\top > 0$ and $\gamma_0 > 0$,
  there exists $\delta > 0$ satisfying LMI (21) if and only if the strict Bounded Real
  inequality (20) holds for every $\Sigma \in \mathbf{\Sigma}$ with that common storage matrix
  $K$.

### 2. Literal "Only If" Direction of Theorem 3 (`thm:maxG1G2`, `root.tex:1017-1028`)

- **Compiled claim (`root.tex:1017-1028`, Appendix E `root.tex:1830-1971`)**:
  Theorem 3 asserts that $\|\hat{\Sigma} - \Sigma\|_{\mathcal{H}_\infty} < \gamma$ holds for all
  $\Sigma \in \mathbf{\Sigma}$ and $\hat{\Sigma} \in \hat{\mathbf{\Sigma}}$ **if and only if**
  there exist $K = K^\top > 0$, $\delta > 0$, $\eta > 0$, and $\mu \in \mathbb{R}$ such that
  LMI (16) (`e:LMIs`) holds.
- **Note**:
  The "if" (sufficiency) direction is true and formally proved in
  `Papers.arxiv_2109_11685.aPriori_hInftyDist_lt_of_lmi`. The literal "only if" direction is
  false under all standing assumptions for the same reason: LMI (16) enforces a single common
  storage matrix $K$ (and Finsler multiplier $\mu$ and S-lemma multiplier $\delta$) across all
  pairs $(\Sigma, \hat{\Sigma})$ and persists under complexification of the data QMI.
- **Counterexample & non-vacuity (proved under standard Lean axioms)**:
  On the same concrete instance (`Papers.arxiv_2109_11685.counterexample_nonvacuity`),
  `Papers.arxiv_2109_11685.counterexample_thm3_only_if_false` proves that
  $\|\hat{\Sigma} - \Sigma\|_{\mathcal{H}_\infty} < 2$ holds for all real
  $\Sigma \in \mathbf{\Sigma}$ and $\hat{\Sigma} \in \hat{\mathbf{\Sigma}}$ (uniformly bounded
  by $1.96$), yet no $K = K^\top > 0$, $\delta > 0$, $\eta > 0$, and $\mu \in \mathbb{R}$
  satisfy LMI (16) at $\gamma = 2$.
- **Adjusted formulation & downstream ordering (proved in `Papers/arxiv_2109_11685/ErrorBounds.lean`)**:
  `Papers.arxiv_2109_11685.aPrioriLMI_iff_schur_qmi` and
  `Papers.arxiv_2109_11685.aPrioriLMI_iff_schur_fromBlocks` establish the exact two-step
  Schur-QMI equivalence matching Appendix E (`root.tex:1957-1971`). Moreover, the paper's
  downstream comparison $\gamma_0 \le \gamma$ (`root.tex:1149`) remains true for the optimal
  SDP values of (17) and (22) and is formally proved in
  `Papers.arxiv_2109_11685.aPosteriori_feasible_of_aPriori_feasible` and
  `Papers.arxiv_2109_11685.aPosterioriOptBound_le_aPrioriOptBound`.

## Source & Attribution

- **Title**: *From data to reduced-order models via generalized balanced truncation*
- **Author(s)**: Azka Muji Burohman, Bart Besselink, Jacquelien M. A. Scherpen, M. Kanat Camlibel
- **Copyright**: Copyright © 2021 Azka Muji Burohman, Bart Besselink, Jacquelien M. A. Scherpen, M. Kanat Camlibel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11685 (`arXiv:2109.11685v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2109_11685` and are exported via
  `Papers/arxiv_2109_11685.lean`.
- Every theorem is proved with no `sorry`s under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries of
  `root.tex` (Sections 2–4 and Appendices A–F) are formalized.
- **Discrepancies and repairs (`## Formalization Notes`)**: The sufficiency (`←`) directions of Theorem 3
  (`thm:maxG1G2`) and Proposition 3 (`prop:upper_boundG0`), their sharp common-$K$ / two-step
  Schur-QMI equivalences matching Appendices E and F, and the downstream ordering
  $\gamma_0 \le \gamma$ (`root.tex:1149`) are all proved. The literal "only if" (`→`)
  directions of Theorem 3 and Proposition 3 do not hold as stated over real uncertain systems;
  both are formally disproved under all standing hypotheses (with an explicit non-vacuity
  witness) in `Papers/arxiv_2109_11685/Counterexample.lean` and documented in
  `## Formalization Notes`.
- Section 5 (`sec:example`, numerical cart-with-double-pendulum simulation plots) and Section 6
  (`sec:conclusion`, prose summary) contain no formal theorems to prove.

## Module Structure

- `Papers/arxiv_2109_11685.lean`: top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2109_11685/Defs.lean`: `DiscreteLTI`, transfer functions, $\mathcal{H}_\infty$
  norms and distances, Petrov-Galerkin projections, similarity transformations, generalized
  Gramians, balancing transformations, QMI sets/duals/projections, `DataTrajectory`,
  `NoiseModel`, `explainingSystems`, `reducedSystems`, `IsInformativeForGLB`, and the
  a priori / a posteriori error-bound LMI matrices.
- `Papers/arxiv_2109_11685/BoundedReal.lean`: Schur stability from generalized Gramians
  (Section 2.2, Remark 1), unit-circle transfer-function regularity, and discrete-time Bounded
  Real Lemma sufficiency (complex Hermitian and real difference-system versions).
- `Papers/arxiv_2109_11685/BalancedTruncation.lean`: existence of balancing transformations
  (Section 2.2), unitary defect-operator bound for complex contractions, 1-step balanced
  truncation, and Proposition 1 (`prop:gen_bal`).
- `Papers/arxiv_2109_11685/QMI.lean`: Lemma 1, Proposition 2 (Appendix A), Appendix A
  (Lemmas A.1–A.4, Theorem A.1), and Theorem 1 (`thm:ROM in QMI`).
- `Papers/arxiv_2109_11685/Informativity.lean`: strict matrix S-lemma (Proposition A.1),
  Theorem 2 (`thm:inf_bal`, Appendix D), and Corollary 1 (`cor:red_in_QMI`).
- `Papers/arxiv_2109_11685/ErrorBounds.lean`: Proposition 3 and Theorem 3 sufficiency (`←`),
  sharp common-$K$ and two-step Schur-QMI equivalences (Appendices E and F), true-system
  corollaries, and the SDP optimal-value inequality $\gamma_0 \le \gamma$.
- `Papers/arxiv_2109_11685/Counterexample.lean`: concrete real-vs-complex counterexample
  ($n = 2, r = 1, m = 1, p = 1, L = 3$, $\gamma = \gamma_0 = 2$), full standing-hypothesis
  non-vacuity theorem, and disproofs of the literal "only if" directions of Proposition 3
  and Theorem 3.

## Correspondence with the Paper

| Paper Result (`root.tex`) | Lean Declaration (`Papers.arxiv_2109_11685.*`) |
| --- | --- |
| Section 2.2 / Remark 1 (`root.tex:408, 682`) | `isSchurStable_of_isGenCtrbGramian`, `isSchurStable_of_isGenObsvGramian`, `spectralRadius_lt_one_of_isGenCtrbGramian`, `spectralRadius_lt_one_of_isGenObsvGramian` |
| Section 2.2 Balancing transform (`root.tex:412-429`) | `exists_balancing_transform`, `isBalancedGLB_similarityTransform_of_isBalancingTransform` |
| Proposition 1 (`prop:gen_bal`, `root.tex:458`) | `generalized_balanced_truncation_props` |
| Lemma 1 (`l:bounded_nonempty`, `root.tex:549`) | `qmiSet_bounded_nonemptyInterior_iff`, `NoiseModel.satisfiesAssumption1_iff` |
| Proposition 2 (`l:N nonsingular`, `root.tex:574`, App. A) | `dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank`, `isUnit_det_of_posDef_schur_and_neg_block₂₂`, `explainingSystems_bounded_nonemptyInterior_iff` |
| Lemma A.1 (`l:setN_equiv`, `root.tex:1406`) | `qmiSet_eq_dual`, `qmiSet_eq_upperBound` |
| Lemma A.2 (`l:XX=YY`, `root.tex:1544`) | `transpose_mul_self_eq_iff_exists_orthogonal` |
| Lemma A.3 (`l:Q_full`, `root.tex:1548`) | `exists_posSemidef_extension` |
| Lemma A.4 (`l:ZV`, `root.tex:1570`) | `exists_qmi_lift_left` |
| Theorem A.1 (`thm:Zr_eq`, `root.tex:1529`) | `qmi_twoSided_projection_eq` |
| Theorem 1 (`thm:ROM in QMI`, `root.tex:605`, App. B) | `reducedSystems_eq_qmi`, `true_reduced_mem_reducedSystems` |
| Definition 1 (`def:Lyap_balancing`, `root.tex:670`) | `IsInformativeForGLB` |
| Proposition A.1 (`matSlemma_strict`, `root.tex:1683`) | `strict_matrix_s_lemma_mp`, `strict_matrix_s_lemma_mpr` |
| Theorem 2 (`thm:inf_bal`, `root.tex:743`, App. D) | `isInformativeForGLB_iff_lmi` |
| Corollary 1 (`cor:red_in_QMI`, `root.tex:912`) | `reducedSystemsGLB_eq_qmi` |
| Theorem 3 (`thm:maxG1G2`, `root.tex:1017`, App. E) | `aPriori_hInftyDist_lt_of_lmi`, `aPriori_hInftyDist_true_lt_of_lmi`, `aPrioriLMI_iff_schur_qmi`, `aPrioriLMI_iff_schur_fromBlocks`, `counterexample_thm3_only_if_false` |
| Proposition 3 (`prop:upper_boundG0`, `root.tex:1126`, App. F) | `aPosteriori_hInftyDist_lt_of_lmi`, `aPosteriori_hInftyDist_true_lt_of_lmi`, `aPosterioriLMI_iff_forall_boundedReal_posDef`, `counterexample_prop3_only_if_false` |
| Standing-hypothesis non-vacuity (`Counterexample.lean`) | `counterexample_nonvacuity` |
| SDP ordering $\gamma_0 \le \gamma$ (`root.tex:1149`) | `aPosteriori_feasible_of_aPriori_feasible`, `aPosterioriOptBound_le_aPrioriOptBound` |
