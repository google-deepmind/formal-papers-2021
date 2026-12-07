# Bilevel Hyperparameter Optimization for Support Vector Classification (`arXiv:2110.01697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical analysis in Qingna Li, Zhen Li, and Alain Zemkoho,
*Bilevel hyperparameter optimization for support vector classification: theoretical analysis and a
solution method* (`arXiv:2110.01697v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record two boundary-case statement discrepancies identified in compiled intermediate
propositions of Qingna Li, Zhen Li, and Alain Zemkoho, *Bilevel hyperparameter optimization for
support vector classification: theoretical analysis and a solution method* (`arXiv:2110.01697v1`,
`Paper03October2021.tex`), together with compiling Lean 4 counterexamples on a genuine
equal-partition 2-fold cross-validation dataset and sharp amended statements. Neither discrepancy
affects the main theorem (Theorem 3, ``), which holds unconditionally at every feasible
point of the MPEC.

---

### 1. Nonempty biactive set $I_{GH_2}$ in Proposition 5(a)–(b) and Proposition 6

- **Compiled source location (`arXiv:2110.01697v1`, `Paper03October2021.tex`)**:
  - Validation index sets $\Psi_1, \Psi_2, \Psi_3$ (``–``, lines 578–580)
    and remark on line 620.
  - Proposition 5 (``, lines 812–834): Part (a) claims
    $I_{G_1} = \Psi_1^+ \cup \Psi_3$, and Part (b) claims $I_{GH_2} = \emptyset$.
  - Proposition 6 (``, lines 840–908): the active-gradient matrix $\Gamma$
    (``–``) contains 14 row blocks, omitting $\nabla G(v)_{I_{GH_2}}$ and
    $\nabla H(v)_{I_{GH_2}}$ based on $I_{GH_2} = \emptyset$.
- **Mathematical explanation**:
  When a validation point $(x_i, y_i)$ lies on the separating hyperplane $H$
  (so $(AB^\top \alpha)_i = y_i \langle w^t, x_i \rangle = 0$), the upper-level LP
  $\min_{0 \le \zeta_i \le 1} -(-y_i \langle w^t, x_i \rangle) \zeta_i$ has zero objective
  coefficient on $\zeta_i$, so every $\zeta_i \in [0, 1]$ — including the upper endpoint
  $\zeta_i = 1$ with $z_i = 0$ — satisfies the complementarity constraints
  $0 \le \zeta_i \perp (AB^\top \alpha + z)_i \ge 0$ and $0 \le z_i \perp 1 - \zeta_i \ge 0$.
  At such a feasible point, the index $i$ belongs to
  $\Psi_1^1 := \{i \in Q_u \mid \zeta_i = 1,\; (AB^\top \alpha + z)_i = 0,\; z_i = 0\} = I_{GH_2}$,
  which is excluded by the strict inequality $\zeta_i < 1$ in $\Psi_1$ and by $z_i > 0$ in
  $\Psi_3$. Consequently, $I_{GH_2} = \Psi_1^1$ need not be empty,
  $I_{G_1} = \Psi_1^+ \cup \Psi_1^1 \cup \Psi_3$, $Q_u = \Psi_1 \cup \Psi_1^1 \cup \Psi_2 \cup \Psi_3$,
  and the 14-block matrix $\Gamma$ omits the two active gradient blocks on $I_{GH_2}$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2110_01697.erratum_prop5_prop6_idxGH2_nonempty`
  ([`Counterexamples.lean`](Papers/arxiv_2110_01697/Counterexamples.lean)) constructs an equal-partition 2-fold
  cross-validation dataset $\Omega = \{((1, 0), +1),\, ((0, 1), -1)\} \subset \mathbb{R}^2 \times \{\pm 1\}$
  (`twoFoldOrthogonalFolds`, $T = 2, m_1 = 1, m_2 = 1, n = 2$) and the feasible MPEC point
  $v = (C = 1,\; \zeta = (1, 0),\; z = (0, 0),\; \alpha = (1, 1),\; \xi = (0, 0))$ with $C = 1 > 0$
  and nonzero primal-optimal fold weights $w^0 = (0, -1)$ and $w^1 = (1, 0)$, proving:
  - `(svcMPEC twoFoldOrthogonalFolds).IsFeasible v`, `0 < varC v`, and
    `IsBilevelFeasible twoFoldOrthogonalFolds 1 w`;
  - `idxGH2 twoFoldOrthogonalFolds v ≠ ∅`;
  - `idxG1 twoFoldOrthogonalFolds v ≠ psi1Pos ... ∪ psi3 ...`;
  - `psi1 ... ∪ psi2 ... ∪ psi3 ... ≠ Set.univ`;
  - `Fintype.card (Gamma14RowIdx twoFoldOrthogonalFolds v) < Fintype.card (ActiveGradIdx twoFoldOrthogonalFolds v)`;
  - while `HasSVCMPECMFCQ twoFoldOrthogonalFolds v` still holds.
- **Formalization**:
  - The exact original statements of Proposition 5(a)–(b) and Proposition 6 hold whenever
    $I_{GH_2} = \emptyset$ (`index_relations_part1_part2_of_idxGH2_empty`,
    `gammaMat14_row_eq_activeGradient`, and `hasSVCMPECMFCQ_iff_gammaMat14_of_idxGH2_empty` in
    [`IndexPartition.lean`](Papers/arxiv_2110_01697/IndexPartition.lean)).
  - Unconditionally for every feasible point, including $\Psi_1^1 = I_{GH_2}$ yields the exact
    index-set identities (`index_relations_unconditional`) and the complete 16-block active-gradient
    matrix $\widetilde{\Gamma}$ (`gammaMat16_row_eq_activeGradient`,
    `hasSVCMPECMFCQ_iff_gammaMat16`), from which Theorem 3 (`svc_hasMPECMFCQ_of_isFeasible` in
    [`MPECMFCQ.lean`](Papers/arxiv_2110_01697/MPECMFCQ.lean)) follows unconditionally via the extended Lemmas 1–2.

---

### 2. Boundary case $C = 0$ in Proposition 3(e), Proposition 5(c)–(d), and Proposition 6

- **Compiled source location (`arXiv:2110.01697v1`, `Paper03October2021.tex`)**:
  - Bilevel and MPEC formulations explicitly allow $C \ge 0$ (``, line 396;
    ``, line 409; ``, line 495; line 504).
  - Support vectors are defined as training points with $\alpha_i > 0$ (line 304).
  - Proposition 3(e) (``, lines 365–387): claims that points indexed by
    $\Lambda_5 = \{i \in Q_l \mid \alpha_i = C,\; (BB^\top \alpha - \mathbf{1} + \xi)_i = 0,\; \xi_i = 1\}$
    are support vectors (using $\alpha_i > 0$ in the proof on line 383).
  - Proposition 5(c)–(d) (``, lines 817–818, 831–832): claims
    $I_{H_3} = \Lambda_2$, $I_{G_3} = \Lambda_3 \cup \Lambda_u$, $I_{GH_3} = \Lambda_1$, and
    $I_{G_4} = \Lambda_u$.
  - Proposition 6 (``, ``, lines 876–883; proof lines 902–907): the
    training-block column-partition labels of $\Gamma_g^5, \Gamma_h^5, \Gamma_i^4, \Gamma_j^4,
    \Gamma_k^4, \Gamma_l^4, \Gamma_m^5, \Gamma_n^5$ and the identity
    $Q_l = \Lambda_1 \cup \Lambda_2 \cup \Lambda_3 \cup \Lambda_u$ inherit Proposition 5(c)–(d).
- **Mathematical explanation**:
  When $C = 0$, the reduced lower-level KKT constraints (``) force $\alpha = 0$, so
  $(BB^\top \alpha - \mathbf{1} + \xi)_i = \xi_i - 1 \ge 0$, which is satisfied by every
  $\xi_i \ge 1$.
  - If $\xi_i = 1$, then $i \in \Lambda_5 \subseteq \Lambda_u$ and $i \in I_{GH_3}$, yet
    $\alpha_i = C = 0$ is not strictly positive (so $x_i$ is not a support vector, $i \notin I_{G_3}$,
    and $i \notin \Lambda_1$ since $\xi_i = 1 \neq 0$).
  - If $\xi_i > 1$, then $(BB^\top \alpha - \mathbf{1} + \xi)_i = \xi_i - 1 > 0$, so
    $i \in I_{H_3}$ and $i \in I_{G_4}$, yet $i \notin \Lambda_2$ (since $\xi_i \neq 0$) and
    $i \notin \Lambda_u$ (since $(BB^\top \alpha - \mathbf{1} + \xi)_i \neq 0$).
  Consequently, at $C = 0$, the row vectors of Parts 3–4 in $\Gamma$ still equal the exact active
  gradients unconditionally, but their $\Lambda_1, \Lambda_2, \Lambda_3, \Lambda_u$ column-partition
  labels in `` (and the partition $Q_l = \Lambda_1 \cup \Lambda_2 \cup \Lambda_3 \cup
  \Lambda_u$ on line 905) do not cover indices with $\xi_i > 1$ and misplace $\xi_i = 1 \in I_{GH_3}$.
  Note that Parts (a), (b), (c), (d), and (f) of Proposition 3, as well as the geometric location
  and correct-classification conclusions of Part (e), remain valid unconditionally for all
  $C \ge 0$ (at $C = 0$, $\Lambda_4$ and $\Lambda_6$ are empty because $\xi_i - 1 = 0$ forces
  $\xi_i = 1$).
- **Compiling Lean counterexample**:
  `Papers.arxiv_2110_01697.erratum_prop3_prop5_at_C_zero`
  ([`Counterexamples.lean`](Papers/arxiv_2110_01697/Counterexamples.lean)) takes the same equal-partition 2-fold dataset
  `twoFoldOrthogonalFolds` with the feasible point
  $v = (C = 0,\; \zeta = (0, 0),\; z = (0, 0),\; \alpha = (0, 0),\; \xi = (1, 2))$ and proves:
  - `(svcMPEC twoFoldOrthogonalFolds).IsFeasible v`, `IsReducedLowerKKT ...`, and
    `varC v = 0`;
  - `(0, 0) ∈ lambda5 ...` yet `¬ IsSupportVector (varAlpha v) (0, 0)`;
  - `idxGH3 ≠ lambda1`, `idxG3 ≠ lambda3 ∪ lambdaU`, `idxH3 ≠ lambda2`, and `idxG4 ≠ lambdaU`;
  - while `HasSVCMPECMFCQ twoFoldOrthogonalFolds v` still holds.
- **Formalization**:
  - Adding the strict hyperparameter hypothesis $C > 0$ restores Proposition 3(e)'s support-vector
    claim (`lower_index_classification_e_supportVector` in [`Reformulation.lean`](Papers/arxiv_2110_01697/Reformulation.lean)),
    the exact statements of Proposition 5(c)–(d) (`index_relations_part3_part4_of_varC_pos` in
    [`IndexPartition.lean`](Papers/arxiv_2110_01697/IndexPartition.lean)), and the $\Lambda_1, \Lambda_2, \Lambda_3,
    \Lambda_u$ training column-block zero-support labels of Proposition 6
    (`gamma_train_blocks_zero_support_of_pos` in [`IndexPartition.lean`](Papers/arxiv_2110_01697/IndexPartition.lean)).
  - Unconditionally for all $C \ge 0$, separating the $C = 0$ boundary sets `lambdaZeroEq` and
    `lambdaZeroPos` yields exact identities (`index_relations_unconditional`) and unconditional
    training column-block zero-support labels (`gamma_train_blocks_zero_support_unconditional` in
    [`IndexPartition.lean`](Papers/arxiv_2110_01697/IndexPartition.lean)), while Parts 3–4 of `gammaMat14`/`gammaMat16`
    equal the active gradients unconditionally; Lemma 3 and Theorem 3
    (`lemma3_yellowSubmat_pli`, `svc_hasMPECMFCQ_of_isFeasible` in [`MPECMFCQ.lean`](Papers/arxiv_2110_01697/MPECMFCQ.lean))
    hold without restricting to $C > 0$.

## Source & Attribution

- **Title**: *Bilevel hyperparameter optimization for support vector classification: theoretical analysis and a solution method*
- **Author(s)**: Qingna Li, Zhen Li, Alain Zemkoho
- **Copyright**: Copyright © 2021 Qingna Li, Zhen Li, Alain Zemkoho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01697 (`arXiv:2110.01697v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, propositions (Propositions 1–6),
lemmas (Lemmas 1–3), and theorems (Theorems 1–3) of Sections 2–4 of `arXiv:2110.01697v1`, together
with the mathematical evaluation quantities of Section 5 (complementarity violation `Vio`,
hyperparameter rescaling $\frac{T}{T-1}\widehat{C}$, and hold-out test error $E_t$), proved under
standard Lean axioms without introducing additional axioms:

- **Lower-level $\ell_1$-loss SVC & bilevel formulation (Section 2)**: $T$-fold cross-validation
  partitions on `EuclideanSpace ℝ (Fin n)`, geometric classification of training and validation
  points (Propositions 1–2), equivalence between the primal $\ell_1$-loss SVC, its slack convex
  quadratic program (bridged to `Optimization.QuadraticProgram`), full KKT conditions, and reduced
  KKT conditions, plus lower-level index-set characterization (Proposition 3).
- **Single-level MPEC & Scholtes global relaxation (Section 3)**: equivalence of the upper-level
  $\ell_0$ misclassification LP with its KKT system, assembly of the compact affine MPEC
  $F(v) = M^\top v$, $0 \le H(v) \perp G(v) \ge 0$ (`Complementarity.MPEC`), validation index-set
  characterization (Proposition 4), Clarke C-stationarity (Definition 1), MPEC-MFCQ
  (Definition 2), local persistence of standard MFCQ (`Optimization.NonlinearProgram.HasMFCQ`) for
  the Scholtes relaxation (Theorem 1), and convergence of relaxed KKT sequences to C-stationary
  points (Theorem 2), instantiated from the general affine-MPEC Scholtes relaxation theory in
  `PaperLib.Optimization.Complementarity.ScholtesRelaxation`.
- **Automatic MPEC-MFCQ (Section 4)**: active complementarity index-set relations (Proposition 5),
  block-matrix representation of active gradients (Proposition 6), positive-linear independence of
  the three active-gradient submatrices (Lemmas 1–3), the main theorem proving MPEC-MFCQ
  unconditionally at every feasible point of the SVC MPEC (Theorem 3), and the resulting combined
  regularity and C-stationarity convergence corollaries for the global relaxation method.
- **Outside scope**: the empirical MATLAB/SNOPT numerical experiments on 12 LIBSVM datasets in
  Section 5 (Tables 1–2 and Figures 9–11) are empirical computations and are not formalized.
- **Boundary-case formalization notes**: two boundary discrepancies in intermediate propositions
  (Proposition 3(e) at $C = 0$, and Propositions 5–6 at $I_{GH_2} \neq \emptyset$ and $C = 0$) are
  documented with compiling Lean counterexamples and adjusted formulations in
  `## Formalization Notes`; Theorem 3 holds unconditionally as stated.

## Module Structure

| Module | Paper sections | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2110_01697/Model.lean`](Papers/arxiv_2110_01697/Model.lean) | §§2.1, 2.2.1, 2.3 | `CrossValidationFolds`, `training_point_pos_classification`, `validation_point_pos_classification`, `isSVCPrimalOpt_iff_exists_isReducedLowerKKT`, `isBilevelFeasible_iff_exists_reducedLowerKKT` |
| [`Papers/arxiv_2110_01697/Reformulation.lean`](Papers/arxiv_2110_01697/Reformulation.lean) | §§2.2.2, 3.1–3.3, 5 | `lower_index_classification`, `isUpperLPOpt_iff_exists_isUpperLPKKT`, `svcMPEC`, `val_index_classification`, `constraintViolation_eq_zero_iff`, `svc_exists_nhds_hasMFCQ_scholtesNLP`, `svc_isCStationary_of_tendsto_isKKTPoint` |
| [`Papers/arxiv_2110_01697/IndexPartition.lean`](Papers/arxiv_2110_01697/IndexPartition.lean) | §§4.1–4.2 | `index_relations_unconditional`, `index_relations_of_regular`, `gammaMat14_row_eq_activeGradient`, `gammaMat16_row_eq_activeGradient`, `hasSVCMPECMFCQ_iff_gamma16_multipliers` |
| [`Papers/arxiv_2110_01697/MPECMFCQ.lean`](Papers/arxiv_2110_01697/MPECMFCQ.lean) | §§4.3–4.4 | `lemma1_blueSubmat_pli`, `lemma2_greenSubmat_pli`, `lemma3_yellowSubmat_pli`, `svc_hasMPECMFCQ_of_isFeasible`, `svc_exists_nhds_hasMFCQ_scholtesNLP_of_isFeasible`, `svc_grm_convergence_cStationary` |
| [`Papers/arxiv_2110_01697/Counterexamples.lean`](Papers/arxiv_2110_01697/Counterexamples.lean) | Witnesses & formalization notes | `exists_regular_intended_domain_witness`, `erratum_prop5_prop6_idxGH2_nonempty`, `erratum_prop3_prop5_at_C_zero` |
| [`Papers/arxiv_2110_01697.lean`](Papers/arxiv_2110_01697/) | Umbrella | Re-exports all five modules above |

Shared reusable infrastructure for positive-linear independence, MPECs, C-stationarity, MPEC-MFCQ,
and Scholtes global relaxation for affine MPECs is housed in
`PaperLib.Optimization.Complementarity.ScholtesRelaxation`, building on
`PaperLib.Optimization.NonlinearProgramming.{KarushKuhnTucker,MFCQ,QuadraticProgram}` and
`PaperLib.Optimization.Complementarity.Basic`.
