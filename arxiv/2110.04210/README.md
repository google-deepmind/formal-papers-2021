# On the Universality and Membership Problems for Quantum Gates (`arXiv:2110.04210`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, and remarks of *On the
universality and membership problems for quantum gates* by Lorenzo Mattioli and Adam Sawicki,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing *On the universality and
membership problems for quantum gates* by Lorenzo Mattioli and Adam Sawicki (`arXiv:2110.04210`,
DOI: `https://doi.org/10.1063/5.0106615`, *Journal of Mathematical Physics*, 2023; compiled source
`Paper.tex`, lines 1–1816). Each discrepancy is accompanied by a
counterexample proved under standard Lean axioms in `Papers/arxiv_2110_04210/Errata.lean` together
with the corresponding amended theorem.

---

### 1. Centralizer Diagram Inclusion in the Second Gate Membership Theorem

- **Source location**: Section 3.3, Equation (``, right diagram, `Paper.tex`
  lines 919–923) and Theorem (``, `Paper.tex` lines 1003–1020).
- **Printed statement**: For $S_1 = \exp(\mathcal{X}_1)$, $T = \exp(\mathcal{Y})$,
  $S_2 = S_1 \cup T$, and $\mathcal{X}_2 = \mathcal{X}_1 \cup \mathcal{Y}$, the diagram in the
  hypothesis of `` requires simultaneously
  $$C_{\mathfrak{gl}(\mathfrak{k})}(\mathrm{Ad}_{S_1})
    = C_{\mathfrak{gl}(\mathfrak{k})}(\mathrm{Ad}_{S_2}), \qquad
    C_{\mathfrak{gl}(\mathfrak{k})}(\mathrm{Ad}_{S_2})
    = C_{\mathfrak{gl}(\mathfrak{k})}(\mathrm{ad}_{\mathcal{X}_2}), \qquad
    C_{\mathfrak{gl}(\mathfrak{k})}(\mathrm{ad}_{\mathcal{X}_2})
    \subsetneq C_{\mathfrak{gl}(\mathfrak{k})}(\mathrm{ad}_{\mathcal{X}_1}).$$
- **Formalization note**: Because $\mathrm{Ad}_{\exp(X)} = e^{\mathrm{ad}_X}$ for every
  $X \in \mathcal{X}_1$, every endomorphism commuting with $\mathrm{ad}_{\mathcal{X}_1}$ also
  commutes with $\mathrm{Ad}_{\exp(\mathcal{X}_1)} = \mathrm{Ad}_{S_1}$, so the inclusion
  $C_{\mathfrak{gl}(\mathfrak{k})}(\mathrm{ad}_{\mathcal{X}_1}) \subseteq C_{\mathfrak{gl}(\mathfrak{k})}(\mathrm{Ad}_{S_1})$
  holds unconditionally on every finite-dimensional smooth real Lie group. Combining this inclusion
  with $C(\mathrm{Ad}_{S_1}) = C(\mathrm{Ad}_{S_2}) = C(\mathrm{ad}_{\mathcal{X}_2})$ yields
  $C(\mathrm{ad}_{\mathcal{X}_1}) \subseteq C(\mathrm{ad}_{\mathcal{X}_2})$, making the three
  printed diagram relations jointly unsatisfiable (even on $\mathrm{SU}(d)$ with $d \ge 3$ and
  $\mathfrak{g}_1, \mathfrak{g}_2$ simple). Meanwhile, the proof in `Paper.tex` lines 1021–1076
  never uses $C(\mathrm{Ad}_{S_1}) = C(\mathrm{Ad}_{S_2})$: from
  $C(\mathrm{Ad}_{S_2}) = C(\mathrm{ad}_{\mathcal{X}_2})$,
  $C(\mathrm{ad}_{\mathcal{X}_2}) \subsetneq C(\mathrm{ad}_{\mathcal{X}_1})$, and non-commutation
  of $H_1 \cap \mathcal{B}_K$ with $\mathcal{X}_1$, it establishes the strict subgroup chain
  $H_1 \subseteq G_1 \subsetneq G_2 = H_2$ and hence $H_1 \neq H_2$.
- **Counterexample and formalization**:
  - Unconditional inclusion & joint inconsistency proofs:
    `Papers.arxiv_2110_04210.adCommutant_le_adGroupCentralizer_image_lieExp`,
    `Papers.arxiv_2110_04210.erratum_membership_group2_hypotheses_inconsistent`, and
    `Papers.arxiv_2110_04210.erratum_membership_group2_su_inconsistent`
    (`Papers/arxiv_2110_04210/Errata.lean`).
  - Repaired non-vacuous theorem:
    `Papers.arxiv_2110_04210.membership_problem_group2`
    (`Papers/arxiv_2110_04210/SubgroupAndMembership.lean`).
  - Concrete $\mathrm{SU}(3)$ witness:
    `Papers.arxiv_2110_04210.su_fin_three_membership_group2_witness`
    (`Papers/arxiv_2110_04210/SubgroupWitnesses.lean`).

---

### 2. Finite-Dimensionality in the Bilinear Orthogonal Complement Lemmas

- **Source location**: Appendix 5.1, Lemma (``, `Paper.tex` lines 1263–1276) and
  Lemma (``, `Paper.tex` lines 1277–1289).
- **Printed statement**: Both lemmas state "Let $V$ be a real vector space" without assuming that
  $V$ is finite-dimensional, asserting $(\bar{V} \cap W^\perp)^\perp = V^\perp + W$ when
  $V = V^\perp \oplus \bar{V}$, and $V = W \oplus W^\perp \iff V^\perp \cap W = \{0\}$ for a
  semidefinite symmetric bilinear form.
- **Formalization note**: On the infinite-dimensional real Hilbert space
  $V = \ell^2(\mathbb{N}, \mathbb{R})$ equipped with its standard symmetric positive-definite inner
  product ($V^\perp = \{0\}$, $\bar{V} = V$) and the dense proper subspace $W$ of finitely supported
  sequences, one has $W^\perp = \{0\}$ and $V^\perp \cap W = \{0\}$, yet
  $(\bar{V} \cap W^\perp)^\perp = V \neq W = V^\perp + W$ and $W \oplus W^\perp = W \neq V$. Both
  identities hold once $V$ is finite-dimensional over $\mathbb{R}$ (which is satisfied in all
  Lie-algebra applications in the paper).
- **Counterexample and formalization**:
  - Infinite-dimensional counterexamples on $\ell^2(\mathbb{N}, \mathbb{R})$:
    `Papers.arxiv_2110_04210.erratum_doubleperp_infinite_dim` and
    `Papers.arxiv_2110_04210.erratum_semidefinite_infinite_dim`
    (`Papers/arxiv_2110_04210/Errata.lean`).
  - Repaired finite-dimensional lemmas:
    `Papers.arxiv_2110_04210.orthogonal_inf_orthogonal_of_isCompl` and
    `Papers.arxiv_2110_04210.isCompl_orthogonal_iff_inf_orthogonal_top_eq_bot`
    (`Papers/arxiv_2110_04210/LieAlgebraProblems.lean`).

---

### 3. Typographical Sign in the Principal Logarithm Eigenvalue Interval

- **Source location**: Appendix 5.3 (``), Definition (`Paper.tex` lines 1572–1578).
- **Printed statement**: "The *principal logarithm* of $A$ is the unique logarithm of $A$ with
  eigenvalues in $\pi < \mathrm{Im}(z) \le \pi$."
- **Formalization note**: The printed inequalities $\pi < \mathrm{Im}(z) \le \pi$ define the empty
  set, so no matrix $X \in M_d(\mathbb{C})$ ($d \ge 1$) with $e^X = \mathbb{1}$ can have spectrum in
  $\{z \in \mathbb{C} \mid \pi < \mathrm{Im}(z) \le \pi\}$. As confirmed by the proof immediately
  following (`Paper.tex` lines 1614–1623, where eigenvalues $e^{i\theta_j}$ with $\mathrm{Re} \ge 0$
  have $|\theta_j| \le \pi / 2 \subseteq (-\pi, \pi]$), the intended half-open branch strip is
  $-\pi < \mathrm{Im}(z) \le \pi$.
- **Counterexample and formalization**:
  - Disproof of the printed empty-strip condition for nonempty dimension:
    `Papers.arxiv_2110_04210.erratum_principal_log_interval_typo` and
    `Papers.arxiv_2110_04210.erratum_principal_log_interval_typo_fin_two`
    (`Papers/arxiv_2110_04210/Errata.lean`).
  - Repaired characterization, existence, and uniqueness on $(-\pi, \pi]$:
    `Papers.arxiv_2110_04210.isPrincipalLog_iff` and
    `Papers.arxiv_2110_04210.existsUnique_mem_u_isPrincipalLog`
    (`Papers/arxiv_2110_04210/LogarithmAppendix.lean`).

## Source & Attribution

- **Title**: *On the universality and membership problems for quantum gates*
- **Author(s)**: Lorenzo Mattioli, Adam Sawicki
- **Copyright**: Copyright © 2023 Lorenzo Mattioli, Adam Sawicki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04210 (`arXiv:2110.04210v2`); DOI:
  https://doi.org/10.1063/5.0106615; *Journal of Mathematical Physics* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every compiled mathematical definition, lemma, theorem, and structural remark in
`Paper.tex` (up to `\end{document}` at line 1816) is formalized
inside `namespace Papers.arxiv_2110_04210` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or conditional hypotheses:

1. **Section 2 — Lie Algebra Universality and Membership (`LieAlgebraProblems.lean`,
   `LieAlgebraProjector.lean`)**:
   - Equivalence of minimal-subalgebra and iterative-bracket generation (`genSubspace_recurrence`,
     `generatedSubalgebra_characterizations`, `exists_genSubspace_eq_lieSpan`, `map_lieSpan`),
     centralizer identities (`centralizer_lieSpan`, `adCommutant_lieSpan`), and the Killing
     centralizer projector $P_{\mathcal{X}}$ (`centralizerProj_spec`, `centralizerProj_lieSpan`,
     `subgenerators_lieSpan`).
   - Necessary and sufficient adjoint-commutant and projector-rank criteria for universality
     (`universality_problem_algebra`) and membership (`membership_problem_algebra`,
     `membership_problem_algebra_right`) on compact real Lie algebras, plus sharpness and joint
     witnesses on $\mathfrak{u}(2)$ (`u_fin_two_universality_and_membership_witness`).
2. **Section 3.0 & 3.1 — Quantum Gate Foundations and Group Universality (`GateDefs.lean`,
   `GroupUniversality.lean`)**:
   - Gate words $S^n$ and $\langle S \rangle$, equality of $\mathrm{Ad}$-centralizers across word
     generation and topological closure (`adGroupCentralizer_wordClosure`,
     `adGroupCentralizer_closure`), and Cartan embedded Lie-subgroup structure on
     $H = \overline{\langle S \rangle}$ (`isEmbeddedLieSubgroup_gateClosure`).
   - Frobenius center balls $\mathcal{B}_K(c)$ and $\mathcal{B}_K$, finite-subgroup center-ball
     abelianness (`commute_inter_centerBall_of_finite`), the traceless skew-Hermitian projections
     $x(g), y(g) \in \mathfrak{su}(d)$, the auxiliary abelian subalgebra $\mathfrak{a}(H)$
     (`auxLieSubalgebra`), $\mathrm{Ad}_H$-invariant subspace bracket invariance
     (`lie_mem_of_adGroupCentralizer_eq_adCommutant`), and commutation of $H \cap \mathcal{B}_K$
     with $\mathfrak{g}$ when $H$ is finite (`groupAlgebraCommute_inter_suCenterBall_of_finite`).
   - The qudit gate universality theorem (`universality_problem_group`,
     `universality_problem_group_matrix` for $d \ge 2$), finite word-length reformulation
     (`inter_suCenterBall_not_subset_center_iff_exists_wordSet`), non-extension to $\mathrm{U}(2)$
     (`not_universality_criterion_unitaryGroup_fin_two`), and a concrete two-gate universal gate-set
     witness in $\mathrm{SU}(2)$ (`su_fin_two_universal_gate_set_witness`).
3. **Section 3.2 & 3.3 — Subgroup Universality and Gate Membership (`SubgroupAndMembership.lean`,
   `SubgroupWitnesses.lean`)**:
   - Connected Lie subalgebra–subgroup correspondence $G = \langle \exp(\mathfrak{g}) \rangle$
     (`connectedLieSubgroup_eq_closure_lieExp`), centralizer correspondence
     $C(\mathrm{ad}_{\mathfrak{g}}) = C(\mathrm{Ad}_G)$
     (`adCommutant_eq_adGroupCentralizer_integralLeaf`), and Mostow's closedness theorem for
     semisimple subalgebras of compact Lie groups (`isClosed_integralLeafSubgroup_of_isSemisimple`).
   - The subgroup universality theorem (`subgroup_universality_problem`) for simple subalgebras
     $\mathfrak{g} \le \mathfrak{su}(d)$ and its center-inclusion and word-length equivalences.
   - The gate membership necessary condition (`adGroupCentralizer_eq_of_gateClosure_eq`), first
     sufficient criterion (`membership_problem_group`), repaired second sufficient criterion
     establishing $H_1 \le G_1 < G_2 = H_2$ (`membership_problem_group2`), and concrete
     $\mathrm{SU}(3)$ witnesses via the block-embedded simple subalgebra
     $\mathfrak{su}(2) \hookrightarrow \mathfrak{su}(3)$
     (`su_fin_three_subgroup_universality_witness`, `su_fin_three_membership_group_witness`,
     `su_fin_three_membership_group2_witness`).
4. **Appendices 5.1–5.3 — Lie Algebra/Group Prerequisites and Special Unitary Logarithm
   (`LieAlgebraProblems.lean`, `LogarithmAppendix.lean`, `LogarithmCriteria.lean`)**:
   - Reductive decomposition (`reductive_decomposition`), Bourbaki's three-way characterization of
     compact real Lie algebras including compact Lie group realization
     (`compact_algebra_three_way_equiv`), hereditary compactness (`isCompact_subalgebra`),
     finite-component Lie-group $\mathrm{Ad}$-invariant definite forms
     (`compact_group_lieAlgebra_iff`), semidefinite orthogonal splittings
     (`compact_centralizer_decomposition`), exponential centralizers
     (`adCommutant_eq_endCentralizer_exp`), and Curtis–Reiner Frobenius-norm commutator bounds
     (`unitary_frobenius_commutator_le`,
     `subgroup_commutator_eq_one_of_commutator_commutator_eq_one_of_mem_centerBall`).
   - Principal unitary matrix logarithm existence and uniqueness (`existsUnique_mem_u_isPrincipalLog`),
     Jensen–$\arccos$ trace bounds (`norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog`,
     `norm_trace_log_div_two_pi_I_lt_arccos`), the $d \ge \lceil 40 / r^2 \rceil$ threshold and
     $\log(U) \in \mathfrak{su}(d)$ theorem (`log_mem_su_of_frobenius_norm_lt`), threshold tightness
     (`specialUnitaryGroup_log_threshold_tightness`), and concrete refutation of
     $\log(U) \in \mathfrak{su}(d)$ on $\mathcal{B}_{\mathrm{SU}(80)}$
     (`centerBall_log_notMem_su_fin_80`).

Statement discrepancies encountered in the compiled LaTeX source (along with counterexamples on
$\mathrm{SU}(d)$, $\ell^2(\mathbb{N}, \mathbb{R})$, and $M_d(\mathbb{C})$) are documented in
`## Formalization Notes` and formalized in `Papers/arxiv_2110_04210/Errata.lean`.

## Module Overview

| Module | File | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2110_04210` | `Papers/arxiv_2110_04210.lean` | Top-level umbrella re-exporting all paper modules |
| `Papers.arxiv_2110_04210.LieAlgebraProblems` | `Papers/arxiv_2110_04210/LieAlgebraProblems.lean` | Section 2 generation/centralizers and Appendices 5.1–5.2 |
| `Papers.arxiv_2110_04210.LieAlgebraProjector` | `Papers/arxiv_2110_04210/LieAlgebraProjector.lean` | Centralizer projector $P_{\mathcal{X}}$, algebraic universality/membership criteria, $\mathfrak{u}(2)$ witnesses |
| `Papers.arxiv_2110_04210.GateDefs` | `Papers/arxiv_2110_04210/GateDefs.lean` | Section 3.0 gate words, centralizers, center balls, $\mathfrak{a}(H)$, and finite-$H$ commutation |
| `Papers.arxiv_2110_04210.GroupUniversality` | `Papers/arxiv_2110_04210/GroupUniversality.lean` | Section 3.1 qudit universality theorem, remarks, and $\mathrm{SU}(2)$ gate-set witness |
| `Papers.arxiv_2110_04210.SubgroupAndMembership` | `Papers/arxiv_2110_04210/SubgroupAndMembership.lean` | Sections 3.2–3.3 subgroup universality and gate membership |
| `Papers.arxiv_2110_04210.SubgroupWitnesses` | `Papers/arxiv_2110_04210/SubgroupWitnesses.lean` | Intended-domain non-vacuity witnesses on $\mathrm{SU}(3)$ |
| `Papers.arxiv_2110_04210.LogarithmAppendix` | `Papers/arxiv_2110_04210/LogarithmAppendix.lean` | Appendix 5.3 principal unitary logarithm existence, uniqueness, and unit-ball identification |
| `Papers.arxiv_2110_04210.LogarithmCriteria` | `Papers/arxiv_2110_04210/LogarithmCriteria.lean` | Appendix 5.3 trace bounds, $\log(U) \in \mathfrak{su}(d)$ criterion, tightness, and $\mathrm{SU}(80)$ witness |
| `Papers.arxiv_2110_04210.Errata` | `Papers/arxiv_2110_04210/Errata.lean` | Counterexamples for the three statement discrepancies in `## Formalization Notes` |
