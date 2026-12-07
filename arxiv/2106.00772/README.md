# Information Theoretic Measures for Fairness-aware Feature Selection (`arXiv:2106.00772v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Information Theoretic Measures for Fairness-aware Feature Selection*
- **Author(s)**: Sajad Khodadadian, Mohamed Nafea, AmirEmad Ghassami, Negar Kiyavash
- **Source**: https://arxiv.org/abs/2106.00772 (`arXiv:2106.00772v2`)

The following minor formalization clarifications and explicit hypotheses are recorded for completeness:

- **Theorem 2, Part 2 (causal-graph formulation, `Papers.arxiv_2106_00772.discrimCoeff_causal_le_of_children_spouses`)**: The probabilistic statement (`IsDirectlyConnectedPathDiscriminatory.discrimCoeff_le`) directly formalizes the paper's conditional-independence hypothesis $A \perp (Y, X_{K^c}) \mid X_K$. In the causal-graph formulation under `IsFairnessCausalGraph` and `IsFaithfulBayesianNetwork`, conditioning only on the direct children of $A$ can open collider paths $A \to X_i \leftarrow X_j$ from a child $X_i$ to a co-parent (spouse) $X_j$; accordingly, the causal-graph theorem includes the Markov-blanket co-parent guard `hspouse` (requiring that every feature parent of a child of $A$ also lies in $K$), which guarantees $d$-separation of $A$ from $Y \cup X_{K^c}$ given $X_K$.
- **Corollary 3 (causal-graph formulation, `Papers.arxiv_2106_00772.corollary3_marginalDiscrimCoeff_le_of_uniqueChild`)**: Likewise, the probabilistic form (`IsSingleChildOfProt.marginalDiscrimCoeff_le`) assumes $A \perp (Y, X_{\{d\}^c}) \mid X_d$ directly as stated in the paper, while the causal-graph formulation adds the explicit no-spouse guard `hnospouse` (requiring that no feature $X_j$ is a parent of the unique child $X_d$ of $A$) so that conditioning on $X_d$ does not open collider paths $A \to X_d \leftarrow X_j$.
- **Lemma 3 (Young 1985 uniqueness theorem, `Papers.arxiv_2106_00772.existsUnique_shapleyValue_young` and `Papers.arxiv_2106_00772.eq_groundedShapleyValue_of_symmetric_efficient_monotone`)**: Following Young (1985) and standard cooperative game theory convention, the efficiency identity $\sum_{i \in [n]} \phi_i(v) = v([n])$ relies on the standing normalization $v(\emptyset) = 0$ (since in general $\sum_{i \in [n]} \phi_i(v) = v([n]) - v(\emptyset)$). The formalization makes this implicit convention explicit by stating Young's axiomatic uniqueness characterization on the subtype `GroundedGame ι` of grounded cooperative games satisfying `IsGrounded v` ($v(\emptyset) = 0$).

## Source & Attribution

- **Title**: *Information Theoretic Measures for Fairness-aware Feature Selection*
- **Author(s)**: Sajad Khodadadian, Mohamed Nafea, AmirEmad Ghassami, Negar Kiyavash
- **Copyright**: Copyright © 2021 Sajad Khodadadian, Mohamed Nafea, AmirEmad Ghassami, Negar Kiyavash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00772 (`arXiv:2106.00772v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The Lean 4 modules under `Papers/arxiv_2106_00772/` (`MutualInfoCalculus.lean`,
`InformationDecomposition.lean`, `CausalGraph.lean`, `ShapleyValue.lean`,
`AccuracyDiscrimination.lean`, `MarginalEffects.lean`, and `Benchmarks.lean`) formalize the
mathematical definitions, equations, lemmas, propositions, theorems, corollaries, and proofs of
`arXiv:2106.00772v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Mutual information and conditional mutual information calculus**: real-valued mutual information
  $I_P(U; V)$ and conditional mutual information $I_P(U; V \mid W)$, non-negativity, symmetry,
  chain rules, data-processing inequalities, pushforward and measurable-equivalence invariances, and
  zero characterizations via conditional independence.
- **Section 2.1 (Bivariate decomposition of information)**: the marginal-compatible simplex
  $\Delta_P = \{Q \in \Delta : Q_{T, R_1} = P_{T, R_1},\, Q_{T, R_2} = P_{T, R_2}\}$, compactness
  minimum attainment proving existence of an optimizer achieving
  $UI(T; R_1 \setminus R_2) = \min_{Q \in \Delta_P} I_Q(T; R_1 \mid R_2)$ (Equation (2.3)), shared
  information $SI(T; R_1, R_2) = I_P(T; R_1) - UI(T; R_1 \setminus R_2)$, and synergistic
  information $CI(T; R_1, R_2) = I_P(T; R_1 \mid R_2) - UI(T; R_1 \setminus R_2)$, together with
  the bivariate mutual-information decomposition identities (Equations (2.1)–(2.2), Figure 1),
  non-negativity via conditionally independent gluing, symmetry, upper bounds, exact evaluation
  under conditional independence, and monotonicity under measurable coarse-grainings.
- **Causal DAG structure, Pearl d-separation, and Markov/faithfulness bridges**: the causal DAG on
  protected attribute $A$, feature nodes $\{X_i\}_{i \in \iota}$, and label $Y$, Pearl's
  d-separation characterizations for causal parents of $Y$ and children/spouses of $A$, and exact
  equivalences between graphical configuration conditional independence and vanishing (conditional)
  mutual information.
- **Sections 2.2–2.3 & Appendix A (Problem formulation & quantifying accuracy effect)**: indexed
  feature profiles $X^n = (X_i)_{i \in \iota}$, subset projections $X_S, X_{S^c}$, baseline-imputed
  classifier restrictions $\hat{Y}_S$, the accuracy coefficient $v^{\mathrm{Acc}}(X_S) =
  I_P(Y; X_S \mid A, X_{S^c}) = UI(Y; X_S \setminus \{A, X_{S^c}\}) +
  CI(Y; X_S, \{A, X_{S^c}\})$ (Definition 1, Equation (2.5)), non-negativity, subset monotonicity,
  the blocking equivalence, Theorem 1 (characterizing $v^{\mathrm{Acc}}(X_S) = 0$ via causal parents
  of $Y$, d-separation under global Markov and faithfulness, and conditional independence
  $Y \perp X_S \mid X_{S^c}$), and Remark 1.
- **Section 2.4 & Appendices B–D (Quantifying discriminatory effect)**: the discrimination
  coefficient $v^D(X_S) = SI(Y; X_S, A) \cdot I_P(X_S; A) \cdot I_P(X_S; A \mid Y)$ (Definition 2,
  Equation (2.6)), Proposition 1 (monotonicity and non-negativity of $v^D$), Proposition 2
  ($Y$-independence, $A$-independence, and $AY$-independence), Definition 3 (demographic parity and
  equalized odds for a classifier $\hat{Y}$ and its baseline-imputed restrictions), Definition 4
  (path-discriminatory feature subsets), and Theorem 2 (factorized identity for path-discriminatory
  subsets, global maximality for subsets $K$ blocking $A$ from $Y \cup X_{K^c}$, and causal
  children-and-spouses characterization under global Markov and faithfulness).
- **Section 3 & Appendices E–G (Aggregation of effects)**: the Shapley value $\phi_i(v)$ (Definition
  5), Lemma 3 (symmetry, efficiency, strong monotonicity, and Young's 1985 axiomatic uniqueness
  theorem via unanimity games and Harsanyi dividends), the marginal accuracy and discrimination
  coefficients $\phi_i^{\mathrm{Acc}}$ and $\phi_i^D$, the fairness-utility score
  $\mathcal{F}_i(\alpha) = \phi_i^{\mathrm{Acc}} - \alpha \phi_i^D$, Corollary 1 (non-negativity of
  $\phi_i^{\mathrm{Acc}}$ and $\phi_i^D$), Corollary 2 ($\phi_j^{\mathrm{Acc}} \le
  \phi_a^{\mathrm{Acc}}$ when $X_a$ is the single parent of $Y$), and Corollary 3
  ($\phi_j^D \le \phi_d^D$ when $X_d$ is the single child of $A$).
- **Sections 2.3–2.4 & 4.1 (Motivating counterexamples and causal graphical benchmarks)**:
  explicit duplicate-feature ($X_1 = X_2 = Y$) and XOR-synergy ($Y = X_1 \oplus X_2$) benchmarks,
  Section 2.4 candidate-measure counterexamples showing $I(X_S; A)$ and $I(X_S; A \mid Y)$ fail
  independence axioms, the exact 5-feature 10-edge Figure 3 (`synthetic.pdf`) causal DAG with a
  strictly positive faithful Bayesian network witness, and a 2-feature causal chain
  $A \to X_0 \to X_1 \to Y$ jointly instantiating Theorems 1–2 and Corollaries 1–3. The empirical
  neural-network training curves and ProPublica COMPAS dataset evaluations in Section 4 are empirical
  experiments outside the formal scope.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Mutual information calculus | `Papers/arxiv_2106_00772/MutualInfoCalculus.lean` | `mutualInfoRVReal`, `mutualInfoRVReal_prod_right`, `mutualInfoRVReal_comp_right_le`, `condMutualInfoRVReal_prod_right`, `condMutualInfoRVReal_comp_right_le` |
| Section 2.1, Figure 1, Equations (2.1)–(2.3) | `Papers/arxiv_2106_00772/InformationDecomposition.lean` | `marginalCompatSet`, `uniqueInfoRV`, `sharedInfoRV`, `synergisticInfoRV`, `exists_mem_marginalCompatSet_tripleCondMutualInfo_eq_uniqueInfoRV`, `condIndepGluedMeasure`, `sharedInfoRV_comm`, `mutualInfoRVReal_prod_eq_bivariate_decomposition`, `uniqueInfoRV_comp_right_ge`, `sharedInfoRV_comp_left_le` |
| Causal DAG, Pearl d-separation, Markov/faithfulness | `Papers/arxiv_2106_00772/CausalGraph.lean` | `CausalNode`, `featureNodeSet`, `IsFairnessCausalGraph`, `IsFairnessCausalGraph.dSeparated_label_featureNodeSet_prot_compl_iff`, `IsFairnessCausalGraph.dSeparated_prot_compl_iff`, `condMutualInfoRVReal_causalLabel_featureSubset_prot_compl_eq_zero_iff` |
| Sections 2.2–2.4, Definitions 1–4, Theorems 1–2, Propositions 1–2, Remark 1, Appendices A–D | `Papers/arxiv_2106_00772/AccuracyDiscrimination.lean` | `featureAll`, `featureSubset`, `classifierRestrict`, `accCoeff`, `accCoeff_eq_uniqueInfo_add_synergisticInfo`, `theorem1_accCoeff_eq_zero_iff`, `accCoeffWithoutProt`, `discrimCoeff`, `discrimCoeff_mono`, `discrimCoeff_eq_zero_of_indep_or_condIndep`, `SatisfiesDemographicParity`, `SatisfiesEqualizedOdds`, `classifierDiscrimScore`, `classifierAccScore`, `IsPathDiscriminatory`, `IsDirectlyConnectedPathDiscriminatory`, `IsPathDiscriminatory.discrimCoeff_eq`, `IsDirectlyConnectedPathDiscriminatory.discrimCoeff_le`, `discrimCoeff_causal_le_of_children_spouses` |
| Section 3, Definition 5, Lemma 3 (Young 1985) | `Papers/arxiv_2106_00772/ShapleyValue.lean` | `shapleyWeight`, `shapleyValue`, `GroundedGame`, `groundedShapleyValue`, `shapleyValue_compl_sub`, `shapleyValue_le_of_dominant_player`, `IsSymmetricAggregation`, `IsEfficientAggregation`, `IsMonotoneAggregation`, `eq_groundedShapleyValue_of_symmetric_efficient_monotone`, `existsUnique_shapleyValue_young` |
| Section 3, Corollaries 1–3, Appendices E–G | `Papers/arxiv_2106_00772/MarginalEffects.lean` | `marginalAccCoeff`, `marginalDiscrimCoeff`, `fairnessUtilityScore`, `marginalAccCoeff_nonneg`, `marginalDiscrimCoeff_nonneg`, `cumMutualInfoGame`, `marginalAccCoeff_eq_sum_mutualInfo_diff`, `IsSingleParentOfLabel`, `IsSingleParentOfLabel.marginalAccCoeff_le`, `corollary2_marginalAccCoeff_le_of_uniqueParent`, `IsSingleChildOfProt`, `IsSingleChildOfProt.marginalDiscrimCoeff_le`, `corollary3_marginalDiscrimCoeff_le_of_uniqueChild` |
| Sections 2.3–2.4 counterexamples, Section 4.1 Figure 3 DAG & chain benchmarks | `Papers/arxiv_2106_00772/Benchmarks.lean` | `duplicateFeature_benchmark`, `xorSynergy_benchmark`, `mutualInfo_violates_label_indep_coinPair`, `mutualInfo_violates_cond_indep_coin`, `condMutualInfo_violates_label_and_prot_indep_coinPair`, `figure3DAG`, `isFairnessCausalGraph_figure3DAG`, `exists_faithful_figure3_model`, `chainDAG`, `exists_faithful_chain_model`, `chainPair_benchmark` |
