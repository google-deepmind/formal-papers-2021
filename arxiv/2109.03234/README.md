# Learned Provability Likelihood for Tactical Search (`arXiv:2109.03234`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Learned Provability Likelihood for Tactical Search*
- **Author(s)**: Thibault Gauthier
- **Copyright**: Copyright (c) 2021 Thibault Gauthier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03234 (`arXiv:2109.03234v1`); DOI: https://doi.org/10.4204/EPTCS.342.7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

*Learned Provability Likelihood for Tactical Search* (`arXiv:2109.03234`, SCSS 2021 / EPTCS 342.7)
is a systems and machine-learning paper integrating a Tree Neural Network (TNN) provability
estimator into the HOL4 tactical prover TacticToe. The source manuscript contains no formal
theorem/proof environments; rather, it specifies the tactical MCTS selection and backup rules,
the TNN tree-composition architecture and dataset deduplication rule, the partial-proof extraction
procedure `suggest`, empirical benchmark evaluations over the HOL4 standard library, and three
concrete HOL4 theorems analyzed as running and proof-output examples.

This Lean 4 formalization proves all formalizable mathematical properties of the paper's
constructions and all three concrete HOL4 theorems strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with `0` `sorry`:

1. **Tactical search, combinators, and `suggest` (§1, §4.1, §5, `main.tex:176-178, 673-675, 756-778`)**:
   Soundness of HOL4-style tactics, `all_tac`, sequential composition `>>`, branching composition
   `>|`, partial proof trees, and depth-bounded partial proof extraction `suggest` (including
   optimality of proved-first / most-visited branch selection and completeness for trees proved
   within `suggest_depth`).
2. **Value-guided MCTS selection, backup, and probabilistic semantics (§2, Fig. 1, `main.tex:235-504`)**:
   - Geometric prior policy `Policy(n) = 0.5^(n + 1)` (`priorPolicy_pos`, `priorPolicy_strictAnti`,
     `sum_priorPolicy_range`, `hasSum_priorPolicy`).
   - Standard PUCT exploration decay (`puctStandard_tendsto_avg`), monotonicity, and exact Figure 1
     Level-4 selection check alongside a formalization note on the formula printed in
     `main.tex:437-439`.
   - Balanced goal-selection invariant (`isBalancedUnproven_visitGoal`,
     `isBalancedUnproven_markProved`, `isBalancedUnproven_of_steps`), formally establishing that
     repeatedly visiting a least-visited unproven subgoal keeps visit counts of all unproven
     subgoals within `1`.
   - Running-average correspondence (`foldAverage_eq_mean`), `[0, 1]` invariance and monotonicity
     of the backup product `backupReward` and `leafReward`, sibling-proved collapse, Figure 1
     Iteration 22 rational checks (`fig1_iteration22_backup_checks`), and the mutual-independence
     product identity (`prob_iInter_eq_prod_of_iIndepSet`) on Mathlib probability spaces
     alongside a formalization note on the lower-bound remark in `main.tex:502-503`.
3. **Tree Neural Networks and dataset deduplication (§3, Fig. 2, `main.tex:505-595`)**:
   Formalization of TNNs via Mathlib's `FirstOrder.Language.Term`,
   `FirstOrder.Language.Structure`, `Term.realize`, and `EuclideanSpace ℝ (Fin d)`, including
   structural compositionality (`tnn_embedWith_congr`), uniform baseline specialization
   (`tnn_eval_uniform`), continuity (`tnn_embedWith_continuous`, `tnn_evalWith_continuous`), a
   concrete `d = 16` Figure 2 witness (`fig2_tnn_nonvacuity_witness`), and exact characterizations
   of positive-preference deduplication (`extractLabel_eq_some_true_iff`,
   `extractLabel_eq_some_false_iff`, `extractLabel_eq_none_iff`).
4. **Analyzed HOL4 theorems (Fig. 1 & §4.1, `main.tex:306-348, 412-415, 678-722`)**:
   - Running example: `∀ n : ℕ, 2 * holSum (n + 1) id = n * (n + 1)` (`running_example_sum`,
     matching the `Induct` base and step subgoals of Figure 1, bridged to
     `Finset.sum_range_id_mul_two`).
   - Singleton diameter: `∀ a : ℝ, realDiameter {a} = 0` (`realDiameter_singleton`, bridged to
     Mathlib's `Metric.diam` on bounded sets via `realDiameter_eq_metric_diam`).
   - Linear image of a subspace: `∀ f s, IsRealLinear f → IsRealSubspace s → IsRealSubspace (f '' s)`
     (`isRealSubspace_image_of_linear`, bridged to Mathlib's `Submodule ℝ ℝ` and `LinearMap`,
     with general vector-space form `submodule_map_image`).

Empirical benchmark experiments over the 15,948-theorem HOL4 standard library (Table 1,
`main.tex:596-665`), TNN training accuracy/timing measurements, and HOL4 SML interactive CLI usage
examples (§5, `main.tex:724-755`) are empirical/implementation artifacts outside mathematical
formalization.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2109_03234.MCTS` | MCTS prior policy sums, PUCT convergence and Figure 1 check, least-visited balance invariant, backup reward bounds, probabilistic independence, and formalization-note counterexamples |
| `Papers.arxiv_2109_03234.TNNAndTactics` | Tactics, combinators (`>>`, `>|`), `PartialProofTree`, `SearchTree`, `suggest` soundness/completeness, `TreeNeuralNetwork` on `FirstOrder.Language.Term` and `EuclideanSpace ℝ (Fin d)`, Figure 2 `d = 16` witness, and positive-preference dataset labeling |
| `Papers.arxiv_2109_03234.HOL4Proofs` | Figure 1 sum identity, §4.1 singleton diameter, §4.1 linear image of a subspace, Mathlib bridges, and non-vacuity witness |
| `Papers.arxiv_2109_03234` | Public umbrella re-exporting all submodules |

## Formalization Notes

1. **PUCT exploration fraction in `main.tex:437-439` (`arXiv:2109.03234`)**:
   The display formula in Section 2 (*Selection Phase*, `main.tex:437-439`) prints the exploration
   ratio as `sqrt(Visits(t_r)) / Visits(g)` (`puctLiteral`), with the child tactic visits in the
   numerator and parent goal visits in the denominator. However, the Figure 1 caption
   (`main.tex:425-427`) notes that *"To avoid dividing by 0 in the PUCT formula, all tactic (and
   argument) nodes are initialized with one visit and a reward of 0"*, and Figure 1's Level-4
   selection step (`main.tex:356-383`) selects `[MULT_CLAUSES]` (1 visit, average `0`, policy
   `0.25`) over `[numeral_distrib]` (3 visits, average `2.1 × 10⁻⁴`, policy `0.5`) under parent
   `rewrite_tac X` (3 visits, `c = 2.0`). Both the division-by-zero remark and the Figure 1
   selection match the standard PUCT formula `sqrt(Visits(g)) / Visits(t_r)` (`puctStandard`,
   verified in `Papers.arxiv_2109_03234.puctStandard_fig1_level4_selects_mult_clauses`), whereas
   `Papers.arxiv_2109_03234.puctLiteral_counterexample_fig1_level4` verifies that the literal
   printed ratio strictly favors `[numeral_distrib]` on the Figure 1 values. We retain both
   definitions and prove asymptotic exploration decay for `puctStandard`
   (`puctStandard_tendsto_avg`).
2. **Independence assumption vs. lower-bound remark in `main.tex:502-503` (`arXiv:2109.03234`)**:
   Section 2 (*Backup Phase*, `main.tex:502-503`) describes the goal-selection backup product as
   *"a lower bound estimation for its provability as it assumes independence of its goals."* Under
   mutual independence of measurable provability events, the product equals the exact joint
   probability (`Papers.arxiv_2109_03234.prob_iInter_eq_prod_of_iIndepSet`); it yields a lower
   bound under positive association
   (`Papers.arxiv_2109_03234.backupReward_le_prob_iInter_of_posAssoc`). Without a
   positive-dependence hypothesis, negatively correlated events can have joint probability
   strictly smaller than the product of their marginals, as witnessed by
   `Papers.arxiv_2109_03234.backup_product_not_unconditional_lower_bound` on the uniform
   probability space over `Fin 2`.
